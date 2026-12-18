# Rapport de blocages — Sprint 27 (Cycle 53 — Consolidation Track A + Track B)

- **Horodatage** : `2026-12-18T20:52+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. **Aucune nouvelle rotation au Sprint 27** :
  - Track A : **`T15a` (`LockCEoTwoComplete.lean`) a abouti et passe à `proved` (`sprints_bloques = 0`)** ;
  - Track B : **`T15b` (`RadicalRegimeTightV3.lean`) a livré un DAG complet (`[ESQUISSE COMPLÈTE]`) avec 6/6 batteries numériques PASS et 4/4 sondes Lean PASS (`sprints_bloques = 0`)**, prêt pour formalisation Track A au Sprint 28 ;
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).
  Les trois entrées ci-dessous documentent les murs structurels résiduels identifiés par Track B (Axe 4 : `T18`) et Track A / post-`T15a` (Volet B : `T17` et dimension `JointRadicalBoundStmt`), tous de statut `[CONJECTURE / NON PROUVÉ]`.

---

## Blocage 1 — `T18 : Mur structurel LP exact de l'Axe 4 à l'exposant 5/8 = 0.625 (double mur H2a + C1/C2)`

- **Sous-problème visé** : améliorer inconditionnellement l'exposant global de `RadicalRegimeTightV2` / `V3` (`3072 * (radical n)^8 < n^5`, exposant `5/8 = 0.625`) vers un exposant strictement inférieur `5/8 - δ` (ex. `rad(n)^13 < n^8` [`0.6154`] ou `rad(n)^5 < C * n^3` [`0.600`]). Statut : `[CONJECTURE / NON PROUVÉ]` (mur LP exact à `5/8` `[VÉRIFIÉ NUMÉRIQUEMENT]` dans [sprint_27_trackB_radical_v3_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_verify.py) + `[SONDE LEAN PASS]` dans [sprint_27_trackB_radical_v3_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_27_trackB_radical_v3_lean_probes.py)).
- **Compteur de stagnation** : `sprints_bloques = 0` *(diagnostic structurel produit par Track B au Sprint 27 en clôture de `T15b`)*.
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV2.lean` (`(radical n)^8 < n^5` inconditionnel) — `[PROUVÉ LEAN]`.
  2. `T15b` (`RadicalRegimeTightV3.lean`, [sprint_27_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_27_trackB_dag.md)) : relève la constante globale à **`3072 * (radical n)^8 < n^5`** (`C_max = 3 267` à `10^17`), ferme 3 régimes sous-`5/8` (`7/12`, `11/18` à `1020` sans `N_MIN`, `3/5` à `759375` sans `N_MIN`), et prouve `1402843 * P.p^2 < 7082 * P.m^2` (`P.m ≤ 14 * P.p → 2 ≤ v_q(m)`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + 4/4 sondes Lean PASS.
  3. Mur LP exact dans `ℚ` (`klurman_five_eighths_lp_wall_exact_certificates`, Batterie 5) : dualité + faisabilité primale prouvant que **deux branches distinctes** (`H2a` et `C1/C2`) atteignent simultanément l'exposant exact **`x_rad = 5/8`** sous les 9 parois multiplicatives connues — `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[SONDE LEAN PASS]`.
- **Point de rupture (le « mur »)** : double mur logarithmique exact à `x_rad = 5/8` :
  1. **Point primal 1 — Branche H2a (`e = 1, f = 2`)** : `(xp, xm, xq, xr, xrad) = (1/3, 1/3, 1/6, 1/24, 5/8)`, réalisé par la famille quasi-solution `p = q² + q + 1`, `m = q · r² · t₁ · M_T` (`M_T = O(1)`, `q ≈ r⁴ ≈ t₁²`, `h ≈ q² / 2`, `d = q² d'`), qui satisfait toutes les bornes multiplicatives connues (`Acquaah–Konyagin`, `1402843 p² < 7082 m²`, `Dris p < m`, `Zelinsky P₁² P₂² < n` & `P₂⁵ < n`, `8n < d³`, `15 rad(m) ≤ m`, `ω(n) ≥ 6`) avec `n^5 / rad(n)^8 = O(1)`.
  2. **Point primal 2 — Branches C1 & C2 (`e = 1, f = 1`)** : `(xp, xm, xq, xr, xrad) = (1/4, 3/8, 1/8, 1/8, 5/8)`, où `p ≈ n^(1/4)` et `m / rad(m) = n^o(1)`.
  3. **Incompatibilité de tout levier unique (Batterie 5)** : renforcer `p^3 < c n` vers `p^4 < c n` (`xp ≤ 1/4`) abaisse H2a à `19/32` mais **laisse C1/C2 bloqué à `5/8`** ; inversement, prouver `k = m / rad(m) ≥ n^(1/40)` abaisse C1/C2 à `3/5` mais **laisse H2a bloqué à `5/8`** (car `xr = 1/24 > 1/40`).
- **Tentatives écartées** :
  - Injecter une meilleure constante `C * P.p^3 < n` (`403`, `116467`, `1402843`) pour abaisser l'exposant sous `5/8` : `[RÉFUTÉ + CONTRE-EXEMPLE]` (la pente logarithmique reste `3 * xp ≤ 1`, gain purement multiplicatif `1 → 3 072`).
  - Réutiliser `hviol_core` (`7^3 = 343`) de `V2` pour `3072 * N^5 < F^8` sur `descartesSpoof` : `[RÉFUTÉ + CONTRE-EXEMPLE]` (`343 < 3072`), corrigé en `O(1)` par `3072 * 3003^2 < 22021^3`.
  - Usage de `by decide` sur entiers `> 100` ou `nlinarith` nu dans un contexte `Finset.prod` : rejeté par Lean `v4.37.0` (`IMP-04`, timeout `whnf`/`isDefEq`), remplacé par `by norm_num` et `Nat.mul_le_mul` + `omega`.
- **Action suivante proposée** : formaliser d'abord **`T15b` (`RadicalRegimeTightV3.lean`)** sur Track A au Sprint 28 (4/4 sondes prêtes) pour réunir `3/3` pré-requis de **`T16` (`AssemblyStatusV7.lean`)** ; réallouer Track B sur **`T17` (`LockCEoOneDeep.lean`)** ; n'attaquer `T18` ultérieurement que via un levier non-multiplicatif couplant simultanément une minoration polynomiale `m / rad(m) ≥ n^δ` et l'exclusion du régime quasi-Dris `p ~ m` en H2a (`σ(r⁴) ∣ d` et `r⁴ t₁² ∣ h`).

---

## Blocage 2 — `T17 : Mur quadratique Volet B en e₀ = 1, 1 < g (14 survivants ω(d) = 3, 5 survivants ω(d) = 4)`

- **Sous-problème visé** : éliminer le dernier exposant `e₀ = 1` en Volet B sous `JointRadicalBoundStmt` seul pour `1 < g` (`hResC_gt1_J` à `k ≤ K_d`) après la clôture complète de `e₀ = 2` (`T15a`, `[PROUVÉ LEAN]`) et l'esquisse de `e₀ = 1, g = 1` (`T17`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV6.lean` (`5` verrous Volet B, plafond initial `e₀ ≤ 2`) — `[PROUVÉ LEAN]`.
  2. `T15a` (`LockCEoTwoComplete.lean`, `1 695` l., `10` théorèmes publics) : fermeture 100 % de `P.α = 1 ∧ e₀ = 2` (tous `k ≥ 1, g ≥ 1, e_j ≥ 1`) via Percée 3F (`Fin (k+1)`, `N = 38`, `rad < 16 M^6`) + Percée 3F-Mod (`Fin k`, `N = 336`, `g³`, `25 ∤ Φ₅`, `q_j ∣ Φ₅(t_j)`, `rad < 2^42 M^90`), et validation du pont `V7-Bridge` abaissant le plafond Volet B à `e₀ = 1` — `[PROUVÉ LEAN]`.
  3. `T17` (`e₀ = 1, g = 1`) : vacuité pure `ℕ` `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1`, `402/402` premiers `q₀ ∈ (5, 50000)` `≡ 2 [3]`, unification Br1+Br2 (`N_min = 14 / 13`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` dans [sprint_26_trackB_e0_two_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py).
  4. `T17` (`e₀ = 1, 1 < g`) : `12/27` scénarios `ω(d) = 3` (dont `8/8` `+Eq_ex`) + `1` kill pur `ℕ` (`a₁ = a₂ = 1, q₁² q₂ ∣ g → False`) et `6/11` scénarios `ω(d) = 4` (dont `3/3` `+Eq_ex`) fermés au LP exact `Fraction` — `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : dans les **14 survivants `ω(d) = 3`** et **5 survivants `ω(d) = 4`** sans `Eq_ex` (régime quadratique où vit `descartesSpoof`), le système LP exact (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) admet des solutions d'échelle non triviales avec `γ_g ≤ 2` et `∑ α_i ∈ [1, 2]` (par ex. `w3 e=(1,1) a=(1,1) v=(1,1) +mod` avec `α = (4/3, 2/3), γ_g = 2`, ou `w3 e=(1,1) a=(2,0) v=(0,1) +mod` saturant `q₁² + q₁ + 1 = t₁ q₀²`).
- **Tentatives écartées** : les égalités d'échelle LP seules ne séparent pas ces `14 + 5` régimes quadratiques des constructions de type Pell / `descartesSpoof`.
- **Action suivante proposée** : basculer Track B au Sprint 28 sur **`T17` (`LockCEoOneDeep.lean`)** pour produire le DAG + sondes Lean de `e₀ = 1, g = 1` (100 %) + les `13` sous-cas `e₀ = 1, 1 < g` déjà fermés et rechercher des obstructions arithmétiques anti-*spoof* au-delà du LP d'échelle sur les `14` survivants, tandis que Track A boucle `T15b` + `T16` (`AssemblyStatusV7.lean`).

---

## Blocage 3 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les hypothèses de dimension bornée `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les fermetures Volet B (`hResB_gt1_J`, `hResC_g1_J`, `hResC_gt1_J` lorsque `K_d < ω(d)` ou `K_p < |S_p|`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. Fermetures uniformes à dimension bornée `|S_p| ≤ K_p` ([LockBAlphaFiveJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean), `[PROUVÉ LEAN]`) et `ω(d) ≤ K_d, 3 ≤ e₀` ([LockCEoGeThreeComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoGeThreeComplete.lean), `[PROUVÉ LEAN]`).
  2. Extension complète à `ω(d) ≤ K_d, e₀ = 2` via `lock_c_bounded_omega_d_e0_two_uniform_bound` dans [LockCEoTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoTwoComplete.lean) (`[PROUVÉ LEAN]`).
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et l'hypersurface exceptionnelle `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement du nombre de variables `k`, ce qui empêche toute borne uniforme sur `K_d < ω(d)` ou `K_p < |S_p|` sans hypothèse uniforme en `k`.
- **Tentatives écartées** : passage direct à un sup sur `k : ℕ` non borné (impossible car `k ↦ B_fin k` n'a pas de majorant uniforme garanti par `JointRadicalBoundStmt`, seulement `(Finset.range (K_d + 1)).sup B_fn`).
- **Action suivante proposée** : conserver le paramètre explicite `(K_d, K_p)` dans **`T16` (`AssemblyStatusV7.lean`)**, tout en consolidant en parallèle les avancées inconditionnelles `100 % ℕ` (`T15b` `RadicalRegimeTightV3.lean`, totalement indépendant de `JointRadicalBoundStmt`).
