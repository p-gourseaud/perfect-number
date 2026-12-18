# Rapport de blocages — Sprint 33 (Cycle 59 — Track A)

- **Horodatage** : `2026-12-18T23:26+01:00` (`2026-12-18T22:26Z`)
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Résolution du blocage précédent (`T17`)** : **`T17`** passe de `in-progress` (`sprints_bloques = 1`) à **`proved`** (`sprints_bloques = 0`) au Sprint 33 — le défaut noyau `Nat.pow` (`LockCEoOneDeep.lean:4660:8` au Sprint 32) a été totalement éliminé par découpage en 4 micro-tranches compilées sous `-DwarningAsError=true` et utilisation exclusive de la monotonie `pow_two_pow_four_le_e1` / `Nat.pow_le_pow_right` (Gate 1 & Gate 2 `PASS`, `4 931` l., `20/20` `#print axioms` purs).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).

---

## Blocage 1 — `T17 (Frontière post-clôture) : Survivants quadratiques Volet B en e₀ = 1, 1 < g, 4 ≤ ω(d)`

- **Sous-problème visé** : éliminer `e₀ = 1, 1 < g` sur `hResC_gt1_J` (`k ≤ K_d`) lorsque `4 ≤ ω(d)` sans hypothèse de borne `g ≤ G₀` ni `Eq_ex`. Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` (`T17` étant lui-même `proved` sur `T17-B`, `T17-A1`, `T17-D`, `T17-C`, `T17-A2` `g ≤ G₀` et `T17-E` `ω(d) = 3`).
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV7.lean` (plafond Volet B abaissé à `e₀ = 1`) — **`[PROUVÉ LEAN]`**.
  2. `LockCEoOneDeep.lean` (`4 931` l., `20` théorèmes publics) : ferme `100 %` de `e₀ = 1, g = 1` (tous `k ≥ 1`), `T17-D` (Cas A complet), `T17-C` (exposants élevés), `T17-A2` (`g ≤ G₀` Cas B), et **`T17-E` (`100 %` de `P.α = 1 ∧ ω(d) = 3`, zéro `Poly_plane`)** + pont `assembly_v7_e0_one_omega_three_bridge` — **`[PROUVÉ LEAN]`**.
  3. `sprint_28_trackB_t17_verify.py` (Batterie 6) : cartographie de 4 survivants LP exacts à `ω(d) = 4, E = 10` — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : dès `ω(d) = 4`, sans `Eq_ex` et sans borne `g ≤ G₀`, le système LP d'échelle (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) conserve des solutions quadratiques compatibles avec des pseudo-solutions de type Pell / `descartesSpoof`.
- **Tentatives écartées** : les seules inégalités d'échelle LP ne suffisent pas à séparer ces survivants de `descartesSpoof` lorsque `g` n'est pas borné.
- **Action suivante proposée** : basculer Track A au Sprint 34 sur **`T18`** (`RadicalRegimeTightV4.lean`), et réserver `4 ≤ ω(d) ∧ 1 < g` à une piste dédiée exploitant des obstructions arithmétiques/cyclotomiques non-LP.

---

## Blocage 2 — `T18 : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur le dernier mur résiduel simple `C1/C2` (`n ≤ K^100`), tout en formalisant d'abord `RadicalRegimeTightV4.lean` (`2^21 * rad^8 < n^5`, `327 * K^4`, destruction `H2a` → `rad^50 < n^31`). Statut : `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` pour `T18` (`RadicalRegimeTightV4.lean`), et `[CONJECTURE / NON PROUVÉ]` pour la levée inconditionnelle de `n ≤ K^100`.
- **Compteur de stagnation** : `sprints_bloques = 0` (`T18` passe en cible P1/P2 Track A au Sprint 34).
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV3.lean` + `AssemblyStatusV7.lean` (`3072 * rad^8 < n^5`, mur LP double `H2a` + `C1/C2`) — **`[PROUVÉ LEAN]`**.
  2. `sprint_32_trackB_radical_v4_verify.py` (`exit 0`, `0.053 s`, `6/6` batteries PASS) : destruction du Mur Primal #1 `H2a`, `327 * K^4`, percée 3-adique `2^21` / `2 621 440` (`C_max = 2 714 145`) & optimalité `33 550 336 < n` — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. Sondes Lean préparatoires `sprint_31_trackB_lean_probes_{12,34}.py`, `sprint_32_trackB_lean_probes_upgrade.py` et `sprint_33_trackB_t18_upgrade_probes.py` (hors périmètre de vérification Track A au Sprint 33).
- **Point de rupture (le « mur »)** : après destruction de `H2a`, dépasser globalement `5/8` se réduit à l'unique levier `n ≤ K^100` (borner `m / rad(m) ≥ n^(1/100)` sur `C1` et `C2(2d-iii, e_t = 1)`), non encore démontré inconditionnellement.
- **Tentatives écartées** : la borne `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` est **`[RÉFUTÉ + CONTRE-EXEMPLE]`** par le parfait pair `n₁₇ = 8 589 869 056` (`2 097 200 · rad^8 < n^5 < 2 097 201 · rad^8 < 2^22 · rad^8`).
- **Action suivante proposée** : formaliser **`T18` (`RadicalRegimeTightV4.lean`)** en Track A au Sprint 34, puis consolider `AssemblyStatusV8.lean` (`T17 + T18`).

---

## Blocage 3 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les bornes de dimension `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les 5 verrous Volet B de `AssemblyStatusV7.lean` (puis `AssemblyStatusV8`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`.
- **Chaîne déductive atteinte** :
  1. `LockBAlphaFiveJointRadical.lean`, `LockCEoGeThreeComplete.lean`, `LockCEoTwoComplete.lean`, `AssemblyStatusV7.lean` et `LockCEoOneDeep.lean` (`4 931` l., `20` thms : `g = 1 → K_d < ω(d)` et `1 < g → 4 ≤ ω(d)` via `assembly_v7_e0_one_omega_three_bridge`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et le polynôme `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement de `k`, empêchant un passage uniforme au-delà de `K_d` ou `K_p`.
- **Tentatives écartées** : passage au supremum non borné en `k` sans hypothèse uniforme supplémentaire dans `JointRadicalBoundStmt`.
- **Action suivante proposée** : conserver `(K_d, K_p)` en Volet B, formaliser **`T18`** (`RadicalRegimeTightV4.lean`) et **`AssemblyStatusV8.lean`**, puis attaquer **`T19`** (`GoalNoOddPerfectBelow > 10^17`).
