# Rapport de blocages — Sprint 32 (Cycle 58)

- **Horodatage** : `2026-12-18T23:05:24+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 32** : **`T17`** passe à **`sprints_bloques = 1`** (Sprint 31 avait livré `+2 270` l. et `+5` théorèmes publics validés par `lake build` sur `0e791ce` ; Sprint 32 est le **1er** sprint bloqué consécutif). **Alerte rotation** : un échec Lean supplémentaire au Sprint 33 portera `T17` à `sprints_bloques = 2` → bascule immédiate en `blocked` et réallocation Track A vers **`T18`** (`RadicalRegimeTightV4.lean`).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).

---

## Blocage 1 — `T17 (Passe 3) : Échec kernel Nat.pow (> 2^32 - 1) dans LockCEoOneDeep.lean:4660`

- **Sous-problème visé** : achever les derniers blocs de [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) à partir de la ligne `3660` (`T17-A2` `g ≤ G₀` au-dessus de `casB_G_B1..B4c`, `T17-E` `ω(d) = 3` complet, `assembly_v7_e0_one_omega_three_bridge` et `descartesSpoof_and_eo_one_deep_filter`). Statut : `[BLOQUÉ LEAN]`.
- **Compteur de stagnation** : `sprints_bloques = 1` (1er sprint bloqué après le succès `lake build` du Sprint 31).
- **Chaîne déductive atteinte** :
  1. Sprint 30 (Blocs 0–2, `1 390` l., `9` thms publics) : socle `_e1`, `T17-B`, bornes modulaires, Goormaghtigh complet, et `T17-A1` (`100 %` `e₀ = 1, g = 1`) — **`[PROUVÉ LEAN]`**.
  2. Sprint 31 (Passe 2 partielle, `3 660` l., `14` thms publics + `casB_G_B1..B4c`, commit `0e791ce`) : `T17-D` Cas A complet, `alpha_one_per_component_abc_bound`, `T17-C` (`single_high_exp`, `pair_high_exp`), `omega_three_e0_one_e2_two_a2_two`, et helpers `casB_G_B1..B4c` — **`[PROUVÉ LEAN]`**.
  3. `sprint_28_trackB_t17_verify.py` (`6/6` batteries PASS) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : lors du contrôle hôte `lake build` en fin de Sprint 32 (`Strategy.Proofs.LockCEoOneDeep`), le compilateur a échoué avec :
  `error: strategy/Strategy/Proofs/LockCEoOneDeep.lean:4660:8: (kernel) the kernel refused to evaluate Nat.pow because its second argument does not fit in a 32-bit unsigned integer`
  entraînant le rollback automatique des ~1 000+ lignes ajoutées pendant le Sprint 32. Ce type d'erreur survient lorsqu'une tactique (`decide`, `rfl`, `norm_num`, ou réduction définitionnelle dans une vérification de type) tente de réduire au kernel une expression `a ^ b` dont l'exposant `b` dépasse `2^32 - 1` (typiquement un emboîtement `2 ^ (4 ^ k)` ou une constante de borne *abc* / `JRB` à exposant exponentiel).
- **Tentatives écartées** : compiler d'un seul bloc les ~1 000+ lignes finales (`T17-A2` + `T17-E` + pont `V7` + filtre `descartesSpoof`) en fin de sprint sans validation intermédiaire `lake env lean -DwarningAsError=true` après chaque théorème, ce qui a provoqué un rollback total sur une seule erreur kernel à la ligne `4660`.
- **Action suivante proposée** : au Sprint 33 (dernière chance avant rotation `sprints_bloques = 2`), reprendre [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) à partir de la ligne `3660` en **découpant en micro-tranches `≤ 250` lignes**, compiler chaque tranche avec `lake env lean -DwarningAsError=true`, et remplacer toute évaluation numérique kernel de `Nat.pow` sur grand exposant par des lemmes algébriques (`Nat.pow_le_pow_right`, `Nat.pow_le_pow_left`, `pow_add`, `pow_mul`, `positivity`, `gcongr`, ou coupure par `le_trans` sur `10 ^ k` / `2 ^ k` à petits exposants) ; garder `>= 5 min` de marge d'audit (`IMP-11`) pour `#print axioms` sur tous les théorèmes `10..N`.

---

## Blocage 2 — `T18 (Track B) : Timeout print 25m0s avant rédaction du DAG et mur résiduel simple C1/C2 sous 5/8`

- **Sous-problème visé** : (a) finaliser la fiche DAG `proofs_or_notes/track_b/t18_radical_v4_dag.md` et exécuter les sondes Lean de [sprint_32_trackB_lean_probes_upgrade.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_lean_probes_upgrade.py) pour `RadicalRegimeTightV4.lean` (`2^21 * rad^8 < n^5`, `327 * K^4`, destruction de `H2a` → `rad^50 < n^31`) ; (b) franchir globalement l'exposant `5/8` sur le dernier mur résiduel simple `C1/C2` (`n ≤ K^100`). Statut : `[ESQUISSE COMPLÈTE]` pour (a) ; `[CONJECTURE / NON PROUVÉ]` pour (b).
- **Compteur de stagnation** : `sprints_bloques = 0` (progrès computationnel majeur vérifié au Sprint 32 : `C_max = 2 714 145`, `> 2^21`, `6/6` batteries PASS).
- **Chaîne déductive atteinte** :
  1. `RadicalRegimeTightV3.lean` + `AssemblyStatusV7.lean` (`3072 * rad^8 < n^5`, mur LP double `H2a` + `C1/C2`) — **`[PROUVÉ LEAN]`**.
  2. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (`exit 0`, `0.053 s`, 6/6 batteries PASS) : destruction du Mur Primal #1 `H2a` (`rad^50 < n^31` sur `5 ≤ α ∨ Branch H`), fermeture de `6/7` sous-branches `C2`, dichotomie `327 * K^4`, percée 3-adique Brauer-généralisée (`2^21` / `2 621 440`, `C_max = 2 714 145`), match optimal `33 550 336 < n` et anti-*spoof* `> 146×` — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. [sprint_32_trackB_lean_probes_upgrade.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_lean_probes_upgrade.py) (`1 863` l., `SONDES A/B/C`) — **`[ESQUISSE COMPLÈTE]`** (non exécutées en consolidation).
- **Point de rupture (le « mur »)** :
  - Opérationnel : Track B a atteint `print_timeout 25m0s` (`code=3`) pendant l'écriture/validation des sondes `sprint_32_trackB_lean_probes_upgrade.py`, empêchant la rédaction du DAG `.md` de passation.
  - Mathématique : après destruction de `H2a`, le franchissement global de `5/8` se réduit à un **unique levier** `n ≤ K^100` (sur `C1` et `C2(2d-iii, e_t = 1)`), c.-à-d. borner `m / rad(m) ≥ n^(1/100)` — non encore démontré inconditionnellement.
- **Tentatives écartées** :
  - Viser `2^22 * rad(n)^8 < n^5` sur tous les parfaits `> 33 550 336` : **`[RÉFUTÉ + CONTRE-EXEMPLE]`** par `n₁₇ = 8 589 869 056` (`2 097 200 < n^5/rad^8 < 2 097 201 < 2^22`).
  - L'ancien double mur LP `5/8` sans séparation 3-adique ni destruction `H2a` était insuffisant pour dépasser `524 288` (`2^19`).
- **Action suivante proposée** : en Sprint 33 Track B, exécuter les sondes Lean `sprint_31_trackB_lean_probes_{12,34}.py` + `sprint_32_trackB_lean_probes_upgrade.py` et publier `proofs_or_notes/track_b/t18_radical_v4_dag.md` pour que Track A puisse formaliser `RadicalRegimeTightV4.lean` dès la clôture (ou rotation) de `T17`.

---

## Blocage 3 — `T17 : Survivants quadratiques Volet B en e₀ = 1, 1 < g, 4 ≤ ω(d)`

- **Sous-problème visé** : éliminer `e₀ = 1, 1 < g` sur `hResC_gt1_J` (`k ≤ K_d`) lorsque `4 ≤ ω(d)` sans hypothèse de borne `g ≤ G₀` ni `Eq_ex`. Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` (hors périmètre direct de `T17` Passe 2/3 qui cible `g ≤ G₀` et `ω(d) = 3`).
- **Chaîne déductive atteinte** :
  1. `AssemblyStatusV7.lean` (plafond Volet B abaissé à `e₀ = 1`) — **`[PROUVÉ LEAN]`**.
  2. `LockCEoOneDeep.lean` (`0e791ce`) : `100 %` de `e₀ = 1, g = 1` (tout `k ≥ 1`), `T17-B`, `T17-D` (Cas A complet), `T17-C` (exposants élevés) — **`[PROUVÉ LEAN]`**.
  3. `sprint_28_trackB_t17_verify.py` (Batterie 6) : cartographie des 5 survivants quadratiques en `ω(d) = 4` — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : sans `Eq_ex` et sans borner `g`, le système LP d'échelle (`Eq0 + Eq1 + JRB + Eq_i + modulaire`) conserve des solutions quadratiques de type Pell / `descartesSpoof` dès `ω(d) = 4`.
- **Tentatives écartées** : les inégalités d'échelle LP pures ne ferment pas ces 5 survivants quadratiques.
- **Action suivante proposée** : achever d'abord `LockCEoOneDeep.lean` (`T17-A2` `g ≤ G₀` + `T17-E` `ω(d) = 3`) au Sprint 33, puis aborder `4 ≤ ω(d)` par des obstructions non-LP dans une piste ultérieure dédiée.

---

## Blocage 4 — `Verrous B/C Volet B : Dépendance dimensionnelle k = ω(d) et |S_p| dans JointRadicalBoundStmt`

- **Sous-problème visé** : supprimer les bornes de dimension `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans les 5 verrous Volet B de `AssemblyStatusV7.lean`. Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0`.
- **Chaîne déductive atteinte** :
  1. `LockBAlphaFiveJointRadical.lean`, `LockCEoGeThreeComplete.lean`, `LockCEoTwoComplete.lean`, `AssemblyStatusV7.lean` et `LockCEoOneDeep.lean` (`T17-A1`, `T17-D`, `T17-C`) — **`[PROUVÉ LEAN]`**.
- **Point de rupture (le « mur »)** : dans `JointRadicalBoundStmt`, la constante `C(k, η)` et le polynôme `Poly_k : MvPolynomial (Fin k) ℚ` dépendent explicitement de `k`, empêchant un passage uniforme au-delà de `K_d` ou `K_p`.
- **Tentatives écartées** : prendre un supremum non borné en `k` sans hypothèse uniforme supplémentaire dans `JointRadicalBoundStmt`.
- **Action suivante proposée** : maintenir `(K_d, K_p)` en Volet B, clôturer `T17` (`LockCEoOneDeep.lean`) puis enchaîner sur `T18` (`RadicalRegimeTightV4.lean`) et `T19` (`GoalNoOddPerfectBelow > 10^17`).
