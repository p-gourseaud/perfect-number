# Rapport de blocages — Sprint 49 (Cycle 75)

- **Horodatage** : `2026-12-19T06:53:26+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **`T28b`** ([LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean)) a subi son **premier rollback hôte** au Sprint 49 (`statut Lean = 0`, `10` erreurs tactiques locales aux lignes `2892–3319` sur la version étendue ; retour automatique aux Slices 1–2 vertes `1 477` l. de `8c0f9c8`) : **`in-progress`, `sprints_bloques = 1`** *(seuil de rotation `2` non atteint ; dernier essai alloué au Sprint 50 avant rotation obligatoire vers `T24a` / `T29a`)*.
  - **`T29a`** et **`T29b`** sont enregistrées en `todo` (`sprints_bloques = 0`) en attente de la validation des 3 sondes Lean et du DAG Markdown Track B.
  - **`T5`** et **`T24`** (monolithique) demeurent archivés en `blocked` (`sprints_bloques = 2`).
  - Les **5 sections** ci-dessous consignent le blocage Lean actif **`T28b`** (Blocage 1), la finalisation Track B & poches résiduelles **`T29a`/`T29b`** `ω(d) = 3` (Blocage 2), et les **3 murs structurels transversaux** (`[CONJECTURE / NON PROUVÉ]`, Blocages 3–5).

---

## Blocage 1 — `T28b : Rollback hôte sur 10 erreurs tactiques et maxRecDepth (ll. 2892–3319) dans LockCOmegaThreeEoThreeAndSector2.lean`

- **Sous-problème visé** : achever les Slices 3–5 de `T28b` (`Case 3A` `e₂ ≥ 2`, `Case 3B` `a₂ ≥ 2`, `e₂ = 4`, `e₂ = 3` incl. `(5, 3, 1, 2)` et `(6, 3, 1, 3)`, Secteur 2 profond, pont `AssemblyStatusV10`, finitude 4-variantes et `descartesSpoof_and_t28b_filter`) et exporter dans `Strategy/Proofs.lean` afin de débloquer **`V11`** (`AssemblyStatusV11.lean`). Statut : **`[BLOQUÉ LEAN]`** *(Slices 1–2 **`[PROUVÉ LEAN]`** en `8c0f9c8`, Slices 3–5 **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** dans `sprint_47_trackB_dag.md`)*.
- **Compteur de stagnation** : `sprints_bloques = 1` *(Sprint 48 : `+1 477` l. Slices 1–2 `sprints_bloques = 0` ; Sprint 49 : premier rollback hôte `sprints_bloques = 1` ; rotation obligatoire vers `T24a` / `T29a` si encore bloqué au Sprint 50)*.
- **Chaîne déductive atteinte** :
  1. `T28a` ([LockCOmegaThreeEoFourComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), `1 151` l., `6` thms, `6/6` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `Master c ≥ 2` et `100 %` de `e₀ = 4, q₀ = q_max`.
  2. `T28b` Slices 1–2 ([LockCOmegaThreeEoThreeAndSector2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCOmegaThreeEoThreeAndSector2.lean), `1 477` l., `13` thms publics + `3` combinateurs, `13/13` `#print axioms` purs) — **`[PROUVÉ LEAN]`** (préservé en `8c0f9c8`).
  3. Slices 3–5 — **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** ([sprint_47_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_47_trackB_dag.md), `sprint_47_trackB_exact_constants.py` & `sprint_47_trackB_audit.py`).
- **Point de rupture (le « mur »)** : **`10` erreurs Lean locales** (et `2` warnings de dépréciation) lors de la vérification hôte sur la version étendue (`> 3 319` l.) de `LockCOmegaThreeEoThreeAndSector2.lean` (voir [lean_run_20261218_2009.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_2009.log), ll. `2063–2493`) :
  - l. `2892` : `linarith` échoue sur `q₁ ^ 6 ≤ 2 * q₁ ^ 5` avec `3 ≤ q₁` (non linéaire → utiliser `nlinarith` ou `Nat.pow_succ`).
  - ll. `3074`, `3122` : `rewrite` ne trouve pas `(Finsupp.single q₀ _ ) q₂` / `(Finsupp.single q₂ _) q₀` (ordre des termes inversé) ; ll. `3080`, `3127` : `if_neg` / `if_pos` dépréciés (`ite_eq_right` / `ite_eq_left`).
  - ll. `3093`, `3197` : `pow_lt_pow_left₀` reçoit `Nat.cast_nonneg _` pour `0 ≤ ↑(q₁ * q₂) ^ 58` et `0 ≤ ↑(radical P.index) ^ 58` (utiliser `positivity` ou `pow_nonneg (Nat.cast_nonneg _) 58`).
  - l. `3151` : métavariable non résolue `0 ≤ ?m.2662` ; l. `3272` : `rewrite` `(g₁ - 1) * 58` absent dans `(↑q₁ ^ (g₁ - 1)) ^ 58` (appliquer `← pow_mul` avant commutativité).
  - ll. `3187`, `3292`, `3319` : **`maximum recursion depth has been reached`** dans le sous-cas `(e₁ = 5, e₂ = 3, a₂ = 1, b₁ = 2)` lors de la manipulation d'exposants `^ 58` et `^ 481` dans un fichier dépassant `3 300` lignes.
- **Tentatives écartées** : empiler toutes les Slices 3–5 dans `LockCOmegaThreeEoThreeAndSector2.lean` jusqu'à `> 3 300` lignes sans respecter la barrière de quarantaine `T-7 min` (`IMP-11`) ni scinder le module (`≤ 1 500` l./fichier).
- **Action suivante proposée** : au Sprint 50 Track A (dernier essai avant rotation), **scinder obligatoirement `T28b`** en gardant `LockCOmegaThreeEoThreeAndSector2.lean` à ses Slices 1–2 (`1 477` l., exporté après ajout de `end`) et en écrivant les Slices 3–5 dans un 2e module `LockCOmegaThreeEoThreeAndSector2Complete.lean` (`≤ 1 400` l.) en lemmes `< 120` l. avec `pow_mul`/`pow_add` explicites (anti-`maxRecDepth`), `positivity` et `nlinarith`, puis enchaîner sur **`V11`**.

---

## Blocage 2 — `T29a / T29b (Volet A ω(d) = 3 au-delà de T28) : Timeout Track B sur sondes Lean & poches résiduelles (e₀ = 3, e₂ = 2 ; e₀ = 2 ; Secteur 2 e_b = 1)`

- **Sous-problème visé** : (a) valider par `lake env lean -DwarningAsError=true --stdin` les 3 sondes Lean déjà rédigées pour **`T29a`** (`100 % e₀ = 4` sur tout `ω(d) = 3`) et **`T29b`** (`100 % e₀ = 5` en Secteur 2 `v = 1, e_b ≥ 2` + `e₀ = 3` `Case 3A` `e₂ = 1` & `e₂ = 2, a₂ = 0, g₁ ≥ 1`) et rédiger le DAG Markdown consolidé (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[ESQUISSE COMPLÈTE]`) ; (b) résoudre les poches résiduelles `ω(d) = 3` (`e₀ = 3, q₀ = q_max, e₂ = 2` sur `(a₂ = 0, g₁ = 0, g₂ = 4)` et `a₂ = 1` ; `e₀ = 2, q₀ = q_max, g = 1` ; Secteur 2 `(v = 1, u ≥ 1, e_b = 1, a_b = 1)` pour `e₀ ≠ 4` — statut **`[CONJECTURE / NON PROUVÉ]`**).
- **Compteur de stagnation** : `sprints_bloques = 0` *(nouvelles pistes `T29a`/`T29b` construites au Sprint 49 Track B)*.
- **Chaîne déductive atteinte** :
  1. [sprint_49_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_master_verify.py) (`exit 0`, `4/4` batteries PASS, `2 033` nœuds AST, `0 float`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : certifie 100 % non asymptotiquement `T29a` et `T29b` à coût NUL sur `hR_v10` (`max rad < M₉₆^72` et `< M₄₈₀^341`).
  2. [sprint_49_trackB_lean_probe_pure_nat.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_pure_nat.py), [sprint_49_trackB_lean_probe_t29a_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29a_abc.py) & [sprint_49_trackB_lean_probe_t29b_abc.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_49_trackB_lean_probe_t29b_abc.py) — **`[ESQUISSE COMPLÈTE]`** : `11` thms purs `ℕ` + `9` moteurs *abc* écrits pour `--stdin`.
- **Point de rupture (le « mur »)** :
  - **Opérationnel (Sprint 49)** : Track B a atteint `print_timeout 25m0s` (`code=3`) juste après l'écriture des 3 scripts de sondes Lean, sans journaliser leur verdict `exit 0` ni écrire `proofs_or_notes/track_b/sprint_49_trackB_dag.md`.
  - **Mathématique** : bande aveugle `3 b₁ = 2 e₁` sur `e₀ = 3, e₂ = 2, a₂ = 0, g₁ = 0, g₂ = 4` (pas de `q₁` dans `Eq1`/`Eq2` si `P.s = 1`), survivants non bornés en `e₁` pour `e₀ = 3, e₂ = 2, a₂ = 1`, et qualité *abc* `≤ 1` sur `Eq2` à `e₀ = 2, q₀ = q_max, g = 1`.
- **Tentatives écartées** : fermer `Tuple 1` `(a₀ = 1, e_b = 2, a_b = 3, g_b = 1, g₃ = 1)` et `Tuple 2` `(a₀ = 2, e_b = 2, a_b = 1, g_b = 2, g₃ = 1)` à `e₀ = 5` par `Eq1`/`Eq2` seuls (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** ; résolus en pur `ℕ` via mod `11` et mod `4`) ; borne uniforme en `e_b` sur Secteur 2 `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, Sprint 46).
- **Action suivante proposée** : en Sprint 50 Track B, exécuter les 3 sondes Lean (`-DwarningAsError=true`, `#print axioms` purs) et publier `proofs_or_notes/track_b/sprint_50_trackB_t29_dag.md` pour promouvoir **`T29a`** et **`T29b`** dès `T28b` + `V11` clos.

---

## Blocage 3 — `T21 / V10 (Frontière ultime Volet B JointRadicalBoundStmt — [CONJECTURE / NON PROUVÉ]) : Lever K_d < omega P.index (ω(d) → ∞)`

- **Sous-problème visé** : prouver sous `JointRadicalBoundStmt` seul une borne uniforme `B : ℕ` sur tous les nombres parfaits impairs **sans borne a priori `omega P.index ≤ K_d`** (mur commun aux `5/5` verrous résiduels Volet B de [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean)). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockCEoOneAllKComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean) (`T21`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : ferme `100 %` de `omega P.index ≤ K_d` sous `JointRadicalBoundStmt` seul (zéro `Poly_plane`).
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : aligne les `5` verrous Volet B sur `K_d < omega P.index`.
- **Point de rupture (le « mur »)** : `Assumptions.JointRadicalBoundStmt` ne contrôle pas la croissance en `k` de `C(k, η)` ni `deg(P_k)`, figeant chaque appel à `k = omega P.index`.
- **Tentatives écartées** : approche `T20` Blocs 2–4 en `Fin (k + 2)` (`[SUPERSÉDÉ]` par `T21`) ; `BakerExplicitABCStmt` uniforme sur `Eq2` à `e₀ = 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, qualité `< 1`).
- **Action suivante proposée** : conserver `T21`/`V10` clos et propager les percées Volet A (`T26 + T27 + T28a + T28b`) dans **`V11` (`AssemblyStatusV11.lean`)**.

---

## Blocage 4 — `T19 / T22 / V10 (Frontière Volet A Verrou B — [CONJECTURE / NON PROUVÉ]) : Dominance S_1^s (P.p % 12 = 1) & α = 5, p % 3 = 2 sous EffectiveABC seul`

- **Sous-problème visé** : sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`), fermer en Verrou B la concentration dans `S_1^s` (`P.p ≡ 1 [12]`, `|S_1^s| ≥ 3` / `≥ 4`) et le régime `α = 5, p % 3 = 2` (`W ≤ 24`, `3 ≤ |S_p|`) sur `ResLockB*V10`. Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [LockBProductMiracleAndVoletA.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean) (`T22`, `10/10` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : élimine `100 %` de `P.p % 3 = 2` pour `9 ≤ P.α` sous `EffectiveABC` seul, prouve la dominance `S_1^s` et force `W ≤ 24` à `α = 5`.
  2. [AssemblyStatusV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/AssemblyStatusV10.lean) (`V10`, `8/8` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : propage `T22` à coût `B` nul dans `ResLockB*V10`.
- **Point de rupture (le « mur »)** : chaque équation *abc* 3-termes `q^2 + q + 1 = L_q p^{a_q}` plafonne `a_q ≤ α/3 + O(1)`, compatible avec `∑ a_q ≈ α` dès `|S_1^s| ≥ 3` (`3 ∣ k`) ou `≥ 4` (`3 ∤ k`).
- **Tentatives écartées** : réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**) ; `p^2 ∤ q^2 + q + 1` sur `P.u` (`p = 181, q = 313`) ; `Q ∤ q^2 + q + 1` (`Q = 13, q = 3`).
- **Action suivante proposée** : après clôture de `T28b` + `V11` (ou en cas de rotation de `T28b`), reprendre la scission **`T24a` / `T24b`** (`OmegaIndexLeTwoCore.lean` ≤ `1 500` l., incluant le Split-Miracle `α = 5 ∧ p % 3 = 2`).

---

## Blocage 5 — `T18 & T25b / V10 (Frontières Axes 3 & 4 — [CONJECTURE / NON PROUVÉ]) : Feuille radicale C1/C2 sous 5/8 (n ≤ K^100) & exposants uniformes premiers e_q ∈ {6, 8, 9, 11, 14, 15}`

- **Sous-problème visé** : (a) **Axe 4** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant `n ≤ K^100` ; (b) **Axe 3** : éliminer inconditionnellement (`100 % ℕ`) les `6` exposants uniformes `e_q ≤ 15` à `2 e_q + 1 = ℓ ∈ {13, 17, 19, 23, 29, 31}` premier (`M^{12}..M^{30}`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0`
- **Chaîne déductive atteinte** :
  1. [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) & [RadicalRegimeTightV4Close.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean) (`19/19` `#print axioms` purs) — **`[PROUVÉ LEAN]`** : `2 621 440 * rad^8 < n^5`, `2^21 * rad^8 < n^5` (`33 550 336 < n`), destruction `H2a` à `31/50`, dichotomie `327 * K^4`, mur LP `ℚ` `5/8`.
  2. `SteuerwaldExtended`, `EvenExponentsObstructions`, `KanoldUniformExponents{,V2,V3}` — **`[PROUVÉ LEAN]`** : **`16`** exposants uniformes éliminés + `6` classes infinies.
- **Point de rupture (le « mur »)** :
  - **Axe 4** : dépasser `5/8` globalement exige `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`.
  - **Axe 3** : pour `2 e + 1 = ℓ ≥ 13` premier, seul `Φ_ℓ(q)` (degré `≥ 12`) est disponible ; sans Pocklington multi-étages `> 2^40` et branchement `r ≡ 1 [4]`, les chaînes zéro-branchement s'interrompent.
- **Tentatives écartées** : `2^22 * rad(n)^8 < n^5` pour tout parfait `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `8 589 869 056 = 2^16 * 131071`) ; recherche zéro-branchement `r < 2 × 10^6, r ≡ 3 [4]` sur `e_q ∈ {6, 8, 9, 11, 14, 15}` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**).
- **Action suivante proposée** : laisser `T18` et `T25b` clos (`proved`) ; réserver les extensions Axe 3/4 à des sprints ultérieurs une fois `T28b`, `V11` et `T29a`/`T29b` consolidés.
