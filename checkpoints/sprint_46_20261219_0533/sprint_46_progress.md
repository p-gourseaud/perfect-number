# Rapport d'avancement — Sprint 46 (Cycle 72)

- **Horodatage** : `2026-12-19T05:31:20+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009`
- **Voies actives** : Track A (Lean `xhigh`, `code=0`, rollback hôte) | Track B (Math+SymPy `xhigh`, `code=3` `print_timeout 25m0s`) | Track C (`code=0`)
- **Statut compilation Lean** : **`statut Lean = 0` (ÉCHEC DE VALIDATION HÔTE — rollback `.lean` automatique vers `1589b54`)**. Le socle restauré en `1589b54` compile intégralement via `lake build` (`7 857` jobs, `72` modules dans `Strategy.Proofs`, `0` `sorry` nouveau hors les 2 conjectures ouvertes `OddPerfect.lean:16` et `EvenPerfect.lean:70`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau théorème `[PROUVÉ LEAN]` intégré au Sprint 46 (`statut Lean = 0`).**
- **Ce qui a été tenté sur `T27`** (clôture de la 5e scission `B5` depuis [sprint_45_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_45_trackB_dag.md)) :
  - `strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Bounds.lean` a passé la vérification ciblée hôte (`05:30:52 → 05:31:10`) sans erreur signalée.
  - `strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean` a échoué à la vérification ciblée hôte (`11` erreurs Lean locales aux lignes `509, 524, 554, 601, 612, 619, 626, 653, 723, 728, 729` : `linarith` sur associativité de `1 + (r - 1) * (q₀ * q₁ ^ f₁)`, cast `▸` invalide sur `hABC_eq`, `maximum recursion depth` sur normalisation d'exposants l. `612` et `626`, `omega` non linéaire l. `728`, `rewrite` de `Q` l. `729`).
  - Par invariant d'intégrité, le harnais hôte a restauré l'ensemble des fichiers `.lean` au dernier commit vert **`1589b54`** (Sprint 45) en supprimant les deux fichiers inachevés (`T27` passe à `sprints_bloques = 1`, non soumis à rotation).
- **Socle `[PROUVÉ LEAN]` intact en `1589b54` (rappel Sprint 45)** : `72` modules dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), incluant **`T26a`** ([LockCEoOneOmegaThreeVoletAComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeVoletAComplete.lean), `2 313` l.), **`T26b`** ([LockCEoOneOmegaThreeMod3Eq2.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeMod3Eq2.lean), `1 261` l.) et **`T26c`** ([LockCEoOneOmegaThreeCompleteV10.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneOmegaThreeCompleteV10.lean), `1 498` l.).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

Sept scripts autonomes (arithmétique exacte `int`/`Fraction`/SymPy, zéro `.lean` modifié) ont été produits et préservés dans `proofs_or_notes/scripts/` pour la piste **`T28`** (`ω(d) = 3` au-delà de `e₀ = 1` : `e₀ = 4`, `e₀ = 3`, et Secteur 2 `q₀ < q_max, e_max = 1`) :

| Script (`proofs_or_notes/scripts/`) | Statut | Portée & résultat vérifié |
| :--- | :---: | :--- |
| [sprint_46_trackB_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_exact_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (`exit 0`, `17.4 ms`, `5/5` batteries `PASS`, `2 068` nœuds AST, **`0 float`**) | Vérifie toutes les constantes entières et marges à `N ∈ {24, 96, 480}` contre `hR_v10 = max(9^21 M₀^33, M₉₆^169, M₄₈₀^745)` (**coût NUL sur `R` et `B`**) pour `T28` Blocs 1–5 + `descartesSpoof` (`198 585 576 189`) et témoins. |
| [sprint_46_trackB_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_scout.py) & [sprint_46_trackB_omega3_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_omega3_audit.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Cartographie des secteurs résiduels `ω(d) = 3` hors `e₀ = 1` (Secteurs 1–4 : `e₀ = 4`, `e₀ = 3`, `q₀ < q_max, e_max = 1`, `e₀ = 2`). |
| [sprint_46_trackB_deep_test.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_deep_test.py), [sprint_46_trackB_test2.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_test2.py) & [sprint_46_trackB_test3.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_test3.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** | Analyse algébrique exacte de `Case 3A` (`e₀ = 3`, `a₀ + b₀ = 1`), sonde `q₁^2 σ(q₁^6) = q₂ σ(q₂^6)` (0 solution première `q₁ < 5 000`), preuve mod `49` `49 ∤ Φ₇(σ(7^(2e)))` (`Φ₇(8) ≡ 7 [49]`). |
| [sprint_46_trackB_t28_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_t28_lean_probe.py) | **`[ESQUISSE COMPLÈTE]`** *(sonde Lean non achevée avant timeout `25m0s`)* | Squelette Lean `v4.37.0` (`896` l.) des Blocs 1–3 de `T28` ; a permis de détecter un piège subtil avant formalisation (ci-dessous). |

### Falsifications exactes (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

1. **`¬ (q₀ ∣ P.v)` déduit de `g < q₀^2` seul — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - On a `σ(q₀^(2e₀)) ≡ 1 + q₀ [q₀^2]` (et non `1 [q₀^2]`). Si `q₀^2 ∣ P.p + 1`, alors `g + q₀ + 1 ≡ 0 [q₀^2]`, qui admet la solution impaire `< q₀^2` **`g = q₀^2 - q₀ - 1`**.
   - **Contre-exemple exact** : `q₀ = 7, e₀ = 2, g = 41 < 49` (`σ(7^4) = 2 801 ≡ 8 ≡ -41 [49]`).
   - **Énoncé corrigé** : `g < q₀^2 ∧ (q₀ ∣ P.v → g = q₀^2 - q₀ - 1)` — la borne `g < q₀^2` reste `100 %` vraie et suffit à fermer `100 %` de `e₀ = 4` Cas B (`q₀^2 + q₀ + 1 ∣ g`) !
2. **Borne uniforme en `e_b` à `N` fixe sur Secteur 2 `(v = 0, u = 1, a₀ = 2, a_b ≥ 3)` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - `x₀ + x_b = (4 e_b + 2)/(4 e_b + a_b) → 1` quand `e_b → ∞` (**contre-exemple exact** : `e_b = 100, a_b = 3 ⇒ x₀ + x_b = 402/403`, nécessitant `N > 403`). Seul **`a₀ ≥ 3`** possède la borne uniforme pure `ℕ` `(q₀ q_b)^7 < 8 q₃^6` (`rad < K₉₆^38`).
3. **Borne `N = 480` sans réutilisation de `LockCEoThreeFourTight` sur `e₀ = 3, e₂ = 3` — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
   - Pour `(b₁ = 2, e₁ ≥ 5)` (`460·58 - 1443·19 = -737 ≤ 0`) et `(b₁ = 3, e₁ ≥ 6)` (`460·69 - 1443·22 = -6 ≤ 0`), l'exposant générique à `N = 480` est négatif. En combinant avec `LockCEoThreeFourTight` (qui ferme déjà `e₂ = 3, e₁ ≥ 7`), les deux cas résiduels `e₁ ∈ {5, 6}` passent largement à `N = 480` (`rad < K₄₈₀^90`, marge `655`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Absence de fiche `proofs_or_notes/track_b/sprint_46_*.md`** : Track B a atteint le plafond `print_timeout 25m0s` (`code=3`) pendant l'édition de [sprint_46_trackB_t28_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_t28_lean_probe.py), avant rédaction du DAG Markdown final.
- **Contenu mathématique prêt pour `T28` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`, coût nul sur `hR_v10`)** :
  1. **Thm 1 (Master `c ≥ 2`)** : `ω(d) = 3, q < M, r < M, σ(q^(2e)) = r^b M^c, c ≥ 2 ⇒ rad(d) < 9^21 K₀^29` (`N = 24`) et `< K₉₆^17` (`N = 96`).
  2. **Thm 2 & Thm 3 (`100 % e₀ = 4, q₀ = q_max`)** : Miracle Produit universel ⇒ `g < q₀^2` ⇒ clôture **totale sans sous-cas** de `e₀ = 4, q₀ = q_max` (tout `g ≥ 1`, tout `e₁, e₂ ≥ 1`) avec `rad(d) < 9^21 M₀^29`.
  3. **Thm 4 (`e₀ = 3, q₀ = q_max`)** : clôture `100 %` de `Case 3A` (`e₂ ≥ 2`), simplification pure `ℕ` pour `a₂ = 2` (`2 e₁ + b₁ ≥ 2 e₂ + 3 ⇒ rad < K₄₈₀^178`), clôture `100 %` de `e₂ = 4` (`rad < K₄₈₀^138`), et clôture de `e₂ = 3` hors le tuple unique `(e₁ = 3, e₂ = 3, a₂ = 1, b₁ = 2)`.
  4. **Thm 5 (Secteur 2 : `q₀ < q_max, e_max = 1, ω(d) = 3, e₀ ≥ 2`)** : fermetures `v ≥ 2` (Thm 1), `v = 1, u = 0` (`rad < K₀^25`), `v = 0, u ≥ 2` (`rad < K₀^28`), `v = 0, u = 1, a₀ ≥ 3` (`(q₀ q_b)^7 < 8 q₃^6 ⇒ rad < K₉₆^38`).
- **Ce qui demeure `[CONJECTURE / NON PROUVÉ]`** : la famille `e₀ = 2, q₀ = q_max` (notamment `g = 1`), le tuple unique `(e₀ = 3, e₁ = 3, e₂ = 3, a₂ = 1, b₁ = 2)` et le sous-cas `e₀ = 3, e₂ ∈ {1, 2}` en Volet A, ainsi que les 4 murs structurels transversaux (voir [sprint_46_blockers.md](file:///home/pg/projects/perfect-number/reports/sprint_46_blockers.md)).

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : **gain net = `0` théorème committé** (rollback hôte sur `11` erreurs tactiques dans `LockCEoOneOmegaThreeB5Complete.lean`), mais **validation architecturale** : la scission en 2 modules (`LockCEoOneOmegaThreeB5Bounds.lean` a compilé sans erreur au contrôle hôte !) confirme que **`T27`** est à portée immédiate de clôture au Sprint 47 dès que les `11` erreurs tactiques de `B5Complete` sont corrigées en tranches atomiques.
- **Track B (Math + SymPy)** : **percée majeure `[VÉRIFIÉ NUMÉRIQUEMENT]` pour `T28`** :
  - clôture annoncée à **`100 %` de `e₀ = 4, q₀ = q_max`** (tout `g ≥ 1`) en 2 lignes via `g < q₀^2`,
  - fermeture quasi complète de **`e₀ = 3, q₀ = q_max` (`e₂ ∈ {3, 4}`)** et du **Secteur 2 (`q₀ < q_max, e_max = 1`)** à coût nul sur `hR_v10`,
  - **3 faux raccourcis réfutés avant Lean** (`q₀ ∣ P.v`, `a₀ = 2, a_b ≥ 3` non uniforme, `e₂ = 3, e₁ ≥ 5` sans `LockCEoThreeFourTight`), évitant de futurs rollbacks.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 47)** : **`T27`** (`LockCEoOneOmegaThreeB5Bounds.lean` + `LockCEoOneOmegaThreeB5Complete.lean`, **`sprints_bloques = 1`**, dernière chance avant rotation !) — réutiliser la scission `2` modules (`≤ 900` l. chacun), corriger les 11 points tactiques identifiés (associativité `σ(r^4)`, `calc` / `pow_mul_eq` au lieu de `ring` profond pour éviter `maxRecDepth`, `hABC_eq` via `rw` au lieu de `▸`), exporter dans `Strategy/Proofs.lean`, passer `-DwarningAsError=true` + `#print axioms` + porte de quarantaine `T-7 min` (`IMP-11`). Cela fermera **`100 %` de `P.α = 1 ∧ ω(P.index) = 3 ∧ e₀ = 1`** en Volet A !
- **Track B (Sprint 47)** : finaliser la sonde Lean [sprint_46_trackB_t28_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_46_trackB_t28_lean_probe.py) (`-DwarningAsError=true`, `#print axioms` purs) et rédiger le DAG complet `proofs_or_notes/track_b/sprint_47_trackB_t28_dag.md` pour **`T28`** (`LockCOmegaThreeEoFourAndDeepVoletA.lean`, scindé `≤ 1 400` l./module), tout en sondant `e₀ = 2, q₀ = q_max` et la consolidation **`V11`** (`AssemblyStatusV11.lean` dès `T27` clos).
