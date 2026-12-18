# Rapport de blocages — Sprint 22 (Cycle 48)

- **Horodatage** : `2026-12-18T17:01:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(Aucune piste active n'atteint `sprints_bloques >= 2` à l'issue du Sprint 22 ; `T5` reste archivé en `blocked`.)*

---

## Blocage 1 — `T13b : Passe 2 de LockCEoThreeFourTight.lean différée par budget & murs résiduels post-T13b`

- **Sous-problème visé** :
  1. Finalisation de la **Passe 2 (`[ESQUISSE COMPLÈTE]`)** de `strategy/Strategy/Proofs/LockCEoThreeFourTight.lean` (Bloc 3 `A3` `M₄₈₀` / `q₀ = Φ₃(q₁)` + Bloc 4 `IsLockCOmegaThreeCapturedV3`, finitude 4-variantes *abc*, `descartesSpoof_and_e0_three_four_filter`) ;
  2. Murs mathématiques résiduels post-`T13b` (`sprint_20_trackB_dag.md` §6) : résidu `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` par LP sur `d` seul (`[RÉFUTÉ + CONTRE-EXEMPLE]`, désormais contourné en Volet B par Percée 3E+ dans `T14a`) et élimination boîte noire de `Poly = 0` pour `k ≥ 2` (`[RÉFUTÉ + CONTRE-EXEMPLE]`).
- **Compteur de stagnation** : `sprints_bloques = 0` (**NON bloqué** : livrables Lean majeurs validés en Track A — `LockCJointRadicalV2.lean` 100 % clos à `2 171` l. / `18` thms + `LockCEoThreeFourTight.lean` Passe 1 à `1 672` l. / `8` thms, `lake build` `7 811` jobs `PASS`, Gate 2 `PASS` ; report de Passe 2 motivé uniquement par la marge d'audit `IMP-11`).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` **`LockCJointRadicalV2.lean`** (`2 171` l., Blocs 0–5, `18` thms publics) : `B1` (`JRB → ABC` & `EffectiveABC` sans `Poly = 0`), `B2` (`drop_q0` `Fin 2`), `B3` (`2 e₀ + 1 = r·t` + norme cubique fermant 100 % de `e₀ = 4` sur `z_std`), `B4` (`e₀ = 3, 3 ≤ e₂` sur courbe plane `Fin 2` unifiée), `B5` (obstruction boîte noire `Poly = 0` pour `k ≥ 2` & anti-*spoof*).
  2. `[PROUVÉ LEAN]` **`LockCEoThreeFourTight.lean` Passe 1** (`1 672` l., Blocs 0–2, `8` thms publics) : `A1` (`e₀ = 3, g_unram = 1`), `A2` (`e₀ = 4` Cas A `2 ≤ k ≤ 5`, Cas B couplage des valuations, B0, B1 `(1, 1) → False` pur `ℕ`, B2, B3, bonus NL).
  3. `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` (`sprint_20_trackB_verify.py` `0.26 s`, `4/4 PASS`) : Blocs 3–4 de `LockCEoThreeFourTight.lean` (attention au piège capté en `sprint_22_trackB_verify.py:913` : à `N = 96`, `E_rad_tight = 206` mais `E_rad_q03 = 492`, tandis qu'à `N = 480`, `E_rad_tight = 24` et `E_rad_q03 = 56`).
- **Point de rupture (le « mur »)** :
  1. **Budget temporel / `IMP-11`** : Passe 2 (`Blocs 3–4`) différée avant `16:53` pour préserver 5 min d'audit Gate 1 & Gate 2.
  2. **Mur LP sur `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` sur `d` seul (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : marge minimale `≤ 0` aux sommets `(0, 1/3)` et `(0, 1/2)` — contourné en Volet B par le système mixte 3E+ de `T14a` (`habc2_eq/G + eq1`).
  3. **Mur boîte noire `Poly = 0` pour `k ≥ 2` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : prouvé formellement dans `LockCJointRadicalV2.lean` (`B5`).
- **Tentatives écartées** :
  - Démarrer Passe 2 après `16:53` (risque `IMP-11`) ;
  - Combinaisons linéaires `T12.3 + drop_q0` sur `d` seul pour `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` ;
  - Élimination boîte noire de `Poly = 0` pour `k ≥ 2`.
- **Action suivante proposée** :
  - **Track A (Sprint 23)** : formaliser **Passe 2 (`Blocs 3–4`)** de `strategy/Strategy/Proofs/LockCEoThreeFourTight.lean` (sans modifier les `1 672` l. de Passe 1, en utilisant les constantes exactes à `N = 480`), clore `T13b`, puis enchaîner sur `T14a` / `T14b`.

---

## Blocage 2 — `T14a : Murs ultimes post-T14a (frontière Pell (a = 2, e = 1), ω(d) → ∞ / e₀ ∈ {1, 2}, CheckHigherABC.lean) & sondes Lean interrompues par timeout Track B`

- **Sous-problème visé** :
  1. Exécution des 4 sondes Lean lecture seule (`proofs_or_notes/scripts/sprint_22_trackB_lean_probes.py`, `[CONJECTURE / NON PROUVÉ]` tant que non lancées) après dépôt du DAG complet `proofs_or_notes/track_b/sprint_22_trackB_dag.md` (`[ESQUISSE COMPLÈTE]`) ;
  2. Murs mathématiques ultimes post-`T14a` : (a) élimination totale de `ResLockBAlpha5V5` en Volet A au-delà de `v_p ≤ 2` ; (b) résidus Volet B `K_d < ω(d)` et `e₀ ∈ {1, 2}` ; (c) extraction de structure sur `Poly` depuis `external/bridges/CheckHigherABC.lean`.
- **Compteur de stagnation** : `sprints_bloques = 0` (**NON bloqué** : Track B a livré un DAG complet en 2 modules `~1 900` l. + vérifications Python exactes `sprint_22_trackB_extra_verify.py` `exit 0` et `sprint_22_trackB_verify.py` Batteries 1–3, faisant passer `T14a` de `todo` à `in-progress` prêt pour Track A ; seul le timeout `18m` code `3` a interrompu l'exécution finale de `sprint_22_trackB_lean_probes.py`).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` Socle `AssemblyStatusV5` + `T13b` (`LockCJointRadicalV2.lean` + `LockCEoThreeFourTight.lean` Passe 1).
  2. `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` (`sprint_22_trackB_dag.md`, `sprint_22_trackB_extra_verify.py` `0.04 s` `exit 0`, `sprint_22_trackB_verify.py` Batteries 1–3) : Percée 3D (`hResB_alpha5_J` 100 % éliminé en Volet B à `η = 1/24` + `P.p^8 ≤ P.m`), Candidat A complet (`3 ≤ v_p` 100 % fermé en Volet A à `ε = 1/24` ⇒ `v_p ≤ 2, 3 ≤ |S_p| ≤ 5`), Percée 3E+ (`100 %` de `3 ≤ e₀` à `η = ε = 1/44` ⇒ `rad(d) < M^6`), bonus `e₀ = 2`, kills purs `ℕ`.
  3. `[CONJECTURE / NON PROUVÉ]` Sondes Lean `v4.37.0` (`sprint_22_trackB_lean_probes.py`) écrites mais non encore exécutées par `lake env lean --stdin -DwarningAsError=true`.
- **Point de rupture (le « mur »)** :
  1. **Volet A — Frontière sharp `(a = 2, e = 1)` & `(a = 2, e = 2)` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : famille de Pell `4 p^2 - 3 k^2 = 1` (`q = (3k-1)/2 < 2p`, témoin premier **`p = 181, q = 313, 313^2 + 313 + 1 = 3 · 181^2`**) saturant `q_abc → 1` ; `(a = 2, e = 2)` a un tie exact à `γ = 1`.
  2. **Volet B — Deux murs irréductibles (`[CONJECTURE / NON PROUVÉ]`)** : nombre de variables non borné `K_d < ω(d)` (constante `C(k, η)` dépendante de `k`) et `P.α = 1 ∧ 3 ≤ ω(d) ≤ K_d ∧ e₀ ∈ {1, 2}` (courbe de genre 1 à `e₀ = 2` sans `q₀ ∣ σ(q_j^{2e_j})` ; mur quadratique `descartesSpoof` à `e₀ = 1`).
  3. **Audit `CheckHigherABC.lean` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `external/openai-math` en `update = none` (Lean `v4.34.1`) n'expose que `∃ P ≠ 0` en boîte noire (`bridge_jointRadicalBound`), inéliminable pour `k ≥ 2` par `B5`.
  4. **Timeout Track B (`18m`, `code=3`)** : exécution des sondes Lean `sprint_22_trackB_lean_probes.py` non terminée dans le cycle.
- **Tentatives écartées** :
  - Contre-exemple d'échelle Sprint 21 sur `(a ∈ {3, 4}, e = 1)` (**réfuté** : `q ∣ σ(p^5)` et `0 < R_{1,2} < p^3`) ;
  - Borne `rad(d) < M_J^8` sans `D₁` (**réfutée** par `C_k = C₁ = 1, D₁ = 1000 ⇒ K(1/44) = 1001 > 1^2`) ;
  - Seuil `N_min = 397` (**réfuté** : `2 350 604 < 2 423 820`, vrai seuil `N_min = 444`, subsumé par 3E+ à `N = 44`) ;
  - `η = 1/12` sur Percée 3D `m < p^8` (**réfuté** : `Δ₁ = -1/8 < 0`, corrigé en `η = 1/24`) ;
  - Spoof `p_fake = 25` à `e = 1` (**réfuté** : `5 ∤ q^2 + q + 1 ∀ q`, corrigé à `e = 2`).
- **Action suivante proposée** :
  - **Track A (Sprint 23, après `T13b` Passe 2)** : lancer `python3 proofs_or_notes/scripts/sprint_22_trackB_lean_probes.py`, puis formaliser `LockBAlphaFiveJointRadical.lean` (2 passes) et `LockCEoGeThreeComplete.lean` (2 passes) avant `AssemblyStatusV6.lean` (`T14b`).

---

## Blocage 3 — `T13a Passe 2 / Axe 4 (Track C) : Échec de fermeture automatique de chaîne sur e_q = 12 & absence de DAG Track C finalisé`

- **Sous-problème visé** :
  1. Fermeture complète des cas uniformes Kanold (`e_q ∈ {5, 6, 12, 10, 8, 9}`) pour **Passe 2 de `T13a` (`EvenExponentsTight.lean`)** ;
  2. Analyse LP exacte d'un éventuel abaissement inconditionnel de `(radical n)^8 < n^5` (**Axe 4**).
- **Compteur de stagnation** : `sprints_bloques = 0` (**NON bloqué** : première exploration Track C dédiée ; `T13a` Passe 1 est déjà `[PROUVÉ LEAN]` au Sprint 19 et Batterie A.1 `e_q = 5` a déjà produit des certificats exacts complets en Branche 1 et Branche 2).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` `EvenExponentsTight.lean` Passe 1 (`no_odd_perfect_hagis_mcdaniel_cubic` + `11 ∣ n`, `13 ∣ n`, `5 ∣ n`) et `RadicalRegimeTightV2.lean` (`(radical n)^8 < n^5`).
  2. `[VÉRIFIÉ NUMÉRIQUEMENT]` (`sprint_22_trackC_probe.py` Batterie A.1) : **Kanold `e_q = 5` (`M^10`)** possède un certificat complet en 6 étapes Branche 1 (`12` premiers `≡ 1 [11]`, Pocklington `< 2^40`) et 8 étapes Branche 2 (`max_prime = 99859`, 100 % `norm_num`).
  3. `[RÉFUTÉ + CONTRE-EXEMPLE]` (favorable, Batterie A.2) : pour `e_q = 12` (`M^24`), tout `q ≡ 1 [5]` vérifie `v₅(Φ₅(q)) = v₅(Φ₂₅(q)) = 1 ⇒ v₅(σ(q^24)) ≥ 2 ⇒ |S₅| ≤ 12` (preuve en 2 lignes), plus kill `P.p = 5 ⇒ 105 ∣ n`.
- **Point de rupture (le « mur »)** :
  - `proofs_or_notes/scripts/sprint_22_trackC_probe.py` lève `AssertionError` à la ligne `694` (`assert best12["closed"]` dans `run_battery_A2_eq12()`), ce qui interrompt l'exécution avant les Batteries A.3–A.5 (`e_q = 6, 10, 8, 9`) et toute la Batterie B (Axe 4 LP exact) ; par ailleurs, Track C n'a pas déposé de fiche DAG markdown dans `proofs_or_notes/track_b/`.
- **Tentatives écartées** :
  - Recherche gloutonne de petits premiers dans `run_battery_A2_eq12()` (ne ferme pas `|S₅| ≥ 13` sous la borne courante) ;
  - Considérer `e_q = 6, 12, 10, 8, 9` ou Axe 4 `< 5/8` comme vérifiés tant que les Batteries A.2–B.5 n'ont pas passé `exit 0`.
- **Action suivante proposée** :
  - **Track B / Track C (Sprint 23)** : découpler les batteries dans un script dédié (ou corriger la recherche de chaîne `e_q = 12` avec Pocklington `< 2^40`), exécuter intégralement Batteries A.3–A.5 & B.1–B.5, et déposer un DAG markdown `proofs_or_notes/track_b/sprint_23_trackC_dag.md` prêt pour Track A (`T13a` Passe 2 `e_q = 5` déjà mûr pour formalisation).
