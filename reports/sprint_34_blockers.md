# Rapport de blocages — Sprint 34 (Cycle 60)

- **Horodatage** : `2026-12-18T23:59+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 34** : **`T18`** passe en `in-progress` avec **`sprints_bloques = 0`** (avancée Lean majeure validée par le contrôle hôte : `5 044` l., `16` théorèmes publics, Blocs 0–4 complets incluant `2 621 440 * rad^8 < n^5` et `2^21 * rad^8 < n^5`) et **`T19`** reste `todo` avec **`sprints_bloques = 0`** (DAG complet + 5 batteries exactes PASS).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).

---

## Blocage 1 — `T18 (Passe 1 → Passe 2) : Finition Bloc 5, export Strategy/Proofs.lean et audit #print axioms de RadicalRegimeTightV4.lean`

- **Sous-problème visé** : achever [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) au-delà de la ligne `5044` (Bloc 5 : parfaits pairs `33 550 336 < n` & optimalité duale `8 589 869 056`, certificats LP `ℚ`, filtre `descartesSpoof` `> 146×`), exporter `public import Strategy.Proofs.RadicalRegimeTightV4` dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), et exécuter l'audit indépendant `proof-auditor` (`-DwarningAsError=true`, `#print axioms` sur tous les théorèmes publics, `inferInstance`, Gate 1 & Gate 2). Statut : `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` pour le Bloc 5 (`Blocs 0–4` déjà `[PROUVÉ LEAN]` et validés par le contrôle hôte).
- **Compteur de stagnation** : `sprints_bloques = 0` (`+5 044` l. et `16` théorèmes publics livrés et validés au Sprint 34).
- **Chaîne déductive atteinte** :
  1. Blocs 0–4 de [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`5 044` l., `16` théorèmes publics, `0 sorry`, `0 instance`, validés par le contrôle hôte `lake build` + vérification ciblée) : destruction du Mur Primal #1 `H2a` (`rad^50 < n^31`), fermeture `6/7` `C2`, dichotomie `327 * K^4`, levier unique `n ≤ K^100`, percée 3-adique et **`odd_perfect_radical_pow_eight_tight_v4`** (`2 621 440 * rad^8 < n^5 ∧ 2 097 152 * rad^8 < n^5`) — **`[PROUVÉ LEAN]`** (audit `#print axioms` à compléter).
  2. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (Batteries B5 & B6 : optimalité `33 550 336 < n` / `8 589 869 056`, certificats LP `ℚ`, anti-*spoof* `> 146×`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : contrainte de budget temps du sprint (`1 500 s`) atteinte exactement à la fin du Bloc 4 (`odd_perfect_radical_pow_eight_tight_v4`, l. 5044), ne laissant pas la marge nécessaire (`>= 5 min`, `IMP-11`) pour rédiger le Bloc 5, éditer `Strategy/Proofs.lean` et mener l'audit `proof-auditor` complet.
- **Tentatives écartées** : ne pas précipiter l'export `Strategy/Proofs.lean` ni le Bloc 5 dans les dernières secondes afin d'éviter un rollback sur erreur de compilation ou avertissement (leçon du Sprint 32).
- **Action suivante proposée** : en Sprint 35 Track A (tâche P1 immédiate, rapide ~250–350 l.), ajouter le Bloc 5 à [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean), ajouter `public import Strategy.Proofs.RadicalRegimeTightV4` dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), exécuter l'audit complet Gate 1 + Gate 2 (`-DwarningAsError=true`, `lake build`, `#print axioms` 100 % des théorèmes publics, `inferInstance`), marquer `T18` `proved`, puis engager `T19` (`LockBGeneralAlphaDeep.lean`).

---

## Blocage 2 — `T19 (Track B) : Fermeture complète de ResLockBNot3 / ResLockBAlphaGe17 sans JointRadicalBound (ni borne |S_p| ≤ K_p) & timeout sondes Probes 1, 3, 4, 5`

- **Sous-problème visé** : (a) mathématique : prouver sous `EffectiveABC` seul (Volet A, `0 Poly = 0`) que `5 ≤ P.α ∧ P.m < P.p ^ P.α` est fini (ou obtenir une minoration `|S_p| ≥ c · P.α` non constante en `P.α`), ainsi que lever `K_p < |S_p|` en Volet B ; (b) opérationnel : terminer l'exécution et la consignation des sondes Lean lecture seule `Probes 1, 3, 4, 5` pour `LockBGeneralAlphaDeep.lean`. Statut : `[CONJECTURE / NON PROUVÉ]` pour (a) ; `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` pour le DAG `T19` (`15` thms publics).
- **Compteur de stagnation** : `sprints_bloques = 0` (avancée exploratoire majeure au Sprint 34 : DAG complet [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) + 5 scripts exacts PASS + `SONDE 2 PASS`).
- **Chaîne déductive atteinte** :
  1. `LockBTightBounds.lean` + `LockBAlphaFiveAndPadicTight.lean` + `LockBAlphaFiveJointRadical.lean` (`α = 5` fermé à `100 %` en Volet B, `3 ≤ |S_p| ≤ 5` et `v_p ≤ 2` en Volet A à `α = 5`) — **`[PROUVÉ LEAN]`**.
  2. [sprint_34_trackB_lockb_deep_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_deep_verify.py) (`exit 0`, `0.224 s`, `6/6` batteries PASS) + [sprint_34_trackB_lockb_edgecases.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lockb_edgecases.py) (`7/7` branches PASS) + [sprint_34_trackB_reciprocity.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_reciprocity.py) (`exit 0`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) (`15` thms publics) + `SONDE 2 PASS` (`5.80 s`, `-DwarningAsError=true`) : réciprocité cyclotomique quadratique pure `ℕ` (même si `3 ∣ Q`), percée Réciprocité-*abc* `3 + X^2 = 4 L p^a` absorbée à **0 hausse de `B`**, `3 ≤ |S_p|` sur `ResLockBNot3`, `4 ≤ |S_p|` sur `ResLockBAlphaGe17`, `v_p = 2 → e_q ≤ 2` à `α = 5`, `5 ≤ |S_p|` dès `17 ≤ α, p ≡ 2 [3]`, et upgrade Volet B JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6` — **`[ESQUISSE COMPLÈTE]`**.
- **Point de rupture (le « mur »)** :
  - **Mathématique (Volet A)** : chaque équation *abc* 3-termes (`1 + (q-1) p^a D = q^(2e+1)` ou `3 + X^2 = 4 L p^a`) ne couple qu'un unique premier `q ∈ S_p` à `p^α`, produisant un plafond linéaire `v_p ≤ c · α` (`c = 1/3` pour `e = 1`, `c = 1/(3e-1)` pour `e ≥ 2`), donc une minoration **constante** sur `|S_p|` (`≥ 3, 4, 5`), sans jamais forcer `|S_p| → ∞` ni contredire `∑ v_p = α`.
  - **Mathématique (Volet B)** : dans `JointRadicalBoundStmt`, la dépendance dimensionnelle `(Poly_r, C_r)` en `r = |S_p|` empêche d'éliminer `K_p < |S_p|`.
  - **Opérationnel** : `print_timeout 25m0s` (`code=3`) atteint par Track B avant consignation des verdicts des sondes Lean `1, 3, 4, 5` ([sprint_34_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_12.py), [sprint_34_trackB_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_34.py), [sprint_34_trackB_lean_probe_5.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probe_5.py)).
- **Tentatives écartées** :
  - *Élimination `p^2 ∤ q^2+q+1` sur `q ∣ P.u` à `α = 5` par Euler-*abc* seul* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : courbe de Pell `q^2+q+1 = 3 p^2` réalisée par le témoin premier exact `p = 181, q = 313` (`313^2 + 313 + 1 = 3 · 181^2`).
  - *Borne `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans exception `q^2+q+1 = Q`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3` (`3^2 + 3 + 1 = 13`) et la famille infinie `Q = q^2 + q + 1` (`q` impair).
  - *Majoration naïve `3α - 50 ≥ α` en Volet B JRB pour `17 ≤ α`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : échoue à `α ∈ {17, 21}` (`3·17 - 50 = 1 < 17`) ; corrigée par élévation à la puissance `17` (`51α - 850 ≥ α`, borne uniforme `C_max ^ 3808`).
  - *Priorisation de `T19-A` (`GoalNoOddPerfectBelow 10^20`)* : écartée au profit de `T19-B` à cause de l'explosion combinatoire `3 ∣ n` (`353` friables, `106` premiers `17..613`) sans percée conceptuelle.
- **Action suivante proposée** : exécuter les sondes Lean `1, 3, 4, 5` en début de Sprint 35 Track B (ou en pré-vol Track A), puis formaliser **`T19` (`LockBGeneralAlphaDeep.lean`, 15 thms publics en 2 passes)** en Track A immédiatement après clôture de `T18`, avant de consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19`).

---

## Blocage 3 — `T18 (Frontière Axe 4) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur le dernier mur résiduel simple `C1/C2` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` (`odd_perfect_radical_single_lever_v4` lui-même venant d'être prouvé en Lean au Sprint 34).
- **Chaîne déductive atteinte** :
  1. `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H`, `odd_perfect_radical_master_dichotomy_v4` et `odd_perfect_radical_single_lever_v4` dans [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) — **`[PROUVÉ LEAN]`** (audit `#print axioms` en attente).
  2. `sprint_32_trackB_radical_v4_verify.py` (Batteries B1–B3, B5–B6) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` revient à borner `m / rad(m) ≥ n^(1/100)` sur la feuille restante `C1 / C2(2d-iii, e_t = 1)` — aucune méthode élémentaire connue ne fournit actuellement une minoration en puissance de `n` de `m / rad(m)`.
- **Tentatives écartées** :
  - Viser `2^22 * rad(n)^8 < n^5` pour tous les parfaits `> 33 550 336` : **`[RÉFUTÉ + CONTRE-EXEMPLE]`** par le parfait pair `n₁₇ = 8 589 869 056` (`2 097 200 · rad^8 < n^5 < 2 097 201 · rad^8 < 2^22 · rad^8`).
- **Action suivante proposée** : clôturer `T18` sur son périmètre prouvé (`2^21` / `2 621 440` + `33 550 336 < n` + levier `n ≤ K^100`), et réserver toute attaque directe de `n ≤ K^100` à une exploration Track B ultérieure.

---

## Blocage 4 — `Frontières structurelles post-T17 : Survivants quadratiques 4 ≤ ω(d) (e₀ = 1, 1 < g) et dépendance dimensionnelle (K_d, K_p) dans JointRadicalBoundStmt`

- **Sous-problème visé** : (a) éliminer les 4–5 survivants quadratiques en Verrou C Volet B pour `e₀ = 1, 1 < g, 4 ≤ ω(d)` sans `Eq_ex` ni borne `g ≤ G₀` ; (b) supprimer les bornes dimensionnelles `ω(d) ≤ K_d` et `|S_p| ≤ K_p` dans `JointRadicalBoundStmt`. Statut : `[CONJECTURE / NON PROUVÉ]`.
- **Compteur de stagnation** : `sprints_bloques = 0` (frontières ouvertes hors piste bloquée).
- **Chaîne déductive atteinte** :
  1. `LockCEoOneDeep.lean` (`4 931` l., `20/20` `#print axioms` purs) : fermeture `100 %` de `e₀ = 1, g = 1` tout `k` (`T17-A1`), de `e₀ = 1, g ≤ G₀` Cas B (`T17-A2`), et de `P.α = 1 ∧ ω(d) = 3` (`T17-E`, zéro `Poly_plane`) + pont `assembly_v7_e0_one_omega_three_bridge` — **`[PROUVÉ LEAN]`**.
  2. `sprint_28_trackB_t17_verify.py` (Batterie 6 : 4 survivants LP à `ω(d) = 4, E = 10`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : (a) les inégalités d'échelle LP pures ne séparent pas ces survivants quadratiques de pseudo-solutions de type Pell / `descartesSpoof` dès `ω(d) = 4` ; (b) la constante `C(k, η)` et le polynôme `Poly_k` de `JointRadicalBoundStmt` dépendent explicitement de la dimension `k`.
- **Tentatives écartées** : raffinements purement LP sur `4 ≤ ω(d)` sans congruence cyclotomique / arithmétique `ZMod` ou Eisenstein supplémentaire ; supremum non borné en `k` sans hypothèse uniforme dans `JointRadicalBoundStmt`.
- **Action suivante proposée** : consacrer Track B au Sprint 35 (après finalisation rapide des sondes `T19`) à la recherche d'obstructions arithmétiques non-LP (`ZMod` / cyclotomiques / Eisenstein) sur `4 ≤ ω(d), e₀ = 1, 1 < g`, tout en maintenant `(K_d, K_p)` dans `AssemblyStatusV8.lean`.
