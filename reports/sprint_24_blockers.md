# Rapport de blocages — Sprint 24 (Cycle 50)

- **Horodatage** : `2026-12-18T17:42:54+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim. *(Aucun basculement déclenché au Sprint 24 : `T14a` passe à `sprints_bloques = 1` ; `T5` reste archivé en `blocked`.)*

---

## Blocage 1 — `T14a : Formalisation Lean de LockBAlphaFiveJointRadical.lean & LockCEoGeThreeComplete.lean`

- **Sous-problème visé** : formaliser et compiler dans `strategy/Strategy/Proofs/` les deux modules de `T14a` issus de [sprint_22_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_22_trackB_dag.md) — `LockBAlphaFiveJointRadical.lean` (Percée 3D fermant 100 % de `hResB_alpha5_J` sous `hJ` seul + Candidat A sous `EffectiveABC` sans `Poly = 0`) et `LockCEoGeThreeComplete.lean` (Percée 3E+/1B.2 abaissant le plafond Volet B à `e₀ ≤ 2`). Statut : `[BLOQUÉ LEAN]` (non matérialisé en `.lean` dans le budget du sprint).
- **Compteur de stagnation** : `sprints_bloques = 1` *(1er sprint Track A sur `T14a` sans lemme compilé dans `strategy/Strategy/Proofs/` ; Sprint 23 était dédié à `T13b` Passe 2)*.
- **Chaîne déductive atteinte** :
  1. DAG Track B complet et batteries Python/SymPy 1–3 & 4.1 validés au Sprint 22 ([sprint_22_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_22_trackB_dag.md), `sprint_22_trackB_verify.py`, `sprint_22_trackB_extra_verify.py`) (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
  2. Pré-requis `T13b` (`LockCJointRadicalV2.lean` + `LockCEoThreeFourTight.lean`) entièrement compilés et validés (`[PROUVÉ LEAN]`, Sprints 22–23).
  3. 4 sondes Lean autonomes (`SONDE_A` 3D, `SONDE_B` Candidat A, `SONDE_C` 3E+, `SONDE_D` pur `ℕ` + anti-*spoof*) rédigées dans [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) (`1 421` l.) au Sprint 24 (`[ESQUISSE COMPLÈTE]`).
- **Point de rupture (le « mur »)** : épuisement du budget sprint (`1080s`) pendant la phase de préparation/sondage Lean (`sprint_24_t14a_lean_probes.py` écrit à `17:42`, quelques secondes avant la coupure à `17:42:48`), ne laissant aucun temps pour créer, compiler (`lake build`) et auditer les fichiers `.lean` cibles.
- **Tentatives écartées** : lancer les 4 sondes lourdes (`1 421` l.) et viser les deux modules (~1 900 l. cumulées) dans un même sprint de `18 min` sature le budget avant toute écriture dans `strategy/Strategy/Proofs/`.
- **Action suivante proposée** : au Sprint 25 (sprint décisif avant rotation `sprints_bloques = 2`), exécuter immédiatement [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) en début de sprint puis **découper** : livrer et valider d'abord **un seul module compilé et exporté** (`LockBAlphaFiveJointRadical.lean` en Passe 1, en réutilisant directement le code de `SONDE_A` + `SONDE_B` + `SONDE_D`), puis `LockCEoGeThreeComplete.lean` (`SONDE_C`) en Passe 2. Si aucun module `.lean` de `T14a` ne compile au Sprint 25, basculer `T14a` en `blocked` et basculer Track A sur **`T14b` (`AssemblyStatusV6.lean` sur `T13a+T13b+T13c`)** ou **`T13a` Passe 2**.

---

## Blocage 2 — `T15a (Track B) : Fermeture e₀ = 1, g = 1 & frontière résiduelle e₀ = 1, 1 < g`

- **Sous-problème visé** : (a) valider numériquement Batteries 2 & 3 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) (`e₀ = 1, g = 1` pour tout `k ≥ 2`, et LP exact sur `e₀ = 1, 1 < g`), et (b) rédiger le DAG final `proofs_or_notes/track_b/sprint_24_trackB_dag.md` pour `LockCEoTwoComplete.lean` + `LockCEoOneDeep.lean`. Statut : `[VÉRIFIÉ NUMÉRIQUEMENT]` (Batterie 1 `e₀ = 2` seul) / `[CONJECTURE / NON PROUVÉ]` (Batteries 2–3 non exécutées jusqu'au bout + mur d'échelle sur `e₀ = 1, 1 < g`).
- **Compteur de stagnation** : `sprints_bloques = 0` *(voie exploratoire Track B, nouvelle piste `T15a` ajoutée au backlog)*.
- **Chaîne déductive atteinte** :
  1. `math-strategist` #1 : esquisse complète sans trou pour `LockCEoTwoComplete.lean` (`e₀ = 2`, tous `k, g, e_j`, `N_min = 169`, `N = 336`) (`[ESQUISSE COMPLÈTE]`).
  2. `computational-prober` : Batterie 1 (`e₀ = 2`, B.1 + B.3 `3F-Mod` + unification) `100 % PASS` en arithmétique exacte (`[VÉRIFIÉ NUMÉRIQUEMENT]`).
  3. Observation pure `ℕ` dans `sprint_24_trackB_verify.py` : pour `e₀ = 1, g = 1, q₀ > 3`, `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1`, rendant `e₁ = 1` et `e_r = 1` vacus (`[ESQUISSE COMPLÈTE]`, non encore certifiée en sortie d'exécution complète).
- **Point de rupture (le « mur »)** :
  1. **Technique (script)** : `sprint_24_trackB_verify.py:755` échoue sur `AssertionError: assert len(g1_primes_gt3) > 500`, interrompant le script avant la fin de Batterie 2 et avant le lancement de Batterie 3 (LP exact sur `e₀ = 1, 1 < g`) ; timeout de `1080s` atteint avant le retour de `math-strategist` #2 et l'écriture de `sprint_24_trackB_dag.md`.
  2. **Mathématique (dernier verrou Volet B)** : sur `e₀ = 1, 1 < g`, les cas où `g` n'absorbe pas entièrement `q₀²` laissent des survivants d'échelle LP (`e = (1, 1)`, `v < 2` ou préimages internes) non encore fermés par `JointRadicalBoundStmt` seul.
- **Tentatives écartées** :
  - `[RÉFUTÉ + CONTRE-EXEMPLE]` : l'inégalité `10 * q_j^7 > q₀^4` (pour `a_j = 1`) échoue exactement sur `(q_j = 5, q₀ = 31, t_j = 1)` (`781 250 < 923 521`), remplacée par `80 * q_j^7 > q₀^4` (tout `t_j ≥ 1`) ou `10 * q_j^7 > q₀^4` sous `t_j ≥ 2` (garanti par `q_j² ∣ g` car `25 ∤ Φ₅(31)`).
- **Action suivante proposée** : au Sprint 25 Track B, abaisser le seuil de garde ligne 755 (ex. `> 400`, en vérifiant la taille exacte de `g1_primes_gt3`), exécuter l'intégralité de Batteries 2 & 3, faire passer les sondes Lean `--stdin`, et publier `proofs_or_notes/track_b/sprint_25_trackB_dag.md`.

---

## Blocage 3 — `T13a Passe 2 & T15b (Track C) : Livraison des scripts exacts et du DAG Axe 3 / Axe 4`

- **Sous-problème visé** : (a) valider numériquement et par sondes Lean `--stdin` le Théorème Maître Kanold–Fermat (`e_q ∈ {5, 6, 8, 10, 12}`), (b) valider les constantes exactes de `RadicalRegimeTightV3.lean` (`403`, `116467`, `161`, `1024`, `8128`) et le mur LP à `5/8`, et (c) livrer `sprint_24_trackC_dag.md`. Statut : `[ESQUISSE COMPLÈTE]` (deux rapports `math-strategist` reçus, vérification computationnelle non livrée).
- **Compteur de stagnation** : `sprints_bloques = 0` *(voie exploratoire Track C ; `T13a` Passe 1 déjà `[PROUVÉ LEAN]` au Sprint 19)*.
- **Chaîne déductive atteinte** :
  1. `math-strategist` #1 (Axe 3) : esquisse `100 % ℕ / ZMod` du Théorème Maître de Fermat et du Théorème Maître combiné Kanold–Fermat (`ℓ ∈ P.m.primeFactors`, ~35 l.) (`[ESQUISSE COMPLÈTE]`).
  2. `math-strategist` #2 (Axe 4) : esquisse de `403 * P.p^2 < 3 * P.m^2`, `116467 * P.p^2 < 614 * P.m^2`, `161 * rad(n)^18 < n^11` (H2 `f ≥ 3`), `1024 * rad(n)^8 < n^5` (`8128 < n`) et certificats LP primaux/duaux du mur `5/8` (`[ESQUISSE COMPLÈTE]`).
- **Point de rupture (le « mur »)** :
  1. **Technique (budget)** : timeout de `1080s` atteint pendant l'attente de `computational-prober`, empêchant l'écriture sur disque de `sprint_24_trackC_verify.py`, `sprint_24_trackC_lean_probes.py` et `sprint_24_trackC_dag.md`.
  2. **Mathématique (Axe 4)** : mur LP exact à l'exposant `5/8` sur les 5 parois multiplicatives de Klurman (impossible d'abaisser `5/8` globalement sans nouvelle obstruction structurelle hors inégalités multiplicatives de Klurman).
- **Tentatives écartées** : les 4 batteries défaillantes de Sprint 23 (`A.3`, `A.4`, `A.5`, `B.6` dans `sprint_23_trackC_axe3_axe4_verify.py`) n'ont pas encore reçu leur script corrigé sur disque.
- **Action suivante proposée** : au Sprint 25 Track C, exécuter prioritairement `computational-prober` sur les 2 esquisses déjà produites (constantes `161, 1024, 1087, 1192, 8128` + certificats Kanold `e_q ∈ {5, 6, 8, 10, 12}` + sondes Lean `--stdin`) et publier le DAG consolidé `proofs_or_notes/track_b/sprint_25_trackC_dag.md`.
