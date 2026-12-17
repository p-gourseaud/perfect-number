# Rapport de blocages — Sprint 04 (Cycle 30)

- **Horodatage** : `2026-12-17T19:14:00+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 04, **T1a** atteint **`sprints_bloques = 2`** : **rotation activée** → **T1a** passe à `blocked` et Track A bascule immédiatement sur **T3**.)*

---

## Blocage 1 — `T1a : Échec compilation Bloc B.2a (Régime 1, OmegaSixBase.lean) & rotation obligatoire`

- **Sous-problème visé** : Formalisation Lean dans `strategy/Strategy/Proofs/OmegaSixBase.lean` (Bloc B.2 : Régimes 1–3, `P.p ∈ {5, q₃, q₄}` sur les `220` paires de `five_primes_classification_k6`) — statut **`[BLOQUÉ LEAN]`** (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` dans `kuhnel_190_verify.py`, mais non compilé après 2 sprints consécutifs).
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(Sprint 03 : `0` édition Lean en `903s` ; Sprint 04 : échec `lake build` sur `Strategy.Proofs.OmegaSixBase` après `374s` + rollback automatique vers `8eb4cef` → **seuil de rotation atteint, statut basculé à `blocked`**)*.
- **Chaîne déductive atteinte** :
  1. Bloc A (`OmegaSixBase.lean`, `1 168` l., Sprint 01) `[PROUVÉ LEAN]` : socle `_k6`, abondance, cyclotomie `A_r`/`B_r`, `phi5_not_square_k6`, checkers `fuel : ℕ` (`powModK6`, `isPrimeK6`, `smoothListK6`, `smoothUpToK6`).
  2. Bloc B.0 & B.1 (`OmegaSixBase.lean`, `+1 290` l. → `2 458` l., Sprint 02) `[PROUVÉ LEAN]` : `cyclotomic_three_chain_contra_k6`, `cyclotomic_five_chain_contra_k6`, `6` tables `@[expose] def` des `220` paires exactes, `five_primes_classification_k6`.
  3. Vérification exacte `Fraction`/`int` de tous les Régimes 1–3 sur les `220` paires (`proofs_or_notes/scripts/kuhnel_190_verify.py`, Sprint 01) `[VÉRIFIÉ NUMÉRIQUEMENT]`.
- **Point de rupture (le « mur »)** : Échec de `lake build` (`[7595/7601] Strategy.Proofs.OmegaSixBase`) sur ~960 nouvelles lignes ajoutées d'un bloc (lignes `2536–3419` dans `logs/lean_run_20261217_1816.log`), combinant plusieurs erreurs non corrigées avant la fin prématurée du sprint (`374s`) :
  1. **Dépassement de récursion** : `maximum recursion depth has been reached` à la ligne `3073` (évaluation noyau trop profonde sur la preuve du lifting/modulaire).
  2. **Preuves `ZMod` / arithmétique modulaire inachevées** : `unsolved goals` (`1 % 3 = 1` l. `2623`, `1 % 5 = 1` l. `2720`, récurrence `Odd (m + 1) → Odd m` erronée l. `2834–2837`, `↑(q * s) = ↑(s * q)` l. `2976`, `ring` échoué sur signe de `6 j s^2 q^2` l. `3011`), `Type mismatch` sur `1 % 5 * (p % 5) % 5` (l. `2733–2764`) et `1 + 1 = 0` vs `2 = 0` (l. `3099`), échecs `omega` / `linarith` (l. `2862, 2865, 2879, 3034`).
  3. **Erreurs tactiques & noms dans l'assemblage Régime 1** : `Unknown identifier a` (l. `3251–3256`), déballage manquant de `if ... then decide (17 ≤ P.p) else true = true` (l. `3386, 3389`), `subst` invalide sur `P.p = 5` (champ de structure, l. `3391`) et `r = 3` (`let`-binding, l. `3419`), plus avertissements `Finset.prod_le_prod'` / `Finset.prod_le_prod_of_subset_of_one_le'` dépréciés (l. `3265–3307`) et variable inutilisée `hr_odd` (l. `2536`).
- **Tentatives écartées** :
  - Écrire ~960 lignes d'un seul jet dans `OmegaSixBase.lean` (déjà `2 458` lignes) sans compiler chaque sous-lemme modulaire isolément avant de passer au suivant.
  - Utiliser `subst` sur une projection `P.p` ou un `let`-binding `r := ...`, ou faire une récurrence `Nat` simple sur `Odd m` (au lieu de `k ↦ 2 * k + 1` ou d'un lemme `∑ i ∈ range m, i` sans hypothèse `Odd`).
- **Action suivante proposée** : **Appliquer la règle de rotation** : basculer **T1a** à **`blocked`** (`sprints_bloques = 2`) dans `state/backlog.md` et **réallouer immédiatement Track A sur T3 (`strategy/Strategy/Proofs/LockCStrataTight.lean`)** au Sprint 05 (DAG `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + benchmark Lean OK dans `proofs_or_notes/track_b/sprint_03_trackB_dag.md`, 100 % indépendant de T1a/T1b). Si T1a est ultérieurement rouvert, créer un nouveau module léger `OmegaSixRegimes.lean` (au lieu d'alourdir `OmegaSixBase.lean` au-delà de `2 458` lignes) et formaliser par petits blocs vérifiés de `≤ 250` lignes.

---

## Blocage 2 — `T4 (Track B) & Track C : Absence de livrables Sprint 04 (retour asynchrone prématuré des lanceurs /teamwork)`

- **Sous-problème visé** :
  - **T4 (`LockBTightBounds.lean`)** : finalisation du script corrigé (`r = 3, p ≤ 500`, fix `p % 24 = 17` et `log 5`) et rédaction de `proofs_or_notes/track_b/sprint_04_trackB_dag.md` (statut **`[CONJECTURE / NON PROUVÉ]`**).
  - **T5 (`EvenExponentsTight.lean`) / T6 (`RadicalRegimeTight.lean`)** : exploration initiale Track C (statut **`[CONJECTURE / NON PROUVÉ]`**).
- **Compteur de stagnation** : **`sprints_bloques = 1`** sur **T4** *(Sprint 03 : script `sprint_03_trackC_t4_probe.py` écrit + 2 bugs réfutés ; Sprint 04 : `0` fichier produit sur disque — vigilance rotation au Sprint 05)*. (`sprints_bloques = 0` sur T5/T6, non encore ouverts sur disque.)
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `LockBFactorization.lean` (`3 236` l.) et `ResidualLocksTight.lean` (`2 648` l.).
  2. Script `proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py` (`481` l., Sprint 03) avec 2 contre-exemples exacts identifiés (`[RÉFUTÉ + CONTRE-EXEMPLE]` : `p = 41` sur `p % 24 = 17 → s₀ % 12 = 1`, et `p = 5` sur `Real.log 13`).
- **Point de rupture (le « mur »)** : **Mur d'orchestration (non mathématique)** : les lanceurs Track B et Track C (`logs/lean_run_20261217_1816_sprint_04_trackB.log` et `..._trackC.log`) se sont terminés avec `code=0` immédiatement après avoir posté le message de démarrage asynchrone `/teamwork` (`Your Teamwork run has started—execution is now under way.`), sans attendre l'exécution effective ni produire le moindre fichier `proofs_or_notes/track_b/sprint_04_*.md` ou `proofs_or_notes/scripts/sprint_04_*.py`. De plus, la durée totale du sprint a été raccourcie à `374s` (vs `900s` nominal) lorsque Track A a également rendu la main prématurément avant compilation verte.
- **Tentatives écartées** : Laisser Track B / Track C lancer un `/teamwork` détaché qui rend `code=0` avant d'avoir écrit et vérifié ses artefacts sur disque.
- **Action suivante proposée** : Au Sprint 05, faire exécuter **T4 (Track B)** de façon synchrone/bloquante jusqu'à écriture effective et vérifiée de `proofs_or_notes/scripts/sprint_05_trackB_t4_verify.py` (`r = 3` borné à `p ≤ 500`, fixes `p % 24 = 17` et `log 5`) et de `proofs_or_notes/track_b/sprint_05_trackB_dag.md` (+ sondes `lake env lean --stdin`), faute de quoi **T4** basculera à `blocked` (`sprints_bloques = 2`).
