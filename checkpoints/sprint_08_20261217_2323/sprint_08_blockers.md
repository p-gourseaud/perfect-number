# Rapport de blocages — Sprint 08 (Cycle 34)

- **Horodatage** : `2026-12-17T23:21:06+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim. *(À l'issue du Sprint 08 : **`T1a`** passe à `sprints_bloques = 1` [`in-progress`, dernier sprint avant rotation au Sprint 09] ; **`T5`** reste `blocked` [`sprints_bloques = 2`, rotation activée au Sprint 07] ; **`T1b`** est livré côté Track B avec `sprints_bloques = 0`.)*

---

## Blocage 1 — `T1a (Track A) : Rollback automatique de OmegaSixRegimes.lean (maxRecDepth + 7 erreurs tactiques à l'expiration du budget)`

- **Sous-problème visé** : Formalisation de **T1a (`strategy/Strategy/Proofs/OmegaSixRegimes.lean`)** — Passe 1 de Kühnel (1949) sur les `220` paires de `five_primes_classification_k6` : Régimes 1–3 (`P.p ∈ {5, q₃, q₄}`), aboutissant à `five_primes_forces_euler_eq_q5_k6r : P.p = q₅` — statut **`[BLOQUÉ LEAN]`** *(DAG `[ESQUISSE COMPLÈTE]` dans `proofs_or_notes/track_b/t1a_modular_regimes_dag.md` + cas limites `[VÉRIFIÉ NUMÉRIQUEMENT]` dans `proofs_or_notes/scripts/sprint_08_t1a_edge_verify.py`)*.
- **Compteur de stagnation** : **`sprints_bloques = 1`** *(incrémenté `0 → 1` sur le Run #6 après réouverture modulaire de T1a ; **dernière chance au Sprint 09 avant rotation en `blocked`**)*.
- **Chaîne déductive atteinte** :
  1. Socle `strategy/Strategy/Proofs/OmegaSixBase.lean` (`2 458` l., `86` déclarations, `five_primes_classification_k6`, `powModK6`, `smoothListK6`, `stripPowK6`) **`[PROUVÉ LEAN]`**.
  2. DAG modulaire en 4 tranches `proofs_or_notes/track_b/t1a_modular_regimes_dag.md` **`[ESQUISSE COMPLÈTE]`**.
  3. Vérification exacte des cas limites Régime 1 (`6` hits `r = q` mod `q³`, `610` tuples `r ∈ {3, 5}`), Régime 2 (`7` paires `boundedPairsQ13K6`, `22` premiers `(13, 61, q₅)`, Sous-cas 2b `q₃ = 13, v₃ = 2`) et marge `Φ₅(w) < 2^45` dans `proofs_or_notes/scripts/sprint_08_t1a_edge_verify.py` (`exit 0`) **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  4. Rédaction de `> 1 019` lignes dans `strategy/Strategy/Proofs/OmegaSixRegimes.lean` (Slice 0 + Slice 1 Régime 1 quasi achevé), mais **supprimées par rollback hôte** suite à l'échec de compilation en fin de budget (`1 203 s`).
- **Point de rupture (le « mur »)** : **Non-respect de la taille de tranche (`> 1 019` l. non compilées vertes avant fin de budget `1 200 s`) + `12` erreurs exactes relevées dans `logs/lean_run_20261217_2300.log`** :
  1. **`5 × maximum recursion depth has been reached`** aux lignes `495:74, 497:74, 499:74, 501:74, 503:75` (évaluations `by decide` trop grosses sur les tables de paires / `checkR35PairK6R` / `checkRGe7EdgeK6R` non découpées en petits lots `≤ 30`).
  2. **Ligne `536:66`** : `Unknown identifier r`.
  3. **Lignes `960:29` et `968:29`** : échec `rewrite` sur `smoothListK6 [3, 5, P.p, q] ((P.p + 1) / 2) = false` (et `[3, 5, q, P.p]`) alors que le motif attendu utilisait `q₃` / `q₄` (`hp_eq : P.p = q₃` / `P.p = q₄` réécrit dans le mauvais sens).
  4. **Lignes `982:38` et `983:12`** : métavariable `0 < ?m.3027` et incompatibilité de types `hrm : r ∣ stripPowK6 m 12 ((q - 1) / 2)` attendu `r ∣ m` (ordre des arguments inversé sur `stripPowK6`).
  5. **Lignes `1008:38` et `1019:38`** : échec `rewrite` du motif `?a * (?b * ?c)` sur les buts `⊢ q * q ^ 2 ∣ (P.p - 1) * X` et `⊢ q * q ^ 2 ∣ (P.p + 1) * X` (normalisation `q ^ 2 = q * q` / `mul_dvd_mul` manquante).
- **Tentatives écartées** :
  - Empiler `> 1 000` lignes (Slice 0 + Slice 1 complet + certificats `decide` non découpés) avant d'avoir une première passe compilée verte à `0` erreur et `0` avertissement.
  - Lancer `by decide` sur des listes trop longues sans benchmark préalable via `lake env lean --stdin` (à la différence de Track B qui a benchmarké ses `4` lots `take 30` / `drop 30` en `7.73 s` sans aucun `maxRecDepth`).
- **Action suivante proposée** : **Sprint 09 — dernière chance sur T1a (`sprints_bloques = 1`)** avec discipline stricte :
  1. Écrire **exclusivement Slice 0 + Slice 1 (Régime 1 seul, `≤ 550` lignes)** en découpant tous les certificats `by decide` en lots de **`≤ 25–30` paires** (testés par sonde `lake env lean --stdin` avant insertion) et en appliquant les `4` correctifs tactiques exacts ci-dessus (`hp_eq.symm`, ordre `stripPowK6 2 12 ...`, `mul_dvd_mul hsub hqqX` avec `q * q = q ^ 2`).
  2. Valider **`lake env lean -DwarningAsError=true strategy/Strategy/Proofs/OmegaSixRegimes.lean`** + export dans `Strategy/Proofs.lean` + `lake build` dès la fin de Slice 1 (en laissant Slice 2–3 au Sprint 10 si moins de `8` min restent).
  3. Si un 2e échec consécutif survient sur T1a au Sprint 09 (`sprints_bloques = 2`), appliquer la **rotation immédiate (`blocked`)** et basculer Track A sur **T1b (`OmegaSixComplete.lean`, version paramétrée `~730` l., déjà benchmarkée à `7.73 s`)** ou **T2 (`OmegaSixLowerBoundTight.lean`)**.

---

## Blocage 2 — `T5 (Track B) : Statut blocked maintenu (EvenExponentsTight.lean — rotation activée au Sprint 07)`

- **Sous-problème visé** : Formalisation de nouvelles familles d'exposants pairs (Hagis–McDaniel cubique complet, `15 ≤ bigOmega n`, Kanold `e_q = 5 / 6 / 12`) dans `strategy/Strategy/Proofs/EvenExponentsTight.lean` — statut **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : **`sprints_bloques = 2`** *(statut **`blocked`** maintenu depuis la rotation du Sprint 07 ; piste non relancée au Sprint 08)*.
- **Chaîne déductive atteinte** :
  1. Socle existant `[PROUVÉ LEAN]` : `SteuerwaldExtended.lean` (`2 037` l.) et `EvenExponentsObstructions.lean` (`2 673` l., Brauer 1943 complet, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`, `13 ≤ Ω`).
  2. Scripts SymPy historiques (`sprint_05_trackC_t5_*.py`, `sprint_06_trackB_t5_audit.py`, `sprint_07_trackB_t5_verify.py`) sans sortie reproductible consolidée ni fiche DAG.
- **Point de rupture (le « mur »)** : Trois sprints consécutifs (Sprints 05–07) de réécriture de scripts monolithiques (`> 1 200` l.) sans aucune fiche DAG Markdown livrée sur disque (`reports/sprint_07_blockers.md`).
- **Tentatives écartées** : Réactiver T5 avant la clôture de la chaîne prioritaire `P1` (**T1a → T1b → T2 → T7**).
- **Action suivante proposée** : Maintenir **T5** en **`blocked`** ; ne le réouvrir qu'après clôture de Kühnel (**T1a/T1b**), avec périmètre strictement limité à `≤ 2` théorèmes et fiche DAG écrite avant tout script.
