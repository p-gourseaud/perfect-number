# Rapport d'avancement — Sprint 08 (Cycle 34)

- **Horodatage** : `2026-12-17T23:21:06+01:00`
- **Branche** : `exp/swarm-oddperfect-run6` (base `edb04fa`, durée `1 203 s`, `A=0, B=0, C=0`)
- **Voies actives** : Track A (Lean `xhigh`, **T1a — reprise modulaire `OmegaSixRegimes.lean`**) | Track B (Math+SymPy `xhigh`, **T1b — `OmegaSixComplete.lean`**)
- **Statut compilation Lean** : **`statut Lean=0` (ROLLBACK `.lean` AUTOMATIQUE)** — `lake build` sur le dépôt de base est vert (`7 607` jobs, 0 avertissement hors les 2 `sorry` ouverts de `PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`), mais la vérification ciblée du nouveau fichier `strategy/Strategy/Proofs/OmegaSixRegimes.lean` (Track A) a échoué (`12` erreurs de compilation aux lignes `495–503`, `536`, `960`, `968`, `982–983`, `1008`, `1019`, journal `logs/lean_run_20261217_2300.log`). Conformément au protocole hôte, `OmegaSixRegimes.lean` a été supprimé (rollback `.lean` automatique vers `edb04fa`) tandis que `PROGRESS.md`, les scripts et la fiche DAG dans `proofs_or_notes/` ont été intégralement préservés.

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau théorème `[PROUVÉ LEAN]` conservé sur ce sprint (`statut Lean=0`)** :
  - L'essai de formalisation de **T1a** (`strategy/Strategy/Proofs/OmegaSixRegimes.lean`, `> 1 019` lignes rédigées en une seule passe) a été **annulé par rollback automatique** après échec de la vérification ciblée (`5` erreurs `maximum recursion depth has been reached` aux l. `495, 497, 499, 501, 503`, `1` identifiant inconnu `r` l. `536`, `2` échecs `rewrite` sur `smoothListK6` avec `hp_eq : P.p = q₃ / q₄` l. `960, 968`, `2` erreurs d'arguments sur `stripPowK6` l. `982–983`, `2` échecs `rewrite` sur `q * q ^ 2 ∣ (P.p ± 1) * X` l. `1008, 1019`).
  - **Socle intact (`edb04fa`)** : `lake build` = **`7 607` jobs verts**, `9/19` `Assumptions` déchargés, **`28` modules `Strategy.Proofs`** compilés sans `sorry` (dont **T3 `LockCStrataTight.lean`**, **T4 `LockBTightBounds.lean`** et **T6 `RadicalRegimeTight.lean`** `rad(n)^62 < n^39`), `0` primitive interdite hors les 2 conjectures ouvertes.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

### 2.1 Track A — Audit des cas limites de T1a (`OmegaSixRegimes.lean`)
- **Script exact (`int`/`Fraction`, zéro `float`)** : [`proofs_or_notes/scripts/sprint_08_t1a_edge_verify.py`](../proofs_or_notes/scripts/sprint_08_t1a_edge_verify.py) (`339` lignes, exécuté avec `PYTHONDONTWRITEBYTECODE=1 python3 -B` → **`exit 0`**, verdict **`[VÉRIFIÉ NUMÉRIQUEMENT]`**) :
  1. **Régime 1 (`181` paires, `r = q` mod `q³` et `r ∈ {3, 5}`)** : exactement `6` hits `r = q` (`(13, 53)`, `(17, 101)`, `(17, 509)`, `(19, 37)`, `(19, 113)`, `(31, 61)`), tous exclus mod `q³` (`p^q mod q^3 ∉ {1, q^3 - 1}`), et les **`610`** tuples `(paire, p éligible, r ∈ {3, 5})` passent la condition `(1 < remA ∧ 1 < remB) ∨ 7 ∣ remA ∨ 7 ∣ remB`.
  2. **Régime 2 (`boundedPairsQ13K6` sous `4 ≤ v₃` & Sous-cas 2a/2b)** : exactement `7` paires survivantes `q₄ ∈ [47, 53, 59, 61, 67, 71, 73]`, `5` triplets explicites 2a (`(13, 47/53/59, 61)`, `(13, 61, 97)`, `(13, 73, 1801)`) tous tués par un témoin killer `≤ 2400`, et tous les `22` premiers `q₅ ∈ [67..175]` pour `(13, 61, q₅)` tués (témoin max `167 ≤ 2400`). En Sous-cas 2b (`q₃ = 13, v₃ = 2`), seuls `q₄ ∈ [17, 19, 23, 29, 31]` survivent (`q₄ = 31` vide car `max_q5 = 33` ; `0` `Φ₃(q₅)` friable pour `q₄ ∈ {17, 19, 23, 29}`).
  3. **Marge `Φ₅(w) < 2^45` (`w ≤ 2400`)** : vérifiée sur les `29/29` triplets du Régime 2a (témoin max `631`) et sur `36/38` triplets finis du Régime 3 `v₅ = 2` (témoin max `167` ; les `2` restants `(23, 29, 31, p=29)` et `(29, 31, 83, p=29)` échouent la parité `v₃`).

### 2.2 Track B — Vérification exhaustive, réfutations & benchmarks Lean pour T1b (`OmegaSixComplete.lean`)
- **Script exact (`int`/`Fraction`, zéro `float`, + sondes Lean `--stdin`)** : [`proofs_or_notes/scripts/sprint_08_trackB_t1b_verify.py`](../proofs_or_notes/scripts/sprint_08_trackB_t1b_verify.py) (`739` lignes, `exit 0`, journal `logs/lean_run_20261217_2300_sprint_08_trackB.log`) :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]` — Fermeture exacte des `181` paires du Régime 4 (`P.p = q₅`)** :
    - Correspondance `1:1` vérifiée avec les tables de `OmegaSixBase.lean` (`79` non bornées = `(11, 13)` + `8` `unboundedPairsQ13K6` + `70` `unboundedPairsGe17K6` ; `102` bornées = `10` `boundedPairsQ13K6` + `92` `boundedPairsGe17K6`).
    - **`0 / 79` survivant** sur les non bornées (`(2, 4, 2, 2)` sur `q₃ ≤ 13`, `(8, 6, 4, 2)` sur `Ge17` via `8 ≤ v₃` et `4 ≤ v_{q₃}`, `(8, 2, 4, 2)` sur `(17/19/23, 31)`, et `q₅ ≤ 213` sur `(29, 31)` en `v₅ = 2`).
    - **`0 / 102` survivant** sur les bornées + `(29, 31, 213)` : double contrôle `smooth4UpToK6C` == force brute exact (`140 + 1 807` produits friables, max `88` sur `(17, 257, 65535)`, `349` candidats `q₅`), sans aucun split `α = 1` vs `5 ≤ α`, grâce aux `4` témoins premiers `[1609, 3581, 24169, 35671]`.
    - Filtre `descartesSpoof` vérifié (`198585576189`, `ω = 6`, `5 ∤ N`, `22021 = 19^2 · 61` non premier).
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]` — `7` pièges détectés et corrigés avant toute formalisation Lean** :
    1. Borne naïve `(6, 6, 4, 2)` sur `unboundedPairsGe17K6` réfutée par `5` contre-exemples exacts : `(17, 229)`, `(17, 233)`, `(17, 239)`, `(17, 241)`, `(17, 251)` (`~1.999173 < 2`) → corrigée en `(8, 6, 4, 2)` (via `σ(3^6) = 1093 → 547 ∣ 1094`, `547 > 251`, min `~2.000027 > 2`).
    2. Borne naïve `(2, 2, 2, 2)` sur `q₃ ≤ 13` réfutée par `3` contre-exemples : `(13, 37)`, `(13, 41)`, `(13, 43)` (`~1.985640 < 2`) → corrigée en `(2, 4, 2, 2)` + cas `v₅ = 2 ⇒ (13, 31)` (`20191 / 10075 > 2`).
    3. Borne `(8, 2, 4, 2)` sur `(29, 31)` avec `v₅ = 2` réfutée (`~1.990474 < 2`) → fermée par `abundancy_upper_bound_exact_one_k6` donnant `q₅ ≤ 213` et `checkBoundedPairK6C (29, 31, 213) = true`.
    4. Faux positif `x^d ≡ 1 [MOD r]` quand `x % r = 1` (contre-exemple `(23, 47)`, `47^11 ≡ 1 [MOD 23]` mais `23 ∤ Φ₁₁(47)`) et absence de `r ∣ σ(q^(d-1))` dans la signature de `non_euler_has_killer_successor_k6` → corrigés via `non_euler_has_killer_with_dvd_k6c` exportant `q % r ≠ 1`.
    5. `List.range ((r - 1) / 2 + 1)` réfuté par sonde Lean (`maximum recursion depth has been reached` sur `(17, 257, 65535)`) → remplacé par `oddPrimeDivsK6C` (`fuel = 100`, `O(√m)`).
    6. Jeu incomplet de `3` témoins `[1609, 3581, 24169]` réfuté par le survivant `(23, 59, 269)` (seconde arête `r = 59, d = 29` pour `x = 5`) → fermé par l'ajout du 4e témoin `35671 ∣ Φ₂₉(5)`.
    7. Marges entières `smoothListK6` (`< 2^45`, `500×` de marge), `powModK6` (`d ≤ 32767 < 2^32`) et `smooth4UpToK6C` (`fuel = 20`, `lim ≤ 32768 < 2^20`) vérifiées.
  - **Benchmarks Lean `v4.37.0` (`lake env lean --stdin -DwarningAsError=true`, zéro `lake build`)** : visibilité publique vérifiée sur toutes les dépendances, et compilation combinée des `102` paires bornées (en `4` petits lots `by decide`) + `79` abondances + `(29, 31, 213)` + témoins `norm_num` en **`7.73 s` total** (`0` `maxRecDepth`, `0` `maxHeartbeats`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **Track B — T1b (`strategy/Strategy/Proofs/OmegaSixComplete.lean`) — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** :
  - Fiche DAG complète livrée : [`proofs_or_notes/track_b/sprint_08_trackB_dag.md`](../proofs_or_notes/track_b/sprint_08_trackB_dag.md) (`282` lignes).
  - Architecture modulaire ultra-compacte : **`4` tranches `≤ 220` lignes (`~730` lignes au total)**, `100 % ℕ`, zéro `ℝ`, zéro `ZMod`, zéro `orderOf`, zéro split `α = 1` vs `5 ≤ α`, zéro `instance`, zéro `maxRecDepth` :
    - **Slice 0 (`~210` l.)** : `8` témoins `norm_num`, `non_euler_has_killer_with_dvd_k6c`, complétude `smooth4UpToK6C` et `oddPrimeDivsK6C`, correction de `hasKillerEdgeK6C`.
    - **Slice 1 (`~170` l.)** : `contradiction_of_checkBoundedPairK6C`, `5` certificats `by decide` courts (`< 3 s` delta), fermeture des `102` paires bornées + `(29, 31, 213)`.
    - **Slice 2 (`~220` l.)** : certificats d'abondance + `regime4_unbounded_q11_q13_contra_k6c` + `regime4_unbounded_ge17_contra_k6c` (`79` paires non bornées).
    - **Slice 3 (`~130` l.)** : `regime4_euler_eq_q5_contra_k6c`, version paramétrée **`kuhnel_omega_ge_six_of_euler_eq_q5_k6c`** (compilable **immédiatement** avant même la fusion finale de T1a), décharge en `2` lignes de **`kuhnel_omega_ge_six : ∀ n, Odd n → Nat.Perfect n → 6 ≤ omega n`** dès T1a vert, et filtre anti-*spoof* `descartesSpoof_kuhnel_complete_filter`.
- **Track C** : non activée sur ce sprint (`pistes=2` : Track A + Track B uniquement).

---

## 4. Gain réel par rapport au sprint précédent

- **Recul contrôlé sur Track A (rollback propre)** : aucun code cassé ni dette laissée dans `Strategy.Proofs` (`7 607` jobs verts préservés) ; le diagnostic exact des `12` erreurs de `OmegaSixRegimes.lean` (en particulier les `5` `maxRecDepth` l. `495–503` et le glissement vers un fichier `> 1 019` l. non validé par tranche) et le script vérifié `sprint_08_t1a_edge_verify.py` isolent exactement ce qu'il faut corriger au Sprint 09.
- **Percée préparatoire décisive sur Track B (T1b débloqué)** : la dernière piste critique `P1` sans DAG (`T1b — OmegaSixComplete.lean`, Régime 4 + `kuhnel_omega_ge_six`) passe de `todo` brut à **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + benchmark Lean `7.73 s`**, avec `7` pièges réfutés à l'avance et une version paramétrée compilable sans attendre T1a.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 09)** : **Dernière chance avant rotation sur `T1a` (`OmegaSixRegimes.lean`, `sprints_bloques = 1`)** — **interdire** d'écrire `> 500` lignes d'un coup ; livrer et compiler **exclusivement Slice 0 + Slice 1 (`≤ 500` l., `checkR35`/`checkRGe7` découpés en sous-lots `by decide` de `≤ 30` paires pour éviter `maxRecDepth`)**, puis exporter et valider `lake build` avant toute tentative sur Slice 2–3 (alternative sans blocage si T1a coince : basculer Track A sur **T1b `OmegaSixComplete.lean`** Slice 0–3, déjà benchmarké à `7.73 s` en `~730` l.).
- **Track B (Sprint 09)** : Préparer le DAG vérifié de **`T7` (`strategy/Strategy/Proofs/AssemblyStatusV3.lean`)** intégrant les modules déjà prouvés **T3 (`LockCStrataTight`)**, **T4 (`LockBTightBounds`)** et **T6 (`RadicalRegimeTight`, `rad(n)^62 < n^39`)**, avec interfaces prêtes pour **T1b (`kuhnel_omega_ge_six`)** et **T2 (`GoalNoOddPerfectBelow (10^17)`)** et vérifications exactes + filtre anti-`IMP-12` / `descartesSpoof`.
