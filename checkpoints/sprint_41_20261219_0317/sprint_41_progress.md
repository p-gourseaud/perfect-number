# Rapport d'avancement — Sprint 41 (Cycle 67)

- **Horodatage** : `2026-12-19T03:15+01:00` (`2026-12-19T02:15Z`)
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = a177c4a`, `checkpoint: sprint 40 (cycle 66) validated by lake build`)
- **Voies actives** :
  - **Track A** (Lean `xhigh`, formalisation `T24`) : [sprint_41_t24_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_t24_dag.md) + tentative [OmegaIndexLeTwoComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean) (interrompue au budget `1500 s` avec rollback `.lean` automatique) ;
  - **Track B** (Math+SymPy `xhigh`, préparation Sprint 42) : [sprint_41_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_trackB_dag.md) (`T25a` + `T25b`) et 4 scripts dans `proofs_or_notes/scripts/`.
- **Statut compilation Lean** : **ÉCHEC DE VALIDATION HÔTE sur `T24` — rollback `.lean` automatique** (`durée = 1503 s`, `A = 0`, `B = 3`, `C = 0`, journal `logs/lean_run_20261218_2009.log`). Le dépôt Lean reste intact au dernier commit vert `a177c4a` (`lake build` validé au Sprint 40 : `7 845` jobs, `66` modules dans `Strategy.Proofs`, `0` `sorry` nouveau — seuls les `2` `sorry` préexistants sur [OddPerfect.lean:16](file:///home/pg/projects/perfect-number/PerfectNumber/OddPerfect.lean#L16) et [EvenPerfect.lean:70](file:///home/pg/projects/perfect-number/PerfectNumber/EvenPerfect.lean#L70)).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau module `.lean` committé ni validé par `lake build` au Sprint 41 (`0` théorème ajouté à `Strategy.Proofs`)**.
  - La piste **`T24`** (`strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean`) a atteint environ `2 455+` lignes avant l'expiration du budget `1500 s`, puis a échoué à la validation hôte sur `4` erreurs locales de tactiques (`ll. 2113, 2117, 2236, 2455`) et `1` avertissement `unusedSimpArgs` (`l. 2224`) dans `Slice 6–7` (`alpha_five_omega_index_eq_two_abc_bound` / `case3`/`case4`).
  - Par règle d'intégrité hôte, `strategy/Strategy/Proofs/OmegaIndexLeTwoComplete.lean` a été supprimé (rollback automatique vers `a177c4a`). Le statut de `T24` passe à **`[BLOQUÉ LEAN]`** (`in-progress`, `sprints_bloques = 1`, sous le seuil de rotation `2`).
  - *Règle anti-hallucination* : les sondes `lake env lean --stdin -DwarningAsError=true` de Track B (`T25a`, `T25b`) n'étant ni écrites dans `strategy/Strategy/Proofs/` ni validées par `lake build` + `proof-auditor`, elles sont strictement classées en Sections 2 et 3 ci-dessous (`[VÉRIFIÉ NUMÉRIQUEMENT]` / `[ESQUISSE COMPLÈTE]`), et **non** en `[PROUVÉ LEAN]` du dépôt.

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (arithmétique exacte `int` / `Fraction` / `SymPy`, zéro `float`) :
  - [sprint_39_trackB_t24_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_39_trackB_t24_exact_verify.py) (re-vérifié par Track A lors de la conception de `sprint_41_t24_dag.md` : `exit 0`, `0.086 s`, `6/6` batteries PASS, zéro `float`, `5 895` paires exactes sur `(3*q₀ - 2)^2 - 16`, `0` exception) ;
  - [sprint_41_trackB_t25_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_exact_verify.py) (`exit 0`, `0.936 s`, `4/4` batteries PASS, auto-audit AST `0` `float`) : valide les inégalités exactes `N = 24` de `T25a` (`LockCEoOneGOneVoletADeep`) et les chaînes de `254` arêtes (`max_p = 305 771 < 310 000`) de `T25b` (`KanoldUniformExponentsV3`) ;
  - [sprint_41_trackB_t25a_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25a_lean_probe.py) : sonde `--stdin -DwarningAsError=true` (`1 290` l., `7` thms publics, `0 sorry`, `0 instance`, `exit 0` en `12.46 s`, `7/7` `#print axioms` = `[propext, Classical.choice, Quot.sound]` rapporté par Track B — à re-vérifier via `lake build` en Track A) ;
  - [sprint_41_trackB_t25b_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25b_lean_probe.py) : sonde `--stdin -DwarningAsError=true` (`1 154` l., `9` thms publics, `100 % ℕ / ZMod`, `0 sorry`, `0 instance`, `exit 0` en `8.90 s`, `9/9` `#print axioms` = `[propext, Classical.choice, Quot.sound]` rapporté par Track B — à re-vérifier via `lake build` en Track A) ;
  - [sprint_41_trackB_t24_v9_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t24_v9_lean_probe.py) : variante `V9` (`3 072` l.) de la sonde `T24` intégrant `assembly_v9_omega_index_ge_three_and_verrou_c_bridge`.
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** ([sprint_41_trackB_t25_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_41_trackB_t25_scout.py)) :
  - **Kanold `e_q = 6` (`M^{12}`, `2e+1 = 13`) sans Pocklington multi-étages + séparation `P.p ≠ 13`** : sur `13 ∈ P.m.primeFactors`, la chaîne zéro-branchement `13 → {264031, 1803647} → 131 → 79` bloque à `5/14` pour `r ≤ 600 000` (`Φ₁₃(79)` sans diviseur premier `≤ 600 000`) ; sur `P.p = 13`, `7 ∣ (13+1)/2` donne `Φ₁₃(7) = 16148168401 ≡ 1 [4]` (premier) sans borner `α`.
  - **Réciprocité `Φ₅` sur `D * q = p^2 ± p + 1` (`p^2 ∣ Φ₅(q)`) pour fermer `S_1^s` / `α = 5, p % 3 = 2`** : `D^4 Φ₅(q) ≡ Φ₅(D) ± p(D^3 + 2D^2 + 3D + 4) (mod p^2)` ne donne que `D ≫ p^{1/4}` (`q ≪ p^{7/4}`), insuffisant face à la borne *abc* `q > p^{97/102}`.

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **DAG Track A préservé pour reprise immédiate de `T24` — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** :
  - [sprint_41_t24_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_t24_dag.md) : plan atomique complet en `11` tranches (`Slice 0`–`Slice 10`, `1` `@[expose] def` `pureVPreimagesValSum` + `11` théorèmes publics, ponts `V8` & `V9`, fermeture `100 %` de `omega P.index ≤ 2` tous `P.α ≥ 1` sous 4 variantes *abc*, zéro `Poly = 0`, Split-Miracle `P.α = 5 ∧ P.p % 3 = 2`, kill quadratique `(3*q₀ - 2)^2 - 16`).
- **Deux nouveaux DAGs Track B prêts à formaliser — `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** ([sprint_41_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_41_trackB_dag.md)) :
  1. **`T25a` (`strategy/Strategy/Proofs/LockCEoOneGOneVoletADeep.lean`, `~1 290` l., `3` tranches, `7` thms publics, `0 Poly = 0`, coût `B` nul)** :
     - Élimination `100 % ℕ` de `P.s = 1` à `P.α = 1, e₀ = 1, g = 1` (tout `ω(d) ≥ 1`, via `q₀(q₀+1) = 2(v-1)(v+1)`) + `q₀ = 3 ∨ q₀ % 12 = 11` ;
     - Borne `100 % ℕ` pur-`v` `∑_{r ∉ d.pf} v_{q₀}(σ(r^(2e_r))) ≤ 1` (via `NagellLjunggren` + `15/16`) forçant un préimage `q₁ ∈ d.pf` (`2 ≤ e₁` si `q₀ ≠ 3`) ;
     - Fermeture **`100 %`** sous `EffectiveABC` seul à `N = 24` (`rad(d) < K(1/24)^33`) de `ω(d) = 3, e₀ = 1, q₀^2 ∣ σ(q₁^(2e₁))` (`g = 1` tous `e₁, e₂ ≥ 1` et `g ≥ 1` dès `2 ≤ e₁`), et pont `AssemblyStatusV9` forçant la scission `1 + 1` de `q₀` sur `ResLockCOmegaGe3G1V9`.
  2. **`T25b` (`strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean`, `~1 154` l., `9` thms publics, `100 % ℕ / ZMod`, `0 ℝ`, zéro Pocklington)** :
     - `3` nouvelles classes infinies (`mod 35 = 17` → `5, 7, 11, 43, 71 ∈ P.m.pf`, `mod 25 = 12` / `5^w` → `5, 11, 71 ∈ P.m.pf`, `mod 51 = 25` → `3, 1871, 34511 ∈ P.m.pf ∧ 17 ∣ n`) ;
     - `5` nouvelles contradictions uniformes complètes **`e_q ∈ {25, 31, 34, 49, 62}`** (`M^{50}, M^{62}, M^{68}, M^{98}, M^{124}`) en `254` arêtes (`max_p = 305 771`, schéma `List ℕ` anti-`maxRecDepth`), qui porteront le total Axe 3 de `11` → `16` exposants éliminés une fois formalisées.
- **Murs ouverts demeurant `[CONJECTURE / NON PROUVÉ]`** : `K_d < omega P.index` en Volet B (`V9`), barrière `S_1^s` (`P.p % 12 = 1`) en Volet A Verrou B, scission `1 + 1` résiduelle sur `ResLockCOmegaGe3G1V9` (`ω(d) = 3, e₀ = 1, g = 1`), feuille Axe 4 `C1 / C2(2d-iii, e_t = 1)` sous `5/8`, et exposants premiers `e_q ∈ {6, 8, 9, 11, 14, 15}` (voir [sprint_41_blockers.md](file:///home/pg/projects/perfect-number/reports/sprint_41_blockers.md)).

---

## 4. Gain réel par rapport au sprint précédent

- **Solde Lean net** : **`+0` module / `+0` ligne Lean committée** (`66` modules, `7 845` jobs inchangés suite au rollback `.lean` de `T24`).
- **Gain préparatoire concret (préservé sur disque)** :
  - **Diagnostic exact sur `T24`** : le DAG `sprint_41_t24_dag.md` (`11` tranches) et le log `logs/lean_run_20261218_2009.log` isolent exactement les `4` erreurs locales (`ll. 2113, 2117, 2236, 2455`) et la cause racine (fichier unique de `~3 060` lignes trop volumineux pour un seul budget `1500 s` : **scission en 2 modules** recommandée au Sprint 42).
  - **Pipeline Sprint 42 doublement alimenté par Track B** : `T25a` (`1 290` l., sonde `--stdin` `12.46 s`) et `T25b` (`1 154` l., sonde `--stdin` `8.90 s`) sont compacts, rapides à compiler et immédiatement formalisables en Track A, tout en ayant rapidement falsifié deux pistes impasses (`e_q = 6` sans Pocklington et réciprocité `Φ₅` sur `D * q = p^2 ± p + 1`).

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 42)** :
  1. **Priorité 1 (`T24`, `sprints_bloques = 1` — dernière chance avant rotation)** : finaliser `T24` en le **scindant en deux passes/modules courts** (`≤ 1 600` l. chacun) ou en reprenant `sprint_41_trackB_t24_v9_lean_probe.py` avec les correctifs exacts sur `ll. 2113, 2117, 2224, 2236, 2455` afin de boucler bien sous `1500 s` ;
  2. **Priorité 1 bis (rapide, haut rendement, `< 15 s` chacun en sonde)** : formaliser **`T25a`** (`LockCEoOneGOneVoletADeep.lean`, `~1 290` l.) et **`T25b`** (`KanoldUniformExponentsV3.lean`, `~1 154` l.) dès que `T24` est sécurisé (ou en premier si arbitrage vitesse pour garantir un sprint vert avant clôture `T24`).
- **Track B (Sprint 42)** : attaquer la scission `1 + 1` résiduelle de `ResLockCOmegaGe3G1V9` (`ω(d) = 3, e₀ = 1, g = 1`, post-`T25a`), préparer une synthèse `V10` (si `T24 + T25a + T25b` atterrissent), et explorer des réductions indépendantes de `ω(d)` borné ainsi que la feuille Axe 4 `C1 / C2(2d-iii, e_t = 1)`.
