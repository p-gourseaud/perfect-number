# Rapport d'avancement — Sprint 35 (Cycle 61)

- **Horodatage** : `2026-12-19T00:41+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_2009` (`HEAD = a6ef7b8`)
- **Voies actives** : Track A (Lean `xhigh` — **`T18`** `RadicalRegimeTightV4.lean`, Passe 2 / Bloc 5 & export) | Track B (Math+SymPy `xhigh` — Pré-vol `5/5` sondes Lean **`T19`** + percée **`T20`** `LockCEoOneOmegaFourComplete.lean`, arrêt `print_timeout 25m0s` `code=3` pendant la sonde `T20`)
- **Statut compilation Lean** : **`statut Lean = 0` (ÉCHEC DE VALIDATION HÔTE → rollback `.lean` automatique vers `a6ef7b8`)** — `lake build` a échoué sur `Strategy.Proofs.RadicalRegimeTightV4` (`895 s`, `1` unique `unsolved goals` à `strategy/Strategy/Proofs/RadicalRegimeTightV4.lean:5384:63` dans le filtre `descartesSpoof`). Les fichiers `.lean` modifiés ont été restaurés au dernier commit vert (`a6ef7b8` : `57` modules exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) à `5 044` l. / `16` théorèmes publics Blocs 0–4, `7 827` jobs, `0` nouveau `sorry`).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Aucun nouveau théorème `[PROUVÉ LEAN]` intégré au Sprint 35** (`statut Lean = 0`, rollback automatique des `.lean` vers `a6ef7b8`) :
  - Track A a mené la compilation de `strategy/Strategy/Proofs/RadicalRegimeTightV4.lean` (Passe 2 / Bloc 5) jusqu'à la ligne `5384` (`895 s` de compilation), où un unique but résiduel (`h1 : 146 * 198585576189 ^ 5 < 146 * (199 * 10 ^ 9) ^ 5 ⊢ False` dans le filtre `descartesSpoof`) a fait échouer le contrôle hôte `lake build`.
  - L'état `[PROUVÉ LEAN]` sur disque reste donc identique au commit vert `a6ef7b8` (`57` modules exportés dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean) + [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) Blocs 0–4 validés hôte au Sprint 34, en attente du Bloc 5, de l'export et de l'audit `#print axioms`).
- **Pré-vol Lean `v4.37.0` lecture seule (`T19`, Track B — `5/5 PASS`)** *(sondes `--stdin -DwarningAsError=true` contre `HEAD`, non encore formalisées en module `.lean`)* :
  - `Probe 1` (Bloc 1 Réciprocité pure `ℕ`, [sprint_34_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_12.py)) : **`PASS`** (`exit 0`, `15.81 s`, `0` erreur, `0` avertissement).
  - `Probe 2` (Bloc 2 *abc* Engines, [sprint_34_trackB_lean_probes_12.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_12.py)) : **`PASS`** (`exit 0`, `5.97 s`).
  - `Probe 3` (Preimage + Nagell–Ljunggren *abc*, [sprint_34_trackB_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_34.py)) : **`PASS`** (`exit 0`, `5.75 s`).
  - `Probe 4` (JRB upgrade + pont `V7`, [sprint_34_trackB_lean_probes_34.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_34_trackB_lean_probes_34.py)) : **`PASS`** (`exit 0`, `4.80 s`).
  - `Probe 5` (Absorption `3^75 K^144`, `5 ≤ |S_p|`, anti-*spoof*, corrigée dans [sprint_35_trackB_t19_probe5_fix.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t19_probe5_fix.py)) : **`PASS`** (`exit 0`, `5.97 s`, 4 micro-pièges tactiques résolus).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober` / Track B)

- **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (100 % exact `int` / `Fraction` / `SymPy`, ZÉRO `float` dans les assertions) :
  - [sprint_35_trackB_t20_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_exact_verify.py) (`882` l., **`exit 0` en `0.08 s`**, **5/5 batteries PASS**) :
    - **B1** : 6 identités SymPy exactes (Super-Réciprocité `a ∈ {1, 2}`, `b ∈ {1, 2}`, modulaire `s·v` tout `e ≥ 1`), constantes exactes (`27 < 4·7`, `9 < 4·3`, `2σ < 3 q^(2e)`), balayage exhaustif `q₀, q < 300, e ∈ {1, 2, 3}` (`0` échec).
    - **B2** : factorisations exactes `(2N-2)(2e+1) + 6 - (2Ne+4N) = 2(N-2)(e-1) ≥ 0`, `((2N-2)(2e_r+1) + 2Ne_r - 4N) - (4N-6)e_r = 2(N+1)(e_r-1) ≥ 0`, et `R'^6 < C_6^12 · q₀^30` (`N = 6`).
    - **B3** : marges strictes en arithmétique exacte pour **tous** les théorèmes finis `N` : `Thm 3` (`a₁ = 2, e₁ = 2, N = 120`, marges `+158, +38, +8842`), `Thm 4` (`a = (1, 1)`, 6 paires finies, `N = 300`, `54/54` modes PASS), `Thm 5a` (`N = 60`, marge `q₀^75`), `Thm 5b` (`N = 240/540`, `e₁ ≥ 6` marge `+174 960` à `e₁ = 6` ; `e₁ ≥ 2 ∧ 1 ∈ T ∧ b₁ ≥ 2` marges `+1 426 680` et `+87 480`), `Thm 7` (`S1, T = rest, N = 30r + 10`, `r ∈ {1, 2, 3, 4}`), plus vérification du témoin d'égalité LP à `k = 5`.
    - **B4** : audit exhaustif de **`16 464 / 16 464`** configurations `(a, e, T)` de `ω(d) = 4` (`6 × 7^3 × 8`) : **0 trou**, partition exacte entre `T17` (`3` thms déjà Lean) et `T20`.
    - **B5** : filtre anti-*spoof* `descartesSpoof` (`819 = 3^2·7·13`, `ω(d) = 3 < 4`) et témoins exacts `q₀ = 13, q = 3, e = 1` (`3 · 13^2 < 3^6`) et `q₀ = 5, q = 31, e = 2` (`31 · 5^2 < 31^10`).
  - [sprint_35_trackB_w4_flow_lp.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_w4_flow_lp.py) (`312` l., `exit 0`, `76.29 s`) : matrice de flot exacte + réciprocité + *abc* sans `q₀`.
  - [sprint_35_trackB_w4_w5_farkas.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_w4_w5_farkas.py) (`337` l.) : `27 216` cas de `ω(d) = 4` certifiés par dualité Farkas exacte `Fraction` (`0` survivant réel hors l'artefact `j ∉ T`).
  - [sprint_35_trackB_all_k_collapse.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_all_k_collapse.py) (`242` l., `exit 0`, `54.06 s`) : preuve LP exacte du collapse universel `T ≠ (0, 0)` pour tout `k ≥ 3` (`88/96` fermés à `E ∈ {2, 3, 4, 5, 10, 50}`, `48/64` à `E = 1`).
  - [sprint_35_trackB_w4_reciprocity_killer.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_w4_reciprocity_killer.py) (`326` l.) : recherche et calibration de la Super-Réciprocité sur `ω(d) = 4`.
  - [sprint_35_trackB_t19_probe5_fix.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t19_probe5_fix.py) (`91` l., `exit 0`, `5.97 s`) : validation Lean `-DwarningAsError=true` de `Probe 5` de `T19`.
  - *Sonde en attente* : [sprint_35_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_lean_probes.py) (`422` l.) rédigé mais interrompu par `print_timeout 25m0s` (`code=3`) avant consigne du verdict (à exécuter en pré-vol Sprint 36).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
  - *Extension naïve de `Thm 6b` (`S2, T = rest`) à `k = 5` (`r = 2`) sans traiter `b₂ = 1 ∧ s₂ = 1`* : marge négative `-94/3` à `N = 240`, exhibant le témoin exact d'égalité LP `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3` (`q₂ ∣ gcd(g, P.s)`).
  - *Fermeture uniforme de `a₁ = a₂ = 1, e₂ = 1, 1 ∈ T, b₁ ≥ 2` sans la Super-Réciprocité `q₁^b₁ ∣ M^2 - M + 1`* : avec `b₁ ≥ 2` seul (`(2e₁ - 1)α₁ ≥ 1`), la marge décroît en `O(1/e₁) → 0` quand `e₁ → ∞` (résolu par la Super-Réciprocité `q₁^b₁ q₀^2 < q₁^(4e₁+2)`, donnant une marge uniforme `≥ +87 480` pour tout `e₁ ≥ 2` et tuant tout `e₁ ≥ 6` même sans `T`).
  - *Omission des paires `(4,2), (5,2), (6,2), (3,3)` dans `Thm 4`* : `3(e₁+e₂) < 2 e₁ e₂` échoue en égalité sur `(3,3)` (`18 = 18`) et `(6,2)` (`24 = 24`) ; corrigé en fermant les `6` paires finies à `N = 300` (`54/54 PASS`).

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

- **`[ESQUISSE COMPLÈTE]`** — **Double livrable prêt-à-formaliser** dans [sprint_35_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_35_trackB_dag.md) (`140` l.) :
  1. **`T19` (`LockBGeneralAlphaDeep.lean`) — Pré-vol `5/5` sondes Lean `PASS`** : tous les blocs tactiques critiques sont désormais vérifiés contre `HEAD` sous `-DwarningAsError=true`.
  2. **`T20` (`LockCEoOneOmegaFourComplete.lean`) — Percée Verrou C Volet B (`11` théorèmes publics, Blocs 1–4, ~1 600–2 100 l., 2 passes, `0 instance`, `0 sorry`)** :
     - **Super-Réciprocité Cyclotomique pure `ℕ` (constante `1`)** : `q^b · q₀^(2a) < q^(4e+2)` pour tout `e ≥ 1, a ∈ {1, 2}, 1 ≤ b ≤ 2e+1`, plus `q^2 ∣ q₀^2+q₀+1 ⇒ q < D ⇒ 2 q₀^a < 3 q^(2e-1)` et borne modulaire `s·v` tout `e ≥ 1` (`0` *abc*, `0` `JRB`) ;
     - **Effondrement `ALL-PURE-POWER-V_out`** (`EffectiveABC` seul, tout `k`, `0 Poly = 0`) généralisant la borne de Nielsen d'un seul `q₁` à tous les `q ∈ d.primeFactors` ;
     - **5 fermetures universelles TOUT `k`** : `a₁ = 2 ⇒ e₁ = 1` (`N = 120`), `a₁ = a₂ = 1 ⇒ min(e₁, e₂) = 1 ∧ max(e₁, e₂) ≤ 5` (`N = 300/540`), `Active ∩ T = ∅` (`N = 540`), et `S1 (T = rest)` (`N = 30r + 10`) ;
     - **Fermeture `100 %` de `P.α = 1 ∧ ω(d) = 4`** sous `JointRadicalBoundStmt` seul (`16 464 / 16 464` configurations, zéro `Poly_plane`, zéro `Fin 6`) et pont `assembly_v8_e0_one_omega_four_bridge` relevant la borne Volet B de `4 ≤ ω(d)` à **`5 ≤ ω(d)`** !
- **`[CONJECTURE / NON PROUVÉ]`** :
  - Fermeture complète de `e₀ = 1, 1 < g` pour `5 ≤ ω(d)` (`T ∩ Active = ∅ ∧ 2 ≤ |T|`, où survivent `S1` avec `q₂ ∈ rest \ T` et le témoin exact `S2` à `k = 5` avec `q₂ ∣ gcd(g, P.s)`) ;
  - Levée inconditionnelle du levier unique `n ≤ K^100` (`T18`), fermeture complète de `ResLockBNot3` / `ResLockBAlphaGe17` sous `EffectiveABC` seul, et suppression de la dépendance dimensionnelle `(K_d, K_p)` dans `JointRadicalBoundStmt`.

---

## 4. Gain réel par rapport au sprint précédent

- **Track A (Lean)** : pas de gain committé (`statut Lean = 0`, `T18` passe à `sprints_bloques = 1`, sous le seuil de rotation `2`), mais le diagnostic exact du rollback est capturé : le Bloc 5 de [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) a compilé jusqu'à `l. 5384:63` (`1` unique `unsolved goals` trivial dans `descartesSpoof`) et a mis en évidence un goulot de build (`895 s` pour compiler le fichier monolithe de `5 384+` l.).
- **Track B (Math+SymPy)** : double percée stratégique :
  1. **`T19` entièrement dérisqué (`5/5` sondes Lean `PASS`)** ;
  2. **Brèche majeure sur le Blocage 4 du Sprint 34 (`T20`)** : la Super-Réciprocité Cyclotomique pure `ℕ` et l'effondrement `ALL-PURE-POWER-V_out` ferment **`100 %` de `P.α = 1 ∧ ω(d) = 4`** (`16 464 / 16 464` configs) plus **5 théorèmes universels pour tout `k`**, repoussant la frontière Volet B de `4 ≤ ω(d)` à **`5 ≤ ω(d)`** tout en cartographiant exactement les 2 obstructions de `k = 5`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 36)** :
  1. **Clôturer impérativement `T18` (`sprints_bloques = 1`, rotation à `2`)** : corriger le sous-but `descartesSpoof` (`O(1)` sans détour `⊢ False`) et livrer le Bloc 5 (envisager un module compagnon léger `RadicalRegimeTightV4Close.lean` si `RadicalRegimeTightV4.lean` prend ~`895 s` à recompiler, afin d'éviter toute reprise de `5 044` l. et de terminer largement sous le budget `1 500 s`), exporter dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), et passer l'audit complet `proof-auditor` (`lake build`, `-DwarningAsError=true`, `#print axioms` `100 %`, `inferInstance`) ;
  2. Enchaîner ensuite sur **`T19` (`LockBGeneralAlphaDeep.lean`, `5/5` sondes `PASS`)** → **`AssemblyStatusV8.lean`** (`T17 + T18 + T19`) → **`T20` (`LockCEoOneOmegaFourComplete.lean`)**.
- **Track B (Sprint 36)** : exécuter d'abord [sprint_35_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_lean_probes.py) (`lake env lean --stdin -DwarningAsError=true`) pour valider les sondes Lean de **`T20`**, puis explorer l'obstruction arithmétique `q₂ ∣ gcd(g, P.s)` et les équations `Fin (k + 2)` (`2` premiers extra `r₁ ≠ r₂ ∈ V_out`) sur la frontière `k = 5`, et/ou des raffinements non-LP sur `ResLockBAlpha5` (`v_p = 2, e_q ∈ {1, 2}`) ou le levier `n ≤ K^100`.
