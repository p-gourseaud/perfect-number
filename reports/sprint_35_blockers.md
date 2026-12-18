# Rapport de blocages — Sprint 35 (Cycle 61)

- **Horodatage** : `2026-12-19T00:41+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans [state/backlog.md](file:///home/pg/projects/perfect-number/state/backlog.md) et réallouer l'essaim.
  - **Aucune rotation déclenchée au Sprint 35** : **`T18`** passe de `sprints_bloques = 0` à **`sprints_bloques = 1`** (rollback `.lean` automatique sur 1 unique sous-but non résolu à `l. 5384:63` ; **dernier sprint avant rotation** au Sprint 36), **`T19`** reste `todo` (`sprints_bloques = 0`, pré-vol `5/5` sondes Lean `PASS`), et **`T20`** entre en `todo` (`sprints_bloques = 0`, DAG complet + `5/5` batteries exactes PASS).
  - Seule la piste historique **`T5`** demeure archivée en `blocked` (`sprints_bloques = 2`, depuis le Sprint 07).

---

## Blocage 1 — `T18 (Passe 2 — [BLOQUÉ LEAN]) : Rollback sur 1 sous-but non résolu (l. 5384:63) & temps de build monolithe (895 s) dans RadicalRegimeTightV4.lean`

- **Sous-problème visé** : finaliser le **Bloc 5** de **`T18`** (parfaits pairs `33 550 336 < n` & optimalité duale `8 589 869 056`, certificats LP `ℚ`, filtre `descartesSpoof` `> 146×`), exporter `public import Strategy.Proofs.RadicalRegimeTightV4` (et éventuel module compagnon) dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), et passer l'audit indépendant `proof-auditor` (`lake build`, `-DwarningAsError=true`, `#print axioms` `100 %` des théorèmes publics, `inferInstance`). Statut : **`[BLOQUÉ LEAN]`** sur la Passe 2 (`Blocs 0–4` déjà `[PROUVÉ LEAN]` à `a6ef7b8` ; Bloc 5 `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
- **Compteur de stagnation** : `sprints_bloques = 1` *(seuil de rotation : `2` — doit être clos au Sprint 36)*.
- **Chaîne déductive atteinte** :
  1. Blocs 0–4 de [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) (`5 044` l., `16` théorèmes publics, `0 sorry`, `0 instance`, validés par le contrôle hôte au Sprint 34, commit `a6ef7b8`) — **`[PROUVÉ LEAN]`** (export & `#print axioms` en attente).
  2. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (Batteries B5 & B6 : `33 550 336 < n` / `8 589 869 056`, certificats LP `ℚ`, anti-*spoof* `> 146×`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. Compilation du Bloc 5 au Sprint 35 réussie sur les ~340 lignes ajoutées jusqu'à la ligne `5384` avant l'arrêt sur l'unique but final du filtre `descartesSpoof`.
- **Point de rupture (le « mur »)** :
  - **Erreur Lean exacte (`lake build`, `Strategy.Proofs.RadicalRegimeTightV4`)** :
    `error: strategy/Strategy/Proofs/RadicalRegimeTightV4.lean:5384:63: unsolved goals` avec contexte `N = 198585576189`, `F = 3003 * 22021`, `hradN : radical N = 3480477`, `h104_F`, `h209_F`, `h50_F`, `h16384_N_viol`, `h1 : 146 * 198585576189 ^ 5 < 146 * (199 * 10 ^ 9) ^ 5 ⊢ False` (preuve par l'absurde ou fermeture `omega`/`linarith` inachevée sur une inégalité numérique triviale).
  - **Goulot de performance de build** : `RadicalRegimeTightV4.lean` (monolithe de `5 384+` l.) a mis **`895 s`** (~15 min, soit `60 %` du budget sprint `1 500 s`) à compiler lors du contrôle hôte, consommant la marge de correction itérative.
- **Tentatives écartées** : édition in-place d'un fichier de `5 044` l. suivie d'un `lake build` tardif sans marge pour corriger une erreur triviale sur les dernières lignes (leçon analogue à `IMP-11` / Sprint 32).
- **Action suivante proposée** : en Sprint 36 Track A (priorité absolue P1), **ne pas modifier [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean)** (déjà compilé en `.olean` en `a6ef7b8` !) — placer le **Bloc 5** (~300–350 l.) dans un module compagnon léger `strategy/Strategy/Proofs/RadicalRegimeTightV4Close.lean` (important `RadicalRegimeTightV4`, compilation en `< 30 s` !), fermer le filtre `descartesSpoof` directement par `norm_num` / `decide` sur les bornes explicites sans détour `⊢ False`, exporter les deux modules dans [Proofs.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs.lean), et exécuter l'audit complet `proof-auditor` (`-DwarningAsError=true`, `#print axioms` `100 %`, `inferInstance`) pour clore **`T18`** en un seul sprint.

---

## Blocage 2 — `T20 (Frontière Volet B Verrou C — [CONJECTURE / NON PROUVÉ]) : Survivants quadratiques à 5 ≤ ω(d) (e₀ = 1, 1 < g, T ∩ Active = ∅, 2 ≤ |T|) & timeout sonde Lean T20`

- **Sous-problème visé** : (a) mathématique : étendre la fermeture complète Volet B (`JointRadicalBoundStmt`, `e₀ = 1, 1 < g`) au-delà de `ω(d) = 4` vers **`ω(d) = 5`** et tout `k ≤ K_d` afin d'éliminer totalement `hResC_gt1_J` de `AssemblyStatusV7/V8` (`[CONJECTURE / NON PROUVÉ]`) ; (b) opérationnel : exécuter jusqu'à son terme la sonde Lean lecture seule [sprint_35_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_lean_probes.py) (`422` l.) pour `LockCEoOneOmegaFourComplete.lean` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`).
- **Compteur de stagnation** : `sprints_bloques = 0` (percée majeure au Sprint 35 : `100 %` de `ω(d) = 4` + 5 théorèmes universels tout `k` dans [sprint_35_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_35_trackB_dag.md)).
- **Chaîne déductive atteinte** :
  1. [LockCEoOneDeep.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoOneDeep.lean) (`T17`, `4 931` l., `20/20` `#print axioms` purs) : fermeture `100 %` de `e₀ = 1, g = 1` tout `k`, `g ≤ G₀` Cas B tout `k`, Cas A tout `k`, et `P.α = 1 ∧ ω(d) = 3` (`4 ≤ ω(d)`) — **`[PROUVÉ LEAN]`**.
  2. [sprint_35_trackB_t20_exact_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_exact_verify.py) (`exit 0`, `0.08 s`, `5/5` batteries PASS) + [sprint_35_trackB_w4_w5_farkas.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_w4_w5_farkas.py) (`27 216` cas certifiés Farkas `Fraction`) + [sprint_35_trackB_all_k_collapse.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_all_k_collapse.py) (`54.06 s`) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
  3. [sprint_35_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_35_trackB_dag.md) (`11` théorèmes publics) : Super-Réciprocité pure `ℕ` (constante `1`), collapse `ALL-PURE-POWER-V_out` (`EffectiveABC` seul, tout `k`), 5 fermetures universelles tout `k` (`a₁ = 2 ⇒ e₁ = 1`, `a₁ = a₂ = 1 ⇒ min(e₁, e₂) = 1 ∧ max(e₁, e₂) ≤ 5`, `Active ∩ T = ∅`, `S1 T = rest`), et fermeture `100 %` de `P.α = 1 ∧ ω(d) = 4` (`16 464 / 16 464` configs, relevant la borne Volet B à **`5 ≤ ω(d)`**) — **`[ESQUISSE COMPLÈTE]`**.
- **Point de rupture (le « mur »)** :
  - **Mathématique à `k ≥ 5`** : deux configurations survivent aux inégalités d'échelle `Fin (k+1)` + Super-Réciprocité + Flot dès `k = 5` (avec `T ∩ Active = ∅`, `2 ≤ |T|`, `2 β_{v,out} = 0`) :
    1. `S1` à `k ≥ 5` (`a₁ = 2, e₁ = 1, 1 ∉ T, T ⊊ rest, 2 ≤ |T|`) : un premier `q₂ ∈ rest \ T` peut porter tout `g = q₂^2` tandis que les premiers de `T` ont `α₃ = α₄ = 0`, échappant à `★_A_boost`.
    2. `S2` à `k = 5` (`a₁ = a₂ = 1, e₁ = e₂ = 1, b = (0, 1), s = (0, 1), T = {q₃, q₄}`) : **témoin exact d'égalité LP** `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3` réalisant `JRB + 2α₃ = JRB + 2α₄ = 2` (avec `q₂ ∣ gcd(g, P.s)` et `q₃^2 q₄^2 ∣ g`).
  - **Opérationnel** : `print_timeout 25m0s` (`code=3`) atteint par Track B avant l'obtention du verdict de [sprint_35_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_lean_probes.py).
- **Tentatives écartées** :
  - *Extension naïve de `Thm 6b` (`S2, T = rest`) à `k = 5` (`r = 2`) sans traiter `b₂ = 1 ∧ s₂ = 1`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : marge négative `-94/3` à `N = 240`, révélant le sommet d'égalité exact `α = (1/2, 2/3, 1/6, 1/6), γ_g = 4/3, σ_{s,2} = 2/3` (`q₂ ∣ gcd(g, P.s)`).
  - *Fermeture uniforme de `a₁ = a₂ = 1, e₂ = 1, 1 ∈ T, b₁ ≥ 2` sans Super-Réciprocité* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : marge en `O(1/e₁) → 0` quand `e₁ → ∞` (résolu par la Super-Réciprocité `q₁^b₁ q₀^2 < q₁^(4e₁+2)`).
  - *Omission des paires `(4,2), (5,2), (6,2), (3,3)` dans `Thm 4`* — **`[RÉFUTÉ + CONTRE-EXEMPLE]`** : égalité `3(e₁+e₂) = 2 e₁ e₂` sur `(3,3)` et `(6,2)` (corrigé en traitant les 6 paires à `N = 300`).
- **Action suivante proposée** : exécuter [sprint_35_trackB_t20_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t20_lean_probes.py) en début de Sprint 36 Track B pour valider les sondes Lean de **`T20`** (prêt pour Track A après `T18 → T19 → AssemblyStatusV8`), puis explorer l'obstruction arithmétique `q₂ ∣ gcd(g, P.s)` (`q₂ ∣ q₀^2+q₀+1` et `q₂ ∣ (q₀^2+q₀+1)/g + 1`, déjà impossible pour `q₂ = 3`) et les équations `Fin (k + 2)` (`r₁ ≠ r₂ ∈ V_out`) sur la frontière `k = 5`.

---

## Blocage 3 — `T19 (Frontière Volet A/B Verrou B — [CONJECTURE / NON PROUVÉ]) : Fermeture complète de ResLockBNot3 / ResLockBAlphaGe17 sans JointRadicalBound ni borne |S_p| ≤ K_p`

- **Sous-problème visé** : prouver sous `EffectiveABC` seul (Volet A, `0 Poly = 0`) la finitude de `5 ≤ P.α ∧ P.m < P.p ^ P.α` (ou une minoration non constante `|S_p| ≥ c · P.α`), et lever la dépendance dimensionnelle `(K_d, K_p)` dans `JointRadicalBoundStmt`. Statut : **`[CONJECTURE / NON PROUVÉ]`**. *(Le blocage opérationnel du Sprint 34 sur les sondes `Probes 1, 3, 4, 5` est **totalement levé** au Sprint 35 : **`5/5 PASS`**.)*
- **Compteur de stagnation** : `sprints_bloques = 0` (`5/5` sondes Lean `-DwarningAsError=true` validées au Sprint 35).
- **Chaîne déductive atteinte** :
  1. `LockBTightBounds.lean` + `LockBAlphaFiveAndPadicTight.lean` + `LockBAlphaFiveJointRadical.lean` (`α = 5` fermé à `100 %` en Volet B, `3 ≤ |S_p| ≤ 5` et `v_p ≤ 2` en Volet A à `α = 5`) — **`[PROUVÉ LEAN]`**.
  2. [sprint_34_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_34_trackB_dag.md) (`15` thms publics) + `5/5` scripts exacts PASS + **`5/5` sondes Lean `PASS`** (`Probes 1–4` + [sprint_35_trackB_t19_probe5_fix.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_35_trackB_t19_probe5_fix.py)) : Réciprocité Cyclotomique Quadratique pure `ℕ`, Réciprocité-*abc* `3 + X^2 = 4 L p^a` à `0` hausse de `B`, `3 ≤ |S_p|` sur `ResLockBNot3`, `4 ≤ |S_p|` sur `ResLockBAlphaGe17`, `v_p = 2 → e_q ≤ 2` à `α = 5`, `5 ≤ |S_p|` dès `17 ≤ α, p ≡ 2 [3]`, et upgrade JRB `(p^α)^7 < m^4` / `(p^α)^11 < m^6` — **`[ESQUISSE COMPLÈTE]`** + **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : en Volet A, chaque équation *abc* 3-termes ne couple qu'un unique premier `q ∈ S_p` à `p^α` (plafond linéaire `v_p ≤ c · α`, minoration constante sur `|S_p|`) ; en Volet B, la constante `C(k, η)` et le polynôme `Poly_k` de `JointRadicalBoundStmt` dépendent de la dimension `k`.
- **Tentatives écartées** : élimination `p^2 ∤ q^2+q+1` à `α = 5` par Euler-*abc* seul (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `p = 181, q = 313`) ; `Q ∤ q^2+q+1` pour `q ∣ (Q-1)/4` sans exception (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `Q = 13, q = 3`) ; majoration naïve `3α - 50 ≥ α` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** : `α ∈ {17, 21}`).
- **Action suivante proposée** : formaliser **`T19` (`LockBGeneralAlphaDeep.lean`, 15 thms publics en 2 passes)** en Track A immédiatement après clôture de **`T18`**, puis consolider **`AssemblyStatusV8.lean`** (`T17 + T18 + T19`).

---

## Blocage 4 — `T18 (Frontière Axe 4 — [CONJECTURE / NON PROUVÉ]) : Mur résiduel simple C1/C2 sous 5/8 (levier unique n ≤ K^100)`

- **Sous-problème visé** : franchir globalement l'exposant `5/8` (`rad(n)^50 < n^31`) sur la dernière feuille simple `C1 / C2(2d-iii, e_t = 1)` en levant inconditionnellement le levier `n ≤ K^100` (`odd_perfect_radical_single_lever_v4`). Statut : **`[CONJECTURE / NON PROUVÉ]`**.
- **Compteur de stagnation** : `sprints_bloques = 0` (frontière ouverte hors blocage de formalisation).
- **Chaîne déductive atteinte** :
  1. `odd_perfect_radical_thirtyone_fiftieths_of_alpha_ge_five_or_branch_H`, `odd_perfect_radical_master_dichotomy_v4` et `odd_perfect_radical_single_lever_v4` dans [RadicalRegimeTightV4.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/RadicalRegimeTightV4.lean) — **`[PROUVÉ LEAN]`** (audit `#print axioms` en attente).
  2. [sprint_32_trackB_radical_v4_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_32_trackB_radical_v4_verify.py) (Batteries B1–B3, B5–B6) — **`[VÉRIFIÉ NUMÉRIQUEMENT]`**.
- **Point de rupture (le « mur »)** : après destruction de `H2a` et fermeture de `6/7` sous-branches `C2`, dépasser globalement `5/8` exige une minoration en puissance de `n` de `m / rad(m) ≥ n^(1/100)` sur la feuille `C1 / C2(2d-iii, e_t = 1)`, inaccessible aux méthodes élémentaires actuelles.
- **Tentatives écartées** : viser `2^22 * rad(n)^8 < n^5` pour tous les parfaits `> 33 550 336` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`** par le parfait pair `n₁₇ = 8 589 869 056`).
- **Action suivante proposée** : clôturer **`T18`** sur son périmètre prouvé (`2^21` / `2 621 440` + `33 550 336 < n` + levier `n ≤ K^100`) au Sprint 36, et réserver l'étude de `n ≤ K^100` à une exploration Track B ultérieure.
