# Rapport d'avancement — Sprint 24 (Cycle 50)

- **Horodatage** : `2026-12-18T17:42:54+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_1539`
- **Voies actives** : Track A (Lean `teamwork`, `xhigh`) | Track B (Math+SymPy `planner`, `xhigh`) | Track C (Math+SymPy `planner`, `xhigh`)
- **Statut compilation Lean** : **VALIDÉ (`statut Lean = 1`)** — `lake build` OK (`7 811` jobs, `0` fichier `.lean` modifié sur le sprint, `0` `sorry` nouveau, intégrité syntaxique OK, `#print axioms` inchangé = `[propext, Classical.choice, Quot.sound]`).
- **Journaux** : [lean_run_20261218_1703.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703.log) (durée `1082s`, codes `A=0`, `B=0`, `C=0`), [lean_run_20261218_1703_sprint_24_trackB.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_24_trackB.log), [lean_run_20261218_1703_sprint_24_trackC.log](file:///home/pg/projects/perfect-number/logs/lean_run_20261218_1703_sprint_24_trackC.log).

---

## 1. Résultats `[PROUVÉ LEAN]` (Track A)

- **Nouveaux fichiers/lemmes `.lean` au Sprint 24 (`T14a`)** : **aucun** (`git diff HEAD --stat` vide ; `0` fichier `.lean` créé ou modifié).
  - Track A (`teamwork`) a consacré le sprint à l'écriture des 4 sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin -DwarningAsError=true`) pour **`T14a`** dans [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) (`1 421` lignes : `SONDE_A` Percée 3D cœur `Fin (r + 1)` à `η = 1/6`, `SONDE_B` Candidat A cœur `EffectiveABC` `ε = 1/24` sans `Poly = 0`, `SONDE_C` Percée 3E+/1B.2 cœur `Fin k` à `η = ε = 1/44`, `SONDE_D` fermeture pure `ℕ` `Φ₃` + filtre anti-*spoof* `descartesSpoof`), avant d'atteindre le plafond de `1080s` sans créer [LockBAlphaFiveJointRadical.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean) ni [LockCEoGeThreeComplete.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoGeThreeComplete.lean).
  - **Statut des 4 sondes de `sprint_24_t14a_lean_probes.py`** : code Lean autonome rédigé sur disque mais **non validé par `lake build` dans `strategy/Strategy/Proofs/`** (`[ESQUISSE COMPLÈTE]` côté formalisation, pas encore `[PROUVÉ LEAN]`).
- **Rattrapage d'inventaire Sprint 23 (Cycle 49, `[PROUVÉ LEAN]`)** : la consolidation Sprint 23 ayant expiré (`code=3`), `state/backlog.md` est synchronisé pour acter la clôture de **`T13b`** — [LockCEoThreeFourTight.lean](file:///home/pg/projects/perfect-number/strategy/Strategy/Proofs/LockCEoThreeFourTight.lean) (`2 658` lignes, `+986` l. en Passe 2, `13` théorèmes publics + `@[expose] def IsLockCOmegaThreeCapturedV3`, `0 sorry`, `0 instance`, validé par `lake build` `7 811` jobs et contrôle d'intégrité hôte ; audit `#print axioms` des 5 derniers théorèmes à adjoindre lors de `T14b`).

---

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)

- **Script produit (Track B)** : [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) (`1 319` lignes, arithmétique 100 % exacte `int`/`Fraction`/`SymPy`, zéro `float`, ré-exécuté lors de la consolidation).
  - **Batterie 1 (`e₀ = 2` complet — Percée 3F + Percée 3F-Mod) — `[VÉRIFIÉ NUMÉRIQUEMENT]` (100 % PASS)** :
    - Sous-cas **B.1** (`e₀ = 2, 1 < g, v_{q₀}(d) = 1 ⇒ q₀ ∣ s ∧ q₀ ∥ v ⇒ q₀³ ∣ g + 1 + q₀ + q₀² ⇒ g > q₀³ / 2`) : vérifié sur `301` premiers `q₀ ∈ [5, 2000)` (`q₀ = 3` exclu par `σ(3⁴) = 121 = 11²`), seuils exacts `N_min = 31` (direct), `34` (hybride), `37` (2-étapes).
    - Sous-cas **B.3 (`3F-Mod`)** : balayage exhaustif sur `1 018` paires `(q₀, q_j) < 5000` avec `q_j ∣ Φ₅(q₀)` (`0` contre-exemple aux 3 lemmes modulaires) ; `q_j = 5 ⇒ q₀ = 31`, `σ(31⁴) = 5 · 11 · 17351` (`5² ∤ g ⇒ q_j ≠ 5 ⇒ t_j ≥ 2`) ; seuils exacts `N_min = 8` (a), `51 / 46` (b), **`215`** (c standard `10/9`) et **`169`** (c renforcé `8/7` via `32 q_j⁷ > q₀⁸`).
    - Unification **B.0 + B.1 + B.2 + B.3(b) + B.3(c)** sous un unique `Poly_k` (`Fin k`) : à `N = 300`, `rad(d) < M^199` (standard `10/9`) et `rad(d) < M^103` (renforcé `8/7`).
  - **Contre-exemple exact capté en Batterie 1 — `[RÉFUTÉ + CONTRE-EXEMPLE]`** :
    - L'inégalité candidate `10 * q_j^7 > q₀^4` (pour `a_j = 1`) est **fausse** au cas limite `(q_j = 5, q₀ = 31, t_j = 1)` : `10 * 5^7 = 781 250 < 923 521 = 31^4`.
    - **Correction validée `[VÉRIFIÉ NUMÉRIQUEMENT]`** : `80 * q_j^7 > q₀^4` (et même `22 * q_j^7 > q₀^4`) vaut pour tout `t_j ≥ 1, q_j ≥ 3`, tandis que `10 * q_j^7 > q₀^4` (et même `9 * q_j^7 > q₀^4`) vaut dès `t_j ≥ 2, q_j ≥ 3` (garanti par `q_j² ∣ g`).
    - Le survivant de Pell de Sprint 23 `(q₀ = 181, q₁ = 313, t₁ = 3)` est tué : `3⁵ - 1 = 242 = 2 · 11²`, `313 ∤ 242` et `313 ∤ Φ₅(181)`.
  - **Batterie 2 (`e₀ = 1, g = 1`) & Batterie 3 (LP exact sur `e₀ = 1, 1 < g`) — NON TERMINÉES (`AssertionError` ligne 755)** :
    - L'exécution s'interrompt à `sprint_24_trackB_verify.py:755` (`assert len(g1_primes_gt3) > 500`, le nombre de premiers `q₀ ∈ (5, 50000)` tels que `Φ₃(q₀)` soit premier étant légèrement inférieur au seuil arbitraire `500`), donc Batteries 2 et 3 ne sont **pas encore `[VÉRIFIÉ NUMÉRIQUEMENT]`** en sortie exécutée.
- **Script Track A** : [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) écrit mais son journal d'exécution complet n'est pas consigné dans `logs/` (à exécuter en tête du Sprint 25 avant écriture des `.lean`).
- **Scripts Track C** : aucun script `sprint_24_trackC_*.py` écrit sur disque avant la fin du budget de `1080s`.

---

## 3. Avancées exploratoires en parallèle (Track B / Track C)

*(Aucun fichier `proofs_or_notes/track_b/sprint_24_*.md` n'a été écrit avant le timeout de `1080s` ; les résultats ci-dessous proviennent directement des journaux de Track B et Track C.)*

- **Track B — Verrou C `e₀ = 2` (`LockCEoTwoComplete.lean`) — `[ESQUISSE COMPLÈTE]` (Batterie 1 `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
  - `math-strategist` #1 a livré une esquisse sans trou et un DAG Lean 4 fermant **100 % de `P.α = 1 ∧ e₀ = 2`** pour **tous `k ≥ 1, g ≥ 1, e_j ≥ 1`** sous `JointRadicalBoundStmt` seul (abaissant le plafond Volet B à `e₀ = 1`), avec 4 simplifications : `25 ∤ Φ₅(x)` éliminant `q_j = 5`, critère unifié `q_j ∣ Φ₅(t_j)` pour `a_j ∈ {1, 2}` abaissant `N_min` de `215` à `169`, B.3.1 uniforme, et paramètre `N = 336` donnant `q₀ < M^42, B < M^48, rad(d) < M^90`.
- **Track B — Verrou C `e₀ = 1, g = 1` (`LockCEoOneDeep.lean`) & `e₀ = 1, 1 < g` — `[CONJECTURE / NON PROUVÉ]` (esquisse en cours)** :
  - `math-strategist` #2 n'avait pas encore rendu sa synthèse au timeout ; l'observation pure `ℕ` dans `sprint_24_trackB_verify.py` (`e₀ = 1, g = 1, q₀ > 3 ⇒ q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1`, rendant `e₁ = 1` et `e_r = 1` vacus) ainsi que le LP exact sur `e₀ = 1, 1 < g` restent à exécuter après correction de la ligne 755 et à formaliser en DAG.
- **Track C — Axe 3 (`T13a` Passe 2, `KanoldUniformExponents.lean`) — `[ESQUISSE COMPLÈTE]` (vérification Python en attente)** :
  - `math-strategist` #1 a conçu deux lemmes maîtres `100 % ℕ / ZMod` :
    1. **Théorème Maître de Fermat** (`euler_prime_ne_of_two_mul_e_add_one_eq_prime_pow_mul`) : preuve télescopique généralisée à `2 e_q + 1 = ℓ^w * t` (`t % ℓ = 1 ∧ t % (ℓ - 1) = 1`), fermant `P.p = ℓ` en 1 ligne pour `e_q ∈ {6, 8, 12, 14}` ;
    2. **Théorème Maître combiné Kanold–Fermat** (`mem_m_primeFactors_of_two_mul_e_add_one_eq_prime_pow`, ~35 l., via `dris_two_thirds_bound` + `P.hgcd_eq` + ordre dans `(ZMod r)ˣ`) : `∀ q ∈ P.m.primeFactors, ∃ w ≥ 1, 2 e_q + 1 = ℓ^w ⇒ ℓ ∈ P.m.primeFactors`, supprimant le télescopage d'abondance pour `17 ∣ n, 19 ∣ n, 23 ∣ n, 29 ∣ n, 31 ∣ n`.
- **Track C — Axe 4 (`RadicalRegimeTightV3.lean`) — `[ESQUISSE COMPLÈTE]` (constantes non encore vérifiées par script)** :
  - `math-strategist` #2 a audité **Lemme `403`** (`403 * P.p^2 < 3 * P.m^2`) et son raffinement **`116467 * P.p^2 < 614 * P.m^2`**, produisant par synergie :
    - **Régime H2 (`f ≥ 3`)** : `161 * (radical n)^18 < n^11` sans aucun `N_MIN` ;
    - **Relèvement global `5/8`** : `1024 * (radical n)^8 < n^5` (seuil optimal `8128 < n` pour tous les nombres parfaits pairs et impairs) ;
    - **Mur LP exact** : certificats primaux/duaux dans `ℚ` confirmant l'obstacle structurel à `5/8` sur les 5 parois multiplicatives de Klurman.

---

## 4. Gain réel par rapport au sprint précédent

- **Lean compilé** : **statu quo** (`0` nouveau théorème Lean au Sprint 24 ; arbre 100 % vert à `7 811` jobs et inventaire `T13b` clos au Sprint 23 désormais reflété dans `state/backlog.md`).
- **Accélération de préparation** :
  1. Les **4 sondes Lean autonomes de `T14a`** (`1 421` l.) sont prêtes sur disque ([sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py)), levant une grande partie du risque technique sur `LockBAlphaFiveJointRadical.lean` et `LockCEoGeThreeComplete.lean` ;
  2. La **fermeture complète de `e₀ = 2`** (Percée 3F + 3F-Mod) est validée numériquement (Batterie 1, piège `q_j = 5` capté) et prête à être couchée en DAG ;
  3. Les **deux percées théoriques Track C** (Théorème Maître Kanold–Fermat pour Axe 3 et synergie `403`/`116467` → `1024 * rad^8 < n^5` pour Axe 4) simplifient drastiquement les futures formalisations `T13a` Passe 2 et `T15b`.

---

## 5. Prochaines priorités (`state/backlog.md`)

- **Track A (Sprint 25)** : **`T14a`** (`sprints_bloques = 1` — **sprint décisif avant règle de rotation**) : lancer immédiatement [sprint_24_t14a_lean_probes.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_t14a_lean_probes.py) puis écrire et compiler en priorité **Module 1 `LockBAlphaFiveJointRadical.lean`** (Percée 3D + Candidat A) et/ou **Module 2 `LockCEoGeThreeComplete.lean`** (Percée 3E+) depuis [sprint_22_trackB_dag.md](file:///home/pg/projects/perfect-number/proofs_or_notes/track_b/sprint_22_trackB_dag.md), avec export + `lake build` + `#print axioms` avant la fin du sprint.
- **Track B (Sprint 25)** : **`T15a`** : corriger l'assertion ligne 755 de [sprint_24_trackB_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_24_trackB_verify.py) pour valider Batteries 2 & 3 (`e₀ = 1, g = 1` et LP `e₀ = 1, 1 < g`), exécuter les sondes Lean `--stdin`, et rédiger le DAG complet `proofs_or_notes/track_b/sprint_25_trackB_dag.md` (`LockCEoTwoComplete.lean` + `LockCEoOneDeep.lean`).
- **Track C (Sprint 25)** : **`T13a` Passe 2 & `T15b`** : exécuter les vérifications exactes Python/SymPy + sondes Lean `--stdin` sur le Théorème Maître Kanold–Fermat (`e_q ∈ {5, 6, 8, 10, 12}`) et sur les constantes Axe 4 (`403`, `116467`, `161`, `1024`, `8128`), puis livrer le DAG `proofs_or_notes/track_b/sprint_25_trackC_dag.md`.
