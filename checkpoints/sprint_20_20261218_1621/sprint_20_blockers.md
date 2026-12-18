# Rapport de blocages — Sprint 20 (Cycle 46)

- **Horodatage** : `2026-12-18T16:19:04+01:00`
- **Règle de rotation** : si `sprints_bloques >= 2`, basculer la piste en `blocked` dans `state/backlog.md` et réallouer l'essaim.

---

## Blocage 1 — `T13b (murs résiduels post-DAG) : Verrou C V5 (e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}) & élimination boîte noire de Poly = 0 (k ≥ 2)`

- **Sous-problème visé** : Après formalisation des deux modules prêts dans `proofs_or_notes/track_b/sprint_20_trackB_dag.md` (`LockCJointRadicalV2.lean` Volet B + `LockCEoThreeFourTight.lean` Volet A), fermer le résidu ultime sur `P.α = 1 ∧ ω(d) = 3` en Volet B (**`q₀ = q_max ∧ e₀ ∈ {1, 2, 3}`**, réduit à `e₀ = 3` au seul **`1 < g_unram ∧ e₂ ∈ {1, 2}`**), et déterminer si le lieu exceptionnel `Poly = 0` de `JointRadicalBoundStmt` est éliminable pour `k ≥ 2` (`[CONJECTURE / NON PROUVÉ]` pour les résidus ouverts ; `[RÉFUTÉ + CONTRE-EXEMPLE]` pour les murs LP, `abc` mono-équation et boîte noire).
- **Compteur de stagnation** : `sprints_bloques = 0` (**débloqué avant rotation au Sprint 20** : livraison complète de `proofs_or_notes/track_b/sprint_20_trackB_dag.md`, `sprint_20_trackB_verify.py` `4/4 PASS` et 5 sondes Lean `v4.37.0` `--stdin` vertes en `33.51 s`, transfert immédiat vers Track A au Sprint 21).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` Socle `LockCOmegaGeThreeTight.lean` (`T12`) + `LockCJointRadicalTight.lean` (`3A–3C`) + `AssemblyStatusV5.lean`.
  2. `[VÉRIFIÉ NUMÉRIQUEMENT]` Batterie `sprint_20_trackB_verify.py` (`4/4 PASS`, `0.20 s`) + 5 sondes Lean `v4.37.0` isolées (`sprint_20_trackB_lean_probes.py`, `33.51 s`, `5/5 PASS`, `0 sorry`, `#print axioms` purs : `JRB → EffectiveABC`, `drop_q0` `Fin (k - 1)`, `2 e₀ + 1 = r·t` composé, `e₀ = 3, g = 7`, `e₀ = 4` Cas A `k ≤ 5` & Cas B `(1, 1)` pur `ℕ`).
  3. `[ESQUISSE COMPLÈTE]` Norme cubique `L3.4` (`e₀ = 4` unifié sur `z_std`, abaissant le plafond Volet B à `e₀ ≤ 3`), courbe plane `Fin 2` unifiant `3C` + `e₀ = 3, 3 ≤ e₂` (`N = 160`), Cas B2/B3 (`e₀ = 4`) & compression Volet A `M₄₈₀` (`IsLockCOmegaThreeCapturedV3`).
- **Point de rupture (le « mur »)** :
  1. **Mur LP sur `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : dans le polytope linéaire de `T12.3 + drop_q0` (`x + y ≥ 1/3`, `(2e₁ - 1)x + (2e₂ - 1)y ≤ 1`, `0 ≤ x ≤ y ≤ 1`), la marge minimale est `≤ 0` (atteinte aux sommets `(0, 1/3)` pour `e₂ = 2` et `(0, 1/2)` pour `e₂ = 1`) — aucune combinaison linéaire de `T12.3` et `JointRadicalBound` sur `d` seul ne peut clore `e₂ ∈ {1, 2}` sans équation supplémentaire sur `P.v` ou `g_unram`.
  2. **Mur qualité `abc = 1` en Volet A sur `e₀ = 4` Cas B (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `(e₁ = 2, e₂ = 2)` et `(2 ≤ e₁, e₂ = 1, q₀ ∣ σ(q₂²), q₁ ∣ σ(q₂²))` saturent les bornes `EffectiveABC` mono-équation (en revanche 100 % fermés en Volet B par `B3`).
  3. **Mur boîte noire `Poly = 0` pour `k ≥ 2` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** : `L5.1` (`(1, 2^m - 1, 2^m)` à `η = 1/4`) et `L5.2` (`P ↦ P * Q` `B_k`-invariant) prouvent que `Poly = 0` ne peut être éliminé en traitant `JointRadicalBoundStmt` comme boîte noire.
- **Tentatives écartées** :
  - `e₀ = 4` Cas A à `k = 6` (`EffectiveABC` seul, exposant net `-9ε < 0`) ;
  - `e₀ = 4` Cas B `(e₁ = 1, e₂ = 2)` via `T12.3` à `N = 24` (`Δ = -7/184 ≤ 0`, `N_min = 25` ; remplacé par `abc(Φ₃(q₀))` dès `N_min = 11`) ;
  - `e₀ = 4` Cas B `(e₁ ≥ 2, e₂ = 1)` `B⁴ > q₀⁵` sans contrainte couplée (réfuté par Pell premier `(3, 1321442641, 2288805793)`) ;
  - `e₀ = 3, (7 ≤ e₁, e₂ = 3)` en Volet A à `N = 300` (`2683240 < 2718030`, seuil exact `N_min = 359`) ;
  - `2 e₀ + 1 = r · t` avec `r = 2` (`-2η < 0`) ou `(r, t) = (2, 2)` ;
  - Évitement de `Poly = 0` sur `{0, 1}^k` / symétries `B_k` (`Q = ∏ (27 X_i - 1)(27(1 - X_i) - 1)`).
- **Action suivante proposée** :
  - **Track A (Sprint 21)** : formaliser directement `strategy/Strategy/Proofs/LockCJointRadicalV2.lean` (Passes 1–2) puis `LockCEoThreeFourTight.lean` et consolider **`T14b` (`AssemblyStatusV6.lean`)**.
  - **Track B (Sprint 21)** : explorer `P.v` (type Goormaghtigh / `LockCOmegaTwoComplete`) ou la factorisation cyclotomique de `g_unram` sur `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}`, ou inspecter `external/bridges/CheckHigherABC.lean` pour `P(0,…,0) ≠ 0` / borne sur `deg P`.

---

## Blocage 2 — `T13c / T14a : Axe 4 (stretch 3 * rad(n)^8 < n^5 & barrière globale 5/8) & Verrou B α = 5 (ResLockBAlpha5V5)`

- **Sous-problème visé** : (i) renforcement à constante `3 * (radical n)^8 < n^5` (`three_mul_odd_perfect_radical_pow_eight_lt_pow_five`) sur `P.α = 1` via `no_odd_perfect_below_10_pow_17` ; (ii) franchissement global `< 5/8` ; (iii) validation computationnelle et DAG de la piste Track C (**Percée 3D** `JointRadicalBound` sur $S_p$ + **Candidat A** `p^3 ∤ σ(q^{2e})`) sur `ResLockBAlpha5V5` (`[CONJECTURE / NON PROUVÉ]` pour (i)–(iii), `[RÉFUTÉ + CONTRE-EXEMPLE]` pour l'ancien `T4` naïf `2 * P.m < 5 * P.p` et pour `JRB` pur-`p`).
- **Compteur de stagnation** : `sprints_bloques = 0` (`T13c` Axe 4 principal `(radical n)^8 < n^5` est **`[PROUVÉ LEAN]`** et validé par `lake build` `7 807` jobs au Sprint 20 ; le volet `ResLockBAlpha5V5` est découplé dans la nouvelle piste **`T14a`**).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` `RadicalRegimeTightV2.lean` (`1 536` l.) : Cas C1 complet sans `N_MIN` (`11250 * rad(n)^8 < n^5`), théorème global inconditionnel `(radical n)^8 < n^5`, extension tous parfaits (`496 < n → rad(n)^8 < n^5`) et filtre `descartesSpoof`.
  2. `[VÉRIFIÉ NUMÉRIQUEMENT]` Constantes du stretch `3 * rad(n)^8 < n^5` dans `sprint_20_trackA_t13c_probe.py`.
  3. `[CONJECTURE / NON PROUVÉ]` Esquisses Track C non encore vérifiées par script dédié : **Percée 3D** (couplage `1 + (p - 1) σ(p^5) = p^6` avec `r = |S_p| ≤ 5` générateurs dans `JointRadicalBoundStmt`), **Candidat A** (`ε = 1/48` excluant `p^3 ∣ σ(q^{2e})`, forçant `3 ≤ |S_p| ≤ 5`), et relèvement `d' = P.index / q^2 ≥ 403` via `kuhnel_omega_ge_six` (script `sprint_20_trackC_verify.py` + sondes `sprint_20_trackC_lean_probes.py` générés mais sans DAG markdown consolidé).
- **Point de rupture (le « mur »)** :
  - Stretch `3 * rad(n)^8 < n^5` différé pour préserver la marge d'audit `IMP-11` ;
  - Barrière d'échelle globale `< 5/8` (Walls 1 & 4) ;
  - Sur `ResLockBAlpha5V5` : courbe algébrique 1D pur-`p` et mur Pell genre 0 sur `5a < 3b` et bornes individuelles `s₀, s₁, s₂` ; la nouvelle piste multi-variables sur $S_p$ (`Percée 3D` / `Candidat A`) n'a pas encore passé la falsification SymPy ni les sondes Lean `--stdin`.
- **Tentatives écartées** :
  - Énoncé naïf `T4` (`P.α = 1 ∧ 2 * P.m < 5 * P.p → 44000 * rad(n)^12 < n^7` sans borne sur `v_q(m)`) : réfuté par la famille H2 (`r ~ X, q ~ X^4, P.v ~ X^4, P.p ~ X^8, P.m ~ X^8`) saturant `rad(n) ~ n^(5/8) > n^(7/12)` ;
  - Systèmes `JointRadicalBound` purement en `p` sur `ResLockBAlpha5V5` : réfutés au Sprint 19 par dépendance algébrique 1D.
- **Action suivante proposée** : laisser `T13c` clos (`proved`) sur l'Axe 4 et affecter **Track B/C (Sprint 21)** à **`T14a`** pour falsifier/valider `Percée 3D` et `Candidat A` (scripts SymPy + sondes Lean `--stdin` + DAG markdown), ainsi que vérifier si `d' ≥ 403` répare proprement un sous-régime `< 5/8`.

---

## Blocage 3 — `T13a : Axe 3 — Passe 2 optionnelle (Kanold e_q = 5 et e_q = 6 → False)`

- **Sous-problème visé** : élimination complète des familles uniformes `∀ q ∈ P.m.primeFactors, P.m.factorization q = 5` ($M^{10}$) et `= 6` ($M^{12}$) dans `EvenExponentsTight.lean` (`[CONJECTURE / NON PROUVÉ]`).
- **Compteur de stagnation** : `sprints_bloques = 0` (Passe 1 livrée au Sprint 19 ; Passe 2 non traitée au Sprint 20 car priorité Track A donnée à `T13c` Axe 4).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` `no_odd_perfect_hagis_mcdaniel_cubic` (Hagis–McDaniel cubique complet dans `EvenExponentsTight.lean`).
  2. `[PROUVÉ LEAN]` `eleven_dvd_of_all_m_factorization_mod_eleven_eq_five` (`11 ∣ n`), `thirteen_dvd_of_all_m_factorization_mod_thirteen_eq_six` (`13 ∣ n`) et `five_dvd_of_all_m_factorization_mod_five_eq_two` (`5 ∣ n`).
- **Point de rupture (le « mur »)** : les chaînes de divisibilité cyclotomiques supplémentaires pour passer de `11 ∣ n` (resp. `13 ∣ n`) à `False` sur $e_q = 5$ (resp. $e_q = 6$) n'ont pas encore été formalisées.
- **Tentatives écartées** : aucun ré-essai sur le cas mixte `{2, 4}` (`IMP-07`, strictement exclu).
- **Action suivante proposée** : conserver `T13a` Passe 2 en réserve (`in-progress`, `sprints_bloques = 0`) après le transfert prioritaire `T13b` sur Track A.

---

## Blocage 4 — `T5 : Axe 3 — Exposants pairs mixtes {2, 4} (IMP-07)`

- **Sous-problème visé** : `GoalGRHBoundedEvenExponentsImpossible 2` (exposants pairs mixtes dans `{2, 4}`, même sous `3 ∤ n`, `[CONJECTURE / NON PROUVÉ]`).
- **Compteur de stagnation** : `sprints_bloques = 2` (`blocked` maintenu depuis le Sprint 07, anti-`IMP-07`).
- **Chaîne déductive atteinte** :
  1. `[PROUVÉ LEAN]` `EvenExponentsObstructions.lean` (`e_q = 2`, `e_q % 9 = 4`, `e_q = 4`, `e_q % 15 = 7`, Brauer `q₀ % 3 ≠ 1`, `15 * rad(m) ≤ m`, `2ω+3 ≤ Ω`).
  2. `[PROUVÉ LEAN]` `EvenExponentsTight.lean` (Hagis–McDaniel cubique complet via `T13a`).
- **Point de rupture (le « mur »)** : ping-pong cyclotomique ouvert entre `Φ₃` et `Φ₅` sur les exposants mixtes `{2, 4}`.
- **Tentatives écartées** : réouverture du cas mixte `{2, 4}` (`IMP-07`).
- **Action suivante proposée** : maintenir `T5` archivé en `blocked` et poursuivre uniquement les familles ciblées via `T13a`.
