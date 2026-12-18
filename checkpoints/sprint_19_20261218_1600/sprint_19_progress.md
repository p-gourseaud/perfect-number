# Rapport d'avancement — Sprint 19 (Cycle 45)

- **Horodatage** : `2026-12-18T15:58:12+01:00`
- **Branche** : `exp/swarm-oddperfect-20261218_1539` (base `f31e644`)
- **Voies actives** : Track A (Lean `xhigh`, **T13a — `EvenExponentsTight.lean`**) | Track B (Math+SymPy `xhigh`, **T13b — Verrou C V5 & `Poly = 0`**) | Track C (Math+SymPy `xhigh`, **T13c — Axe 4 `rad(n)^8 < n^5` & Verrou B `α = 5`**)
- **Statut compilation Lean** : **`lake build` (`7 805` jobs, `exit 0`, statut Lean=`1` VALIDÉ ; `0` `sorry` nouveau — uniquement les 2 conjectures préexistantes `PerfectNumber/OddPerfect.lean:16` et `PerfectNumber/EvenPerfect.lean:70`), vérification ciblée OK sur `strategy/Strategy/Proofs.lean` et `strategy/Strategy/Proofs/EvenExponentsTight.lean` (`0` primitive interdite, signature intacte, `0` `instance` globale [`IMP-06`]), `#print axioms` = `[propext, Classical.choice, Quot.sound]` vérifié sur 5/5 théorèmes publics de `EvenExponentsTight.lean`**

## 1. Résultats `[PROUVÉ LEAN]` (Track A)
- **T13a (Passe 1 livrée & compilée) — `strategy/Strategy/Proofs/EvenExponentsTight.lean` (`2 429` lignes, `5` théorèmes publics, `100 % ℕ / ℤ / ZMod`, zéro `ℝ`, `0 sorry`, `0 axiom` custom, `0 native_decide`, `0 instance` globale [`IMP-06`], exporté à `strategy/Strategy/Proofs.lean:48` par `public import Strategy.Proofs.EvenExponentsTight`, `lake build` `7 805` jobs `exit 0`, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur 5/5 théorèmes publics) — `[PROUVÉ LEAN]`** :
  - **Bloc 0 (Auxiliaires privés `_eet` & moteur Pocklington sans facteur carré)** : `prime_of_pocklington_sqfree_eet` s'appuyant sur `powModFuelK6` (zéro `IMP-14`), certifiant **`prime_917087137_eet`** (`917087137.Prime`) et **`prime_52379047267_eet`** (`52379047267.Prime`).
  - **Bloc 1 — Hagis–McDaniel cubique complet** :
    1. **`Strategy.Proofs.no_odd_perfect_hagis_mcdaniel_cubic`** : fermeture complète en 10 feuilles (incluant la branche délicate `q₀ ≡ 1 (mod 3)` via `EisensteinDescent.t5_cubic_eisenstein_descent` et `prime_52379047267_eet`) : il n'existe aucun nombre parfait impair possédant un unique facteur `q₀ ∈ P.m.primeFactors` d'exposant `3` (`P.m.factorization q₀ = 3`) et tous les autres d'exposant `1`.
  - **Bloc 2 — Congruences de Kanold (diviseurs premiers forcés)** :
    2. **`Strategy.Proofs.eleven_dvd_of_all_m_factorization_mod_eleven_eq_five`** : `(∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) → 11 ∣ n` (socle clé pour Kanold `e_q = 5`, $M^{10}$) ;
    3. **`Strategy.Proofs.thirteen_dvd_of_all_m_factorization_mod_thirteen_eq_six`** : `(∀ q ∈ P.m.primeFactors, P.m.factorization q % 13 = 6) → 13 ∣ n` (socle clé pour Kanold `e_q = 6`, $M^{12}$) ;
    4. **`Strategy.Proofs.five_dvd_of_all_m_factorization_mod_five_eq_two`** : `(∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) → 5 ∣ n`.
  - **Bloc 3 — Filtre anti-*spoof*** :
    5. **`Strategy.Proofs.descartesSpoof_even_exponents_tight_filter`** : certification symbolique sur `descartesSpoof` (`198585576189`, `¬ Nat.Perfect`, `¬ Nat.Prime 22021`, `omega = 6`, `bigOmega = 11`, `¬ (5 ∣ 198585576189)`, exposants `= 2` sur `{3, 7, 11, 13, 19}`, témoin Pocklington `σ 1 (61 ^ 6) = 52379047267 ≡ 3 [MOD 4]`).
  - *Périmètre résiduel de T13a (`[CONJECTURE / NON PROUVÉ]` pour la complétion uniforme)* : les éliminations complètes `e_q = 5 → False` ($M^{10}$) et `e_q = 6 → False` ($M^{12}$) ne sont pas encore déduites des congruences `11 ∣ n` / `13 ∣ n` ; le cas mixte `{2, 4}` reste strictement exclu (`IMP-07`).

## 2. Vérifications computationnelles & contre-exemples (`computational-prober`)
- **Track B (`T13b`) — `proofs_or_notes/scripts/sprint_19_trackB_falsify.py` (`1 238` lignes, `1.39 s`, `exit 0`, 100 % arithmétique exacte `int`/`Fraction`/`SymPy`, zéro `float`, voir `logs/lean_run_20261218_1539_sprint_19_trackB.log`)** :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    - **Percée `e₀ = 3, g = 7` sous `EffectiveABC` seul (Volet A)** : raccourci optimal `7 ∈ {q₁, q₂} ⇒ q₁ ≤ 7 ⇒ s₁ < q₀` (zéro compression, zéro NL), marge positive dès `N ≥ 14`, donnant `rad(d) < M₂₈^21` et `rad(d) < M₉₆^13` même avec le facteur `g³` du lemme Lean actuel ;
    - **Percée `e₀ = 4` (`σ(q₀⁸) = Φ₃(q₀) · Φ₉(q₀)`) sous `EffectiveABC` seul (Volet A)** : Cas A (`p ∣ Φ₃(q₀)`) passe pour tout **`k ≤ 5`** ; Cas B ferme **`(e₁ = 1, e₂ = 1)` en pur `ℕ`** (zéro hypothèse externe), tout `e₂ ≥ 3` (`N = 19`) et tout `(e₁ ≥ 3, e₂ = 2)` (`N = 37`) ;
    - **Seuil LP exact `e₀ = 3, 1 < g_unram` (Volet B, `+ JointRadicalBound`)** : `e₂ ≥ 3` (tout `e₁ ≥ 1`) ferme intégralement (`(1, 3)` requiert `q₁² + q₁ + 1 ∈ {q₂, q₀}`) ; en Volet A seul, `e₂ ≥ 5`, `(e₁ ≥ 5, e₂ = 4)`, `(e₁ ≥ 7, e₂ = 3)` et `(e₁ = 1, e₂ = 4)` (`N = 71`) ferment ;
    - Filtre anti-*spoof* complet sur `descartesSpoof = 198585576189` et témoins Pell `(3, 181, 313)`, `(3, 35113, 60817)`, `(3, 1321442641, 2288805793)`, `(31, 283, 521)`.
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
    - **`e₀ = 4`, Cas A (`p ∣ Φ₃(q₀)`) à `k = 6`** sous `EffectiveABC` seul : échoue (marge non positive) ;
    - **`e₀ = 4`, Cas B sur `(e₁ ≥ 2, e₂ = 1)` sans contrainte couplée `σ(q₂²) = q₁ᵃ q₀`** : l'inégalité `B⁴ > q₀⁵` est **réfutée** par le témoin Pell premier **`(3, 1321442641, 2288805793)`** *(en revanche, avec la contrainte couplée `σ(q₂²) = q₁ᵃ q₀`, `B⁴ > q₀⁵` tient au bord exact `5/4`)* ;
    - **`e₀ = 3, 1 < g_unram` avec `e₂ ∈ {1, 2}` (Volet B)** : prouvé bloqué en programmation linéaire exacte (marge `≤ 0`) ;
    - **Lieu `Poly = 0` de `JointRadicalBoundStmt` (`k ≥ 2, η < 1 - 1/k`)** : toute tentative d'évitement sur les sommets `{0, 1}^k` est **réfutée** — tout polynôme témoin `P` s'annule obligatoirement sur tous les sommets `{0, 1}^k`, avec contre-exemples exacts `B_k`-invariants exhibés (`Maynard–Tao`, `Pell`, `7^3 + 11^3 = 62 · 3^3`).
- **Track C (`T13c`) — `proofs_or_notes/scripts/sprint_19_trackC_probe.py` (`876` lignes, `1.895 s`, 100 % exact `int`/`Fraction`/`SymPy` pour assertions/bornes, voir `logs/lean_run_20261218_1539_sprint_19_trackC.log`)** :
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** :
    - **Axe 4 (`rad(n)^8 < n^5`)** : les 5 cas de terminaison de la preuve par chaîne maximale & abondance télescopique dans le Cas C1 vérifient **`16875 * rad(n)^8 < n^5`** (zéro `N_MIN`), livrant **`(radical n)^8 < n^5`** inconditionnellement (`3 * rad(n)^8 < n^5` avec `10^17 ≤ n`), séparation `descartesSpoof` vérifiée jusqu'à `2^8 * N^5 < F^8` ;
    - **Verrou B `α = 5` (`ResLockBAlpha5V5`)** : invariants vérifiés exactement sur `4 782` premiers `13 ≤ p ≤ 100 000`.
  - **`[RÉFUTÉ + CONTRE-EXEMPLE]`** :
    - **Seuil parfaits pairs `rad(n)^8 < n^5`** : la borne échoue à `k = 5` (**contre-exemple exact `n = 496`**), le seuil exact est **`k ≥ 7`** (`496 < n → rad(n)^8 < n^5`) ;
    - **Systèmes `JointRadicalBound` purement en `p` sur `ResLockBAlpha5V5`** : obstrués par dépendance algébrique 1D (polynômes annulateurs explicites vérifiés par SymPy) ;
    - **Exposant global inconditionnel `< 5/8` avec les bornes actuelles** : deux familles d'échelle multiplicatives cohérentes (Walls 1 & 4 : `v = 1`, `s ~ X^2/2`, `u ~ X`, `n ~ X^8`, `rad(n) ~ X^5`) saturent `5/8` sous toutes les bornes inconditionnelles du dépôt.

## 3. Avancées exploratoires en parallèle (Track B / Track C)
*Note : aucune fiche Markdown `proofs_or_notes/track_b/sprint_19_*.md` n'a encore été écrite sur disque à l'issue du Sprint 19 (Track B attendait la passe croisée de `math-strategist` #1 + sondes Lean `--stdin` ; Track C a atteint le timeout `18m0s` `code=3` juste après réception du blueprint Axe 4 et avant `Lock B Alpha=5 Strategist`).*
- **Track B (`T13b`, `logs/lean_run_20261218_1539_sprint_19_trackB.log`) — `[ESQUISSE COMPLÈTE]` (hors fichier DAG Markdown)** :
  - **Élimination `k = 1` de `Poly = 0`** : `JointRadicalBoundStmt → ABCConjectureStmt` & `∃ K, EffectiveABCConjectureStmt K` ;
  - **Réduction `drop_q0` (`Fin k → Fin (k - 1)`)** : à `P.α = 1`, élimine `P.p` du radical et abaisse `Poly = 0` pour `ω(d) = 3` en courbe plane `Fin 2` (sans plafond `e₀ ≤ E₀`) ;
  - **Percée `2e₀ + 1` composé (`e₀ = 4`, `r, t ≥ 3`)** : triplet tronqué `1 + (q₀ - 1) σ(q₀^(r - 1)) = q₀^r` fermant **100 % de `e₀ = 4` (et tout `2e₀ + 1` composé)** pour tout `k, q₀, e_j ≥ 1, g ≥ 1` sous `JointRadicalBoundStmt` seul (`rad(d) ≤ 4 C^2` à `η = 1/6`), abaissant le plafond Volet B à `e₀ ≤ 3` ;
  - **Raccourci `e₀ = 3, g = 7`** et **Cas A/B `e₀ = 4`** sous `EffectiveABC` seul (Volet A).
- **Track C (`T13c`, `logs/lean_run_20261218_1539_sprint_19_trackC.log`) — `[ESQUISSE COMPLÈTE]` (Axe 4, hors fichier DAG Markdown)** :
  - **Blueprint `RadicalRegimeTightV2.lean`** (~550–650 lignes, `100 % ℕ`, zéro `ℝ`, zéro `instance`) : **`(radical n)^8 < n^5`** inconditionnel (`5/8 = 0.625`, battant `39/62 ≈ 0.6290`) via induction descendante sur `P.m.primeFactors.card - L.length` + abondance télescopique (`16875 * rad(n)^8 < n^5`), bornes optimales tous parfaits (`rad(n)^8 ≤ 216 * n^5`, `496 < n → rad(n)^8 < n^5`), et nouveau théorème sous-`5/8` (`T4` : `P.α = 1 ∧ 2 * P.m < 5 * P.p` $\implies$ `44000 * (radical n)^12 < n^7`, `7/12 ≈ 0.5833`).
- **Éléments demeurant `[CONJECTURE / NON PROUVÉ]`** :
  - Les 2 conjectures ouvertes du dépôt (`PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`) ;
  - Fermetures uniformes complètes Kanold `e_q = 5 → False` et `e_q = 6 → False` (suite éventuelle de `T13a`) ;
  - Évitement générique du lieu `Poly = 0` pour `k ≥ 2` et cas `e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2}` (marge LP `≤ 0`) ;
  - Volet `Lock B α = 5` (`ResLockBAlpha5V5`) : analyse `Lock B Alpha=5 Strategist` non reçue avant timeout Track C.

## 4. Gain réel par rapport au sprint précédent
- **Track A (`[PROUVÉ LEAN]`)** : ajout du 46ᵉ module de `Strategy.Proofs` (**`EvenExponentsTight.lean`**, `2 429` l., `7 805` jobs), prouvant inconditionnellement en `100 % ℕ/ℤ/ZMod` **Hagis–McDaniel cubique complet** (fermant enfin la branche historique `q₀ ≡ 1 (mod 3)` de `T5` grâce à `EisensteinDescent` et Pocklington via `powModFuelK6`) ainsi que 3 congruences de Kanold (`11 ∣ n`, `13 ∣ n`, `5 ∣ n`) et le filtre `descartesSpoof`.
- **Track B + Track C (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[ESQUISSE COMPLÈTE]`)** : deux percées majeures prêtes à formaliser après rédaction de leurs DAGs Markdown — (1) percée inconditionnelle Axe 4 **`rad(n)^8 < n^5`** (`RadicalRegimeTightV2.lean`, ~600 l., `100 % ℕ`, avec `16875 * rad(n)^8 < n^5` et sous-`5/8` `7/12`) ; (2) abaissement du plafond Volet B à `e₀ ≤ 3` (`2e₀ + 1` composé + `drop_q0`) et fermetures Volet A `e₀ = 3, g = 7` / `e₀ = 4`, avec falsification rapide des impasses (`k = 6`, Pell `(3, 1321442641, 2288805793)`, sommets `{0, 1}^k`, courbe 1D `ResLockBAlpha5V5`, `n = 496`).

## 5. Prochaines priorités (`state/backlog.md`)
- **Track A (Sprint 20)** : soit achever la Passe 2 optionnelle de **`T13a`** (`EvenExponentsTight.lean` : `e_q = 5 → False` / `e_q = 6 → False`), soit (recommandé, plus fort impact global) formaliser directement **`T13c` Axe 4 (`strategy/Strategy/Proofs/RadicalRegimeTightV2.lean` — `rad(n)^8 < n^5`, ~600 l., `100 % ℕ`)** dès finalisation du DAG `sprint_20_trackC_dag.md` + sondes Lean `--stdin`.
- **Track B (Sprint 20)** : finaliser **`T13b`** en écrivant le DAG Markdown `proofs_or_notes/track_b/sprint_20_trackB_dag.md` (incluant `k = 1`, `drop_q0`, `2e₀ + 1` composé, `e₀ = 3, g = 7` et `e₀ = 4` Volet A) + sondes Lean `--stdin` (`sprints_bloques` actuellement à `1` : livrer le DAG au Sprint 20 pour éviter la rotation à `2`).
- **Track C (Sprint 20)** : livrer en priorité le DAG Markdown `proofs_or_notes/track_b/sprint_20_trackC_dag.md` pour **`RadicalRegimeTightV2.lean`** (sondes Lean `--stdin` sur le blueprint déjà complet), sans bloquer sur le volet secondaire `Lock B α = 5` (`sprints_bloques` actuellement à `1`).
