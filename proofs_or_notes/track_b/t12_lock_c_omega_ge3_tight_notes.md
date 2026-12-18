# Note de reprise exploratoire — T12 : `LockCOmegaGeThreeTight.lean` (Murs résiduels de `α = 1 ∧ 3 ≤ ω(d)`)

- **Origine** : Travail exploratoire lancé en parallèle sur **Track B** au **Sprint 18 (Cycle 44)** (journal `logs/lean_run_20261217_2300_sprint_18_trackB.log`, script exact [`proofs_or_notes/scripts/sprint_18_trackB_t11_falsify.py`](../scripts/sprint_18_trackB_t11_falsify.py)).
- **Note de nommage** : Le script du Sprint 18 portait le suffixe `t11` avant consolidation du backlog ; cette piste est officiellement renumérotée **`T12`** afin de la distinguer proprement de **`T11` (`AssemblyStatusV4.lean`)**, déjà formalisée et prouvée.
- **Statut global** : **`[VÉRIFIÉ NUMÉRIQUEMENT]`** (batterie Python/SymPy exacte `int`/`Fraction`/`Rational`, **zéro `float`**, exécutée en **`0.44 s`**, `exit 0`), **non encore formalisée en Lean 4** (`[CONJECTURE / NON PROUVÉ]` pour les futurs théorèmes Lean).

---

## 1. Objectif mathématique (au-delà de `T9` `LockCOmegaGeThreeDeep.lean`)

Dans [AssemblyStatusV4.lean](../../strategy/Strategy/Proofs/AssemblyStatusV4.lean) (via [LockCOmegaGeThreeDeep.lean](../../strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean)), la strate `P.α = 1 ∧ 3 ≤ ω(P.index)` est déjà fermée sous *abc* dès que `IsLockCOmegaThreeCaptured P q₀` (en particulier `ω(d) = 3, g ∣ 2e₀+1, q₀ = max(d.pf), e₀ ≥ 4`, ou `ω(d) = k, k + 4 ≤ 2e₀`).
La piste **T12** vise les **trois murs immédiatement au-delà de T9** :
1. **Mur 1 (`ω(d) = 3, g = 1, e₀ = 3, q₀ = max(d.pf)`)** : dernier sous-cas `e₀ ≥ 3` restant sur `ω(d) = 3, g = 1`.
2. **Mur 2 (`1 < g_unram`, suppression de `g ∣ 2e₀ + 1`)** : élimination universelle de la partie non ramifiée `g_unram` par couplage *abc* à 2 équations.
3. **Mur 3 (suppression de `q₀ = max(d.pf)`)** : fermeture du régime `q₀ < q_max` pour tout `k ≥ 2` dès `k + 1 ≤ 2 e_max` (et cartographie fine de `k = 3, e_max = 1`).

---

## 2. Résultats vérifiés et contre-exemples exacts (`sprint_18_trackB_t11_falsify.py`)

### A. Compression des petits premiers (`q₁ < q₂ < q₀`, Test 1)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` + preuve algébrique élémentaire (`1A`)** : pour `e₁ = 1`, `σ(q₁²) = q₁² + q₁ + 1` ne peut **jamais** être un produit de `≥ 2` facteurs premiers strictement supérieurs à `q₁` (car `r₁ · r₂ ≥ (q₁ + 1)² > q₁² + q₁ + 1`). `0` contre-exemple jusqu'à `q₁ ≤ 10 000`.
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` (`1B`)** : sur `3 ≤ q₁ < q₂ < q₀ ≤ 10 000`, `q₂² + q₂ + 1 = q₁^a · q₀^b` a `0` solution pour `b ≥ 2` et `0` solution pour `b = 0` ; pour `b = 1, a ≥ 2`, toutes les solutions vérifient `(q₁ q₂)² < q₀³` ; et `(e₁ = 1, e₂ = 1, b = 1, a ≥ 2)` est algébriquement impossible en nombres premiers impairs (encadrement exact par `f(q₁² + k)` et `f(q₁² + k + 1)`).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]` (`1B`, cas `b = 1, a = 1` sans couplage)** : `20/55` triples `q₂² + q₂ + 1 = q₁ q₀` violent `(q₁ q₂)² < q₀³`, par exemple **`(2269, 2351, 2437)`** (`2351² + 2351 + 1 = 2269 · 2437`, $\log(q_1 q_2)/\log(q_0) \approx 1{,}986$). **Conclusion** : le couplage avec `σ(q₁^(2e₁)) ∣ d` est indispensable (ne laisse que `(3, 13, 61)` jusqu'à `10 000`).
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` / `[RÉFUTÉ]` (`1C–1D`, seuils `ε = 1/N` pour `e₀ = 3, g = 1`)** :
  - **`[RÉFUTÉ]`** : `ε = 1/24` (marge `-1/32`) et `ε = 1/27` (marge `0`) **échouent** à fermer `e₀ = 3, g = 1`.
  - **`[VÉRIFIÉ NUMÉRIQUEMENT]`** : avec compression serrée (`rad < q₁² q₂ q₀`, seuil `N ≥ 19`), le plus petit entier fermant `e₀ = 3, g = 1` est **`N = 28` (`ε = 1/28`, marge `+1/112`)**, et **`ε = 1/32`** passe même avec compression lâche (`N = 48` donne `marge = 7/64`, `N = 96` unifié).

### B. Élimination de `1 < g_unram` et piège `G = gcd(q₀^(2e₀+1), g(q₀ - 1) - 1)` (Test 2)
- **`[RÉFUTÉ + CONTRE-EXEMPLE]` (`2A`)** : on ne peut **pas** supposer `gcd(q₀^(2e₀+1), g(q₀ - 1) - 1) = 1` : le script exhibe des témoins arithmétiques réels (dont `q₀ = 5, e₀ = 4, p = 589?` / `g = 19, q₀ = 5 → G = 25` et témoins premiers `p ≡ 1 [MOD 4]` avec `q₀ ∣ g + 1`, y compris `G ≥ q₀²`). En revanche, `G < q₀^(2e₀+1)` et `q₀ ∣ P.index` sont prouvés algébriquement pour tout `q₀ ≥ 3, e₀ ≥ 1`.
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` (`2B`)** : dans l'équation réduite `A/G + B/G = C/G`, la division par `G = q₀^t` abaisse le radical d'un facteur `G` ; le script confirme le régime `e₀ ≥ 5` / seuil unifié `ε = 1/96` et réfute `e₀ = 4` en général sans contrainte supplémentaire sur `g_unram`.

### C. Suppression de `q₀ = max(d.pf)` (`q₀ < q_max`, Test 3)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` (`3A`)** : pour tout `k ≥ 2` et `k + 1 ≤ 2 e_max` (donc `2 e_max + 1 ≥ k + 2`), *abc* à `ε = 1/(k + 2)` (ou `1/(2k + 4)`) borne directement `q_max` (ex. `k = 3, e_max ≥ 2 → q_max⁵ < K(1/24)⁶`, donc `rad(d) < M₀⁴`).
- **`[RÉFUTÉ + CONTRE-EXEMPLE]` (`3B`, cas `k = 3, e_max = 1`)** : pour `q₃² + q₃ + 1 = q₁^{a₁} q₂^{a₂}` avec `a₁ + a₂ = 3`, les solutions de Pell **`(3, 181, 313)`** et **`(3, 1321442641, 2288805793)`** (ainsi que `(31, 283, 521)`) satisfont **toutes** `q₁ q₂ > q₃`, empêchant une borne *abc* à une seule équation ; en revanche, `0/4` triples jusqu'à `10 000` survivent au couplage avec `σ(q_other^(2e_other))` (`3C`).

### D. Constantes élémentaires `c < K(1/N)` et filtre `descartesSpoof` (Test 4)
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` (`4B`)** : via le triplet `3 + 5³ = 2⁷` (`rad = 30`), l'inégalité entière `45^N · 30 < 64^N` prouve **`3 < K(1/N)` pour tout `N ≥ 10`** (et `30 · 3^N < 4^N` pour tout `N ≥ 12`), et via `1 + 2 · 3⁷ = 5⁴ · 7` (`rad = 210`), **`10 < K(1/N)` pour tout `N ≥ 8`**.
- **`[VÉRIFIÉ NUMÉRIQUEMENT]` (`4A`, `descartesSpoof`)** : `N = 198 585 576 189`, `d = 819 = 3² · 7 · 13`, `ω(d) = 3`, `rad(d) = 273 < 345`, `m₀ = 3003 < 3315`, cohérent avec `1A` (`σ(3²) = 13`) et séparé par `22021 = 19² · 61` composite.

---

## 3. Feuille de route recommandée pour un collègue souhaitant formaliser `T12`

1. Re-exécuter `PYTHONDONTWRITEBYTECODE=1 python3 proofs_or_notes/scripts/sprint_18_trackB_t11_falsify.py` (`0.44 s`) pour inspecter l'intégralité des marges et tables.
2. Commencer par les **2 théorèmes les plus accessibles et indépendants** (chacun `~200–350` lignes dans un futur `LockCOmegaGeThreeTight.lean`) :
   - **Théorème T12.1 (`q₀ < q_max`, Test 3A)** : pour `P.α = 1, 2 ≤ ω(d) = k, q_max ≠ q₀, k + 1 ≤ 2 e_max`, borne explicite sur `q_max` et `rad(d)` sous `EffectiveABC` (ferme immédiatement `k = 3, e_max ≥ 2` sans hypothèse `q₀ = max(d.pf)` !).
   - **Théorème T12.2 (`ω(d) = 3, g = 1, e₀ = 3`, Test 1A–1D)** : compression `(q₁, q₂, q₀)` + coupe `ε = 1/28` (ou `1/36`), complétant la fermeture de tout `e₀ ≥ 3` sur `ω(d) = 3, g = 1, q₀ = max(d.pf)`.
3. Traiter ensuite `1 < g_unram` (`Test 2`) en divisant systématiquement par `G = Nat.gcd (q₀ ^ (2 * e₀ + 1)) (g * (q₀ - 1) - 1)` avant d'appliquer *abc*.
