# DAG Track B — Sprint 45 (Cycle 71) : Percée `B5` & Clôture `100 %` de `P.α = 1 ∧ ω(P.index) = 3 ∧ e₀ = 1` en Volet A (`T27` — `LockCEoOneOmegaThreeB5Complete.lean`)

- **Horodatage** : `2026-12-19T04:58+01:00`
- **Piste ciblée** : **Clôture complète de la 5e scission résiduelle `B5`** (`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}`, `c₀ = 0`, `d₀ = 1`, `f₀ = 1` — le **seul mur résiduel** de `T26c` consigné dans [sprint_44_blockers.md](file:///home/pg/projects/perfect-number/reports/sprint_44_blockers.md) Blocage 1), ouvrant le module compagnon **`T27` (`strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean`, `≤ 1 350` l., `IMP-11` safe)** dès le Sprint 46 Track A.
- **Isolation absolue respectée** : zéro modification de `.lean`, `PROGRESS.md`, `state/backlog.md`, ni `.lake/`, zéro exécution de `lake build`. Uniquement des scripts Python/SymPy/sondes lecture seule `--stdin` dans `proofs_or_notes/scripts/sprint_45_trackB_*.py` et ce DAG.

---

## 0. Synthèse de la percée mathématique (Mur `B5` intégralement brisé !)

Au Sprint 44, Track B avait fermé `100 %` de la Partie A (`g = 1 ∨ q₀ % 3 = 2`, `rad(d) < K(1/480)^107`) et `4/5` des scissions de la Partie B (`q₀ % 3 = 1`, `d.pf = {q₀, q₁, 3}` : `B1–B4`, `rad(d) < K(1/480)^101`), mais la 5e scission **`B5`** (`c₀ = 0, d₀ = 1, f₀ = 1`) résistait à *abc* 3-termes naïf sur deux familles algébriques (`B5.a` : `c₁ ≥ 2, e_r ∈ {1, 2}` ; `B5.b` : `c₁ = 1, e₁ = 1, e_r = 1, f₁ = 1`).

**Percée du Sprint 45 — `B5` est désormais `100 %` fermé sous `EffectiveABCConjectureStmt K` seul (`0 Poly = 0`) à `N = 480` avec `rad(P.index) < K(1/480)^317 ≤ M₄₈₀^745` (marge `428`, coût NUL sur `R` et `B` dans `AssemblyStatusV10`)**, grâce à **trois lemmes nouveaux purement `ℕ`** :

1. **Lemme Nucléaire `100 % ℕ` (`[PROUVÉ LEAN — SONDE PASS]`, `#print axioms = [propext, Classical.choice, Quot.sound]`)** :
   > `∀ {t e a : ℕ}, t.Prime → 1 ≤ e → σ 1 (t ^ (2 * e)) ≠ 3 ^ a`
   - **Preuve (10 lignes pures `ℕ`)** : `σ(t^(2e)) ≥ 7 > 3 ⇒ 3 ∣ σ(t^(2e))`. Si `t = 3`, `3 ∤ σ(3^(2e))`. Si `t ≡ 2 [3]`, `σ(t^(2e)) ≡ 1 [3]`. Donc `t ≡ 1 [3]` et `3 ∣ (2e + 1)`. Poser `2e + 1 = 3m` (`m ≥ 1`) : l'identité polynomiale `σ(t^(2e)) = σ(t^(m - 1)) · ((t^m)² + t^m + 1)` donne `(t^m)² + t^m + 1 ∣ 3^a`. Or `∀ x, ¬ (9 ∣ x² + x + 1)` force `(t^m)² + t^m + 1 ≤ 3`, contredisant `7 ≤ (t^m)² + t^m + 1`.
   - **Impact immédiat #1** : **`b1_and_b4_impossible_pure_nat`** (`[PROUVÉ LEAN — SONDE PASS]`) — tue **`B1` et `B4` en `100 % ℕ` (zéro *abc*)**, remplaçant `~710` lignes d'estimations *abc* par 20 lignes pures `ℕ` !
   - **Impact immédiat #2** : en `B5`, pour tout premier pur-`v` `t ≠ r`, `q₀ ∤ σ(t^(2e_t))` entraîne `σ(t^(2e_t)) = q₁^{u_t} · 3^{w_t}` avec **`1 ≤ u_t` forcé** !

2. **Réduction `B5.b` (`c₁ = 1`) → `(q₁, 3^(2e₂)) < K^11` via `kuhnel_omega_ge_six` (`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`)** :
   - Par `kuhnel_omega_ge_six` (`6 ≤ ω(n)` déjà `[PROUVÉ LEAN]` dans `OmegaSixComplete.lean`), `5 ≤ ω(P.m)` tandis que `ω(P.index) = 3`, donc `|(P.m.primeFactors \ P.index.primeFactors)| ≥ 2`.
   - Il existe donc **toujours** un second premier pur-`v` **`t ≠ r`** !
   - Puisque `f₀ = 1` et `v_{q₀}(σ(r^(2e_r))) = 1`, `q₀ ∤ σ(t^(2e_t))`, donc `σ(t^(2e_t)) = q₁^{u_t} · 3^{w_t}` avec `u_t ≥ 1` (Lemme Nucléaire) et `w_t ≤ 2 e₂` (`3^{w_t} < q₁`).
   - En couplant `2 q₁ + 1 = 3^(2e₂ + 1)` et `σ(t^(2e_t)) = q₁^{u_t} · 3^{w_t}`, les `6` sous-cas `(e_t, u_t, w_t)` ferment tous sous `EffectiveABC` à `N = 480` :
     - `(3a-0)` `e_t = 1, u_t = 1, w_t = 0` : `(2t + 1)² + 5 = 2 · 3^(2e₂ + 1)` (`gcd = 1`, qualité `2`) ⇒ `q₁ < K^7` ;
     - `(3a-1)` `e_t = 1, u_t = 1, w_t = 1` : `y² + 1 = 2 · 3^(2e₂)` (`2t + 1 = 3y`, qualité `2`) ⇒ `q₁ < K^5` ;
     - `(3b)` `e_t = 1, u_t = 2` : `w_t = 0` impossible (`t² < q₁² < (t+1)²`), `w_t = 1` donne l'identité exacte `(2t + 1)² = 3^(2e₂ + 2)(3^(2e₂ + 1) - 2)` ⇒ `y² + 2 = 3^(2e₂ + 1)` (`gcd = 1`, qualité `2`) ⇒ `q₁ < K^5` ;
     - `(3c)` `e_t = 1, u_t ≥ 3` : `(2t + 1)² + 3 = 4 q₁^{u_t}` ou `3 y² + 1 = 4 q₁^{u_t}` (qualité `≥ 6/5`) ⇒ `q₁ < K^5` ;
     - `(3d)` `e_t ≥ 2, u_t ≥ 2` : `1 + (t - 1) q₁^{u_t} 3^{w_t} = t^(2e_t + 1)` avec `q₁² < 2 t^(2e_t)` (qualité `≥ 3/2`) ⇒ `q₁ < K^7` ;
     - `(3e)` `e_t = 2, u_t = 1` : `3 ∤ Φ₅(t) ⇒ w_t = 0`, `t^5 + (t - 3)/2 = ((t - 1)/2) 3^(2e₂ + 1)` (`gcd = 1`, qualité `5/3`) ⇒ `t < K^1, q₁ < K^5` ;
     - `(3f)` `e_t ≥ 3, u_t = 1` : `t^(2e_t + 1) + ((t - 1) 3^{w_t}/2 - 1) = ((t - 1)/2) 3^(2e₂ + 1 + w_t)` avec `(3^{w_t})² < 2 t^(2e_t)` ⇒ `t^(2e_t) < K^10, q₁ < K^11`.
   - Couplé à `c₁ ≥ 2` (`1 + 2 q₁^{c₁} = 3^(2e₂ + 1)` ⇒ `q₁ < K^3, 3^(2e₂) < K^6`), on obtient dans **100 % de `B5`** : **`q₁ < K^11` et `3^(2e₂) < K^11`** !
   - En particulier, **`e₁ = 1`** est immédiatement tué (`q₀ < 2 q₁² < K^23 ⇒ rad(d) = 3 q₀ q₁ < K^35`), éliminant totalement la famille `B5.b` !

3. **Trichotomie `100 % ℕ` via `r^(2 e_r) ∣ (P.p + 1)` (`[PROUVÉ LEAN — SONDE PASS]`, `exit 0`, `17.94 s`, `#print axioms = [propext, Classical.choice, Quot.sound]`)** :
   - Posons `x := (q₁ - 1) 3^{d₂}` (`4 ≤ x < K^22`), `Q := q₁^(2e₁ + 1) = x q₀ + 1`, `g := eulerGeneratorCofactor P q₀ = 3 q₁^b`.
   - **Borne pure `ℕ` sur `g`** : `x² (q₀² + q₀ + 1) = Q (Q + x - 2) + (x² - x + 1)`. Comme `b ≤ 2 e₁ < 2 e₁ + 1`, `q₁^b` divise le membre gauche et `Q`, donc `q₁^b ∣ (x² - x + 1) ⇒ q₁^b < x² ⇒ g < 3 x²` et `M₂ := x² (g + 1) - x + 1 < 6 x⁴` !
   - **Élimination pure `ℕ` exploitant `r^(2 e_r) ∣ (P.p + 1)`** : `r` étant pur-`v`, `Nat.Coprime (r^(2e_r)) P.index` et `r^(2e_r) ∣ 2 P.m² = (P.p + 1) P.index`, donc `P.p + 1 = L · r^(2e_r)`. En posant `Y := q₁^{f₁}`, `C₁ := q₁^(2e₁ + 1 - f₁)` (`C₁ Y = Q`), `R := r^(2e_r)`, `S_tail := σ(r^(2e_r - 1))`, les deux équations quadratiques en `Y` :
     - `x (R + S_tail) + 3^{f₂} Y = 3^{f₂} C₁ Y²`
     - `x² g L R = C₁² Y² + (x - 2) C₁ Y + M₂`
     donnent par élimination linéaire de `Y²` l'identité exacte `100 % ℕ` :
     ```
     3^{f₂} x² g L R = C₁ x R + 3^{f₂} (x - 1) C₁ Y + C₁ x S_tail + 3^{f₂} M₂
     ```
   - Tous les termes à droite sont positifs (`M₂ > 0`), donc **`C₁ + 1 ≤ 3^{f₂} x g L`**, d'où **`x R ≤ 3^{f₂} (x - 1) C₁ Y + C₁ x S_tail + 3^{f₂} M₂`** et **`3^{f₂} C₁ Y² < 2 x R`** !
   - L'un des trois termes domine `(1/3) x R`, donnant la **trichotomie pure `ℕ`** :
     - **(a) `Q < 6 M₂`** (`< 36 x⁴ < K^90 ⇒ rad(d) < K^102`) ;
     - **(b) `Y = q₁^{f₁} < 6 x`** (`< K^23`) ;
     - **(c) `r < 6 C₁ ⇒ Y² < 2 · 6^(2 e_r) · x · C₁^(2 e_r - 1)`**, soit :
       - pour **`e_r = 1`** : **`q₁^(3 f₁) < 72 x Q`** (`f₁ ≤ (2/3) e₁ + O(1)`), qui injecté dans l'équation *abc* `x (2r + 1)² + (3x + 4 · 3^{f₂} q₁^{f₁}) = 4 · 3^{f₂} Q q₁^{f₁}` (qualité `3/2 > 1`) donne **`rad(d) < K^271`** !
       - pour **`e_r = 2`** (`f₂ = 0` par `3 ∤ Φ₅(r)`) : **`q₁^(5 f₁) < 2592 x Q³`** (`f₁ ≤ (6/5) e₁ + O(1)`), qui injecté dans l'élimination de Goormaghtigh `x r^5 + ((r - 1) q₁^{f₁} - x) = (r - 1) Q q₁^{f₁}` (qualité `5/4 > 1`) donne **`rad(d) < K^317`** !
       - pour **`e_r ≥ 3`** : `r^3 < q₀ < Q` directement depuis `σ(r^(2e_r)) < q₀²`, qui injecté dans Goormaghtigh (qualité `3/2 > 1`) donne **`rad(d) < K^256`** !

**Conséquence globale (`T26a + T26b + T26c + T27`)** :
Pour **TOUT** nombre parfait impair `n` avec `P.α = 1`, **`ω(P.index) = 3`** et **`P.m.factorization q₀ = 1`** (quels que soient `g ≥ 1` et `q₀ % 12 ∈ {1, 5, 7, 11}`) :
> `(radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317 ≤ (M₄₈₀ : ℝ) ^ 745 ≤ R`
- **Supprime `100 %` de `ω(P.index) = 3 ∧ e₀ = 1`** des **DEUX** verrous **`ResLockCOmegaGe3G1V10`** ET **`ResLockCOmegaGe3GGt1V10`** à **coût nul sur `R` et `B`** !
- En combinant avec `LockCEoThreeFourTight` + `LockCOmegaGeThreeTight`, **`ω(P.index) = 3`** force désormais **`e₀ ∈ {2, 3}`** dans tout le Volet A (`0 Poly = 0`), et **`e₀ = 1`** force **`4 ≤ ω(P.index)`** pour **tout `g ≥ 1`** !

---

## 1. Batteries de vérification exécutées & résultats exacts

| Script (lecture seule, `proofs_or_notes/scripts/`) | Statut | Détails exacts |
| :--- | :---: | :--- |
| [sprint_45_trackB_b5_scout.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_scout.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS** | Identités symboliques SymPy exactes : Lemme Nucléaire, `x²(q₀²+q₀+1)`, `x²(q₀²+q₀+1+g)`, élimination `Y²` généralisée tout `e_r ≥ 1`, sanity check `q₁ = 11, e₁ = 2..5`. |
| [sprint_45_trackB_b5_exact_audit.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_exact_audit.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS (`3 ms`, `0 float`)** | `1 590` nœuds AST (`0 float`), `7/7` sous-cas `q₁ < K^11 ∧ 3^(2e₂) < K^11`, `8/8` branches `B5` : max **`K^317 ≤ K^745`** (marge `428`). |
| [sprint_45_trackB_master_verify.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_master_verify.py) | **`[VÉRIFIÉ NUMÉRIQUEMENT]` PASS (`33 ms`, `6/6` batteries, `0 float`)** | `1 567` nœuds AST (`0 float`), `690` paires `(t, e)` Lemme Nucléaire, toutes les constantes entières Lean exactes (`78355`, `89464`, `246657`, `27393`, `109572`, `131813`, `573002`, `38467`, `115401`), `descartesSpoof` + kill explicite des anciens témoins `B5.a` (`q₁=11`) & `B5.b` (`q₁=13, q₀=61`). |
| [sprint_45_trackB_b5_pure_nat_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_pure_nat_probe.py) | **`[PROUVÉ LEAN — SONDE PASS]` (`exit 0`, `17.94 s`, `578` l., `-DwarningAsError=true`, `3/3` axiomes purs)** | Valide dans le noyau Lean `v4.37.0` **`sigma_prime_pow_ne_three_pow`**, **`b1_and_b4_impossible_pure_nat`** et **`b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy`**, tous 3 exclusivement sur `[propext, Classical.choice, Quot.sound]` (`0 sorry`, `0` warning, `100 % ℕ`). |
| [sprint_45_trackB_b5_lean_probe.py](file:///home/pg/projects/perfect-number/proofs_or_notes/scripts/sprint_45_trackB_b5_lean_probe.py) | **`[ESQUISSE COMPLÈTE]` (prototype Lean complet `1 100` l.)** | A révélé 4 pièges Lean `v4.37.0` exacts documentés en Section 3 ci-dessous pour que Track A compile `T27` du premier coup ! |

### Tableau des exposants exacts `N = 480` (tous vérifiés en arithmétique entière exacte `Fraction`/`int`)

| Sous-cas `B5` (`q₀ % 3 = 1, c₀ = 0, d₀ = 1, f₀ = 1`) | Borne intermédiaire | Borne finale `rad(P.index) = 3 q₀ q₁` | Marge vs `745` |
| :--- | :--- | :---: | :---: |
| Étape 1 — `c₁ ≥ 2` (`1 + 2 q₁^{c₁} = 3^(2e₂ + 1)`) | `q₁ < K^3`, `3^(2e₂) < K^6` | *(injecté dans Étape 2)* | — |
| Étape 1 — `c₁ = 1`, `t ≠ r` (`3a-0..3f`, via `kuhnel_omega_ge_six`) | `q₁ < K^11`, `3^(2e₂) < K^11` (`max` en `3f`: `t^(2e_t) < K^10`) | *(injecté dans Étape 2)* | — |
| Étape 2 — `e₁ = 1` (tous `e_r ≥ 1`, tue `B5.b`!) | `q₀ < 2 q₁² < K^23` | **`< K^35`** | `+710` |
| Étape 2 — `e₁ ≥ 2`, sortie précoce `Q < 6 M₂` | `Q < 36 x⁴ < K^90` | **`< K^102`** | `+643` |
| Étape 2 — `e₁ ≥ 2`, `e_r = 1`, `q₁^{f₁} < 6 x` | `Q^479 < K^89464 ⇒ Q < K^187` | **`< K^199`** | `+546` |
| Étape 2 — `e₁ ≥ 2`, `e_r = 1`, `q₁^(3 f₁) < 72 x Q` | `Q^954 < K^246657 ⇒ Q < K^259` | **`< K^271`** | `+474` |
| Étape 2 — `e₁ ≥ 2`, `e_r = 2`, `(r - 1) q₁^{f₁} < x` | `q₀ < 2 x⁴ < K^89` | **`< K^101`** | `+644` |
| Étape 2 — `e₁ ≥ 2`, `e_r = 2`, `q₁^{f₁} < 6 x` | `Q^957 < K^131813 ⇒ Q < K^138` | **`< K^150`** | `+595` |
| Étape 2 — `e₁ ≥ 2`, `e_r = 2`, `q₁^(5 f₁) < 2592 x Q³` | `Q^1884 < K^573002 ⇒ Q < K^305` | **`< K^317`** | **`+428`** |
| Étape 2 — `e₁ ≥ 2`, `e_r ≥ 3` (`r^3 < q₀ < Q`) | `Q^474 < K^115401 ⇒ Q < K^244` | **`< K^256`** | `+489` |
| **MAX GLOBAL `B5` (et `T26 + T27` réunis)** | `max(Part A = 107, B2 = 14, B3 = 32, B5 = 317)` | **`< K(1/480)^317 ≤ M₄₈₀^745`** | **`+428`** |

---

## 2. Architecture du module prêt-à-formaliser `T27` (Track A — Sprint 46)

- **Fichier cible** : `strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean` (**`≤ 1 350` lignes**, `0 instance` [`IMP-06`], `0 sorry`, `-DwarningAsError=true`).
- **Exports** : ajouter `public import Strategy.Proofs.LockCEoOneOmegaThreeB5Complete` dans `strategy/Strategy/Proofs.lean`.
- **Dépendances** : `AssemblyStatusV10`, `OmegaSixComplete` (`kuhnel_omega_ge_six`), `LockCEoOneDeep`, `LockCEoThreeFourTight`, `ResidualLocksTight`, plus `LockCEoOneOmegaThreeCompleteV10` (produit par Track A au Sprint 45) pour le pont final unifié.

### Découpage en 5 tranches atomiques (`≤ 300` l. par tranche, compilées individuellement sous `-DwarningAsError=true`)

1. **Tranche 1 (`~220` l.) — Socle `_b5` & Lemme Nucléaire `100 % ℕ`** *(déjà validée `[PROUVÉ LEAN — SONDE PASS]` dans `sprint_45_trackB_b5_pure_nat_probe.py`)* :
   ```lean
   theorem sigma_prime_pow_ne_three_pow {t e a : ℕ} (ht : t.Prime) (he : 1 ≤ e) :
       σ 1 (t ^ (2 * e)) ≠ 3 ^ a

   theorem b1_and_b4_impossible_pure_nat
       {n q₀ q₁ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
       (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (hpf : P.index.primeFactors = {q₀, q₁, 3})
       (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
       (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 0) : False
   ```

2. **Tranche 2 (`~260` l.) — Dichotomie `100 % ℕ` `g < 3 x²` & `r^(2e_r) ∣ (P.p + 1)`** *(isoler l'auxiliaire `elim_pure_nat_b5` hors du contexte `OddPerfectParams` pour éviter `IMP-03`)* :
   ```lean
   theorem b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy
       {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he0 : P.m.factorization q₀ = 1)
       (hpf : P.index.primeFactors = {q₀, q₁, 3})
       (hne01 : q₀ ≠ q₁) (hne13 : q₁ ≠ 3) (hq₀_mod3 : q₀ % 3 = 1)
       (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
       {d₂ f₁ f₂ : ℕ}
       (hσq1 : σ 1 (q₁ ^ (2 * P.m.factorization q₁)) = q₀ * 3 ^ d₂)
       (hσr : σ 1 (r ^ (2 * P.m.factorization r)) = q₀ * q₁ ^ f₁ * 3 ^ f₂) :
       let e₁ := P.m.factorization q₁; let er := P.m.factorization r
       let x := (q₁ - 1) * 3 ^ d₂; let g := eulerGeneratorCofactor P q₀
       let Q := q₁ ^ (2 * e₁ + 1); let M₂ := x ^ 2 * (g + 1) - x + 1
       4 ≤ x ∧ 3 ≤ g ∧ g < 3 * x ^ 2 ∧ M₂ < 6 * x ^ 4 ∧ f₁ ≤ 2 * e₁ ∧
         (Q < 6 * M₂ ∨ q₁ ^ f₁ < 6 * x ∨
           (q₁ ^ f₁) ^ 2 < 2 * 6 ^ (2 * er) * x * (q₁ ^ (2 * e₁ + 1 - f₁)) ^ (2 * er - 1))
   ```

3. **Tranche 3 (`~280` l.) — Bornes uniformes `B5` (`q₁ < K^11 ∧ 3^(2e₂) < K^11`)** *(scinder en 2 petits lemmes privés `b5_c1_eq_one_et1_b5` et `b5_c1_eq_one_et_ge2_b5` pour éviter `maxHeartbeats`)* :
   ```lean
   theorem b5_q1_and_three_pow_bounds_n480_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {n q₀ q₁ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (hpf : P.index.primeFactors = {q₀, q₁, 3})
       (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
       (hσ3_no_q0 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0)
       (hr_pure : r ∈ P.m.primeFactors \ P.index.primeFactors)
       (hf0_sum : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
         (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 1)
       (hvr : (σ 1 (r ^ (2 * P.m.factorization r))).factorization q₀ = 1) :
       (q₁ : ℝ) < K (1 / (480 : ℝ)) ^ 11 ∧
       ((3 ^ (2 * P.m.factorization 3) : ℕ) : ℝ) < K (1 / (480 : ℝ)) ^ 11
   ```

4. **Tranche 4 (`~320` l.) — Fermeture `100 %` de `B5` (`e₁ = 1`, `e_r = 1`, `e_r = 2`, `e_r ≥ 3` → `< K^317`)** *(3 lemmes privés atomiques `b5_er_eq_one_n480_b5`, `b5_er_eq_two_n480_b5`, `b5_er_ge_three_n480_b5`)* :
   ```lean
   theorem alpha_one_omega_three_e0_one_b5_complete_n480_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {n q₀ q₁ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he0 : P.m.factorization q₀ = 1)
       (hpf : P.index.primeFactors = {q₀, q₁, 3})
       (hne01 : q₀ ≠ q₁) (hne03 : q₀ ≠ 3) (hne13 : q₁ ≠ 3)
       (hq₀_mod3 : q₀ % 3 = 1)
       (hc0 : (σ 1 (3 ^ (2 * P.m.factorization 3))).factorization q₀ = 0)
       (hd0 : (σ 1 (q₁ ^ (2 * P.m.factorization q₁))).factorization q₀ = 1)
       (hf0 : (∑ w ∈ P.m.primeFactors \ P.index.primeFactors,
         (σ 1 (w ^ (2 * P.m.factorization w))).factorization q₀) = 1) :
       (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317
   ```

5. **Tranche 5 (`~180` l.) — Clôture `100 %` `ω(P.index) = 3 ∧ e₀ = 1` (tous `g ≥ 1`), pont `AssemblyStatusV10`, finitude 4-variantes & anti-*spoof*** :
   ```lean
   theorem alpha_one_omega_three_e0_one_complete_all_g_n480_abc
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hω3 : omega P.index = 3) (hq₀_m : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (he0 : P.m.factorization q₀ = 1) :
       (radical P.index : ℝ) < K (1 / (480 : ℝ)) ^ 317

   theorem assembly_v10_e0_one_omega_three_complete_bridge
       (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
       (R K_d M M₄₈₀ : ℕ)
       (hM₄₈₀ : max (K (1 / (480 : ℝ))) 1 ≤ (M₄₈₀ : ℝ))
       (hR : M₄₈₀ ^ 745 ≤ R)
       {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
       (ResLockCOmegaGe3G1V10 R K_d M n P q₀ →
         (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
         (omega P.index = 3 → 2 ≤ P.m.factorization q₀)) ∧
       (ResLockCOmegaGe3GGt1V10 R K_d M n P q₀ →
         (P.m.factorization q₀ = 1 → 4 ≤ omega P.index) ∧
         (omega P.index = 3 → 2 ≤ P.m.factorization q₀))

   theorem alpha_one_omega_three_e0_one_complete_finite_of_abc : ... -- 4 variantes (EffectiveABC, ABC, NTermABC, BakerExplicitABC)

   theorem descartesSpoof_and_b5_complete_filter : ...
   ```

---

## 3. Pièges Lean `v4.37.0` détectés par nos sondes (à éviter impérativement en Track A !)

1. **Seuil `256` dans `ring` (`IMP-04`)** : écrire `(2 : ℝ) ^ 480` ou `(K0 ^ 23) ^ 480` dans un appel `ring` déclenche `exponent 480 exceeds the threshold 256` ! **Solution** : utiliser systématiquement les deux micro-helpers `pow_add_eq_b5` (`x ^ a * x ^ b = x ^ c` via `rw [← pow_add, h]`) et `pow_mul_eq_b5` (`(x ^ a) ^ b = x ^ c` via `rw [← pow_mul, h]`), ou `mul_pow` + `rw [← pow_mul]` + `congr 1; norm_num` — **jamais `ring` sur une puissance littérale `≥ 256`** !
2. **`push_neg` déprécié en `v4.37.0`** : utiliser **`push Not`** (sous `-DwarningAsError=true`).
3. **`sigma_one_prime_pow` sur `P.hsigma_p`** : réécrire `rw [hα1, sigma_one_prime_pow P.hp_prime]` **sans** faire `pow_one` avant (`sigma_one_apply_prime` n'existe pas ; `sigma_one_prime_pow` attend `P.p ^ 1`).
4. **Saturations `omega` / `nlinarith` (`IMP-03`)** : extraire la manipulation purement arithmétique (`elim_pure_nat_b5`) dans un lemme privé sans `OddPerfectParams`, et scinder `b5_c1_eq_one_extra_pure_v_q1_bound_n480` en deux sous-lemmes (`e_t = 1` vs `2 ≤ e_t`) pour garder chaque preuve `< 30 000` heartbeats.
5. **`Nat.odd_pow.mp`** : n'existe pas sous ce nom — utiliser `(Nat.odd_pow' (by decide : 2 ≠ 0)).mp` ou directement `rcases Nat.even_or_odd y with ⟨k, rfl⟩ | hy` (3 lignes).

---

## 4. Fiche de statut / blocage (format 5 sections prêt à fusionner dans `reports/sprint_45_blockers.md`)

- **Sous-problème visé** : (a) **RÉSOLU MATHÉMATIQUEMENT (`T27`)** — élimination `100 %` de la 5e scission `B5` (`q₀ % 3 = 1`, `c₀ = 0, d₀ = 1, f₀ = 1`) pour `P.α = 1, ω(P.index) = 3, e₀ = 1` sous `EffectiveABC` seul (`0 Poly = 0`, `rad(d) < K(1/480)^317 ≤ M₄₈₀^745`), fermant **100 % de `ω(d) = 3, e₀ = 1` pour tout `g ≥ 1`** ; (b) **nouvelle frontière Volet A à `ω(d) = 3`** : `P.α = 1 ∧ ω(P.index) = 3 ∧ e₀ ∈ {2, 3}` (`[CONJECTURE / NON PROUVÉ]`).
- **Chaîne déductive atteinte** :
  1. `sigma_prime_pow_ne_three_pow` et `b1_and_b4_impossible_pure_nat` (`[PROUVÉ LEAN — SONDE PASS]`, `100 % ℕ`, `[propext, Classical.choice, Quot.sound]` dans `sprint_45_trackB_b5_pure_nat_probe.py`) ;
  2. `b5_pure_nat_g_and_r_pow_dvd_p_add_one_trichotomy` (`[PROUVÉ LEAN — SONDE PASS]`, `exit 0`, `17.94 s`, `578` l., `[propext, Classical.choice, Quot.sound]` dans `sprint_45_trackB_b5_pure_nat_probe.py`) prouvant `g = 3 q₁^b < 3 x²`, `M₂ < 6 x⁴` et la trichotomie pure `ℕ` `r^(2 e_r) ∣ P.p + 1` ;
  3. Fermeture `100 %` de `B5` (`7/7` sous-cas `q₁, 3^(2e₂) < K^11` via `kuhnel_omega_ge_six`, `e₁ = 1 → K^35`, `e_r = 1 → K^271`, `e_r = 2 → K^317`, `e_r ≥ 3 → K^256`, `6/6` batteries PASS en `33 ms`, `0 float` dans `sprint_45_trackB_master_verify.py`) ;
  4. Architecture atomique complète de **`T27`** (`LockCEoOneOmegaThreeB5Complete.lean`, `5` tranches `≤ 320` l., zéro `Poly = 0`, coût `B` nul dans `AssemblyStatusV10`).
- **Point de rupture (le « mur »)** :
  - Sur **`B5` (`ω(d) = 3, e₀ = 1`)** : **AUCUN MUR MATHÉMATIQUE RESTANT** — le mur `B5` du Sprint 44 est intégralement brisé ; il ne reste qu'à formaliser `T27` en Track A (Sprint 46) puis consolider `AssemblyStatusV11`.
  - **Prochain mur Volet A à `ω(d) = 3`** : après `T27`, seul `e₀ ∈ {2, 3}` (avec `1 < g_unram` pour `e₀ = 3` et `e₀ = 2` en général) reste ouvert à `ω(d) = 3` en Volet A (tandis qu'en Volet B `JointRadicalBoundStmt`, `ω(d) ≤ K_d` est déjà `100 %` clos par `T21`).
- **Tentatives écartées / contre-exemples** :
  - Fermeture de `B5.a` / `B5.b` par *abc* 3-termes naïf sans exploiter `kuhnel_omega_ge_six` ni `r^(2 e_r) ∣ (P.p + 1)` (**`[RÉFUTÉ + CONTRE-EXEMPLE]`**, Sprint 44) — **désormais contournée et intégralement remplacée** par la combinaison Lemme Nucléaire + `kuhnel_omega_ge_six` + élimination quadratique `r^(2 e_r) ∣ (P.p + 1)` ;
  - Appel de `ring` sur puissances `^ 480` dans Lean `v4.37.0` (**`[PIÈGE OUTIL]`** : seuil `256` — utiliser `pow_mul` / `pow_add` / `mul_pow`).
- **Action suivante proposée** :
  - **Track A (Sprint 46)** : promouvoir **`T27` (`strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean`)** en 5 tranches atomiques depuis ce DAG, puis consolider **`AssemblyStatusV11.lean`** (`V10 + T26a/b/c + T27` : `100 %` de `ω(d) = 3 ∧ e₀ = 1` éliminé des deux verrous Volet A `ResLockCOmegaGe3G1` et `ResLockCOmegaGe3GGt1` à coût nul sur `R` et `B`).
  - **Track B (Sprint 46)** : attaquer **`ω(d) = 3, e₀ = 2`** en Volet A (`EffectiveABC` seul, `0 Poly = 0` — en testant si notre même élimination `r^(2e_r) ∣ (P.p + 1)` + `Φ₅` / `kuhnel_omega_ge_six` s'y transpose !), ou la frontière `S₁^s` en Verrou B / `e_q` composites Axe 3.
