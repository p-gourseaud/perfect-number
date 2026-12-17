# Track B — Sprint 08 (Cycle 34) : DAG complet prêt-à-formaliser pour **T1b** (`OmegaSixComplete.lean` — Kühnel 1949 complet : `kuhnel_omega_ge_six`)

- **Piste sélectionnée** : **T1b** (`strategy/Strategy/Proofs/OmegaSixComplete.lean`, priorité `P1`, statut `todo`) — *Kühnel (1949) complet — Passe 2 : Régime 4 (`P.p = q₅`), `not_five_primes_three_five_k6`, **`kuhnel_omega_ge_six`** (`6 ≤ omega n` inconditionnel) et filtre anti-spoof `descartesSpoof`*.
- **Script de vérification exact (`int`/`Fraction`, 0 `float`)** : [`proofs_or_notes/scripts/sprint_08_trackB_t1b_verify.py`](../scripts/sprint_08_trackB_t1b_verify.py) (`PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_08_trackB_t1b_verify.py` → exit `0`).
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG modulaire ultra-compact (**`4` tranches `≤ 220` lignes chacune, `~730` lignes Lean au total**, `100 % ℕ`, zéro `ℝ`, zéro `ZMod`, zéro `orderOf`, zéro `A_r / B_r`, zéro split `α = 1` vs `5 ≤ α`, zéro `instance`, zéro `maxRecDepth`), compilable **dès le Sprint 09** (même avant la fusion finale de T1a grâce à la version paramétrée `kuhnel_omega_ge_six_of_euler_eq_q5_k6c`, puis déchargé en 2 lignes dès `OmegaSixRegimes.lean` compilé).

---

## 0. Arbitrage du backlog (`state/backlog.md`, Run #6) & isolation Track B

Lecture complète de `state/backlog.md`, `PROGRESS.md` (`IMP-01` à `IMP-14`) et `PROOF_PLAN.md` :
- **T3** (`LockCStrataTight.lean`), **T4** (`LockBTightBounds.lean`) et **T6** (`RadicalRegimeTight.lean`, `rad(n)^62 < n^39`) sont **clos (`proved`)** `[PROUVÉ LEAN]`.
- **T5** (`EvenExponentsTight.lean`) est **`blocked`** (`sprints_bloques = 2`, rotation activée).
- **T2** (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$) — unique ligne `todo` marquée `Track B` — a **déjà livré son DAG Track B complet et audité** au Sprint 02 ([`sprint_02_trackB_dag.md`](sprint_02_trackB_dag.md) + `sprint_02_trackB_t2_audit.py`), et attend uniquement `kuhnel_omega_ge_six` (**T1b**) pour décharger `instGoalNoOddPerfectBelow_10_pow_17`.
- **T1a** (`OmegaSixRegimes.lean`, Régimes 1–3) est la cible active de **Track A** sur ce sprint (`t1a_modular_regimes_dag.md`).
- **T1b** (`OmegaSixComplete.lean`, Régime 4 + `kuhnel_omega_ge_six`) était la **seule piste critique `P1` sans DAG modulaire ni vérification exacte des `190` paires** ; sa livraison débloque directement Track A au Sprint 09, puis **T2** ($10^{17}$) et **T7** (`AssemblyStatusV3.lean`).

**Isolation respectée à 100 %** : lecture seule stricte sur tous les `.lean`, `PROGRESS.md`, `state/backlog.md` et `.lake/` ; zéro `lake build` ; uniquement des sondes lecture seule `lake env lean --stdin`.

---

## 1. Réduction exacte de l'espace du Régime 4 (`P.p = q₅`) : `181` paires

Sous `hpf : n.primeFactors = {3, 5, q₃, q₄, q₅}`, `5 < q₃ < q₄ < q₅` et `hp_eq : P.p = q₅`, on a immédiatement **`P.p ≠ 5`** (`5 < q₅`) et **`P.p % 4 = 1`**, d'où **`q₅ % 4 = 1`**.

Par `Strategy.Proofs.five_primes_classification_k6` `[PROUVÉ LEAN]` (`OmegaSixBase.lean`, l. 2132), les `20` paires `boundedPairsQ11K6` et `19` des `20` paires `unboundedPairsQ11K6` (qui imposent `P.p = 5 ∧ P.α = 1`) disparaissent en une ligne, réduisant exactement le Régime 4 à **`181` paires** `[VÉRIFIÉ NUMÉRIQUEMENT]` (correspondance 1:1 vérifiée entre les tables parsées de `OmegaSixBase.lean` l. 1976–2017 et la dérivation indépendante) :

| Famille | Nombre de paires | Répartition par `q₃` | Propriétés clés sous `P.p = q₅` |
| :--- | :---: | :--- | :--- |
| `(11, 13)` | `1` | `{11: 1}` | Non bornée ; `3, 5, 11, 13` non-Euler (`v_q ≥ 2` pair) |
| `unboundedPairsQ13K6` | `8` | `{13: 8}` (`q₄ ∈ [17..43]`) | Non bornées ; `3, 5, 13, q₄` non-Euler |
| `unboundedPairsGe17K6` | `70` | `{17: 47, 19: 16, 23: 6, 29: 1}` | Non bornées ; `q₃ ∈ {17, 19, 23, 29}`, `q₄ ≤ 251`, `q₃ = 19 → q₄ ≤ 89` |
| `boundedPairsQ13K6` | `10` | `{13: 10}` (`q₄ ∈ [47..89]`, `m₅ ≤ 1370`) | Bornées ; `140` produits friables, `26` candidats `q₅` |
| `boundedPairsGe17K6` | `92` | `{17: 43, 19: 18, 23: 10, 29: 8, 31: 7, 37: 4, 41: 2}` (`q₄ ≤ 509`, `m₅ ≤ 65535`) | Bornées ; `1 807` produits friables (max **`88`** sur `(17, 257, 65535)`), `323` candidats `q₅` |
| **Total Régime 4** | **`181`** | **`79` non bornées + `102` bornées** | **`0` survivant (sans aucun split `α = 1` vs `5 ≤ α` !)** |

---

## 2. Chasse aux contre-exemples & pièges réfutés avant formalisation

L'audit croisé `math-strategist` × `computational-prober` a détecté et corrigé **`7` pièges exacts** avant l'écriture d'une seule ligne de Lean :

1. **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Borne d'abondance naïve `(v₃, v₅, v_{q₃}, v_{q₄}) = (6, 6, 4, 2)` sur `unboundedPairsGe17K6`** :
   - Échoue sur **`5` contre-exemples exacts** : `(17, 229)` (`~1.999937`), `(17, 233)` (`~1.999787`), `(17, 239)` (`~1.999572`), `(17, 241)` (`~1.999502`), `(17, 251)` (`~1.999173 < 2`).
   - **Correctif `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** : `v₃ = 6` est impossible sur les `70` paires (car `σ(3^6) = 1093` est premier, force `q₅ = 1093` puisque `q₄ ≤ 251`, d'où `547 ∣ 1094 = P.p + 1`, impossible puisque `q₄ ≤ 251 < 547 < 1093` !). Donc **`8 ≤ v₃`**, et `(8, 6, 4, 2)` passe les **`70 / 70`** paires `unboundedPairsGe17K6` (minimum exact en `(17, 251)` : `1078870103348276083 / 539427635691890625 ≈ 2.000027 > 2`).
2. **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Borne d'abondance naïve `(2, 2, 2, 2)` sur `q₃ ≤ 13`** :
   - Échoue sur **`3` contre-exemples exacts** : `(13, 37)` (`~1.988820`), `(13, 41)` (`~1.986649`), `(13, 43)` (`~1.985640 < 2`).
   - **Correctif `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** : si `v₅ = 2`, alors `31 = σ(5^2) ∣ n`, et `31 % 4 = 3 ≠ 1 = q₅ % 4` force `q₄ = 31` (`(13, 31)`), fermé par `I(3^2, 5^2, 13^2, 31^2) = 20191 / 10075 > 2`. Sinon `4 ≤ v₅`, et `(2, 4, 2, 2)` passe les **`9 / 9`** paires `q₃ ≤ 13` (minimum exact en `(13, 43)` : `30061471 / 15023125 ≈ 2.001013 > 2`).
3. **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Abondance `(8, 2, 4, 2)` sur `(29, 31)` avec `v₅ = 2`** :
   - Échoue : `I(3^8, 5^2, 29^4, 31^2) ≈ 1.990474 < 2` (tandis que `(17, 31)`, `(19, 31)`, `(23, 31)` dépassent tous `2`).
   - **Correctif `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]`** : `abundancy_upper_bound_exact_one_k6` sur `q₀ = 5` (`v₅ = 2, σ(5^2) = 31`) donne `84000 * (q₅ - 1) < 83607 * q₅`, soit `131 * q₅ < 28000`, d'où **`q₅ ≤ 213`**. Les 5 candidats générés (`[53, 61, 89, 149, 173]`) sont tous tués dès `x = 3` par le **même** checker `checkBoundedPairK6C (29, 31, 213) = true` (`by decide`, `[BENCHMARK LEAN OK]`).
4. **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Faux positif `x^d ≡ 1 (mod r)` quand `x % r = 1` + signature de `non_euler_has_killer_successor_k6`** :
   - Sur `(23, 47)`, `47^11 ≡ 1 (mod 23)` mais `47 % 23 = 1` (`23 ∤ Φ₁₁(47)`). De plus, `non_euler_has_killer_successor_k6` (`OmegaSixBase.lean`, l. 544) n'exporte pas `r ∣ σ 1 (q ^ (d - 1))` dans sa signature.
   - **Correctif `[ESQUISSE COMPLÈTE]`** : écrire le helper privé `non_euler_has_killer_with_dvd_k6c` (~40 l., s'appuyant sur `zsigmondy_primitive_divisor` et `cyclotomic_sigma_factorization`, tous deux vérifiés publics par sonde Lean) qui exporte `q % r ≠ 1` (immédiat car `q % r = 1 ∧ r ∣ σ 1 (q ^ (d - 1)) ⇒ r ∣ d`, contredisant `2 * d ∣ r - 1 ⇒ d < r` !).
5. **`[RÉFUTÉ + BENCHMARK LEAN KO]` — `List.range ((r - 1) / 2 + 1)` pour extraire les diviseurs premiers impairs de `(r - 1) / 2`** :
   - Déclenche `(kernel) maximum recursion depth has been reached` sur `(17, 257, 65535)` (`r ≤ 65535`).
   - **Correctif `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`** : `oddPrimeDivsK6C m := oddPrimeDivsFuelK6C 100 3 (stripPowK6 2 32 m)` (`O(√m)` étapes, `≤ 100` appels ; exact pour tout `0 < m < 201^2 = 40401`, couvrant largement `(65535 - 1) / 2 = 32767`).
6. **`[RÉFUTÉ + CONTRE-EXEMPLE]` — Témoins `[1609, 3581, 24169]` seuls pour `d ≥ 7`** :
   - Laissent survivre `(23, 59, 269)` car `x = 5` dispose d'une seconde arête `(r = 59, d = 29)`.
   - **Correctif `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** : ajouter le 4e témoin premier `35671` (`35671 ∣ Φ₂₉(5)`, `Nat.Prime 35671 := by norm_num`). Les **`4` témoins `[1609, 3581, 24169, 35671]`** (`1609 ∣ Φ₆₇(5)`, `3581 ∣ Φ₁₇₉(5)`, `24169 ∣ Φ₅₃(3)`, `35671 ∣ Φ₂₉(5)`) éliminent les `9` survivants de `hasKillerEdgeK6R` (`(13, 53, 269)` + `8` de `Ge17` : `(17, 263, 269)`, `(17, 359, 449)`, `(17, 359, 509)`, `(19, 107, 149)`, `(19, 107, 569)`, `(23, 53, 269)`, `(23, 59, 269)`, `(23, 61, 269)`) → **`0` survivant sur les `102` paires bornées**, **sans aucun split `α = 1` vs `5 ≤ α`** !
7. **`[VÉRIFIÉ — Marge `2^45` et `2^32`]`** :
   - `smoothListK6` (`smoothListK6_eq_true_of_primes_mem`) exige `acc < 2 ^ 45 ≈ 3.518 × 10^13`. Sur toutes les `102` paires bornées + `(29, 31, 213)`, `x ≤ q₄ ≤ 509`, donc `1 + x + x^2 + x^3 + x^4 ≤ 67 255 175 131 < 2 ^ 45` (`500×` de marge).
   - `powModK6_eq` exige `e < 2 ^ 32`. Ici `d ≤ (r - 1) / 2 ≤ 32767 < 2 ^ 32`.
   - `smooth4UpToK6C` utilise `fuel = 20` : pour `m₅ ≤ 65535`, `lim = (m₅ + 1) / 2 ≤ 32768 < 2 ^ 20`, et `3^k ≤ 32768 ⇒ k ≤ 9 < 20`.

*(Validation croisée indépendante par `math-strategist` : sur les `79` paires non bornées, l'approche alternative par double défaut de killer interne `two_no_internal_killer_alpha_one_contra_k6c` + cyclotomie `A_r, B_r` confirme également `0` survivant ; l'architecture unifiée `(8, 6, 4, 2)` + `checkBoundedPairK6C` retenue ci-dessous est strictement plus courte en Lean — `~730` l. au lieu de `~1 150` l. — et élimine totalement `ZMod`, `orderOf` et tout split sur `P.α`.)*

---

## 3. Imports exacts, conventions & définitions `@[expose]` vérifiées (`[BENCHMARK LEAN OK]`)

- **Fichier cible** : `strategy/Strategy/Proofs/OmegaSixComplete.lean` (puis `public import Strategy.Proofs.OmegaSixComplete` dans `strategy/Strategy/Proofs.lean`).
- **Règles Lean `v4.37.0`** : `module`, `public section`, `namespace Strategy.Proofs`, suffixe privé `_k6c` (`IMP-06`), **zéro `instance`** (`IMP-06`), **zéro `ℝ`**, **zéro `sorry`**, **zéro `native_decide`**, **zéro `subst` sur `P.p` ou `let`** (`IMP-14`), déballage explicite des `Bool` (`Bool.and_eq_true`, `List.any_eq_true`, `List.all_eq_true`, `split_ifs`).
- **Imports exacts** (vérifiés par `lake env lean --stdin -DwarningAsError=true`) :
  ```lean
  module

  public import Assumptions.Proofs.SylvesterOmega
  public import Strategy.Proofs.CanonicalForm
  public import Strategy.Proofs.GrunAndMinFac
  public import Strategy.Proofs.OmegaSixAndLowerBound
  public import Strategy.Proofs.OmegaSixBase
  -- Ajouter `public import Strategy.Proofs.OmegaSixRegimes` dès que T1a est compilé
  import Mathlib.Tactic.NormNum.Prime
  ```

### Définitions booléennes exactes (`fuel : ℕ`, compilées et benchmarkées en Lean `v4.37.0`)
```lean
@[expose] def extendByPrimeK6C (p lim : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => if y ≤ lim then y :: extendByPrimeK6C p lim f (y * p) else []

@[expose] def smooth4UpToK6C (q₃ q₄ lim : ℕ) : List ℕ :=
  [3, 5, q₃, q₄].foldl (fun acc p ↦ acc.flatMap (extendByPrimeK6C p lim 20)) [1]

@[expose] def oddPrimeDivsFuelK6C : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, d, m =>
    if m ≤ 1 then []
    else if m < d * d then [m]
    else if m % d == 0 then d :: oddPrimeDivsFuelK6C f (d + 2) (stripPowK6 d 32 m)
    else oddPrimeDivsFuelK6C f (d + 2) m

@[expose] def oddPrimeDivsK6C (m : ℕ) : List ℕ :=
  oddPrimeDivsFuelK6C 100 3 (stripPowK6 2 32 m)

@[expose] def hasKillerEdgeK6C (ps : List ℕ) (x : ℕ) : Bool :=
  ps.any fun r ↦
    (r != x) &&
    ((oddPrimeDivsK6C ((r - 1) / 2)).any fun d ↦
      (powModK6 x d r == 1) &&
      (x % r != 1) &&
      (if d == 3 then smoothListK6 ps (1 + x + x * x)
       else if d == 5 then smoothListK6 ps (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
       else !([1609, 3581, 24169, 35671].any fun w ↦
         !(ps.elem w) && powModK6 x d w == 1 && x % w != 1)))

@[expose] def checkBoundedPairK6C (t : ℕ × ℕ × ℕ) : Bool :=
  let q₃ := t.1
  let q₄ := t.2.1
  let m₅ := t.2.2
  (smooth4UpToK6C q₃ q₄ ((m₅ + 1) / 2)).all fun y ↦
    let q₅ := 2 * y - 1
    if q₄ < q₅ && q₅ ≤ m₅ && q₅ % 4 == 1 && isPrimeK6 q₅ then
      let ps := [3, 5, q₃, q₄, q₅]
      !([3, 5, q₃, q₄].all (hasKillerEdgeK6C ps))
    else true

@[expose] def checkUnbGe17K6C (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 8 * 5 ^ 6 * p.1 ^ 4 * p.2 ^ 2) <
    9841 * 19531 * (1 + p.1 + p.1 ^ 2 + p.1 ^ 3 + p.1 ^ 4) * (1 + p.2 + p.2 ^ 2)

@[expose] def checkUnbQ13K6C (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 2 * 5 ^ 4 * p.1 ^ 2 * p.2 ^ 2) <
    13 * 781 * (1 + p.1 + p.1 ^ 2) * (1 + p.2 + p.2 ^ 2)

@[expose] def checkUnbV5TwoK6C (q₃ : ℕ) : Bool :=
  2 * (3 ^ 8 * 5 ^ 2 * q₃ ^ 4 * 31 ^ 2) <
    9841 * 31 * (1 + q₃ + q₃ ^ 2 + q₃ ^ 3 + q₃ ^ 4) * 993
```

---

## 4. DAG atomique en `4` tranches (`≤ 220` lignes/tranche, `~730` lignes au total)

Compiler chaque tranche isolément par `lake env lean -DwarningAsError=true strategy/Strategy/Proofs/OmegaSixComplete.lean` avant de passer à la suivante (`IMP-11`).

### Slice 0 (~210 lignes) — Socle killer (`q % r ≠ 1`), générateur friable, `oddPrimeDivsK6C` & témoins `[ESQUISSE COMPLÈTE]`
1. **8 témoins premiers séparés (`by norm_num`)** : `wp_1609`, `wp_3581`, `wp_24169`, `wp_35671`, `wp_1093`, `wp_547`, `wp_307`, `wp_127`.
2. **`geom_sum_mod_eq_of_mod_one_k6c`** (`5` l.) & **`non_euler_has_killer_with_dvd_k6c`** (`~45` l.) :
   - Copie la preuve de `non_euler_has_killer_successor_k6` (via `zsigmondy_primitive_divisor` et `cyclotomic_sigma_factorization`, tous deux publics) en ajoutant `q % r ≠ 1` : si `q % r = 1`, alors `r ∣ σ 1 (q ^ (d - 1))` donne `d % r = 0`, contredisant `2 * d ∣ r - 1 ⇒ 0 < d < r`.
3. **Complétude de `smooth4UpToK6C`** (`~55` l.) :
   - `extendByPrimeK6C_mem` : `1 ≤ p → k < f → y * p ^ k ≤ lim → y * p ^ k ∈ extendByPrimeK6C p lim f y` (récurrence sur `k`, 10 l.).
   - `mem_smooth4UpToK6C` : si `0 < y`, `y ≤ lim`, `lim < 2 ^ 20`, `2 ≤ q₃`, `2 ≤ q₄`, et `∀ p, p.Prime → p ∣ y → p ∈ [3, 5, q₃, q₄]`, alors `y ∈ smooth4UpToK6C q₃ q₄ lim` (via factorisation `y = 3^a * 5^b * q₃^c * q₄^d` par `Nat.factorization_prod_pow_eq_self`, chaque exposant `< 20` car `2^e ≤ p^e ≤ y < 2^20`).
4. **Complétude de `oddPrimeDivsK6C`** (`~55` l.) :
   - `mem_oddPrimeDivsFuelK6C` : récurrence sur `f` avec invariant `3 ≤ d → Odd d → 0 < k → Odd k → k < (d + 2 * f) ^ 2 → (∀ q, q.Prime → q ∣ k → d ≤ q) → ∀ p, p.Prime → p ∣ k → p ∈ oddPrimeDivsFuelK6C (f + 1) d k` :
     * si `k < d * d`, aucun facteur composé ne peut exister (sinon `k ≥ d * d`), donc `k` est premier et `p = k ∈ [k]` ;
     * si `d ∣ k`, `d` est premier (tout diviseur premier de `d` divise `k` donc `≥ d`), si `p = d` terminé, sinon `p ∣ stripPowK6 d 32 k` et `¬ (d ∣ stripPowK6 d 32 k)` (via `stripPowK6_spec`, `k < 40401 < 2 ^ 32`), donc tous les diviseurs premiers de `stripPowK6 d 32 k` sont `≥ d + 2`, et `IH` s'applique ;
     * si `d ∤ k`, `p ≠ d`, tous les diviseurs premiers sont `≥ d + 2`, `IH` s'applique.
   - `mem_oddPrimeDivsK6C` : spécialise à `f = 99, d = 3` (`3 + 2 * 99 = 201`, `201 ^ 2 = 40401`) sur `stripPowK6 2 32 m` (`0 < m < 40401`).
5. **Correction des témoins & de `hasKillerEdgeK6C`** (`~50` l.) :
   - `witness_dvd_sigma_k6c` (`15` l.) : si `x.Prime`, `3 ≤ x`, `3 ≤ d`, `w.Prime`, `x ^ d % w = 1`, `x % w ≠ 1`, alors `w ∣ σ 1 (x ^ (d - 1))` (via `one_add_pred_mul_sigma_one_prime_pow hx (d - 1)` : `(x - 1) * σ 1 (x ^ (d - 1)) = x ^ d - 1`, `w ∣ x ^ d - 1`, `¬ (w ∣ x - 1)`).
   - `hasKillerEdgeK6C_true_of_non_euler_k6c` : sous `hpf : n.primeFactors = {3, 5, q₃, q₄, q₅}`, `5 < q₃ < q₄ < q₅`, `q₄ ≤ 509`, `q₅ ≤ 65535`, `P.p = q₅`, pour tout `x ∈ [3, 5, q₃, q₄]`, **`hasKillerEdgeK6C [3, 5, q₃, q₄, q₅] x = true`** (utilise `non_euler_has_killer_with_dvd_k6c`, `mem_oddPrimeDivsK6C`, `powModK6_eq`, `smoothListK6_eq_true_of_primes_mem` pour `d ∈ {3, 5}` avec `1 + x + x^2 + x^3 + x^4 ≤ 67255175131 < 2^45`, et `witness_dvd_sigma_k6c` + `sigma_even_exp_factors_in_n_k6` pour `d ∉ {3, 5}`).

### Slice 1 (~170 lignes) — Fermeture unifiée des `102` paires bornées + `(29, 31, 213)` `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`
1. **`contradiction_of_checkBoundedPairK6C`** (`~65` l.) :
   - Hypothèses : `hodd`, `hperf`, `P`, `hpf`, `h53`, `h34`, `h45`, `hp_eq : P.p = q₅`, `hq4_le : q₄ ≤ 509`, `hm5_le : m₅ ≤ 65535`, `hq5_le : q₅ ≤ m₅`, `hchk : checkBoundedPairK6C (q₃, q₄, m₅) = true`.
   - Preuve : `y := (q₅ + 1) / 2` est impair (`q₅ % 4 = 1`), `2 * y - 1 = q₅`, `y ≤ (m₅ + 1) / 2 ≤ 32768 < 2 ^ 20`, et tout premier `p ∣ y` est dans `{3, 5, q₃, q₄}` par `euler_succ_mem_k6`. Donc `y ∈ smooth4UpToK6C q₃ q₄ ((m₅ + 1) / 2)`. Le test `checkBoundedPairK6C` force `!([3, 5, q₃, q₄].all (hasKillerEdgeK6C [3, 5, q₃, q₄, q₅])) = true`, contredisant `hasKillerEdgeK6C_true_of_non_euler_k6c`.
2. **Certificats `by decide` en `5` petits lots** (`~30` l., `< 3 s` delta mesuré en Lean `v4.37.0`) :
   - `bounded_ge17_b1_k6c : (boundedPairsGe17K6.take 30).all checkBoundedPairK6C = true := by decide`
   - `bounded_ge17_b2_k6c : ((boundedPairsGe17K6.drop 30).take 31).all checkBoundedPairK6C = true := by decide`
   - `bounded_ge17_b3_k6c : (boundedPairsGe17K6.drop 61).all checkBoundedPairK6C = true := by decide`
   - `bounded_q13_ok_k6c : boundedPairsQ13K6.all checkBoundedPairK6C = true := by decide`
   - `bounded_29_31_213_ok_k6c : checkBoundedPairK6C (29, 31, 213) = true := by decide`
   - `bounded_meta_ok_k6c` (`q₄ ≤ 509 ∧ m₅ ≤ 65535` sur `boundedPairsGe17K6`, `q₄ ≤ 89 ∧ m₅ ≤ 1370` sur `boundedPairsQ13K6`).
3. **`regime4_bounded_ge17_contra_k6c`** & **`regime4_bounded_q13_contra_k6c`** (`~60` l.) : recollent `List.take`/`List.drop` (`boundedPairsGe17K6 = take 30 ++ (drop 30).take 31 ++ drop 61`) et appliquent `contradiction_of_checkBoundedPairK6C`.

### Slice 2 (~220 lignes) — Fermeture unifiée des `79` paires non bornées `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`
1. **Certificats `by decide` + valeurs `σ(3^8), σ(5^6), σ(3^6)`** (`~45` l.) :
   - `sigma_three_pow_eight_k6c : σ 1 (3 ^ 8) = 9841`, `sigma_five_pow_six_k6c : σ 1 (5 ^ 6) = 19531`, `sigma_three_pow_six_k6c : σ 1 (3 ^ 6) = 1093`, `sigma_five_pow_four_k6c : σ 1 (5 ^ 4) = 781`.
   - `unb_meta_ok_k6c` : `unboundedPairsGe17K6.all (fun p ↦ (p.1 == 17 || p.1 == 19 || p.1 == 23 || p.1 == 29) && p.2 ≤ 251 && (p.1 != 19 || p.2 ≤ 89)) = true := by decide`.
   - `unb_abundancy_ok_k6c` : `unboundedPairsGe17K6.all checkUnbGe17K6C = true ∧ unboundedPairsQ13K6.all checkUnbQ13K6C = true ∧ checkUnbQ13K6C (11, 13) = true ∧ ([17, 19, 23] : List ℕ).all checkUnbV5TwoK6C = true := by decide`.
2. **`regime4_unbounded_q11_q13_contra_k6c`** (`~55` l.) :
   - Traite `(11, 13)` et les `8` paires `unboundedPairsQ13K6` : `2 ≤ v₃`, `2 ≤ v_{q₃}`, `2 ≤ v_{q₄}`, `v₅` pair `≥ 2`.
   - Si `v₅ = 2` : `31 = σ(5^2) ∣ n`, `31 % 4 = 3 ≠ 1 = q₅ % 4 ⇒ q₄ = 31` (`q₃ = 11` impossible car `q₄ = 13`), donc `(13, 31)`, fermé par `abundancy_bound_four_k6` (`2 * (3^2 * 5^2 * 13^2 * 31^2) = 73094050 < 73245669 = 13 * 31 * 183 * 993`).
   - Si `4 ≤ v₅` : `abundancy_bound_four_k6` + `unb_abundancy_ok_k6c`.
3. **`regime4_unbounded_ge17_contra_k6c`** (`~115` l.) :
   - Extrait `q₃ ∈ {17, 19, 23, 29}`, `q₄ ≤ 251`, `q₃ = 19 → q₄ ≤ 89` depuis `unb_meta_ok_k6c`.
   - Prouve `8 ≤ n.factorization 3` (`v₃ = 2 → 13`, `v₃ = 4 → 11`, `v₃ = 6 → 1093 = q₅ → 547 ∣ 1094` impossible car `q₄ ≤ 251 < 547 < 1093`).
   - Prouve `4 ≤ n.factorization q₃` (`17 → 307`, `19 → 127`, `23 → 7`, `29 → 13`, tous exclus).
   - `v₅ ≠ 4` (`11 ∣ 781`).
   - Si `6 ≤ v₅` : `abundancy_bound_four_k6` + `unb_abundancy_ok_k6c`.
   - Si `v₅ = 2` : `31 ∣ n ⇒ q₄ = 31` ; si `q₃ ∈ {17, 19, 23}`, `abundancy_bound_four_k6` + `unb_abundancy_ok_k6c` ; si `q₃ = 29`, `abundancy_upper_bound_exact_one_k6` sur `5` donne `84000 * (q₅ - 1) < 83607 * q₅ ⇒ q₅ ≤ 213`, fermé par `contradiction_of_checkBoundedPairK6C` + `bounded_29_31_213_ok_k6c`.

### Slice 3 (~130 lignes) — Assemblage final `kuhnel_omega_ge_six` & anti-*spoof* `[ESQUISSE COMPLÈTE]`
1. **`eq_quintuple_lt_of_card_five_k6c`** (`~25` l., motif `Finset.sort` vérifié dans `OmegaSixAndLowerBound.lean` l. 225).
2. **Théorèmes publics (signatures Lean exactes vérifiées)** :
   ```lean
   /-- **[T1b — Régime 4 complet]** Aucun nombre parfait impair n'a `n.primeFactors = {3, 5, q₃, q₄, q₅}`
   avec `5 < q₃ < q₄ < q₅` et premier d'Euler `P.p = q₅`. -/
   theorem regime4_euler_eq_q5_contra_k6c {n q₃ q₄ q₅ : ℕ}
       (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
       (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
       (hp_eq : P.p = q₅) : False

   /-- **[T1b — Version paramétrée compilable avant fusion T1a]** Élimination de `{3, 5, q₃, q₄, q₅}`
   dès que les Régimes 1–3 imposent `P.p = q₅`. -/
   theorem not_five_primes_three_five_of_euler_eq_q5_k6c {n q₃ q₄ q₅ : ℕ}
       (hreg123 : ∀ {m a b c : ℕ}, Odd m → Nat.Perfect m → ∀ Q : OddPerfectParams m,
         m.primeFactors = {3, 5, a, b, c} → 5 < a → a < b → b < c → Q.p = c)
       (hodd : Odd n) (hperf : Nat.Perfect n)
       (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
       (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) : False

   /-- **[T1b — Kühnel (1949) paramétré par T1a]** `6 ≤ omega n` pour tout nombre parfait impair. -/
   theorem kuhnel_omega_ge_six_of_euler_eq_q5_k6c
       (hreg123 : ∀ {m a b c : ℕ}, Odd m → Nat.Perfect m → ∀ Q : OddPerfectParams m,
         m.primeFactors = {3, 5, a, b, c} → 5 < a → a < b → b < c → Q.p = c)
       (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
       6 ≤ omega n
   ```
   *(Preuve de `kuhnel_omega_ge_six_of_euler_eq_q5_k6c` : `sylvester_omega_ge_five` ⇒ `5 ≤ omega n` ; par l'absurde `omega n = 5` ; `eight_le_omega_of_not_three_dvd` ⇒ `3 ∣ n` ; `six_le_omega_of_not_five_dvd` ⇒ `5 ∣ n` ; `eq_quintuple_lt_of_card_five_k6c` ⇒ `n.primeFactors = {3, 5, q₃, q₄, q₅}` avec `5 < q₃ < q₄ < q₅` ; `canonical_decomposition n hodd hperf` ⇒ `P : OddPerfectParams n` ; `hreg123` ⇒ `P.p = q₅` ; `regime4_euler_eq_q5_contra_k6c` ⇒ `False`.)*
3. **Décharge immédiate dès que T1a (`OmegaSixRegimes.lean`) exporte `five_primes_forces_euler_eq_q5_k6r`** (2 lignes) :
   ```lean
   theorem not_five_primes_three_five_k6 {n q₃ q₄ q₅ : ℕ}
       (hodd : Odd n) (hperf : Nat.Perfect n)
       (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
       (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) : False :=
     not_five_primes_three_five_of_euler_eq_q5_k6c five_primes_forces_euler_eq_q5_k6r
       hodd hperf hpf h53 h34 h45

   /-- **Théorème complet de Kühnel (1949)** : tout nombre parfait impair possède au moins `6`
   facteurs premiers distincts (`6 ≤ omega n`). -/
   theorem kuhnel_omega_ge_six (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
       6 ≤ omega n :=
     kuhnel_omega_ge_six_of_euler_eq_q5_k6c five_primes_forces_euler_eq_q5_k6r n hodd hperf
   ```
   *(Attention au raccord direct avec **T2 `OmegaSixLowerBoundTight.lean`** : `no_odd_perfect_below_10_pow_17_of_omega_ge_six kuhnel_omega_ge_six` a exactement le type `GoalNoOddPerfectBelowStmt (10 ^ 17)` !)*
4. **Filtre anti-*spoof* symbolique (`IMP-02`/`IMP-04`, zéro calcul géant)** :
   ```lean
   theorem descartesSpoof_kuhnel_complete_filter :
       (spoofValue descartesSpoof).natAbs = 198585576189 ∧
       ¬ Nat.Prime 22021 ∧
       ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
       ¬ (5 ∣ (spoofValue descartesSpoof).natAbs) ∧
       6 ≤ omega (spoofValue descartesSpoof).natAbs ∧
       smoothListK6 [3, 7, 11, 13] ((22021 + 1) / 2) = true ∧
       hasKillerEdgeK6C [3, 7, 11, 13] 7 = false ∧
       hasKillerEdgeK6C [3, 7, 11, 13] 11 = false ∧
       hasKillerEdgeK6C [3, 7, 11, 13] 13 = false ∧
       19 ^ 2 * 61 = 22021 ∧ 19 ∣ (1 + 7 + 7 ^ 2) ∧ 19 ∣ (1 + 11 + 11 ^ 2) ∧
       61 ∣ (1 + 13 + 13 ^ 2)
   ```
   *(Montre à la fois que `descartesSpoof` est hors champ de `kuhnel_omega_ge_six` (`5 ∤ N`, `ω(N) = 6`, `22021 = 19² · 61` non premier) et pourquoi ses `3` bases formelles `7, 11, 13` échouent `hasKillerEdgeK6C [3, 7, 11, 13]` tout en se partageant les facteurs propres `19, 61` de `22021`.)*

---

## 5. Batterie de vérifications & benchmarks Lean `v4.37.0` (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`)

1. **Script exact** (`PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_08_trackB_t1b_verify.py`, exit `0`) :
   - Extraction & double contrôle des **`181` paires** (`79` non bornées + `102` bornées) : **100 % identique** à `OmegaSixBase.lean`.
   - Double contrôle `smooth4UpToK6C` == force brute sur les **`102` paires bornées** : **0 manque, 0 surplus** (`140` + `1 807` produits friables, max `88` sur `(17, 257, 65535)`, `26 + 323 = 349` candidats `q₅`).
   - Survivants finaux : **`0 / 79`** sur les non bornées, **`0 / 102`** sur les bornées (et **`0`** sur les `3` triplets forcés `FORCES_Q5` + `(13, 31, 61)`).
2. **Sondes Lean `v4.37.0` (`lake env lean --stdin -DwarningAsError=true`, zéro `lake build`)** :
   - Visibilité publique vérifiée (`exit 0`) : `five_primes_classification_k6`, `zsigmondy_primitive_divisor`, `cyclotomic_sigma_factorization`, `one_add_pred_mul_sigma_one_prime_pow`, `canonical_decomposition`, `abundancy_bound_three_k6`, `abundancy_bound_four_k6`, `abundancy_upper_bound_exact_one_k6`, `smoothListK6_eq_true_of_primes_mem`, `stripPowK6_spec`, `powModK6_eq`, `isPrimeK6_sound`, `sylvester_omega_ge_five`, `eight_le_omega_of_not_three_dvd`, `six_le_omega_of_not_five_dvd`, `descartesSpoof_kuhnel_and_lower_bound_filter`.
   - Chronométrage réel `by decide` (baseline import `OmegaSixBase` + defs = `5.06 s`) :
     * `(17, 257, 65535)` isolé : **`5.00 s`** (`~0.00 s` delta) ;
     * `boundedPairsGe17K6.take 30` : **`6.74 s`** (`+1.69 s`) ;
     * `(boundedPairsGe17K6.drop 30).take 31` : **`5.96 s`** (`+0.90 s`) ;
     * `boundedPairsGe17K6.drop 61` : **`5.35 s`** (`+0.29 s`) ;
     * `boundedPairsQ13K6` (`10` paires) : **`5.34 s`** (`+0.28 s`) ;
     * `(29, 31, 213)` + `unb_meta` + `bnd_meta` + `79` abondances + `3` cas `v₅ = 2` + `8` témoins `norm_num` + `descartesSpoof` : **`exit 0`** (`-DwarningAsError=true`, `< 10 s`) ;
     * **Compilation combinée des `102` bornées + `79` non bornées dans un seul fichier** : **`7.73 s` total** (`0` `maxRecDepth`, `0` `maxHeartbeats`).

---

## 6. Feuille de route immédiate pour Track A (Sprint 09)

1. Formaliser `strategy/Strategy/Proofs/OmegaSixComplete.lean` tranche par tranche (**Slice 0 → Slice 1 → Slice 2 → Slice 3**, `≤ 220` l./tranche, `lake env lean -DwarningAsError=true` après chaque tranche).
2. Si **T1a (`OmegaSixRegimes.lean`)** est déjà vert, importer `Strategy.Proofs.OmegaSixRegimes` et décharger directement **`kuhnel_omega_ge_six`** + exporter `Strategy.Proofs.OmegaSixComplete` dans `strategy/Strategy/Proofs.lean` ; sinon exporter la version paramétrée `kuhnel_omega_ge_six_of_euler_eq_q5_k6c` sans aucun blocage.
3. Enchaîner immédiatement sur **T2 (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$, DAG prêt dans `sprint_02_trackB_dag.md`)** puis **T7 (`AssemblyStatusV3.lean`)**.
