# Track B — Sprint 05 (Cycle 31) : DAG complet pour **T4** (`LockBTightBounds.lean`)

- **Piste sélectionnée dans `state/backlog.md`** : **T4** (`Track B (Math+SymPy) → Track A`, priorité `P2`, statut `todo`, dernière chance avant rotation après `sprints_bloques = 1`) — *Verrou B (`5 ≤ α`) — Raffinement `α = 5` / `α ≡ 5 [MOD 6]` & `rad(d)`* (`strategy/Strategy/Proofs/LockBTightBounds.lean`).
- **Script d'audit & falsification exact (`0 float`, `915` lignes)** :
  - [`proofs_or_notes/scripts/sprint_05_trackB_t4_verify.py`](../scripts/sprint_05_trackB_t4_verify.py) (6 batteries exactes `int` / `Fraction` / `sympy.Rational`, `r = 3` borné à `p ≤ 500`, énumération exhaustive des `1 266` entiers cyclotomiques squarefree `≤ 10 000`, `4.83 s`, exit `0`).
  - Archive antérieure préservée intacte : `proofs_or_notes/scripts/sprint_03_trackC_t4_probe.py`.
- **Sondes Lean `v4.37.0` lecture seule (`lake env lean --stdin`, zéro `lake build`)** :
  - Sonde 6A (imports + 25 `#check`) : exit `0` en `5.19 s` wall (`1.48 s` user).
  - Sonde 6B (`module` + `public section`, patrons `mod24_bounds_bench` + `norm_num` + témoins anti-*spoof*) : exit `0`, `0` warning, `0` `maxRecDepth`, en `4.72 s` wall (`1.98 s` user).
  - Sonde 6C (typecheck complet des signatures publiques `T1`, `T4`, `T6`, `T9` + 26 `#check`) : exit `0`.
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG prêt à formaliser par **Track A** dès le prochain sprint (`4` blocs atomiques de `220–480` lignes, `~1 400–1 640` lignes Lean au total, `11` théorèmes publics `T1–T11`, `0 sorry`, `0 instance` [`IMP-06`], respect strict `IMP-01` à `IMP-14`).

---

## 1. Gains stratégiques de **T4** par rapport à `LockBFactorization.lean` & `ResidualLocksTight.lean`

| Axe | État acquis (`LockBFactorization` / `ResidualLocksTight` `[PROUVÉ LEAN]`) | Gain apporté par **T4 (`LockBTightBounds.lean`)** | Statut |
| :--- | :--- | :--- | :--- |
| **Mod 24 & `rad(d)` sur `3 ∣ k` (`α ≡ 5 [MOD 6]`)** | `13 ≤ s₁`, `3 ≤ s₂`, `39 ≤ s₁ * s₂`, `7 ≤ sB`, `39 ≤ P.s ≤ rad(d)` (`91` si `p % 3 = 2`) | **Scission complète `p % 24 ∈ {1, 5, 13, 17}` (Niveau B sharp, 100 % prouvable sans minimum empirique)** : universel **`219 ≤ s₁ * s₂`**, **`217 ≤ P.s ≤ rad(d)`** ; par classe : `p%24=1` (`73 ≤ s₁`, `73 ≤ sB`, `219 ≤ P.s`), `p%24=5` (`651 ≤ s₁*s₂`, `217 ≤ P.s`, et `¬(3∣s₀) → 231 ≤ sB ∧ 7161 ≤ P.s`), `p%24=13` (**`91 ≤ sB`, `3367 ≤ P.s`, `3 ≤ ω(P.s)`**, et `¬(3∣r) → 10101 ≤ P.s`), `p%24=17` (**`57 ≤ sB`, `2451 ≤ P.s`**, et `3∣s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ P.s`) | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Scission `p % 3 = 2` sur `y, P.v, P.m`** | `3 ∣ P.m`, `n % 36 = 9`, `s₁ * s₂ ∣ 3 * P.s` | **`3 ∣ y ∧ 3 ∣ P.v` universel pour tout `p % 3 = 2 ∧ 3 ∣ k`** ; dichotomie exacte `3 ∣ s₀` (`gcd(s₀,s₁)=3, s₀s₁=9sB, ¬(3∣P.s), y=3y₀z₁`) vs `¬(3 ∣ s₀)` (`sB=s₀s₁, 3∣P.s, 3∣y₀, 9∣P.m, 2 ≤ v₃(m), n % 324 = 81, 57 ≤ sB, 2451 ≤ P.s`) | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Couplage Run #3 & branche `¬(3 ∣ k)`** | `7 * P.s ≤ P.m`, `¬(3∣k) → 5 ≤ sA` | **`15 * P.s ≤ P.m`**, **`5 * (s₁ * s₂) ≤ P.m`**, `57915 ≤ P.m`, `19538715893697 ≤ n`, `2ω+7 ≤ Ω ∧ 17 ≤ Ω` (`P.p % 7 ≠ 1 → 6 ≤ ω ∧ 19 ≤ Ω`) ; branche `¬(3∣k)` : `9 ≤ α`, **`sA % 8 = k % 8`** (`p%8=1`) / **`(3k-2) % 8`** (`p%8=5`), **`∀ q ∣ sA, k.minFac ≤ q`**, `¬(5∣k) → 7 ≤ sA`, `p%24=13 → 7 ≤ sB ∧ 35 ≤ P.s ∧ (¬(5∣k) → 77 ≤ P.s)` | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Percée *abc* unifiée à `ε = 1/24` (zéro `K ≥ 1` implicite)** | Euler `ε=1/6` (`p^(5α-16) < K^12 s^7`) ; `sB` (`K(1/6)^72 sB^42`) ; `sA` (`K(1/8)^80 sA^45`) ; pas de borne individuelle sur `s₀, s₁, s₂` | **Une unique constante `K(1/24)`** : Euler **`2^25 p^(23α-52) < K(1/24)^48 s^25`** (`30^25` sur `P.m`, `4^25 (p^α)^25 < K^96 s^50`, `6^25 v^50 < K^96 s^25`, `Real.log 5` universel & `Real.log 13` sous `3∣k`) ; demi-équations **`(p^α)^3 < 3^25 K^48 sB^25`** (`(p^α)^7` si `9≤α`, `(p^α)^9` si `17≤α`) et **`(p^α)^4 < K^48 sA^25`** (`(p^α)^7` si `17≤α`) ; **PERCÉE `17 ≤ α ∧ 3 ∣ k` (`r ≥ 3`) — bornes individuelles sur CHACUN des 3 facteurs** : **`p^α < 3^25 K^48 s₀^25`**, **`(p^α)^4 < 2^25 K^48 s₁^25`**, **`4^25 (p^α)^4 < K^48 s₂^25`** | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Finitude & Réduction anti-`IMP-12`** | Finitude exigeant `sB ≤ S` ou `sA ≤ S` ; `hB_sB` (`sB^126`) + `hB_sA` (`sA^135`) séparés | **Finitude pour `17 ≤ α ∧ 3 ∣ k` dès `s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S`** (sous `EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) ; **une seule hypothèse `hB_S : (3^25 K(1/24)^48 (max S 1)^25)^3 ≤ B`** couvre les **5** facteurs `sB, sA, s₀, s₁, s₂` sans supposer `1 ≤ K(1/24)`, et `hResB_alpha_ge17` exige **`S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB`** | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |

---

## 2. Pistes réfutées, bugs Sprint 03 corrigés & garde-fous (anti-hallucination)

L'audit croisé `math-strategist` + `computational-prober` (`sprint_05_trackB_t4_verify.py`) a formellement réfuté ou borné **7 pièges** avant toute écriture Lean :

1. **Bug Sprint 03 #1 : `p % 24 = 17 → s₀ % 12 = 1` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - Faux dès **`p = 41`** (`r = 1`, `F₀ = 21 = s₀`, `y₀ = 1`, `21 % 12 = 9 ≠ 1`) et **`p = 89`** (`F₀ = 45 = 5 * 3^2`, `s₀ = 5`, `5 % 12 = 5 ≠ 1`). Les 3 classes `{1, 5, 9}` apparaissent (`{1: 23, 5: 25, 9: 118}` sur `166` cas).
   - **Énoncé corrigé** : `s₀ % 4 = 1 ∧ (3 ∣ s₀ ↔ s₀ % 12 = 9)` ; combiné à `Squarefree s₀`, le cas `3 ∣ s₀` interdit `s₀ = 9` et force **`21 ≤ s₀`**, d'où le gain ×3 **`57 ≤ sB ∧ 2451 ≤ P.s`** (et `133 ≤ sB ∧ 5719 ≤ P.s` si `3 ∣ s₀`).
2. **Bug Sprint 03 #2 : `Real.log 13` inconditionnel sur `5 ≤ P.α` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - Sur `p = 5, α = 5, s = 217, K = 1`, `2^25 * 13^63 / 217^25 ≈ 1.9619 × 10^{19} > 1` (et `P.p = 5` reste autorisé quand `¬(3 ∣ k)`).
   - **Énoncé corrigé** : utiliser **`Real.log 5`** dans la borne universelle `5 ≤ P.α` (`max ratio = 1.4105 × 10^{-7}` à `(5, 5)`), et réserver **`Real.log 13`** exclusivement à la branche `Odd n ∧ Nat.Perfect n ∧ 3 ∣ (P.α + 1) / 2` où `13 ≤ P.p` est déjà prouvé par Sylvester (`alpha_mod_six_eq_five_sylvester_and_roberts`, `max ratio = 3.5462 × 10^{-31}` à `(13, 13)`).
3. **Piège `p % 24 = 1` quand `3 ∣ r` (`[RÉFUTÉ + CONTRE-EXEMPLE]` pour la preuve naïve)** :
   - La seule divisibilité `s₁ * s₂ ∣ 3 * P.s` ne donne que `219 / 3 = 73 ≤ P.s`. Pour obtenir **`219 ≤ P.s`** uniformément (y compris `3 ∣ r`), il **faut** combiner `3 ≤ sA` (inconditionnel par `alpha_ge_five_s_half_factorization`) avec `73 ≤ s₁ ∣ sB` et `P.s = sA * sB`.
4. **Fausse implication `p % 3 = 2 ∧ 3 ∣ s₀ → 9 ∣ P.m` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - À `p = 5, r = 1` : `s₀ = 3, y₀ = 1, sB = 7, P.s = 217` (`3 ∤ P.s`) et `y = 3` (`v₃(P.v) = 1`). Seul le sous-cas **`¬(3 ∣ s₀)`** force à la fois `3 ∣ P.s` et `3 ∣ P.v`, donc `9 ∣ P.m`, `2 ≤ P.m.factorization 3` et `n % 324 = 81`.
5. **Finitude individuelle de `s₀`, `s₁` ou `s₂` à `α = 5` (`r = 1`), et `s₁ * s₂ ≤ S` à `α = 5`** :
   - Pour `s₀ ≤ S`, `s₁ ≤ S` ou `s₂ ≤ S` à `α = 5` (`[RÉFUTÉ + CONTRE-EXEMPLE]`) : équations de Pell à infinité de solutions (ex. `s₂ = 3 ↔ (2 z₂)^2 - 3((2p+1)/3)^2 = 1`, `p = 313`) ; exposants *abc* négatifs (`23*1 - 50 = -27`, `44*1 - 50 = -6`). La transition à `r ≥ 3` (`17 ≤ α`) est **exactement optimale**.
   - Pour `s₁ * s₂ ≤ S` à `α = 5` (`[CONJECTURE / NON PROUVÉ]` sous 3-termes *abc* élémentaire) : vrai par Siegel (1929) sur la courbe elliptique `D Y² = X⁴ + X² + 1` (genre 1), mais hors de portée des identités 3-termes *abc* élémentaires (`rad = Ω(p³..p⁵) ≫ c`). Écarté du DAG.
6. **Nécessité de `¬(5 ∣ k)` et `p % 9 ≠ 8` en branche `¬(3 ∣ k)` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - `¬(3 ∣ k) → 7 ≤ sA` est faux sans `¬(5 ∣ k)` : à `k = 5, p = 41`, `σ₁(41^4) = 2896405 = 5 * 579281` (`5 ∣ sA`).
   - `¬(3 ∣ k) ∧ p % 3 = 2 → 3 ∣ sB` est faux sans `p % 9 ≠ 8` : à `k = 5, p = 17` (`17 % 9 = 8`), `(17^5 + 1)/2 = 78881 * 3^2` (`v₃ = 2` pair ⇒ `3 ∤ sB`).
7. **Frontières d'exposants `r ≥ 3` sur `s₀`, `s₁`, `s₂` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - Sur `s₀` : `3 * α ≤ 23 * r - 50` échoue pour `r ∈ {3, 5, 7, 9}` (ex. `r = 5`: `87 > 65`), ne vaut qu'à `r ≥ 11` (`α` vaut dès `r ≥ 3`, `2 * α` dès `r ≥ 5`).
   - Sur `s₁, s₂` : `5 * α ≤ 44 * r - 50` échoue à `r = 3` (`85 > 82`), ne vaut qu'à `r ≥ 5` (`4 * α` vaut dès `r ≥ 3`).

---

## 3. Imports, conventions (`IMP-01` à `IMP-14`) & table des vrais minima mod 24

### 3.1. En-tête exact de `strategy/Strategy/Proofs/LockBTightBounds.lean` (`[BENCHMARK LEAN OK]`)
```lean
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.OmegaSixAndLowerBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
```
- **Export aval** : `public import Strategy.Proofs.LockBTightBounds` dans `strategy/Strategy/Proofs.lean` (après `OmegaSixAndLowerBound`).
- **Conventions strictes** :
  - Préfixer/suffixer tous les auxiliaires privés en **`_lbt`** (`IMP-06`).
  - **Zéro `instance`** dans `LockBTightBounds.lean` (`IMP-06`).
  - **Zéro `IMP-04` / `IMP-14`** : garder `effectiveABCConstOfBaker C (1 / 24)` symbolique (jamais déplié), prouver les bornes de `T11` (`217^25 < 2^25 * 13^63`, `2^25 * 5^63 < 217^25`) par `pow_lt_pow_left₀` sur `217 < 2 * 13^2` et `5^13 < 4^25`, et utiliser le patron `omega` + témoin carré/facteur (`mod24_bounds_bench`, `< 2 s` CPU, zéro `maxRecDepth`) pour les bornes mod 24.
  - **Anti-`K ≥ 1`** : aucune borne ne suppose `1 ≤ K (1 / 24)` ni n'utilise `max (K (1 / 24)) 1` ; dans `T9`, pour `n < X` et `hB_S : X^3 ≤ B`, déduire `1 < X` de `(1 : ℝ) ≤ (n : ℝ) < X` (`hperf.2 : 0 < n`), puis `X ≤ X^3 ≤ B`.
  - **Anti-`IMP-12`** : unique borne explicite `B` (`hBelow : GoalNoOddPerfectBelowStmt B`), jamais `∀ B, GoalNoOddPerfectBelowStmt B` ni `∃ B, GoalNoOddPerfectBelowStmt B → ...`.

### 3.2. Table exhaustive des vrais minima théoriques mod 24 (`[VÉRIFIÉ NUMÉRIQUEMENT]` + `[ESQUISSE COMPLÈTE]`)
*(Énumération complète de tous les `1 266` entiers cyclotomiques squarefree `≤ 10 000` dans `sprint_05_trackB_t4_verify.py`, comparée aux `664` couples `(p, r)` testés.)*

| `p % 24` | `(s₁%24, s₂%24)` | `s₀` congruence | Min théo `(s₁, s₂)` | Min théo `s₁ * s₂` (`Nat.Coprime`) | Min théo `s₀` | **Min prouvable SHARP (Niveau B)** `sB` / `P.s` | Empirique (`664` cas) min `(s₀, s₁, s₂, s₁*s₂, sB, P.s)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| **`1`** | `(1, 3)` | `s₀ % 12 = 1` | `(73, 3)` | **`219`** `(73, 3)` | `1` | **`73`** / **`219`** *(via `3 ≤ sA` + `73 ≤ s₁ ∣ sB`)* | `(1 [p=97], 1993 [313], 3 [313], 5979, 9313, 938703)` |
| **`5`** | `(21, 7)` | `s₀ % 4 = 3` | `(21, 7)` | **`651`** `(21, 31), (93, 7)` | `3` (`7` si `3∤s₀`) | **`7`** / **`217`** *(et `¬(3∣s₀)` : **`231`** / **`7161`**)* | `(3 [5], 21 [5], 7 [653], 651 [5], 7 [5], 217 [5])` |
| **`13`** | `(13, 15)` | `s₀ % 12 = 7` | `(13, 39)` | **`1443`** `(13, 111), (37, 39)` | `7` | **`91`** / **`3367`** *(et `¬(3∣r)` : **`10101`**)* | `(7 [13], 157 [13], 183 [13], 28731, 1099, 201117)` |
| **`17`** | `(9, 19)` | `s₀ % 4 = 1`, `3∣s₀ ↔ s₀%12=9` | `(57, 19)` | **`2451`** `(57, 43), (129, 19)` | `1` (`21` si `3∣s₀`) | **`57`** / **`2451`** *(et `3∣s₀` : **`133`** / **`5719`**)* | `(1 [17], 57 [2273], 283 [521], 83811, 273, 83811)` |

---

## 4. DAG atomique complet (`4` blocs, `11` théorèmes publics `T1–T11`, `~1 400–1 640` lignes Lean)

### Bloc 0 — Auxiliaires privés (`_lbt`, ~220–260 lignes) `[ESQUISSE COMPLÈTE]`
1. Positivité / parité / décomposition : `m_pos_lbt`, `index_pos_lbt`, `hp5_lbt`, `odd_of_dvd_odd_lbt`, `n_lt_euler_pow_cube_lbt`, `factorization_le_one_of_squarefree_lbt`, `eq_of_squarefree_mul_sq_eq_lbt` *(unicité immédiate de `(s, w)` dans `N = s * w^2` avec `Squarefree s`, évitant toute duplication entre tuples)*.
2. Congruences mod 3, mod 8 et mod 24 :
   - `mod_three_eq_one_of_prime_dvd_lbt {t : ℕ} (ht : 0 < t) (h : ∀ q, q.Prime → q ∣ t → q % 3 = 1) : t % 3 = 1` ;
   - `sq_mod_twentyfour_of_odd_not_three_dvd_lbt {z : ℕ} (hz : Odd z) (h3 : ¬ (3 ∣ z)) : z ^ 2 % 24 = 1` ;
   - `pow_odd_mod_twentyfour_lbt {p r : ℕ} (hp_odd : Odd p) (hp3 : ¬ (3 ∣ p)) (hr : Odd r) : p ^ r % 24 = p % 24` ;
   - `sum_pow_mod_eight_of_mod_eight_eq_one_lbt`, `sum_pow_mod_eight_of_mod_eight_eq_five_lbt` (sur `∑ i ∈ Finset.range (2 * m + 1), p ^ i`) ;
   - `rad_sub_one_dvd_half_lbt {Q q : ℕ} (hQ4 : Q % 4 = 1) (hq : q.Prime) (hdvd : q ∣ Q - 1) : q ∣ (Q - 1) / 2`.
3. Patron `mod24_bounds_bench` (`[BENCHMARK LEAN OK]`, ~50 l., `0` `maxRecDepth`) :
   - `sqfree_mod24_eq1_gt1_ge73_lbt` (`25 = 5^2`, `49 = 7^2`), `s0_mod12_eq9_sqfree_ge21_lbt` (`9 = 3^2`),
   - trichotomies `omega` (`t % 24 = 7 → t = 7 ∨ 31 ≤ t`, `t % 24 = 13 → t = 13 ∨ 37 ≤ t`, `t % 24 = 19 → t = 19 ∨ 43 ≤ t`) et produits copremiers (`651`, `1443`, `2451`, `231`/`7161` si `s₀ % 4 = 3 ∧ ¬(3 ∣ s₀)`).
4. Auxiliaires *abc* : `exists_effective_abc_of_abc_lbt`, `radical_le_of_primeFactors_dvd_lbt`.

---

### Bloc 1 — Structure `100 % ℕ` : mod 24 / mod 3 / Run #3 / branche `¬(3 ∣ k)` (`T1–T3`, ~380–450 lignes) `[ESQUISSE COMPLÈTE]`

- **`T1` — `theorem alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure`** *(dépend : `quad_pm_self_add_one_not_square_and_bounds`, `alpha_mod_six_eq_five_three_factorization`, `alpha_mod_six_eq_five_sylvester_and_roberts`, Bloc 0)* :
  ```lean
  theorem alpha_mod_six_eq_five_mod_twentyfour_and_mod_three_structure
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
      (hα5 : 5 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
      let k := (P.α + 1) / 2
      let r := k / 3
      let Q := P.p ^ r
      (P.p % 24 = 1 ∨ P.p % 24 = 5 ∨ P.p % 24 = 13 ∨ P.p % 24 = 17) ∧ Q % 24 = P.p % 24 ∧
      ∀ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
        0 < s₀ → 0 < s₁ → 0 < s₂ → 0 < y₀ → 0 < z₁ → 0 < z₂ →
        0 < sA → 0 < sB → 0 < x → 0 < y →
        Squarefree s₀ → Squarefree s₁ → Squarefree s₂ → Squarefree sA → Squarefree sB →
        (Q + 1) / 2 = s₀ * y₀ ^ 2 → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
        σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 →
        P.s = sA * sB → P.v = x * y →
        (¬ (3 ∣ z₁) ∧ ¬ (3 ∣ z₂) ∧ z₁ ^ 2 % 24 = 1 ∧ z₂ ^ 2 % 24 = 1) ∧
        (219 ≤ s₁ * s₂ ∧ 217 ≤ P.s ∧ 217 ≤ radical P.index) ∧
        (P.p % 24 = 1 →
          s₀ % 12 = 1 ∧ s₀ % 4 = 1 ∧ s₁ % 24 = 1 ∧ s₂ % 24 = 3 ∧
          73 ≤ s₁ ∧ 3 ≤ s₂ ∧ 219 ≤ s₁ * s₂ ∧ 73 ≤ sB ∧ 3 ≤ sA ∧ 219 ≤ P.s) ∧
        (P.p % 24 = 5 →
          s₀ % 4 = 3 ∧ 3 ≤ s₀ ∧ s₁ % 24 = 21 ∧ s₂ % 24 = 7 ∧
          21 ≤ s₁ ∧ 7 ≤ s₂ ∧ 651 ≤ s₁ * s₂ ∧ 7 ≤ sA ∧ 7 ≤ sB ∧ 217 ≤ P.s ∧
          (¬ (3 ∣ s₀) → 7 ≤ s₀ ∧ 231 ≤ sB ∧ 7161 ≤ P.s)) ∧
        (P.p % 24 = 13 →
          s₀ % 12 = 7 ∧ 7 ≤ s₀ ∧ s₁ % 24 = 13 ∧ s₂ % 24 = 15 ∧
          13 ≤ s₁ ∧ 39 ≤ s₂ ∧ 1443 ≤ s₁ * s₂ ∧ 13 ≤ sA ∧ 91 ≤ sB ∧ 3367 ≤ P.s ∧
          2 ≤ omega sB ∧ 3 ≤ omega P.s ∧ 3 ≤ omega P.index ∧
          (¬ (3 ∣ r) → 39 ≤ sA ∧ 10101 ≤ P.s)) ∧
        (P.p % 24 = 17 →
          s₀ % 4 = 1 ∧ (3 ∣ s₀ ↔ s₀ % 12 = 9) ∧ s₁ % 24 = 9 ∧ s₂ % 24 = 19 ∧
          57 ≤ s₁ ∧ 19 ≤ s₂ ∧ 2451 ≤ s₁ * s₂ ∧ 19 ≤ sA ∧ 57 ≤ sB ∧ 2451 ≤ P.s ∧
          (3 ∣ s₀ → 21 ≤ s₀ ∧ 133 ≤ sB ∧ 5719 ≤ P.s)) ∧
        (P.p % 3 = 1 → Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ y = y₀ * z₁ ∧ 73 ≤ sB ∧ 219 ≤ P.s) ∧
        (P.p % 3 = 2 →
          3 ∣ y ∧ 3 ∣ P.v ∧ 3 ≤ y ∧ 3 ≤ P.v ∧ 651 ≤ s₁ * s₂ ∧
          (3 ∣ s₀ →
            Nat.gcd s₀ s₁ = 3 ∧ s₀ * s₁ = 9 * sB ∧ ¬ (3 ∣ sB) ∧ ¬ (3 ∣ P.s) ∧ y = 3 * y₀ * z₁) ∧
          (¬ (3 ∣ s₀) →
            Nat.Coprime s₀ s₁ ∧ sB = s₀ * s₁ ∧ 3 ∣ sB ∧ 3 ∣ P.s ∧ 3 ∣ y₀ ∧ y = y₀ * z₁ ∧
            9 ∣ P.m ∧ 2 ≤ P.m.factorization 3 ∧ n % 324 = 81 ∧ 57 ≤ sB ∧ 2451 ≤ P.s))
  ```
  *(Note : `P.p % 3 = 2 ∧ ¬(3 ∣ s₀)` implique `P.p % 24 ∈ {5, 17}`, donc `min(231, 57) = 57 ≤ sB` et `min(7161, 2451) = 2451 ≤ P.s`, strictement meilleur que `651` !)*

- **`T2` — `theorem alpha_ge_five_lock_b_run3_coupling`** *(dépend : `T1`, `fifteen_mul_radical_m_le`, `odd_perfect_bigOmega_lower_bounds_tight`, `six_le_omega_of_not_five_dvd`, `m_ge_57915`, `no_odd_perfect_below_19538715893697`, `alpha_ge_five_s_arith_structure`, `alpha_mod_six_eq_five_sylvester_and_roberts`)* :
  ```lean
  theorem alpha_ge_five_lock_b_run3_coupling
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
      15 * P.s ≤ P.m ∧ 57915 ≤ P.m ∧ 19538715893697 ≤ n ∧
      2 * omega n + 7 ≤ bigOmega n ∧ 17 ≤ bigOmega n ∧
      (¬ (5 ∣ n) → 6 ≤ omega n ∧ 5 ≤ omega P.m ∧ 19 ≤ bigOmega n) ∧
      (3 ∣ (P.α + 1) / 2 →
        217 ≤ P.s ∧ 217 ≤ radical P.index ∧ 217 ≤ P.index ∧ 217 ≤ radical P.m ∧ 3255 ≤ P.m ∧
        (∀ s₁ s₂ z₁ z₂ : ℕ, 0 < s₁ → 0 < s₂ → 0 < z₁ → 0 < z₂ → Squarefree s₁ → Squarefree s₂ →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 →
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 →
          219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m) ∧
        (P.p % 7 ≠ 1 → 7 ∣ n ∧ ¬ (5 ∣ n) ∧ 6 ≤ omega n ∧ 5 ≤ omega P.m ∧ 19 ≤ bigOmega n))
  ```

- **`T3` — `theorem alpha_ge_five_not_three_dvd_k_obstructions`** *(dépend : `alpha_ge_five_cyclotomic_half_factorization`, `alpha_ge_five_mod_three_and_mod_eight_obstructions`, Bloc 0)* :
  ```lean
  theorem alpha_ge_five_not_three_dvd_k_obstructions
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
      (hα5 : 5 ≤ P.α) (hk3 : ¬ (3 ∣ (P.α + 1) / 2)) :
      let k := (P.α + 1) / 2
      9 ≤ P.α ∧ 5 ≤ k ∧ Odd k ∧
      ∀ sA sB x y : ℕ, 0 < sA → 0 < sB → 0 < x → 0 < y →
        σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 → P.p ^ k + 1 = 2 * sB * y ^ 2 → P.s = sA * sB →
        ¬ (3 ∣ sA) ∧ 5 ≤ sA ∧
        (P.p % 8 = 1 → sA % 8 = k % 8) ∧
        (P.p % 8 = 5 → sA % 8 = (3 * k - 2) % 8) ∧
        (∀ q ∈ sA.primeFactors, k.minFac ≤ q) ∧ k.minFac ≤ sA ∧
        (¬ (5 ∣ k) → ¬ (5 ∣ sA) ∧ (∀ q ∈ sA.primeFactors, 7 ≤ q) ∧ 7 ≤ sA) ∧
        (P.p % 3 = 2 → P.p % 9 ≠ 8 → 3 ∣ sB ∧ 3 ∣ P.s) ∧
        (P.p % 8 = 5 → ¬ (5 ∣ k) → 21 ≤ P.s) ∧
        (P.p % 24 = 13 → 7 ≤ sB ∧ 35 ≤ P.s ∧ (¬ (5 ∣ k) → 77 ≤ P.s))
  ```

---

### Bloc 2 — Percée *abc* unifiée à `ε = 1/24` + facteurs individuels `s₀, s₁, s₂` + Baker/NTerm (`T4–T7`, ~420–480 lignes) `[ESQUISSE COMPLÈTE]`

- **`T4` — `theorem alpha_ge_five_euler_abc_one_twentyfourth_bounds`** *(dépend : `alpha_ge_five_euler_abc_param_bound`, `alpha_ge_five_s_arith_structure`, `alpha_mod_six_eq_five_sylvester_and_roberts`, `T2`)* :
  ```lean
  theorem alpha_ge_five_euler_abc_one_twentyfourth_bounds (K : ℝ → ℝ)
      (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
      (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
      2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
      2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.index : ℝ) ^ 25 ∧
      2 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (radical P.m : ℝ) ^ 25 ∧
      30 ^ 25 * (P.p : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.m : ℝ) ^ 25 ∧
      2 ^ 25 * (P.p : ℝ) ^ 50 < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
      4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 25 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 50 ∧
      6 ^ 25 * (P.v : ℝ) ^ 50 < K (1 / 24) ^ 96 * (P.s : ℝ) ^ 25 ∧
      16 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 192 * (P.index : ℝ) ^ 25 * (P.s : ℝ) ^ 100 ∧
      (P.m < P.p ^ P.α → 64 ^ 25 * (n : ℝ) ^ 25 < K (1 / 24) ^ 288 * (P.s : ℝ) ^ 150) ∧
      (9 ≤ P.α → 8 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 50 < K (1 / 24) ^ 144 * (P.s : ℝ) ^ 75) ∧
      (17 ≤ P.α → 16 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 75 < K (1 / 24) ^ 192 * (P.s : ℝ) ^ 100) ∧
      (((23 * P.α - 52 : ℕ) : ℝ) * Real.log 5 + 25 * Real.log 2 <
        48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ)) ∧
      (3 ∣ (P.α + 1) / 2 →
        2 ^ 25 * (13 : ℝ) ^ (23 * P.α - 52) < K (1 / 24) ^ 48 * (P.s : ℝ) ^ 25 ∧
        ((23 * P.α - 52 : ℕ) : ℝ) * Real.log 13 + 25 * Real.log 2 <
          48 * Real.log (K (1 / 24)) + 25 * Real.log (P.s : ℝ))
  ```

- **`T5` — `theorem alpha_ge_five_half_equations_abc_one_twentyfourth_bounds`** *(dépend : `alpha_ge_five_half_equations_abc_bounds`)* :
  ```lean
  theorem alpha_ge_five_half_equations_abc_one_twentyfourth_bounds (K : ℝ → ℝ)
      (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) :
      let k := (P.α + 1) / 2
      (∀ sB y : ℕ, 0 < sB → 0 < y → P.p ^ k + 1 = 2 * sB * y ^ 2 →
        (y : ℝ) ^ 25 < 2 * K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) ∧
        (P.p : ℝ) ^ (23 * k - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 3 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 19 < 3 ^ 125 * K (1 / 24) ^ 240 * (sB : ℝ) ^ 125 ∧
        (9 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
        (17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 9 < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25) ∧
        (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (sB : ℝ) ^ 25)) ∧
      (∀ sA x : ℕ, 0 < sA → 0 < x → σ 1 (P.p ^ (k - 1)) = sA * x ^ 2 →
        (x : ℝ) ^ 25 < K (1 / 24) ^ 24 * (P.p : ℝ) ^ (k + 25) ∧
        (9 ≤ P.α →
          (P.p : ℝ) ^ (23 * k - 75) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ∧
          ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25 ∧
          (17 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 7 < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25) ∧
          (P.m < P.p ^ P.α → (n : ℝ) < K (1 / 24) ^ 48 * (sA : ℝ) ^ 25)))
  ```

- **`T6` — `theorem alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds`** *(dépend : Bloc 0)* :
  ```lean
  theorem alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds (K : ℝ → ℝ)
      (hABC : EffectiveABCConjectureStmt K) (n : ℕ) (P : OddPerfectParams n)
      (hα17 : 17 ≤ P.α) (hk3 : 3 ∣ (P.α + 1) / 2) :
      let k := (P.α + 1) / 2
      let r := k / 3
      let Q := P.p ^ r
      3 ≤ r ∧ 3 * r = k ∧ P.α = 6 * r - 1 ∧
      (∀ s₀ y₀ : ℕ, 0 < s₀ → 0 < y₀ → (Q + 1) / 2 = s₀ * y₀ ^ 2 →
        (∀ ε : ℝ, 0 < ε →
          (P.p : ℝ) ^ ((1 - ε) * (r : ℝ) - (2 + 2 * ε)) <
            K ε ^ 2 * (3 : ℝ) ^ (1 + ε) * (s₀ : ℝ) ^ (1 + ε) ∧
          (y₀ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((r + 1 : ℕ) : ℝ) * ε)) ∧
        (P.p : ℝ) ^ (23 * r - 50) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 ∧
        ((P.p ^ P.α : ℕ) : ℝ) < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25 ∧
        (29 ≤ P.α → ((P.p ^ P.α : ℕ) : ℝ) ^ 2 < 3 ^ 25 * K (1 / 24) ^ 48 * (s₀ : ℝ) ^ 25) ∧
        (P.m < P.p ^ P.α → (n : ℝ) < 3 ^ 75 * K (1 / 24) ^ 144 * (s₀ : ℝ) ^ 75)) ∧
      (∀ s₁ z₁ : ℕ, 0 < s₁ → 0 < z₁ → Q ^ 2 - Q + 1 = s₁ * z₁ ^ 2 →
        (∀ ε : ℝ, 0 < ε →
          (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
            K ε ^ 2 * (2 : ℝ) ^ (1 + ε) * (s₁ : ℝ) ^ (1 + ε) ∧
          (z₁ : ℝ) ^ (1 + ε) < K ε * (2 : ℝ) ^ ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε)) ∧
        (P.p : ℝ) ^ (44 * r - 50) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ∧
        ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25 ∧
        (P.m < P.p ^ P.α → (n : ℝ) < 2 ^ 25 * K (1 / 24) ^ 48 * (s₁ : ℝ) ^ 25)) ∧
      (∀ s₂ z₂ : ℕ, 0 < s₂ → 0 < z₂ → Q ^ 2 + Q + 1 = s₂ * z₂ ^ 2 →
        (∀ ε : ℝ, 0 < ε →
          (4 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ ((2 - 4 * ε) * (r : ℝ) - (2 + 2 * ε)) <
            K ε ^ 2 * (s₂ : ℝ) ^ (1 + ε) ∧
          (2 * z₂ : ℝ) ^ (1 + ε) < K ε * (P.p : ℝ) ^ (1 + ((3 * r + 1 : ℕ) : ℝ) * ε)) ∧
        4 ^ 25 * (P.p : ℝ) ^ (44 * r - 50) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ∧
        4 ^ 25 * ((P.p ^ P.α : ℕ) : ℝ) ^ 4 < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25 ∧
        (P.m < P.p ^ P.α → 4 ^ 25 * (n : ℝ) < K (1 / 24) ^ 48 * (s₂ : ℝ) ^ 25))
  ```
  *(Esquisse : `s₀` sur `1 + P.p^r = 2 s₀ y₀²`, `R₀ = 2 P.p s₀ y₀`, `R₀² < 3 P.p^(r+2) s₀` ; `s₁` sur `1 + P.p^(3r) = (Q+1) s₁ z₁²`, `R₁ = P.p (Q+1) s₁ z₁`, `R₁² < 2 P.p^(4r+2) s₁` ; `s₂` sur `1 + (Q-1) s₂ z₂² = P.p^(3r)`, `rad(Q-1) ≤ (Q-1)/2` par `4 ∣ Q-1`, `R₂ = P.p ((Q-1)/2) s₂ z₂`, `4 R₂² < P.p^(4r+2) s₂`. Utiliser `zify [hQ_le_sq]` et `zify [(by omega : 1 ≤ Q)]` pour les identités en `ℕ`.)*

- **`T7` — `theorem lock_b_tight_baker_and_nterm_abc_bounds`** *(dépend : `T4`, `T5`, `T6`, `baker_explicit_abc_imp_effective_abc`, `effective_abc_of_nterm_abc`)* :
  Porte les bornes phares de `T4–T6` (Euler `2^25 p^(23α-52)`, `sB`, `sA`, et facteurs individuels `s₀, s₁, s₂` pour `17 ≤ P.α ∧ 3 ∣ k`) vers `BakerExplicitABCStmt` (en conservant `effectiveABCConstOfBaker C (1 / 24)` symbolique, zéro `IMP-04`) et `NTermABCConjectureStmt K` (via `K 3`).

---

### Bloc 3 — Finitude élargie, réduction anti-`IMP-12` & filtre anti-*spoof* / `IMP-13` (`T8–T11`, ~380–450 lignes) `[ESQUISSE COMPLÈTE]`

- **`T8` — `theorem alpha_mod_six_eq_five_individual_factors_captured_finite_of_abc`** *(dépend : `T4`, `T5`, `T6`, `bounded_radical_index_odd_perfect_effective_bound`, `alpha_ge_five_euler_abc_continuous_s_family`, `baker_explicit_abc_imp_effective_abc`, `effective_abc_of_nterm_abc`)* :
  Sous chacune des 4 variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`), pour tous `a b` (`0 < b`, `5 * a < 3 * b`), `R S : ℕ`, `S_p : Finset ℕ`, finitude simultanée :
  1. du 8-uplet `(P.p, P.α, s₀, s₁, s₂, sB, P.s, P.v)` capturant `sB ≤ S ∨ s₀ * s₁ ≤ S ∨ P.s ≤ S ∨ radical P.index ≤ R ∨ P.index.primeFactors ⊆ S_p ∨ (9 ≤ P.α ∧ sA ≤ S) ∨ (17 ≤ P.α ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S))` ;
  2. de l'ensemble des `n` parfaits impairs avec `5 ≤ P.α ∧ 3 ∣ (P.α + 1) / 2` et la disjonction correspondante (avec `P.m < P.p ^ P.α`).

- **`T9` — `theorem no_odd_perfect_of_effective_abc_and_lock_b_tight`** *(strict anti-`IMP-12` ; dépend : `T1`, `T2`, `T3`, `T5`, `T6`, `lock_a_effective_alpha_one_closure`, `no_odd_perfect_of_alpha_dichotomy_discharged`, `bounded_radical_index_pointwise_explicit_abc_bound`, `alpha_ge_five_euler_abc_continuous_s_family`, `alpha_mod_six_eq_five_three_factorization`, `alpha_five_exact_three_factorization`, `alpha_mod_six_eq_five_sylvester_and_roberts`)* :
  ```lean
  theorem no_odd_perfect_of_effective_abc_and_lock_b_tight (K : ℝ → ℝ)
      (hABC : EffectiveABCConjectureStmt K) (a b : ℕ) (hb_pos : 0 < b) (hab : 5 * a < 3 * b)
      (R S B₁ B_p B₂ B : ℕ)
      (hB₁_pos : 1 ≤ B₁)
      (hB₁ : K (1 / 6) ^ 6 * (max R 1 : ℝ) ^ 7 < (B₁ : ℝ))
      (hBp : K (1 / 6) ^ 60 * (max R 1 : ℝ) ^ 35 < (B_p : ℝ))
      (hB₂_pos : 1 ≤ B₂)
      (hB₂ : K (1 / 6) ^ 6 * ((B_p * max R 1 : ℕ) : ℝ) ^ 7 < (B₂ : ℝ))
      (hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ))
      (hB_s : K (((3 * b - 5 * a : ℕ) : ℝ) / (3 * ((5 * a + 9 * b : ℕ) : ℝ))) ^ (45 * b) ≤ (B : ℝ))
      (hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ))
      (hB_C : max (10 * (B₁ ^ B₁) ^ 12) (B_p * (B₂ ^ B₂) ^ 2) < B)
      (hBelow : GoalNoOddPerfectBelowStmt B)
      (hResB_not3 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        9 ≤ P.α → ¬ (3 ∣ (P.α + 1) / 2) → P.m < P.p ^ P.α →
        (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
        15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
        (∃ sA sB x y : ℕ,
          0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧ Squarefree sA ∧ Squarefree sB ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
          P.s = sA * sB ∧ P.v = x * y ∧
          ¬ (3 ∣ sA) ∧ ((P.α + 1) / 2).minFac ≤ sA ∧
          (P.p % 8 = 1 → sA % 8 = ((P.α + 1) / 2) % 8) ∧
          (P.p % 8 = 5 → sA % 8 = (3 * ((P.α + 1) / 2) - 2) % 8) ∧
          (¬ (5 ∣ (P.α + 1) / 2) → 7 ≤ sA) ∧
          S < sA ∧ S < sB) → False)
      (hResB_alpha5 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
        P.m < P.p ^ 5 → (P.p ^ 5) ^ a < P.s ^ b → R < radical P.index →
        217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
        (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < y ∧
          Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sB ∧
          (P.p + 1) / 2 = s₀ * y₀ ^ 2 ∧ P.p ^ 2 - P.p + 1 = s₁ * z₁ ^ 2 ∧
          P.p ^ 2 + P.p + 1 = s₂ * z₂ ^ 2 ∧ P.p ^ 3 + 1 = 2 * sB * y ^ 2 ∧
          sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2 ∧ P.s = s₂ * sB ∧ P.v = z₂ * y ∧
          219 ≤ s₁ * s₂ ∧ 5 * (s₁ * s₂) ≤ P.m ∧ S < sB ∧
          (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
      (hResB_alpha_ge17 : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        17 ≤ P.α → 3 ∣ (P.α + 1) / 2 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 →
        P.m < P.p ^ P.α → (P.p ^ P.α) ^ a < P.s ^ b → R < radical P.index →
        217 ≤ P.s → 15 * P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n →
        (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y : ℕ,
          0 < s₀ ∧ 0 < s₁ ∧ 0 < s₂ ∧ 0 < y₀ ∧ 0 < z₁ ∧ 0 < z₂ ∧
          0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
          Squarefree s₀ ∧ Squarefree s₁ ∧ Squarefree s₂ ∧ Squarefree sA ∧ Squarefree sB ∧
          (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 - P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₁ * z₁ ^ 2 ∧
          (P.p ^ ((P.α + 1) / 2 / 3)) ^ 2 + P.p ^ ((P.α + 1) / 2 / 3) + 1 = s₂ * z₂ ^ 2 ∧
          σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
          P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
          P.s = sA * sB ∧ P.v = x * y ∧
          219 ≤ s₁ * s₂ ∧ s₁ * s₂ ∣ 3 * P.s ∧ 5 * (s₁ * s₂) ≤ P.m ∧
          S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧
          (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬ (3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False)
      (hResC : ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.p ^ P.α < P.m → R < radical P.index → (P.α = 1 → 2 ≤ omega P.index) → False) :
      OddPerfectTarget
  ```

- **`T10` — `theorem two_tight_lock_b_split_bound_and_finite_of_baker_abc`** :
  Corollaire sous `BakerExplicitABCStmt` via un lemme privé `lock_b_tight_split_bound_core_lbt` partagé avec `T9` : si `hResB_not3`, `hResB_alpha5`, `hResB_alpha_ge17` et `hResC` sont éliminés, alors `(∃ B : ℕ, ∀ n, Odd n → Nat.Perfect n → n < B) ∧ {n | Odd n ∧ Nat.Perfect n}.Finite`.

- **`T11` — `theorem descartesSpoof_and_boundary_lock_b_tight_filter`** *(100 % symbolique, zéro `IMP-04`)* :
  Certifie `descartesSpoof` (`198585576189 < 19538715893697`, `¬ (15 * radical 3003 ≤ 3003)`, `91 < 217`, `3003 < 57915`, `¬ (5 ≤ 1)`), `p = 5` (`σ 1 (5^5) = 2 * 217 * 3^2`, `21 * 31 = 651`, réfutation symbolique `217 ^ 25 < 2 ^ 25 * 13 ^ 63` et validation `2 ^ 25 * 5 ^ 63 < 217 ^ 25`), `p = 313` (`313^2 + 313 + 1 = 3 * 181^2`), `p = 41` et `p = 89` (`41 % 24 = 17`, `21 % 12 = 9 ≠ 1`, `89 % 24 = 17`, `5 % 12 = 5 ≠ 1`), `k = 5, p = 41` (`σ 1 (41^4) = 5 * 579281`, `5 ∣ sA`), et `k = 5, p = 17` (`17 % 9 = 8`, `v₃((17^5 + 1)/2) = 2`, `3 ∤ sB`).

---

## 5. Résultats des vérifications & guide de formalisation pour Track A

1. **Batterie Python/SymPy (`proofs_or_notes/scripts/sprint_05_trackB_t4_verify.py`, `4.83 s`, exit `0`, arithmétique exacte `int`/`Fraction`/`sympy.Rational`)** :
   - **Batterie 1** : `1 266` cyclotomiques squarefree `≤ 10 000` (`0.04 s`) + `664` couples `(p, r)` (`r = 1, p ≤ 10000` [609] ; `r = 3, p ≤ 500` [44] ; `r = 5, p ≤ 100` [11] ; `0.18 s`) — `0` échec, tous les minima Niveau B sharp vérifiés et atteints (`p = 97, 313, 5, 653, 13, 17, 41, 89, 2273`).
   - **Batterie 2** : `664` couples (`0.09 s`), `3 ∣ y ∧ 3 ∣ P.v` vérifié sur `338/338` cas `p % 3 = 2`, et `9 ∣ P.s * P.v` sur `97/97` cas `¬(3 ∣ s₀)`.
   - **Batterie 3** : `882` couples `¬(3 ∣ k)` (`k ∈ {5, 7, 11, 13, 17, 19}`, `p ≤ 2000`, `2.97 s`) — `0` échec, témoins `k = 5, p = 41` (`5 ∣ sA`) et `k = 5, p = 17` (`3 ∤ sB`) confirmés.
   - **Batterie 4** : toutes les inégalités `ε = 1/24` (`T4`, `T5`, `T6`) prouvées en `sympy.Rational` + testées à `K = 1` sur `p ≤ 200`, `r ∈ {3, 5, 7}` (`1.59 s`, `0` échec) ; ratios max `K = 1` : `1.4105e-07` (`log 5`), `3.5462e-31` (`log 13`, `p ≥ 13`), `1.6786e-20` (`s₀`), `2.6549e-30` (`s₁`), `2.7185e-33` (`s₂`). Audit `K < 1` : **0 borne** n'exige `1 ≤ K(1/24)`.
   - **Batterie 5** : tous les témoins `descartesSpoof`, `IMP-13` et Sprint 03 confirmés exacts.
2. **Sondes Lean `v4.37.0` (`lake env lean --stdin`, `[BENCHMARK LEAN OK]`)** :
   - **Sonde 6A** (`5.19 s`, exit `0`) : imports exacts + `25` dépendances résolues.
   - **Sonde 6B** (`4.72 s` wall / `1.98 s` user, exit `0`, `0` warning, `0` `maxRecDepth`) : module complet avec patron `mod24_bounds_bench` (`7` bornes + `s0_mod12_eq9_ge21` + `3` produits copremiers + `norm_num` + témoins anti-*spoof*).
   - **Sonde 6C** (exit `0`) : typecheck exact des signatures `T1`, `T4`, `T6`, `T9` + `26` `#check`.
3. **Plan de découpage incrémental recommandé pour Track A (Sprint 06+)** :
   - **Passe 1 (~600–700 l.)** : Bloc 0 + Bloc 1 (`T1`, `T2`, `T3`, `100 % ℕ`) → `lake env lean strategy/Strategy/Proofs/LockBTightBounds.lean`.
   - **Passe 2 (~420–480 l.)** : Bloc 2 (`T4`, `T5`, `T6`, `T7`, *abc* unifié `ε = 1/24` + Baker/NTerm) → compilation vérifiée.
   - **Passe 3 (~380–450 l.)** : Bloc 3 (`T8`, `T9`, `T10`, `T11`) + export `Strategy/Proofs.lean` + audit complet `proof-auditor` (`lake build`, `grep`, `#print axioms`, `inferInstance`).
