# Track B — Sprint 09 (Cycle 35) : DAG complet prêt-à-formaliser pour **T7** (`AssemblyStatusV3.lean`)

- **Piste sélectionnée (`state/backlog.md`)** : **T7** (`Track B → Track A`, priorité `P2`, statut `todo`) — *Consolidation `strategy/Strategy/Proofs/AssemblyStatusV3.lean`* : fusion complète de `AssemblyStatusV2` avec les 3 modules fraîchement prouvés **T3 (`LockCStrataTight`)**, **T4 (`LockBTightBounds`)** et **T6 (`RadicalRegimeTight` : `rad(n)^62 < n^39`)**, et pont paramétré prêt à décharger en 3 lignes **T1b (`kuhnel_omega_ge_six`)** et **T2 (`GoalNoOddPerfectBelow (10^17)`)**.
- **Script de vérification exact (`int`/`Fraction`/`sympy`, zéro `float`)** : [`proofs_or_notes/scripts/sprint_09_trackB_t7_verify.py`](../scripts/sprint_09_trackB_t7_verify.py) (`560` lignes ; commande `PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_09_trackB_t7_verify.py` → **`exit 0`**).
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG modulaire en **`4` blocs (`~1 280–1 450` lignes Lean, `11` théorèmes publics, zéro `instance`, zéro `sorry`, strict anti-`IMP-12`, zéro modification des modules gelés)**, compilable **immédiatement** sur T3 + T4 + T6 (sans attendre T1a/T1b/T2) et validé par **`4` sondes Lean `v4.37.0` lecture seule (`3.70 s` à `5.42 s`, `-DwarningAsError=true`)**.

---

## 0. Arbitrage du backlog (`state/backlog.md`) & Isolation absolue

Lecture complète de `state/backlog.md`, `PROGRESS.md` (`IMP-01` à `IMP-14`) et `PROOF_PLAN.md` :
- **T1a** (`OmegaSixRegimes.lean`) : piste active `P1` de **Track A** sur ce sprint.
- **T1b** (`OmegaSixComplete.lean`) et **T2** (`OmegaSixLowerBoundTight.lean`, $B = 10^{17}$) : DAGs Track B déjà livrés et benchmarkés aux Sprints 08 et 02 (`sprint_08_trackB_dag.md`, `sprint_02_trackB_dag.md`).
- **T3**, **T4**, **T6** : `proved` `[PROUVÉ LEAN]` et exportés dans `Strategy.Proofs`.
- **T5** : `blocked` (`sprints_bloques = 2`, rotation maintenue).
- **T7 (`AssemblyStatusV3.lean`)** : première piste `todo` désignée pour **Track B au Sprint 09** (distincte de T1a).

**Isolation Track B respectée à 100 %** : zéro modification sur `strategy/`, `assumptions/`, `PerfectNumber/`, `PROGRESS.md`, `state/backlog.md` et `.lake/` ; zéro `lake build` ; écritures exclusives dans `proofs_or_notes/scripts/sprint_09_trackB_t7_verify.py` et `proofs_or_notes/track_b/sprint_09_trackB_dag.md`.

---

## 1. Avancées structurelles v3 & Pièges réfutés avant formalisation

### 1.1 Gains mathématiques authentiques de v3 par rapport à `AssemblyStatusV2`
1. **Relèvement inconditionnel global `115831 ≤ P.index` pour TOUT `P.α = 1`** `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]` :
   - Contrairement à v2 (`66875 ≤ P.index`) et à T3 (qui ne montrait `115831 ≤ P.index` que dans `ω(d) = 2` ou `g = 1`), le raccord entre `P.p < P.m` (`2 * 57915 = 115830 < P.index` + `Odd P.index`) et `P.m < P.p` (`115831 ≤ 13 ^ 5 ≤ 13 ^ 16 ≤ P.index` via `dris_narrow_band_unconditional_tight`) établit **`P.α = 1 → 115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2`** inconditionnellement pour **tout** `P.α = 1`.
2. **Percée radicale T6 intégrée dans le socle et dans tous les verrous** `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` :
   - `(radical n) ^ 62 < n ^ 39` ($39/62 \approx 0{,}6290 < 19/30 < 9/14 < 17/26$), `(radical n) ^ 30 < n ^ 19`, quotients `15 / 21 / 35 / 77 * radical P.m ≤ P.m`, hiérarchie de Zelinsky `(15 * radical n)^(2k-1) < n^k`, et pour `5 ≤ P.α` : **`968877 * (radical n) ^ 2 ≤ n`** (saut `× 158.18` sur `6125`), **`34453125`** (`9 ≤ α`), **`463203125`** (`¬(3 ∣ n)`), et **`(radical n) ^ 8 < n ^ 5`**.
3. **Fusion simultanée T3 + T4 + T6 dans les 4 réductions *abc* (Bloc 2)** `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]` :
   - Remplace **simultanément** les 2 bornes `hB_sB` (`K(1/6)^72 * S^42`) et `hB_sA` (`K(1/8)^80 * S^45`) de v2 par l'unique borne unifiée de T4 à $\varepsilon = 1/24$ : **`hB_S : ((3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25) ^ 3 ≤ (B : ℝ)`** (couvrant `sB`, `sA` pour `9 ≤ α`, et les facteurs individuels `s₀, s₁, s₂` pour `17 ≤ α`), **ET** élimine simultanément la strate `ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` de Lock C via le pont public reconstruit `omega_two_cofactor_one_ge_three_explicit_bound_as3` (sans toucher aux modules gelés `LockCStrataTight.lean` / `LockBTightBounds.lean`).
   - Architecture unifiée autour d'un unique cœur privé **`close_locks_bc_v3_bound`** (sans `hBelow` ni `hB_A`), dont se déduisent en quelques lignes les **4** théorèmes du Bloc 2 (`EffectiveABC`, `Threshold`, `NTermABC`, `BakerExplicitABC`).
4. **Pont paramétré T1b + T2 avec conséquences croisées sharp** `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]` :
   - Sous `(hk6 : 6 ≤ omega n)`, `(hm984 : 984555 ≤ P.m)` et `(hBelow17 : GoalNoOddPerfectBelowStmt (10 ^ 17))` :
     * **`15 ≤ bigOmega n`** (incond. sous `hk6`, via `2 * omega n + 3 ≤ bigOmega n`) et **`5 ≤ P.α → 19 ≤ bigOmega n`** (via `2 * omega n + 7 ≤ bigOmega n`) ;
     * **`P.α = 1 → 1969111 ≤ P.index ∧ 1969111 * P.p < 2 * P.m ^ 2`** (pour **tout** `P.α = 1`, rendant inutile un paramètre séparé `1136867 ≤ P.index`, et `P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2`) ;
     * **`P.α = 1 ∧ P.p < P.m ∧ g = 1 → 993 ≤ m₀ ∧ (P.s = 1 → 1053 ≤ m₀)`** (bornes sharp vérifiées : `993` via `1969111 ≤ d < 2 * m₀^2`, et `1053` impair via `27 * 10^17 < 2 * m₀^6`) ;
     * Relèvement du seuil Lock A `K (2 / 11) ^ 12 ≤ 10 ^ 17` (`26^12 < 10^17 < 27^12`, vs `12^12 < 19538715893697 < 13^12`).

### 1.2 Pièges et fausses intuitions réfutés avant formalisation (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

| # | Affirmation candidate testée | Verdict | Contre-exemple exact & Correctif retenu |
| :---: | :--- | :--- | :--- |
| **1** | Sous `10^17 ≤ n` et `3 * n < 2 * m₀^6`, déduire `739 ≤ m₀` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `2 * 728^6 = 297727034414071808 < 3 * 10^17 < 300189270593998242 = 2 * 729^6` (contre-exemples impairs `m₀ = 729` et `m₀ = 735 = 3·5·7²`). **Correctif** : utiliser `1969111 ≤ P.index = σ(m₀²) < 2 * m₀²` (`2 * 992² = 1968128 < 1969111 < 1972098 = 2 * 993²`), qui prouve **`993 ≤ m₀`** (strictement meilleur que `729`). |
| **2** | Sous `10^17 ≤ n`, `P.s = 1` et `27 * n < 2 * m₀^6`, déduire `1066 ≤ m₀` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `2 * 1051^6 = 2695543171525587602 < 27 * 10^17 < 2726466857104638258 = 2 * 1053^6` (contre-exemples impairs `m₀ = 1053` et `m₀ = 1065 = 3·5·71`). **Correctif** : borne sharp exacte **`1053 ≤ m₀`** (en exploitant `Odd m₀` issu de `alpha_one_large_m_cofactor_one_structure`). |
| **3** | Déduire `1974025 * P.p < 2 * P.m^2` (`P.s = 1`) depuis `P.p < P.m` et `984555 ≤ P.m` seuls | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `m = 984555`, `p = 984541` (`p < m`, premier `≡ 1 mod 4`) donne `1974025 * 984541 = 1943508547525 > 1938697096050 = 2 * 984555^2`. **Correctif** : utiliser systématiquement **`(sigma_m_sq_lt_two_mul_m_sq n P).2`** (`P.p ^ P.α * P.index < 2 * P.m ^ 2`, déjà public via `IndexABC`). |
| **4** | En algèbre pure (sans `hABC`), supposer `M ≤ M^3` pour `M = 3^25 * K(1/24)^48 * S^25` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | Pour `S = 1, K(1/24) = 1/2`, `M = 3^25 / 2^48 < 1` et `M^3 < M`. *(Note : sous `EffectiveABCConjectureStmt K`, le triplet copremier `(1, 8, 9)` force en fait `K(1/24) > 1`, `M > 6.67e18`.)* **Correctif** : dans `s_factor_abc_lt_M_as3`, toujours élever `((P.p^P.α : ℕ) : ℝ) < M` au cube via `pow_lt_pow_left₀` (zéro hypothèse `1 ≤ M` requise). |
| **5** | Déléguer la fusion v3 à `AssemblyStatusV2.close_locks_bc_v2` en passant `hB_S` | **`[RÉFUTÉ + CONTRE-EXEMPLE]`** | `hB_S` (`(3^25 K(1/24)^48 S^25)^3`) **n'implique ni `hB_sB` ni `hB_sA`** (`K` non supposée monotone ; et même à `K = 2, S = 10`, `hB_S` est strictement plus petite). **Correctif** : écrire directement `close_locks_bc_v3_bound` sur les théorèmes publics `ε = 1/24` de `LockBTightBounds`. |
| **6** | Supposer `M₀ ≥ 2` ou `B₀ ≥ 1` comme hypothèses redondantes dans `omega_two_cofactor_one_ge_three_explicit_bound_as3` | `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]` | `0 < K(1/24) < (M₀ : ℝ)` force déjà `1 ≤ M₀`, et `0 < K(1/6)^6 * (M₀^23)^7 < (B₀ : ℝ)` force `1 ≤ B₀` ; toutes les puissances `M₀^10`, `M₀^13`, `M₀^23` fonctionnent dès `1 ≤ M₀` (vérifié en Lean dans Sonde 2). |

---

## 2. Imports exacts & conventions Lean `v4.37.0` (`[BENCHMARK LEAN OK]`)

- **Fichier cible** : `strategy/Strategy/Proofs/AssemblyStatusV3.lean` (puis ajouter `public import Strategy.Proofs.AssemblyStatusV3` dans `strategy/Strategy/Proofs.lean`).
- **Conventions impératives (`IMP-01` à `IMP-14`)** : `module`, `public section`, `namespace Strategy.Proofs`, suffixe privé **`_as3`**, **zéro `instance`** (`IMP-06`), **zéro `sorry`**, **zéro `axiom`**, **zéro `native_decide`**, strict anti-`IMP-12` (unique borne `B` + unique `hBelow : GoalNoOddPerfectBelowStmt B`), factorisation `13^5`/`13^6` avant `Nat.pow_le_pow_right` (`IMP-04`), `conv_lhs => rw [P.hn_eq]` (`IMP-05`).
- **Imports exacts (validés par Sonde 1 en `3.70 s`, zéro collision, zéro warning)** :
```lean
module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.AssemblyStatusV2
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.RadicalRegimeTight
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
```
`open ArithmeticFunction Assumptions Assumptions.Proofs Finset` et `open scoped sigma`.

> **Vérification de visibilité (`Sonde 1` + `Sonde 2` + `Sonde 4`)** : les **`37`** théorèmes publics nécessaires de `AssemblyStatusV2`, `LockCStrataTight`, `LockBTightBounds`, `RadicalRegimeTight`, `SmallEulerPowerBounds`, `LockCAlphaOneStrata`, `LockBFactorization`, `ResidualLocksTight`, `DrisNarrowBandTight`, `MultiComponentABC`, `IndexABC`, `OmegaSixAndLowerBound`, `EvenExponentsObstructions` et `ZelinskyAndRoberts` sont **tous déjà transitivement publics** via ces 4 seuls imports (aucun import supplémentaire requis).

---

## 3. DAG atomique en `4` blocs (`~1 280–1 450` lignes Lean, `11` théorèmes publics)

### Bloc 0 — Auxiliaires privés (`_as3`) & fusion technique T3 + T4 + T6 (`~390` lignes) `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

1. **Micro-helpers (~55 l.)** :
   - `m_pos_as3`, `index_pos_as3`, `index_odd_as3` (`conv_lhs => rw [P.hn_eq]`), `u_odd_as3` (vérifiés en Sonde 4 — attention : `Nat.odd_pow'` n'existe pas en Mathlib `v4.37.0`, passer directement par `P.u ∣ n`), `exists_effective_abc_of_abc_as3` (`simp only [dite_eq_left, hε]`, `IMP-14`), `n_lt_euler_pow_cube_as3`, `le_pow_self_of_prime_pow_lt_as3`.
2. **`private theorem alpha_one_index_ge_115831_as3`** (~25 l., **compilé en Sonde 4**) :
   - `(n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1) : 115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2`
   - Utilise `(sigma_m_sq_lt_two_mul_m_sq n P).2` (attention au `.2` !), `115831 ≤ 13 ^ 5 ≤ 13 ^ 16` (`IMP-04`), et `m_ge_57915`.
3. **`private theorem omega_two_cofactor_one_ge_three_explicit_bound_as3`** (~140 l., **compilé intégralement sans `sorry` en Sonde 2, `5.42 s`**) :
   ```lean
   private theorem omega_two_cofactor_one_ge_three_explicit_bound_as3 (K : ℝ → ℝ)
       (hABC : EffectiveABCConjectureStmt K) (M₀ B₀ B : ℕ)
       (hM₀ : K (1 / 24) < (M₀ : ℝ))
       (hB₀ : K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ))
       (hB : (B₀ ^ B₀) ^ 6 ≤ B)
       {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
       (hα1 : P.α = 1) (hω2 : omega P.index = 2)
       (hq₀ : q₀ ∈ P.m.primeFactors)
       (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
       (hg1 : eulerGeneratorCofactor P q₀ = 1)
       (hcase : 3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1)) :
       radical P.index < M₀ ^ 23 ∧ n < B
   ```
   - 100 % construit sur l'API publique (`alpha_one_omega_two_cofactor_one_structure`, `alpha_one_cofactor_one_tight_abc_and_baker_bounds`, `per_component_abc_bound`, `alpha_one_generator_cofactor_abc_bounds`, `per_component_abc_radical_index_bounds`, `alpha_one_cofactor_one_tight_structure`).
   - Exposants vérifiés en `Fraction` exacte :
     * `P.s ≤ q₀` : `46e₀ - 127 ≥ 11`, `48 ≤ 5 * 11` ⇒ `q₀ < M₀ ^ 5` ; si `q₀ = q₁`, `24 + 5 * 25 = 149 ≤ 7 * 22` ⇒ `q₂ < M₀ ^ 7`, `rad(d) < M₀ ^ 12 ≤ M₀ ^ 23` ; si `q₀ = q₂`, `rad(d) < M₀ ^ 10 ≤ M₀ ^ 23`.
     * `P.s = q₂ ∧ q₀ = q₁` (`e₀ ≥ 3`) : `46e₀ - 102 ≥ 36`, `36 * 22 - 25 * 25 = 167`, `1656 ≤ 10 * 167` ⇒ `q₁ < M₀ ^ 10`, puis `24 + 10 * 25 = 274 ≤ 13 * 22` ⇒ `q₂ < M₀ ^ 13`, `rad(d) < M₀ ^ 23`.
     * Puis `m₀ ≤ B₀ ^ B₀` et `3 * n < 2 * m₀ ^ 6 ⇒ n < (B₀ ^ B₀) ^ 6 ≤ B`.
4. **`private theorem s_factor_abc_lt_M_as3`** (~65 l.) :
   - Sur les seuls théorèmes publics `T5` (`alpha_ge_five_half_equations_abc_one_twentyfourth_bounds`) et `T6` (`alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds`) de `LockBTightBounds.lean` : pour `M := (3 : ℝ) ^ 25 * K (1 / 24) ^ 48 * ((max S 1 : ℕ) : ℝ) ^ 25`, prouve `((P.p ^ P.α : ℕ) : ℝ) < M` (d'où `P.m < P.p ^ P.α → (n : ℝ) < M ^ 3` via `pow_lt_pow_left₀` sans jamais supposer `1 ≤ M`) pour chacune des 5 clauses (`sB ≤ S`, `9 ≤ α ∧ sA ≤ S`, et `17 ≤ α ∧ 3 ∣ k ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S)`).
5. **`private theorem close_locks_bc_v3_bound`** (~110 l.) :
   - Prend `K, hABC, a, b, hb_pos, hab, R, S, B₁, B_p, B₂, M₀, B₀, B`, les hypothèses de bornes (`hB₁_pos, hB₁, hBp, hB₂_pos, hB₂, hM₀, hB₀, hB_s, hB_S, hB_C, hB_omega2`), et les **7 verrous résiduels enrichis v3** (Section Bloc 2).
   - Conclut `(∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.p ^ P.α < P.m → n < B) ∧ (∀ n, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 5 ≤ P.α → n < B)`.
   - Astuce validée en **Sonde 4 (`alpha5_direct_t1_t2_p4`)** : pour `P.α = 5`, instancier directement `T1` et `T2` de `LockBTightBounds` avec `sA := s₂, x := z₂` issus de `alpha_five_exact_three_factorization` (via `ArithmeticFunction.sigma_one_apply_prime_pow P.hp_prime`, économise ~40 l.).

---

### Bloc 1 — Socle inconditionnel v3, réduction aux 8 verrous enrichis & ponts T6 / T1b+T2 (`~365` lignes, `5` théorèmes publics) `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

1. **`odd_perfect_unconditional_master_summary_v3`** (~100 l.) :
```lean
theorem odd_perfect_unconditional_master_summary_v3
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    -- (1) Socle v2 : bornes de base, ω, Ω, Zelinsky, Roberts–Touchard
    (19538715893697 ≤ n ∧
      5 ≤ omega n ∧
      (¬ (3 ∣ n) → 8 ≤ omega n) ∧
      (¬ (5 ∣ n) → 6 ≤ omega n) ∧
      (¬ (3 ∣ n) → ¬ (5 ∣ n) → 15 ≤ omega n) ∧
      (¬ (3 ∣ n) → ¬ (5 ∣ n) → ¬ (7 ∣ n) → 27 ≤ omega n) ∧
      3 * n.minFac < 2 * omega n + 6 ∧
      n < 2 ^ (4 ^ omega n) ∧
      P.p ^ 3 < 3 * n ∧
      (nthLargestPrimeFactor n 2) ^ 5 < n ∧
      (nthLargestPrimeFactor n 1) ^ 2 * (nthLargestPrimeFactor n 2) ^ 2 < n ∧
      (nthLargestPrimeFactor n 3) ^ 6 < n ∧
      (∀ k : ℕ, 1 ≤ k → (nthLargestPrimeFactor n k) ^ (2 * k - 1) < n) ∧
      (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
      (2 * omega n + 3 ≤ bigOmega n ∧ 13 ≤ bigOmega n) ∧
      57915 ≤ P.m ∧ 15 ≤ P.index ∧ 15 * P.p ^ P.α < 2 * P.m ^ 2) ∧
    -- (2) Percée radical T6 : rad^62 < n^39, quotients 15/21/35/77, hiérarchie Zelinsky
    ((radical n) ^ 62 < n ^ 39 ∧
      (radical n) ^ 30 < n ^ 19 ∧
      (radical n) ^ 14 < n ^ 9 ∧
      (radical n) ^ 26 < n ^ 17 ∧
      15 * radical P.m ≤ P.m ∧
      (¬ (5 ∣ P.m) → 21 * radical P.m ≤ P.m) ∧
      (¬ (3 ∣ P.m) → 35 * radical P.m ≤ P.m) ∧
      (¬ (3 ∣ P.m) → ¬ (5 ∣ P.m) → 77 * radical P.m ≤ P.m) ∧
      225 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
      (P.p ≤ nthLargestPrimeFactor n 2 → 15 ^ 5 * (radical n) ^ 5 < n ^ 3) ∧
      (P.p ≤ nthLargestPrimeFactor n 3 → 225 ^ 6 * (radical n) ^ 12 < n ^ 7) ∧
      (∀ k : ℕ, 1 ≤ k → P.p ≤ nthLargestPrimeFactor n k →
        (15 * radical n) ^ (2 * k - 1) < n ^ k)) ∧
    -- (3) Régime α = 1 serré (T3 + relèvement universel 115831 ≤ P.index)
    (P.α = 1 →
      115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧ 4 * n < 5 * P.index ^ 3 ∧
      (omega P.index = 2 →
        P.p < P.m ∧ (P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index) ∧
        ∃ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧ 35 ≤ q₁ * q₂ ∧
          (q₁ = 3 → 13 ≤ q₂) ∧ (q₁ = 5 → 31 ≤ q₂)) ∧
      (P.p < P.m → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        eulerGeneratorCofactor P q₀ = 1 →
        241 ≤ nonGeneratorPart P q₀ ∧ 3 * n < 2 * (nonGeneratorPart P q₀) ^ 6 ∧
        q₀ % (2 * P.m.factorization q₀ + 1) ≠ 1 ∧
        (P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index ∧ 27 * n < 2 * (nonGeneratorPart P q₀) ^ 6))) ∧
    -- (4) Régime 5 ≤ α serré (T4 + T6)
    (5 ≤ P.α →
      3 ≤ P.s ∧ ¬ (P.s ∣ P.p + 1) ∧ P.p ^ 2 < P.m ∧ 15 * P.s ≤ P.m ∧
      2 * omega n + 7 ≤ bigOmega n ∧ 17 ≤ bigOmega n ∧
      968877 * (radical n) ^ 2 ≤ n ∧ (radical n) ^ 8 < n ^ 5 ∧
      (9 ≤ P.α → 34453125 * (radical n) ^ 2 ≤ n) ∧
      (¬ (3 ∣ n) → 9 ≤ P.α ∧ 463203125 * (radical n) ^ 2 ≤ n) ∧
      (3 ∣ (P.α + 1) / 2 →
        13 ≤ P.p ∧ 3 ∣ n ∧ n % 36 = 9 ∧ 217 ≤ P.s ∧ 217 ≤ radical P.index ∧
        (P.p % 7 ≠ 1 → 6 ≤ omega n ∧ 19 ≤ bigOmega n)) ∧
      (¬ (3 ∣ (P.α + 1) / 2) → 9 ≤ P.α))
```

2. **`odd_perfect_unconditional_locks_reduction_v3`** (~145 l.) : réduction inconditionnelle de `OddPerfectTarget` aux 8 sous-verrous disjoints et exhaustifs enrichis par T3 + T4 + T6 :
   - `hLockA` : v2 + `(radical n) ^ 62 < n ^ 39` ;
   - `hLockB_not3` : `9 ≤ P.α`, `¬(3 ∣ k)`, `15 * P.s ≤ P.m`, `57915 ≤ P.m`, `17 ≤ bigOmega n`, `34453125 * (radical n) ^ 2 ≤ n`, `(radical n) ^ 8 < n ^ 5`, décomposition `(sA, sB, x, y)` avec `¬(3 ∣ sA)`, `5 ≤ sA`, `k.minFac ≤ sA`, mod-8, `¬(5 ∣ k) → 7 ≤ sA` ;
   - `hLockB_alpha5` : `P.α = 5`, `13 ≤ P.p`, `3 ∣ P.m`, `3 ∣ n`, `n % 36 = 9`, `217 ≤ P.s`, `15 * P.s ≤ P.m`, `57915 ≤ P.m`, `17 ≤ bigOmega n`, `968877 * (radical n) ^ 2 ≤ n`, `(radical n) ^ 8 < n ^ 5`, 3-factorisation avec `219 ≤ s₁ * s₂`, `5 * (s₁ * s₂) ≤ P.m`, `P.p % 3 = 2 → 3 ∣ P.v ∧ (¬(3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81)` (respect strict `IMP-13`) ;
   - `hLockB_alpha_ge17` : `17 ≤ P.α`, `3 ∣ k`, mêmes invariants + `34453125 * (radical n) ^ 2 ≤ n`, `s₁ * s₂ ∣ 3 * P.s` ;
   - `hLockC_omega2` : `115831 ≤ P.index`, `115831 * P.p < 2 * P.m ^ 2`, `(radical n) ^ 62 < n ^ 39`, `35 ≤ q₁ * q₂`, `(q₁ = 3 → 13 ≤ q₂)`, `(q₁ = 5 → 31 ≤ q₂)` ;
   - `hLockC_omega_ge3_g1` : `115831 ≤ P.index`, `(radical n) ^ 62 < n ^ 39`, `241 ≤ m₀`, `3 * n < 2 * m₀ ^ 6`, `q₀ % (2 * e₀ + 1) ≠ 1`, `P.s = 1 → 341 ≤ P.u ∧ 27 * n < 2 * m₀ ^ 6` ;
   - `hLockC_omega_ge3_g_gt1` : `115831 ≤ P.index`, `(radical n) ^ 62 < n ^ 39`, `Odd g ∧ 3 * g < q₀ ^ (2 * e₀)` ;
   - `hLockC_alpha_ge5` : `15 * P.s ≤ P.m`, `57915 ≤ P.m`, `17 ≤ bigOmega n`, `968877 * (radical n) ^ 2 ≤ n`, `(radical n) ^ 8 < n ^ 5`, `(9 ≤ P.α → 34453125 * rad^2 ≤ n)`, `(¬(3 ∣ n) → 9 ≤ P.α ∧ 463203125 * rad^2 ≤ n)`.

3. **`perfect_radical_all_perfect_summary_v3`** (~15 l.) :
```lean
theorem perfect_radical_all_perfect_summary_v3 :
    (∀ n : ℕ, Odd n → Nat.Perfect n →
      (radical n) ^ 62 < n ^ 39 ∧ (radical n) ^ 30 < n ^ 19) ∧
    (∀ n : ℕ, Nat.Perfect n → (radical n) ^ 62 < 2 ^ 62 * n ^ 39) ∧
    (∀ k : ℕ, 7 ≤ k → Nat.Prime (2 ^ k - 1) →
      (radical (2 ^ (k - 1) * (2 ^ k - 1))) ^ 62 < (2 ^ (k - 1) * (2 ^ k - 1)) ^ 39)
```

4. **`kuhnel_t2_upgrade_bridge_v3`** (~85 l., **compilé intégralement en Sonde 4, `4.74 s`**) :
```lean
theorem kuhnel_t2_upgrade_bridge_v3
    (hk6 : ∀ n : ℕ, Odd n → Nat.Perfect n → 6 ≤ omega n)
    (hm984 : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 984555 ≤ P.m)
    (hBelow17 : GoalNoOddPerfectBelowStmt (10 ^ 17)) :
    (∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      10 ^ 17 ≤ n ∧
      6 ≤ omega n ∧ 15 ≤ bigOmega n ∧
      (5 ≤ P.α → 19 ≤ bigOmega n) ∧
      (P.α = 1 →
        1969111 ≤ P.index ∧ 1969111 * P.p < 2 * P.m ^ 2 ∧
        (P.s = 1 → 1405 ≤ P.u ∧ 1974025 ≤ P.index ∧ 1974025 * P.p < 2 * P.m ^ 2) ∧
        (P.p < P.m → ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          eulerGeneratorCofactor P q₀ = 1 →
          993 ≤ nonGeneratorPart P q₀ ∧
          (P.s = 1 → 1053 ≤ nonGeneratorPart P q₀)))) ∧
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      K (2 / 11) ^ 12 ≤ ((10 ^ 17 : ℕ) : ℝ) →
      GoalNoOddPerfectSmallEulerPowerStmt → GoalNoOddPerfectAlphaOneStmt)
```
*(Astuce Lean vérifiée en Sonde 4 : `hco.1.2.1` donne `P.index = σ 1 (m₀ ^ 2)` et `hspec.2.2.2.2.2.2.2.2.2.1` donne directement `σ 1 (m₀ ^ 2) < 2 * m₀ ^ 2`, prouvant `993 ≤ m₀` en 6 lignes !)*

5. **`no_odd_perfect_alpha_one_of_effective_abc_below_parametric`** (~15 l., **compilé en Sonde 4**) :
```lean
theorem no_odd_perfect_alpha_one_of_effective_abc_below_parametric
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (B : ℕ)
    (hBelow : GoalNoOddPerfectBelowStmt B)
    (hB : K (2 / 11) ^ 12 ≤ (max 19538715893697 B : ℝ))
    (hSmall : GoalNoOddPerfectSmallEulerPowerStmt) :
    GoalNoOddPerfectAlphaOneStmt
```
*(Strictement anti-`IMP-12` : unique borne `B` fixée à l'avance ; instanciable aujourd'hui avec `B = 19538715893697` et demain avec `B = 10 ^ 17` via `no_odd_perfect_below_10_pow_17`.)*

---

### Bloc 2 — Réductions effectives v3 anti-`IMP-12` & Hiérarchie *abc* (`~320` lignes, `4` théorèmes publics) `[ESQUISSE COMPLÈTE]`

Les **7 verrous résiduels communs v3** (identiques dans `close_locks_bc_v3_bound` et `T2.1`–`T2.4`) fusionnent les oracles serrés de T3, T4 et T6 :
- **`hResB_not3`** : `9 ≤ P.α → ¬(3 ∣ k) → P.m < P.p^P.α → (P.p^P.α)^a < P.s^b → R < rad(d) → 15*P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n → 34453125 * (radical n)^2 ≤ n → (radical n)^8 < n^5 → (∃ sA sB x y, ... ∧ ¬(3 ∣ sA) ∧ k.minFac ≤ sA ∧ mod8 ∧ (¬(5 ∣ k) → 7 ≤ sA) ∧ S < sA ∧ S < sB) → False` ;
- **`hResB_alpha5`** : `P.α = 5 → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 → P.m < P.p^5 → (P.p^5)^a < P.s^b → R < rad(d) → 217 ≤ P.s → 15*P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n → 968877 * (radical n)^2 ≤ n → (radical n)^8 < n^5 → (∃ s₀ s₁ s₂ sB y₀ z₁ z₂ y, ... ∧ 219 ≤ s₁*s₂ ∧ 5*(s₁*s₂) ≤ P.m ∧ S < sB ∧ (P.p % 3 = 2 → 3 ∣ P.v ∧ (¬(3 ∣ s₀) → 9 ∣ P.m ∧ n % 324 = 81))) → False` ;
- **`hResB_alpha_ge17`** : `17 ≤ P.α → 3 ∣ k → 13 ≤ P.p → 3 ∣ P.m → 3 ∣ n → n % 36 = 9 → P.m < P.p^P.α → (P.p^P.α)^a < P.s^b → R < rad(d) → 217 ≤ P.s → 15*P.s ≤ P.m → 57915 ≤ P.m → 17 ≤ bigOmega n → 34453125 * (radical n)^2 ≤ n → (radical n)^8 < n^5 → (∃ s₀ s₁ s₂ y₀ z₁ z₂ sA sB x y, ... ∧ 219 ≤ s₁*s₂ ∧ s₁*s₂ ∣ 3*P.s ∧ 5*(s₁*s₂) ≤ P.m ∧ S < s₀ ∧ S < s₁ ∧ S < s₂ ∧ S < sA ∧ S < sB ∧ (P.p % 3 = 2 → ...)) → False` ;
- **`hResC_omega2`** : `P.α = 1 → P.p < P.m → R < rad(d) → ω(d) = 2 → 115831 ≤ d → (radical n)^62 < n^39 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ(q₀^(2e₀)) → 1 < g ∨ (g = 1 ∧ ((e₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨ (e₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬(P.s = 1 ∧ q₀ % 4 = 1)))) → False` ;
- **`hResC_omega_ge3_g1`** : `P.α = 1 → P.p < P.m → R < rad(d) → 3 ≤ ω(d) → 115831 ≤ d → (radical n)^62 < n^39 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ(q₀^(2e₀)) → g = 1 → 241 ≤ m₀ ∧ 3 * n < 2 * m₀^6 → False` ;
- **`hResC_omega_ge3_g_gt1`** : `P.α = 1 → P.p < P.m → R < rad(d) → 3 ≤ ω(d) → 115831 ≤ d → (radical n)^62 < n^39 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ(q₀^(2e₀)) → 1 < g → False` ;
- **`hResC_alpha_ge5`** : `5 ≤ P.α → P.p^P.α < P.m → R < rad(d) → 15*P.s ≤ P.m → 17 ≤ bigOmega n → 968877 * (radical n)^2 ≤ n → (radical n)^8 < n^5 → False`.

Les **4 théorèmes publics** (tous anti-`IMP-12`, utilisant `hB_S` unique à $\varepsilon = 1/24$ + `(hM₀, hB₀, hB_omega2)`) :
1. **`no_odd_perfect_of_effective_abc_and_locks_v3`** (`EffectiveABCConjectureStmt K`, `hB_A : K (2 / 11) ^ 12 ≤ (B : ℝ)`, `hBelow : GoalNoOddPerfectBelowStmt B` → `OddPerfectTarget`) ;
2. **`no_odd_perfect_of_effective_abc_threshold_and_locks_v3`** (`hLockA_thresh : K (2 / 11) ≤ 28561 ∨ (OchemRaoLowerBoundStmt ∧ K (2 / 11) ≤ (10 : ℝ) ^ 125) ∨ K (2 / 11) ^ 12 ≤ (19538715893697 : ℝ)`, `hBelow : GoalNoOddPerfectBelowStmt B` → `OddPerfectTarget`) ;
3. **`no_odd_perfect_of_nterm_abc_and_locks_v3`** (`NTermABCConjectureStmt K`, `K 3` + optionnellement `K 4 (1 / 22) ^ 96 ≤ (B : ℝ)` pour Lock A, `hBelow : GoalNoOddPerfectBelowStmt B` → `OddPerfectTarget`) ;
4. **`odd_perfect_bounded_and_finite_of_baker_abc_and_locks_v3`** (`BakerExplicitABCStmt`, `a, b, hb_pos, hab, R, S` + 7 verrous v3 → `(∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n < B) ∧ {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite` — obtient `K := effectiveABCConstOfBaker C` via `baker_explicit_abc_imp_effective_abc.2 hBaker`, choisit explicitement `B₁, B_p, B₂, M₀, B₀, B` par `exists_nat_gt`, et conclut en 20 lignes via `close_locks_bc_v3_bound` + `dris_narrow_band_effective_abc_tight_bound`).

---

### Bloc 3 — Finitude globale unifiée v3 & Filtre anti-*spoof* + témoins `IMP-13` (`~260` lignes, `2` théorèmes publics) `[ESQUISSE COMPLÈTE]` + `[BENCHMARK LEAN OK]`

1. **`global_captured_odd_perfect_finite_v3_of_abc`** (~145 l., factorisé par `let Captured : Set ℕ := ...`) :
   - Union exacte de `Captured_v2` + la nouvelle branche T4 (`17 ≤ P.α ∧ 3 ∣ (P.α + 1)/2 ∧ (s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S)`) + les 3 nouvelles strates T3 (`ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` ; `ω(d) = 2 ∧ q₀ = q₁ ∧ q₁ ≤ Q₁` ; `ω(d) = 2 ∧ ∀ q ∈ d.primeFactors, q ≤ Q`).
   - Prouvée sous les **4 variantes de *abc*** (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`) via `global_captured_odd_perfect_finite_v2_of_abc`, `alpha_mod_six_eq_five_individual_factors_captured_finite_of_abc` et `omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc`.
2. **`descartesSpoof_assembly_status_v3_filter`** (~95 l., **compilé intégralement en Sonde 3, `4.92 s`**, 100 % symbolique `IMP-02`/`IMP-04`/`IMP-13`) :
   - Recolle `descartesSpoof_assembly_status_v2_filter`, `descartesSpoof_lock_c_strata_tight_filter`, `descartesSpoof_and_boundary_lock_b_tight_filter` et `descartesSpoof_radical_regime_tight_filter`, enrichi des seuils T1b/T2 (`N < 10 ^ 17`, `3003 < 984555`, `57057 < 984555`, `819 < 115831 < 1136867 < 1969111`, `bigOmega N < 15`, `F` viole `39/62`, `19/30`, `5/8`, `968877`, et les 5 témoins frontières `p = 5, 17, 41, 89, 313`).

---

## 4. Batterie de vérifications & benchmarks Lean `v4.37.0`

| Vérification | Commande / Scope | Résultat & Temps | Statut |
| :--- | :--- | :--- | :--- |
| **Script arithmétique exact** | `PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_09_trackB_t7_verify.py` (`560` l., `int`/`Fraction`/`sympy`, `0 float`) | `exit 0` — Hiérarchie radicale, Mersenne `k ≥ 7`, 5 pièges réfutés, exposants T3 (`M₀^23`) & T4 (`hB_S`), `descartesSpoof` & `p = 5, 17, 41, 89, 313` | **`[VÉRIFIÉ NUMÉRIQUEMENT]`** |
| **Sonde Lean 1** | `lake env lean --stdin -DwarningAsError=true` — 4 imports cibles + 37 symboles publics | `exit 0`, **`real 3.70s`** (`user 0.97s`), `0` collision, `0` warning | **`[BENCHMARK LEAN OK]`** |
| **Sonde Lean 2** | `lake env lean --stdin -DwarningAsError=true` — Preuve complète 0 `sorry` de `omega_two_cofactor_one_ge_three_explicit_bound` sur l'API publique seule | `exit 0`, **`real 5.42s`** (`user 2.97s`), `0` warning | **`[BENCHMARK LEAN OK]`** |
| **Sonde Lean 3** | `lake env lean --stdin -DwarningAsError=true` — `descartesSpoof_assembly_status_v3_filter` complet | `exit 0`, **`real 4.92s`** (`user 2.19s`), `0` warning, `0` `IMP-04` | **`[BENCHMARK LEAN OK]`** |
| **Sonde Lean 4** | `lake env lean --stdin -DwarningAsError=true` — `alpha_one_index_ge_115831`, `kuhnel_t2_upgrade_bridge_v3` complet (`15, 19, 1969111, 1405, 1974025, 993, 1053`), `no_odd_perfect_alpha_one_of_effective_abc_below_parametric`, et instanciation directe `P.α = 5` `sA := s₂` sur T1/T2 | `exit 0`, **`real 4.74s`** (`user 2.39s`), `0` warning | **`[BENCHMARK LEAN OK]`** |

---

## 5. Feuille de route d'exécution pour Track A (prête à formaliser)

1. **Formaliser `strategy/Strategy/Proofs/AssemblyStatusV3.lean` en 4 tranches incrémentales** (`Bloc 0` → `Bloc 1` → `Bloc 2` → `Bloc 3`, ~260–390 l. par tranche), en validant chaque tranche avec `lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatusV3.lean` (~5–10 s/tranche).
2. **Exporter** `public import Strategy.Proofs.AssemblyStatusV3` dans `strategy/Strategy/Proofs.lean`, puis exécuter l'audit complet `proof-auditor` (`lake build`, `grep` primitives interdites, `#print axioms` = `[propext, Classical.choice, Quot.sound]` sur les 11 théorèmes publics, `0 instance`).
3. **Décharge post-T1b & T2 (3 lignes)** : dès que `OmegaSixComplete.lean` (`kuhnel_omega_ge_six`) et `OmegaSixLowerBoundTight.lean` (`m_ge_984555_of_omega_ge_six`, `no_odd_perfect_below_10_pow_17`) seront compilés, instancier directement `kuhnel_t2_upgrade_bridge_v3` et `no_odd_perfect_alpha_one_of_effective_abc_below_parametric K hABC (10 ^ 17) no_odd_perfect_below_10_pow_17` sans réécrire un seul théorème de `AssemblyStatusV3.lean`.
