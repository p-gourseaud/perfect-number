# Track B — Sprint 03 (Cycle 29) : DAG complet pour **T3** (`LockCStrataTight.lean`)

- **Piste sélectionnée dans `state/backlog.md`** : **T3** (`Track B (Math+SymPy) → Track A`, priorité `P2`, statut `todo`) — *Verrou C (`α = 1`, strate `ω(d) = 2` & `g = 1`) — Obstructions renforcées* (`strategy/Strategy/Proofs/LockCStrataTight.lean`).
- **Scripts d'audit & falsification exacts (0 `float`)** :
  - `proofs_or_notes/scripts/sprint_03_trackB_t3_probe.py` (exploration sur `q₀ ≤ 5000`, `e₀ ≤ 20`, Pell `e₀ = 1`, `e₀ = 2`, *abc* / `NTermABC` `k = 4`, `descartesSpoof`, 1.83 s, exit 0) ;
  - `proofs_or_notes/scripts/sprint_03_trackB_t3_verify.py` (vérification de tous les lemmes candidats, exposants `sympy.Rational`, sondes `lake env lean --stdin`, 0.16 s + 5.25 s Lean, exit 0).
- **Statut global de livraison** : **`[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` + `[BENCHMARK LEAN OK]`** — DAG prêt à formaliser par **Track A** dès le prochain sprint (`~1 400–1 700` lignes Lean réparties en 4 blocs, 0 `sorry`, 0 `instance` [`IMP-06`]).

---

## 1. Gains stratégiques de **T3** par rapport à `LockCAlphaOneStrata.lean`

| Axe | État acquis (`LockCAlphaOneStrata.lean` `[PROUVÉ LEAN]`) | Gain apporté par **T3 (`LockCStrataTight.lean`)** | Statut |
| :--- | :--- | :--- | :--- |
| **Socle numérique `ω(d) = 2` & `g = 1`** | `38611 ≤ d`, `197 ≤ u`, `139 ≤ m₀`, `n < m₀^6` | **`115831 ≤ d`** (`P.s = 1 → 341 ≤ u ∧ 116281 ≤ d`), **`241 ≤ m₀`** (`e₀ = 1 → 2475 ≤ m₀`, `¬(3 ∣ n) → 1616615 ≤ m₀`, `¬(5 ∣ n) → 3003 ≤ m₀`), `3 * n < 2 * m₀^6` (`27 * n < 2 * m₀^6` si `P.s = 1`), `15 ≤ u * v`, `19538715893697 ≤ n`, `2ω+3 ≤ Ω`, Roberts | `[ESQUISSE COMPLÈTE]` |
| **Strate `ω(d) = 2` (`d = q₁^a₁ q₂^a₂`)** | `7 ≤ q₂`, `21 ≤ q₁ * q₂`, `4` parités `P.s` | **`35 ≤ q₁ * q₂`** inconditionnel (`q₁ = 3 → 13 ≤ q₂ ∧ 39 ≤ q₁ * q₂` ; `q₁ = 5 → 31 ≤ q₂ ∧ 155 ≤ q₁ * q₂`) ; **`q₀ = q₁ → 7 ≤ q₁ ∧ 11 ≤ q₂ ∧ 77 ≤ q₁ * q₂ ∧ (∃ b, σ(q₂^(2e₂)) = q₁^b ∧ Odd b ∧ 3 ≤ b ≤ a₁)`** ; `q₁ < 7 → q₀ = q₂ ∧ ω(m₀) ≤ inDeg_m(q₂) ≤ a₂ ∧ 3 ≤ a₂` ; `ω(d) = 2 ∧ g = 1 → (e₀ = 1 → q₀ = q₂) ∧ (P.s = q₂ → q₀ = q₁ ∧ 2 ≤ e₀)` | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Régime `g = 1` (`e₀ = 1, 2` vs `3 ≤ e₀`)** | Congruences mod `4`, `3 ≤ e₀` avec `G` non éliminé (`K(1/12)^24`, `B = 24^24`) | **`q₀ % (2e₀+1) ≠ 1`** ; **`e₀ = 1 → q₀ % 3 ≠ 1 ∧ 15 * rad(m₀) ≤ m₀ ∧ (P.s = 1 → q₀ % 16 = 15)`** ; **`e₀ = 2 → q₀ % 5 ≠ 1 ∧ (q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1) ∧ (P.s = 1 → q₀ % 8 = 7)`** ; **`G = gcd(q₀-2, q₀^(2e₀+1)) = 1`** ⇒ `10e₀ - 30` (`4 ≤ e₀`), `46e₀ - 127` (`P.s ≤ q₀, 3 ≤ e₀`), `5^26 < K(1/4)^8` (`P.s = 1 ∧ q₀ % 4 = 1`), Baker **`B = 12^12`** (`4 ≤ e₀`) et **`B = 46656`** (`5 ≤ e₀`) | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |
| **Percée Finitude & Réduction anti-`IMP-12`** | Finitude exigeant `R, S, M, M₂` | **Finitude sans aucun `(R, S, M, M₂)` de `{α = 1 ∧ ω(d) = 2 ∧ g = 1 ∧ (3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}`** (`q₁^167 < K(1/24)^1656`, `rad(d) < M₀^23`) + finitude à **`q₀ = q₁ ∧ q₁ ≤ Q₁`** seul et **`q₂ ≤ Q`** seul + réduction anti-`IMP-12` strictement rétrécie | `[ESQUISSE COMPLÈTE]` + `[VÉRIFIÉ NUMÉRIQUEMENT]` |

---

## 2. Pistes réfutées ou pièges évités (`[RÉFUTÉ + CONTRE-EXEMPLE]`)

L'audit computationnel et algébrique (`sprint_03_trackB_t3_probe.py` + `sprint_03_trackB_t3_verify.py`) a permis d'écarter **4 fausses pistes** avant toute écriture Lean :

1. **Équivalence `(∃ k, 3^(2k+1) % q = 1) ↔ q % 12 ∈ {1, 11}` (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - Le sens `←` est **FAUX dès `q = 37`** (`37 % 12 = 1`, mais `ord_{37}(3) = 18` pair ⇒ `3^(2k+1) % 37 ≠ 1` pour tout `k`) ; **`106` contre-exemples** sur `5 ≤ q ≤ 5000` premier (tous avec `q % 12 = 1`).
   - Seule l'implication **`→`** (ou `q % 12 = 11 → ...`) est vraie ; pour `(q₁ = 3)`, le DAG utilise exclusivement l'exclusion élémentaire de `{7, 17, 19, 29, 31}` via `odd_pow_mod_ne_one_lct`.
2. **Fermeture de `e₀ = 1` ou `e₀ = 2` sous `g = 1` par `EffectiveABC` (`k = 3`) ou `NTermABC` (`k = 4`) (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - Dans `assumptions/Assumptions/ExternalConjectures.lean` (l. 93), `NTermABCConjectureStmt` utilise l'exposant de Browkin–Brzeziński **`2k - 5 + ε`**, soit **`3 + ε` pour `k = 4`** (et non `1 + ε`). Sur l'identité `q₀^(2e₀+1) + (q₀ - 2) + 2 s v^2 = 2 q₀ s v^2`, `rad^(3+ε) ~ q₀^(3e₀ + 6 + ...)` dépasse `q₀^(2e₀ + 1)` pour tout `e₀ ≥ 1`.
   - Pour `k = 3` (`EffectiveABC`), `4e₀ + 2 < (2e₀ + 6)(1 + ε)` à `e₀ = 1` (`6 < 8`) et `e₀ = 2` (`10 ≤ 10`), confirmé empiriquement sur `(q₀, e₀) = (3, 1)`..`(5000, 2)`. Ainsi `e₀ = 1` (`q₀ % 4 = 3`) et `e₀ = 2` (`¬ (P.s = 1 ∧ q₀ % 4 = 1)`) restent explicitement isolés dans les résidus de Thm 6.
   - De même, sous Baker `B = 46656` (`ε = 1/6`), `b'^6 < C₀ * R₀^8` donne `4e₀ - 18`, qui vérifie `2e₀ ≤ 4e₀ - 18` uniquement à partir de **`9 ≤ e₀`** (contre-exemple `e₀ = 5` : `2*5 = 10 > 2 = 4*5 - 18`) ; pour `5 ≤ e₀`, il faut soit `(q₀^(2e₀)) < C₀^5 * P.s^20`, soit `B = 12^12` (`4e₀ ≤ 10e₀ - 30`).
3. **Impossibilité élémentaire de `e₀ = 1` avec `P.s = 1` (`8 v^2 - (2 q₀ + 1)^2 = 7`) (`[RÉFUTÉ + CONTRE-EXEMPLE]`)** :
   - L'équation admet une orbite infinie impaire (`q = 15, 527, 17919, 608735, 20679087, ...`) sans obstruction modulaire universelle autre que `q₀ % 16 = 15` et `q₀ % 3 ≠ 1` (et `2475 ≤ m₀`).
4. **Application aveugle de `q₂^4 < K(1/6)^6 * q₁^7` sans `q₀ = q₁` (`[RÉFUTÉ]`)** :
   - Ne tient que lorsque `q₂ ∈ m₀.primeFactors` (donc `q₂ ∣ σ(q₂^(2e₂))` est faux et `rad(σ(q₂^(2e₂))) = q₁`), condition garantie exactement par `q₀ = q₁`.

---

## 3. Modules importés et conventions (`IMP-01` à `IMP-14`)

- **Fichier cible** : `strategy/Strategy/Proofs/LockCStrataTight.lean`, exporté par `public import Strategy.Proofs.LockCStrataTight` dans `strategy/Strategy/Proofs.lean`.
- **Imports exacts (vérifiés par `lake env lean --stdin`, exit `0`)** :
  ```lean
  module

  public import Mathlib.Data.Set.Finite.Basic
  public import Strategy.Proofs.LockCAlphaOneStrata
  public import Strategy.Proofs.EvenExponentsObstructions
  public import Strategy.Proofs.OmegaSixAndLowerBound
  import Mathlib.Algebra.Order.Archimedean.Real.Basic
  import Mathlib.Tactic.NormNum.Prime
  ```
- **Invariants Lean `v4.37.0`** :
  - Préfixer/suffixer tous les privés en **`_lct`** (`IMP-06`).
  - **Zéro `instance`** dans `LockCStrataTight.lean` (`IMP-06`).
  - **Symbolique pur (`IMP-04`)** : ne jamais évaluer numériquement `12 ^ 12`, `46656 ^ 46656` ou `10 ^ 1500` ; utiliser `let B : ℕ := ...` dans les expressions réelles.
  - **Anti-`IMP-12`** : unique borne explicite `B` (`hBelow : GoalNoOddPerfectBelowStmt B`), jamais `∀ B, GoalNoOddPerfectBelowStmt B` ni `∃ B, GoalNoOddPerfectBelowStmt B → ...`.

---

## 4. DAG atomique complet (`4` blocs, `~1 450–1 700` lignes Lean)

### Bloc 0 — Socle privé (`_lct`, ~280 l.) `[ESQUISSE COMPLÈTE]`
1. Positivité & parité (`m_pos_lct`, `index_pos_lct`, `odd_of_dvd_odd_lct`, `index_odd_lct`, `m_odd_lct`, `u_odd_lct`, `v_odd_lct`, `s_odd_lct`) et `exists_effective_abc_of_abc_lct`.
2. `phi5_not_square_lct` (`5 ≤ r → ¬ ∃ y, r^4 + r^3 + r^2 + r + 1 = y^2`, encadrement `(2r^2 + r)^2 < 4 * Φ₅(r) < (2r^2 + r + 1)^2` par `nlinarith`) et `phi5_not_three_dvd_lct` (`r ≠ 3 → r.Prime → ¬ (3 ∣ r^4 + r^3 + r^2 + r + 1)` par `r % 3`).
3. `odd_pow_mod_ne_one_lct` : pour `(3, q)` avec `q ∈ {7, 17, 19, 29, 31}` et `(5, q)` avec `q ∈ {7, 13, 17, 23, 29}`, `∀ k : ℕ, a ^ (2 * k + 1) % q ≠ 1` (récurrence sur `k % (ord/2)` via `decide` sur les tables finies `[BENCHMARK LEAN OK]`).
4. `sigma_five_even_not_pow_eleven_or_nineteen_lct` :
   - `σ 1 (5 ^ (2 * e)) = 11 ^ c → False` : via `orderOf (5 : ZMod 11) = 5 ∣ 2 * e + 1`, donc `σ(5^4) = 11 * 71 ∣ σ(5^(2e))`, donc `71 ∣ 11 ^ c` (`False`).
   - `σ 1 (5 ^ (2 * e)) = 19 ^ c → False` : via `orderOf (5 : ZMod 19) = 9 ∣ 2 * e + 1`, donc `σ(5^8) = 19 * 31 * 829 ∣ σ(5^(2e))`, donc `31 ∣ 19 ^ c` (`False`).
5. `sigma_prime_pow_not_prime_of_mod_dvd_lct` : `q₀.Prime → 3 ≤ q₀ → 1 ≤ e₀ → (2 * e₀ + 1).Prime → (σ 1 (q₀ ^ (2 * e₀))).Prime → q₀ % (2 * e₀ + 1) ≠ 1` (via `σ(q₀^(2e₀)) % ℓ = (2 * e₀ + 1) % ℓ = 0` et `2 * e₀ + 1 < q₀ ^ (2 * e₀) < σ(...)`).
6. `sigma_prime_pow_four_and_two_mod_lct` : congruences mod `4, 8, 16` sur `σ(q₀^2)` (`q₀ % 4 = 3 ∧ σ(q₀^2) % 16 = 1 → q₀ % 16 = 15`) et `σ(q₀^4)` (`q₀ % 4 = 1 → σ(q₀^4) % 8 = 5`, `q₀ % 8 = 3 → σ(q₀^4) % 16 = 9`, `q₀ % 5 = 1 → 5 ∣ σ(q₀^4)`).

### Bloc 1 — Obstructions inconditionnelles sur `α = 1 ∧ ω(d) = 2` (`100 % ℕ`, ~420 l.) `[ESQUISSE COMPLÈTE]`

- **`theorem alpha_one_omega_index_eq_two_tight`** :
  ```lean
  theorem alpha_one_omega_index_eq_two_tight
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
      (hα1 : P.α = 1) (hω2 : omega P.index = 2) :
      (P.p < P.m ∧ 2 * P.v ≤ P.u ∧ 2 * P.m ≤ P.index ∧
        115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧
        15 ≤ P.u * P.v ∧ (P.v = 1 → 15 ≤ P.u) ∧
        19538715893697 ≤ n ∧ 2 * omega n + 3 ≤ bigOmega n ∧ 13 ≤ bigOmega n ∧
        (n % 12 = 1 ∨ n % 324 = 81 ∨ n % 468 = 117) ∧
        (P.s = 1 → 341 ≤ P.u ∧ 116281 ≤ P.index)) ∧
      ∃ q₁ q₂ : ℕ,
        P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧ 35 ≤ q₁ * q₂ ∧
        ∃ q₀ ∈ P.m.primeFactors,
          let m₀ := nonGeneratorPart P q₀
          let a₁ := P.index.factorization q₁
          let a₂ := P.index.factorization q₂
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          (q₀ = q₁ →
            7 ≤ q₁ ∧ 11 ≤ q₂ ∧ 77 ≤ q₁ * q₂ ∧
            (∃ b : ℕ, σ 1 (q₂ ^ (2 * P.m.factorization q₂)) = q₁ ^ b ∧
              Odd b ∧ 3 ≤ b ∧ b ≤ a₁) ∧
            (q₁ % 4 = 1 ∨ q₂ % 4 = 1)) ∧
          (q₁ < 7 →
            q₀ = q₂ ∧ omega m₀ ≤ primeFactorInDegreeFromM P q₂ ∧
            primeFactorInDegreeFromM P q₂ ≤ a₂ ∧ 3 ≤ a₂ ∧
            ((P.s = 1 ∨ P.s = q₁) → 4 ≤ a₂)) ∧
          (q₁ = 3 →
            q₂ ≠ 7 ∧ q₂ ≠ 11 ∧ q₂ ≠ 17 ∧ q₂ ≠ 19 ∧ q₂ ≠ 29 ∧ q₂ ≠ 31 ∧
            13 ≤ q₂ ∧ 39 ≤ q₁ * q₂) ∧
          (q₁ = 5 → 31 ≤ q₂ ∧ 155 ≤ q₁ * q₂) ∧
          ((P.s = q₁ → (P.p % 8 = 1 ↔ q₁ % 4 = 1) ∧ (q₁ = 3 → P.p % 24 = 5)) ∧
            (P.s = q₂ → (P.p % 8 = 1 ↔ q₂ % 4 = 1)) ∧
            (P.s = q₁ * q₂ → (P.p % 8 = 1 ↔ q₁ % 4 = q₂ % 4)))
  ```
  *(Méthode : `m_ge_57915` + `2 * P.m ≤ P.index` + `Odd P.index` donne `115831 ≤ P.index` ; `fifteen_mul_radical_m_le` + `m_div_radical_dvd_uv_and_lower_bounds` donne `15 ≤ P.u * P.v` ; `q₁ = 3, q₂ = 11` fermé par Zsigmondy sur un `r ∈ m₀ \ {3}` forçant `Φ₅(r) = 11^k` (`Even k`), contredisant `phi5_not_square_lct` ; `{7, 17, 19, 29, 31}` et `{7, 11, 13, 17, 19, 23, 29}` fermés par `odd_pow_mod_ne_one_lct` et `sigma_five_even_not_pow_eleven_or_nineteen_lct`.)*

- **`theorem alpha_one_omega_two_cofactor_one_structure`** :
  ```lean
  theorem alpha_one_omega_two_cofactor_one_structure
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
      (hα1 : P.α = 1) (hω2 : omega P.index = 2)
      (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
      (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
      (hg1 : eulerGeneratorCofactor P q₀ = 1) :
      ∃ q₁ q₂ : ℕ,
        P.index.primeFactors = {q₁, q₂} ∧ q₁ < q₂ ∧
        (P.s = 1 ∨ (P.s = q₁ ∧ q₀ = q₂) ∨ (P.s = q₂ ∧ q₀ = q₁)) ∧
        let q_other := if q₀ = q₁ then q₂ else q₁
        let m₀ := nonGeneratorPart P q₀
        let e₀ := P.m.factorization q₀
        q_other ∈ m₀.primeFactors ∧
        (∃ b : ℕ, σ 1 (q_other ^ (2 * m₀.factorization q_other)) = q₀ ^ b ∧
          1 ≤ b ∧ b ≤ 2 * e₀) ∧
        (q₀ = q₁ →
          2 ≤ e₀ ∧
          (∃ b : ℕ, σ 1 (q₂ ^ (2 * m₀.factorization q₂)) = q₁ ^ b ∧
            Odd b ∧ 3 ≤ b ∧ b ≤ 2 * e₀) ∧
          q₂ ^ (2 * m₀.factorization q₂) < q₁ ^ (2 * e₀)) ∧
        (e₀ = 1 → q₀ = q₂) ∧
        (P.s = q₂ → q₀ = q₁ ∧ 2 ≤ e₀ ∧ q₂ * P.v ^ 2 < q₁ ^ (2 * e₀))
  ```

### Bloc 2 — Régime charnière `g = 1` général (`100 % ℕ` + *abc* / Baker / NTerm, ~400 l.) `[ESQUISSE COMPLÈTE]`

- **`theorem alpha_one_cofactor_one_tight_structure`** (`100 % ℕ`) :
  ```lean
  theorem alpha_one_cofactor_one_tight_structure
      (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
      (hα1 : P.α = 1) (hp_lt : P.p < P.m) (q₀ : ℕ) (hq₀ : q₀ ∈ P.m.primeFactors)
      (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
      (hg1 : eulerGeneratorCofactor P q₀ = 1) :
      let e₀ := P.m.factorization q₀
      let m₀ := nonGeneratorPart P q₀
      (115831 ≤ P.index ∧ 115831 * P.p < 2 * P.m ^ 2 ∧ 241 ≤ m₀ ∧
        19538715893697 ≤ n ∧ 13 ≤ P.p) ∧
      (3 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 ∧ 2 * P.p < 3 * q₀ ^ (2 * e₀) ∧
        3 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 ∧ 3 * n < 2 * m₀ ^ 6) ∧
      (P.s = 1 →
        341 ≤ P.u ∧ 116281 ≤ P.index ∧ 9 * q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 ∧
        27 * P.p * q₀ ^ (2 * e₀) < 2 * m₀ ^ 4 ∧ 27 * n < 2 * m₀ ^ 6) ∧
      q₀ % (2 * e₀ + 1) ≠ 1 ∧
      (e₀ = 1 →
        q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1 ∧ 15 * radical m₀ ≤ m₀ ∧ 2475 ≤ m₀ ∧
        (P.s = 1 → q₀ % 16 = 15)) ∧
      (e₀ = 2 →
        q₀ % 5 ≠ 1 ∧ (q₀ % 4 = 1 → P.s % 4 = 3 ∧ P.s ≠ 1) ∧
        (P.s = 1 → q₀ % 8 = 7)) ∧
      ((¬ (3 ∣ n) → 6 ≤ omega m₀ ∧ 1616615 ≤ m₀) ∧
        (¬ (5 ∣ n) → 4 ≤ omega m₀ ∧ 3003 ≤ m₀)) ∧
      (OchemRaoLowerBoundStmt → P.s = 1 → 27 * 10 ^ 1500 < 2 * m₀ ^ 6)
  ```

- **`theorem alpha_one_cofactor_one_tight_abc_and_baker_bounds`** :
  Sous les hypothèses du Thm 3 :
  1. Pour tout `EffectiveABCConjectureStmt K` (avec `G = Nat.gcd (q₀ - 2) (q₀ ^ (2 * e₀ + 1)) = 1`) :
     - `4 ≤ e₀ → (q₀ : ℝ) ^ (10 * e₀ - 30) < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7` (et `5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < K (1 / 6) ^ 12 * (P.s : ℝ) ^ 7`) ;
     - `P.s ≤ q₀ → 3 ≤ e₀ → (q₀ : ℝ) ^ (46 * e₀ - 127) < K (1 / 24) ^ 48 ∧ (q₀ : ℝ) ^ 11 < K (1 / 24) ^ 48 ∧ ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < K (1 / 24) ^ 48` ;
     - `P.s = 1 → q₀ % 4 = 1 → (q₀ : ℝ) ^ (6 * e₀ - 22) < K (1 / 4) ^ 8 ∧ (5 : ℝ) ^ 26 < K (1 / 4) ^ 8`.
  2. Sous `BakerExplicitABCStmt` (avec `G = 1`, sans facteur `24 ^ 24`, en posant `C₁ = C ^ 12 * (B₁ : ℝ) ^ B₁` pour `B₁ := 12 ^ 12` et `C₀ = C ^ 6 * (B₀ : ℝ) ^ B₀` pour `B₀ := 46656`, avec `∃ C > 0` témoin de `BakerExplicitABCStmt`) :
     - `4 ≤ e₀ → (q₀ : ℝ) ^ (10 * e₀ - 30) < C₁ * (P.s : ℝ) ^ 7 ∧ (5 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) ^ 2 < C₁ * (P.s : ℝ) ^ 7)` ;
     - `5 ≤ e₀ → (q₀ : ℝ) ^ (4 * e₀ - 18) < C₀ * (P.s : ℝ) ^ 4 ∧ ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ ^ 5 * (P.s : ℝ) ^ 20 ∧ (9 ≤ e₀ → ((q₀ ^ (2 * e₀) : ℕ) : ℝ) < C₀ * (P.s : ℝ) ^ 4)`.
  3. Mêmes bornes qu'en (1) sous `NTermABCConjectureStmt K` (via `K 3`).

### Bloc 3 — Finitude sans `(R, S, M, M₂)`, Réduction anti-`IMP-12` & Anti-*spoof* (~380 l.) `[ESQUISSE COMPLÈTE]`

- **`private theorem omega_two_cofactor_one_ge_three_explicit_bound_lct`** :
  Pour `EffectiveABCConjectureStmt K` et `M₀ B₀ B : ℕ` avec `2 ≤ M₀`, `K (1 / 24) < (M₀ : ℝ)`, `1 ≤ B₀`, `K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ)`, `(B₀ ^ B₀) ^ 6 ≤ B` :
  tout `n` parfait impair vérifiant `P.α = 1`, `omega P.index = 2`, `q₀ ∈ P.m.primeFactors`, `P.p ∣ σ(q₀^(2e₀))`, `g = 1`, et `(3 ≤ e₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))` vérifie **`radical P.index < M₀ ^ 23`** et **`n < B`**.
  *(Preuve : `q₀ = q₂` ⇒ `P.s ≤ q₀` ⇒ `q₀ < M₀^5` ⇒ `rad(d) < M₀^10` ; `q₀ = q₁ ∧ P.s = 1` ⇒ `q₁ < M₀^5` et `per_component_abc_bound` à `ε = 1/24` (`q₂ ∈ m₀.primeFactors`, `rad(σ(q₂^(2e₂))) = q₁`) ⇒ `q₂^22 < K(1/24)^24 * q₁^25 < M₀^149` ⇒ `q₂ < M₀^7` ⇒ `rad(d) < M₀^12` ; `q₀ = q₁ ∧ P.s = q₂` ⇒ couplage `q₁^(46e₀ - 102) < K(1/24)^48 * q₂^25` et `q₂^22 < K(1/24)^24 * q₁^25` ⇒ `q₁^167 < K(1/24)^1656` ⇒ `q₁ < M₀^10`, `q₂ < M₀^13`, `rad(d) < M₀^23` ; puis `m₀ ≤ B₀^B₀` et `n < m₀^6 ≤ B`.)*

- **`theorem omega_two_cofactor_one_ge_three_and_one_prime_finite_of_abc`** :
  Sous chacune des 4 variantes (`EffectiveABC`, `ABC`, `NTermABC`, `BakerExplicitABC`), finitude simultanée de :
  1. `{n | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ eulerGeneratorCofactor P q₀ = 1 ∧ (3 ≤ P.m.factorization q₀ ∨ (P.s = 1 ∧ q₀ % 4 = 1))}.Finite` *(aucun paramètre `R, S, M, M₂`)* ;
  2. `{n | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧ omega P.index = 2 ∧ ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ (∀ q₁ q₂ : ℕ, P.index.primeFactors = {q₁, q₂} → q₁ < q₂ → q₀ = q₁ ∧ q₁ ≤ Q₁)}.Finite` *(borne sur `q₁ ≤ Q₁` seul)* ;
  3. `{n | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n, P.α = 1 ∧ omega P.index = 2 ∧ ∀ q ∈ P.index.primeFactors, q ≤ Q}.Finite` *(borne sur `q₂ ≤ Q` seul)*.

- **`theorem no_odd_perfect_of_effective_abc_and_tight_lock_c_strata`** *(strict anti-`IMP-12`)* :
  Prend les paramètres `(K, hABC, a, b, hb_pos, hab, R, S, B₁, B_p, B₂, M₀, B₀, B)` (avec `M₀, B₀` indépendants de `R, B₁`, `2 ≤ M₀`, `K (1 / 24) < (M₀ : ℝ)`, `1 ≤ B₀`, `K (1 / 6) ^ 6 * ((M₀ ^ 23 : ℕ) : ℝ) ^ 7 < (B₀ : ℝ)`, `(B₀ ^ B₀) ^ 6 ≤ B` et l'unique borne `hBelow : GoalNoOddPerfectBelowStmt B`), délègue à `no_odd_perfect_of_effective_abc_and_alpha_one_strata` et ne laisse dans `hResC_omega2` que :
  `1 < g ∨ (g = 1 ∧ ((e₀ = 1 ∧ q₀ % 4 = 3 ∧ q₀ % 3 ≠ 1) ∨ (e₀ = 2 ∧ q₀ % 5 ≠ 1 ∧ ¬ (P.s = 1 ∧ q₀ % 4 = 1))))`.

- **`theorem descartesSpoof_lock_c_strata_tight_filter`** (`100 %` symbolique `IMP-04`) :
  Certifie `N = 198585576189`, `819 < 115831`, `3003 < 57915`, `¬ (15 * rad 3003 ≤ 3003)`, `ω(819) = 3 ≠ 2`, `¬ Nat.Prime 22021`, absence de `q₀`, plus les témoins symboliques `3^3 % 7 ≠ 1`, `5^3 % 7 ≠ 1`, `σ(5^4) = 11 * 71`, `Φ₅(5) = 11 * 71`, `σ(7^2) = 57`, `σ(11^4) = 5 * 3221`, `σ(11^4) % 16 = 9`, `σ(3^4) = 11^2`.

---

## 5. Résultats des vérifications & sondes Lean (`[VÉRIFIÉ NUMÉRIQUEMENT]` / `[BENCHMARK LEAN OK]`)

1. **Batterie Python/SymPy (`sprint_03_trackB_t3_verify.py`, 0.16 s, arithmétique exacte)** :
   - Toutes les tables de non-résidus `(3, {7, 17, 19, 29, 31})` et `(5, {7, 13, 17, 23, 29})` confirmées par parité de `ord_q(a)`.
   - `(3, 11)` confirmé pour tout premier `5 ≤ r ≤ 5000, r ≠ 11` (`3 ∤ Φ₅(r)`, `Φ₅(r) ≠ 11^k`, encadrement strict) ; `11 ∣ σ(5^(2k)) ⇒ 71 ∣ σ(5^(2k))` et `19 ∣ σ(5^(2k)) ⇒ 31 * 829 ∣ σ(5^(2k))` sur `1 ≤ k ≤ 500`.
   - Congruences `g = 1` (`e₀ = 1, 2` et `q₀ % (2e₀+1) ≠ 1`) et identités numériques (`2475`, `3003`, `1616615`, `115831`, `341^2 = 116281`, `2 * 241^2 = 116162`) validées à `0` contre-exemple.
   - Tous les exposants *abc* et Baker (`10e₀ - 30`, `46e₀ - 127`, `6e₀ - 22`, `167`, `1656`, `23`, `12^12`, `46656`) vérifiés exactement en `sympy.Rational`.
2. **Sondes Lean `lake env lean --stdin` (`[BENCHMARK LEAN OK]`, `5.25 s` wall / `1.61 s` user, exit `0`)** :
   - Imports exacts + `#check` des `17` théorèmes de dépendance résolus sans erreur ni avertissement.
   - Les `10` tables de non-résidus `decide` + calculs symboliques de Thm 7 compilent sans `maxRecDepth` ni avertissement.
