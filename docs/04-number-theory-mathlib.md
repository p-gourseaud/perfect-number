# 04 — Théorie des nombres dans Mathlib `v4.37.0`

Ce guide recense les définitions, théorèmes et motifs de preuve Mathlib les plus utiles pour la formalisation autour des nombres parfaits.

---

## 1. APIs Mathlib clés pour ce dépôt

### Nombres parfaits et diviseurs (`Mathlib.NumberTheory.Divisors`)
- `Nat.Perfect n` : `∑ i ∈ n.properDivisors, i = n ∧ 0 < n`.
- `Nat.perfect_iff_sum_properDivisors (h : 0 < n)` : `Nat.Perfect n ↔ ∑ i ∈ n.properDivisors, i = n`.
- `Nat.perfect_iff_sum_divisors_eq_two_mul (h : 0 < n)` : `Nat.Perfect n ↔ ∑ i ∈ n.divisors, i = 2 * n`.
- `Nat.sum_divisors_eq_sum_properDivisors_add_self` : relie `divisors` et `properDivisors`.
- `Nat.sum_properDivisors_eq_one_iff_prime` : caractérisation des nombres premiers.

### Fonction somme des diviseurs `σ` (`Mathlib.NumberTheory.ArithmeticFunction.Misc`)
- Ouvrir `open ArithmeticFunction` et `open scoped sigma` pour utiliser la notation `σ 1 n`.
- `sigma_one_apply` : `σ 1 n = ∑ d ∈ n.divisors, d`.
- `isMultiplicative_sigma` : multiplicativité de `σ k`.
- `isMultiplicative_sigma.map_mul_of_coprime` : si `Nat.Coprime a b`, alors `σ 1 (a * b) = σ 1 a * σ 1 b`.

### Nombres de Mersenne (`Mathlib.NumberTheory.LucasLehmer`)
- `mersenne p` : défini comme `2 ^ p - 1`.
- `strictMono_mersenne`, `mersenne_lt_mersenne`, `mersenne_pos`, `mersenne_odd`.
- `succ_mersenne k : mersenne k + 1 = 2 ^ k`.
- `Nat.Prime.of_mersenne` : si `mersenne p` est premier, alors `p` est premier.
- Test de Lucas–Lehmer déjà formalisé dans le même module.

### Factorisation, multiplicité et congruences
- `Nat.factorization` (`Mathlib.Data.Nat.Factorization.Basic`) : décomposition en facteurs premiers (Finsupp `ℕ →₀ ℕ`).
- `multiplicity` et `pow_multiplicity_dvd` : extraction de la valuation `p`-adique (utilisé dans `Basic.lean` pour `2 ^ k * m`).
- `padicValNat` (`Mathlib.NumberTheory.Padics.PadicVal.Basic`) : valuation `p`-adique sur `ℕ`.
- `ZMod n` (`Mathlib.Data.ZMod.Basic`) : arithmétique modulaire (utile pour les congruences de type `n ≡ 1 [MOD 4]` ou Touchard).

---

## 2. Motifs de preuve utiles pour les deux volets

### Volet 1 : Nombres parfaits impairs (`PerfectNumber/OddPerfect.lean`)
Bien que `no_odd_perfect` soit un problème ouvert, de nombreux **résultats partiels classiques** sont formalisables sans `sorry` comme jalons intermédiaires :
- **Absence de nombre premier parfait** : déjà dans `Mathlib.NumberTheory.FactorisationProperties` (`Nat.Prime.not_perfect`).
- **Impossibilité d'une puissance d'un seul premier** : aucun `p ^ k` n'est parfait (par comparaison géométrique de `σ 1 (p ^ k)` et `2 * p ^ k`).
- **Théorème d'Euler sur les nombres parfaits impairs** : tout nombre parfait impair s'écrit $n = p^\alpha m^2$ avec $p$ premier, $p \nmid m$, $p \equiv \alpha \equiv 1 \pmod 4$.
  - *Stratégie Lean* : utiliser `Nat.factorization`, la multiplicativité de `σ 1` sur le produit `∏ p ∈ n.primeFactors, σ 1 (p ^ (n.factorization p))`, puis analyser la valuation 2-adique de `σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i` modulo 2 et modulo 4.
- **Nombre minimal de facteurs premiers distincts** (ex. au moins 3, puis 4, etc.).

### Volet 2 : Nombres parfaits pairs (`PerfectNumber/EvenPerfect.lean`)
- L'équivalence `infinite_even_perfect_iff_infinite_mersenne_primes` ramène déjà la conjecture à l'infinité des nombres premiers de Mersenne.
- Jalons formalisables sans `sorry` :
  - Propriétés des nombres parfaits pairs : tout nombre parfait pair est un nombre triangulaire $T_{2^p - 1}$, se termine par `6` ou `8` en base 10 (`n % 10 = 6 ∨ n % 10 = 8`), et est congru à `1` modulo `9` pour $n > 6$.
  - Certificats concrets supplémentaires (`496`, `8128`, etc.) via `perfect_two_pow_mul_mersenne_of_prime` et `norm_num` / Lucas–Lehmer.

---

## 3. Dépréciations notables en Mathlib `v4.37.0`

- Utiliser `Set.mem_ofPred_eq` au lieu de `Set.mem_setOf_eq` (déprécié).
- Les noms de lemmes dans `Mathlib` évoluent régulièrement : toujours vérifier la signature réelle dans `.lake/packages/mathlib/Mathlib/` avant d'écrire une longue preuve.
