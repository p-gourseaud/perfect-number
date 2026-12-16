# 02 — Style de code Lean 4 et conventions Mathlib

Un code Lean propre se lit comme un article mathématique structuré et facilite autant la maintenance humaine que le travail incrémental des agents.

---

## 1. Conventions de nommage (style Mathlib)

- **Théorèmes et lemmes** : `snake_case` décrivant l'énoncé :
  - Équivalence : `<lhs>_iff_<rhs>` (ex. `infinite_even_perfect_iff_infinite_mersenne_primes`).
  - Implication : `<conclusion>_of_<hypothese>` (ex. `perfect_two_pow_mul_mersenne_of_prime`) ou `<hypothese>_imp_<conclusion>`.
  - Négation : `not_<prop>` ou `no_<objet>` (ex. `no_odd_perfect`).
- **Définitions de types / structures** : `UpperCamelCase`.
- **Fonctions et valeurs** : `lowerCamelCase` (ex. `evenPerfectOfExponent`).
- **Espace de noms** : regrouper toutes les déclarations du dépôt dans `namespace PerfectNumber ... end PerfectNumber` pour éviter toute collision avec `Nat.*` ou `Mathlib`.

---

## 2. Documentation intégrée

- **En-tête de module** (`/-! ... -/`) : obligatoire au début de chaque fichier pour résumer son rôle et les principaux résultats.
- **Docstring de déclaration** (`/-- ... -/`) : obligatoire sur chaque définition et théorème public. Formuler clairement le sens mathématique (et préciser explicitement `(problème ouvert)` sur les conjectures non prouvées).

```lean
/-- Tout nombre parfait pair est de la forme `2 ^ k * (2 ^ (k + 1) - 1)` avec `2 ^ (k + 1) - 1` premier. -/
theorem eq_two_pow_mul_prime_mersenne_of_even_perfect ...
```

---

## 3. Architecture et granularité des preuves

- **Découper en petits lemmes** : une preuve dépassant ~40–50 lignes gagnera presque toujours à être scindée en lemmes `private` ou publics clairement nommés.
- **Isoler les faits purement arithmétiques** : extraire les étapes réutilisables (parité, coprimalité, divisibilité, majorations) dans des lemmes autonomes.
- **Respecter la séparation des volets du dépôt** :
  - `PerfectNumber/Basic.lean` : définitions communes, exemples, théorème d'Euclide–Euler.
  - `PerfectNumber/OddPerfect.lean` : tout résultat concernant les nombres parfaits impairs (ex. forme d'Euler, bornes, conjecture `no_odd_perfect`).
  - `PerfectNumber/EvenPerfect.lean` : tout résultat concernant les nombres parfaits pairs et les nombres premiers de Mersenne.
  - Si un volet grossit, créer un sous-dossier dédié (`PerfectNumber/OddPerfect/...` ou `PerfectNumber/EvenPerfect/...`) et ré-exporter depuis le fichier parent.

---

## 4. Règles strictes d'intégrité

1. **Aucun `sorry` caché** : seuls les deux énoncés ouverts cibles (`no_odd_perfect` et `infinite_even_perfect`) peuvent contenir `sorry`. Tout lemme auxiliaire ou résultat partiel ajouté au dépôt doit être **entièrement prouvé**.
2. **Ne jamais affaiblir un énoncé cible** : ne pas modifier les signatures de `no_odd_perfect` ni `infinite_even_perfect` pour contourner une difficulté.
3. **Aucun axiome non standard** : interdiction d'ajouter `axiom`, `admit`, ou `unsafe`. Éviter `native_decide` dans les preuves théoriques (il introduit `Lean.ofReduceBool`) ; préférer `decide` ou `norm_num`.
4. **Zéro avertissement** : ne laisser ni variable inutilisée (`_`), ni import déprécié, ni tactique interactive (`exact?`, `apply?`, `simp?`, `#check`) dans le code final.
