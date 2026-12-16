# AGENTS.md — Guide agent pour `perfect-number`

Ce dépôt formalise en **Lean `v4.37.0`** + **Mathlib `v4.37.0`** les résultats et conjectures autour du **théorème des nombres parfaits**.

## 1. Mission et architecture du projet

Les deux grands problèmes ouverts sont **strictement séparés** :
- `PerfectNumber/Basic.lean` : socle commun (`Nat.Perfect`, exemples `6` et `28`, théorème d'Euclide–Euler `PerfectNumber.euclid_euler`).
- `PerfectNumber/OddPerfect.lean` : **inexistence des nombres parfaits impairs** (`PerfectNumber.no_odd_perfect`, `PerfectNumber.perfect_imp_even`, et résultats partiels associés).
- `PerfectNumber/EvenPerfect.lean` : **infinité des nombres parfaits pairs** (`PerfectNumber.infinite_even_perfect`, équivalence `infinite_even_perfect_iff_infinite_mersenne_primes`, et résultats associés).
- `PerfectNumber.lean` : point d'entrée ré-exportant les trois modules.
- `assumptions/` (bibliothèque Lake `Assumptions`) : traductions Lean 4 des énoncés majeurs de `./litterature/` sous forme de propositions (`...Stmt`) et typeclasses (`class Assume... : Prop`), sans `axiom` global ni `sorry`. Toute preuve consommant une hypothèse la déclare explicitement (`[Assume...]`) et la décharge par `instance` dès qu'elle est prouvée.
- `strategy/` (bibliothèque Lake `Strategy`) : plan d'attaque de `OddPerfect` décomposé en 4 axes de théorèmes intermédiaires (`Goal...Stmt` / `class Goal... : Prop`) et réductions logiques prouvées sans `sorry` ([strategy/README.md](strategy/README.md)).

## 2. Invariants non négociables

1. **Système `module` de Lean `v4.37.0`** : tout fichier `.lean` commence par `module`, déclare ses `public import` / `import` spécifiques (jamais `import Mathlib`), et encadre les déclarations exportées par `public section`.
2. **Intégrité mathématique** :
   - Ne jamais modifier ni affaiblir les signatures de `no_odd_perfect` ou `infinite_even_perfect`.
   - Ne jamais introduire `axiom`, `admit`, `unsafe`, ni `native_decide` dans les preuves théoriques.
   - Seules les deux conjectures ouvertes (`no_odd_perfect`, `infinite_even_perfect`) peuvent contenir `sorry`. Tout nouveau lemme ou résultat partiel doit être **entièrement prouvé** (vérifier `#print axioms`).
3. **Zéro avertissement** : aucune dépréciation, aucune variable inutilisée, aucune tactique interactive (`exact?`, `apply?`, `simp?`, `#check`) dans les fichiers committés.
4. **Build obligatoire** : exécuter `lake build` (et `lake build PerfectNumber.<Module>` pendant l'itération) avant de conclure toute tâche Lean.
5. **Git** : respecter **Conventional Commits** (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`) et ne jamais suivre `.lake/`.

## 3. Commandes rapides

```bash
lake exe cache get                     # Télécharger le cache Mathlib précompilé
lake build PerfectNumber.OddPerfect    # Compilation incrémentale d'un module
lake build                             # Compilation complète du projet
grep -rn "\bsorry\b" PerfectNumber/    # Auditer les sorry
```

## 4. Documentation (`./docs/`) — à lire selon le besoin

| Besoin | Document |
| :--- | :--- |
| Lake, toolchain, cache Mathlib, système `module` | [docs/01-project-and-lake.md](docs/01-project-and-lake.md) |
| Conventions Mathlib, nommage, docstrings, hygiène | [docs/02-lean4-coding-style.md](docs/02-lean4-coding-style.md) |
| Stratégies de preuves et tactiques (`omega`, `simp`, `calc`…) | [docs/03-proof-engineering.md](docs/03-proof-engineering.md) |
| APIs théorie des nombres (`Nat.Perfect`, `σ`, `mersenne`, `factorization`) | [docs/04-number-theory-mathlib.md](docs/04-number-theory-mathlib.md) |
| Audit `#print axioms`, débogage, profiling, workflow Git | [docs/05-verification-and-debugging.md](docs/05-verification-and-debugging.md) |
| Revue de littérature, théorèmes formalisables et références DOI | [litterature/README.md](litterature/README.md) |

## 5. Skills disponibles (`.agents/skills/`)

Activer le skill pertinent pour la tâche en cours :
- `lean-proof-workflow` ([SKILL.md](.agents/skills/lean-proof-workflow/SKILL.md)) : concevoir, écrire, nettoyer et compiler une preuve Lean 4.
- `mathlib-search` ([SKILL.md](.agents/skills/mathlib-search/SKILL.md)) : rechercher une définition ou un lemme dans Mathlib `v4.37.0` avant de re-prouver.
- `number-theory-tactics` ([SKILL.md](.agents/skills/number-theory-tactics/SKILL.md)) : motifs tactiques pour `σ`, parité, soustraction sur `ℕ`, factorisation et congruences.
- `lean-audit-and-verify` ([SKILL.md](.agents/skills/lean-audit-and-verify/SKILL.md)) : checklist finale (`lake build`, audit `sorry`, `#print axioms`, `git status`).
