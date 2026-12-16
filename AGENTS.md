# AGENTS.md — Guide agent pour `perfect-number`

Ce dépôt formalise en **Lean `v4.37.0`** + **Mathlib `v4.37.0`** les résultats et conjectures autour du **théorème des nombres parfaits**.

**Principe directeur** : le **compilateur Lean est juge déterministe**. Une intuition ou une esquisse de preuve n'est validée que lorsqu'un fichier `.lean` compile proprement sans `sorry` et passe l'audit `#print axioms`.

## 1. Mission et architecture du projet

Les deux grands problèmes ouverts sont **strictement séparés** :
- `PerfectNumber/Basic.lean` : socle commun (`Nat.Perfect`, exemples `6` et `28`, théorème d'Euclide–Euler `PerfectNumber.euclid_euler`).
- `PerfectNumber/OddPerfect.lean` : **inexistence des nombres parfaits impairs** (`PerfectNumber.no_odd_perfect`, `PerfectNumber.perfect_imp_even`, et résultats partiels associés).
- `PerfectNumber/EvenPerfect.lean` : **infinité des nombres parfaits pairs** (`PerfectNumber.infinite_even_perfect`, équivalence `infinite_even_perfect_iff_infinite_mersenne_primes`, et résultats associés).
- `PerfectNumber.lean` : point d'entrée ré-exportant les trois modules.
- `assumptions/` (bibliothèque Lake `Assumptions`) : traductions Lean 4 des énoncés majeurs de `./litterature/` sous forme de propositions (`...Stmt`) et typeclasses (`class Assume... : Prop`), sans `axiom` global ni `sorry`. Toute preuve consommant une hypothèse la déclare explicitement et la décharge par `instance` dans `assumptions/Assumptions/Proofs/` dès qu'elle est prouvée (jamais d'import depuis `Strategy`).
- `strategy/` (bibliothèque Lake `Strategy`) : plan d'attaque en 5 phases et **5 axes** de théorèmes intermédiaires (`Goal...Stmt` / `class Goal... : Prop`) et réductions logiques prouvées sans `sorry` ([strategy/README.md](strategy/README.md)).

## 2. Invariants non négociables

1. **Système `module` de Lean `v4.37.0`** : tout fichier `.lean` commence par `module`, déclare ses `public import` / `import` spécifiques (jamais `import Mathlib`), encadre les déclarations exportées par `public section`, et marque `@[expose]` toute `def` dépliée hors de son module.
2. **Intégrité mathématique (aucun faux raccourci)** :
   - Ne jamais modifier ni affaiblir les signatures de `no_odd_perfect`, `infinite_even_perfect`, ni des énoncés `...Stmt`.
   - Ne jamais introduire `axiom`, `admit`, `unsafe`, ni `native_decide` dans les preuves théoriques.
   - Seules les deux conjectures ouvertes (`no_odd_perfect`, `infinite_even_perfect`) peuvent contenir `sorry`. Tout nouveau lemme ou résultat partiel doit être **entièrement prouvé**, vérifié par `#print axioms` (exclusivement `[propext, Classical.choice, Quot.sound]`), et contrôlé sur sa **fidélité sémantique** (pas de vacuité ni de troncature `ℕ`).
3. **Méthodologie Lean 4 avec `agy`** :
   - **Séparer exploration et formalisation** : valider la preuve mathématique (cas limites, changements de variables, filtre anti-*spoof* sur `descartesSpoof`) avant d'écrire les tactiques Lean.
   - **Lemmes atomiques & compilation pas à pas** : découper tout théorème non trivial en lemmes intermédiaires courts (`have`, lemmes auxiliaires) compilés individuellement via `lake build <Module>` ou `lake env lean <fichier>.lean`.
   - **Règle anti-boucle** : après 3 échecs raisonnés sur une tactique ou un sous-but (ou dépassement `maxHeartbeats`), résumer l'état exact des `goals` et l'erreur pour reformuler plutôt que de tourner en boucle.
   - **Isolation des pistes risquées** : utiliser un **Git worktree** / une branche dédiée ou `invoke_subagent` en mode `workspace: "branch"` / `"share"` pour tester des stratégies concurrentes ou des réécritures lourdes sans polluer `main`.
4. **Zéro avertissement** : aucune dépréciation, aucune variable inutilisée, aucun `simp` nu non terminal, aucune tactique interactive (`exact?`, `apply?`, `simp?`, `#check`) dans les fichiers committés.
5. **Build et audit obligatoires** : exécuter `lake build`, l'inventaire `grep` des primitives interdites et `#print axioms` avant de conclure toute tâche Lean.
6. **Git** : respecter **Conventional Commits** (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`) et ne jamais suivre `.lake/`.

## 3. Commandes rapides

```bash
lake exe cache get                                                                 # Cache Mathlib précompilé
lake build Assumptions.Proofs.AcquaahKonyagin                                      # Build ciblé d'un module
lake env lean strategy/Strategy/Proofs/MultiComponentABC.lean                      # Vérification d'un fichier isolé
lake build                                                                         # Compilation complète du projet
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/
agy --agent proof-planner --mode plan                                              # Session planifiée avec le chef de projet
```

## 4. Documentation (`./docs/`) — à lire selon le besoin

| Besoin | Document |
| :--- | :--- |
| Lake, toolchain, cache Mathlib, système `module` | [docs/01-project-and-lake.md](docs/01-project-and-lake.md) |
| Conventions Mathlib, nommage, docstrings, hygiène | [docs/02-lean4-coding-style.md](docs/02-lean4-coding-style.md) |
| Stratégies de preuves, tactiques (`omega`, `simp`, `calc`…), performances | [docs/03-proof-engineering.md](docs/03-proof-engineering.md) |
| APIs théorie des nombres (`Nat.Perfect`, `σ`, `mersenne`, `factorization`) | [docs/04-number-theory-mathlib.md](docs/04-number-theory-mathlib.md) |
| Audit `#print axioms`, fidélité sémantique, débogage, worktrees & Git | [docs/05-verification-and-debugging.md](docs/05-verification-and-debugging.md) |
| Workflow multi-agents `agy`, architecture des 4 agents & pièges capitalisés | [docs/06-multi-agent-lean-workflow.md](docs/06-multi-agent-lean-workflow.md) |
| Revue de littérature, théorèmes formalisables et références DOI | [litterature/README.md](litterature/README.md) |

## 5. Agents spécialisés (`.agents/agents/`)

Architecture orchestrée pour démontrer et auditer des théorèmes en Lean 4 (détails dans [docs/06-multi-agent-lean-workflow.md](docs/06-multi-agent-lean-workflow.md)) :

- **`proof-planner`** ([proof-planner.md](.agents/agents/proof-planner.md)) — *Chef de projet planificateur* (`mainAgent: true`, `subagent: true`) : fige le plan (`/plan` / `--mode plan`), décompose le théorème en DAG de lemmes atomiques, suit l'avancement et les impasses, isole les tentatives risquées et coordonne les 3 spécialistes.
- **`math-strategist`** ([math-strategist.md](.agents/agents/math-strategist.md)) — *Mathématicien / Stratège* (`subagent: true`, lecture seule) : conçoit les preuves brouillon, vérifie cas limites et filtre anti-*spoof*, propose contre-exemples ou reformulations en cas de blocage.
- **`lean-prover`** ([lean-prover.md](.agents/agents/lean-prover.md)) — *Formalisateur Lean / Mathlib* (`subagent: true`, `acceptEdits`) : cherche dans Mathlib, formalise chaque lemme atomique sans `sorry`, compile après chaque édition et escalade proprement les blocages (`goals`).
- **`proof-auditor`** ([proof-auditor.md](.agents/agents/proof-auditor.md)) — *Auditeur / Vérificateur* (`subagent: true`, lecture seule) : vérifie `lake build`, l'absence de `sorry`/`axiom`/`admit`/`unsafe`/`native_decide`, `#print axioms`, la fidélité sémantique des énoncés et consigne les pièges récurrents.

## 6. Skills disponibles (`.agents/skills/`)

Activer le skill pertinent pour la tâche en cours :
- `lean-proof-workflow` ([SKILL.md](.agents/skills/lean-proof-workflow/SKILL.md)) : concevoir, découper en lemmes atomiques, formaliser, nettoyer et compiler une preuve Lean 4.
- `mathlib-search` ([SKILL.md](.agents/skills/mathlib-search/SKILL.md)) : rechercher une définition ou un lemme dans Mathlib `v4.37.0` avant de re-prouver.
- `number-theory-tactics` ([SKILL.md](.agents/skills/number-theory-tactics/SKILL.md)) : motifs tactiques pour `σ`, parité, soustraction sur `ℕ`, factorisation et congruences.
- `lean-audit-and-verify` ([SKILL.md](.agents/skills/lean-audit-and-verify/SKILL.md)) : checklist finale (`lake build`, audit `sorry`, `#print axioms`, fidélité sémantique, `git status`).
