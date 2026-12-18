# perfect-number

Formalisation en **Lean 4** (avec **Mathlib**) autour du **théorème des nombres parfaits**.

Un entier naturel strictement positif $n$ est dit **parfait** (`Nat.Perfect n` dans Mathlib) si la somme de ses diviseurs propres est égale à $n$, autrement dit si $\sigma(n) = 2n$. Les premiers nombres parfaits sont $6, 28, 496, 8128, \dots$

## Objectifs du projet

Le **théorème d'Euclide–Euler** caractérise complètement les nombres parfaits pairs : un entier pair $n$ est parfait si et seulement s'il s'écrit $n = 2^{p-1}(2^p - 1)$ où $2^p - 1$ est un nombre premier de Mersenne. Ce théorème est formalisé et prouvé dans [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean).

À partir de ce socle, le projet sépare distinctement les deux grands problèmes ouverts sur les nombres parfaits :

1. **Inexistence des nombres parfaits impairs** — [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean)
   $$\forall n \in \mathbb{N},\quad \text{Impair}(n) \implies \neg\,\text{Parfait}(n)$$
   Formalisé par `PerfectNumber.no_odd_perfect` (ainsi que le corollaire `PerfectNumber.perfect_imp_even`).

2. **Infinité des nombres parfaits pairs** — [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean)
   $$\{ n \in \mathbb{N} \mid \text{Pair}(n) \land \text{Parfait}(n) \} \text{ est infini}$$
   Formalisé par `PerfectNumber.infinite_even_perfect`, accompagné de la preuve complète de son équivalence avec l'infinité des nombres premiers de Mersenne (`PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes`).

> **Note :** L'inexistence d'un nombre parfait impair et l'infinité des nombres parfaits pairs sont deux conjectures ouvertes majeures en théorie des nombres. Leurs énoncés principaux sont actuellement initialisés avec `sorry` comme objectifs formels du dépôt.

## Structure du dépôt

```text
.
├── HANDOVER.md                  # Guide de passation rapide (acquis, 6 verrous résiduels, pistes de reprise)
├── ETAT_DES_LIEUX.md            # Synthèse scientifique, positionnement état de l'art et niveau de confiance
├── AGENTS.md                    # Règles et routage pour les agents IA
├── .agents/agents/              # 5 agents essaim (proof-planner, math-strategist, computational-prober, lean-prover, proof-auditor)
├── .agents/skills/              # Skills Lean 4 dédiés (proof-workflow, mathlib-search, etc.)
├── docs/                        # Guides de bonnes pratiques Lean 4 / Mathlib (01 à 06)
├── litterature/                 # Revue de littérature scientifique (20 fiches chronologiques, dont IA + Lean 2026)
├── assumptions/                 # Traductions & preuves Lean 4 de la littérature (9 théorèmes majeurs déjà déchargés)
├── strategy/                    # Plan d'attaque Lean 4 pour OddPerfect : 5 axes, 45 modules de preuves & réductions v5 (0 sorry)
├── state/ / reports/            # Backlog de l'essaim (`state/backlog.md`) et rapports progrès/blocages par sprint
├── proofs_or_notes/             # Scripts Python/SymPy (`computational-prober`) et DAGs exploratoires parallèles
├── checkpoints/                 # Snapshots horodatés automatiques en fin de sprint
├── PROOF_PLAN.md / PROGRESS.md  # Cahier des charges & journal d'avancement des sessions autonomes
├── external/                    # Submodules Git isolés (RH/GRH, openai/math abc/HigherABC/ERH) + ponts de signatures & audit
├── scripts/                     # Orchestration essaim (`run_autonomous_teamwork.sh`) & vérif. externe (`verify_external_proofs.sh`)
├── lean-toolchain               # Version de Lean 4 (v4.37.0)
├── lakefile.toml                # Configuration Lake et dépendance Mathlib (v4.37.0)
├── lake-manifest.json           # Versions verrouillées des dépendances
├── PerfectNumber.lean           # Point d'entrée de la bibliothèque
└── PerfectNumber/
    ├── Basic.lean               # Exemples (6, 28) et théorème d'Euclide–Euler
    ├── OddPerfect.lean          # Inexistence des nombres parfaits impairs
    └── EvenPerfect.lean         # Infinité des nombres parfaits pairs et lien avec Mersenne
```

## Documentation et bonnes pratiques

Les guides de développement Lean 4 / Mathlib sont disponibles dans [`docs/`](docs/) :
- [`docs/01-project-and-lake.md`](docs/01-project-and-lake.md) — Lake, cache Mathlib et système `module` (`v4.37.0`)
- [`docs/02-lean4-coding-style.md`](docs/02-lean4-coding-style.md) — Style, nommage et intégrité des preuves
- [`docs/03-proof-engineering.md`](docs/03-proof-engineering.md) — Ingénierie de preuves et tactiques
- [`docs/04-number-theory-mathlib.md`](docs/04-number-theory-mathlib.md) — APIs théorie des nombres dans Mathlib
- [`docs/05-verification-and-debugging.md`](docs/05-verification-and-debugging.md) — Audit (`#print axioms`), fidélité sémantique, débogage et Git
- [`docs/06-multi-agent-lean-workflow.md`](docs/06-multi-agent-lean-workflow.md) — Orchestration multi-agents `agy` et exécution autonome longue durée

La revue de littérature scientifique (état de l'art, chaîne des preuves, références DOI et feuille de route Lean 4) est disponible dans [`litterature/README.md`](litterature/README.md), le plan d'attaque complet de `OddPerfect` dans [`strategy/README.md`](strategy/README.md), la synthèse scientifique dans [`ETAT_DES_LIEUX.md`](ETAT_DES_LIEUX.md), le guide de passation dans [`HANDOVER.md`](HANDOVER.md), et l'audit des preuves externes Lean 4 (RH/GRH, ERH, *abc* & `NTermABC` `k = 4`) dans [`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md).

## Installation et compilation

### Prérequis

Installer [elan](https://github.com/leanprover/elan) (le gestionnaire de versions de Lean 4), qui téléchargera automatiquement la version de Lean spécifiée dans `lean-toolchain`.

### Récupérer le cache Mathlib et compiler

```bash
lake exe cache get
lake build
```

### Vérifier séparément les preuves externes (RH/GRH, ERH, *abc* & `NTermABC` `k = 4`)

Les preuves externes (`leanprover-community/riemann-hypothesis` et `openai/math`) sont épinglées en **git submodules isolés** sous [`external/`](external/AUDIT_EXTERNAL_PROOFS.md) afin de préserver la rapidité du `lake build` racine (`v4.37.0`). Pour vérifier localement leurs compilations, ponts de signatures et `#print axioms` :

```bash
./scripts/verify_external_proofs.sh --rh                            # RH & GRH (Lean v4.37.0, cache Mathlib/TauCeti/grh)
./scripts/verify_external_proofs.sh --abc                           # abc & Effective abc (Lean v4.34.1, 585 modules)
./scripts/verify_external_proofs.sh --four-term --higher-abc        # MinimalFourTermException + SharpHigherABC + pont k=4 (1 075 modules)
./scripts/verify_external_proofs.sh --erh                           # ERH + GRH + Hecke/Artin (Lean v4.34.1, 1 081 modules)
./scripts/verify_external_proofs.sh --all-extended --batch-size 6   # Vérification complète de toutes les cibles
```
