# AGENTS.md — Guide agent pour `perfect-number`

Ce dépôt formalise en **Lean `v4.37.0`** + **Mathlib `v4.37.0`** les résultats et conjectures autour du **théorème des nombres parfaits**.

**Principe directeur** : le **compilateur Lean est juge déterministe**. Une intuition ou une esquisse de preuve n'est validée que lorsqu'un fichier `.lean` compile proprement sans `sorry`, sans avertissement (`-DwarningAsError=true`) et passe l'audit `#print axioms`.

## 1. Architecture du projet

Les deux conjectures ouvertes sont **strictement séparées** :
- [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean) : socle commun (`Nat.Perfect`, exemples `6` et `28`, théorème d'Euclide–Euler `PerfectNumber.euclid_euler`).
- [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean) : **inexistence des nombres parfaits impairs** (`PerfectNumber.no_odd_perfect`, `PerfectNumber.perfect_imp_even`).
- [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean) : **infinité des nombres parfaits pairs** (`PerfectNumber.infinite_even_perfect`, équivalence `infinite_even_perfect_iff_infinite_mersenne_primes`).
- [`PerfectNumber.lean`](PerfectNumber.lean) : point d'entrée racine.
- `assumptions/` (bibliothèque Lake `Assumptions`) : énoncés de la littérature (`...Stmt` / `class Assume... : Prop`) sans `axiom` global ni `sorry`, déchargés par `instance` dans `assumptions/Assumptions/Proofs/` dès qu'ils sont prouvés (jamais d'import depuis `Strategy`).
- `strategy/` (bibliothèque Lake `Strategy`) : 5 axes, **61 modules de preuves** (`0 sorry`) et synthèse maîtresse plate [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean) ([`strategy/README.md`](strategy/README.md)).

## 2. Invariants non négociables

1. **Système `module` de Lean `v4.37.0`** : tout fichier `.lean` commence par `module`, déclare ses `public import` / `import` ciblés (jamais `import Mathlib`), encadre les déclarations exportées par `public section`, et marque `@[expose]` toute `def` dépliée hors de son module.
2. **Intégrité mathématique (aucun faux raccourci)** :
   - Ne jamais modifier ni affaiblir `no_odd_perfect`, `infinite_even_perfect`, ni les énoncés `...Stmt`.
   - Ne jamais introduire `axiom`, `admit`, `unsafe`, ni `native_decide`.
   - Seules les deux conjectures ouvertes peuvent contenir `sorry`. Tout théorème prouvé doit dépendre exclusivement de `[propext, Classical.choice, Quot.sound]`, éviter toute nouvelle `instance` globale (`IMP-06`) et respecter la fidélité sémantique anti-`IMP-12`.
3. **Méthodologie Lean 4** :
   - Séparer exploration mathématique (cas limites, filtre anti-*spoof* sur `descartesSpoof`) et formalisation atomique.
   - Compiler chaque module modifié avec `lake env lean -DwarningAsError=true <fichier>.lean` puis `lake build`.
   - Après 3 échecs raisonnés sur une tactique ou un sous-but, résumer l'état des `goals` et reformuler plutôt que de boucler.
   - Isoler les pistes risquées sur une branche dédiée ou un worktree Git.
4. **Zéro avertissement & hygiène Git** : aucune tactique interactive (`exact?`, `apply?`, `simp?`, `#check`), **Conventional Commits** (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`), ne jamais suivre `.lake/`.

## 3. Commandes rapides

```bash
lake exe cache get                                                                      # Cache Mathlib précompilé
lake build Strategy.Proofs.AssemblyStatus                                               # Build ciblé
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatus.lean        # Vérification stricte
lake build                                                                              # Compilation complète
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/
```

## 4. Documentation

| Besoin | Document |
| :--- | :--- |
| Présentation générale, résultats clés et démarrage rapide | [`README.md`](README.md) |
| Conventions Lean `v4.37.0`, Lake, système `module` et audit | [`docs/GUIDE_LEAN4.md`](docs/GUIDE_LEAN4.md) |
| Plan d'attaque `OddPerfect`, 61 modules et 6 verrous plats | [`strategy/README.md`](strategy/README.md) |
| Revue de littérature scientifique et références DOI | [`litterature/README.md`](litterature/README.md) |
| Audit des submodules externes (RH/GRH, ERH, *abc*, `HigherABC`) | [`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md) |

## 5. Agents spécialisés (`.agents/agents/`) et Skills (`.agents/skills/`)

- **Agents** : [`proof-planner.md`](.agents/agents/proof-planner.md) (orchestration), [`math-strategist.md`](.agents/agents/math-strategist.md) (esquisses & anti-*spoof*), [`computational-prober.md`](.agents/agents/computational-prober.md) (falsification SymPy/Python), [`lean-prover.md`](.agents/agents/lean-prover.md) (formalisation Lean 4), [`proof-auditor.md`](.agents/agents/proof-auditor.md) (audit indépendant).
- **Skills** : [`lean-proof-workflow`](.agents/skills/lean-proof-workflow/SKILL.md), [`mathlib-search`](.agents/skills/mathlib-search/SKILL.md), [`number-theory-tactics`](.agents/skills/number-theory-tactics/SKILL.md), [`lean-audit-and-verify`](.agents/skills/lean-audit-and-verify/SKILL.md).
