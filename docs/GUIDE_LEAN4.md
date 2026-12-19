# Guide Lean 4 & Vérification (`v4.37.0`)

Ce guide résume les conventions et commandes indispensables pour compiler, auditer et étendre `perfect-number` sous **Lean `v4.37.0`** + **Mathlib `v4.37.0`**.

## 1. Installation et compilation

Installer [elan](https://github.com/leanprover/elan) (lit automatiquement `lean-toolchain` = `leanprover/lean4:v4.37.0`), puis :

```bash
lake exe cache get                                                   # Télécharge le cache Mathlib précompilé
lake build                                                           # Compilation complète (~7 835 jobs)
lake build Strategy.Proofs.AssemblyStatus                            # Build ciblé d'un module
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatus.lean
```

## 2. Système `module` de Lean `v4.37.0`

Tout fichier `.lean` du projet respecte quatre règles strictes :

1. Commence par `module`.
2. Déclare des `public import` / `import` ciblés (**jamais** `import Mathlib`).
3. Encadre ses déclarations exportées par `public section`.
4. Marque `@[expose]` toute `def` destinée à être dépliée hors de son module (les `structure` dans `public section` sont déjà visibles).

## 3. Intégrité mathématique & garde-fous

- **Signatures protégées** : ne jamais modifier ni affaiblir `PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`, ni les énoncés `...Stmt` de `assumptions/` et `strategy/Strategy/*Track.lean`.
- **Aucune primitive interdite** : zéro `axiom`, zéro `admit`, zéro `unsafe`, zéro `native_decide`. Seules les deux conjectures ouvertes (`PerfectNumber/OddPerfect.lean` et `PerfectNumber/EvenPerfect.lean`) contiennent `sorry`.
- **Hygiène typeclasses (`IMP-06`)** : aucune nouvelle `instance` globale dans les modules de preuves avancés ; toutes les hypothèses conditionnelles (*abc*, Baker, `JointRadicalBoundStmt`, etc.) sont passées explicitement comme paramètres de théorèmes.
- **Fidélité sémantique (`IMP-12`)** : toute réduction conditionnelle vers `OddPerfectTarget` fixe une **unique** borne explicite `B : ℕ` (`GoalNoOddPerfectBelowStmt B`) ou démontre directement `(∃ B, ∀ n, ... → n < B) ∧ {...}.Finite`.
- **Filtre anti-*spoof*** : toute affirmation structurelle sur les nombres parfaits impairs est testée symboliquement contre le *spoof* de Descartes $198\,585\,576\,189 = 22021 \cdot 3003^2$ (`descartesSpoof`).
- **Zéro avertissement** : vérifier tout fichier modifié avec `lake env lean -DwarningAsError=true`.

## 4. Audit de rigueur (3 commandes)

### Inventaire des primitives interdites

```bash
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' \
  PerfectNumber.lean PerfectNumber/ assumptions/ strategy/
```

En dehors des commentaires et docstrings, seuls deux `sorry` doivent apparaître (`PerfectNumber/OddPerfect.lean:17` et `PerfectNumber/EvenPerfect.lean:71`).

### Pureté des axiomes (`#print axioms`)

```bash
lake env lean --stdin <<'EOF'
import PerfectNumber
import Assumptions
import Strategy
#print axioms PerfectNumber.euclid_euler
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary
#print axioms Strategy.Proofs.odd_perfect_lt_bound_of_effective_abc_and_locks
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_of_joint_radical_and_five_locks
#print axioms Strategy.Proofs.global_captured_odd_perfect_finite_of_abc
#print axioms Strategy.Proofs.descartesSpoof_assembly_status_filter
EOF
```

Chaque théorème prouvé doit dépendre exclusivement de `[propext, Classical.choice, Quot.sound]`.

### Preuves externes (`external/`)

Les formalisations externes (RH/GRH, ERH, *abc* / `JointRadicalBound`) sont isolées en submodules Git sous `external/` et auditées séparément via [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) (détails dans [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md)).
