# Lean 4 & Verification Guide (`v4.37.0`)

This guide summarizes the essential conventions and commands for compiling, auditing, and extending `perfect-number` under **Lean `v4.37.0`** + **Mathlib `v4.37.0`**.

## 1. Installation and Compilation

Install [elan](https://github.com/leanprover/elan) (automatically reads `lean-toolchain` = `leanprover/lean4:v4.37.0`), then run:

```bash
lake exe cache get                                                   # Download precompiled Mathlib cache
lake build                                                           # Full compilation (~7,835 jobs)
lake build Strategy.Proofs.AssemblyStatus                            # Targeted build of a single module
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatus.lean
```

## 2. Lean `v4.37.0` `module` System

Every `.lean` file in the project follows four strict rules:

1. Starts with `module`.
2. Declares targeted `public import` / `import` statements (**never** `import Mathlib`).
3. Wraps exported declarations inside `public section`.
4. Marks `@[expose]` any `def` meant to be unfolded outside its module (`structure` declarations inside `public section` are already visible).

## 3. Mathematical Integrity & Guardrails

- **Protected signatures**: never modify or weaken `PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`, or any `...Stmt` statement in `assumptions/` and `strategy/Strategy/*Track.lean`.
- **No forbidden primitives**: zero `axiom`, zero `admit`, zero `unsafe`, zero `native_decide`. Only the two open conjectures (`PerfectNumber/OddPerfect.lean` and `PerfectNumber/EvenPerfect.lean`) contain `sorry`.
- **Typeclass hygiene (`IMP-06`)**: no new global `instance` in advanced proof modules; all conditional hypotheses (*abc*, Baker, `JointRadicalBoundStmt`, etc.) are passed explicitly as theorem parameters.
- **Semantic fidelity (`IMP-12`)**: every conditional reduction to `OddPerfectTarget` fixes a **single** explicit bound `B : ℕ` (`GoalNoOddPerfectBelowStmt B`) or directly proves `(∃ B, ∀ n, ... → n < B) ∧ {...}.Finite`.
- **Anti-spoof filter**: every structural claim about odd perfect numbers is tested symbolically against Descartes' spoof $198,585,576,189 = 22021 \cdot 3003^2$ (`descartesSpoof`).
- **Zero warnings**: check every modified file with `lake env lean -DwarningAsError=true`.

## 4. Rigor Audit (3 Commands)

### Forbidden-Primitive Inventory

```bash
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' \
  PerfectNumber.lean PerfectNumber/ assumptions/ strategy/
```

Outside comments and docstrings, only two `sorry` occurrences may appear (`PerfectNumber/OddPerfect.lean:17` and `PerfectNumber/EvenPerfect.lean:364`).

### Axiom Purity (`#print axioms`)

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

Every proved theorem must depend exclusively on `[propext, Classical.choice, Quot.sound]`.

### External Proofs (`external/`)

External formalizations (RH/GRH, ERH, *abc* / `JointRadicalBound`) are isolated as Git submodules under `external/` and audited separately via [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) (details in [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md)).
