---
name: lean-proof-workflow
description: >-
  Step-by-step workflow for designing, writing, compiling, and cleaning up Lean 4
  proofs in the perfect-number repository. Use when adding a new theorem, lemma,
  or partial result in PerfectNumber/ or refactoring an existing Lean proof.
---

# Lean Proof Workflow

Use this procedure whenever you write or modify Lean 4 proofs in this repository.

## Prerequisites
- Review [01-project-and-lake.md](../../../docs/01-project-and-lake.md) for the Lean `v4.37.0` `module` system.
- Review [02-lean4-coding-style.md](../../../docs/02-lean4-coding-style.md) and [03-proof-engineering.md](../../../docs/03-proof-engineering.md) for style and tactics.

## Steps

1. **Choose the right module**:
   - Shared foundations & Euclid–Euler: `PerfectNumber/Basic.lean`
   - Odd perfect numbers (partial results & `no_odd_perfect`): `PerfectNumber/OddPerfect.lean`
   - Even perfect numbers & Mersenne primes: `PerfectNumber/EvenPerfect.lean`
2. **Respect the Lean `v4.37.0` module header**:
   - Start every `.lean` file with `module`, explicit `public import` / `import`, and `public section`.
   - Keep helper lemmas `private` unless needed by downstream modules.
3. **Search Mathlib first**:
   - Before proving a general arithmetic or divisor lemma, activate the `mathlib-search` skill to verify whether it already exists in `.lake/packages/mathlib/Mathlib/`.
4. **Build incrementally**:
   - Draft the proof skeleton with `have`, `obtain`, `rcases`, and `calc`.
   - Compile only the target module during iteration:
     ```bash
     lake build PerfectNumber.<ModuleName>
     ```
5. **Polish before finishing**:
   - Replace non-terminal bare `simp` calls with `simp only [...]` or `rw [...]`.
   - Remove temporary `#check`, `exact?`, `apply?`, `simp?`, or `trace.*` options.
   - Ensure zero new `sorry`s, zero deprecation warnings, and no non-standard axioms.
6. **Final verification**:
   - Run `lake build` and follow `lean-audit-and-verify` before committing.
