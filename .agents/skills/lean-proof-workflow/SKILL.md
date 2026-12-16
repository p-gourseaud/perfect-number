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
   - Odd perfect numbers (conjecture & final assembly): `PerfectNumber/OddPerfect.lean`
   - Even perfect numbers & Mersenne primes: `PerfectNumber/EvenPerfect.lean`
   - Proved literature theorems discharging typeclasses: `assumptions/Assumptions/Proofs/` (never import `Strategy`)
   - Intermediate attack tracks, reductions & proofs: `strategy/Strategy/` and `strategy/Strategy/Proofs/`
2. **Separate informal math from Lean formalization**:
   - Work out the full mathematical outline, edge cases (`n = 0`, `c = 0`, `ℕ` subtraction), and anti-*spoof* sanity check (`descartesSpoof`) before writing tactics (or delegate to `math-strategist`).
   - Decompose non-trivial proofs into atomic intermediate lemmas (`have` / helper theorems), each compiled individually.
3. **Respect the Lean `v4.37.0` module header**:
   - Start every `.lean` file with `module`, explicit `public import` / `import`, and `public section`.
   - Mark cross-module unfoldable definitions `@[expose]`, and keep internal helpers `private`.
4. **Search Mathlib first**:
   - Before proving a general arithmetic or divisor lemma, activate the `mathlib-search` skill to verify whether it already exists in `.lake/packages/mathlib/Mathlib/`.
5. **Build incrementally & avoid tactic loops**:
   - Draft the proof skeleton with `have`, `obtain`, `rcases`, and `calc`, then compile each lemma immediately:
     ```bash
     lake build <Library>.<ModuleName>
     lake env lean <path/to/File.lean>
     ```
   - Avoid calling `nlinarith`/`omega` in contexts bloated with `let`-bindings or huge `Nat` literals.
   - If a tactic fails after 3 reasoned attempts, stop looping: summarize the exact `goals` state and error, then reformulate or escalate to `proof-planner` / `math-strategist`.
   - Isolate competing or high-risk proof attempts in a Git worktree / branch or isolated subagent workspace (`branch` / `share`).
6. **Polish before finishing**:
   - Replace non-terminal bare `simp` calls with `simp only [...]` or `rw [...]`.
   - Remove temporary `#check`, `exact?`, `apply?`, `simp?`, or `trace.*` options.
   - Ensure zero new `sorry`s, zero deprecation warnings, and no non-standard axioms.
7. **Final verification**:
   - Run `lake build` and follow `lean-audit-and-verify` (or delegate to `proof-auditor`) before committing.
