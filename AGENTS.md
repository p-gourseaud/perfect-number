# AGENTS.md — Agent Guide for `perfect-number`

This repository formalizes in **Lean `v4.37.0`** + **Mathlib `v4.37.0`** the results and conjectures surrounding the **perfect number problem**.

**Guiding principle**: the **Lean compiler is the deterministic judge**. An intuition or proof sketch is only validated once a `.lean` file compiles cleanly with zero `sorry`, zero warnings (`-DwarningAsError=true`), and passes the `#print axioms` audit.

## 1. Project Architecture

The two open conjectures are **strictly separated**:
- [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean): shared foundation (`Nat.Perfect`, examples `6` and `28`, Euclid–Euler theorem `PerfectNumber.euclid_euler`).
- [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean): **nonexistence of odd perfect numbers** (`PerfectNumber.no_odd_perfect`, `PerfectNumber.perfect_imp_even`).
- [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean): **infinitude of even perfect numbers** (`PerfectNumber.infinite_even_perfect`, equivalence `infinite_even_perfect_iff_infinite_mersenne_primes`).
- [`PerfectNumber.lean`](PerfectNumber.lean): root entry point.
- `assumptions/` (Lake library `Assumptions`): literature statements (`...Stmt` / `class Assume... : Prop`) with no global `axiom` and no `sorry`, discharged by `instance` in `assumptions/Assumptions/Proofs/` as soon as they are proved (never imports `Strategy`).
- `strategy/` (Lake library `Strategy`): 5 tracks, **69 proof modules** (`0 sorry`), and flat master synthesis [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean) ([`strategy/README.md`](strategy/README.md)).

## 2. Non-Negotiable Invariants

1. **Lean `v4.37.0` `module` system**: every `.lean` file begins with `module`, declares targeted `public import` / `import` statements (never `import Mathlib`), wraps exported declarations in `public section`, and marks `@[expose]` any `def` unfolded outside its module.
2. **Mathematical integrity (no false shortcuts)**:
   - Never modify or weaken `no_odd_perfect`, `infinite_even_perfect`, or any `...Stmt` statement.
   - Never introduce `axiom`, `admit`, `unsafe`, or `native_decide`.
   - Only the two open conjectures may contain `sorry`. Every proved theorem must depend exclusively on `[propext, Classical.choice, Quot.sound]`, avoid any new global `instance` (`IMP-06`), and respect anti-`IMP-12` semantic fidelity.
3. **Lean 4 methodology**:
   - Separate mathematical exploration (edge cases, anti-spoof filter on `descartesSpoof`) from atomic formalization.
   - Compile every modified module with `lake env lean -DwarningAsError=true <file>.lean` and then `lake build`.
   - After 3 reasoned failures on a tactic or subgoal, summarize the `goals` state and reformulate rather than looping.
   - Isolate risky directions on a dedicated branch or Git worktree.
4. **Zero warnings & Git hygiene**: no interactive tactics (`exact?`, `apply?`, `simp?`, `#check`), **Conventional Commits** (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`), never track `.lake/`.

## 3. Quick Commands

```bash
lake exe cache get                                                                      # Precompiled Mathlib cache
lake build Strategy.Proofs.AssemblyStatus                                               # Targeted build
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/AssemblyStatus.lean        # Strict verification
lake build                                                                              # Full compilation
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' PerfectNumber.lean PerfectNumber/ assumptions/ strategy/
```

## 4. Documentation

| Need | Document |
| :--- | :--- |
| Overview, key results, and quick start | [`README.md`](README.md) |
| Lean `v4.37.0` conventions, Lake, `module` system, and audit | [`docs/LEAN4_GUIDE.md`](docs/LEAN4_GUIDE.md) |
| `OddPerfect` attack plan, 69 modules, and 6 flat locks | [`strategy/README.md`](strategy/README.md) |
| Scientific literature review and DOI references | [`literature/README.md`](literature/README.md) |
| Audit of external submodules (RH/GRH, ERH, *abc*, `HigherABC`) | [`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md) |

## 5. Specialized Agents (`.agents/agents/`) and Skills (`.agents/skills/`)

- **Agents**: [`proof-planner.md`](.agents/agents/proof-planner.md) (orchestration), [`math-strategist.md`](.agents/agents/math-strategist.md) (proof sketches & anti-spoof), [`computational-prober.md`](.agents/agents/computational-prober.md) (SymPy/Python falsification), [`lean-prover.md`](.agents/agents/lean-prover.md) (Lean 4 formalization), [`proof-auditor.md`](.agents/agents/proof-auditor.md) (independent audit).
- **Skills**: [`lean-proof-workflow`](.agents/skills/lean-proof-workflow/SKILL.md), [`mathlib-search`](.agents/skills/mathlib-search/SKILL.md), [`number-theory-tactics`](.agents/skills/number-theory-tactics/SKILL.md), [`lean-audit-and-verify`](.agents/skills/lean-audit-and-verify/SKILL.md).
