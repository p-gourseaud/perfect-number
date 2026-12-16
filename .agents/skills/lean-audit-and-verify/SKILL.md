---
name: lean-audit-and-verify
description: >-
  Quality and soundness audit checklist for Lean 4 proofs in perfect-number.
  Use before committing changes or completing a proof task to verify lake build,
  sorry inventory, axiom purity (#print axioms), and git hygiene.
---

# Lean Audit and Verify

Run this checklist before declaring any Lean task complete or creating a commit.

## Reference
- Full verification and debugging guide: [05-verification-and-debugging.md](../../../docs/05-verification-and-debugging.md).

## Checklist

1. **Full project build**:
   ```bash
   lake build
   ```
   Confirm exit code `0` and **zero unexpected warnings** (no deprecation notices, no unused variables, no missing `module` warnings).
2. **Audit `sorry` occurrences**:
   ```bash
   grep -rn "\bsorry\b" PerfectNumber.lean PerfectNumber/
   ```
   Only the two open conjectures `PerfectNumber.no_odd_perfect` and `PerfectNumber.infinite_even_perfect` may contain `sorry`. Any other `sorry` is a failure.
3. **Audit axioms on every newly proved theorem**:
   Run an ephemeral check via `lake env lean --stdin`:
   ```bash
   lake env lean --stdin <<'EOF'
   import PerfectNumber
   #print axioms PerfectNumber.euclid_euler
   #print axioms PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes
   EOF
   ```
   Verify that only standard axioms appear (`propext`, `Classical.choice`, `Quot.sound`). Reject `sorryAx`, `Lean.ofReduceBool`, or custom axioms on proved results.
4. **Check Git hygiene**:
   ```bash
   git status
   ```
   Ensure `.lake/` and temporary files are not tracked, and use **Conventional Commits** (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`) when committing.
