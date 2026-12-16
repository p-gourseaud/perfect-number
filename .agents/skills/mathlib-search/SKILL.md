---
name: mathlib-search
description: >-
  Runbook for searching definitions, theorems, and APIs in the local Mathlib v4.37.0
  checkout before writing new Lean 4 lemmas. Use when looking up Mathlib lemma names,
  checking signatures, or resolving deprecated API names.
---

# Mathlib Search

Use this skill to locate existing Mathlib `v4.37.0` declarations quickly instead of guessing names or reproving standard facts.

## Reference
- See [04-number-theory-mathlib.md](../../../docs/04-number-theory-mathlib.md) for the most common number-theory APIs used in this repository.

## Steps

1. **Search locally in `.lake/packages/mathlib/Mathlib/`**:
   Prefer targeted `grep` inside the relevant subfolder (`NumberTheory`, `Data/Nat`, `Algebra`, `Data/Set`) to stay fast:
   ```bash
   grep -rn "theorem .*sigma" .lake/packages/mathlib/Mathlib/NumberTheory/
   grep -rn "def Perfect " .lake/packages/mathlib/Mathlib/NumberTheory/
   grep -rn "factorization" .lake/packages/mathlib/Mathlib/Data/Nat/Factorization/ | head -n 40
   ```
2. **Inspect the exact signature and module path**:
   Read the matching lines directly in `.lake/packages/mathlib/Mathlib/...` so you import the most specific module (never `import Mathlib`).
3. **Verify a lemma's exact type without editing tracked files**:
   Run an ephemeral check with `lake env lean --stdin`:
   ```bash
   lake env lean --stdin <<'EOF'
   import Mathlib.NumberTheory.Divisors
   #check @Nat.perfect_iff_sum_divisors_eq_two_mul
   EOF
   ```
4. **Handle Mathlib `v4.37.0` renames & deprecations**:
   If `lake build` emits a deprecation hint (e.g., `Set.mem_setOf_eq` → `Set.mem_ofPred_eq`), immediately adopt the suggested replacement.
5. **Use tactic search only interactively**:
   You may temporarily test `exact?` or `apply?` via `lake env lean --stdin`, but never leave them in committed `.lean` files.
