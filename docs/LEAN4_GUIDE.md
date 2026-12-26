# Lean 4 & Verification Guide (`v4.37.0`)

This guide summarizes the essential conventions, known pitfalls, and audit commands for compiling and extending `perfect-number` under **Lean `v4.37.0`** + **Mathlib `v4.37.0`**.

## 1. Installation and Compilation

Install [elan](https://github.com/leanprover/elan) (automatically reads `lean-toolchain` = `leanprover/lean4:v4.37.0`), then run:

```bash
lake exe cache get                                                                                # Download precompiled Mathlib cache
./scripts/verify_all.sh                                                                           # Complete one-command verification suite
lake build                                                                                        # Full compilation (~8,865 jobs)
lake build Strategy.Proofs.OvernightWallsBreakthroughSynthesis                                    # Targeted build of a single module
lake env lean -DwarningAsError=true strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean
```

## 2. Lean `v4.37.0` `module` System & Practical Pitfalls

Every `.lean` file in the project follows four strict rules:

1. Starts with `module`.
2. Declares targeted `public import` / `import` statements (**never** `import Mathlib`).
3. Wraps exported declarations inside `public section`.
4. Marks `@[expose]` any `def` meant to be unfolded outside its module (`structure` declarations inside `public section` are already visible).

**Known Lean `v4.37.0` & tooling pitfalls:**
- `grind` over `ℝ` fails on large numeric literals (`> 1000`); prefer `nlinarith`, `positivity`, `norm_num`, or `LogScaleBounds` (`HasLogBound` + `IntervalDyadicReal`).
- Passing `> 1,100` `#print axioms` output lines via a single shell CLI argument hits Linux `E2BIG` (`128 KiB` `MAX_ARG_STRLEN`); [`scripts/verify_all.sh`](../scripts/verify_all.sh) writes `#print axioms` output to a temporary file (`mktemp` + `trap`).
- Never leave interactive tactics (`exact?`, `apply?`, `simp?`, `#check`) or non-terminal bare `simp` calls in committed code.

## 3. Mathematical Integrity & Guardrails

- **Protected signatures**: never modify or weaken `PerfectNumber.no_odd_perfect`, `PerfectNumber.infinite_even_perfect`, or any `...Stmt` statement in `assumptions/` and `strategy/Strategy/*Track.lean`.
- **No forbidden primitives**: zero `axiom`, zero `admit`, zero `unsafe`, zero `native_decide`. Only the two open conjectures ([`PerfectNumber/OddPerfect.lean:17`](../PerfectNumber/OddPerfect.lean#L17) and [`PerfectNumber/EvenPerfect.lean:364`](../PerfectNumber/EvenPerfect.lean#L364)) contain `sorry`.
- **Typeclass hygiene (`IMP-06`)**: no new global `instance` in advanced proof modules; all conditional hypotheses (`EffectiveABC`, `JointRadicalBoundStmt`, `TruncatedVojtaSigmaSurfaceStmt`, `UniformMordellHyperellipticTwistStmt`, GRH/ERH, etc.) are passed explicitly as theorem parameters.
- **Semantic fidelity (`IMP-12`)**: every conditional reduction to `OddPerfectTarget` fixes a **single** explicit bound `B : ℕ` (`GoalNoOddPerfectBelowStmt B`) or directly proves `(∃ B, ∀ n, ... → n < B) ∧ {...}.Finite`.
- **Dual anti-spoof filter (`IMP-02`)**: every structural claim about odd perfect numbers is tested symbolically against Descartes's odd spoof $198,585,576,189 = 22021 \cdot 3003^2$ (`descartesSpoof`) and, where relevant, Voight's signed spoof $(-127) \cdot (3^2 \cdot 7 \cdot 11 \cdot 19)^2$.
- **Zero warnings**: check every modified file with `lake env lean -DwarningAsError=true`.

## 4. Rigor Audit

### Recommended: One-Command Full Audit

```bash
./scripts/verify_all.sh
```

Verifies in a single pass:
1. Full `lake build` (`8,865` jobs);
2. Strict `-DwarningAsError=true` compilation across **196** core & breakthrough modules;
3. Code-only forbidden-primitive scan across all **289** core `.lean` files (`0` forbidden primitives, strictly `2` open-conjecture `sorry`s);
4. `#print axioms` purity across **1,240** key & master declarations (strictly `⊆ [propext, Classical.choice, Quot.sound]`);
5. Shell syntax verification (`bash -n`).

### Manual Checks (Quick Snippets)

```bash
# Forbidden-primitive scan
grep -rnE '\b(sorry|axiom|admit|unsafe|native_decide)\b' \
  PerfectNumber.lean PerfectNumber/ assumptions/ strategy/

# Spot-check #print axioms on capstone synthesis hubs
lake env lean --stdin <<'EOF'
import PerfectNumber
import Assumptions
import Strategy
#print axioms PerfectNumber.euclid_euler
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_five_locks
#print axioms Strategy.Proofs.odd_perfect_radical_pow_62_lt_pow_37
#print axioms Strategy.Proofs.dris_narrow_band_world_record_10_pow_3759
#print axioms Strategy.Proofs.super_norton_concentration_unconditional
#print axioms Strategy.Proofs.overnight_global_zero_poly_prime_corridor_three_tenths_and_subpoly_two_thirds
#print axioms Strategy.Proofs.overnight_zero_grh_super_norton_and_all_alpha_lock_c_flat_upgrade
#print axioms Strategy.Proofs.even_perfect_unconditional_master
EOF
```

### External Proofs (`external/`)

External formalizations (RH/GRH, ERH, *abc* / `JointRadicalBound`) are isolated as Git submodules under `external/` and audited separately via [`scripts/verify_external_proofs.sh`](../scripts/verify_external_proofs.sh) (details in [`external/AUDIT_EXTERNAL_PROOFS.md`](../external/AUDIT_EXTERNAL_PROOFS.md)).
