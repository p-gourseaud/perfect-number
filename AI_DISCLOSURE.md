# Methodology & AI Assistance Disclosure

This project was developed by **Pierre Gourseaud** (AI Engineer, independent formalization researcher) with **substantial AI assistance** from large language models orchestrated in a closed loop against the Lean 4 compiler. In accordance with 2025–2026 academic transparency standards (COPE, ACM, Springer, arXiv, and the Lean community), this document explicitly discloses the tools used, the division of labor, the formal verification guarantees, and the remaining human-review responsibilities.

---

## 1. AI Tools & Orchestration Used

- **Primary reasoning model**: **Gemini 4 Neon (`xhigh` reasoning effort)** (Google DeepMind) for mathematical proof exploration, lemma decomposition, Lean `v4.37.0` / Mathlib formalization, counterexample script generation, and documentation translation.
- **Orchestration environment**: **Antigravity CLI** running specialized agent roles defined transparently in [`.agents/agents/`](.agents/agents/) (`proof-planner`, `math-strategist`, `computational-prober`, `lean-prover`, `proof-auditor`) and the historical sprint orchestration harness preserved in [`scripts/run_autonomous_teamwork.sh`](scripts/run_autonomous_teamwork.sh) (whose exploratory sprint state files are archived on Git tag `archive/pre-cleanup-v11`).
- **External formalizations audited (not modified)**: isolated Git submodules for `leanprover-community/riemann-hypothesis` and `openai/math` under [`external/`](external/AUDIT_EXTERNAL_PROOFS.md).

> **Authorship notice**: AI systems are tools and are **not** listed as authors or co-authors. Full responsibility for the repository structure, theorem statements, publication claims, and verification integrity rests with the human author (`Pierre Gourseaud`).

---

## 2. Human vs. AI Division of Labor

| Responsibility | Human Author (`Pierre Gourseaud`) | AI Agents (`Gemini 4 Neon xhigh` / Antigravity CLI) |
| :--- | :--- | :--- |
| **Problem scoping & invariants** | Defined the strict separation of `OddPerfect` / `EvenPerfect`, non-negotiable rules in [`AGENTS.md`](AGENTS.md), and protected signatures (`PerfectNumber/`, `Assumptions/`). | Operated strictly within those boundaries; forbidden from modifying protected conjecture statements or introducing axioms. |
| **Proof search & Lean coding** | Directed attack tracks, prioritized fronts, enforced sprint rotation, triggered cleanup/consolidation, and curated the final minimal publication library. | Generated proof sketches, Python/SymPy counterexample probes, Pocklington certificates, and atomic Lean 4 proof modules. |
| **Correctness verification** | Enforced deterministic kernel gating (`lake build`, `-DwarningAsError=true`, `#print axioms`), audited semantic pitfalls (`IMP-06`, `IMP-08`, `IMP-12`), and verified literature positioning. | Executed local checks and proposed patches; **no claim was accepted unless verified by the Lean `v4.37.0` kernel**. |
| **Documentation & translation** | Reviewed scope, honesty of open frontiers, and publication framing. | Drafted and translated documentation, literature cards, and Lean docstrings (with automated byte-for-byte Lean code invariance checks). |

---

## 3. What Is Machine-Verified vs. What Requires Human Review

In AI-assisted formalization, it is essential to separate **logical soundness** from **semantic fidelity**:

1. **Logical soundness — 100% machine-checked by the Lean `v4.37.0` kernel**:
   - Every proved theorem in the **289 core `.lean` files** (`441,736` lines, including **261 proof modules** in `strategy/Strategy/Proofs/` and **10 acyclic master synthesis hubs**) compiles cleanly under `lake build` (`8,865` jobs) with **0 `sorry`** (outside the two explicitly open conjectures `PerfectNumber.no_odd_perfect` and `PerfectNumber.infinite_even_perfect`), **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, and **0 `native_decide`**.
   - Every exported theorem (**1,240** key & master declarations audited via `#print axioms`, plus **196** modules checked with `-DwarningAsError=true`) depends exclusively on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
   - Anyone can reproduce the complete verification in one command via [`scripts/verify_all.sh`](scripts/verify_all.sh).

2. **Semantic fidelity — designed for fast human inspection**:
   - The Lean kernel checks that proofs match their formal types, **not** that a formal type matches a prose claim. To guard against accidental specification bugs or vacuous reductions discovered during development, the project enforces:
     - **Protected entry points**: [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean), [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean), [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean), and [`assumptions/Assumptions/`](assumptions/Assumptions/OddPerfect.lean) are short and directly readable.
     - **Explicit erratum logging (`IMP-08`)**: when an early statement (`Assumptions.LucaPomeranceRadicalStmt`) was discovered to have a reversed inequality direction relative to Luca–Pomerance (2010), it was explicitly documented rather than silently hidden, and the true upper bounds were proved separately in [`RadicalRegimeTight.lean`](strategy/Strategy/Proofs/RadicalRegimeTight.lean).
     - **Anti-tautological reduction discipline (`IMP-12`)**: every conditional reduction across [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean) through [`OvernightWallsBreakthroughSynthesis.lean`](strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean) fixes a single explicit bound `B : ℕ` or proves finiteness directly, never quantifying over `∀ B, GoalNoOddPerfectBelowStmt B`. Formally refuted shortcut conjectures (e.g. `MinimalJointRadicalException{2,3}`, `TruncatedVojtaHirzebruchStmt`, `SiegelTwoVarPowerCurveStmt`) are documented in [`docs/CURRENT_STATUS.md`](docs/CURRENT_STATUS.md#63-formally-refuted-hypotheses--permanent-anti-hallucination-guardrails-refuted--counterexample).
     - **Dual symbolic anti-spoof filter (`IMP-02`)**: key structural theorems are paired with concrete checks against both Descartes's odd spoof $198,585,576,189 = 22021 \cdot 3003^2$ and Voight's signed spoof $(-127) \cdot (3^2 \cdot 7 \cdot 11 \cdot 19)^2$.
     - **No hidden external axioms**: external conjectures (*abc*, `JointRadicalBoundStmt`, `TruncatedVojtaSigmaSurfaceStmt`, `UniformMordellHyperellipticTwistStmt`, GRH/ERH, etc.) are always passed explicitly as theorem hypotheses (`Assume...` / `...Stmt`), never asserted as global axioms.

Community review of the formal statements in [`docs/CURRENT_STATUS.md`](docs/CURRENT_STATUS.md), [`docs/THEOREM_INDEX.md`](docs/THEOREM_INDEX.md), [`assumptions/Assumptions/`](assumptions/Assumptions/ExternalConjectures.lean), and [`strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean`](strategy/Strategy/Proofs/OvernightWallsBreakthroughSynthesis.lean) is warmly welcomed; please open an issue if any semantic discrepancy is found.
