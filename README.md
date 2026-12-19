# perfect-number

Formalization in **Lean `v4.37.0`** + **Mathlib `v4.37.0`** of the theory of **perfect numbers** (`Nat.Perfect n`, i.e. $\sigma(n) = 2n$), structured around two strictly separated open conjectures:

1. **Nonexistence of odd perfect numbers** — [`PerfectNumber/OddPerfect.lean`](PerfectNumber/OddPerfect.lean):
   `PerfectNumber.no_odd_perfect : ∀ n : ℕ, Odd n → ¬ Nat.Perfect n`.
2. **Infinitude of even perfect numbers** — [`PerfectNumber/EvenPerfect.lean`](PerfectNumber/EvenPerfect.lean):
   `PerfectNumber.infinite_even_perfect` and its proven equivalence with the infinitude of Mersenne primes (`PerfectNumber.infinite_even_perfect_iff_infinite_mersenne_primes`).

The **Euclid–Euler theorem** characterizing even perfect numbers is fully proved in [`PerfectNumber/Basic.lean`](PerfectNumber/Basic.lean).

> **Formal transparency:** only the two open conjectures (`PerfectNumber/OddPerfect.lean:17` and `PerfectNumber/EvenPerfect.lean:71`) contain `sorry`. All **95 Lean files** in the core repository (**114,389 lines**, including **61 proof modules** in `strategy/Strategy/Proofs/`) compile with **0 `axiom`**, **0 `admit`**, **0 `unsafe`**, **0 `native_decide`**, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.

## Quick Verification (2 minutes)

```bash
lake exe cache get
lake build
```

Verify axiom purity on the master synthesis [`AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean):

```bash
lake env lean --stdin <<'EOF'
import Strategy
#print axioms Strategy.Proofs.odd_perfect_unconditional_master_summary
#print axioms Strategy.Proofs.no_odd_perfect_of_effective_abc_and_locks
#print axioms Strategy.Proofs.odd_perfect_bounded_of_joint_radical_and_five_locks
#print axioms Strategy.Proofs.global_captured_odd_perfect_finite_of_abc
EOF
```

## Key Formalized Results (0 `sorry`, standard axioms)

The single mathematical entry point to browse all theorems is **[`strategy/Strategy/Proofs/AssemblyStatus.lean`](strategy/Strategy/Proofs/AssemblyStatus.lean)** (6 named residual lock structures, 8 master theorems).

### 1. 100% Unconditional Results (Part 0, zero external conjectures)

| Domain | Key Result Proved in Lean 4 | Module |
| :--- | :--- | :--- |
| **Discharged classics** | Euclid–Euler, Euler (`p^α m^2`), Sylvester (`105 ∤ n`, `ω(n) ≥ 5`), Touchard, Dickson, Acquaah–Konyagin (`p < (3n)^{1/3}`), Nielsen (`n < 2^{4^ω}`) | [`assumptions/Assumptions/Proofs/`](assumptions/Assumptions/Proofs.lean) |
| **Kühnel & lower bounds** | Complete **`ω(n) ≥ 6`**, **`n ≥ 10^{17}`**, **`m ≥ 984,555`**, `15 · rad(m) ≤ m`, `Ω(n) ≥ 15` (`≥ 19` if `α ≥ 5`), Grün, `3 ∤ n ⇒ ω(n) ≥ 8` | [`OmegaSixComplete.lean`](strategy/Strategy/Proofs/OmegaSixComplete.lean), [`OmegaSixLowerBoundTight.lean`](strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean), [`GrunAndMinFac.lean`](strategy/Strategy/Proofs/GrunAndMinFac.lean) |
| **Tight radical regime** | **`2,621,440 · rad(n)^8 < n^5`** (odd), **`2^{21} · rad(n)^8 < n^5`** for **all perfect $n > 33,550,336$** (exact dual optimality), dichotomy $\mathrm{rad}(n)^{50} < n^{31} \lor 327 K^4 \mathrm{rad}(n)^8 < n^5$, and `α ≥ 5 ⇒ rad(n)^{50} < n^{31}` | [`RadicalRegimeTight.lean`](strategy/Strategy/Proofs/RadicalRegimeTight.lean), [`RadicalRegimeCore.lean`](strategy/Strategy/Proofs/RadicalRegimeCore.lean) |
| **Uniform exponents** | Unconditional exclusion of **10 uniform exponents** $e \in \{5, 10, 12, 16, 17, 25, 31, 34, 49, 62\}$ (Kanold / `ZMod`) + `e_q = 1` (Steuerwald) and even-exponent obstructions | [`KanoldUniformExponents.lean`](strategy/Strategy/Proofs/KanoldUniformExponents.lean), [`V2`](strategy/Strategy/Proofs/KanoldUniformExponentsV2.lean), [`V3`](strategy/Strategy/Proofs/KanoldUniformExponentsV3.lean), [`EvenExponentsTight.lean`](strategy/Strategy/Proofs/EvenExponentsTight.lean) |
| **Structural tooling** | `ω(n) + Ω(g) ≤ Ω(d) + 2`, `σ(t^{2e}) ≠ 3^a`, universal product miracle (`ω(d) = 3, q₀ = q_max`), `49 ∤ Φ₇`, Eisenstein descent in $\mathbb{Z}[\omega]$, dual `Padic.log` LTE criterion | [`LockCEoOneCore.lean`](strategy/Strategy/Proofs/LockCEoOneCore.lean), [`LockCOmegaThreeEoFourComplete.lean`](strategy/Strategy/Proofs/LockCOmegaThreeEoFourComplete.lean), [`EisensteinDescent.lean`](strategy/Strategy/Proofs/EisensteinDescent.lean), [`CyclotomicValuations.lean`](strategy/Strategy/Proofs/CyclotomicValuations.lean) |

### 2. Conditional Reductions under *abc* and `JointRadicalBound`

- **Part A (*abc* alone, 0 `Poly = 0` hypersurface, anti-`IMP-12`)** — `no_odd_perfect_of_effective_abc_and_locks`, `no_odd_perfect_of_nterm_abc_and_locks`, `odd_perfect_bounded_and_finite_of_baker_abc_and_locks`:
  - **100%** of the Dris narrow band ($m < p$), **100%** of $\alpha = 1 \land \omega(d) = 2$ ([`LockCOmegaTwoComplete.lean`](strategy/Strategy/Proofs/LockCOmegaTwoComplete.lean)), **100%** of $\alpha = 1 \land \omega(d) = 3 \land e_0 \in \{1, 4\}$ ([`LockCEoOneOmegaThreeB5Complete.lean`](strategy/Strategy/Proofs/LockCEoOneOmegaThreeB5Complete.lean), [`LockCOmegaThreeEoFourAllQ0Complete.lean`](strategy/Strategy/Proofs/LockCOmegaThreeEoFourAllQ0Complete.lean)), and **100%** of $9 \le \alpha \land p \equiv 2 \pmod 3$ ([`LockBProductMiracleAndVoletA.lean`](strategy/Strategy/Proofs/LockBProductMiracleAndVoletA.lean)) are closed under effective *abc* alone.
  - The problem is reduced to **6 flat residual locks** (`ResLockBNot3`, `ResLockBAlpha5`, `ResLockBAlphaGe17`, `ResLockCAlphaGe5`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) and a single finite bound `B`.
- **Part B (`JointRadicalBoundStmt` alone, 0 `Poly_plane`)** — `odd_perfect_bounded_of_joint_radical_and_five_locks`:
  - **`ResLockBAlpha5` is 100% eliminated** (`6 → 5` residual locks, [`LockBAlphaFiveJointRadical.lean`](strategy/Strategy/Proofs/LockBAlphaFiveJointRadical.lean)).
  - **100%** of $\omega(d) \le \max(K_d, 3)$ is closed for every $K_d \in \mathbb{N}$ (all $\alpha \ge 1, e_0 \ge 1, g \ge 1$, [`LockCEoOneAllKComplete.lean`](strategy/Strategy/Proofs/LockCEoOneAllKComplete.lean)): all 5 remaining residual locks satisfy $4 \le \omega(d)$ and $K_d < \omega(d)$ (as well as $K_p < |S_p|$ on both Lock `B` residuals).
- **Part C (`global_captured_odd_perfect_finite_of_abc`)**: unified finiteness of all captured regimes (0 `Poly = 0`) across all 4 *abc* variants.
- **Part D (`descartesSpoof_assembly_status_filter`)**: symbolic anti-spoof certification on $198,585,576,189 = 22021 \cdot 3003^2$.

### 3. What Remains Open (Honest Frontier)

The conjecture `PerfectNumber.no_odd_perfect` remains open. The irreducible residual obstructions identified are:
1. the unbounded regime $\omega(d) \to \infty$ and $|S_p| \to \infty$ (beyond any finite ceiling $K_d, K_p$);
2. the unavoidable presence of exceptional hypersurfaces `Poly = 0` for $k \ge 2$ in `JointRadicalBoundStmt` (proved as a black-box obstruction in [`LockCJointRadical.lean`](strategy/Strategy/Proofs/LockCJointRadical.lean));
3. under *abc* alone (Part A), the residuals `ω(d) = 3, e₀ ∈ {2, 3}` (including the unique $e_0 = 2$ survivor at $g = 1, q_0 = q_{\max}$) and the simultaneous growth of squarefree parts `s₀, s₁, s₂, sA, sB > S` in Lock B.

## Repository Architecture

```text
.
├── PerfectNumber.lean           # Root entry point
├── PerfectNumber/               # Basic (Euclid–Euler), OddPerfect (conjecture), EvenPerfect (conjecture + Mersenne)
├── assumptions/                 # Literature statements (...Stmt / Assume...) + discharged proofs (0 sorry)
├── strategy/                    # 5 tracks, 61 proof modules & flat synthesis AssemblyStatus.lean (0 sorry)
├── docs/LEAN4_GUIDE.md          # Lean 4.37 conventions, module system, and audit commands
├── literature/                  # Chronological literature review (DOIs, theorems, roadmap)
├── external/                    # Isolated Git submodules (RH/GRH, openai/math abc/HigherABC/ERH) + bridges & audit
├── scripts/                     # External verification (verify_external_proofs.sh) & swarm orchestration
├── AGENTS.md & .agents/         # Rules and configuration for specialized Lean 4 agents
├── lean-toolchain               # leanprover/lean4:v4.37.0
└── lakefile.toml                # Lake libraries: PerfectNumber, Assumptions, Strategy
```

## Documentation and External Verification

- **[`strategy/README.md`](strategy/README.md)**: detailed map of the 5 tracks, 61 modules, and 6 flat locks.
- **[`docs/LEAN4_GUIDE.md`](docs/LEAN4_GUIDE.md)**: Lean `v4.37.0` conventions, `module` system, guardrails, and audit commands.
- **[`literature/README.md`](literature/README.md)**: scientific review and DOI references.
- **[`external/AUDIT_EXTERNAL_PROOFS.md`](external/AUDIT_EXTERNAL_PROOFS.md)**: independent audit of external proofs (RH/GRH, ERH, *abc* & `HigherABC`):
  ```bash
  ./scripts/verify_external_proofs.sh --rh
  ./scripts/verify_external_proofs.sh --abc
  ./scripts/verify_external_proofs.sh --four-term --higher-abc
  ```
- **Pre-cleanup archive**: the full history of autonomous sprints and exploratory logs prior to publication cleanup is preserved on Git tag `archive/pre-cleanup-v11`.
