# Literature Review — The Perfect Number Problem

This literature review catalogs the major established scientific results on **perfect numbers** ($\sigma(n) = 2n$) as well as **recent advances (October–December 2026) in AI-assisted formal proof in Lean 4**, evaluates their **applicability** to resolving the repository's two open conjectures (`PerfectNumber.no_odd_perfect` and `PerfectNumber.infinite_even_perfect`), and traces the **proof dependency chain** with verified references (DOIs, official archives, Lean 4 repositories).

---

## 1. What Has Been Discovered So Far?

### A. Classical and Contemporary Results on Perfect Numbers (17 notes)

| Note | Date | Author(s) | Main Result | Scope | Lean Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md) | c. 300 BCE / 1747 | Euclid, Euler | $n$ even perfect $\iff n = 2^{p-1}(2^p - 1)$ with $2^p - 1 \in \mathbb{P}$ | Even | **Proved** (`Basic.lean`) |
| [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) | 1747 (pub. 1849) | Euler | Form $N = p^\alpha m^2$, $p \equiv \alpha \equiv 1 \pmod 4$ | Odd | **Proved** (`Assumptions.Proofs.Euler`) |
| [1878_Lucas-Lehmer_Mersenne-Primality-Test.md](1878_Lucas-Lehmer_Mersenne-Primality-Test.md) | 1878 / 1930 | Lucas, Lehmer | Deterministic primality test for $M_p = 2^p - 1$ | Even | In Mathlib |
| [1888_Sylvester_Odd-Perfect-Prime-Factors.md](1888_Sylvester_Odd-Perfect-Prime-Factors.md) | 1888 | Sylvester | $105 \nmid N$ and $\omega(N) \ge 5$ *(extended to $\omega(N) \ge 6$ by Kühnel 1950)* | Odd | **Proved** (`Sylvester`, `SylvesterOmega` & `Strategy.Proofs.OmegaSixComplete.kuhnel_omega_ge_six`) |
| [1913_Dickson_Odd-Perfect-Finiteness.md](1913_Dickson_Odd-Perfect-Finiteness.md) | 1913 | Dickson | Finiteness of odd perfect numbers with fixed $\omega(N) = k$ | Odd | **Proved** (`Assumptions.Proofs.Dickson`) |
| [1953_Touchard-Holdener_Odd-Perfect-Congruences.md](1953_Touchard-Holdener_Odd-Perfect-Congruences.md) | 1953 / 2002 | Touchard, Holdener | $N \equiv 1 \pmod{12}$ or $N \equiv 9 \pmod{36}$ | Odd | **Proved** (`Assumptions.Proofs.Touchard`) |
| [1957_Hornfeck-Wirsing_Perfect-Number-Density.md](1957_Hornfeck-Wirsing_Perfect-Number-Density.md) | 1957 / 1959 | Hornfeck, Wirsing | Density $V(x) \le x^{c / \log\log x}$ (zero density) | Density | **Proved** (`Assumptions.Proofs.HornfeckWirsing`) |
| [1983_Wagstaff_Mersenne-Prime-Heuristic.md](1983_Wagstaff_Mersenne-Prime-Heuristic.md) | 1983 | Wagstaff | *Conjecture*: $\sim \frac{e^\gamma}{\ln 2}\ln x$ Mersenne primes | Even | Heuristic conjecture |
| [1988_Silverman_Wieferich-and-abc-Conjecture.md](1988_Silverman_Wieferich-and-abc-Conjecture.md) | 1988 | Silverman | *abc* $\implies$ infinitely many non-Wieferich primes ($2^{p-1} \not\equiv 1 \pmod{p^2}$) | Even (*abc* bridge) | **Proved** (`Assumptions.Proofs.Silverman`, cond. on *abc*) |
| [1999_Iannucci_Prime-Factor-Bounds-P2-P3.md](1999_Iannucci_Prime-Factor-Bounds-P2-P3.md) | 1999 / 2000 | Iannucci | $P_2(N) > 10^4$ and $P_3(N) > 100$ | Odd | Computational |
| [2003_Nielsen_Upper-Bound-omega.md](2003_Nielsen_Upper-Bound-omega.md) | 2003 | Nielsen | Effective upper bound $N < 2^{4^{\omega(N)}}$ | Odd | **Proved** (`Assumptions.Proofs.Nielsen`) |
| [2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md) | 2008 | Goto, Ohno | Largest prime factor $P_1(N) > 10^8$ | Odd | Computational |
| [2010_Luca-Pomerance_Perfect-Number-Radical.md](2010_Luca-Pomerance_Perfect-Number-Radical.md) | 2010 / 2016 | Luca, Pomerance (+ Klurman) | Upper bound $\operatorname{rad}(N) < 2 N^{17/26}$, Klurman $\operatorname{rad}(N) \ll N^{9/14}$ *(superseded asymptotically by Taylor Dec. 2026: $73/122 < 3/5$)* | Odd & Even | **Proved** (explicit optimal-constant $5/8$ bound $2^{21}\operatorname{rad}(N)^8 < N^5$ in **`RadicalRegimeTight`**, erratum `IMP-08`) |
| [2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md](2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md) | 2012 | Acquaah, Konyagin | Upper bound $P_1(N) < (3N)^{1/3}$ | Odd | **Proved** (`Assumptions.Proofs.AcquaahKonyagin`) |
| [2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md) | 2012 | Ochem, Rao | $N > 10^{1500}$, $\Omega(N) \ge 101$, $\max p^a > 10^{62}$ | Odd | Computational *(bounds $N \ge 10^{17}$ & $\Omega \ge 15$ proved in `OmegaSixLowerBoundTight` / `AssemblyStatus`)* |
| [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) | 2015 | Nielsen | Minimum number of distinct prime factors $\omega(N) \ge 10$ | Odd | Computational |
| [2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md) | 2022 | Andersen, Nielsen et al. | 21 odd *spoof* factorizations ($k < 7$) and obstruction barrier | Odd | Obstruction |

### B. Recent AI + Lean 4 Advances & Cross-Cutting Analysis (October–December 2026, 5 notes)

| Note | Date | Author(s) / Lab | Main Result | Validation Status (as of Dec. 20, 2026) |
| :--- | :--- | :--- | :--- | :--- |
| [2026_DeepMind_AlphaProof-Nexus-Erdos-Lean4.md](2026_DeepMind_AlphaProof-Nexus-Erdos-Lean4.md) | Oct. 2026 | Google DeepMind | 9 open Erdős problems solved and verified in Lean 4 (*Science*) | **Validated** (peer-reviewed + Lean 4) |
| [2026_Alpoge-Anthropic_Riemann-Hypothesis-GRH-Lean4.md](2026_Alpoge-Anthropic_Riemann-Hypothesis-GRH-Lean4.md) | Nov. 2026 | Levent Alpöge (Anthropic / Claude) | Lean 4 proof (condensed `490k`-line `v4.37.0` edition) of RH and GRH for Dirichlet $L$-functions | **Confirmed by Lean FRO & Mathlib** (0 `sorry`, verified bridge `CheckRH_GRH.lean`); human review ongoing |
| [2026_OpenAI_abc-Conjecture-ERH-Lean4.md](2026_OpenAI_abc-Conjecture-ERH-Lean4.md) | Dec. 12, 2026 | OpenAI (`openai/math`) | 12 preprints + >4.5M lines of Lean 4 (`v4.34.1`): **effective *abc* conjecture, `MinimalFourTermException`, `SharpHigherABC`** (Family 383), **ERH** (Family 384), Schanuel | **100% compiled locally from source** (`CheckABC`, `CheckHigherABC` `k=4`, `CheckERH`, 0 `sorry`); ⚠️ **human semantic audit (*specification gap*) ongoing** |
| [2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md](2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md) | Dec. 2026 | Bradley Arthur Taylor | Unconditional radical bound $\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}$ ($73/122 < 3/5$) verified in Lean 4 + degree-5 *abc* corollary | **Standalone Lean 4 formalization** (best known asymptotic exponent; complements our optimal-constant $2^{21}\operatorname{rad}(N)^8 < N^5$ bound) |
| [2026_Analysis-RH-abc-Techniques-for-OddPerfect.md](2026_Analysis-RH-abc-Techniques-for-OddPerfect.md) | Dec. 18, 2026 | `perfect-number` project (internal audit) | **Cross-cutting analysis of the RH & *abc* Lean code**: intermediate theorems (`JointRadicalBound`, `PadicLogarithms`, `GaussValuation`, `ImaginaryQuadraticField`, `AlgHeight`), tactics (`HasLogBound`/`scale_arith`, `Speed.lean`), and dead ends relative to the 6 locks of `OddPerfect` | **Verified directly in the sources** (`406bf42` & `d8a83e9`) |

---

## 2. Proof Chain and Dependencies

```mermaid
flowchart TD
    T01["1849. Euclid–Euler (c. 300 BCE / 1747)"]
    T02["1849. Euler's Form (1747)"]
    T03["1878. Lucas–Lehmer"]
    T04["1888. Sylvester"]
    T05["1913. Dickson"]
    T06["1953. Touchard / Holdener"]
    T07["1957. Hornfeck–Wirsing"]
    T08["1983. Wagstaff (Conjecture)"]
    SILV["1988. Silverman (abc -> non-Wieferich)"]
    T09["1999. Iannucci"]
    T10["2003. Nielsen (N < 2^(4^k))"]
    T11["2008. Goto–Ohno"]
    LP["2010. Luca–Pomerance (rad(N))"]
    T12["2012. Ochem–Rao"]
    T13["2012. Acquaah–Konyagin"]
    T14["2015. Nielsen (ω(N) ≥ 10)"]
    T15["2022. Andersen et al. (Spoofs)"]
    AI_AP["2026. DeepMind AlphaProof Nexus"]
    AI_RH["2026. Alpöge / Anthropic (RH & GRH)"]
    AI_ABC["2026. OpenAI (Effective abc & ERH)"]

    T01 --> T03
    T01 --> T08
    T02 --> T04
    T02 --> T05
    T02 --> T06
    T02 --> T09
    T02 --> T11
    T02 --> LP
    T02 --> T12
    T02 --> T13
    T04 --> T14
    T05 --> T10
    T09 --> T11
    T10 --> T14
    T11 --> T12
    T14 --> T15
    AI_ABC --> SILV
    AI_ABC --> LP
    SILV --> T01
    AI_ABC -. "breaks spoof symmetry" .-> T15
    AI_RH -. "effective cyclotomic bounds" .-> T02
    AI_AP -. "closed-loop Lean 4 method" .-> T02
```

---

## 3. Can These Results Solve the Problem? (Classical State of the Art)

### Part A — Nonexistence of Odd Perfect Numbers (`PerfectNumber.no_odd_perfect`)

**Honest assessment: classical results alone are not yet sufficient to settle the conjecture.**

Three centuries of research have accumulated an impressive "funnel" of necessary conditions ($N > 10^{1500}$, $\omega(N) \ge 10$, $\Omega(N) \ge 101$, $P_1(N) > 10^8$, $P_2(N) > 10^4$, $P_3(N) > 100$, $P_1(N) < (3N)^{1/3}$, $N \equiv 1 \pmod{12}$ or $9 \pmod{36}$). Yet two fundamental obstacles remain:

1. **No global contradiction between lower and upper bounds**: *factor-chain* methods (Iannucci, Goto–Ohno, Ochem–Rao, Nielsen) eliminate finite trees, but the space of admissible factorizations grows with $\omega(N)$ ($N < 2^{4^{\omega(N)}}$).
2. **The "spoof" number barrier** ([2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md)): there exist 21 nontrivial primitive odd *spoof* factorizations with fewer than 7 bases (starting with Descartes's example, $3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$) that satisfy $\tilde{\sigma}(F) = 2F$ as well as nearly all known multiplicative constraints. Consequently, no proof relying solely on the formal multiplicativity of $\sigma$ and local congruences can establish `no_odd_perfect`.

### Part B — Infinitude of Even Perfect Numbers (`PerfectNumber.infinite_even_perfect`)

The Euclid–Euler theorem ([1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md)) provides an **exact** reduction to the infinitude of Mersenne primes $2^p - 1$. The Lucas–Lehmer test ([1878_Lucas-Lehmer_Mersenne-Primality-Test.md](1878_Lucas-Lehmer_Mersenne-Primality-Test.md)) certifies giant exponents (52 known), and Wagstaff's heuristic ([1983_Wagstaff_Mersenne-Prime-Heuristic.md](1983_Wagstaff_Mersenne-Prime-Heuristic.md)) predicts $\sim \frac{e^\gamma}{\ln 2}\ln x$ Mersenne primes with exponent $p \le x$, yet the sequence $(2^p - 1)$ remains **exponentially sparse** for classical sieve methods.

---

## 4. AI + Lean 4 Advances (Late 2026): Real Impact on Our Two Proofs

The breakthroughs of October–December 2026 change the landscape on two fronts — **without automatically resolving our two conjectures**:

1. **Effective *abc* conjecture (`openai/math`, Dec. 12, 2026) — the most promising lever for `no_odd_perfect`**:
   - **Why *abc* is strategic:** unlike purely multiplicative methods blocked by *spoofs*, the *abc* conjecture involves the **true radical** $\operatorname{rad}(abc)$ (the product of the *true* distinct prime factors). Combined with bounds on $\operatorname{rad}(N)$ ([2010_Luca-Pomerance_Perfect-Number-Radical.md](2010_Luca-Pomerance_Perfect-Number-Radical.md)) and the exponential equations arising from $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$, an **effective** version of *abc* is one of the few theoretical tools capable of fundamentally distinguishing a genuine prime from a *spoof* pseudo-factor.
   - **Limitation for `infinite_even_perfect`:** via [1988_Silverman_Wieferich-and-abc-Conjecture.md](1988_Silverman_Wieferich-and-abc-Conjecture.md), *abc* guarantees infinitely many non-Wieferich primes in base $2$ and a large squarefree part for $2^p - 1$, but **does not suffice** to prove that $2^p - 1$ is prime infinitely often.
   - **Mandatory caution:** although Andrew Sutherland (MIT) confirmed Lean 4 compilation with zero `sorry`, human review of the exact fidelity of the definitions is still ongoing as of December 20, 2026. Do not import an unverified *abc* axiom into our final proofs.
2. **RH / GRH verified in Lean 4 (Alpöge / Anthropic, Nov. 2026):**
   - Officially confirmed by the Lean FRO & Mathlib Initiative (0 `sorry`, standard axioms). GRH yields effective bounds on the least prime in an arithmetic progression (useful for cyclotomic divisors of $\sigma(p^a)$) and implies Artin's conjecture on the multiplicative orders of $2 \pmod q$, but directly resolves neither `no_odd_perfect` nor `infinite_even_perfect`.
3. **AlphaProof Nexus methodology (*Science*, Oct. 2026):**
   - Demonstrates that systematic closed-loop search against the Lean 4 kernel can solve and certify nontrivial open lemmas. This methodology is directly applicable to formalizing the priority milestones below.

---

## 5. Formalization Status & Remaining Open Frontiers

All initial milestones targeted by this literature review have been **formalized and machine-checked in Lean `v4.37.0`** (full mapping in [`docs/THEOREM_INDEX.md`](../docs/THEOREM_INDEX.md)):

1. **Completed algebraic foundations & classical theorems (`PerfectNumber/` & `assumptions/Assumptions/Proofs/`):**
   - **Even perfect numbers & universal properties**: Euclid–Euler (`Basic.lean`), equivalence with Mersenne primes, triangular form, last digit `6`/`8`, congruence `≡ 1 (mod 9)` for $n > 6$, sum of consecutive odd cubes, certified examples `6`, `28`, `496`, `8128`, `33550336`, `¬ IsSquare n`, `∑ 1/d = 2`, and `¬ IsPrimePow n`.
   - **Classical odd perfect theorems**: Euler's form, Touchard–Holdener congruence, Sylvester ($105 \nmid N$, $\omega(N) \ge 5$), Dickson finiteness, Nielsen ($N < 2^{4^{\omega(N)}}$), Acquaah–Konyagin ($P_1(N) < (3N)^{1/3}$), Hornfeck–Wirsing zero density, and Silverman (*abc* $\implies$ non-Wieferich primes).
2. **Completed unconditional structural & radical results (`strategy/Strategy/Proofs/`):**
   - Kühnel ($\omega(N) \ge 6$), explicit lower bounds ($N \ge 10^{17}$, $m \ge 984{,}555$, $\Omega(N) \ge 15$), Servais–Grün–Perisastri–Norton, Zelinsky–Roberts, 16 uniform exponents (Steuerwald, Kanold, Brauer, McDaniel, Hagis–McDaniel), and named Luca–Pomerance (2010), Klurman (2016), and optimal-constant $5/8$ radical bounds ($2^{21}\operatorname{rad}(N)^8 < N^5$ for all perfect $N > 33{,}550{,}336$).
3. **Completed conditional reductions & remaining open frontiers ([`strategy/README.md`](../strategy/README.md)):**
   - Complete closure of the Dris narrow band ($m < p$), $\alpha = 1 \land \omega(d) = 2$, $\alpha = 1 \land \omega(d) = 3 \land e_0 \in \{1, 4\}$, and $9 \le \alpha \land p \equiv 2 \pmod 3$ under effective *abc* alone, plus elimination of `ResLockBAlpha5` and arbitrary bounded $\omega(d) \le K_d$ under `JointRadicalBoundStmt`.
   - **Open frontiers**: the asymptotic unbounded regime $\omega(d), |S_p| \to \infty$, the unavoidable exceptional hypersurface `Poly = 0` for $k \ge 2$ in `JointRadicalBoundStmt`, and (on the even side) the infinitude of Mersenne primes.
