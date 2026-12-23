# Theorem (Luca–Pomerance, 2010) — Upper Bound on the Radical of a Perfect Number

- **Date:** 2010 (strengthened in 2016 by Oleksiy Klurman)
- **Authors:** Florian Luca; Carl Pomerance (and Oleksiy Klurman, 2016)
- **Part:** Perfect numbers (even and odd) — upper bound on the radical $\operatorname{rad}(N)$
- **Status in this Lean repository:** **True upper bound proved unconditionally** in [RadicalRegimeEightThirteenths.lean](../strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean) (**odd perfect $8/13$ bounds**: `odd_perfect_radical_pow_thirteen_lt_pow_eight`: $\operatorname{rad}(N)^{13} < N^8$ without $N \ge 10^{17}$, `odd_perfect_radical_pow_thirteen_tight`: $2^{21}\operatorname{rad}(N)^{13} < N^8$, and `odd_perfect_radical_pow_eight_upgraded`: $3{,}000{,}000\,\operatorname{rad}(N)^8 < N^5$), [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean) (`luca_pomerance_perfect_radical_bound`: $\operatorname{rad}(N)^{26} < 2^{26} N^{17}$, `luca_pomerance_odd_perfect_radical_bound`: $\operatorname{rad}(N)^{26} < N^{17}$, **Klurman 2016** `klurman_perfect_radical_bound`: $\operatorname{rad}(N)^{14} < 2^{14} N^9$ and `klurman_odd_perfect_radical_bound`: $\operatorname{rad}(N)^{14} < N^9$, plus the Palomar-verified $5/8$ bounds `odd_perfect_radical_pow_eight_tight_v4`: $2{,}621{,}440\,\operatorname{rad}(N)^8 < N^5$ and `perfect_radical_pow_eight_tight_v4_all_perfect`: $2^{21}\operatorname{rad}(N)^8 < N^5$ for all perfect $N > 33{,}550{,}336$), and [RadicalRegimeCore.lean](../strategy/Strategy/Proofs/RadicalRegimeCore.lean) (`even_perfect_radical_sq_lt_eight_mul`: $\operatorname{rad}(N)^2 < 8N$ for even perfect $N$, 0 `sorry`).
  > **⚠️ Important erratum (`IMP-08`):** The earlier statement `Assumptions.LucaPomeranceRadicalStmt` (`8 * n < (radical n) ^ 3`) in [OddPerfect.lean](../assumptions/Assumptions/OddPerfect.lean) **reversed** the direction of the Luca–Pomerance (2010) theorem: a lower bound $8 N < \operatorname{rad}(N)^3$ is in fact a **major open problem** (it would imply $8 p^{\alpha - 3} < m$). The existing signature is kept intact out of integrity discipline (`AGENTS.md`), but must not be confused with the 2010 theorem.

---

## Description

The **radical** (or squarefree kernel) of an integer $N \ge 1$ is defined by $\operatorname{rad}(N) = \prod_{p \mid N} p$. In this paper, Florian Luca and Carl Pomerance prove a **nontrivial upper bound** on $\operatorname{rad}(N)$ for every perfect number $N$: $\operatorname{rad}(N) < 2 N^{17/26}$. The asymptotic exponent was subsequently improved to $9/14$ by Oleksiy Klurman (2016) and crossed the $3/5$ threshold in December 2026 via Bradley Arthur Taylor's Lean 4-verified bound $\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}$ ($73/122 \approx 0.59836$; see [2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md](2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md)). In parallel, [RadicalRegimeEightThirteenths.lean](../strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean) breaks the $5/8$ odd-perfect barrier down to $8/13 \approx 0.61538$ ($\operatorname{rad}(N)^{13} < N^8$ without $N \ge 10^{17}$, and $2^{21}\operatorname{rad}(N)^{13} < N^8$, strictly improving Taylor's bound up to $N = 2^{1303199/27} \approx 10^{14529.70}$), while [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean) proves the all-perfect $5/8$ bound with exact dual optimality at $N = 33,550,336$: $2^{21}\operatorname{rad}(N)^8 < N^5$ for all perfect $N > 33,550,336$.

**Strategic exploitability (connection to the spoof barrier):**
- Unlike purely multiplicative arguments on $\tilde{\sigma}$ that fail against spoofs ([2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md)), the proof of Luca–Pomerance / Klurman exploits the **actual primality** of the Euler prime $p$ in the case $\alpha = 1$ (the formal factorization of Descartes's spoof violates these radical inequalities, certified by `descartesSpoof_radical_regime_tight_v4_filter` in [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean)).
- Coupled with the **effective *abc* conjecture** ([2026_OpenAI_abc-Conjecture-ERH-Lean4.md](2026_OpenAI_abc-Conjecture-ERH-Lean4.md)), any strong upper bound on $\operatorname{rad}(N)$ (in particular $\operatorname{rad}(N)^{12} < 4 N^7$ in the Dris narrow band, proved in [DrisNarrowBandABC.lean](../strategy/Strategy/Proofs/DrisNarrowBandABC.lean)) provides powerful leverage against regimes with a large Euler prime.

---

## Formal Statement (LaTeX)

Let $\operatorname{rad}(N) = \prod_{p \mid N} p$ be the radical of $N$.

**Luca–Pomerance Theorem (2010, Proposition 1):** For every perfect number $N$ (even or odd):
$$
\operatorname{rad}(N) < 2\, N^{17/26}
\qquad \Longleftrightarrow \qquad
\operatorname{rad}(N)^{26} < 2^{26}\, N^{17}.
$$

**Klurman's Strengthening (2016):** For every perfect number $N$, Klurman proves the asymptotic bound
$$
\operatorname{rad}(N) \ll N^{9/14}
$$
with an implicit constant. In [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean), we derive the explicit-constant corollaries $\operatorname{rad}(N)^{14} < 2^{14}\, N^9$ (for all perfect $N$) and $\operatorname{rad}(N)^{14} < N^9$ (for odd perfect $N$) directly from our tighter $5/8$ bound.

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form), [2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md](2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md) ($P_1(N)^3 < 3N$), [1888_Sylvester_Odd-Perfect-Prime-Factors.md](1888_Sylvester_Odd-Perfect-Prime-Factors.md) ($\omega(N) \ge 5$).
- **Downstream results:** [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean) (exporting `luca_pomerance_perfect_radical_bound`, `klurman_perfect_radical_bound`, and the optimal-constant $5/8$ bounds), [RadicalRegimeCore.lean](../strategy/Strategy/Proofs/RadicalRegimeCore.lean), and [DrisNarrowBandABC.lean](../strategy/Strategy/Proofs/DrisNarrowBandABC.lean) ($\operatorname{rad}(N)^{12} < 4 N^7$ and effective finiteness of the regime $m < p$ under *abc*).

---

## Bibliographic References

1. Luca, F., & Pomerance, C. (2010). On the radical of a perfect number. *New York Journal of Mathematics*, 16, 23–30. URL: <https://nyjm.albany.edu/j/2010/16-3.html>
2. Klurman, O. (2016). Radical of perfect numbers and perfect numbers among polynomial values. *International Journal of Number Theory*, 12(3), 585–591. DOI: <https://doi.org/10.1142/S1793042116500378>
3. Taylor, B. A. (2026, December). *A radical bound below three fifths for perfect numbers*. Hexagon preprint `hexagon:2612.01892v1` (Lean 4 formalization, $\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}$). DOI: <https://doi.org/10.5281/zenodo.25171201>; GitHub: <https://github.com/batchatco/opn-radical-threshold>. See [2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md](2026_Taylor_Radical-Bound-Below-Three-Fifths-Lean4.md).
