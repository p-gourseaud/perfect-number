# Theorem 13 — Acquaah–Konyagin Upper Bound on the Largest Prime Factor

- **Date:** 2012
- **Authors:** Peter Acquaah; Sergei Konyagin
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.acquaah_konyagin_upper_bound` and `instance : AssumeAcquaahKonyaginUpperBound` in [AcquaahKonyagin.lean](../assumptions/Assumptions/Proofs/AcquaahKonyagin.lean), 0 `sorry`)

---

## Description

Whereas most work seeks *lower* bounds on the prime factors of an odd perfect number, Acquaah and Konyagin prove a remarkably simple and elegant **upper bound** on the largest prime factor $P_1(N)$ in terms of $N$: $P_1(N) < (3N)^{1/3}$.

The proof—only four pages long and completely elementary (without computer assistance)—distinguishes two cases depending on whether or not $P_1(N)$ is the Euler prime $p$ in the decomposition $N = p^\alpha m^2$ ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)), and exploits sharp estimates on the divisibility of $\sigma(N) = 2N$ combined with the condition $p \nmid m$.

**Exploitability:** An excellent candidate for a complete formalization in Lean 4 within `PerfectNumber/OddPerfect.lean` (after Euler's form [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)). It is also an example of a purely structural approach (upper bound on $P_1(N)$) complementing lower bounds such as Goto–Ohno ([2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md)).

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then its largest prime factor } P_1(N) \text{ satisfies:}
$$

$$
P_1(N) < (3N)^{1/3}.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form $N = p^\alpha m^2$).
- **Downstream results:** Subsequent refinements of upper bounds on prime-power components (e.g., $p^\alpha$, $P_2(N)$, $P_3(N)$) in terms of $N$.

---

## Bibliographic Reference

- Acquaah, P., & Konyagin, S. (2012). On prime factors of odd perfect numbers. *International Journal of Number Theory*, 8(6), 1537–1540. DOI: <https://doi.org/10.1142/S1793042112500935>
