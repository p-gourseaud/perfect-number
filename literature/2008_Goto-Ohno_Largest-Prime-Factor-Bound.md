# Theorem 11 — Goto–Ohno Bound on the Largest Prime Factor ($P_1(N) > 10^8$)

- **Date:** 2008
- **Authors:** Takeshi Goto; Yasuo Ohno
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** Not formalized (computer-assisted proof)

---

## Description

Goto and Ohno prove that the largest prime factor $P_1(N)$ of any odd perfect number $N$ is strictly greater than $10^8$ (improving the earlier bound $P_1(N) > 10^7$ of Jenkins, 2003).

The proof combines Euler's form ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)), properties of cyclotomic polynomials dividing $\sigma(q^{2a})$, and a systematic tree search that eliminates every prime candidate $p < 10^8$ as a possible largest prime factor.

**Exploitability:** This bound is a critical hypothesis used by Ochem and Rao ([2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md)) to push the lower bound on $N$ beyond $10^{1500}$. However, raising the lower bound on $P_1(N)$ indefinitely can never by itself prove the nonexistence of $N$ without a contradicting upper bound.

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then its largest prime factor } P_1(N) \text{ satisfies:}
$$

$$
P_1(N) > 10^8.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form), [1999_Iannucci_Prime-Factor-Bounds-P2-P3.md](1999_Iannucci_Prime-Factor-Bounds-P2-P3.md) (Iannucci, bounds on $P_2$ and $P_3$).
- **Downstream results:** [2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md) (Ochem–Rao, $N > 10^{1500}$ and $\Omega(N) \ge 101$).

---

## Bibliographic Reference

- Goto, T., & Ohno, Y. (2008). Odd perfect numbers have a prime factor exceeding $10^8$. *Mathematics of Computation*, 77(263), 1859–1868. DOI: <https://doi.org/10.1090/S0025-5718-08-02050-4>
