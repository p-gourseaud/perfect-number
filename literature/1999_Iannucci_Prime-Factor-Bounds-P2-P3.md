# Theorem 09 — Iannucci's Bounds on the Second and Third Largest Prime Factors

- **Date:** 1999 (second largest prime factor); 2000 (third largest prime factor)
- **Author:** Douglas E. Iannucci
- **Scope:** Odd perfect numbers
- **Status in this Lean repository:** Not formalized (computer-assisted proof)

---

## Overview

Let $P_1(N) > P_2(N) > P_3(N)$ be the three largest distinct prime factors of a hypothetical odd perfect number $N$. In two consecutive papers published in *Mathematics of Computation*, Iannucci established that the second largest prime factor exceeds $10^4$ and the third exceeds $100$ (improving earlier bounds of Pomerance and Hagis).

The method exploits the prime factors of cyclotomic polynomials $\Phi_d(q)$ dividing $\sigma(q^e)$: assuming that $P_2(N)$ or $P_3(N)$ is small forces a cascade of small prime factors in $\sigma(N) = 2N$ that leads to an abundancy contradiction ($\sigma(N)/N > 2$) or a divisibility contradiction after an exhaustive computer search of a case tree.

**Applicability:** These bounds are reused as building blocks in the later results of Goto–Ohno ([2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md)) and Ochem–Rao ([2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md)). In Lean 4, the combinatorial structure (a finite case tree) is theoretically certifiable, but requires a substantial formal computation effort.

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,
\text{ and } P_1(N) > P_2(N) > P_3(N) \text{ denote its three largest distinct prime factors, then:}
$$

$$
P_2(N) > 10^4
\qquad \text{and} \qquad
P_3(N) > 100.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form); factorization of cyclotomic polynomials $\Phi_d(q)$.
- **Downstream results:** [2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md) (Goto–Ohno, $P_1(N) > 10^8$), [2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md) (Ochem–Rao, $N > 10^{1500}$).

---

## References

1. Iannucci, D. E. (1999). The second largest prime divisor of an odd perfect number exceeds ten thousand. *Mathematics of Computation*, 68(228), 1749–1760. DOI: <https://doi.org/10.1090/S0025-5718-99-01126-6>
2. Iannucci, D. E. (2000). The third largest prime divisor of an odd perfect number exceeds one hundred. *Mathematics of Computation*, 69(230), 867–879. DOI: <https://doi.org/10.1090/S0025-5718-99-01127-8>
