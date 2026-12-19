# Theorem 02 — Euler's Form of Odd Perfect Numbers

- **Date:** February 23, 1747 (read at the Berlin Academy; published posthumously in 1849, reprinted in 1862)
- **Author:** Leonhard Euler
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.euler_odd_perfect` in [assumptions/Assumptions/Proofs/Euler.lean](../assumptions/Assumptions/Proofs/Euler.lean), discharging `AssumeEulerOddPerfect`)

---

## Overview

Euler's theorem is the **indispensable starting point** for almost the entire literature on odd perfect numbers. By analyzing the $2$-adic valuation of $\sigma(N) = 2N$ on the prime factorization of an odd perfect number $N$, Euler shows that $v_2(\sigma(N)) = 1$, which forces a **unique** prime factor $p$ (called the *Euler prime* or *special prime*) to appear with an odd exponent $\alpha$, while all other prime factors appear with even exponents.

Inspecting $\sigma(p^\alpha) = 1 + p + p^2 + \dots + p^\alpha$ modulo $4$ further forces $p \equiv 1 \pmod 4$ and $\alpha \equiv 1 \pmod 4$.

**Applicability:** Directly formalizable in Lean 4 using `Nat.factorization` and `isMultiplicative_sigma`. It underpins all subsequent results (Sylvester, Touchard, Dickson, Nielsen, Goto–Ohno, Ochem–Rao, Acquaah–Konyagin).

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then there exist }
p \in \mathbb{P},\; \alpha \in \mathbb{N}^*,\; m \in \mathbb{N}^*
\text{ such that:}
$$

$$
N = p^{\alpha} m^2, \qquad
\gcd(p, m) = 1, \qquad
p \equiv 1 \pmod{4}, \qquad
\alpha \equiv 1 \pmod{4}.
$$

---

## Proof Chain

- **Upstream dependencies:** Multiplicativity of $\sigma$, parity of $\sigma(q^e) = \sum_{i=0}^{e} q^i$ for an odd prime $q$.
- **Downstream results:** [1888_Sylvester_Odd-Perfect-Prime-Factors.md](1888_Sylvester_Odd-Perfect-Prime-Factors.md) (Sylvester), [1913_Dickson_Odd-Perfect-Finiteness.md](1913_Dickson_Odd-Perfect-Finiteness.md) (Dickson), [1953_Touchard-Holdener_Odd-Perfect-Congruences.md](1953_Touchard-Holdener_Odd-Perfect-Congruences.md) (Touchard), [1999_Iannucci_Prime-Factor-Bounds-P2-P3.md](1999_Iannucci_Prime-Factor-Bounds-P2-P3.md) (Iannucci), [2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md) (Goto–Ohno), [2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md) (Ochem–Rao), [2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md](2012_Acquaah-Konyagin_Largest-Prime-Factor-Upper-Bound.md) (Acquaah–Konyagin), [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) (Nielsen), [2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md) (Andersen et al.).

---

## References

1. Euler, L. (1849 [written c. 1747–1750]). *Tractatus de numerorum doctrina capita sedecim, quae supersunt* (Eneström E792). In *Commentationes arithmeticae collectae*, Vol. 2, pp. 503–575, St. Petersburg: Imperial Academy of Sciences. URL (Euler Archive): <https://scholarlycommons.pacific.edu/euler-works/792/>
2. Euler, L. (1849 / 1862 [written February 23, 1747]). *De numeris amicibilibus* (Eneström E798). First published in *Commentationes arithmeticae collectae*, Vol. 2, pp. 627–636 (1849); reprinted in *Opera postuma mathematica et physica*, ed. P.-H. Fuss, Vol. 1, pp. 85–100 (1862). URL (Euler Archive): <https://scholarlycommons.pacific.edu/euler-works/798/>
