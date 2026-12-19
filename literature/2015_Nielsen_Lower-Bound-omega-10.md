# Theorem 14 — Minimum Number of Distinct Prime Factors ($\omega(N) \ge 10$)

- **Date:** 2015
- **Author:** Pace P. Nielsen
- **Scope:** Odd perfect numbers
- **Status in this Lean repository:** Not formalized (proof combining Diophantine analysis and computer-assisted search)

---

## Overview

Pace P. Nielsen proves that any odd perfect number must have at least **10 distinct prime factors** ($\omega(N) \ge 10$), improving upon his own earlier bound $\omega(N) \ge 9$ (2007) as well as the entire line of results tracing back to Sylvester (1888, [1888_Sylvester_Odd-Perfect-Prime-Factors.md](1888_Sylvester_Odd-Perfect-Prime-Factors.md)).

The proof combines an in-depth study of Diophantine equations in unit fractions arising from $\sigma(N)/N = 2$, improved upper bounds for fixed $\omega(N)$ ([2003_Nielsen_Upper-Bound-omega.md](2003_Nielsen_Upper-Bound-omega.md)), and a systematic computer-assisted exploration of factorization trees.

**Applicability:** Best published lower bound to date on $\omega(N)$. It tightens the constraints on any hypothetical counterexample but, like the Ochem–Rao bounds ([2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md)), does not by itself yield a global contradiction for `PerfectNumber.no_odd_perfect`.

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then:}
$$

$$
\omega(N) \ge 10,
$$

where $\omega(N)$ denotes the number of distinct prime factors of $N$.

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form), [1888_Sylvester_Odd-Perfect-Prime-Factors.md](1888_Sylvester_Odd-Perfect-Prime-Factors.md) (Sylvester), [2003_Nielsen_Upper-Bound-omega.md](2003_Nielsen_Upper-Bound-omega.md) (Nielsen 2003).
- **Downstream results:** [2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md) (study of *spoofs* and obstruction barrier).

---

## Bibliographic Reference

- Nielsen, P. P. (2015). Odd perfect numbers, Diophantine equations, and upper bounds. *Mathematics of Computation*, 84(295), 2549–2567. DOI: <https://doi.org/10.1090/S0025-5718-2015-02941-X>
