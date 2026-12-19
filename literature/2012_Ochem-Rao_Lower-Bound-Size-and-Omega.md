# Theorem 12 — Ochem–Rao Bounds on Size ($N > 10^{1500}$) and Total Number of Prime Factors ($\Omega(N) \ge 101$)

- **Date:** 2012
- **Authors:** Pascal Ochem; Michaël Rao
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** Not formalized (massively computer-assisted proof)

---

## Description

Ochem and Rao establish the best published lower bounds to date on the size and the total number of prime factors with multiplicity ($\Omega(N)$) of any odd perfect number:
- $N > 10^{1500}$ (shattering the earlier bound $10^{300}$ of Brent–Cohen–te Riele, 1991);
- $\Omega(N) \ge 101$ (improving the bound $\Omega(N) \ge 75$ of Hare, 2007);
- The largest prime-power component $p^a \parallel N$ exceeds $10^{62}$.

The method relies on a tree-search algorithm (*factor chain*) guided by pruning strategies on the prime factors of the values $\sigma(q^{2e})$, abundancy bounds, and the Goto–Ohno theorem ([2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md)).

**Exploitability:** This result illustrates the colossal scale of the numerical constraints weighing on any odd perfect number, while also confirming the limits of a purely computational approach: pushing the lower bound from $10^{300}$ to $10^{1500}$ provides no global contradiction capable of establishing `no_odd_perfect`.

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then:}
$$

$$
N > 10^{1500}, \qquad
\Omega(N) \ge 101, \qquad
\max_{p^a \parallel N} p^a > 10^{62},
$$

where $\Omega(N) = \sum_{p^a \parallel N} a$ denotes the total number of prime factors of $N$ counted with multiplicity.

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form), [1999_Iannucci_Prime-Factor-Bounds-P2-P3.md](1999_Iannucci_Prime-Factor-Bounds-P2-P3.md) (Iannucci), [2008_Goto-Ohno_Largest-Prime-Factor-Bound.md](2008_Goto-Ohno_Largest-Prime-Factor-Bound.md) (Goto–Ohno, $P_1(N) > 10^8$).
- **Downstream results:** Primary reference for the numerical state of the art on odd perfect numbers.

---

## Bibliographic Reference

- Ochem, P., & Rao, M. (2012). Odd perfect numbers are greater than $10^{1500}$. *Mathematics of Computation*, 81(279), 1869–1877. DOI: <https://doi.org/10.1090/S0025-5718-2012-02563-4>
