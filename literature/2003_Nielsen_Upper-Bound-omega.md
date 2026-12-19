# Theorem 10 — Nielsen's Explicit Upper Bound in Terms of $\omega(N)$

- **Date:** 2003
- **Author:** Pace P. Nielsen
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.nielsen_upper_bound` and `instance : AssumeNielsenUpperBound` in [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean), 100% over `ℕ`, 0 `sorry`)

---

## Description

This paper makes Dickson's finiteness theorem ([1913_Dickson_Odd-Perfect-Finiteness.md](1913_Dickson_Odd-Perfect-Finiteness.md)) **effective**, improving Heath-Brown's earlier bound ($N < 4^{4^k}$): every odd perfect number $N$ with exactly $k = \omega(N)$ distinct prime factors satisfies $N < 2^{4^k}$.

The proof—barely 9 pages long and entirely analytic/elementary—recursively controls the size of each prime factor (and its exponent) by exploiting the gap between $2$ and the partial products $\prod_{i=1}^{r} \frac{\sigma(p_i^{e_i})}{p_i^{e_i}}$.

**Exploitability:** This is a remarkably clean result that is **formalizable in Lean 4 without heavy computation**. Combined with lower bounds on $N$ ([2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md](2012_Ochem-Rao_Lower-Bound-Size-and-Omega.md)), it shows that any odd perfect number must have a number of distinct prime factors growing at least doubly logarithmically with the lower bound on $N$ (although direct methods such as [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) yield stronger bounds on $\omega(N)$).

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd, } \sigma(N) = 2N, \text{ and } k = \omega(N) \text{ denotes its number of distinct prime factors, then:}
$$

$$
N < 2^{4^k}.
$$

---

## Proof Chain

- **Upstream dependencies:** [1913_Dickson_Odd-Perfect-Finiteness.md](1913_Dickson_Odd-Perfect-Finiteness.md) (Dickson's finiteness theorem); elementary inequalities on products $\prod \frac{p_i}{p_i - 1}$.
- **Downstream results:** [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) (refinements of the upper bounds and study of the associated Diophantine equations by Nielsen, 2015).

---

## Bibliographic Reference

- Nielsen, P. P. (2003). An upper bound for odd perfect numbers. *Integers: Electronic Journal of Combinatorial Number Theory*, 3, Paper A14, 9 pp. URL (EuDML): <https://eudml.org/doc/125856>
