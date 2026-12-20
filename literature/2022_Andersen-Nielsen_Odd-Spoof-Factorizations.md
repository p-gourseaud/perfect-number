# Theorem 15 — Classification of Odd Spoof Factorizations and Obstruction Barrier

- **Date:** 2022
- **Authors:** Nickolas Andersen, Spencer Durham, Michael J. Griffin, Jonathan Hales, Paul Jenkins, Ryan Keck, Hankun Ko, Grant Molnar, Eric Moss, Pace P. Nielsen, Kyle Niendorf, Vandy Tombs, Merrill Warnick, and Dongsheng Wu (BYU Computational Number Theory Group)
- **Scope:** Odd perfect numbers (fundamental obstruction)
- **Status in this Lean repository:** Not formalized (computational classification + conceptual framework)

---

## Overview

In 1638, René Descartes observed that the odd number $198,585,576,189 = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$ would be perfect if its composite factor $22021 = 19^2 \cdot 61$ were prime: formally applying the multiplicative formula $\tilde{\sigma}$ to this factorization yields $\tilde{\sigma}(F) = 2F$. Such an object is called a **spoof perfect factorization**.

Andersen, Nielsen, et al. (2022) rigorously formalize this notion (allowing non-prime odd bases, possibly repeated or negative) and exhaustively classify **all odd, primitive, nontrivial *spoof* factorizations with strictly fewer than 7 bases**: there are exactly **21 in total** (including Descartes's historical example and Voight's negative-base example, yielding **19 new** ones).

**Applicability (key takeaway):** The existence of these 21 *spoofs* constitutes a major methodological **obstruction barrier**: they satisfy nearly all known multiplicative, cyclotomic, and congruence constraints on odd perfect numbers (Euler's form, Touchard, Sylvester, etc.). **Consequence:** no proof relying solely on the formal multiplicativity of $\sigma$ and local congruences can prove `PerfectNumber.no_odd_perfect`; any proof must make essential use of the **genuine primality** (and non-factorizability) of the factors.

---

## Formal Statement (LaTeX)

Let $F = \prod_{i=1}^{k} b_i^{e_i}$ be a formal factorization with odd integer bases (not assumed prime, distinct, or positive), with the associated formal multiplicative function:

$$
\tilde{\sigma}(F) = \prod_{i=1}^{k} \sum_{j=0}^{e_i} b_i^j.
$$

$$
\text{There exist exactly } 21 \text{ odd, primitive, nontrivial spoof factorizations satisfying }
\tilde{\sigma}(F) = 2\prod_{i=1}^{k} b_i^{e_i} \text{ with } k < 7,
$$

among which is Descartes's example $F = 3^2 \cdot 7^2 \cdot 11^2 \cdot 13^2 \cdot 22021^1$ ($22021 = 19^2 \cdot 61$).

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form), [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) (Nielsen's methods on Diophantine equations).
- **Downstream results:** Defines the current methodological barrier for any attempted proof of `PerfectNumber.no_odd_perfect`.

---

## Bibliographic Reference

- Andersen, N., Durham, S., Griffin, M. J., Hales, J., Jenkins, P., Keck, R., Ko, H., Molnar, G., Moss, E., Nielsen, P. P., Niendorf, K., Tombs, V., Warnick, M., & Wu, D. (2022). Odd, spoof perfect factorizations. *Journal of Number Theory*, 234, 31–47. DOI: <https://doi.org/10.1016/j.jnt.2021.07.028> (arXiv:2006.10697)
