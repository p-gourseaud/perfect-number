# Theorem 04 — Sylvester's Prime-Factor Constraints ($105 \nmid N$ and $\omega(N) \ge 5$)

- **Date:** 1888
- **Author:** James Joseph Sylvester
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** **Fully proved** (`105 ∤ N` proved in [Sylvester.lean](../assumptions/Assumptions/Proofs/Sylvester.lean) → `AssumeSylvesterNotDvd105`; `ω(N) ≥ 5` proved in [SylvesterOmega.lean](../assumptions/Assumptions/Proofs/SylvesterOmega.lean) → `AssumeSylvesterOmegaGeFive`, 0 `sorry`)

---

## Overview

In a celebrated series of notes published in 1888 in the *Comptes rendus de l'Académie des sciences*, Sylvester exploits the bound on the abundancy index:

$$
2 = \frac{\sigma(N)}{N} = \prod_{q^e \parallel N} \frac{\sigma(q^e)}{q^e} < \prod_{q \mid N} \frac{q}{q - 1}.
$$

Through a fine analysis of the prime factors forced by $\sigma(3^{2a})$, $\sigma(5^{2b})$, and $\sigma(7^{2c})$ combined with Euler's form ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)), Sylvester establishes in particular that no odd perfect number is divisible by $105 = 3 \cdot 5 \cdot 7$, and that an odd perfect number has at least $4$ (a result established independently in the same year by Clément Servais), and subsequently at least $5$ distinct prime factors (at least $8$ if it is not divisible by $3$).

**Applicability:** The proof of $105 \nmid N$ (and of $\omega(N) \ge 4$) relies on elementary abundancy and divisibility arguments, making them excellent milestones to formalize in `PerfectNumber/OddPerfect.lean`. It is also the direct ancestor of the entire lineage of lower bounds on $\omega(N)$ culminating in Nielsen (2015, [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md)).

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then:}
$$

$$
105 \nmid N
\qquad \text{and} \qquad
\omega(N) \ge 5,
$$

where $\omega(N)$ denotes the number of distinct prime factors of $N$.

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form); upper bound $\frac{\sigma(N)}{N} < \prod_{q \mid N} \frac{q}{q-1}$.
- **Downstream results:** [2015_Nielsen_Lower-Bound-omega-10.md](2015_Nielsen_Lower-Bound-omega-10.md) (successive improvements up to $\omega(N) \ge 10$ by Nielsen, 2015).

---

## References

1. Sylvester, J. J. (1888). Sur les nombres parfaits. *Comptes rendus hebdomadaires des séances de l'Académie des sciences*, 106, 403–405. URL (Gallica, BnF): <https://gallica.bnf.fr/ark:/12148/bpt6k3062v>
2. Sylvester, J. J. (1888). Sur l'impossibilité de l'existence d'un nombre parfait impair qui ne contient pas au moins 5 diviseurs premiers distincts. *Comptes rendus hebdomadaires des séances de l'Académie des sciences*, 106, 522–526. URL (Gallica, BnF): <https://gallica.bnf.fr/ark:/12148/bpt6k3062v>
