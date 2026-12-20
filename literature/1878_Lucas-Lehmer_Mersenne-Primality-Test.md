# Theorem 03 — Lucas–Lehmer Primality Test for Mersenne Numbers

- **Date:** 1878 (Édouard Lucas); 1930 (Derrick Henry Lehmer, complete proof and modern formulation)
- **Authors:** Édouard Lucas; Derrick Henry Lehmer
- **Part:** Even perfect numbers (Mersenne primes)
- **Status in this Lean repository:** Already available in Mathlib (`Mathlib.NumberTheory.LucasLehmer`)

---

## Overview

The Lucas–Lehmer test provides a deterministic necessary and sufficient primality criterion for Mersenne numbers $M_p = 2^p - 1$ (with $p$ an odd prime), requiring $O(p)$ squaring operations modulo $M_p$.

Via the Euclid–Euler theorem ([1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md)), this test is the primary tool that has enabled the discovery of nearly all known large even perfect numbers (52 known to date, the largest arising from $M_{136\,279\,841}$, discovered in October 2024).

**Applicability:** Very useful for certifying new concrete examples of even perfect numbers in Lean 4 (via `Mathlib.NumberTheory.LucasLehmer`), but purely algorithmic: it does not provide an infinitude argument for `infinite_even_perfect`.

---

## Formal Statement (LaTeX)

$$
\text{Let } p \in \mathbb{P} \text{ be an odd prime } (p \ge 3) \text{ and } M_p = 2^p - 1.
\text{ Define the sequence } (s_k)_{k \ge 0} \text{ by:}
$$

$$
s_0 = 4, \qquad s_{k+1} = s_k^2 - 2.
$$

$$
\text{Then:} \qquad
M_p \in \mathbb{P} \;\Longleftrightarrow\; M_p \mid s_{p-2}.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md) (connection with even perfect numbers); arithmetic of the ring $\mathbb{Z}[\sqrt{3}]$ and Lucas sequences.
- **Downstream results:** Computational certification of Mersenne primes and even perfect numbers.

---

## References

1. Lucas, É. (1878). Théorie des fonctions numériques simplement périodiques. *American Journal of Mathematics*, 1(2), 184–196; 1(3), 197–240; 1(4), 289–321. DOI (Part 1): <https://doi.org/10.2307/2369308>; DOI (Part 2): <https://doi.org/10.2307/2369311>; DOI (Part 3): <https://doi.org/10.2307/2369373>
2. Lehmer, D. H. (1930). An extended theory of Lucas' functions. *Annals of Mathematics*, 31(3), 419–448. DOI: <https://doi.org/10.2307/1968235>
