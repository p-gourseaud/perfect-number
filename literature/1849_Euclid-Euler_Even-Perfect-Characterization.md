# Theorem 01 — Characterization of Even Perfect Numbers (Euclid–Euler)

- **Date:** c. 300 BCE (Euclid, sufficiency); c. 1747, published 1849 (Euler, necessity)
- **Authors:** Euclid of Alexandria; Leonhard Euler
- **Part:** Even perfect numbers
- **Status in this Lean repository:** Proved (`PerfectNumber.euclid_euler` in [PerfectNumber/Basic.lean](../PerfectNumber/Basic.lean))

---

## Overview

This foundational theorem completely characterizes the set of even perfect numbers by placing them in bijection with the **Mersenne primes** $M_p = 2^p - 1$.

- **Sufficiency (Euclid):** if $2^p - 1$ is prime, then $\sigma(2^{p-1}(2^p - 1)) = \sigma(2^{p-1})\sigma(2^p - 1) = (2^p - 1) \cdot 2^p = 2 \cdot 2^{p-1}(2^p - 1)$.
- **Necessity (Euler):** writing any even perfect number in the form $n = 2^k m$ with $k \ge 1$ and $m$ odd, the multiplicativity of $\sigma$ yields $(2^{k+1} - 1)\sigma(m) = 2^{k+1} m$, which forces $m = (2^{k+1}-1)j$, then $j = 1$, and finally the primality of $m = 2^{k+1} - 1$.

**Applicability:** This result completely reduces the conjecture of the infinitude of even perfect numbers (`PerfectNumber.infinite_even_perfect`) to the infinitude of Mersenne primes (an equivalence already formalized in `PerfectNumber/EvenPerfect.lean`).

---

## Formal Statement (LaTeX)

$$
\forall n \in \mathbb{N}^*,\quad
\Bigl(2 \mid n \;\land\; \sigma(n) = 2n\Bigr)
\;\Longleftrightarrow\;
\exists p \in \mathbb{N}^*,\;
\Bigl(p \ge 2 \;\land\; (2^p - 1) \in \mathbb{P} \;\land\; n = 2^{p-1}(2^p - 1)\Bigr).
$$

---

## Proof Chain

- **Upstream dependencies:** Multiplicativity of the sum-of-divisors function $\sigma$; Euclid's lemma on prime divisors.
- **Downstream results:** [1878_Lucas-Lehmer_Mersenne-Primality-Test.md](1878_Lucas-Lehmer_Mersenne-Primality-Test.md) (Lucas–Lehmer), [1983_Wagstaff_Mersenne-Prime-Heuristic.md](1983_Wagstaff_Mersenne-Prime-Heuristic.md) (Wagstaff's heuristic).

---

## References

1. Euclid, *Elements*, Book IX, Proposition 36 (c. 300 BCE).
2. Euler, L. (1849 [written c. 1747–1750]). *Tractatus de numerorum doctrina capita sedecim, quae supersunt* (Eneström E792). In *Commentationes arithmeticae collectae*, Vol. 2, pp. 503–575, St. Petersburg: Imperial Academy of Sciences. URL (Euler Archive): <https://scholarlycommons.pacific.edu/euler-works/792/>
