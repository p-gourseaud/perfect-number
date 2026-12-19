# Entry 08 (Conjecture) — Lenstra–Pomerance–Wagstaff Heuristic on Mersenne Primes

- **Date:** 1983
- **Author:** Samuel S. Wagstaff, Jr. (the Lenstra–Pomerance–Wagstaff heuristic model)
- **Scope:** Even perfect numbers (Mersenne primes)
- **Nature:** Heuristic conjecture (**unproved**; not to be confused with a theorem)
- **Status in this Lean repository:** Open conjecture (`PerfectNumber.infinite_even_perfect`)

---

## Overview

Although this is **not a proved theorem** but a **heuristic conjecture** grounded in Mertens' theorem and proved properties of the divisors of $M_p = 2^p - 1$ (every prime divisor $q$ of $2^p - 1$ satisfies $q \equiv 1 \pmod{2p}$ and $q \equiv \pm 1 \pmod 8$), Wagstaff's (1983) paper—extended into the Lenstra–Pomerance–Wagstaff model—serves as the standard scientific reference on the expected frequency of Mersenne primes (and hence, by Euclid–Euler [1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md), of even perfect numbers).

The model predicts that the number of prime exponents $p \le x$ such that $2^p - 1$ is prime grows like $\frac{e^\gamma}{\ln 2} \ln x$, which implies that there should exist **infinitely many even perfect numbers**, with an average of $e^\gamma \approx 1.78$ new Mersenne primes per dyadic interval $[x, 2x]$ of exponents.

**Applicability:** Provides a prediction in remarkable agreement with the 52 Mersenne primes discovered so far, but remains entirely heuristic: no current sieve method can establish the infinitude of primes in a sequence as sparse as $(2^p - 1)$.

---

## Formal Statement (LaTeX)

$$
\text{Conjecture (Lenstra–Pomerance–Wagstaff):}\qquad
\#\bigl\{\, p \le x \;\big|\; p \in \mathbb{P} \;\land\; (2^p - 1) \in \mathbb{P} \,\bigr\}
\;\sim\;
\frac{e^{\gamma}}{\ln 2}\,\ln x
\qquad (x \to +\infty),
$$

where $\gamma \approx 0.57721\dots$ is the Euler–Mascheroni constant. By [1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md), for the counting function $P_{\text{even}}(X)$ of even perfect numbers up to $X$, this is equivalent to:

$$
P_{\text{even}}(X) \;\sim\; \frac{e^{\gamma}}{\ln 2}\,\ln\ln X.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md) (Euclid–Euler); constraints $q \equiv 1 \pmod{2p}$ and $q \equiv \pm 1 \pmod 8$ on the divisors of $2^p - 1$; Mertens' theorem.
- **Downstream results:** Standard theoretical framework for the conjecture `PerfectNumber.infinite_even_perfect`.

---

## Reference

- Wagstaff, S. S., Jr. (1983). Divisors of Mersenne numbers. *Mathematics of Computation*, 40(161), 385–397. DOI: <https://doi.org/10.1090/S0025-5718-1983-0679454-X>
