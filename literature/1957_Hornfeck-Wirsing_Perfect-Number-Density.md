# Theorem 07 — Asymptotic Density of Perfect Numbers (Hornfeck–Wirsing)

- **Date:** 1957 (Bernhard Hornfeck & Eduard Wirsing); 1959 (Eduard Wirsing, refinement)
- **Authors:** Bernhard Hornfeck; Eduard Wirsing
- **Scope:** Global density (even and odd perfect numbers)
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.hornfeck_wirsing_density` and `instance : AssumeHornfeckWirsingDensity` in [HornfeckWirsing.lean](../assumptions/Assumptions/Proofs/HornfeckWirsing.lean), Wirsing's 1959 elementary proof with $c = 99$, 0 `sorry`)

---

## Overview

Hornfeck and Wirsing (1957), and subsequently Wirsing alone (1959), showed that perfect numbers (even **and** odd combined) are extremely sparse: their counting function $V(x) = \#\{n \le x : \sigma(n) = 2n\}$ is bounded above by $x^{c / \log\log x}$ for an absolute constant $c > 0$.

In particular, the asymptotic density of perfect numbers is zero ($V(x) = o(x^\varepsilon)$ for every $\varepsilon > 0$), far smaller than that of the primes or the squares.

**Applicability:** This theorem analytically confirms the extreme rarity of perfect numbers, but it applies indiscriminately to both even and odd perfect numbers and rules out neither the existence of an isolated odd perfect number nor the infinitude of even perfect numbers.

---

## Formal Statement (LaTeX)

$$
\text{Let } V(x) = \#\bigl\{\, n \in \mathbb{N}^* \;\big|\; n \le x \;\land\; \sigma(n) = 2n \,\bigr\}.
\text{ There exists an absolute constant } c > 0 \text{ such that, for all sufficiently large } x \ge 3:
$$

$$
V(x) \le \exp\!\left(c\,\frac{\log x}{\log\log x}\right) = x^{\,c / \log\log x}.
$$

---

## Proof Chain

- **Upstream dependencies:** Analytic number theory methods on the value distribution of $\sigma(n)/n$ and upper bounds on the number of solutions to $\sigma(n) = \alpha n$.
- **Downstream results:** Subsequent refinements on the density of multiperfect numbers and solutions to $\sigma(n)/n = r$.

---

## References

1. Hornfeck, B., & Wirsing, E. (1957). Über die Häufigkeit vollkommener Zahlen. *Mathematische Annalen*, 133(5), 431–438. URL (EuDML): <https://eudml.org/doc/160561>
2. Wirsing, E. (1959). Bemerkung zu der Arbeit über vollkommene Zahlen. *Mathematische Annalen*, 137(4), 316–318. DOI: <https://doi.org/10.1007/BF01360967>
