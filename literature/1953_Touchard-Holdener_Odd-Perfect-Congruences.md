# Theorem 06 — Touchard's Congruence (and Holdener's Elementary Proof)

- **Date:** 1953 (Jacques Touchard); 2002 (Judy A. Holdener, short elementary proof)
- **Authors:** Jacques Touchard; Judy A. Holdener
- **Scope:** Odd perfect numbers
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.touchard_congruence` in [assumptions/Assumptions/Proofs/Touchard.lean](../assumptions/Assumptions/Proofs/Touchard.lean), discharging `AssumeTouchardCongruence`)

---

## Overview

While Euler's theorem ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)) immediately implies $N \equiv 1 \pmod 4$, Touchard proved in 1953 (using convolution identities for $\sigma$ arising from the theory of elliptic functions) a substantially stronger congruence modulo $12$ and modulo $36$: every odd perfect number satisfies either $N \equiv 1 \pmod{12}$ or $N \equiv 9 \pmod{36}$.

In 2002, Judy A. Holdener published a two-page elementary proof deriving Touchard's theorem directly from Euler's form by a straightforward analysis of residues modulo $3$ and modulo $4$.

**Applicability:** Holdener's (2002) proof is one of the best immediate candidates for a complete formalization in `PerfectNumber/OddPerfect.lean` once Euler's theorem ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)) is proved there. It constrains the congruence class of $N$, but is not sufficient on its own to prove nonexistence.

---

## Formal Statement (LaTeX)

$$
\text{If } N \in \mathbb{N}^* \text{ is odd and } \sigma(N) = 2N,\text{ then:}
$$

$$
N \equiv 1 \pmod{12}
\qquad \text{or} \qquad
N \equiv 9 \pmod{36}.
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form $N = p^\alpha m^2$ with $p \equiv \alpha \equiv 1 \pmod 4$).
- **Downstream results:** Used in congruence refinements for $N$ (e.g., $N \equiv 1 \pmod{12}$, $N \equiv 117 \pmod{468}$, or $N \equiv 81 \pmod{324}$).

---

## References

1. Touchard, J. (1953). On prime numbers and perfect numbers. *Scripta Mathematica*, 19, 35–39. *(Historical journal without a Crossref DOI; a modern elementary proof is available via reference 2.)*
2. Holdener, J. A. (2002). A theorem of Touchard on the form of odd perfect numbers. *The American Mathematical Monthly*, 109(7), 661–663. DOI: <https://doi.org/10.1080/00029890.2002.11919899>
