# Theorem (Silverman, 1988) — Wieferich's Criterion, Mersenne Numbers, and the *abc* Conjecture

- **Date:** 1988
- **Author:** Joseph H. Silverman
- **Scope:** Even perfect numbers (Mersenne numbers) — conditional bridge under the *abc* conjecture
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.silverman_nonWieferich_of_abc` and `instance : AssumeSilvermanNonWieferichOfABC` in [Silverman.lean](../assumptions/Assumptions/Proofs/Silverman.lean), conditional on `ABCConjectureStmt`, 0 `sorry`)

---

## Overview

An odd prime $p$ is called a **Wieferich prime** (in base $2$) if $p^2 \mid 2^{p-1} - 1$. If $p$ is non-Wieferich in base $2$, squares of $p$ do not readily divide the corresponding Mersenne numbers, which controls the squarefree part of numbers of the form $2^n - 1$.

In this seminal paper, Joseph H. Silverman proved that **the *abc* conjecture implies the existence of infinitely many non-Wieferich primes** in every integer base $a \ge 2$ (in particular $a = 2$), with a quantitative lower bound of order $\gg \log x$ up to $x$.

**Applicability to our project:**
- **What it provides:** if the Lean 4 proof of the *abc* conjecture published in December 2026 ([2026_OpenAI_abc-Conjecture-ERH-Lean4.md](2026_OpenAI_abc-Conjecture-ERH-Lean4.md)) is definitively validated by the community, Silverman's theorem becomes **unconditional** and provides strong control over the squarefree part of Mersenne numbers $2^p - 1$.
- **What it is not sufficient to prove:** knowing that $2^p - 1$ has a large squarefree part (or that there exist infinitely many non-Wieferich primes) **does not imply** that there exist infinitely many Mersenne *primes* (`PerfectNumber.infinite_even_perfect`), since a squarefree integer can still be composite.

---

## Formal Statement (LaTeX)

$$
\text{Assuming the } abc \text{ conjecture, for every integer } a \ge 2,\text{ there exists a constant } c_a > 0 \text{ such that:}
$$

$$
\#\bigl\{\, p \le x \;\big|\; p \in \mathbb{P} \;\land\; a^{p-1} \not\equiv 1 \pmod{p^2} \,\bigr\}
\;\ge\; c_a \log x
\qquad (\text{for sufficiently large } x).
$$

In particular, for $a = 2$, there exist infinitely many primes $p$ such that $2^{p-1} \not\equiv 1 \pmod{p^2}$.

---

## Proof Chain

- **Upstream dependencies:** [2026_OpenAI_abc-Conjecture-ERH-Lean4.md](2026_OpenAI_abc-Conjecture-ERH-Lean4.md) (*abc* conjecture — if validated).
- **Downstream results:** Control of the squarefree part of Mersenne numbers $2^p - 1$ ([1849_Euclid-Euler_Even-Perfect-Characterization.md](1849_Euclid-Euler_Even-Perfect-Characterization.md)).

---

## Reference

- Silverman, J. H. (1988). Wieferich's criterion and the *abc*-conjecture. *Journal of Number Theory*, 30(2), 226–237. DOI: <https://doi.org/10.1016/0022-314X(88)90019-4>
