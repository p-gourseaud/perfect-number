# Theorem 05 — Dickson's Finiteness Theorem for a Fixed Number of Prime Factors

- **Date:** 1913
- **Author:** Leonard Eugene Dickson
- **Part:** Odd perfect numbers
- **Status in this Lean repository:** **Proved** (`Assumptions.Proofs.dickson_finite` and `instance : AssumeDicksonFinite` in [Dickson.lean](../assumptions/Assumptions/Proofs/Dickson.lean), deduced from [Nielsen.lean](../assumptions/Assumptions/Proofs/Nielsen.lean), 0 `sorry`)

---

## Overview

Dickson proves that for any fixed integer $k \ge 1$, there exist only **finitely many** odd perfect numbers having exactly $k$ distinct prime factors (and more generally, finitely many primitive abundant numbers with $k$ distinct prime factors).

The proof uses the fact that an odd perfect number satisfies $\sum_{d \mid N} \frac{1}{d} = 2$ (or equivalently an Egyptian fraction equation / products of quotients $\frac{q}{q-1}$), combined with Dickson's lemma on antichains in $\mathbb{N}^k$: any infinite set of $k$-tuples of exponents would contain two comparable elements, contradicting the minimality of a perfect number (no proper multiple of a perfect number is perfect).

**Applicability:** A major structural result (and elegant to formalize in Lean 4 via Dickson's lemma / `WellQuasiOrdered`). However, its original proof is ineffective: it was later made effective through explicit bounds such as that of Nielsen (2003, [2003_Nielsen_Upper-Bound-omega.md](2003_Nielsen_Upper-Bound-omega.md)).

---

## Formal Statement (LaTeX)

$$
\forall k \in \mathbb{N}^*,\quad
\Bigl\{\, N \in \mathbb{N}^* \;\Big|\; 2 \nmid N \;\land\; \sigma(N) = 2N \;\land\; \omega(N) = k \,\Bigr\}
\text{ is finite.}
$$

---

## Proof Chain

- **Upstream dependencies:** [1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md) (Euler's form); Dickson's lemma on ideals of $\mathbb{N}^k$.
- **Downstream results:** [2003_Nielsen_Upper-Bound-omega.md](2003_Nielsen_Upper-Bound-omega.md) (effective version $N < 2^{4^k}$ by Nielsen, 2003).

---

## Reference

- Dickson, L. E. (1913). Finiteness of the odd perfect and primitive abundant numbers with $n$ distinct prime factors. *American Journal of Mathematics*, 35(4), 413–422. DOI: <https://doi.org/10.2307/2370405>
