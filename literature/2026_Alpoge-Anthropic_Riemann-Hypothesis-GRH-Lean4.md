# AI + Lean 4 Breakthrough (Alpöge / Anthropic, Nov. 2026) — Formal Verification in Lean 4 of RH and GRH

- **Date:** November 2026 (joint Lean FRO & Mathlib Initiative announcement, November 21, 2026)
- **Authors:** Levent Alpöge (Anthropic), with assistance from the Claude model
- **Scope:** Analytic number theory (RH / GRH) — potential tool for even and odd perfect numbers
- **Validation status:** **Verified by the Lean 4 kernel** (officially confirmed by the Lean FRO & Mathlib Initiative: clean compilation, 0 `sorry`, standard axioms only); **extraction of human understanding ongoing** ("*proof indigestion*", Terence Tao, Dec. 2026)

---

## Overview

In November 2026, mathematician Levent Alpöge (Anthropic), in collaboration with the **Claude** model, published a massive formalization in Lean 4 (~17 million lines spread across several thousand files) establishing the **Riemann Hypothesis (RH)** and the **Generalized Riemann Hypothesis (GRH)** for Dirichlet $L$-functions.

On November 21, 2026, the **Lean Focused Research Organization (Lean FRO)** and the **Mathlib Initiative** confirmed that independent checks had recompiled the entire archive with zero `sorry` and strictly from Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). However, as Terence Tao emphasized in December 2026, the community is still working to extract a human-readable proof and audit all intermediate definitions.

**Applicability to our project:**
- **What GRH provides:**
  - **Effective bounds** on the least prime in an arithmetic progression $p \equiv a \pmod q$ ($p \ll (\varphi(q) \log q)^2$), useful for constraining the prime factors of cyclotomic polynomials $\Phi_d(q)$ dividing $\sigma(q^{2e})$ in the odd perfect number branch (`OddPerfect.lean`).
  - The validity of **Artin's theorem on primitive roots** (Hooley, 1967), which controls the distribution of multiplicative orders of $2 \pmod q$ (and hence the prime divisors of Mersenne numbers $2^p - 1$).
- **What GRH does not solve on its own:** neither RH nor GRH directly implies `no_odd_perfect` or `infinite_even_perfect` (the sequence $2^p - 1$ remains too sparse for $L$-function methods).

---

## Formal Statement (LaTeX)

For every Dirichlet character $\chi \pmod q$ and every nontrivial zero $\rho \in \mathbb{C}$ of the Dirichlet $L$-function $L(s, \chi)$ (with $0 < \operatorname{Re}(\rho) < 1$):

$$
L(\rho, \chi) = 0 \quad \Longrightarrow \quad \operatorname{Re}(\rho) = \frac{1}{2}.
$$

In particular, for the trivial character ($\zeta(s)$), every nontrivial zero of the Riemann zeta function satisfies $\operatorname{Re}(\rho) = \frac{1}{2}$.

---

## Proof Chain

- **Upstream dependencies:** Analytic theory of Dirichlet $L$-functions; Lean 4 / Mathlib formalization.
- **Downstream results:** Effective bounds on cyclotomic factors of $\sigma(p^a)$ ([1849_Euler_Odd-Perfect-Form.md](1849_Euler_Odd-Perfect-Form.md)) and distribution of the multiplicative orders of $2 \pmod q$ ([1983_Wagstaff_Mersenne-Prime-Heuristic.md](1983_Wagstaff_Mersenne-Prime-Heuristic.md)).

---

## Bibliographic Reference

- Lean FRO & Mathlib Initiative (2026, November 21). *Lean Verification of the Riemann Hypothesis* (verification report on the Lean 4 proof by Levent Alpöge / Anthropic). URL: <https://lean-fro.org/blog/2026/11/21/lean-verification-of-the-riemann-hypothesis/>
