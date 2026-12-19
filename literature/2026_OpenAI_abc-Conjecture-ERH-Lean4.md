# AI + Lean 4 Breakthrough (OpenAI, Dec. 2026) — Effective *abc* Conjecture, ERH, and Schanuel on `openai/math`

- **Date:** December 12, 2026
- **Authors:** OpenAI (unreleased internal model; `openai/math` repository)
- **Scope:** Diophantine geometry and analytic number theory (*abc*, ERH, Schanuel) — major potential lever for perfect numbers
- **Validation status:** **Multi-kernel verified Lean 4 compilation** (Andrew Sutherland, MIT & Michael Rubinstein, Waterloo — `leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `nanoda`: 0 errors, 0 `sorry`, standard axioms only on **Family 383** *abc* and **Family 384** ERH); **⚠️ Human peer review and semantic audit of formal-definition alignment (*specification gap*) still ongoing as of December 17, 2026**

---

## Overview

On December 12, 2026, OpenAI released on its public GitHub repository `openai/math` a set of **12 preprints** accompanied by over **4.5 million lines of Lean 4 code**, built on a unified framework called *Arithmetic Tensor Geometry* and claiming complete proofs of several major conjectures:
- **the *abc* conjecture** (over $\mathbb{Z}$ and number fields, with **explicit effective bounds** — 82-page manuscript + Lean 4 formalization);
- the **Extended Riemann Hypothesis (ERH)** for Dedekind zeta functions;
- **Schanuel's conjecture** (as well as related targets such as Vojta, Mumford–Tate, and Leopoldt).

**Detailed validity audit (status as of December 17, 2026):**
- **What is mechanically verified:**
  - **ERH (`Family 384`, 1,081 modules / 199,784 lines of Lean 4)** — Dedekind zeta functions, generalized Dirichlet characters, Hecke/Artin $L$-functions: recompiled in an isolated sandbox by Andrew Sutherland (MIT) and Michael Rubinstein (Waterloo) and unanimously validated by **5 independent checkers** (`leanchecker`, `lean4lean`, `con-leche`, `con-ron`, `nanoda`), zero `sorry`, axioms strictly `[propext, Classical.choice, Quot.sound]`.
  - **The *abc* conjecture and strong variants (`Family 383`, 1,189 modules / 248,201 lines of Lean 4)** — covers `ClassicalABC`, **`EffectiveABC`** (explicit exponential-tower constant $\operatorname{tow}_6(\varepsilon)$), **`SharpHigherABC`** (sharpened height bounds / Vojta-type multi-term *abc*), and **`MinimalFourTermException`**: validated by the Lean kernel (after an instance-alignment adjustment on `MinimalFourTermException`), zero `sorry`, standard axioms only.
  - *(For comparison: the parallel announcement by Levent Alpöge / Anthropic on December 7, 2026 targeting *abc* over number fields, Szpiro, and Vojta in 41 files initially contained `sorry`, unlike his November 2026 RH/GRH proof verified by the Lean FRO.)*
- **Essential caution (*specification gap*):** the Lean kernel guarantees internal logical consistency with respect to the definitions written in `openai/math`, but does **not yet** guarantee that those definitions coincide without subtle discrepancy with the classical mathematical statements (especially since 3 other papers from the initial batch of >700 papers had to be retracted due to a sign error). **Recommended usage in this repository:** expose ERH or strong variants of *abc* (`SharpHigherABC` / *n*-term) solely as **explicit propositions/typeclasses** (`abbrev ...Stmt` / `class Assume... : Prop`), never as a global `axiom`.
- **Mathlib `v4.37.0` technical note for ERH:** in `Mathlib.NumberTheory.NumberField.DedekindZeta`, `NumberField.dedekindZeta K s` takes the default value `0` for `Re(s) ≤ 1` (no meromorphic continuation into the critical strip yet). Unlike `GRH` (which uses `DirichletCharacter.LFunction`, already analytically continued in Mathlib), formalizing ERH in `Assumptions` requires either routing through its **effective consequences** (effective Chebotarev / least split prime in a cyclotomic field $\mathbb{Q}(\zeta_d)$) or introducing an explicit analytic-continuation witness.

**Applicability to our project:**
- **Odd perfect number branch (`PerfectNumber.no_odd_perfect`):** an **effective** version of the *abc* conjecture is the most promising tool in all recent literature for attacking the exponential equations arising from $\sigma(p^a) = \frac{p^{a+1}-1}{p-1}$ and for **breaking the *spoof* barrier** ([2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md)), because *abc* involves the **true radical** $\operatorname{rad}(abc)$ (cf. [2010_Luca-Pomerance_Perfect-Number-Radical.md](2010_Luca-Pomerance_Perfect-Number-Radical.md)). It does **not**, however, immediately prove `no_odd_perfect`: a new theoretical bridge remains necessary.
- **Even perfect number branch (`PerfectNumber.infinite_even_perfect`):** via [1988_Silverman_Wieferich-and-abc-Conjecture.md](1988_Silverman_Wieferich-and-abc-Conjecture.md), *abc* would make the infinitude of base-$2$ non-Wieferich primes unconditional and control the squarefree part of Mersenne numbers $2^p - 1$, but is **not sufficient** to prove that infinitely many $2^p - 1$ are prime.

---

## Formal Statement (LaTeX)

**The *abc* Conjecture (standard form over $\mathbb{Z}$):**

$$
\forall \varepsilon > 0,\quad \exists K_\varepsilon > 0,\quad
\forall a, b, c \in \mathbb{N}^*,\quad
\Bigl(a + b = c \;\land\; \gcd(a, b) = 1\Bigr)
\;\Longrightarrow\;
c < K_\varepsilon \cdot \operatorname{rad}(abc)^{\,1 + \varepsilon},
$$

where $\operatorname{rad}(n) = \prod_{p \mid n} p$ denotes the radical of $n$. The OpenAI preprint further claims an **effective version** (with an explicit constant $K_\varepsilon$) and its extension to number fields, as well as ERH for Dedekind zeta functions.

---

## Proof Chain

- **Upstream dependencies:** *Arithmetic Tensor Geometry* framework; Lean 4 formalization (`openai/math`).
- **Downstream results:** [1988_Silverman_Wieferich-and-abc-Conjecture.md](1988_Silverman_Wieferich-and-abc-Conjecture.md) (non-Wieferich primes and Mersenne numbers), [2010_Luca-Pomerance_Perfect-Number-Radical.md](2010_Luca-Pomerance_Perfect-Number-Radical.md) (radical of perfect numbers), line of attack against [2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md](2022_Andersen-Nielsen_Odd-Spoof-Factorizations.md).

---

## Bibliographic Reference

- OpenAI (2026, December 12). *OpenAI Math Research Repository* (12 preprints and Lean 4 formalizations: *abc* conjecture, ERH, Schanuel's conjecture). GitHub repository: <https://github.com/openai/math>
