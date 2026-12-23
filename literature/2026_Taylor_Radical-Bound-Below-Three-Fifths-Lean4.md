# Preprint (Taylor, Dec. 2026) — A Radical Bound Below Three Fifths for Perfect Numbers (Lean 4)

- **Date:** December 2026
- **Author:** Bradley Arthur Taylor (independent researcher)
- **Part:** Perfect numbers (even and odd) — unconditional upper bound on $\operatorname{rad}(N)$ verified in Lean 4
- **Status in this Lean repository:** **External state-of-the-art reference** (not imported; complements our explicit odd-perfect $8/13$ bound in [RadicalRegimeEightThirteenths.lean](../strategy/Strategy/Proofs/RadicalRegimeEightThirteenths.lean) and all-perfect $5/8$ bound in [RadicalRegimeTight.lean](../strategy/Strategy/Proofs/RadicalRegimeTight.lean))

---

## Description

In December 2026, Bradley Arthur Taylor established an unconditional upper bound on the radical $\operatorname{rad}(N) = \prod_{p \mid N} p$ of every perfect number $N$ with exponent strictly below $3/5$:
$$
\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}, \qquad \frac{73}{122} = \frac{3}{5} - \frac{1}{610} \approx 0.59836.
$$
This surpasses the previous unconditional asymptotic exponents of Luca & Pomerance (2010, $17/26 \approx 0.65385$), Acquaah & Konyagin (2012, $2/3$), and Klurman (2016, $9/14 \approx 0.64286$), and features a standalone machine-checked formalization in Lean 4 + Mathlib under standard axioms.

As a conditional corollary under the rational *abc* conjecture, crossing the $3/5$ threshold lowers Klurman's degree-6 binary-form bound down to degree 5: every fixed squarefree homogeneous binary quintic takes perfect values at only finitely many coprime integer pairs.

---

## Comparison with `perfect-number` (`RadicalRegimeEightThirteenths.lean` & `RadicalRegimeTight.lean`)

| Result | Exponent $\beta$ in $\operatorname{rad}(N) \ll N^\beta$ | Explicit Constant | Scope | Complementarity |
| :--- | :---: | :---: | :--- | :--- |
| Luca & Pomerance (2010) | $17/26 \approx 0.65385$ | $2$ | All perfect $N$ | Early unconditional milestone |
| Klurman (2016) | $9/14 \approx 0.64286$ | Implicit ($\ll$) | All perfect $N$ | Improved exponent to $9/14$ |
| **This repo (`RadicalRegimeTight.lean`, `PALOMAR-2026-12-22-000137`)** | **$5/8 = 0.625$** (plus $31/50 = 0.62$ for $\alpha \ge 5$ or Branch H) | **$2^{-21/8}$** ($2^{21}\operatorname{rad}(N)^8 < N^5$ for $N > 33,550,336$; $2,621,440\,\operatorname{rad}(N)^8 < N^5$ for odd $N$) | All perfect $N > 33,550,336$ | Optimal small explicit constant for all perfect $N$ (crossover $10^{9296.66}$) |
| **This repo (`RadicalRegimeEightThirteenths.lean`)** | **$8/13 \approx 0.61538$** | **$1$** ($\operatorname{rad}(N)^{13} < N^8$, zero $10^{17}$) and **$2^{-21/13}$** ($2^{21}\operatorname{rad}(N)^{13} < N^8$); upgraded $3{,}000{,}000\,\operatorname{rad}(N)^8 < N^5$ | **All odd perfect $N$** | **Strictly sharper than Taylor up to $N = 2^{1303199/27} \approx 10^{14529.70}$** ($+5{,}233$ orders of magnitude beyond $5/8$; $> 13{,}000$ orders above Ochem–Rao $10^{1500}$) |
| **Taylor (Dec. 2026)** | **$73/122 \approx 0.59836$** | **$2^{100049/122}$** ($\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}$) | All perfect $N$ | **Best known unconditional asymptotic exponent** ($< 3/5$) |

Because of Taylor's constant $2^{100049}$, the Lean 4 bounds are strongly complementary: Taylor's theorem holds the state-of-the-art asymptotic exponent ($73/122 < 3/5$), whereas our new odd-perfect theorem `odd_perfect_radical_pow_thirteen_tight` ($2^{21}\operatorname{rad}(N)^{13} < N^8$, zero Pocklington checks in module) strictly dominates Taylor's bound across the entire range $N < 10^{14529.70}$ (and `odd_perfect_radical_pow_thirteen_lt_pow_eight`, $\operatorname{rad}(N)^{13} < N^8$ with zero $10^{17}$ dependence, dominates up to $N < 10^{14501.14}$).

---

## Bibliographic References

1. Taylor, B. A. (2026, December). *A radical bound below three fifths for perfect numbers*. Hexagon preprint `hexagon:2612.01892v1`. Lean 4 formalization: DOI <https://doi.org/10.5281/zenodo.25171201>; GitHub: <https://github.com/batchatco/opn-radical-threshold>.
2. Klurman, O. (2016). Radical of perfect numbers and perfect numbers among polynomial values. *International Journal of Number Theory*, 12(3), 585–591. DOI: <https://doi.org/10.1142/S1793042116500378>
3. Luca, F., & Pomerance, C. (2010). On the radical of a perfect number. *New York Journal of Mathematics*, 16, 23–30. URL: <https://nyjm.albany.edu/j/2010/16-3.html>
