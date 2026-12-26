# Preprint (Taylor, Dec. 2026) — A Radical Bound Below Three Fifths for Perfect Numbers (Lean 4)

- **Date:** December 2026
- **Author:** Bradley Arthur Taylor (independent researcher)
- **Part:** Perfect numbers (even and odd) — unconditional upper bound on $\operatorname{rad}(N)$ verified in Lean 4
- **Status in this Lean repository:** **External benchmark superseded globally by our `37/62` world record** ([RadicalRegimeWorldRecordSub43.lean](../strategy/Strategy/Proofs/RadicalRegimeWorldRecordSub43.lean): $\operatorname{rad}(N)^{62} < N^{37}$ with constant `1` for all odd perfect $N$ and all perfect $N > 8128$, universal $2^{65}$, zero crossover over Taylor's `73/122` for every $N \ge 1$)

---

## Description

In December 2026, Bradley Arthur Taylor established an unconditional upper bound on the radical $\operatorname{rad}(N) = \prod_{p \mid N} p$ of every perfect number $N$ with exponent strictly below $3/5$:
$$
\operatorname{rad}(N)^{122} \le 2^{100049} N^{73}, \qquad \frac{73}{122} = \frac{3}{5} - \frac{1}{610} \approx 0.59836.
$$
This surpassed the previous unconditional asymptotic exponents of Luca & Pomerance (2010, $17/26 \approx 0.65385$), Acquaah & Konyagin (2012, $2/3$), and Klurman (2016, $9/14 \approx 0.64286$), and featured a standalone machine-checked formalization in Lean 4 + Mathlib under standard axioms.

As a conditional corollary under the rational *abc* conjecture, crossing the $3/5$ threshold lowers Klurman's degree-6 binary-form bound down to degree 5: every fixed squarefree homogeneous binary quintic takes perfect values at only finitely many coprime integer pairs.

---

## Comparison with `perfect-number` (Full Unconditional Radical Cascade through `37/62`)

| Result | Exponent $\beta$ in $\operatorname{rad}(N) \ll N^\beta$ | Explicit Constant | Scope | Relation to Taylor (Dec. 2026) |
| :--- | :---: | :---: | :--- | :--- |
| Luca & Pomerance (2010) | $17/26 \approx 0.65385$ | $2$ | All perfect $N$ | Earlier unconditional milestone |
| Klurman (2016) | $9/14 \approx 0.64286$ | Implicit ($\ll$) | All perfect $N$ | Improved exponent to $9/14$ |
| This repo (`RadicalRegimeTight.lean`, `PALOMAR-2026-12-22-000137`) | $5/8 = 0.625$ | $2^{-21/8}$ ($2^{21}\operatorname{rad}^8 < N^5$ for $N > 33{,}550{,}336$) | All perfect $N > 33{,}550{,}336$ | Sharper up to $N \approx 10^{9296.66}$ |
| This repo (`RadicalRegimeEightThirteenths.lean`, `RadicalRegimeOchemMaster.lean`) | $8/13 \approx 0.61538$, $11/18 \approx 0.61111$ | $2^{-30/13}$, $2^{-37/18}$ | All odd perfect $N$ | Sharper up to $10^{14529.70}$ (`8/13`) and $10^{19409.94}$ (`11/18`) |
| **Taylor (Dec. 2026)** | **$73/122 \approx 0.59836$** | **$2^{100049/122}$** ($\operatorname{rad}^{122} \le 2^{100049} N^{73}$) | All perfect $N$ | First published bound strictly below $3/5$ |
| This repo (`RadicalRegimeWorldRecord55_92.lean` → `49_82` → `43_72`) | $55/92 \to 49/82 \to 43/72 \approx 0.59722$ | **$1$** ($N > 8128$) | All OPNs & all perfect $N > 8128$ | Strictly dominates Taylor for all $N$ (**zero crossover**) |
| **This repo (`RadicalRegimeWorldRecordSub43.lean`, current global record)** | **$37/62 \approx 0.59677$** | **$1$** ($\operatorname{rad}^{62} < N^{37}$ for all OPNs & perfect $N > 8128$; universal $2^{65}$) | **All OPNs & all perfect $N \ge 1$** | **Strictly beats Taylor in exponent (`37/62 < 73/122`), denominator (`62 < 122`), and constant (`1` vs `2^{100049}`, zero crossover!)** |
| **This repo (`DengFiveSixthsBound.lean` × `37/62`)** | **$\operatorname{rad}(N)^2 < 2^{4^{\omega(N)}}$** (`185/372 < 1/2`) | **$1$** ($441^{37}\operatorname{rad}^{372} < 2^{185 \cdot 4^\omega}$) | **All odd perfect $N$** | First unconditional sub-`1/2` radical bound in $\omega(N)$ |

In addition, for structured odd-perfect strata we prove unconditionally $\operatorname{rad}(N)^{16} < 2^{24} N^9$ (`9/16 = 0.5625` when $3 \nmid N$), $\operatorname{rad}(N)^{26} < N^{15}$ (`15/26 ≈ 0.5769` in Branch `H1`, $e_q \ge 2$), and $\operatorname{rad}(N)^{12 e_0 - 4} < 2 N^{6 e_0 - 1}$ (`11/20 = 0.55` for `H1 f ≥ 1`).

---

## Bibliographic References

1. Taylor, B. A. (2026, December). *A radical bound below three fifths for perfect numbers*. Hexagon preprint `hexagon:2612.01892v1`. Lean 4 formalization: DOI <https://doi.org/10.5281/zenodo.25171201>; GitHub: <https://github.com/batchatco/opn-radical-threshold>.
2. Klurman, O. (2016). Radical of perfect numbers and perfect numbers among polynomial values. *International Journal of Number Theory*, 12(3), 585–591. DOI: <https://doi.org/10.1142/S1793042116500378>
3. Luca, F., & Pomerance, C. (2010). On the radical of a perfect number. *New York Journal of Mathematics*, 16, 23–30. URL: <https://nyjm.albany.edu/j/2010/16-3.html>
