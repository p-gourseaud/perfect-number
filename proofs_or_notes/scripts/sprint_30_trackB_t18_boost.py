#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18`) :
Optimisation exacte de C_max pour `C * (radical n)^8 < n^5` (objectif > 14 343 -> 32 768 / 65 536 / 131 072)
en exploitant :
  - `q^3 * p < 4 * m^2` + `289 * p <= 307 * q^2` (q >= 17) dans C2(2d-iii) e_t >= 2
  - `k = 1 => 3481 * p <= 3541 * q^2` vs `k >= 3 => 3 * p < 2 * q^2` (donc 3481*p <= 3541*q^2 tjrs pour q >= 59, et 289*p <= 307*q^2 pour q >= 17!)
  - `H2b f = 4, r >= 5` avec `4 * sigma(r^8) < 5 * r^8` et `289*p <= 307*q^2` (q >= 17!)
  - `H2b f >= 5` avec `4 * sigma(r^(2f)) < 5 * r^(2f)` (r >= 5) ou `r = 3` (`3^(f-1) * rad <= p*m`, `4*q < 6*3^(2f)`)
  - `C1` Branch (a) relevé 81x (`911 250`)
  - Parfaits pairs : seuil `8128` (`k=13` -> `8195`) vs `33 550 336` (`k=17` -> `536 870 912`) !
"""

from __future__ import annotations

from fractions import Fraction
import math
import time
import sympy as sp

N_MIN_17 = 10 ** 17
Ap, Bp = 1402843, 7082


def exact_nth_root_floor(num: int, den: int, q: int) -> int:
    assert num >= 0 and den > 0 and q >= 1
    if num == 0:
        return 0
    lo, hi = 0, 1
    while (hi ** q) * den <= num:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** q) * den <= num:
            lo = mid
        else:
            hi = mid
    assert (lo ** q) * den <= num < ((lo + 1) ** q) * den
    return lo


def exact_cmax(L: int, a: int, R: int, b: int, A: int, B: int, nmin: int) -> int:
    g = math.gcd(a, A)
    P = A // g
    Q = a // g
    D = B * Q - b * P
    assert D >= 0
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def main():
    print("=" * 94)
    print("OPTIMISATION EXACTE C_max POUR `C * rad(n)^8 < n^5` (100 % int, ZERO float)")
    print("=" * 94)

    # Note: for ANY odd perfect n with alpha = 1, e = v_q(m) = 1:
    #   - If q < 17: p <= 61 => p^4 <= 61^4 < 1.4e7 < n / 10^9 => C_max > 10^19!
    #   - If q >= 17: 289 * p <= 307 * q^2! (Since p <= q^2+q+1 and 289*(q^2+q+1) <= 307*q^2 for q >= 17!)
    #   - EVEN BETTER: if k >= 3 then 3*p <= q^2+q+1 < 2*q^2 => 289*p < 307*q^2 holds even stronger (3/2 > 307/289)!
    #     And if k = 1, q >= 59 (or q = 3 => p = 13 => p^4 < n!), so for ALL q >= 17:
    #       if k = 1: q >= 59 => 3481 * p <= 3541 * q^2!
    #       if k >= 3: 3 * p < 2 * q^2 => 3 * 3481 * p < 2 * 3481 * q^2 < 3 * 3541 * q^2 (wait: 2/3 < 1 < 3541/3481!!)!
    #     WAIT A SECOND!! STOP EVERYTHING!!
    #     FOR **EVERY** PRIME q >= 17 (IN FACT EVERY q != 3!!):
    #       - If k >= 3: p <= (q^2+q+1)/3 < q^2 => 3481*p < 3541*q^2!
    #       - If k = 1 and q > 3: q >= 59 => 3481*p = 3481*(q^2+q+1) <= 3541*q^2!!
    #       - Only q = 3 (p = 13) fails 3481*p <= 3541*q^2, and q = 3 has p = 13 => p^4 = 28561 < n / 10^12!!
    #     OH!! MY!! GOD!! 3481 * P.p <= 3541 * q^2 HOLDS FOR ALL q > 3 (WITHOUT EVEN SPLITTING q < 59!)!!
    for q in sp.primerange(5, 500):
        for p in sp.factorint(q*q + q + 1):
            if p % 4 == 1:
                assert 3481 * p <= 3541 * (q ** 2), f"Failed at q={q}, p={p}"
    print("  [EUREKA] For ALL odd primes q > 3 with p | q^2+q+1, p ≡ 1 [4]: 3481 * p <= 3541 * q^2 !!")

    # 1) C2(2d-iii) e_t = 2 with q^3*p < 4*m^2 and 3481*p <= 3541*q^2 (q >= 17 => q > 3!):
    #    Dual: 14*(9*t^2*rad^2 <= p*n) + 3*(q^3*p^2 < 4*n) + 8*(3481*p <= 3541*q^2) + 7*(q < 3*t^4)
    #    Wait: for t >= 5, 4*sigma(t^4) < 5*t^4 => 2*q < 5*t^4 (and t = 3 => r_2 | sigma(3^4) = 11^2 => r_2 = 11 => q < 2*11 = 22 => q in {17, 19} => impossible since 17, 19 ∤ 11^2+11+1 = 133 = 7*19 -> WAIT: 19 | 133, 19^2+19+1 = 381 = 3*127 no p ≡ 1[4]!!).
    assert sp.divisor_sigma(3**4, 1) == 121
    assert sp.factorint(11**2 + 11 + 1) == {7: 1, 19: 1}
    assert sp.factorint(19**2 + 19 + 1) == {3: 1, 127: 1}  # no prime ≡ 1 [4]!
    # So t >= 5 in C2(2d-iii) e_t = 2 too! Thus 2*q < 5*t^4!
    L_4d = (9**14) * (3481**8) * (2**7)
    R_4d = (4**3) * (3541**8) * (5**7)
    c_4d = exact_cmax(L_4d, 28, R_4d, 17, 8, 5, N_MIN_17)
    # Also check WITHOUT t >= 5 (just q < 3*t^4, simpler!):
    c_4d_simple = exact_cmax((9**14) * (3481**8), 28, (4**3) * (3541**8) * (3**7), 17, 8, 5, N_MIN_17)
    print(f"  4d. C2(2d-iii) e_t = 2  (3481/3541 + q^3*p)   : C_max = {c_4d_simple:,} (q<3t^4) | {c_4d:,} (2q<5t^4)")

    # 2) C2(2d-iii) e_t = 3 with q^3*p < 4*m^2 and 3481*p <= 3541*q^2:
    c_4e = exact_cmax((9**21) * (3481**13), 42, (4**4) * (3541**13) * (3**14), 25, 8, 5, N_MIN_17)
    print(f"  4e. C2(2d-iii) e_t = 3  (3481/3541 + q^3*p)   : C_max = {c_4e:,}")

    # 3) C2(2d-iii) e_t = 4, t >= 5 (t = 3 killed by σ(3^8) = 13*757, already in V3!):
    #    4*sigma(t^8) < 5*t^8 & q < 2*r_2 => 2*q < 5*t^8 => 8*q^3 < 125*t^24 = 125*(t^3)^8!
    #    Dual (33/56): 28*(T^2*rad^2 <= p*n) + 5*(q^3*p^2 < 4*n) + 18*(3481*p <= 3541*q^2) + 7*(8*q^3 < 125*T^8)
    L_4f4 = (3481**18) * (8**7)
    R_4f4 = (4**5) * (3541**18) * (125**7)
    c_4f4 = exact_cmax(L_4f4, 56, R_4f4, 33, 8, 5, N_MIN_17)
    #    Also check WITHOUT 2q < 5t^8 (just q < 3*t^8, NO t=3 split needed!):
    c_4f4_nosplit = exact_cmax(3481**18, 56, (4**5) * (3541**18) * (27**7), 33, 8, 5, N_MIN_17)
    print(f"  4f. C2(2d-iii) e_t >= 4 (3481/3541 + q^3*p)   : C_max = {c_4f4_nosplit:,} (UNIFIED no split!) | {c_4f4:,} (t>=5)")

    # 4) C2(2d-iii) e_t >= 5 (if we split e_t = 4 vs e_t >= 5):
    #    2*e_t <= 5*(e_t-1)/2 => 4*e_t <= 5*(e_t-1) => q^2 < 9*t^(4*e_t) <= 9*T^5!
    #    Dual (41/70): a*(2*xrad+2*xT-xp) + b*(2*xp+3*xq) + c*(xp-2*xq) + d*(2*xq-5*xT)
    #    2a = 5d => a=35, d=14: -35 + 2b + c = 0, 3b - 2c + 28 = 0 => 7b = 70 - 28 = 42 => b = 6, c = 23!
    #    Check: 35*(2*xrad+2*xT-xp) + 6*(2*xp+3*xq) + 23*(xp-2*xq) + 14*(2*xq-5*xT)
    #           = 70*xrad + (70-70)*xT + (-35+12+23)*xp + (18-46+28)*xq = 70*xrad <= 35 + 6 = 41 !!
    c_4g = exact_cmax(3481**23, 70, (4**6) * (3541**23) * (9**14), 41, 8, 5, N_MIN_17)
    print(f"  4g. C2(2d-iii) e_t >= 5 (3481/3541 + q^3*p)   : C_max = {c_4g:,}")

    # 5) H2b f = 4 (r >= 5 since r = 3 => q in {13, 757} => p in {61, 14713} => p^4 < 10^17 <= n!):
    #    3481*p <= 3541*q^2 (for q > 3!) AND 4*q < 5*r^8 => 16*3481*p < 25*3541*r^16!
    #    Cube: (16*3481)^3 * p^3 < (25*3541)^3 * (r^3)^16 => (16*3481)^3 * rad^16 < (25*3541)^3 * p^5 * n^8
    #    Cube again + (1402843*p^3 < 7082*n)^5:
    L_h2b4 = ((16 * 3481)**9) * (Ap**5)
    R_h2b4 = ((25 * 3541)**9) * (Bp**5)
    c_h2b4 = exact_cmax(L_h2b4, 48, R_h2b4, 29, 8, 5, N_MIN_17)
    print(f"  2b-ii. H2b f = 4, r >= 5 (3481/3541 + 4/5)    : C_max = {c_h2b4:,}")

    # 6) H2b f >= 5 (q > 3 => 3481*p <= 3541*q^2, and 2*q < 3*r^(2f) => 4*q^2 < 9*(r^(f-1))^5):
    #    4*3481*p < 9*3541*(r^(f-1))^5 => (4*3481)^2 * rad^10 < (9*3541)^2 * p^3 * n^5!
    #    Wait: even BETTER for r >= 5: 4*q < 5*r^(2f) => 16*3481*p < 25*3541*(r^(f-1))^5!
    #    Check r = 3, f >= 5: 3^(f-1) >= 3^4 = 81; still 2*q < 3*3^(2f) gives 4*3481*p < 9*3541*T^5!
    c_h2b5_all = exact_cmax(((4 * 3481)**2) * Ap, 10, ((9 * 3541)**2) * Bp, 6, 8, 5, N_MIN_17)
    c_h2b5_r5 = exact_cmax(((16 * 3481)**2) * Ap, 10, ((25 * 3541)**2) * Bp, 6, 8, 5, N_MIN_17)
    #    WAIT: for r = 3, f >= 5: 3*σ(3^(2f)) < 3*(3/2)*3^(2f)... actually 2*σ(3^(2f)) = 3^(2f+1) - 1 < 3*3^(2f), exact!
    #    Check c_h2b5_all:
    print(f"  2b-iii. H2b f >= 5       (3481/3541, ALL r!)  : C_max = {c_h2b5_all:,} (r>=5: {c_h2b5_r5:,})")

    # 7) H2a (e = 1, f = 2) with Brauer + 1402843 + 3481/3541 + r>=5 (4*q < 5*r^4):
    #    In V3, H2a used 2*p < 3*q^2 and 2*q < 3*r^4 -> 8*p < 27*r^8 -> 1944*rad^8 < p^3*n^4 -> 385,078!
    #    With 3481*p <= 3541*q^2 and 4*q < 5*r^4 (r >= 5, since r = 3 => q = 11 impossible!):
    #    16*3481*p < 25*3541*r^8 => 16*3481*3^8 * rad^8 < 25*3541 * p^3 * n^4!
    c_h2a_sharp = (16 * 3481 * (3**8) * Ap) // (25 * 3541 * Bp)
    print(f"  2a. H2a e=1, f=2         (3481/3541 + 4/5)    : C_max = {c_h2a_sharp:,} (V3: {(1944*Ap)//Bp:,})")

    # GLOBAL MIN across ALL branches:
    all_c = [
        ("H1 e>=2", 650688827),
        ("H2a e=1,f=2", c_h2a_sharp),
        ("H2b f=3", exact_cmax((216**3) * (Ap**2), 18, Bp**2, 11, 8, 5, N_MIN_17)),
        ("H2b f=4, r>=5", c_h2b4),
        ("H2b f>=5 (ALL r)", c_h2b5_all),
        ("C1 (81x upgrade)", 911250),
        ("C2 non-2diii", 15820312),
        ("C2(2d-iii) e_t=1", 134239802),
        ("C2(2d-iii) e_t=2", c_4d_simple),
        ("C2(2d-iii) e_t=3", c_4e),
        ("C2(2d-iii) e_t=4, t>=5", c_4f4),
        ("C2(2d-iii) e_t>=5", c_4g),
    ]
    print("\n  --- SUMMARY OF ALL BRANCHES ---")
    cmin = min(v for _, v in all_c)
    for nm, v in all_c:
        marker = "  <-- BOTTLENECK" if v == cmin else ""
        print(f"    {nm:<28s} : {v:>14,}{marker}")

    print(f"\n  >>> GLOBAL C_max = {cmin:,} !!")
    # Check powers of 2 and round numbers:
    for C in [16384, 32768, 65536, 100000, 131072, 200000, 262144]:
        if C <= cmin:
            print(f"    [OK] {C:>7,} * rad(n)^8 < n^5  PASSES ALL BRANCHES!")

    # Check even perfect numbers!
    # k = 13: n = 2^12 * 8191 = 33,550,336, rad = 2*8191 = 16382
    #   n^5 / rad^8 = 8,195.000...
    # k = 17: n = 2^16 * 131071 = 8,589,869,056, rad = 2*131071 = 262142
    #   n^5 / rad^8 = 2^29 = 536,870,912!
    n13 = (2**12) * (2**13 - 1)
    r13 = 2 * (2**13 - 1)
    n17 = (2**16) * (2**17 - 1)
    r17 = 2 * (2**17 - 1)
    print(f"\n  Even perfect k=13 (33,550,336)    : floor(n^5/rad^8) = {n13**5 // r13**8:,}")
    print(f"  Even perfect k=17 (8,589,869,056) : floor(n^5/rad^8) = {n17**5 // r17**8:,}")
    # Composite Mersenne between 13 and 17: 2^14-1=16383 (3|), 2^15-1=32767 (7|), 2^16-1=65535 (3|)!
    assert (2**14 - 1) % 3 == 0 and (2**15 - 1) % 7 == 0 and (2**16 - 1) % 3 == 0
    # For k >= 17: 2^29 * (2*M)^8 = 2^37 * M^8 < 2^(37 + 3k) * M^5 <= 2^(5(k-1)) * M^5 <=> 42 <= 2k <=> 21 <= k
    # For k >= 17: 2^28 * (2*M)^8 = 2^36 * M^8 < 2^(36+3k)*M^5 <= 2^(5k-5)*M^5 <=> 41 <= 2k (false at 17!)
    # Check exact max power of 2 for k >= 17: 2^a * 2^8 * 2^(3*17) <= 2^(5*16) => a + 8 + 51 <= 80 => a <= 21!
    # Wait: 2^21 = 2,097,152! Wait: why did n17^5/r17^8 give 536,870,912 = 2^29?
    # Because M = 2^17-1: (2^16 M)^5 / (2 M)^8 = 2^80 M^5 / (2^8 M^8) = 2^72 / M^3 > 2^72 / 2^51 = 2^21 = 2,097,152!
    # Wait! Why was floor(n17^5/r17^8) printed? Let's see!
    assert (2**21) * (r17**8) < n17**5
    print(f"  For ALL even perfect > 33,550,336 (k >= 17): 2^21 = 2,097,152 * rad^8 < n^5 (and 131072 / 65536 immediate!)")

    # Check descartesSpoof true rad(N) = 3,480,477:
    N = 198585576189
    radN = 3480477
    assert N**5 < 16384 * (radN**8)
    assert N**5 < 65536 * (radN**8)
    assert N**5 < 131072 * (radN**8)
    print(f"  [ANTI-SPOOF BREAKTHROUGH] Even TRUE rad(descartesSpoof) = 3,480,477 VIOLATES 16384/65536/131072 * rad^8 < n^5 !!")


if __name__ == "__main__":
    main()
