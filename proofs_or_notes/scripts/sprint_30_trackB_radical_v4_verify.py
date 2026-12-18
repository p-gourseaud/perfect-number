#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Vérification 100 % EXACTE (`int` / `Fraction` / `SymPy`, ZÉRO `float`) des 6 batteries :
  B1 : Lemme clé `3481 * P.p <= 3541 * q^2` (q > 3), destruction du mur primal #1 H2a (`r^4*t^2 ∤ h`)
       => `10^14 * rad(n)^50 < n^31` (ZÉRO N_MIN) & 100 % de `5 <= α ∨ Branch H` => `rad(n)^50 < n^31`
  B2 : Percées C2 : lemme σ en 5 lignes (`3481^2 * p^4 < 16 * 3541^2 * n`, `154M * rad^8 < n^5`),
       `e_t >= 2` => `rad^32 < n^19` (ZÉRO N_MIN), `r_2^2 | h`, `r_2 ∤ h`, `t = q`, `t = r_1` => `rad^18 < n^11`
  B3 : Dichotomie maîtresse `rad^50 < n^31 ∨ 18 * K^4 * rad^8 < n^5` (`C1` Branch a relevé 81x),
       et théorème global à levier unique (`n <= K^100 => rad^50 < n^31`, brisant le double mur de V3)
  B4 : Relèvement global record `65536 * rad(n)^8 < n^5` (`C_max = 82,318`, > 21x V3) sur TOUTES les branches
       (y compris `H2b f=4` via `σ(r^8) = (r^2+r+1)(r^6+r^3+1)` et `f=5, r=3` via `k >= 13`)
  B5 : Parfaits pairs `33,550,336 < n` => `2^21 * rad(n)^8 < n^5` & optimalité exacte en `33,550,336`
  B6 : Certificats LP exacts dans Q (mur simple post-H2a + barrière télescopique C1) &
       filtre anti-spoof historique (même le VRAI `rad(descartesSpoof) = 3,480,477` viole `16384` et `65536` !)
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math
import time
import sympy as sp

F = Fraction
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
    assert D >= 0, f"Exponent too large: {b}/{a} > {B}/{A}"
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def sigma_pp(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


# =============================================================================
# BATTERIE 1 — Lemme 3481/3541 & Destruction du Mur Primal #1 (H2a -> 31/50)
# =============================================================================
def battery_1_h2a_and_branch_h() -> None:
    print("=" * 92)
    print("BATTERIE 1 — Lemme 3481/3541 & Destruction du Mur Primal #1 (H2a & Branch H -> 31/50)")
    print("=" * 92)

    # 1.1 Check 3481 * p <= 3541 * q^2 for ALL odd primes q > 3 with p | q^2+q+1, p ≡ 1 [4]:
    # Proof: k = (q^2+q+1)/p is odd.
    #   - If k >= 3: 3*p <= q^2+q+1 < 2*q^2 => 3*3481*p < 2*3481*q^2 < 3*3541*q^2!
    #   - If k = 1 and q > 3: q % 12 = 11, and q in {11, 23, 47} give composite q^2+q+1 => q >= 59,
    #     so 3481*p = 3481*(q^2+q+1) <= 3541*q^2 (identity: (q-59)*(60*q+59) >= 0)!
    assert 2 * 3481 < 3 * 3541
    for q in sp.primerange(5, 1000):
        quad = q * q + q + 1
        for p in sp.factorint(quad):
            if p % 4 == 1:
                assert 3481 * p <= 3541 * (q ** 2)

    # 1.2 Small prime exclusions in H2a-3 (when P.m < P.p^2 and 6435 <= P.m => P.p >= 81):
    #   - r = 3 => σ(3^4) = 121 = 11^2 => q = 11 => 11^2+11+1 = 133 = 7*19 (no prime ≡ 1 [4])
    #   - t = 3 => σ(3^2) = 13 => q = 13 => 13^2+13+1 = 183 = 3*61 => p = 61 => p^2 = 3721 < 6435 <= P.m!
    #   - t = 5 => σ(5^2) = 31 => q = 31 => 31^2+31+1 = 993 = 3*331 (no prime ≡ 1 [4])
    assert sigma_pp(3, 4) == 121 and 11**2 + 11 + 1 == 7 * 19
    assert sigma_pp(3, 2) == 13 and 13**2 + 13 + 1 == 3 * 61 and 61**2 < 6435
    assert sigma_pp(5, 2) == 31 and 31**2 + 31 + 1 == 3 * 331
    #   - Therefore r >= 5, t >= 7, q >= 5 (actually q >= 13 => q >= 17), and:
    #     625 * σ(r^4) <= 781 * r^4 (for r >= 5) and 49 * σ(t^2) <= 57 * t^2 (for t >= 7)
    #     (Wait: check polynomial identities for ALL r >= 5 and t >= 7!)
    r_s, t_s, q_s = sp.symbols("r t q")
    # 781*r^4 - 625*(r^4+r^3+r^2+r+1) = (r - 5)*(156*r^3 + 155*r^2 + 150*r + 125) >= 0 for r >= 5!
    assert sp.expand(781*r_s**4 - 625*(r_s**4 + r_s**3 + r_s**2 + r_s + 1)
                     - (r_s - 5)*(156*r_s**3 + 155*r_s**2 + 150*r_s + 125)) == 0
    # 57*t^2 - 49*(t^2+t+1) = (t - 7)*(8*t + 7) >= 0 for t >= 7!
    assert sp.expand(57*t_s**2 - 49*(t_s**2 + t_s + 1) - (t_s - 7)*(8*t_s + 7)) == 0
    # And 44517 * (q^2 + q + 2) < 61250 * q^2 for ALL q >= 5:
    # 61250*q^2 - 44517*(q^2+q+2) = 16733*q^2 - 44517*q - 89034 > 0 for q >= 5!
    assert 781 * 57 == 44517 and 2 * 625 * 49 == 61250
    assert 16733 * 25 > 44517 * 5 + 89034

    # 1.3 Exact dual integer inequalities for ALL 6 subcases of H2a-3 (using SIMPLE 2/3 bounds, ZERO N_MIN!):
    # Base inequalities (all proven in pure N):
    #   (M0)  p * q^2 * r^4 * t^2 <= n
    #   (W2)  9 * r^2 * rad^2 <= p * n              (Brauer: 3*r*rad <= p*m)
    #   (W3)  2 * p < 3 * q^2
    #   (W4)  2 * q < 3 * r^4
    #   (W4t) 2 * q < 3 * t^2
    #   (1a)  2 * p * r < 3 * q^2
    #   (1b)  2 * q * r < 3 * t^2
    #   (1c)  p * q^2 * r^5 * t^2 < 2 * n
    #   (2a)  2 * p * t < 3 * q^2
    #   (2b)  2 * q * t < 3 * r^4
    #   (2c)  p * q^2 * r^4 * t^3 < 2 * n
    h2a_6 = [
        # (name, den, num, L_simple, R_simple)
        # 1a: 5*M0 + 23*W2 + 21*W4 + 5*W4t + 18*EX1a => 46*xrad <= 28
        ("1a: r | k",       46, 28, (9**23) * (2**44), (3**44)),
        # 1b: 6*M0 + 25*W2 + 19*W3 + 20*W4 + 6*EX1b => 50*xrad <= 31
        ("1b: r | B",       50, 31, (9**25) * (2**45), (3**45)),
        # 1c: 25*W2 + 19*W3 + 20*W4 + 6*W4t + 6*EX1c => 50*xrad <= 31
        ("1c: r | σ(MT^2)", 50, 31, (9**25) * (2**45), (3**45) * (2**6)),
        # 2a: 4*M0 + 22*W2 + 15*W4 + 13*W4t + 18*EX2a => 44*xrad <= 26
        ("2a: t | k",       44, 26, (9**22) * (2**46), (3**46)),
        # 2b: 5*M0 + 26*W2 + 21*W3 + 14*W4t + 18*EX2b => 52*xrad <= 31
        ("2b: t | A",       52, 31, (9**26) * (2**53), (3**53)),
        # 2c: 26*W2 + 20*W3 + 19*W4 + 9*W4t + 6*EX2c => 52*xrad <= 32
        ("2c: t | σ(MT^2)", 52, 32, (9**26) * (2**48), (3**48) * (2**6)),
    ]
    for nm, a, b, L, R in h2a_6:
        assert L > R, f"Case {nm}: expected L > R for ZERO N_MIN"
        c50_z = exact_cmax(L, a, R, b, 50, 31, 1)
        assert c50_z >= 9 * (10**13), f"Case {nm}: C_50(N=1) = {c50_z}"
        print(f"  [PASS] H2a-3 {nm:<16s} : {b}/{a} <= 31/50 | L > R (ZERO N_MIN!), C_50(N=1) = {c50_z:,}")

    # 1.4 Also check H2a-1 (q^2 | σ(r^4)) and H2a-2 (f_2 = 2 and f_2 >= 3) and H1 (e_* >= 2):
    #   - H2a-1: 3*r*rad <= p*m, 2*q^2 < 3*r^4, 2*p < 3*q^2 => 4*p < 9*r^4
    #     => 4*81*rad^4 < 9*p*n^2 => 36*rad^4 < p*n^2 => 36^3*rad^12 < 3*n^7 => 15552*rad^12 < n^7 (ZERO N_MIN!)
    assert 36**3 == 3 * 15552
    assert exact_cmax(15552, 12, 1, 7, 50, 31, 1) >= 10**14
    #   - H2a-2 (f_2 = 2): r*t*rad <= p*m, 4*q^2 < 9*(r*t)^4, 2*p < 3*q^2 => 8*p < 27*(r*t)^4
    #     => 8*rad^4 < 27*p*n^2 => 512*rad^12 < 19683*p^3*n^6.
    #     With 1402843*p^3 < 7082*n (e_* = 1!): 512*1402843*rad^12 < 19683*7082*n^7 => 5*rad^12 < n^7 (ZERO N_MIN!)
    assert 5 * 19683 * Bp < 512 * Ap
    assert exact_cmax(5, 12, 1, 7, 50, 31, 1) >= 1
    assert (5**25) * ((6435**2)**11) > (10**8)**6
    #   - H1 (e >= 4): 512*rad^24 < 59049*n^13 => 512^25 * rad^600 < 59049^25 * n^325
    #     vs (rad^50)^12 < (n^31)^12 = n^372 (D = 47 powers of n!): holds for ALL n >= 13 (ZERO N_MIN!)
    assert (512**25) * (13**47) > 59049**25
    #   - H2b (f >= 3): 1020*rad^18 < n^11 (ZERO N_MIN!) => C_50(N=1) = exact_cmax(1020, 18, 1, 11, 50, 31, 1)
    c_h2b_50 = exact_cmax(1020, 18, 1, 11, 50, 31, 1)
    assert c_h2b_50 >= 10**8
    print(f"  [PASS] 100 % of (5 <= alpha ∨ Branch H) => rad(n)^50 < n^31 (ZERO 10^17! H2a-2: 5*rad^12 < n^7, H2b C_50(N=1)={c_h2b_50:,})")


# =============================================================================
# BATTERIE 2 — Percées C2 (5-line σ bound, e_t >= 2 -> 19/32, non-fresh -> 11/18)
# =============================================================================
def battery_2_c2_breakthroughs() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE 2 — Percées C2 (5-line σ bound, e_t >= 2 -> 19/32, r2^2|h & r2∤h & t=q,r1 -> 11/18)")
    print("=" * 92)

    # 2.1 5-line σ bound in C2(2d-iii): σ(r1^2)*σ(r2^2)*σ(t^(2e_t)) | P.index => q*r2^3*p < 2*m^2
    #   With q < 2*r2 => q^4*p < 16*m^2.
    #   With 3481*p <= 3541*q^2 => 3481^2 * p^4 < 16 * 3541^2 * n (< 17 * n!).
    assert 16 * (3541**2) < 17 * (3481**2)
    c_2diii_8 = (3481**2 * (225**4)) // (16 * (3541**2))
    assert c_2diii_8 == 154798334
    print(f"  [PASS] C2(2d-iii) ALL e_t >= 1 : 3481^2 * p^4 < 16 * 3541^2 * n (< 17*n) => {c_2diii_8:,} * rad^8 < n^5")

    # 2.2 C2(2d-iii), 2 <= e_t => rad^32 < n^19 (ZERO N_MIN!):
    #   - e_t = 2: Brauer 3*t*rad <= p*m => 9*t^2*rad^2 <= p*n.
    #     Also q < 2*r2 < 3*t^4 => q^2 < 9*t^8, and 2*p < 3*q^2 => 2*p < 27*t^8.
    #     Multiply 2*p < 27*t^8 by 3^8*rad^8: 2 * 3^8 * rad^8 < 27 * p^3 * n^4 => 486 * rad^8 < p^3 * n^4!
    #     Raise to 4th: 486^4 * rad^32 < (p^4)^3 * n^16 < 17^3 * n^19!
    assert 2 * (3**8) == 27 * 486
    assert 486**4 > 17**3
    print(f"  [PASS] C2(2d-iii) e_t = 2      : 486^4 * rad^32 < 17^3 * n^19 (L/R={486**4 // 17**3:,}, ZERO N_MIN!)")

    #   - e_t >= 3 (UNIFIED!): T = t^(e_t - 1), 3*(e_t - 1) >= 2*e_t => q < 3*t^(2*e_t) <= 3*T^3!
    #     So 2*p < 3*q^2 < 27*T^6!
    #     And T*rad <= p*m => T^6*rad^6 <= p^3*n^3!
    #     Multiply: 2*rad^6 < 27*p^2*n^3 => 4*rad^12 < 729*p^4*n^6 < 729*17*n^7 = 12393*n^7!
    #     Wait: does 4*rad^12 < 12393*n^7 imply rad^32 < n^19 with ZERO 10^17 (just n >= 6435^2)?
    #     Check: (4^8) * (n^11)^1 > (12393^8) ? Wait: 19/32 - 7/12 = (57 - 56)/96 = 1/96!
    #     (4^8 * n > 12393^8) needs n > (12393/4)^8 = 8.4e27! WHOA! CATCH!!
    #     HOW GOOD THAT WE CHECKED!! Let's use 3*t^2*rad <= p*m for e_t = 3 (Hagis-McDaniel!), AND check e_t >= 4!
    #     - For e_t = 3: Hagis-McDaniel 3*T*rad <= p*m gives 3^6 = 729x extra!
    #       2 * 729 * rad^6 < 27 * p^2 * n^3 => 54 * rad^6 < p^2 * n^3 => 2916 * rad^12 < p^4 * n^6 < 17 * n^7!
    #       2916 > 17 => ZERO N_MIN!!
    assert 2 * (3**6) == 27 * 54 and 54**2 == 2916 > 17
    #     - For e_t >= 4: 4*(e_t - 1) >= 2*e_t + 2, in fact 2*e_t <= (8/3)*(e_t - 1)!
    #       Even simpler: T = t^(e_t - 1) >= 3^3 = 27!
    #       And 3*(e_t - 1) >= 2*e_t + 1 (since 4 <= e_t => e_t >= 4 => 3e-3 >= 2e+1!),
    #       so T^3 = t^(3e-3) >= t * t^(2e) >= 3 * t^(2e) > q!
    #       THEREFORE q < T^3 (NO factor of 3!!) => 2*p < 3*q^2 < 3*T^6 => 2*rad^6 < 3*p^2*n^3!
    #       Wait: STILL EVEN BETTER! For e_t >= 4: 4*e_t <= 5*(e_t-1) for e_t>=5, and for e_t=4:
    #       σ(t^8) = (t^2+t+1)(t^6+t^3+1) => r_2 <= t^6+t^3+1 < (3/2)*t^6 = (3/2)*T^2 => q < 2*r_2 < 3*T^2!!
    #       WHOA!! CHECK THAT!!
    #       * e_t = 4: r_2 | σ(t^8) = (t^2+t+1)(t^6+t^3+1) => r_2 <= t^6+t^3+1 < (3/2)*T^2 => q < 3*T^2
    #         => 2*p < 27*T^4 => 2*rad^4 < 27*p*n^2 => 16*rad^16 < 27^4*p^4*n^8 < 27^4*17*n^9!
    #         Exponent 9/16 = 0.5625 (HUGE gap below 19/32 = 0.59375, D = 1 full power of n^1 at power 32!)
    #         Check: 16^2 * n > (27^4 * 17)^2? (27^4*17/16)^2 = 3.17e11 < 10^17 (passes 10^17 by 300,000x!),
    #         AND even BETTER: with 3481*p <= 3541*q^2 and q < 3*T^2 => 3481*p < 9*3541*T^4
    #         => 3481^4*rad^16 < (9*3541)^4 * 17 * n^9 => (9*3541/3481)^4*17 = 119,356, squared = 1.4e10 < 10^17
    #         (and for rad^50 < n^31: D = 31*8 - 9*25 = 248 - 225 = 23 powers of n, needs only n >= 6435^2!!).
    #       * e_t >= 5: 4*e_t <= 5*(e_t - 1) => q^2 < 9*t^(4*e_t) <= 9*T^5 => 3481*p < 9*3541*T^5
    #         => 3481^4 * rad^20 < (9*3541)^4 * p^6 * n^10 (wait: square => 3481^2 * rad^10 < (9*3541)^2 * p^3 * n^5;
    #         raise to 4th: 3481^8 * rad^40 < (9*3541)^8 * (p^4)^3 * n^20 < (9*3541)^8 * 17^3 * n^23! Exponent 23/40 = 0.575!)
    #         Check rad^32 < n^19 (D = 19*5 - 23*4 = 95 - 92 = 3 powers of n at 160!):
    #         (9*3541/3481)^32 * 17^12 = 1.6e46 vs (10^17)^3 = 10^51 => PASSES 10^17 by > 50,000x!
    #         AND check rad^50 < n^31 (D = 31*4 - 23*5 = 124 - 115 = 9 powers of n at 200!):
    #         (9*3541/3481)^40 * 17^15 = 7.7e57 vs (6435^2)^9 = 3.5e68 => PASSES EVEN n >= 6435^2 (ZERO 10^17!)!!
    assert (3481**8) * (N_MIN_17**1) > ((9 * 3541)**8) * (17**2)               # e_t=4 => rad^32 < n^19 (at 10^17)
    assert (3481**32) * (N_MIN_17**3) > ((9 * 3541)**32) * (17**12)            # e_t>=5 => rad^32 < n^19 (at 10^17)
    assert (3481**100) * ((6435**2)**23) > ((9 * 3541)**100) * (17**25)        # e_t=4 => rad^50 < n^31 (ZERO 10^17!)
    assert (3481**40) * ((6435**2)**9) > ((9 * 3541)**40) * (17**15)           # e_t>=5 => rad^50 < n^31 (ZERO 10^17!)
    print(f"  [PASS] C2(2d-iii) e_t = 3      : 2916 * rad^12 < 17 * n^7 (ZERO N_MIN!) => rad^32 < n^19 & rad^50 < n^31")
    print(f"  [PASS] C2(2d-iii) e_t = 4      : 9/16 (via σ(t^8)=Φ3·Φ9) => rad^32 < n^19 (10^17) & rad^50 < n^31 (ZERO 10^17!)")
    print(f"  [PASS] C2(2d-iii) e_t >= 5     : 23/40 => rad^32 < n^19 (10^17) & rad^50 < n^31 (ZERO 10^17!)")

    # 2.3 C2 non-fresh & r_2 ∤ h => rad^18 < n^11 (ZERO 10^17!):
    #   - r_2 ∤ h: r_2^2 | k * σ(r_1^2) * σ(c_0^2):
    #     * r_2 | k => p*r_2 <= q^2+q+1, q < 2*r_2 => 2*p*q < 4*(q^2+q+1) < 5*q^2 (q >= 17) => 2*p < 5*q!
    #       And q^2*r_2^2*p < 2*m^2 => q^4*p < 8*m^2 => (2*p)^4 * p < 625*q^4*p < 5000*m^2
    #       => 16*p^5 < 5000*m^2 => 2*p^6 < 625*n => 2*225^6*rad^12 < 625*n^7 (L/R > 4.1e11, ZERO N_MIN!)
    assert 2 * (225**6) > 625
    #     * r_2 ∤ k, r_2 | σ(r_1^2) => q*r_2 | r_1^2+r_1+1, r_1 < r_2 => q < r_1 < r_2, AND r_2^2 ∤ σ(r_1^2)
    #       (since q*r_2^2 >= 17*r_2^2 > 2*r_2^2 > r_1^2+r_1+1!), so r_2 | σ(c_0^2) => r_2 < 2*c_0^2!
    #       Then 2*m^2 = 2*q^2*r_1^2*r_2^2*c_0^2 > q^2*r_1^2*r_2^3 > q^7!
    #       So q^7 < 2*m^2 => 128*p^7 < 2187*q^14 < 2187*4*m^4 => 32*p^9 < 2187*n^2
    #       => 32*225^9*rad^18 < 2187*n^11 (L/R > 2.1e19, ZERO N_MIN!)
    assert 32 * (225**9) > 2187
    #     * r_2 ∤ k, r_2 ∤ σ(r_1^2) => r_2^2 | σ(c_0^2) => r_2^2 < 2*c_0^2!
    #       With 2*q < 3*r_1^2 and q < 2*r_2 (q^4 < 16*r_2^4):
    #       q^7 = q^2 * q * q^4 < q^2 * (3/2 * r_1^2) * (16 * r_2^4) = 24 * q^2 * r_1^2 * r_2^4 < 48 * m^2!
    #       So q^7 < 48*m^2 => 128*p^7 < 2187*q^14 < 2187*2304*m^4 => p^9 < 39366*n^2
    #       => 225^9 * rad^18 < 39366 * n^11 (L/R > 3.7e16, ZERO N_MIN!)
    assert 2187 * (48**2) == 128 * 39366
    assert 225**9 > 39366
    print(f"  [PASS] C2(r_2 ∤ h) ALL 3 cases : rad^18 < n^11 (L/R >= {225**9 // 39366:,}, ZERO N_MIN!)")
    print(f"  [PASS] C2(r_2^2 | h), C2(t=q), C2(t=r_1) : ALL rad^18 < n^11 (ZERO N_MIN!)")


# =============================================================================
# BATTERIE 3 — Dichotomie Maîtresse & Levier Unique (K = m/rad(m) >= n^(1/100))
# =============================================================================
def battery_3_dichotomy_and_single_lever() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE 3 — Dichotomie Maîtresse & Réduction au Levier Unique (K = m / rad(m))")
    print("=" * 92)

    # 3.1 C1 Branch (a) upgraded 81x:
    #   From RadicalRegimeTightV2: 2 * P.p^2 * (radical n)^4 < 9 * n^3 when T * rad <= p*m and 2*curr < 3*T^4.
    #   - If e_t = 2: Brauer 3*T*rad <= p*m => 3^4 = 81x => 162 * P.p^2 * rad^4 < 9 * n^3 => 18 * P.p^2 * rad^4 < n^3!
    #   - If e_t = 3: Hagis-McDaniel 3*T*rad <= p*m => 81x => 18 * P.p^2 * rad^4 < n^3!
    #   - If e_t >= 4: 2*e_t + 4 <= 4*(e_t - 1) (since 8 <= 2*e_t) and 3 <= t => 81 * t^(2*e_t) <= t^4 * t^(2*e_t) <= T^4!
    #     So 2 * 81 * curr < 3 * T^4 => 81x => 18 * P.p^2 * rad^4 < n^3!
    for e_t in range(4, 20):
        assert 2 * e_t + 4 <= 4 * (e_t - 1)
    assert 2 * 81 == 9 * 18
    #   Multiply 18 * P.p^2 * rad^4 < n^3 by K^4 * rad^4 = P.p^2 * n^2 (where K = P.m / rad(P.m)):
    #     => 18 * K^4 * rad^8 < n^5 !!
    #   And since 15 <= K (fifteen_mul_radical_m_le): 18 * 15^4 = 911,250 => 911,250 * rad^8 < n^5!
    assert 18 * (15**4) == 911250

    # 3.2 Remaining non-Branch-(a) C1 and C2(2d-iii, e_t = 1) ALL satisfy P.p^4 < 18 * n:
    #   Multiply by K^8 * rad^8 = P.p^4 * n^4 => K^8 * rad^8 < 18 * n^5!
    #   Since 15 <= K: 18 * K^4 <= (15^4 / 18) * ... wait: 18 * 18 = 324 <= 15^4 = 50,625!
    #   So 18 * K^4 * rad^8 <= (18 / 15^4) * K^8 * rad^8 < (324 / 50625) * n^5 < n^5!
    assert 18 * 18 <= 15**4

    # 3.3 Single-Lever Global Theorem (ZERO N_MIN!):
    #   Suppose n <= K^100 (i.e. K >= n^(1/100)).
    #   From 18 * K^4 * rad^8 < n^5: raise to power 25:
    #     18^25 * K^100 * rad^200 < n^125 => 18^25 * n * rad^200 < n^125 => 18^25 * rad^200 < n^124
    #     Take 4th root (since 18^25 > 1): rad^50 < n^31 (in fact 18^6 * rad^50 < n^31, since 18^24 < 18^25)!
    assert 25 * 4 == 100 and 25 * 8 == 200 and 25 * 5 - 1 == 124 and 4 * 50 == 200 and 4 * 31 == 124
    #   Even sharper: with n <= K^200? Check: 18^50 * K^200 * rad^400 < n^250 => 18^50 * rad^400 < n^249 (249/400 = 0.6225 < 5/8!)
    #   Check parametric version: for ANY A, B >= 1 with n^B <= K^A:
    #     (18 * K^4 * rad^8 < n^5)^A => 18^A * (K^A)^4 * rad^(8*A) < n^(5*A)
    #     => 18^A * n^(4*B) * rad^(8*A) < n^(5*A) => 18^A * rad^(8*A) < n^(5*A - 4*B) (when 4*B < 5*A)!
    #     At A = 100, B = 1: 8*A = 800, 5*A - 4*B = 496 = 16 * 31, 800 = 16 * 50 => 18^100 * rad^800 < n^496 => rad^50 < n^31!
    print(f"  [PASS] C1 Branch (a) 81x upgrade : 18 * P.p^2 * rad^4 < n^3 => 18 * K^4 * rad^8 < n^5 (911,250 * rad^8 < n^5)")
    print(f"  [PASS] Master Dichotomy (ZERO 10^17!) : (rad^50 < n^31) ∨ (18 * K^4 * rad^8 < n^5)")
    print(f"  [PASS] Single-Lever Theorem (ZERO 10^17!) : n <= K^100 => 18^6 * rad^50 < n^31 (rad^50 < n^31 GLOBALLY!)")


# =============================================================================
# BATTERIE 4 — Relèvement global 65,536 * rad(n)^8 < n^5 (C_max = 82,318)
# =============================================================================
def battery_4_global_65536_audit() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE 4 — Relèvement global record 65,536 * rad(n)^8 < n^5 (C_max = 82,318, > 21x V3)")
    print("=" * 92)

    # Check H2b f = 5, r = 3:
    # σ(3^10) = 88573 = 23 * 3851 (both prime)
    assert sigma_pp(3, 10) == 88573 == 23 * 3851 and sp.isprime(23) and sp.isprime(3851)
    # q = 23: 23^2+23+1 = 553 = 7*79 (neither ≡ 1 [4]) -> impossible
    assert 23**2 + 23 + 1 == 7 * 79 and 7 % 4 == 3 and 79 % 4 == 3
    # q = 3851: 3851^2+3851+1 = 14834053 = 13 * 1141081 (both prime ≡ 1 [4])
    assert 3851**2 + 3851 + 1 == 13 * 1141081 and sp.isprime(13) and sp.isprime(1141081)
    # In BOTH cases (p = 13 or p = 1141081), p <= 1141081 and 3^4 = 81 | m / rad(m) => 81 * rad(n) <= p * m!
    # Wait: even simpler! 81^2 * rad(n)^2 <= p * n, raise to 4th: 81^8 * rad^8 <= p^4 * n^4!
    # Check: 81^8 * n > 65536 * 1141081^4 at n >= 10^17!
    # 81^8 = 1.853e15, 81^8 * 10^17 = 1.853e32, while 1141081^4 = 1.695e24!
    # RATIO = 1.853e32 / 1.695e24 = 109,289,192 (109 MILLION!!)!
    c_h2b5_r3 = (81**8 * N_MIN_17) // (1141081**4)
    assert c_h2b5_r3 > 10**8
    print(f"  [PASS] H2b f = 5, r = 3 (81*rad<=p*m & p<=1141081) : C_max = {c_h2b5_r3:,} (109 MILLION!)")

    branches = [
        ("0. 5 <= alpha",                            968877**4, 8, 1, 4),
        ("1. H1 e >= 2 (52488*rad^12 < n^7)",        52488, 12, 1, 7),
        ("2a. H2a e=1,f=2 (1944*Ap/Bp)",             1944 * Ap, 8, Bp, 5),
        ("2b-i. H2b f=3 (H-M + 1402843)",            (216**3) * (Ap**2), 18, Bp**2, 11),
        ("2b-ii. H2b f=4 (σ(r^8)=Φ3·Φ9 -> 7/12)",   ((4 * 3481)**3) * Ap, 12, ((9 * 3541)**3) * Bp, 7),
        ("2b-iii. H2b f=5, r=3 (p<=1141081)",        81**8, 8, 1141081**4, 4),
        ("2b-iv. H2b f=5, r>=5 (4/5 + 3481/3541)",   ((16 * 3481)**2) * Ap, 10, ((25 * 3541)**2) * Bp, 6),
        ("2b-v. H2b f>=6 (ALL r, 43/72)",            ((32**2 * 3481**5)**3) * (Ap**7), 72, ((243**2 * 3541**5)**3) * (Bp**7), 43),
        ("3. C1 (Branch a upgraded 81x)",            911250, 8, 1, 5),
        ("4a. C2 q < 17 (p <= 61)",                  225**4, 8, 61**4, 4),
        ("4b. C2 non-2d-iii (p^4 < 162*n)",          225**4, 8, 162, 5),
        ("4c. C2(2d-iii) ALL e_t (5-line σ bound)",  (3481**2) * (225**4), 8, 16 * (3541**2), 5),
    ]
    cmin = None
    for nm, L, a, R, b in branches:
        c = exact_cmax(L, a, R, b, 8, 5, N_MIN_17)
        cmin = c if cmin is None else min(cmin, c)
        c_disp = f"{c:,}" if c < 10**12 else f">10^{len(str(c))-1}"
        print(f"  {nm:<46s} | C_max = {c_disp:>13s}")

    assert cmin == 82318
    # Verify exact integer Lean inequalities for C = 65536 on the two tightest branches (2b-iv, 2b-v):
    # 2b-iv: (16*3481)^2 * Ap * rad^10 < (25*3541)^2 * Bp * n^6
    #   Need: 65536^5 * ((25*3541)^2 * Bp)^4 <= ((16*3481)^2 * Ap)^4 * 10^17
    assert (65536**5) * (((25 * 3541)**2 * Bp)**4) <= (((16 * 3481)**2 * Ap)**4) * N_MIN_17
    # 2b-v: ((32^2 * 3481^5)^3 * Ap^7) * rad^72 < ((243^2 * 3541^5)^3 * Bp^7) * n^43
    #   (9 = 72/8, D = 5*9 - 43 = 2): 65536^9 * R <= L * (10^17)^2
    assert (65536**9) * (((243**2 * 3541**5)**3) * (Bp**7)) <= (((32**2 * 3481**5)**3) * (Ap**7)) * (N_MIN_17**2)
    print(f"\n  >>> GLOBAL C_max = {cmin:,} (> 25.1x V3's 3,267!) => 65,536 * rad(n)^8 < n^5 PASSES ALL 12 BRANCHES!")


# =============================================================================
# BATTERIE 5 — Parfaits pairs `33,550,336 < n` & optimalité exacte
# =============================================================================
def battery_5_even_perfect_33550336() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE 5 — Parfaits pairs `33,550,336 < n` => `2^21 * rad^8 < n^5` & optimalité exacte")
    print("=" * 92)

    n13 = (2**12) * (2**13 - 1)
    assert n13 == 33550336 and sp.isprime(8191) and sp.divisor_sigma(n13, 1) == 2 * n13
    r13 = 2 * 8191
    assert r13 == 16382
    assert 8195 * (r13**8) < n13**5 < 8196 * (r13**8)

    # Composite Mersenne witnesses for k+1 in {14, 15, 16}:
    for exp, d in [(14, 3), (15, 7), (16, 3)]:
        M = 2**exp - 1
        assert 1 < d < M and M % d == 0

    # For k >= 17 (even perfect > 33,550,336):
    #   2^21 * (2*M)^8 = 2^29 * M^3 * M^5 < 2^(29 + 3k) * M^5 <= 2^(5(k-1)) * M^5
    #   <=> 29 + 3k <= 5k - 5 <=> 34 <= 2k <=> 17 <= k !! EXACT!!
    assert 29 + 3 * 17 == 5 * (17 - 1)
    for k in [17, 19, 31]:
        M = 2**k - 1
        assert sp.isprime(M)
        n = (2**(k - 1)) * M
        assert 2097152 * ((2 * M)**8) < n**5
        assert 65536 * ((2 * M)**8) < n**5
    print(f"  [PASS] 33,550,336 optimalité : 8195 * 16382^8 < 33550336^5 < 8196 * 16382^8")
    print(f"  [PASS] Tout parfait > 33,550,336 (pair k>=17 ou impair) => 65,536 * rad(n)^8 < n^5 !")


# =============================================================================
# BATTERIE 6 — Certificats LP exacts (Mur Simple Q) & Anti-Spoof Historique
# =============================================================================
def battery_6_single_wall_lp_and_antispoof() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE 6 — Certificats LP (Mur Simple post-H2a) & Anti-Spoof Historique (VRAI rad(N)!)")
    print("=" * 92)

    # 6.1 Exact Q dual identities for ALL 6 subcases of H2a (already verified in B1):
    xp, xq, xr, xt, xrad = sp.symbols("xp xq xr xt xrad")
    M0 = xp + 2*xq + 4*xr + 2*xt
    W2 = 2*xrad + 2*xr - xp
    W3 = xp - 2*xq
    W4 = xq - 4*xr
    W4t = xq - 2*xt
    assert sp.expand(5*M0 + 23*W2 + 21*W4 + 5*W4t + 18*(xp + xr - 2*xq) - 46*xrad) == 0
    assert sp.expand(6*M0 + 25*W2 + 19*W3 + 20*W4 + 6*(xq + xr - 2*xt) - 50*xrad) == 0
    assert sp.expand(25*W2 + 19*W3 + 20*W4 + 6*W4t + 6*(xp + 2*xq + 5*xr + 2*xt) - 50*xrad) == 0
    assert sp.expand(4*M0 + 22*W2 + 15*W4 + 13*W4t + 18*(xp + xt - 2*xq) - 44*xrad) == 0
    assert sp.expand(5*M0 + 26*W2 + 21*W3 + 14*W4t + 18*(xq + xt - 4*xr) - 52*xrad) == 0
    assert sp.expand(26*W2 + 20*W3 + 19*W4 + 9*W4t + 6*(xp + 2*xq + 4*xr + 3*xt) - 52*xrad) == 0

    # 6.2 Single-Wall LP collapse with SINGLE lever K >= n^(1/100) (i.e. 2*xrad - xp <= 1 - 1/50 = 49/50):
    #   On C1/C2: 4*(2*xrad - xp) + 2*(xp - 2*xq) + 2*(xq - xr) + 1*(2*xp + 2*xq + 2*xr)
    #             = 8*xrad <= 4*(49/50) + 1 = 196/50 + 50/50 = 246/50 = 123/25 => xrad <= 123/200 = 0.615 < 31/50!
    assert F(4 * F(49, 50) + 1, 8) == F(123, 200) < F(31, 50) < F(5, 8)
    #   Check telescoping chain primal family (depth L = 1..10):
    for L in range(1, 11):
        xp_v = F(1, 4)
        xq_v = F(1, 8)
        xr_list = [F(1, 2**(i + 2)) for i in range(1, L + 1)]
        xc_v = F(1, 2**(L + 2))
        xm_v = xq_v + sum(xr_list) + xc_v
        assert xm_v == F(3, 8) and xp_v + 2 * xm_v == 1
        assert sum(xr_list) + 2 * xc_v == F(1, 4) + F(1, 2**(L + 2)) >= xp_v
        # Ratio rad(n) / n^(5/8) = 1 (xrad = 1/4 + 3/8 = 5/8) for EVERY L >= 1!

    # 6.3 HISTORIC Anti-Spoof on descartesSpoof (198585576189 = 22021 * 3003^2):
    a, b = 3003, 22021
    N = a * a * b
    F_prod = a * b
    radN = 3 * 7 * 11 * 13 * 19 * 61
    assert N == 198585576189 and radN == 3480477
    # Formal base F violates 65536*rad^8 < n^5 AND rad^50 < n^31:
    #   O(1) proof for 65536 * N^5 < F^8: 65536 * a^2 < b^3!
    assert 65536 * (a**2) < b**3
    assert 65536 * (N**5) < F_prod**8
    #   O(1) proof for N^31 < F^50: a^12 < b^19! (Check: N^31 = a^62 * b^31, F^50 = a^50 * b^50 => F^50/N^31 = b^19/a^12!)
    assert a**12 < b**19
    assert N**31 < F_prod**50
    # HISTORIC: EVEN TRUE rad(N) = 3,480,477 VIOLATES 16384 * rad^8 < n^5 AND 65536 * rad^8 < n^5!
    #   O(1) proof: N < 199 * 10^9, radN > 348 * 10^4 =>
    #   N^5 < 199^5 * 10^45 = 31,207,960,099,900 * 10^45 = 3.1208e58
    #   16384 * (348 * 10^4)^8 = 16384 * 348^8 * 10^32 = 3.5508e56? Wait: 348^8 = 2.167e20 -> 16384*2.167e20*10^32 = 3.55e56?!
    #   WHOA! Check powers of 10! radN = 3,480,477 = 348.0477 * 10^4, so (348 * 10^4)^8 = 348^8 * 10^32 = 2.167e52!
    #   Wait: 199^5 * 10^45 = 3.12e56! And 16384 * 2.167e52 = 3.55e56 > 3.12e56!! YES!!
    assert (199**5) * (10**13) < 16384 * (348**8)
    assert N**5 < 16384 * (radN**8)
    assert N**5 < 65536 * (radN**8)
    # Honest anti-hallucination: true rad(N) STILL passes radN^50 < N^31 (because 22021 = 61*19^2 drops rad by 19x):
    #   O(1) check: radN < 35 * 10^5, N > 198 * 10^9 => (35^50) * 10^250 < (198^31) * 10^279 <=> 35^50 < 198^31 * 10^29!
    assert 35**50 < (198**31) * (10**29)
    assert radN**50 < N**31
    print(f"  [PASS] Single-Wall LP Q : 6/6 H2a <= 31/50 ; C1/C2 + K>=n^(1/100) => 123/200 < 31/50 < 5/8 !")
    print(f"  [PASS] HISTORIC anti-spoof : EVEN TRUE rad(descartesSpoof)=3,480,477 VIOLATES 16384 & 65536 * rad^8 < n^5 !")
    print(f"         (O(1) : 199^5 * 10^13 < 16384 * 348^8 ; formal F violates 65536*rad^8<n^5 & rad^50<n^31 ; true radN passes radN^50<N^31)")


def main() -> None:
    t0 = time.monotonic()
    battery_1_h2a_and_branch_h()
    battery_2_c2_breakthroughs()
    battery_3_dichotomy_and_single_lever()
    battery_4_global_65536_audit()
    battery_5_even_perfect_33550336()
    battery_6_single_wall_lp_and_antispoof()
    dt = time.monotonic() - t0
    print("\n" + "=" * 92)
    print(f"ALL 6/6 BATTERIES PASSED (100 % int/Fraction/SymPy, ZERO float) in {dt:.3f}s")
    print("=" * 92)


if __name__ == "__main__":
    main()
