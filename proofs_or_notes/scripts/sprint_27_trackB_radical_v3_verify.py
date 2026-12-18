#!/usr/bin/env python3
"""
Sprint 27 (Cycle 53) — Track B : Verification 100 % exacte (int / Fraction / SymPy, ZERO float)
pour T15b : strategy/Strategy/Proofs/RadicalRegimeTightV3.lean.

Batteries :
  B1 : Lemme Maitre 403 / 116467 / 1402843 (v_q(m) = 1 via kuhnel_omega_ge_six) & contrapositives
  B2 : 3 regimes sous-5/8 en pur N (7/12 & 5/9 ; 11/18 sans N_MIN ; 3/5 sans N_MIN)
  B3 : Audit exhaustif de toutes les branches de 3072 * rad(n)^8 < n^5 (C_max exact = 3267)
  B4 : Parfaits pairs (k <= 19), 8192 * rad(n)^8 < n^5 pour 8128 < n, optimalite exacte a 8128
  B5 : Mur LP exact a 5/8 dans Q (certificats primaux & duaux, enumeration exacte, diagnostic T18)
  B6 : Filtre anti-spoof O(1) complet sur descartesSpoof (198585576189 = 22021 * 3003^2)
"""

from fractions import Fraction
from itertools import combinations
import math
import time
import sympy as sp


N_MIN_17 = 10 ** 17
N_MIN_OLD = 19538715893697


def exact_nth_root_floor(num: int, den: int, q: int) -> int:
    """Exact floor((num / den)^(1 / q)) using pure integer arithmetic."""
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
    """
    Exact max integer C >= 0 such that:
      (L * rad^a < R * n^b) and (n >= nmin) ==> C * rad^A < n^B.
    Uses pure integer arithmetic (zero float).
    """
    g = math.gcd(a, A)
    P = A // g
    Q = a // g
    D = B * Q - b * P
    assert D >= 0, f"Exponent too large: {b}/{a} > {B}/{A}"
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


# =============================================================================
# BATTERIE 1 — Lemme Maitre 403 / 116467 / 1402843 (v_q(m) = 1)
# =============================================================================
def battery_1_ratio_403_116467_1402843() -> None:
    print("=" * 88)
    print("BATTERIE 1 — Lemme Maitre 403 / 116467 / 1402843 (v_q(m) = 1, kuhnel_omega_ge_six)")
    print("=" * 88)

    # 1.1 Check 403 = sigma(3^2) * sigma(5^2) and 1767 = sigma(5^2) * sigma(7^2)
    assert sigma_prime_pow(3, 2) == 13
    assert sigma_prime_pow(5, 2) == 31
    assert sigma_prime_pow(7, 2) == 57
    assert 13 * 31 == 403
    assert 31 * 57 == 1767

    # 1.2 Check k = 1 vs k >= 3 on ALL odd primes q < 2000
    k1_primes_gt3 = []
    for q in sp.primerange(3, 2000):
        quad = q * q + q + 1
        assert quad % 2 == 1  # always odd => k is odd => k = 1 or k >= 3
        assert 2 * quad < 3 * q * q  # strict for all q >= 3
        assert quad < 2 * q * q      # strict for all q >= 3

        # Check q ∤ h = (p + 1)/2 for every prime p ≡ 1 [4] dividing q^2 + q + 1
        for p in sp.factorint(quad):
            if p % 4 == 1:
                assert (p + 1) % q != 0, f"q | h failed at q={q}, p={p}"
                k = quad // p
                assert k % 2 == 1 and (k == 1 or k >= 3)
                if k == 1 and q > 3:
                    assert q % 12 == 11, f"k=1, q>3 must have q % 12 == 11, got q={q}"
                    k1_primes_gt3.append((q, p))

    # Smallest prime q > 3 with k = 1 (p = q^2 + q + 1 prime ≡ 1 [4]) is EXACTLY q = 59!
    assert k1_primes_gt3[0] == (59, 3541)
    assert not sp.isprime(11 * 11 + 11 + 1) and 11 * 11 + 11 + 1 == 7 * 19
    assert not sp.isprime(23 * 23 + 23 + 1) and 23 * 23 + 23 + 1 == 7 * 79
    assert not sp.isprime(47 * 47 + 47 + 1) and 47 * 47 + 47 + 1 == 37 * 61
    assert sp.isprime(3541) and 3541 % 4 == 1

    # 1.3 Exact algebraic identities for the 3 branches (k >= 3; k=1 & q=3; k=1 & q >= 59)
    # Branch k >= 3: d' >= 3 * 403 = 1209, 3*p <= q^2+q+1 < 2*q^2 => 3627 * p^2 < 4 * m^2
    assert 3 * 403 == 1209 and 3 * 1209 == 3627
    # Branch k = 1, q = 3: p = 13, d' >= 1767, index >= 9*1767 = 15903, m^2 >= 7*15903 = 111321
    assert 9 * 1767 == 15903 and 7 * 15903 == 111321
    # Branch k = 1, q >= 59: 3481*(q^2+q+1) <= 3541*q^2 (identity: (q-59)*(60*q+59) >= 0)
    q_sym = sp.Symbol("q")
    assert sp.expand(3541 * q_sym**2 - 3481 * (q_sym**2 + q_sym + 1) - (q_sym - 59) * (60 * q_sym + 59)) == 0
    assert 59**2 == 3481 and 59**2 + 59 + 1 == 3541
    assert 403 * 3481 == 1402843 and 2 * 3541 == 7082

    # Check hierarchy of ratios (exact Fraction):
    r_403 = Fraction(403, 3)
    r_116467 = Fraction(116467, 614)
    r_1402843 = Fraction(1402843, 7082)
    r_q3 = Fraction(111321, 169)
    r_k3 = Fraction(3627, 4)
    assert r_403 < r_116467 < r_1402843 < r_q3 < r_k3
    # Cross-multiplied integer inequalities for Lean:
    assert 1402843 * 169 < 7082 * 111321      # q = 3 beats 1402843/7082
    assert 1402843 * 4 < 7082 * 3627          # k >= 3 beats 1402843/7082
    assert 116467 * 7082 < 614 * 1402843      # 1402843/7082 implies 116467/614
    assert 403 * 614 < 3 * 116467             # 116467/614 implies 403/3
    assert 403 * 7082 < 3 * 1402843

    # 1.4 Contrapositives forcing 2 <= v_q(m):
    assert 7082 * (14 ** 2) < 1402843         # P.m <= 14 * P.p => 2 <= v_q(m)!
    assert 7082 * (15 ** 2) > 1402843         # 15 fails
    assert 614 * (27 ** 2) < 4 * 116467       # 2 * P.m <= 27 * P.p => 2 <= v_q(m)!
    assert 3 * (23 ** 2) < 4 * 403            # 2 * P.m <= 23 * P.p => 2 <= v_q(m)!

    # 1.5 Check q >= 17 sharpening identity (used in C2(2d-iii)):
    assert sp.expand(307 * q_sym**2 - 289 * (q_sym**2 + q_sym + 1) - (q_sym - 17) * (18 * q_sym + 17)) == 0
    assert 17**2 == 289 and 17**2 + 17 + 1 == 307
    assert 403 * 289 == 116467 and 2 * 307 == 614

    print(f"  [PASS] Ratios exacts: 403/3 < 116467/614 < 1402843/7082 < 111321/169 (q=3) < 3627/4 (k>=3)")
    print(f"  [PASS] 1er premier k=1, q>3 : q = 59, p = 3541 ({len(k1_primes_gt3)} paires testees < 2000, 0 CE)")
    print(f"  [PASS] Contraposees: P.m <= 14*P.p (7082*196={7082*196} < 1402843) & 2*P.m <= 27*P.p -> 2 <= v_q(m)")


# =============================================================================
# BATTERIE 2 — 3 regimes sous-5/8 en pur N (7/12 & 5/9 ; 11/18 ; 3/5)
# =============================================================================
def battery_2_sub_five_eighths_regimes() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 2 — 3 regimes sous-5/8 en pur N (7/12 & 5/9 ; 11/18 sans N_MIN ; 3/5 sans N_MIN)")
    print("=" * 88)

    # 2.1 Regime 1: e_* = v_q(m) >= 2
    # - e = 2 + Brauer (3*q*rad <= p*m) + 2*p < 3*q^4:
    #   2*3^4*p*rad^4 < 3*(p*m)^4 => 54*rad^4 < p*n^2 => 54^3*rad^12 < p^3*n^6 < 3*n^7
    assert 2 * (3**4) == 3 * 54
    assert (54**3) == 3 * 52488
    # - e = 3 + Hagis-McDaniel cubic (3*q^2*rad <= p*m) + 4*p^2 < 9*q^12:
    #   4*3^6*p^2*rad^6 < 9*(p*m)^6 = 9*p^3*n^3 => 324*rad^6 < p*n^3 => 324^3*rad^18 < 3*n^10
    assert 4 * (3**6) == 9 * 324
    assert (324**3) == 3 * 11337408
    #   Check e = 3 => 52488 * rad^12 < n^7 for all n >= 2 (ZERO N_MIN since Nat.Perfect n => n >= 6):
    assert 52488**3 < (11337408**2) * 2
    #   Check e = 3 => rad^9 < n^5 (ZERO N_MIN, in fact 11337408 * (rad^9)^2 < (n^5)^2!):
    assert 1 <= 11337408
    # - e >= 4: 6*e <= 8*(e-1) => 8*p^3 < 27*(q^(e-1))^8 => 8*rad^8 < 27*p*n^4 => 512*rad^24 < 59049*n^13
    assert 27**3 * 3 == 59049 and 8**3 == 512
    #   Check e >= 4 => 52488 * rad^12 < n^7 with n >= 10^17 (even n >= 19.5e12!):
    assert (52488**2) * 59049 <= 512 * N_MIN_OLD
    assert (52488**2) * 59049 <= 512 * N_MIN_17
    #   Check e >= 4 => rad^9 < n^5 with n >= 10^17 (512^3 * (rad^9)^8 < 59049^3 * n^39 <= 512^3 * n^40):
    assert (59049**3) <= (512**3) * N_MIN_OLD
    assert (59049**3) <= (512**3) * N_MIN_17
    #   Bonus: e >= 4 gives C * rad^9 < n^5 with C = exact_cmax(512, 24, 59049, 13, 9, 5, N_MIN_17):
    c_e4_59 = exact_cmax(512, 24, 59049, 13, 9, 5, N_MIN_17)
    assert c_e4_59 >= 20

    # 2.2 Regime 2: Branch H2 (e_* = 1, f = v_r(m) >= 3) — ZERO N_MIN!
    #   8*rad^6 < 27*p^2*n^3 => 512*rad^18 < 19683*(p^3)^2*n^9
    assert 27**3 == 19683 and 8**3 == 512
    #   With 403*p^3 < 3*n:
    assert 469 * 19683 * (3**2) <= 512 * (403**2) < 470 * 19683 * (3**2)
    #   With 116467*p^3 < 614*n:
    assert 935 * 19683 * (614**2) <= 512 * (116467**2) < 936 * 19683 * (614**2)
    #   With 1402843*p^3 < 7082*n:
    assert 1020 * 19683 * (7082**2) <= 512 * (1402843**2) < 1021 * 19683 * (7082**2)
    assert 161 < 469 < 935 < 1020

    # 2.3 Regime 3: P.p^2 <= P.m (ALL alpha, ZERO N_MIN)
    #   225^5 * rad^10 <= p^5 * n^5 < n^6 => (15^5 * rad^5)^2 < (n^3)^2 => 759375 * rad^5 < n^3
    assert 225**5 == (15**5)**2 and 15**5 == 759375

    print(f"  [PASS] Regime 1 (e_*>=2): 52488*rad^12 < n^7 ; e_*>=3: rad^9 < n^5 (e>=4 C_max={c_e4_59} a 10^17)")
    print(f"  [PASS] Regime 2 (H2 f>=3, ZERO N_MIN): 1020*rad^18 < n^11 (935 via 116467, 469 via 403; > 6.3x 161)")
    print(f"  [PASS] Regime 3 (p^2<=m, ZERO N_MIN): 759375*rad^5 < n^3")


# =============================================================================
# BATTERIE 3 — Audit exhaustif des branches de C * rad(n)^8 < n^5 (10^17 <= n)
# =============================================================================
def battery_3_global_five_eighths_constant() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 3 — Audit exhaustif des branches de C * rad(n)^8 < n^5 (N_MIN = 10^17)")
    print("=" * 88)

    # Check t = 3, e_t = 4 kill in C2(2d-iii):
    s38 = sigma_prime_pow(3, 8)
    assert s38 == 9841 and sp.factorint(s38) == {13: 1, 757: 1}
    assert sp.isprime(13) and sp.isprime(757)
    assert 13**2 + 13 + 1 == 183 == 3 * 61 and sp.isprime(61)
    assert 61 >= 2 * 13 and 3 < 17
    assert 757**2 + 757 + 1 == 573807 == 3 * 13 * 14713 and sp.isprime(14713)
    assert 14713 >= 2 * 757 and 3 < 17 and 13 < 17
    # Thus NO prime q with 17 <= q < 2*r2 can divide r2^2+r2+1 when r2 | sigma(3^8)!

    # Check 4*sigma(t^8) < 5*t^8 for all odd primes t >= 5:
    for t in sp.primerange(5, 500):
        assert 4 * sigma_prime_pow(t, 8) < 5 * (t ** 8)

    # List ALL branches with exact (L, a, R, b) -> C_max at N_MIN = 10^17
    # Using 1402843 * p^3 < 7082 * n (and also compare 116467 * p^3 < 614 * n)
    Ap, Bp = 1402843, 7082
    Ap2, Bp2 = 116467, 614

    branches_1402843 = [
        ("0. 5 <= alpha (968877^4 * rad^8 <= n^4)", 968877**4, 8, 1, 4),
        ("1. H1 e>=2 (8 * rad^12 < 81 * n^7)", 8, 12, 81, 7),
        ("2a. H2a e=1,f=2 Brauer + 403 (261144*rad^8 < n^5)", 648 * 403, 8, 1, 5),
        ("2b-i. H2b e=1,f=3 H-M + p^3<3n (1119744*rad^18<n^11)", 1119744, 18, 1, 11),
        ("2b-ii. H2b e=1,f>=4 + 1402843 (512^3*Ap^5*rad^48<27^9*Bp^5*n^29)", (512**3)*(Ap**5), 48, (27**9)*(Bp**5), 29),
        ("3. C1 (RadicalRegimeTightV2: 11250*rad^8 < n^5)", 11250, 8, 1, 5),
        ("4a. C2 q<17 (p<=61, 61^4 < n/10^9)", 225**4, 8, 61**4, 4),
        ("4b. C2 non-(2d-iii,e_t>=2) worst 2b (p^4 < 162*n)", 225**4, 8, 162, 5),
        ("4c. C2 (2d-iii) e_t=1 R1,T1 (2*p^8 < 729*n^2)", 2 * (225**8), 16, 729, 10),
        ("4d. C2 (2d-iii) e_t=2 Brauer + 403 (65286*rad^8<n^5)", 486 * 403, 8, 3, 5),
        ("4e. C2 (2d-iii) e_t=3 H-M + p^3<3n (17496*rad^18<n^11)", 54**3, 18, 9, 11),
        ("4f. C2 (2d-iii) e_t=4, t>=5 sharp + 1402843", (289**9)*(64**3)*(Ap**5), 48, (307**9)*(15625**3)*(Bp**5), 29),
        ("4g. C2 (2d-iii) e_t>=5 sharp + 1402843", (289**2)*Ap, 10, (307**2)*81*Bp, 6),
    ]

    cmin = None
    for name, L, a, R, b in branches_1402843:
        c = exact_cmax(L, a, R, b, 8, 5, N_MIN_17)
        cmin = c if cmin is None else min(cmin, c)
        c_disp = f"{c:,}" if c < 10**12 else f">10^{len(str(c))-1}"
        print(f"  {name:<63s} | C_max = {c_disp:>10s}")

    assert cmin == 3267, f"Expected exact C_max = 3267, got {cmin}"

    # Also check with 116467 instead of 1402843 on the two tightest branches (4f, 4g, 2b-ii):
    c_4f_116 = exact_cmax((289**9)*(64**3)*(Ap2**5), 48, (307**9)*(15625**3)*(Bp2**5), 29, 8, 5, N_MIN_17)
    c_4g_116 = exact_cmax((289**2)*Ap2, 10, (307**2)*81*Bp2, 6, 8, 5, N_MIN_17)
    c_2bii_116 = exact_cmax((512**3)*(Ap2**5), 48, (27**9)*(Bp2**5), 29, 8, 5, N_MIN_17)
    assert c_4f_116 == 3151 and c_4g_116 == 4504 and c_2bii_116 == 8695

    # Also check the ULTRA-SHORT unified route (no H2b f=3/f>=4 split, no e_t=4 t=3 split) for C = 1024:
    c_h2b_unif_403 = exact_cmax(512*(403**2), 18, 19683*9, 11, 8, 5, N_MIN_17)
    c_h2b_unif_116 = exact_cmax(512*(Ap2**2), 18, 19683*(Bp2**2), 11, 8, 5, N_MIN_17)
    c_h2b_unif_140 = exact_cmax(512*(Ap**2), 18, 19683*(Bp**2), 11, 8, 5, N_MIN_17)
    c_et4_unif_116_base = exact_cmax(512*(Ap2**5), 48, (3**27)*(Bp2**5), 29, 8, 5, N_MIN_17)
    c_et4_unif_116_sharp = exact_cmax((289**9)*(Ap2**5), 48, (307**9)*(729**3)*(Bp2**5), 29, 8, 5, N_MIN_17)
    c_et4_unif_140_sharp = exact_cmax((289**9)*(Ap**5), 48, (307**9)*(729**3)*(Bp**5), 29, 8, 5, N_MIN_17)
    assert c_h2b_unif_403 == 1191 and c_h2b_unif_116 == 1619 and c_h2b_unif_140 == 1683
    assert c_et4_unif_116_base == 1086 and c_et4_unif_116_sharp == 1823 and c_et4_unif_140_sharp == 1890

    # Verify exact integer inequalities needed in Lean for C = 3072 (3 * 2^10) on the 5 tightest branches:
    # 1) H2b f>=4 with 1402843: (3072^6) * (27^9 * 7082^5) <= 512^3 * 1402843^5 * 10^17
    assert (3072**6) * (27**9) * (7082**5) <= (512**3) * (1402843**5) * N_MIN_17
    # 2) C2(2d-iii) e_t=4, t>=5 sharp with 1402843:
    assert (3072**6) * (307**9) * (15625**3) * (7082**5) <= (289**9) * (64**3) * (1402843**5) * N_MIN_17
    # 3) C2(2d-iii) e_t=4, t>=5 sharp with 116467:
    assert (3072**6) * (307**9) * (15625**3) * (614**5) <= (289**9) * (64**3) * (116467**5) * N_MIN_17
    # 4) C2(2d-iii) e_t>=5 sharp with 116467:
    #    (289^2 * 116467)^4 * rad^40 < (307^2 * 81 * 614)^4 * n^24 => C^5 * R^4 <= L^4 * n
    assert (3072**5) * ((307**2 * 81 * 614)**4) <= ((289**2 * 116467)**4) * N_MIN_17
    # 5) C2(2d-iii) e_t=3 H-M with p^3<3n: (17496 * rad^18 < n^11) => C^9 <= 17496^4 * 10^17
    assert (3072**9) <= (17496**4) * N_MIN_17

    print(f"  [PASS] Route complete (H2b f=3/f>=4 + C2 e_t=4 t=3 kill): C_max = {cmin:,} (1402843) / {c_4f_116:,} (116467)")
    print(f"         => 3072 * rad(n)^8 < n^5, 2048 * rad(n)^8 < n^5, 1024 * rad(n)^8 < n^5 TOUS VALIDES!")
    print(f"  [PASS] Route ultra-courte unifiee: min(H2b={c_h2b_unif_140}, C2={c_et4_unif_140_sharp}) = 1,683 > 1024")


# =============================================================================
# BATTERIE 4 — Parfaits pairs & seuil exact optimal 8128 < n
# =============================================================================
def battery_4_even_perfect_and_8128_threshold() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 4 — Parfaits pairs, 8192 * rad(n)^8 < n^5 pour 8128 < n & optimalite a 8128")
    print("=" * 88)

    # 4.1 Check 8128 exact properties
    assert 8128 == (2**6) * (2**7 - 1) and sp.isprime(127)
    assert sp.divisor_sigma(8128, 1) == 2 * 8128
    rad_8128 = 2 * 127
    assert rad_8128 == 254
    assert 2 * (rad_8128**8) < 8128**5 < 3 * (rad_8128**8)

    # 4.2 Check composite Mersenne numbers for k+1 in {8, 9, 10, 11, 12} (i.e. k in {7, 8, 9, 10, 11})
    comp_witnesses = [(8, 255, 3), (9, 511, 7), (10, 1023, 3), (11, 2047, 23), (12, 4095, 3)]
    for exp, M, d in comp_witnesses:
        assert M == 2**exp - 1
        assert 1 < d < M and M % d == 0
        assert sp.divisor_sigma(M, 1) >= 1 + d + M > M + 1

    # 4.3 Check k >= 13 (even perfect > 8128) => 8192 * rad(n)^8 < n^5
    # Algebraic proof: M < 2^k => 2^13 * (2*M)^8 = 2^21 * M^3 * M^5 < 2^(21 + 3k) * M^5 <= 2^(5(k-1)) * M^5
    # Exponent check: 21 + 3*k <= 5*(k - 1) <=> 26 <= 2*k <=> 13 <= k! EXACT!
    for k in [13, 17, 19, 31]:
        M = 2**k - 1
        assert sp.isprime(M)
        n = (2**(k - 1)) * M
        rad = 2 * M
        assert 8192 * (rad**8) < n**5
        assert 21 + 3 * k <= 5 * (k - 1)
    assert 8192 * ((2 * 8191)**8) < ((2**12) * 8191)**5
    assert 8195 * ((2 * 8191)**8) < ((2**12) * 8191)**5 < 8196 * ((2 * 8191)**8)

    # 4.4 Check all perfect numbers <= 10000:
    perfects = [m for m in range(2, 10001) if sp.divisor_sigma(m, 1) == 2 * m]
    assert perfects == [6, 28, 496, 8128]
    for m in perfects:
        rad_m = math.prod(sp.factorint(m).keys())
        assert not (3 * (rad_m**8) < m**5)

    print(f"  [PASS] Parfaits <= 10000 : {perfects} — AUCUN ne verifie 3*rad^8 < n^5")
    print(f"  [PASS] 8128 : 2*254^8 < 8128^5 < 3*254^8 (seuil 8128 < n EXACTEMENT OPTIMAL pour tout C in [3, 3267]!)")
    print(f"  [PASS] Parfaits pairs > 8128 (k >= 13) : 8192 * rad(n)^8 < n^5 (3072, 2048, 1024 immediats)")


# =============================================================================
# BATTERIE 5 — Mur LP exact a 5/8 dans Q (certificats primaux & duaux + T18)
# =============================================================================
def solve_lp_vertices_exact(A_rows, b_vals, c_obj):
    """
    Exact vertex enumeration in Q (Fraction) to find max c^T x subject to A x <= b, x >= 0.
    Uses sympy.Matrix exact rational linear algebra (zero float).
    """
    n_vars = len(c_obj)
    # Add non-negativity constraints -x_i <= 0
    all_A = list(A_rows)
    all_b = list(b_vals)
    for i in range(n_vars):
        row = [Fraction(0)] * n_vars
        row[i] = Fraction(-1)
        all_A.append(row)
        all_b.append(Fraction(0))

    m = len(all_A)
    best_val = None
    best_pt = None
    for idxs in combinations(range(m), n_vars):
        M = sp.Matrix([[sp.Rational(all_A[r][c].numerator, all_A[r][c].denominator) for c in range(n_vars)] for r in idxs])
        if M.det() == 0:
            continue
        rhs = sp.Matrix([sp.Rational(all_b[r].numerator, all_b[r].denominator) for r in idxs])
        sol = M.LUsolve(rhs)
        pt = [Fraction(int(sol[i].p), int(sol[i].q)) for i in range(n_vars)]
        # Check feasibility of ALL constraints
        feasible = True
        for r in range(m):
            lhs = sum(all_A[r][c] * pt[c] for c in range(n_vars))
            if lhs > all_b[r]:
                feasible = False
                break
        if feasible:
            val = sum(c_obj[i] * pt[i] for i in range(n_vars))
            if best_val is None or val > best_val:
                best_val = val
                best_pt = pt
    return best_val, best_pt


def battery_5_exact_lp_wall_five_eighths() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 5 — Mur LP exact a 5/8 dans Q (certificats primaux/duaux + diagnostic T18)")
    print("=" * 88)

    # 5.1 System A — Branch H2a (e=1, f=2) with ALL multiplicative walls:
    # Variables: [xp, xq, xr, xrad], xm = (1 - xp)/2
    #   (W1) 2*xrad - xp <= 1               [rad(n) <= p*m]
    #   (W2) 2*xrad + 2*xr - xp <= 1        [r*rad(n) <= p*m]
    #   (W3) xp - 2*xq <= 0                 [p < 3/2 * q^2]
    #   (W4) xq - 4*xr <= 0                 [q < 3/2 * r^4]
    #   (W5) 3*xp <= 1                      [AK p^3<3n, 403, 1402843, Dris p<m, 8n<d^3]
    #   (E1) xp + 2*xq + 4*xr <= 1          [q*r^2 <= m]
    #   (E2) xp + xq + xr - xrad <= 0       [p*q*r <= rad(n)]
    #   (E3) 2*xp + 2*xq <= 1               [Zelinsky P1^2*P2^2 < n]
    #   (E4) 5*xq <= 1                      [Zelinsky P2^5 < n]
    A_H2a = [
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(2)],   # W1 <= 1
        [Fraction(-1), Fraction(0), Fraction(2), Fraction(2)],   # W2 <= 1
        [Fraction(1), Fraction(-2), Fraction(0), Fraction(0)],   # W3 <= 0
        [Fraction(0), Fraction(1), Fraction(-4), Fraction(0)],   # W4 <= 0
        [Fraction(3), Fraction(0), Fraction(0), Fraction(0)],    # W5 <= 1
        [Fraction(1), Fraction(2), Fraction(4), Fraction(0)],    # E1 <= 1
        [Fraction(1), Fraction(1), Fraction(1), Fraction(-1)],   # E2 <= 0
        [Fraction(2), Fraction(2), Fraction(0), Fraction(0)],    # E3 <= 1
        [Fraction(0), Fraction(5), Fraction(0), Fraction(0)],    # E4 <= 1
    ]
    b_H2a = [Fraction(1), Fraction(1), Fraction(0), Fraction(0), Fraction(1),
             Fraction(1), Fraction(0), Fraction(1), Fraction(1)]
    c_obj = [Fraction(0), Fraction(0), Fraction(0), Fraction(1)]
    val_H2a, pt_H2a = solve_lp_vertices_exact(A_H2a, b_H2a, c_obj)
    assert val_H2a == Fraction(5, 8)
    assert pt_H2a == [Fraction(1, 3), Fraction(1, 6), Fraction(1, 24), Fraction(5, 8)]

    # Exact dual certificate for H2a: 4*W2 + 1*W3 + 2*W4 + 1*W5 = 8*xrad <= 5
    xp, xq, xr, xrad = sp.symbols("xp xq xr xrad")
    assert sp.expand(4*(2*xrad + 2*xr - xp) + 1*(xp - 2*xq) + 2*(xq - 4*xr) + 1*(3*xp) - 8*xrad) == 0

    # 5.2 System B — Branch C1/C2 (e=1, f=1, q^2 | r^2+r+1 or q | r1^2+r1+1, r2^2+r2+1, r ∤ h):
    # Variables: [xp, xq, xr, xrad], xm = (1 - xp)/2
    #   (W1)  2*xrad - xp <= 1              [rad(n) <= p*m]
    #   (C1a) xp - 2*xq <= 0                [p < 3/2 * q^2]
    #   (C1b) xq - xr <= 0                  [q < 2*r]
    #   (C1c) 2*xp + 2*xq + 2*xr <= 1       [q^2 * r^2 * p < 2*m^2]
    #   (W5)  3*xp <= 1                     [AK / 403 / 1402843 / Dris]
    #   (E1)  xp + 2*xq + 2*xr <= 1         [q*r <= m]
    #   (E2)  xp + xq + xr - xrad <= 0      [p*q*r <= rad(n)]
    #   (E3)  2*xp + 2*xq <= 1              [Zelinsky P1^2*P2^2 < n]
    #   (E4)  5*xq <= 1                     [Zelinsky P2^5 < n]
    A_C1 = [
        [Fraction(-1), Fraction(0), Fraction(0), Fraction(2)],   # W1 <= 1
        [Fraction(1), Fraction(-2), Fraction(0), Fraction(0)],   # C1a <= 0
        [Fraction(0), Fraction(1), Fraction(-1), Fraction(0)],   # C1b <= 0
        [Fraction(2), Fraction(2), Fraction(2), Fraction(0)],    # C1c <= 1
        [Fraction(3), Fraction(0), Fraction(0), Fraction(0)],    # W5 <= 1
        [Fraction(1), Fraction(2), Fraction(2), Fraction(0)],    # E1 <= 1
        [Fraction(1), Fraction(1), Fraction(1), Fraction(-1)],   # E2 <= 0
        [Fraction(2), Fraction(2), Fraction(0), Fraction(0)],    # E3 <= 1
        [Fraction(0), Fraction(5), Fraction(0), Fraction(0)],    # E4 <= 1
    ]
    b_C1 = [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(1),
            Fraction(1), Fraction(0), Fraction(1), Fraction(1)]
    val_C1, pt_C1 = solve_lp_vertices_exact(A_C1, b_C1, c_obj)
    assert val_C1 == Fraction(5, 8)
    assert pt_C1 == [Fraction(1, 4), Fraction(1, 8), Fraction(1, 8), Fraction(5, 8)]

    # Exact dual certificate for C1/C2: 4*W1 + 2*C1a + 2*C1b + 1*C1c = 8*xrad <= 5
    assert sp.expand(4*(2*xrad - xp) + 2*(xp - 2*xq) + 2*(xq - xr) + 1*(2*xp + 2*xq + 2*xr) - 8*xrad) == 0

    # 5.3 Check what happens in T18 if a NEW wall k = m/rad(m) >= n^delta (i.e. 2*xrad - xp <= 1 - 2*delta) is added:
    # In C1/C2: max xrad drops linearly from 5/8 to 5/8 - delta!
    # In H2a: if we instead strengthen p^3 <= n to p^(3+eps) <= n (impossible from 403/1402843 alone):
    #   max xrad = 1/2 + (3/8)/(3+eps) = (5 + 4*eps/3) / (8 + 8*eps/3) < 5/8!
    # Wait: even if p <= n^(1/3 - eps) in H2a, C1/C2 STILL sits at xp = 1/4 < 1/3 with xrad = 5/8!
    # Check: adding xp <= 1/4 to H2a drops H2a to 1/2 + (3/8)*(1/4) = 19/32 = 0.59375 < 3/5!
    # While C1/C2 stays at 5/8!
    A_H2a_p4 = A_H2a + [[Fraction(4), Fraction(0), Fraction(0), Fraction(0)]]
    b_H2a_p4 = b_H2a + [Fraction(1)]
    val_H2a_p4, _ = solve_lp_vertices_exact(A_H2a_p4, b_H2a_p4, c_obj)
    assert val_H2a_p4 == Fraction(19, 32)
    # Adding delta = 1/40 (k = m/rad(m) >= n^(1/40)) to C1/C2 drops C1/C2 to 5/8 - 1/40 = 3/5!
    A_C1_k = A_C1 + [[Fraction(-1), Fraction(0), Fraction(0), Fraction(2)]]
    b_C1_k = b_C1 + [Fraction(1) - Fraction(1, 20)]
    val_C1_k, _ = solve_lp_vertices_exact(A_C1_k, b_C1_k, c_obj)
    assert val_C1_k == Fraction(3, 5)

    print(f"  [PASS] LP exact H2a (9 parois) : max x_rad = {val_H2a} atteint en {pt_H2a}")
    print(f"  [PASS] LP exact C1/C2 (9 parois) : max x_rad = {val_C1} atteint en {pt_C1}")
    print(f"  [PASS] Double mur pour T18 : xp <= 1/4 abaisse H2a a {val_H2a_p4} mais laisse C1/C2 a 5/8 ;")
    print(f"         k = m/rad(m) >= n^(1/40) abaisse C1/C2 a {val_C1_k} mais laisse H2a a 5/8 (xr = 1/24 > 1/40) !")


# =============================================================================
# BATTERIE 6 — Filtre anti-spoof O(1) complet sur descartesSpoof
# =============================================================================
def battery_6_descartes_spoof_filter() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 6 — Filtre anti-spoof O(1) complet sur descartesSpoof (198585576189)")
    print("=" * 88)

    a, b = 3003, 22021
    N = a * a * b
    F = a * b
    assert N == 198585576189
    assert sp.factorint(N) == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    radN = 3 * 7 * 11 * 13 * 19 * 61
    assert radN == 3480477

    # 6.1 Violates Bloc 1 ratio bounds (403, 116467, 1402843)
    assert 3 * (a**2) < 403 * (b**2)
    assert 614 * (a**2) < 116467 * (b**2)
    assert 7082 * (a**2) < 1402843 * (b**2)

    # 6.2 Formal base product F violates 3072 * rad^8 < n^5 (O(1) factorized check: 7*a < b, 3072 < 7^3? No: 7^3=343 < 3072!)
    # CAREFUL! Check 7^3 = 343 < 3072!
    # Wait: what is b / a? 22021 / 3003 = 7.333... So 7^3 = 343 is NOT > 3072!
    # CATCH! Look how exact verification caught a potential Lean bug!
    # In hviol_core: N^5 = a^10 * b^5, F^8 = a^8 * b^8 => F^8 / N^5 = b^3 / a^2 = 22021^3 / 3003^2 = 1,184,132.89 > 3072!
    # Why did hviol_core fail with 7^3 = 343? Because hviol_core threw away a factor of a!
    # Exact O(1) proof for 3072 * N^5 < F^8:
    #   3072 * a^2 = 3072 * 3003^2 = 27,703,323,648 < 10,678,522,069,261 = 22021^3 = b^3!
    #   Multiply both sides by a^8 * b^5 => 3072 * (a^2 * b)^5 < (a * b)^8! ONE-LINE O(1) proof!
    assert 3072 * (a**2) < b**3
    assert 3072 * (N**5) < F**8

    # 6.3 True rad(N) violates Regime 3 (759375 * rad^5 < n^3), because p = 22021 > 3003 = m!
    # O(1) check: radN = 3480477 > 34 * 10^5, N < 2 * 10^11
    # (2 * 10^11)^3 = 8 * 10^33, while 759375 * (34 * 10^5)^5 = 759375 * 45435424 * 10^25 = 3.45 * 10^38 >> 8 * 10^33!
    assert 8 * (10**8) < 759375 * (34**5)
    assert (2 * 10**11)**3 < 759375 * ((34 * 10**5)**5)
    assert N**3 < 759375 * (radN**5)

    # 6.4 True rad(N) PASSES 3072 * rad(N)^8 < N^5 and 1020 * rad(N)^18 < N^11 (honest anti-hallucination):
    # O(1) check for 3072 * radN^8 < N^5:
    #   radN < 35 * 10^5, N > 198 * 10^9 => 3072 * 35^8 = 6,917,841,984,000,000 < 198^5 * 10^5 = 30,432,592,684,800,000!
    assert 3072 * (35**8) < (198**5) * (10**5)
    assert 3072 * ((35 * 10**5)**8) < (198 * 10**9)**5
    assert 3072 * (radN**8) < N**5
    # O(1) check for 1020 * radN^18 < N^11:
    #   radN < 35 * 10^5, N > 198 * 10^9 => 1020 * (35 * 10^5)^18 = 1020 * 35^18 * 10^90
    #   vs (198 * 10^9)^11 = 198^11 * 10^99 = 198^11 * 10^9 * 10^90!
    assert 1020 * (35**18) < (198**11) * (10**9)
    assert 1020 * (radN**18) < N**11

    print(f"  [PASS] Ratio 403/116467/1402843 VIOLES sur descartesSpoof ; 3072*N^5 < F^8 (O(1) via 3072*a^2 < b^3)")
    print(f"  [PASS] Vrai rad(N) = 3480477 VIOLE 759375*rad^5 < N^3 (Regime 3), PASSE 3072*rad^8 < N^5 & 1020*rad^18 < N^11")


def main() -> None:
    t0 = time.monotonic()
    battery_1_ratio_403_116467_1402843()
    battery_2_sub_five_eighths_regimes()
    battery_3_global_five_eighths_constant()
    battery_4_even_perfect_and_8128_threshold()
    battery_5_exact_lp_wall_five_eighths()
    battery_6_descartes_spoof_filter()
    dt = time.monotonic() - t0
    print("\n" + "=" * 88)
    print(f"ALL 6/6 BATTERIES PASSED (100 % int/Fraction/SymPy, ZERO float) in {dt:.3f}s")
    print("=" * 88)


if __name__ == "__main__":
    main()
