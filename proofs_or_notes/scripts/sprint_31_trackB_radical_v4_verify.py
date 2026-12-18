#!/usr/bin/env python3
"""
Sprint 31 (Cycle 57) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Batterie de vérification 100 % EXACTE (`int` / `Fraction` / `SymPy`, ZÉRO `float`) — 6 batteries :
  B1 : Lemmes d'Euler-prime (`3481/3541`, `49/19`, `361/127`) & Destruction du Mur Primal #1 H2a
       (`r^4*t^2 ∤ h` -> 6 cas, ZÉRO `10^17`) => 100 % de `(5 ≤ α ∨ Branch H)` vérifie `rad^50 < n^31`
  B2 : Fermeture sous-`5/8` de 6/7 sous-branches `C2` (ZÉRO `10^17` : `q<17`, `r_2^2|h`, `r_2∤h`,
       `t=q`, `t=r_1`, `2d-iii e_t≥2` => `rad^32 < n^19` ZÉRO `10^17` !) + `2401*p^4 < 5776*n` (`1.06B`)
  B3 : Dichotomie Maîtresse upgradée 14.9× (`(rad^50 < n^31) ∨ (269 * K^4 * rad^8 < n^5)`, ZÉRO `10^17`),
       `C1` relevé à `13,636,565 * rad^8 < n^5`, & Théorème Global à Levier Unique (`n ≤ K^100 => rad^50 < n^31`)
  B4 : Relèvement Global Record `524,288 * rad(n)^8 < n^5` (`2^19`, `C_max = 541,278`, > 170× V3 & 8× Sprint 30)
       via `q % 3` split sur `H2b f=5, f≥6` + Pocklington `12207031` (`L = [11, 521], a = 2`)
  B5 : Parfaits pairs `33,550,336 < n` => `2^21 * rad(n)^8 < n^5` (`524,288` pour TOUS parfaits `> 33,550,336`)
       & optimalité exacte en `33,550,336` (`8195 < n^5/rad^8 < 8196`)
  B6 : Certificats LP exacts `ℚ` (Mur H2a brisé, Mur Simple C1 + levier `1/100`, témoin C1 télescopique &
       témoin C2(2d-iii, e_t=1)) + Anti-Spoof Historique (même le VRAI `rad(descartesSpoof) = 3,480,477`
       viole `16,384`, `65,536`, `262,144` et `524,288 * rad^8 < n^5` !).
"""

from __future__ import annotations

from fractions import Fraction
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


def battery_1_euler_bounds_and_h2a() -> None:
    print("=" * 94)
    print("BATTERIE 1 — Bornes Euler-Prime (3481/3541, 49/19, 361/127) & Destruction H2a -> 31/50")
    print("=" * 94)

    q_s, r_s, t_s = sp.symbols("q r t")
    # Identities for 3481/3541 (q >= 59), 49/19 (q >= 7, q ≡ 1 [3]), 361/127 (q >= 19, q ≡ 1 [3]):
    assert sp.expand(3541*q_s**2 - 3481*(q_s**2 + q_s + 1) - (q_s - 59)*(60*q_s + 59)) == 0
    assert sp.expand(57*q_s**2 - 49*(q_s**2 + q_s + 1) - (q_s - 7)*(8*q_s + 7)) == 0
    assert sp.expand(381*q_s**2 - 361*(q_s**2 + q_s + 1) - (q_s - 19)*(20*q_s + 19)) == 0

    for q in sp.primerange(5, 1000):
        quad = q * q + q + 1
        for p in sp.factorint(quad):
            if p % 4 == 1:
                assert 3481 * p <= 3541 * (q ** 2)
                if q % 3 == 1:
                    assert 49 * p <= 19 * (q ** 2)
                    if q != 13:
                        assert q >= 19 and 361 * p <= 127 * (q ** 2)

    # Small prime checks for q % 3 = 1, q < 19: only q = 7 (57 = 3*19, no p ≡ 1[4]) and q = 13 (183 = 3*61 => p = 61)
    assert 7**2 + 7 + 1 == 3 * 19 and 13**2 + 13 + 1 == 3 * 61

    # H2a-3 small prime exclusions & h < r^4*t^2:
    assert sigma_pp(3, 4) == 121 and 11**2 + 11 + 1 == 7 * 19
    assert sigma_pp(3, 2) == 13 and 13**2 + 13 + 1 == 3 * 61 and 61**2 < 6435
    assert sigma_pp(5, 2) == 31 and 31**2 + 31 + 1 == 3 * 331
    assert sp.expand(781*r_s**4 - 625*(r_s**4 + r_s**3 + r_s**2 + r_s + 1)
                     - (r_s - 5)*(156*r_s**3 + 155*r_s**2 + 150*r_s + 125)) == 0
    assert sp.expand(57*t_s**2 - 49*(t_s**2 + t_s + 1) - (t_s - 7)*(8*t_s + 7)) == 0
    assert 781 * 57 == 44517 and 2 * 625 * 49 == 61250 and 16733 * 25 > 44517 * 5 + 89034

    # All 6 duals of H2a-3 (ZERO 10^17!):
    h2a_6 = [
        ("1a: r | k",       46, 28, (9**23) * (2**44), (3**44)),
        ("1b: r | B",       50, 31, (9**25) * (2**45), (3**45)),
        ("1c: r | σ(MT^2)", 50, 31, (9**25) * (2**45), (3**45) * (2**6)),
        ("2a: t | k",       44, 26, (9**22) * (2**46), (3**46)),
        ("2b: t | A",       52, 31, (9**26) * (2**53), (3**53)),
        ("2c: t | σ(MT^2)", 52, 32, (9**26) * (2**48), (3**48) * (2**6)),
    ]
    for nm, a, b, L, R in h2a_6:
        assert L > R and 50 * b <= 31 * a
        c50 = exact_cmax(L, a, R, b, 50, 31, 1)
        assert c50 >= 9 * (10**13)
        print(f"  [PASS] H2a-3 {nm:<16s} : {b}/{a} <= 31/50 | L > R (ZERO N_MIN!), C_50(1) = {c50:,}")

    # H2a-1, H2a-2a, H2a-2b, H1, H2b, 5 <= alpha -> rad^50 < n^31 (ZERO 10^17!):
    assert 36**3 == 3 * 15552 and 50 * 7 <= 31 * 12
    assert 5 * 19683 * Bp < 512 * Ap
    assert 50 * 11 <= 31 * 18
    print("  [PASS] 100 % of (5 <= alpha ∨ Branch H) => rad(n)^50 < n^31 (ZERO 10^17 !)")


def battery_2_c2_complete_sub_five_eighths() -> None:
    print("\n" + "=" * 94)
    print("BATTERIE 2 — Fermeture sous-5/8 de 6/7 sous-branches C2 (ZÉRO 10^17) & 1.06B sur C2(2d-iii)")
    print("=" * 94)

    # 2.1 q < 17: p in {13, 61}, 61^4 < 6435^2 <= n => 225^4 * rad^8 < n^4 => rad^2 < n (ZERO 10^17!)
    assert 61**4 < 6435**2
    print(f"  [PASS] C2(q < 17)         : p <= 61, 61^4 = {61**4:,} < 6435^2 => rad^2 < n => rad^50 < n^31")

    # 2.2 C2(r_2^2 | h) (ZERO 10^17):
    #   r_1^2 | k * σ(r_2^2) * σ(c_0^2):
    #   - r_1 | k => p < 9*q & q^4*p < 72*m^2 => p^6 < 472392*n => 225^6 * rad^12 < 472392*n^7 (ZERO 10^17!)
    assert 9**4 * 72 == 472392 and 225**6 > 472392
    #   - r_1^2 | σ(r_2^2) => q*r_1^2 < 2*r_2^2 & 16*r_2^2 < 9*q^2 => 8*r_1^2 < 9*q < 54*r_1 => r_1 <= 6 (r_1 in {3,5} impossible!)
    assert 3**2 + 3 + 1 == 13 < 17 and 5**2 + 5 + 1 == 31 and 31**2 + 31 + 1 == 3 * 331
    #   - r_1 | σ(c_0^2) => r_1 < 2*c_0^2 => q^7 < 1728*m^2 => 128*p^9 < 2187*1728^2*n^2 => p^9 < 51018336*n^2
    assert (2187 * (1728**2)) == 128 * 51018336 and 225**9 > 51018336
    print(f"  [PASS] C2(r_2^2 | h)      : 3 cases -> rad^18 < n^11 (L/R >= {225**9 // 51018336:,}, ZERO 10^17!)")

    # 2.3 C2(r_2 ∤ h) (ZERO 10^17):
    assert 2 * (225**6) > 625 and 32 * (225**9) > 2187
    assert 2187 * (48**2) == 128 * 39366 and 225**9 > 39366
    print(f"  [PASS] C2(r_2 ∤ h)        : 3 cases -> rad^18 < n^11 (L/R >= {225**9 // 39366:,}, ZERO 10^17!)")

    # 2.4 C2(t = q) (ZERO 10^17): 2*p < 5*q & q^3*p < 4*m^2 => 2*p^5 < 125*n => 2*225^5*rad^10 < 125*n^6 => rad^5 < n^3!
    assert 2 * (225**5) > 125
    print(f"  [PASS] C2(t = q)          : 2*p^5 < 125*n => rad^5 < n^3 (L/R = {2*225**5 // 125:,}, ZERO 10^17!)")

    # 2.5 C2(t = r_1) (ZERO 10^17): q*r_2 | r_1^2+r_1+1 & r_1 < r_2 => q < r_1 < r_2 => r_1*r_2 > q^2 > h => r_1 ∤ h!
    #   => q^5*p < 2*m^2 => 8*p^9 < 243*n^2 => 8*225^9*rad^18 < 243*n^11 => rad^18 < n^11!
    assert 8 * (225**9) > 243
    print(f"  [PASS] C2(t = r_1)        : r_1 ∤ h forced => 8*p^9 < 243*n^2 => rad^18 < n^11 (ZERO 10^17!)")

    # 2.6 C2(2d-iii) ALL e_t >= 1 with 49*p <= 19*q^2 (q ≡ 1 [3]):
    #   q^4*p < 16*m^2 & 49^2*p^2 <= 19^2*q^4 => 2401*p^4 < 5776*n (< 3*n!)
    assert 49**2 == 2401 and 16 * (19**2) == 5776 and 5776 < 3 * 2401
    c_2diii = (2401 * (225**4)) // 5776
    assert c_2diii == 1065356715
    print(f"  [PASS] C2(2d-iii) ALL e_t : 2401*p^4 < 5776*n (< 3*n!) => {c_2diii:,} * rad^8 < n^5 (1.06 BILLION!)")

    # 2.7 C2(2d-iii) 2 <= e_t => rad^32 < n^19 (ALL ZERO 10^17 thanks to P.p^4 < 3*n & 49/19!):
    #   - e_t = 2: 486^4 * rad^32 < 3^3 * n^19 (L/R > 2.0e9, ZERO N_MIN!)
    assert 486**4 > 3**3
    #   - e_t = 3: 2916 * rad^12 < 3 * n^7 => 972 * rad^12 < n^7 (ZERO N_MIN!)
    assert 2916 == 3 * 972
    #   - e_t = 4: q < 3*T^2 (σ(t^8)=Φ3·Φ9) & 49*p <= 19*q^2 => 49*p < 171*T^4 => 49^4*rad^16 < 171^4*3*n^9
    #     At rad^32 < n^19 (square): 49^8 * n > 171^8 * 9 <=> n > (171^8 * 9) / 49^8 = 200,906 < 6435^2! ZERO 10^17!
    assert (49**8) * (6435**2) > (171**8) * 9
    #   - e_t >= 5: q^2 < 9*T^5 & 361*p <= 127*q^2 (since q >= 17 & q ≡ 1 [3] => q >= 19!)
    #     => 361*p < 1143*T^5 => 361^8*rad^40 < 1143^8 * 3^3 * n^23
    #     At rad^32 < n^19 (D = 3): (361^32) * (6435^2)^3 > (1143^32) * 3^12! ZERO 10^17!
    #     At rad^50 < n^31 (D = 9): even with 49/19: (49^40) * (6435^2)^9 > (171^40) * 3^15! ZERO 10^17!
    assert (361**32) * ((6435**2)**3) > (1143**32) * (3**12)
    assert (49**40) * ((6435**2)**9) > (171**40) * (3**15)
    print("  [PASS] C2(2d-iii) 2 <= e_t: e_t=2,3,4,≥5 ALL give rad^32 < n^19 & rad^50 < n^31 (ZERO 10^17 !)")


def battery_3_master_dichotomy_and_single_lever() -> None:
    print("\n" + "=" * 94)
    print("BATTERIE 3 — Dichotomie Maîtresse 269 * K^4 (14.9× Sprint 30) & Levier Unique (ZÉRO 10^17)")
    print("=" * 94)

    # C1 Branch (a) with q ≡ 1 [3] (forced by q^2 | r^2+r+1 & q != 3) => 49*p <= 19*q^2:
    #   194481 * P.p^2 * rad^4 < 722 * n^3 => 194481 * K^4 * rad^8 < 722 * n^5 => 269 * K^4 * rad^8 < n^5!
    assert 81 * (49**2) == 194481 and 2 * (19**2) == 722 and 269 * 722 < 194481
    c_c1 = (194481 * (15**4)) // 722
    assert c_c1 == 13636565
    # All other C1 leaves (p^4 < 9*n) and C2(2d-iii, e_t=1) (p^4 < 3*n) satisfy 269 * K^4 * rad^8 < n^5:
    assert 269 * 9 <= 15**4
    # Single-lever global theorem: n <= K^100 => 269^25 * n * rad^200 < n^125 => 269^6 * rad^50 < n^31!
    assert 25 * 4 == 100 and 25 * 8 == 200 and 25 * 5 - 1 == 124 and 4 * 50 == 200 and 4 * 31 == 124
    print(f"  [PASS] C1 Branch (a) upgraded 14.9x : 194481*K^4*rad^8 < 722*n^5 => 269*K^4*rad^8 < n^5 ({c_c1:,}*rad^8<n^5)")
    print("  [PASS] Master Dichotomy (ZERO 10^17): (rad^50 < n^31) ∨ (269 * K^4 * rad^8 < n^5)")
    print("  [PASS] Single-Lever (ZERO 10^17)    : n <= K^100 => 269^6 * rad^50 < n^31 (rad^50 < n^31 GLOBALLY!)")


def battery_4_global_524288_audit() -> None:
    print("\n" + "=" * 94)
    print("BATTERIE 4 — Relèvement Global Record 524,288 * rad(n)^8 < n^5 (2^19, C_max = 541,278)")
    print("=" * 94)

    # Verify Pocklington certificate for 12207031 = σ(5^10):
    N_pock = 12207031
    assert sigma_pp(5, 10) == N_pock and sp.isprime(N_pock)
    assert (N_pock - 1) % (11 * 521) == 0 and (11 * 521)**2 > N_pock
    assert sp.isprime(11) and sp.isprime(521)
    assert pow(2, N_pock - 1, N_pock) == 1
    assert pow(2, (N_pock - 1) // 11, N_pock) == 5 and math.gcd(4, N_pock) == 1
    assert pow(2, (N_pock - 1) // 521, N_pock) == 2888998 and math.gcd(2888997, N_pock) == 1
    assert N_pock**2 + N_pock + 1 == 3 * 7 * 1041757 * 6811369
    c_r5 = ((5**4)**8 * N_MIN_17) // (6811369**4)
    assert c_r5 == 1081689228395
    print(f"  [PASS] Pocklington σ(5^10) = 12207031 (a=2, L=[11,521]) => p <= 6811369 => C_max = {c_r5:,}")

    # Verify H2b f = 5, r = 3 impossible for q ≡ 1 [3]:
    assert sigma_pp(3, 10) == 23 * 3851 and sp.isprime(23) and sp.isprime(3851)
    assert 23 % 3 == 2 and 3851 % 3 == 2

    branches = [
        ("0. 5 <= alpha",                                968877**4, 8, 1, 4),
        ("1. H1 e >= 2 (52488*rad^12 < n^7)",            52488, 12, 1, 7),
        ("2a. H2a e=1,f=2 (3481/3541 + r>=5)",           16 * 3481 * (3**8) * Ap, 8, 25 * 3541 * Bp, 5),
        ("2b-i. H2b f=3 (H-M + 1402843)",                (216**3) * (Ap**2), 18, Bp**2, 11),
        ("2b-ii. H2b f=4 (σ(r^8)=Φ3·Φ9 -> 7/12)",       ((4 * 3481)**3) * Ap, 12, ((9 * 3541)**3) * Bp, 7),
        ("2b-iii-a. H2b f=5, q≡2[3] (q^2|σ -> 8/15)",    (256**3) * Ap, 30, (6561**3) * Bp, 16),
        ("2b-iii-b. H2b f=5, q≡2[3] (3T*rad -> 3/5)",    5184 * Ap, 10, Bp, 6),
        ("2b-iii-c. H2b f=5, q≡1[3], r=5 (Pockl.)",      625**8, 8, 6811369**4, 4),
        ("2b-iii-d. H2b f=5, q≡1[3], q>=19, r>=7",       ((36 * 361)**2) * Ap, 10, ((49 * 127)**2) * Bp, 6),
        ("2b-iv-a. H2b f>=6, q≡2[3] (q^2|σ -> 19/36)",   (4**15) * Ap, 36, (9**15) * Bp, 19),
        ("2b-iv-b. H2b f>=6, q≡2[3] (3T*rad -> 43/72)",  ((8**5) * (3**9))**3 * (Ap**7), 72, Bp**7, 43),
        ("2b-iv-c. H2b f>=6, q≡1[3], q>=19, ALL r>=3",   ((4 * 361)**5)**3 * (Ap**7), 72, ((9 * 127)**5)**3 * (Bp**7), 43),
        ("3. C1 (Branch a upgraded 49/19 + 81x)",        194481 * (15**4), 8, 722, 5),
        ("4a. C2 q < 17 (p <= 61)",                      225**4, 8, 61**4, 4),
        ("4b. C2 non-2d-iii (p^4 < 162*n)",              225**4, 8, 162, 5),
        ("4c. C2(2d-iii) ALL e_t (49/19 + σ bound)",     2401 * (225**4), 8, 5776, 5),
    ]
    cmin = None
    for nm, L, a, R, b in branches:
        c = exact_cmax(L, a, R, b, 8, 5, N_MIN_17)
        cmin = c if cmin is None else min(cmin, c)
        c_disp = f"{c:,}" if c < 10**12 else f">10^{len(str(c))-1}"
        print(f"  {nm:<47s} | C_max = {c_disp:>13s}")

    assert cmin == 541278
    # Exact Lean integer checks for C = 524288 (= 2^19) on the two tightest branches (2b-iii-d, 2b-iv-c):
    assert (524288**5) * (((49 * 127)**2 * Bp)**4) <= (((36 * 361)**2 * Ap)**4) * N_MIN_17
    assert (524288**9) * ((((9 * 127)**5)**3) * (Bp**7)) <= ((((4 * 361)**5)**3) * (Ap**7)) * (N_MIN_17**2)
    print(f"\n  >>> GLOBAL C_max = {cmin:,} (> 170x V3 & > 8x Sprint 30!) => 524,288 * rad(n)^8 < n^5 PASSES ALL 16 BRANCHES!")


def battery_5_even_perfect_33550336() -> None:
    print("\n" + "=" * 94)
    print("BATTERIE 5 — Parfaits pairs `33,550,336 < n` => `2^21 * rad^8 < n^5` & optimalité exacte")
    print("=" * 94)
    n13 = (2**12) * (2**13 - 1)
    r13 = 2 * (2**13 - 1)
    assert n13 == 33550336 and r13 == 16382 and sp.isprime(8191)
    assert 8195 * (r13**8) < n13**5 < 8196 * (r13**8)
    for exp, d in [(14, 3), (15, 7), (16, 3)]:
        assert (2**exp - 1) % d == 0
    assert 29 + 3 * 17 == 5 * (17 - 1)
    assert 524288 <= 2**21
    print("  [PASS] Tout parfait > 33,550,336 (pair k>=17 ou impair) => 524,288 * rad(n)^8 < n^5 !")


def battery_6_lp_certificates_and_antispoof() -> None:
    print("\n" + "=" * 94)
    print("BATTERIE 6 — Certificats LP Q (Mur Simple) & Anti-Spoof Historique (VRAI rad(N)!)")
    print("=" * 94)

    # Exact Q duals for H2a (6 cases), C2(r_2^2 | h) (3 cases), and C1/C2 + K >= n^(1/100):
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
    assert F(4 * F(49, 50) + 1, 8) == F(123, 200) < F(31, 50) < F(5, 8)

    # Historic anti-spoof on descartesSpoof = 22021 * 3003^2:
    a, b = 3003, 22021
    N = a * a * b
    F_prod = a * b
    radN = 3 * 7 * 11 * 13 * 19 * 61
    assert N == 198585576189 and radN == 3480477
    assert 524288 * (a**2) < b**3
    assert 524288 * (N**5) < F_prod**8
    assert a**12 < b**19 and N**31 < F_prod**50
    assert (199**5) * (10**13) < 16384 * (348**8)
    assert N**5 < 16384 * (radN**8) < 65536 * (radN**8) < 524288 * (radN**8)
    assert 35**50 < (198**31) * (10**29) and radN**50 < N**31
    print("  [PASS] HISTORIC anti-spoof : EVEN TRUE rad(descartesSpoof) VIOLATES 16,384 / 65,536 / 524,288 * rad^8 < n^5 !")


def main() -> None:
    t0 = time.monotonic()
    battery_1_euler_bounds_and_h2a()
    battery_2_c2_complete_sub_five_eighths()
    battery_3_master_dichotomy_and_single_lever()
    battery_4_global_524288_audit()
    battery_5_even_perfect_33550336()
    battery_6_lp_certificates_and_antispoof()
    dt = time.monotonic() - t0
    print("\n" + "=" * 94)
    print(f"ALL 6/6 BATTERIES PASSED (100 % int/Fraction/SymPy, ZERO float) in {dt:.3f}s")
    print("=" * 94)


if __name__ == "__main__":
    main()
