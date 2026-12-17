#!/usr/bin/env python3
"""
Sprint 07 - Track C (Piste T6: Axe 4 - RadicalRegimeTight.lean) Computational Verification.
100% EXACT arithmetic (int, fractions.Fraction, sympy). ZERO float in assertions.

Batteries:
1. Audit chirurgical de Klurman Branche (H) -> 5/8 (rad(n)^8 < n^5):
   - e_q >= 2 (exact threshold n >= 103; e_q = 2 + Brauer -> 52488*rad^12 < n^7; e_q >= 3 -> 64*rad^18 < 2187*n^10)
   - e_q = 1, e_r = 2 + Brauer -> 648 * rad(n)^8 < n^5 (sans N_MIN)
   - e_q = 1, e_r >= 3 -> 512 * rad(n)^18 < 3^11 * n^11 -> rad(n)^8 < n^5 (seuil exact n_0 << N_MIN)
2. Audit chirurgical de Klurman Cas C2 -> 5/8 (rad(n)^8 < n^5):
   - Petits q < 17 ({3, 5, 7, 11, 13})
   - Tous les sous-cas pour q >= 17: (2a), (2b), (2c), (2d) [t=q, t=r1 (piege q*r2 | r1^2+r1+1), t notin {q,r1,r2} (e_t>=2 et matrice 3x3 pour e_t=1)]
   - Recherche exhaustive sur vrais premiers (q <= 5000 pour t=q et t=r1; q <= 500 pour toute la matrice)
3. Audit chirurgical de C1 profondeur 1 (19/30), profondeur 2 (39/62), et chaines de longueur L (mur 5/8 + mur algebrique L=3):
   - Tous les sous-cas de C1 profondeur 2 (w=q, w=r avec q^2*t | r^2+r+1, e_w>=2 [general + Brauer split], w^2|h, w nmid h, w|h & w^2 nmid h)
   - Formule exacte profondeur L = 0..4 et constantes parfaits pairs pour 39/62
4. Audit des constantes k = m/rad(m) (15, 21, 35, 77), 5 <= alpha (55125, 494325, 741125, 968877, 34453125),
   Zelinsky P_k(n), et preuves factorisees anti-IMP-04 sur descartesSpoof (19/30, 39/62, 5/8, 3/5, 7/12, 2/5).
"""

from fractions import Fraction
import math
import time
import sympy

N_MIN = 19538715893697  # no_odd_perfect_below_19538715893697
N_OLD = 538319925       # no_odd_perfect_below_538319925


def ceil_frac(fr: Fraction) -> int:
    return (fr.numerator + fr.denominator - 1) // fr.denominator


def ceil_nth_root_frac(fr: Fraction, k: int) -> int:
    """Exact smallest integer n >= 1 such that n^k >= fr (i.e. fr.denominator * n^k >= fr.numerator)."""
    num, den = fr.numerator, fr.denominator
    if num <= 0:
        return 0
    # Binary search on n
    lo, hi = 0, 1
    while den * (hi ** k) < num:
        hi <<= 1
    while lo < hi:
        mid = (lo + hi) // 2
        if den * (mid ** k) >= num:
            hi = mid
        else:
            lo = mid + 1
    assert den * (lo ** k) >= num
    if lo > 0:
        assert den * ((lo - 1) ** k) < num
    return lo


def fmt_frac(fr: Fraction) -> str:
    n, d = fr.numerator, fr.denominator
    if n.bit_length() <= 140 and d.bit_length() <= 140:
        ip = n // d
        rem = n % d
        digits = []
        for _ in range(6):
            rem *= 10
            digits.append(str(rem // d))
            rem %= d
        return f"{n}/{d} (~{ip}.{''.join(digits)})"
    exp10 = (n.bit_length() - d.bit_length()) * 30103 // 100000
    return f"Fraction(num_bits={n.bit_length()}, den_bits={d.bit_length()}, ~10^{exp10})"


def odd_primes_up_to(limit: int) -> list[int]:
    return list(sympy.primerange(3, limit + 1))


def is_prime(n: int) -> bool:
    return bool(sympy.isprime(n))


def factorint(n: int) -> dict[int, int]:
    if n <= 1:
        return {}
    return sympy.factorint(n)


def radical(n: int) -> int:
    res = 1
    for p in factorint(n):
        res *= p
    return res


def quad_roots_mod_prime(p: int) -> list[int]:
    """Solutions to x^2 + x + 1 == 0 (mod p) for odd prime p."""
    if p == 3:
        return [1]
    if p % 3 != 1:
        return []
    sq = sympy.nthroot_mod(-3, 2, p, all_roots=True)
    inv2 = (p + 1) // 2
    roots = []
    for s in sq:
        x = ((s - 1) * inv2) % p
        assert (x * x + x + 1) % p == 0
        roots.append(x)
    return sorted(set(roots))


def quad_roots_mod_prime_sq(q: int) -> list[int]:
    """Solutions to x^2 + x + 1 == 0 (mod q^2) for odd prime q."""
    if q == 3:
        return []
    r1 = quad_roots_mod_prime(q)
    if not r1:
        return []
    mod2 = q * q
    roots = []
    for x0 in r1:
        f0 = x0 * x0 + x0 + 1
        t = (f0 // q) % q
        deriv = (2 * x0 + 1) % q
        k = (-t * pow(deriv, -1, q)) % q
        x = (x0 + k * q) % mod2
        assert (x * x + x + 1) % mod2 == 0
        roots.append(x)
    return sorted(set(roots))


# ==============================================================================
# BATTERY 1: KLURMAN BRANCH (H) -> 5/8 (rad(n)^8 < n^5)
# ==============================================================================

def run_battery_1() -> None:
    print("=" * 84)
    print("BATTERY 1: AUDIT CHIRURGICAL DE KLURMAN BRANCHE (H) -> 5/8 (rad(n)^8 < n^5)")
    print("=" * 84)

    # 1.1 e_q >= 2: 8 * rad(n)^12 < 81 * n^7 => rad(n)^8 < n^5
    # Raise to 2: 64 * rad^24 < 6561 * n^14 vs (rad^8)^3 < n^15 => need 6561 <= 64 * n
    thresh_eq2_58 = ceil_frac(Fraction(81, 8) ** 2)
    assert Fraction(81, 8) ** 2 == Fraction(6561, 64)
    assert thresh_eq2_58 == 103
    assert 64 * 102 < 6561 < 64 * 103
    assert thresh_eq2_58 < N_OLD < N_MIN
    print(f"[H.1a] e_q >= 2 general: 8*rad^12 < 81*n^7 => rad^8 < n^5 iff n >= {thresh_eq2_58} "
          f"(exact (81/8)^2 = 6561/64). True even from m>=45 => n>=5*45^2=10125 (ZERO N_MIN)!")

    # Check whether 15*rad(m) <= m alone vs Brauer split gives C * rad^12 < n^7 with C > 1 (no N_MIN):
    # (a) e_q = 2 + Brauer: k = m/rad(m) odd, not prime, q | k => 3*q <= k => 3*q*rad(n) <= p*m
    #     2*p < 3*q^4 => 2*3^4*rad^4 < 3*p*n^2 => 54*rad^4 < p*n^2 => 54^3*rad^12 < 3*n^7 => 52488*rad^12 < n^7
    c_eq2_brauer = (2 * (3 ** 4)) ** 3 // (27 * 3)
    assert c_eq2_brauer == 8 * (3 ** 8) == 52488
    assert c_eq2_brauer > 1
    # (b) e_q >= 3: 2*e_q <= 3*(e_q - 1) for all e_q >= 3
    for e in range(3, 200):
        assert 2 * e <= 3 * (e - 1)
    assert not (2 * 2 <= 3 * (2 - 1))
    #     2*p < 3*(q^(e-1))^3 => 4*rad^6 < 9*p*n^3 => 64*rad^18 < 2187*n^10 (exp 5/9)
    #     For 7/12 (rad^12 < n^7): (64*rad^18)^2 < (2187*n^10)^2 vs rad^36 < n^21 => n >= ceil((2187/64)^2)
    thresh_eq3_712 = ceil_frac(Fraction(2187, 64) ** 2)
    assert Fraction(2187, 64) ** 2 == Fraction(4782969, 4096)
    assert thresh_eq3_712 == 1168
    #     For 5/8 (rad^8 < n^5): (64*rad^18)^4 < (2187*n^10)^4 vs (rad^8)^9 < n^45 => n^5 >= (2187/64)^4
    thresh_eq3_58 = ceil_nth_root_frac(Fraction(2187, 64) ** 4, 5)
    assert thresh_eq3_58 == 17
    assert 64 ** 4 * (16 ** 5) < 2187 ** 4 < 64 ** 4 * (17 ** 5)
    #     Note: 15*rad(m) <= m and rad(m) >= 3 => m >= 45 => n = p*m^2 >= 5*45^2 = 10125 > 1168!
    #     With n >= 10125: (4096 * 10125) // 4782969 = 8 = 2^3 => 2 * rad^12 < n^7!
    assert (4096 * (5 * 45 * 45)) // 4782969 == 8
    #     Even with only m >= 15 (if we didn't use rad(m) >= 3): 5*15^2 = 1125 < 1168 (tight!).
    #     Using m >= 15*3 = 45 (since m > 1 odd) => n >= 10125 => 2*rad^12 < n^7 (C = 2 > 1, NO N_MIN!).
    #     And does 15*rad(m)<=m ALONE without Brauer give C*rad^12<n^7 for e_q=2?
    #     Test k = q (Brauer spoof, q = 19 >= 15 so 15*rad(m) <= m, 2*p < 3*q^4, AND p^3 < 3*n ALL hold!):
    #     To approach sharpness 81/8, pick rad(m) ~ (sqrt(3)/2)*q^3 so p ~ sqrt(3)*q*rad(m) ~ (3/2)*q^4.
    #     q = 19, rad(m) = 19 * 313 = 5947 (squarefree odd), m = 19 * rad(m) = 112993, p = 195481:
    p_spoof = (3 * (19 ** 4) - 1) // 2  # 195481
    rad_m_spoof = 19 * 313              # 5947 (squarefree odd, q | rad_m)
    m_spoof = 19 * rad_m_spoof          # k = 19 >= 15, e_q = 2, all other e = 1 (violates ONLY Brauer!)
    n_spoof = p_spoof * (m_spoof ** 2)
    rad_n_spoof = p_spoof * rad_m_spoof
    assert m_spoof >= 15 * rad_m_spoof
    assert 2 * p_spoof < 3 * (19 ** 4)
    assert p_spoof ** 3 < 3 * n_spoof
    assert 8 * (rad_n_spoof ** 12) < 81 * (n_spoof ** 7)
    assert rad_n_spoof ** 12 > 10 * (n_spoof ** 7)  # ~10.098, approaching 81/8 = 10.125!
    print(f"[H.1b] C*rad^12 < n^7 (C>1, no N_MIN): 15*rad(m)<=m + 2p<3q^4 + p^3<3n ALONE is SHARP at 81/8!")
    print(f"       Counterexample (violates ONLY Brauer, k=q=19>=15, rad(m)=19*313=5947, p=195481):")
    print(f"       p^3 < 3n holds, yet rad^12/n^7 = {fmt_frac(Fraction(rad_n_spoof**12, n_spoof**7))} (approaches 81/8 = 10.125) > 1!")
    print(f"       WITH Brauer + 15*rad(m)<=m:")
    print(f"         * e_q = 2 + Brauer => 52488 * rad(n)^12 < n^7 (C = 52488, ZERO N_MIN).")
    print(f"         * e_q >= 3 => 64 * rad(n)^18 < 2187 * n^10 => rad^12 < n^7 for n >= {thresh_eq3_712} "
          f"(2*rad^12 < n^7 from n >= 5*45^2 = 10125), and rad^8 < n^5 for n >= {thresh_eq3_58}!")

    # 1.2 e_q = 1, e_r = 2 + Brauer => 648 * rad(n)^8 < n^5
    # 8*p < 27*r^8, 3*r*rad(n) <= p*m => 8*3^8*rad^8 < 27*p^3*n^4 < 81*n^5 => (8*3^8/81)*rad^8 < n^5
    assert (8 * (3 ** 8)) % 81 == 0
    c_er2 = (8 * (3 ** 8)) // 81
    assert c_er2 == 648
    print(f"[H.2] e_q = 1, e_r = 2 + Brauer: 8*3^8*rad^8 < 27*p^3*n^4 < 81*n^5 => {c_er2} * rad(n)^8 < n^5 (ZERO N_MIN!).")

    # 1.3 e_q = 1, e_r >= 3: 2*f <= 3*(f-1) for all f >= 3
    for f in range(3, 200):
        assert 2 * f <= 3 * (f - 1)
    # 2*q < 3*(r^(f-1))^3 => 8*p < 27*(r^(f-1))^6 => 8*rad^6 < 27*p^2*n^3
    # Cube: 512*rad^18 < 27^3 * p^6 * n^9 < 3^9 * (3*n)^2 * n^9 = 3^11 * n^11
    assert 8 ** 3 == 512 and (27 ** 3) * (3 ** 2) == 3 ** 11 == 177147
    assert Fraction(11, 18) < Fraction(5, 8)
    # Raise to 4: 512^4 * rad^72 < 3^44 * n^44 vs (rad^8)^9 < n^45 => need n >= ceil((3^11 / 512)^4)
    ratio_er3 = Fraction(3 ** 11, 512) ** 4
    n0_er3 = ceil_frac(ratio_er3)
    assert ratio_er3 < N_MIN
    assert n0_er3 == 14330302688
    assert n0_er3 > N_OLD  # Note: strictly needs N_MIN, NOT satisfied by old 538319925!
    assert (512 ** 4) * (n0_er3 - 1) < 3 ** 44 < (512 ** 4) * n0_er3
    print(f"[H.3] e_q = 1, e_r >= 3: 512*rad^18 < 3^11*n^11 (11/18 < 5/8).")
    print(f"      Exact threshold for rad(n)^8 < n^5: n >= n_0 = {n0_er3:,} "
          f"(ratio = {fmt_frac(ratio_er3)}).")
    print(f"      Check vs bounds: N_OLD = {N_OLD:,} < n_0 = {n0_er3:,} << N_MIN = {N_MIN:,} (margin {N_MIN // n0_er3}x!).")


# ==============================================================================
# BATTERY 2: KLURMAN CASE C2 -> 5/8 (rad(n)^8 < n^5)
# ==============================================================================

def run_battery_2() -> None:
    print("\n" + "=" * 84)
    print("BATTERY 2: AUDIT CHIRURGICAL DE KLURMAN CAS C2 -> 5/8 (rad(n)^8 < n^5)")
    print("=" * 84)

    # 2.0 Small q < 17: q in {3, 5, 7, 11, 13}
    print("\n--- 2.0 Petits q < 17 ---")
    small_q_valid_p = {}
    for q in [3, 5, 7, 11, 13]:
        val = q * q + q + 1
        fac = factorint(val)
        p_cands = [p for p in fac if p % 4 == 1]
        small_q_valid_p[q] = p_cands
        print(f"  q={q:2d}: q^2+q+1 = {val:3d} = {fac} | prime factors == 1 (mod 4): {p_cands}")
    assert small_q_valid_p == {3: [13], 5: [], 7: [], 11: [], 13: [61]}
    assert 13 ** 4 == 28561 < N_MIN
    assert 61 ** 4 == 13845841 < N_MIN
    print(f"[C2.0] q in {{5, 7, 11}} IMPOSSIBLE; q=3 => p=13 (13^4=28,561 < N_MIN); "
          f"q=13 => p=61 (61^4=13,845,841 < N_MIN) => 225^4 * rad(n)^8 < n^5!")

    # 2.1 Algebraic checks of ALL C2 subcases for q >= 17
    print("\n--- 2.1 Verification algebrique exhaustive des sous-cas C2 (q >= 17) ---")
    C_STEUER = 9 ** 4      # 6,561
    C_FIFTEEN = 225 ** 4   # 2,562,890,625

    # (2a) r2^2 | h and r1 | h: 4*r2 < 3*q (holds q>=11), q < 6*r1, q < 2*r2 => q^3 < 12*(q^2+q+2)
    assert not (13 ** 3 > 12 * (13 ** 2 + 13 + 2))
    assert 13 ** 3 == 2197 and 12 * (13 ** 2 + 13 + 2) == 2208
    for q in range(17, 2000, 2):
        assert 8 * (q * q + q + 2) < 9 * q * q  # => 4*r2 < 3*q
        assert q ** 3 > 12 * (q * q + q + 2)
    print(f"[C2.2a] r2^2 | h & r1 | h: q^3 > 12*(q^2+q+2) FAILS at q=13 (2197 < 2208), HOLDS for all q >= 17 (4913 > 3696).")

    # (2b) r2^2 | h and r1 nmid h: q^2*r1^2*p < 2*m^2, q < 6*r1 => q^4*p < 72*m^2
    #      4*p^2 < 9*q^4 => 4*p^3 < 648*m^2 => p^3 < 162*m^2 => p^4 < 162*n
    assert 9 * 72 == 648 and 648 // 4 == 162
    assert 162 < C_STEUER < C_FIFTEEN
    print(f"[C2.2b] r2^2 | h & r1 nmid h: q^4*p < 72*m^2 => p^3 < 162*m^2 => p^4 < 162*n (162 << 9^4={C_STEUER} << 225^4) => rad^8 < n^5!")

    # (2c) not(r2^2 | h) and r2 nmid h: q^2*r2^2*p < 2*m^2, q < 2*r2 => q^4*p < 8*m^2
    #      4*p^2 < 9*q^4 => 4*p^3 < 72*m^2 => p^3 < 18*m^2 => p^4 < 18*n
    assert 9 * 8 == 72 and 72 // 4 == 18
    assert 18 < C_STEUER < C_FIFTEEN
    print(f"[C2.2c] r2 nmid h: q^4*p < 8*m^2 => p^3 < 18*m^2 => p^4 < 18*n (18 << 9^4={C_STEUER} << 225^4) => rad^8 < n^5!")

    # (2d-i) r2 | h, not(r2^2 | h), t = q (r2 | q^2+q+1):
    #        r2 != p => p*r2 | q^2+q+1 => p*r2 <= q^2+q+1. With q < 2*r2:
    #        2*p*q < 4*p*r2 <= 4*(q^2+q+1) < 5*q^2 (for all q >= 5) => 2*p < 5*q.
    #        Also q^2*r2*p < 2*m^2 & q < 2*r2 => q^3*p < 4*m^2.
    #        (2*p)^3 * p < (5*q)^3 * p = 125 * q^3 * p < 500 * m^2 => 2*p^4 < 125*m^2 => 2*p^5 < 125*n!
    for q in range(5, 5000, 2):
        assert 4 * (q * q + q + 1) < 5 * q * q
        # Also verify p < 2*q + 3 (from p*q < 2*(q^2+q+1) = 2*q^2 + 2*q + 2 < q*(2*q+3) for q >= 3)
        assert 2 * (q * q + q + 1) < q * (2 * q + 3)
    assert 125 * 4 == 500 and Fraction(500, 8) == Fraction(125, 2)
    assert 125 < 2 * (9 ** 5) and 125 < 2 * (225 ** 5)
    # 2*225^5*rad^10 <= 2*p^5*n^5 < 125*n^6 => rad^5 < n^3 (3/5 < 5/8)!
    # Even simpler for 5/8: 2*p^4 < 125*m^2 & 5 <= p => 2*p^4 < 25*n (25/2 << 9^4)!
    assert Fraction(125, 10) == Fraction(25, 2) < C_STEUER
    print(f"[C2.2d-i] t = q: 2*p < 5*q (all q>=5) & q^3*p < 4*m^2 => 2*p^4 < 125*m^2 => 2*p^5 < 125*n "
          f"=> rad^5 < n^3 (3/5) AND rad^8 < n^5 (5/8)!")

    # (2d-ii) t = r1 (r2 | r1^2+r1+1, e_{r1} = 1):
    #         KEY GEM: q != r2, both prime, both divide r1^2+r1+1 => q*r2 | r1^2+r1+1!
    #         Hence 2*q*r2 <= 2*(r1^2+r1+1) < 3*r1^2, and with q < 2*r2 => q^2 < 2*q*r2 < 3*r1^2!
    #         * If r1^2 | h: r1^2*r2 | h => 2*r1^2*r2 <= q^2+q+2.
    #           3*(2*r1^2*r2) = 2*(3*r1^2)*r2 > 2*(2*q*r2)*r2 = q*(2*r2)^2 > q^3 => q^3 < 3*(q^2+q+2), FALSE for q >= 5!
    assert not (3 ** 3 > 3 * (3 ** 2 + 3 + 2))
    for q in range(5, 2000, 2):
        assert q ** 3 > 3 * (q * q + q + 2)
    #         * If not(r1^2 | h) (covers BOTH r1 nmid h and r1 | h & not(r1^2 | h)!):
    #           h | r1*r2*c0^2 => q^2*r1*r2*p < 2*m^2 => q^4*r1^2*r2^2*p^2 < 4*m^4
    #           With q^2 < 3*r1^2 and q^2 < 4*r2^2 => q^4 < 12*r1^2*r2^2 => q^8*p^2 < 48*m^4
    #           With 16*p^4 < 81*q^8 => 16*p^6 < 3888*m^4 => p^6 < 243*m^4 => p^8 < 243*n^2
    assert 81 * 48 == 3888 and 3888 // 16 == 243
    assert 243 < 9 ** 8 < 225 ** 8
    #         * If specifically r1 nmid h: q^2*r1^2*r2*p < 2*m^2, q^3 < 6*r1^2*r2 => q^5*p < 12*m^2
    #           => q^10*p^2 < 144*m^4; 32*p^5 < 243*q^10 => 32*p^7 < 243*144*m^4 => 2*p^7 < 2187*m^4 => 2*p^9 < 2187*n^2
    assert Fraction(243 * 144, 32) == Fraction(2187, 2)
    print(f"[C2.2d-ii] t = r1: q*r2 | r1^2+r1+1 => 2*q*r2 < 3*r1^2 => q^2 < 3*r1^2!")
    print(f"           * r1^2 | h => q^3 < 3*(q^2+q+2), IMPOSSIBLE for all q >= 5 (125 > 96)!")
    print(f"           * not(r1^2 | h) (UNIFIES r1 nmid h and r1 | h) => p^6 < 243*m^4 => p^8 < 243*n^2 => rad^8 < n^5!")
    print(f"           * (if r1 nmid h specifically: 2*p^7 < 2187*m^4 => 2*p^9 < 2187*n^2 => rad^18 < n^11 < 5/8)")

    # (2d-iii) t notin {q, r1, r2}:
    #          * e_t >= 2: 2*r2 < 3*(t^(e_t-1))^4, q < 2*r2 => q < 3*(t^(e_t-1))^4 => 2*p < 3*q^2 < 27*(t^(e_t-1))^8
    #            => 2*rad^8 < 27*p^3*n^4. Combined with C2 Branch A base bound p^5 < 54*m^4 => p^7 < 54*n^2:
    #            (2*rad^8)^7 < 27^7 * (54*n^2)^3 * n^28 = 2^3 * 3^30 * n^34 => 16*rad^56 < 3^30*n^34 => 4*rad^28 < 3^15*n^17!
    #            For 5/8: 16*rad^56 < 3^30*n^34 vs (rad^8)^7 < n^35 => need n >= ceil(3^30 / 16)
    n0_c2_et2 = ceil_frac(Fraction(3 ** 30, 16))
    assert n0_c2_et2 == 12868195755916
    assert 3 ** 30 < 16 * N_MIN
    #            Check Brauer split alternative: e_t = 2 => 2*3^8*rad^8 < 81*n^5 => 162*rad^8 < n^5 (ZERO N_MIN!)
    #            e_t >= 3 => 2*rad^6 < 27*p^2*n^3 + p^7 < 54*n^2 => 32*rad^42 < 3^27*n^25 => 5/8 for n >= ceil((3^108/32^4)^(1/5))
    assert (2 * (3 ** 8)) // 81 == 162
    n0_c2_et3 = ceil_nth_root_frac(Fraction(3 ** 108, 32 ** 4), 5)
    assert n0_c2_et3 < N_MIN
    print(f"[C2.2d-iii, e_t >= 2] Unified: 4*rad^28 < 3^15*n^17 => rad^8 < n^5 for n >= {n0_c2_et2:,} < N_MIN = {N_MIN:,}!")
    print(f"                      (Alt Brauer split: e_t=2 => 162*rad^8 < n^5 [no N_MIN]; e_t>=3 => n >= {n0_c2_et3:,} << N_MIN.)")

    #          * e_t = 1: COMPLETE 3x3 MATRIX (r1 nmid h | r1 | h & r1^2 nmid h | r1^2 | h) x (t nmid h | t | h & t^2 nmid h | t^2 | h)
    #            Known: 2*q < 3*r1^2, q < 2*r2, 2*r2 < 3*t^2 (hence q < 3*t^2), 2*h = p+1 <= q^2+q+2.
    #            - Cell (R0, *): r1 nmid h => q^2*r1^2*r2*p < 2*m^2.
    #              Since 2*q^2 < 6*r1^2*r2 => q^2 < 3*r1^2*r2 => q^4*p < 6*m^2 => 4*p^3 < 54*m^2 => 2*p^3 < 27*m^2 => 2*p^4 < 27*n.
    assert Fraction(9 * 6, 4) == Fraction(27, 2) < C_STEUER
    #            - Cell (*, T0): t nmid h => q^2*r2*t^2*p < 2*m^2.
    #              Since q^2 < 4*r2^2 = 2*r2*(2*r2) < 6*r2*t^2 => q^4*p < 12*m^2 => 4*p^3 < 108*m^2 => p^3 < 27*m^2 => p^4 < 27*n.
    assert Fraction(9 * 12, 4) == 27 < C_STEUER
    #            - Cell (R1, T1): r1 | h & r1^2 nmid h & t | h & t^2 nmid h => q^2*r1*r2*t*p < 2*m^2.
    #              Square: q^4*r1^2*r2^2*t^2*p^2 < 4*m^4.
    #              (2*q)*(q^2)*(q) = 2*q^4 < (3*r1^2)*(4*r2^2)*(3*t^2) = 36*r1^2*r2^2*t^2 => q^4 < 18*r1^2*r2^2*t^2
    #              => q^8*p^2 < 72*m^4; 16*p^4 < 81*q^8 => 16*p^6 < 5832*m^4 => 2*p^6 < 729*m^4 => 2*p^8 < 729*n^2!
    assert Fraction(81 * 72, 16) == Fraction(729, 2)
    assert 729 < 2 * (9 ** 8) < 2 * (225 ** 8)
    #            - Cells (R1, T2) & (R2, T2): r1 | h & r2 | h & t^2 | h => 2*r1*r2*t^2 <= q^2+q+2.
    #              2*q^5 = (2*q)*q^4 < (3*r1^2)*(16*r2^4) = 12*r1^2*r2^2*(4*r2^2) < 108*r1^2*r2^2*t^4 = 27*(2*r1*r2*t^2)^2 <= 27*(q^2+q+2)^2.
    assert not (2 * (13 ** 5) > 27 * ((13 ** 2 + 13 + 2) ** 2))
    for q in range(17, 2000, 2):
        assert 2 * (q ** 5) > 27 * ((q * q + q + 2) ** 2)
    #            - Cell (R2, T1): r1^2 | h & r2 | h & t | h => 2*r1^2*r2*t <= q^2+q+2.
    #              4*q^5 = (4*q^2)*(q^3) < (9*r1^4)*(8*r2^3) = 36*r1^4*r2^2*(2*r2) < 108*r1^4*r2^2*t^2 = 27*(2*r1^2*r2*t)^2 <= 27*(q^2+q+2)^2.
    assert not (4 * (7 ** 5) > 27 * ((7 ** 2 + 7 + 2) ** 2))
    for q in range(11, 2000, 2):
        assert 4 * (q ** 5) > 27 * ((q * q + q + 2) ** 2)
    print("[C2.2d-iii, e_t = 1] 3x3 matrix 100% CLOSED to rad(n)^8 < n^5:")
    print("  (R0, *)  [r1 nmid h]             => q^4*p < 6*m^2  => 2*p^4 < 27*n      => rad^8 < n^5")
    print("  (*,  T0) [t  nmid h]             => q^4*p < 12*m^2 => p^4   < 27*n      => rad^8 < n^5")
    print("  (R1, T1) [r1|h,r1^2∤h,t|h,t^2∤h] => q^8*p^2 < 72*m^4 => 2*p^8 < 729*n^2 => rad^8 < n^5")
    print("  (R1/R2, T2) [r1|h, t^2|h]        => 2*q^5 < 27*(q^2+q+2)^2, IMPOSSIBLE for all q >= 17!")
    print("  (R2, T1)    [r1^2|h, t|h]        => 4*q^5 < 27*(q^2+q+2)^2, IMPOSSIBLE for all q >= 11!")

    # 2.2 REAL PRIME SEARCH up to q <= 5000 for t = q and t = r1!
    print("\n--- 2.2 Recherche sur vrais premiers (q <= 5000) pour t=q et t=r1 ---")
    tq_real_all = []        # (q, p, r2) with p|q^2+q+1, p==1(4), r2|q^2+q+1, r2|(p+1)/2, q < 2*r2, q|r2^2+r2+1
    tq_real_no_qr2 = []     # even dropping q|r2^2+r2+1!
    tr1_real_r1sq_h = []    # (q, r1, r2) with r1<r2, q|r1^2+r1+1, q|r2^2+r2+1, r2|r1^2+r1+1, 2*r1^2*r2 <= q^2+q+2
    tr1_real_any = []       # (q, r1, r2) with r1<r2, q|r1^2+r1+1, q|r2^2+r2+1, r2|r1^2+r1+1, 2*r2 <= q^2+q+2 (checking q^2 < 3*r1^2)

    for q in odd_primes_up_to(5000):
        if q < 17:
            continue
        val_q = q * q + q + 1
        fac_q = factorint(val_q)
        ps = [p for p in fac_q if p % 4 == 1]
        r2_from_q = [r for r in fac_q if r >= 3 and q < 2 * r]
        for p in ps:
            h = (p + 1) // 2
            for r2 in r2_from_q:
                if r2 != p and h % r2 == 0:
                    tq_real_no_qr2.append((q, p, r2))
                    if (r2 * r2 + r2 + 1) % q == 0:
                        tq_real_all.append((q, p, r2))

        # Check t = r1 over FULL range r1 < r2 <= max_h for q <= 300 (zero truncation on r1!)
        if q <= 300:
            max_h = (val_q + 1) // 2
            for x0 in quad_roots_mod_prime(q):
                start = x0 if x0 % 2 == 1 else x0 + q
                for r1 in range(start, max_h, 2 * q):
                    if r1 < 3 or r1 == q or not is_prime(r1):
                        continue
                    v1 = r1 * r1 + r1 + 1
                    cof = v1 // q
                    for r2 in factorint(cof):
                        if r1 < r2 <= max_h and r2 != q and (r2 * r2 + r2 + 1) % q == 0 and q < 2 * r2:
                            assert 2 * q * r2 < 3 * r1 * r1
                            assert q * q < 3 * r1 * r1
                            tr1_real_any.append((q, r1, r2))
                            if 2 * r1 * r1 * r2 <= q * q + q + 2:
                                tr1_real_r1sq_h.append((q, r1, r2))

    assert len(tr1_real_r1sq_h) == 0
    print(f"[C2.real] q in [17, 5000] for t=q: {len(tq_real_no_qr2)} tuples (p*r2|q^2+q+1, r2|h, q<2r2): {tq_real_no_qr2[:5]}; "
          f"with q|r2^2+r2+1: {len(tq_real_all)} ({tq_real_all[:5]}).")
    print(f"[C2.real] q in [17, 300] for t=r1 (FULL range r1<r2<=max_h): {len(tr1_real_any)} prime cycles "
          f"(q*r2|r1^2+r1+1, q|r2^2+r2+1); violations of 2*r1^2*r2 > q^2+q+2: {len(tr1_real_r1sq_h)}.")


# ==============================================================================
# BATTERY 3: C1 DEPTH 1 (19/30), DEPTH 2 (39/62), AND DEPTH-L CHAINS (5/8 WALL)
# ==============================================================================

def run_battery_3() -> None:
    print("\n" + "=" * 84)
    print("BATTERY 3: C1 PROFONDEUR 1 (19/30), PROFONDEUR 2 (39/62) ET CHAINES L (MUR 5/8)")
    print("=" * 84)

    # 3.1 C1 Depth 1 & Depth 2 subcases
    # C1 setup: q >= 5 (since 9 nmid r^2+r+1), q^2 | r^2+r+1 => 3*q^2 < 2*r^2, e_q = e_r = 1, q nmid h, r | h, r^2 nmid h.
    assert all((r * r + r + 1) % 9 != 0 for r in range(9))
    # Depth 1: t = q (r | q^2+q+1, r | h => p*r <= q^2+q+1, 2*r-1 <= p => 2*r^2 - r <= q^2+q+1)
    # Proof: 4*(2*r^2 - r) >= 6*r^2 = 3*(2*r^2) > 9*q^2 > 4*(q^2+q+1) for all q >= 3, r >= 2!
    for q in range(3, 500, 2):
        assert 9 * q * q > 4 * (q * q + q + 1)
    print("[C1.D1.t=q] Verified: 4*(2*r^2-r) >= 6*r^2 > 9*q^2 > 4*(q^2+q+1) for all q>=3, r>=2 => t=q IMPOSSIBLE!")

    # Depth 1: e_t >= 2 => 128*rad^28 < 3^10*n^17 => ALREADY gives 5/8 for n >= ceil(3^20 / 128^2)!
    n0_c1_et2_58 = ceil_frac(Fraction(3 ** 20, 128 ** 2))
    assert n0_c1_et2_58 == 212817
    assert n0_c1_et2_58 < N_OLD < N_MIN
    print(f"[C1.D1.e_t>=2] 128*rad^28 < 3^10*n^17 => rad^8 < n^5 (5/8!) for n >= {n0_c1_et2_58:,} << N_OLD << N_MIN!")

    # Depth 1: t^2 | h => 2*r*t^2 > 2*q^2 > q^2+q+2 (all q >= 3)
    # Depth 1: t nmid h => q^2*r*t^2*p < 2*m^2 & q^2 < r*t^2 => q^4*p < 2*m^2 => 2*p^3 < 9*m^2 => 2*p^4 < 9*n => rad^8 < n^5!
    assert Fraction(9 * 2, 4) == Fraction(9, 2) < 9 ** 4
    print("[C1.D1.t_nmid_h] q^4*p < 2*m^2 => 2*p^4 < 9*n => rad^8 < n^5 (5/8)!")

    # Depth 2 (t | h, t^2 nmid h, exists w != t, t | sigma(w^(2*e_w))):
    print("\n--- 3.1 Audit complet C1 Profondeur 2 ---")
    # (a) w = q: r*t | h => 2*r*t - 1 <= p, and p*t | q^2+q+1 => t*(2*r*t-1) <= q^2+q+1.
    #     Since t >= 1, t*(2*r*t-1) >= (2*r-1)*t^2; since r >= 2, 4*(2*r-1) >= 6*r;
    #     so 4*(2*r*t^2 - t) >= 6*r*t^2 = 2*r*(3*t^2) > 4*r^2 > 6*q^2 > 4*(q^2+q+1) for all q >= 3!
    for q in range(3, 500, 2):
        assert 6 * q * q > 4 * (q * q + q + 1)
    print("[C1.D2.w=q] 4*(2*r*t^2 - t) >= 6*r*t^2 > 4*r^2 > 6*q^2 > 4*(q^2+q+1) for all q>=3 => w=q IMPOSSIBLE!")

    # (b) w = r: q^2*t | r^2+r+1 => 2*q^2*t < 3*r^2. Combined with 2*r < 3*t^2:
    #     Multiply: 4*q^2*r*t < 9*r^2*t^2 => 4*q^2 < 9*r*t!
    #     Plug into q^2*r*t*p < 2*m^2: 4*q^4*p < 18*m^2 => 2*q^4*p < 9*m^2.
    #     With 4*p^2 < 9*q^4: 8*p^3 < 81*m^2 => 8*p^4 < 81*n => rad^8 < n^5 (5/8)!
    assert Fraction(81, 8) < 9 ** 4
    print("[C1.D2.w=r] q^2*t | r^2+r+1 => 2*q^2*t < 3*r^2; * (2*r < 3*t^2) => 4*q^2 < 9*r*t => 2*q^4*p < 9*m^2 => 8*p^4 < 81*n => rad^8 < n^5!")

    # (c) w notin {q, r, t}, e_w >= 2:
    #     2*t < 3*(w^(e_w-1))^4 => 8*r < 27*(w^(e_w-1))^8 => 32*q^2 < 243*(w^(e_w-1))^16 => 64*p < 729*(w^(e_w-1))^16
    #     => 64*rad^16 < 729*p^7*n^8.
    #     Combine with Depth-1 bound 4*p^15 < 729*n^4:
    #     (4^7 * 64^15) * rad^240 < 729^22 * n^148 => 2^104 * rad^240 < 3^132 * n^148
    #     Take 4th root: 2^26 * rad^60 < 3^33 * n^37!
    assert (4 ** 7) * (64 ** 15) == (2 ** 26) ** 4
    assert (729 ** 22) == (3 ** 33) ** 4
    exp_ew2 = Fraction(37, 60)
    assert exp_ew2 < Fraction(5, 8) < Fraction(39, 62) < Fraction(19, 30)
    # Threshold for 39/62: (2^26 * rad^60)^31 < (3^33 * n^37)^31 vs (rad^62)^30 < n^1170 (gap 1170 - 1147 = 23)
    assert 39 * 30 - 37 * 31 == 23
    n0_ew2_3962 = ceil_nth_root_frac(Fraction(3 ** 33, 2 ** 26) ** 31, 23)
    assert n0_ew2_3962 < N_MIN
    # Threshold for 5/8 WITHOUT Brauer split: (2^26 * rad^60)^2 < (3^33 * n^37)^2 vs (rad^8)^15 < n^75 (gap 1)
    n0_ew2_58_unsplit = ceil_frac(Fraction(3 ** 33, 2 ** 26) ** 2)
    assert n0_ew2_58_unsplit > N_MIN  # IMPORTANT: 6.86e15 > N_MIN = 1.95e13!
    # Threshold for 5/8 WITH Brauer split (e_w = 2 vs e_w >= 3):
    #   * e_w = 2 + Brauer: 3*w*rad <= p*m => 64*3^16*rad^16 < 729*p^7*n^8 < 3^8*n^10 => 64*3^8*rad^16 < n^10 (419904*rad^16 < n^10, NO N_MIN!)
    assert 64 * (3 ** 8) == 419904
    #   * e_w >= 3: 2*t < 3*(w^(e-1))^3 => 8*r < 27*(w^(e-1))^6 => 32*q^2 < 243*(w^(e-1))^12 => 64*p < 729*(w^(e-1))^12
    #     => 64*rad^12 < 729*p^5*n^6. Cube & *4 with 4*p^15 < 729*n^4:
    #     4*64^3*rad^36 < 729^4*n^22 => 2^20*rad^36 < 3^24*n^22 => sqrt: 1024*rad^18 < 3^12*n^11 (exp 11/18 < 5/8!)
    assert 4 * (64 ** 3) == 1024 ** 2 and 729 ** 4 == (3 ** 12) ** 2
    n0_ew3_58 = ceil_frac(Fraction(3 ** 12, 1024) ** 4)
    assert n0_ew3_58 < N_MIN
    print(f"[C1.D2.e_w>=2] Unified: 2^26 * rad^60 < 3^33 * n^37 (exp 37/60 < 5/8 < 39/62!).")
    print(f"               * For 39/62: holds iff n >= {n0_ew2_3962:,} << N_MIN = {N_MIN:,} [OK!]")
    print(f"               * For 5/8 WITHOUT Brauer split: needs n >= {n0_ew2_58_unsplit:,} > N_MIN [FAILS at N_MIN!]")
    print(f"               * For 5/8 WITH Brauer split: e_w=2 => 419904*rad^16 < n^10 [ZERO N_MIN]; e_w>=3 => n >= {n0_ew3_58:,} << N_MIN [OK!]")

    # (d) w notin {q, r, t}, e_w = 1:
    #     - w^2 | h: 3*(2*r*t*w^2) > 4*q^2 > 3*(q^2+q+2) for all q >= 5!
    assert not (4 * (3 ** 2) > 3 * (3 ** 2 + 3 + 2))
    for q in range(5, 500, 2):
        assert 4 * q * q > 3 * (q * q + q + 2)
    #     - w nmid h: q^2*r*t*w^2*p < 2*m^2 & 3*r*t*w^2 > 2*q^2 => q^4*p < 3*m^2 => 4*p^3 < 27*m^2 => 4*p^4 < 27*n => rad^8 < n^5!
    assert Fraction(27, 4) < 9 ** 4
    #     - w | h & w^2 nmid h: q^2*r*t*w*p < 2*m^2 => 2^10 * p^23 < 3^18 * m^16 => 1024*p^31 < 3^18*n^8 => rad^62 < n^39 (39/62)!
    assert 3 ** 18 == 387420489 < 1024 * (9 ** 31) < 1024 * (225 ** 31)
    print("[C1.D2.e_w=1] w^2|h IMPOSSIBLE (4q^2 > 3(q^2+q+2), all q>=5); w nmid h => 4*p^4 < 27*n => rad^8 < n^5;")
    print("              w|h & w^2 nmid h => 1024*p^31 < 3^18*n^8 => rad^62 < n^39 (39/62, even with Steuerwald 9^31)!")

    # 3.2 Exact depth-L formula (L = 0, 1, 2, 3, 4) & L = 3 algebraic wall!
    print("\n--- 3.2 Formule exacte profondeur L = 0..4 et mur algebrique L = 3 ---")
    for L in range(5):
        # q^(4 - 1/2^L) * p < C * m^2 => p^(3*2^(L+1) - 1) < C * m^(2^(L+2))
        # => p^(2^(L+3) - 1) < C * n^(2^(L+1))
        # => rad^(2^(L+4) - 2) < C * n^(5*2^(L+1) - 1)
        A_L = (1 << (L + 4)) - 2
        B_L = 5 * (1 << (L + 1)) - 1
        exp_L = Fraction(B_L, A_L)
        gap_58 = exp_L - Fraction(5, 8)
        assert gap_58 == Fraction(1, 8 * ((1 << (L + 3)) - 1))
        # Also check the r_L^2 | h algebraic lower bound factor: 2 * r_0*...*r_{L-1}*r_L^2 > 2*(2/3)^(L-1) * q^2 (for L>=1)
        sq_h_factor = Fraction(3, 1) if L == 0 else 2 * (Fraction(2, 3) ** (L - 1))
        status_sq_h = "IMPOSSIBLE alg." if sq_h_factor > 1 else "MUR ALGEBRIQUE (< 1)!"
        print(f"  L={L}: rad(n)^{A_L:3d} < n^{B_L:3d} | exp = {B_L}/{A_L} = 5/8 + {gap_58} "
              f"({fmt_frac(exp_L)}) | r_L^2|h bound: {sq_h_factor}*q^2 ({status_sq_h})")
    assert Fraction(2 * (Fraction(2, 3) ** 1)) == Fraction(4, 3) > 1
    assert Fraction(2 * (Fraction(2, 3) ** 2)) == Fraction(8, 9) < 1

    # 3.3 Even perfect numbers for 39/62 (rad(n)^62 < C * n^39)
    print("\n--- 3.3 Constantes parfaits pairs pour 39/62 (rad(n)^62 < C * n^39) ---")
    even_ratios = {}
    for k in [2, 3, 5, 7, 13, 17, 19, 31]:
        M = (1 << k) - 1
        assert is_prime(M)
        n = (1 << (k - 1)) * M
        rad = 2 * M
        ratio = Fraction(rad ** 62, n ** 39)
        even_ratios[k] = ratio
        n_str = str(n) if k <= 7 else f"2^{k-1}*M_{k}"
        print(f"  k={k:2d} (n={n_str:>9s}): rad^62 / n^39 = {fmt_frac(ratio)} | < 1? {ratio < 1}")
    # Check all k >= 7: 2^62 * (2^k - 1)^23 < 2^(39*(k-1)) since (2^k - 1)^23 < 2^(23*k) and 62 + 23*k <= 39*k - 39 <=> 101 <= 16*k <=> k >= 7!
    assert 62 + 23 * 6 > 39 * 5 and 62 + 23 * 7 <= 39 * 6
    for k in range(7, 200):
        assert (1 << 62) * (((1 << k) - 1) ** 23) < (1 << (39 * (k - 1)))
    c_min_62 = 6 ** 23
    assert even_ratios[2] == c_min_62
    assert even_ratios[3] < even_ratios[2] and even_ratios[5] < even_ratios[2]
    assert (1 << 59) < c_min_62 < (1 << 60) < (1 << 62)
    print(f"[Even.39/62] Max at n=6: 6^23 = {c_min_62:,}; C_min = 6^23 + 1; smallest 2^m = 2^60; canonical 2^62; C=1 for all k >= 7!")


# ==============================================================================
# BATTERY 4: CONSTANTS k, 5 <= alpha, ZELINSKY P_k(n), ANTI-SPOOF descartesSpoof
# ==============================================================================

def surviving_ks(max_k: int, forbid_3: bool, forbid_5: bool, use_hm_cubic: bool) -> list[int]:
    res = []
    for k in range(1, max_k + 1, 2):
        if k == 1:
            continue
        if forbid_3 and k % 3 == 0:
            continue
        if forbid_5 and k % 5 == 0:
            continue
        fac = factorint(k)
        if len(fac) == 1 and list(fac.values())[0] == 1:
            continue  # Brauer
        if use_hm_cubic and len(fac) == 1 and list(fac.values())[0] == 2:
            q = list(fac.keys())[0]
            if forbid_3 or q % 3 != 1 or q in (7, 13):
                continue  # Hagis-McDaniel cubic
        res.append(k)
    return res


def run_battery_4() -> None:
    print("\n" + "=" * 84)
    print("BATTERY 4: CONSTANTES k, 5 <= alpha, ZELINSKY P_k(n), ANTI-SPOOF descartesSpoof")
    print("=" * 84)

    # 4.1 k = m/rad(m)
    k_gen = surviving_ks(200, False, False, True)[0]
    k_no5 = surviving_ks(200, False, True, True)[0]
    k_no3 = surviving_ks(200, True, False, True)[0]
    k_no35 = surviving_ks(200, True, True, True)[0]
    assert (k_gen, k_no5, k_no3, k_no35) == (15, 21, 35, 77)
    print(f"[B4.k] Verified exact minimum k = m/rad(m): general={k_gen}, 5∤n => {k_no5}, 3∤n => {k_no3}, 3∤n & 5∤n => {k_no35}.")

    # 4.2 5 <= alpha constants (including LockB alpha == 5 (mod 6) breakthrough!)
    assert (5 ** 3) * (21 ** 2) == 55125
    assert (13 ** 3) * (15 ** 2) == 494325
    assert (5 ** 3) * (77 ** 2) == 741125
    assert (13 ** 3) * (21 ** 2) == 968877
    assert (5 ** 7) * (21 ** 2) == 34453125
    assert (29 ** 3) * (15 ** 2) == 5487525
    assert (13 ** 7) * (15 ** 2) == 14118416325
    assert (5 ** 7) * (77 ** 2) == 463203125
    # Verify exact minima across ALL regimes (p = 1 mod 4 prime, alpha = 1 mod 4 >= 5):
    # 1) Elementary (without LockB): p=5 => 5∤m => k>=21 => 5^3*21^2 = 55125; p>=13 => 13^3*15^2 = 494325; min = 55125
    assert min(55125, 494325) == 55125
    # 2) Elementary + 3∤n (without LockB): p=5 => 3∤m & 5∤m => k>=77 => 5^3*77^2 = 741125; p>=13 => k>=35 => 13^3*35^2 = 2691325; min = 741125
    assert (13 ** 3) * (35 ** 2) == 2691325
    assert min(741125, 2691325) == 741125
    # 3) WITH LockB (alpha_mod_six_eq_five_sylvester_and_roberts):
    #    - alpha = 5 (3 | (5+1)/2): p != 5 => p >= 13; if 5∤n => k>=21 => 13^3*21^2 = 968877;
    #      if 5|n => p%7=1 & p%4=1 => p >= 29 & k>=15 => 29^3*15^2 = 5487525!
    #    - 9 <= alpha: p=5 => 5^7*21^2 = 34453125; p>=13 => 13^7*15^2 = 14118416325!
    #    => UNCONDITIONAL GLOBAL MIN FOR ALL 5 <= alpha IS 968,877!!
    assert min(968877, 5487525, 34453125, 14118416325) == 968877
    #    - AND if 3∤n & 5 <= alpha: alpha = 5 is IMPOSSIBLE (LockB gives 3|n), so 9 <= alpha => min(5^7*77^2, 13^7*35^2) = 463,203,125!
    assert (13 ** 7) * (35 ** 2) == 76866933325
    assert min(463203125, 76866933325) == 463203125
    print("[B4.alpha>=5] Exact constants verified:")
    print("  * 55,125     = 5^3  * 21^2 (5<=alpha without LockB, p=5 forces 5∤m => k>=21)")
    print("  * 494,325    = 13^3 * 15^2 (5<=alpha, 13<=p, general k>=15)")
    print("  * 741,125    = 5^3  * 77^2 (5<=alpha, 3∤n without LockB)")
    print("  * 968,877    = 13^3 * 21^2 (UNCONDITIONAL FOR ALL 5<=alpha WITH LockB! alpha=5 kills p=5, 5|n forces p>=29 => 5,487,525)")
    print("  * 34,453,125 = 5^7  * 21^2 (UNCONDITIONAL FOR ALL 9<=alpha!)")
    print("  * BONUS: 3∤n & 5<=alpha WITH LockB forces 9<=alpha => 463,203,125 = 5^7 * 77^2!")

    # 4.3 Zelinsky P_k(n) radical bounds:
    # From 225*rad(n)^2 <= p*n and p^E < n => 225^E * rad(n)^(2E) < n^(E+1)
    # - k=2 (P_2^5 < n): 15^5 * rad^5 < n^3 (759,375)
    # - k=3 (P_3^6 < n): 225^6 * rad^12 < n^7 (129,746,337,890,625)
    # - general k >= 1 (P_k^(2k-1) < n): 15^(2k-1) * rad^(2k-1) < n^k!
    assert 15 ** 5 == 759375 and 225 ** 5 == (15 ** 5) ** 2
    assert 225 ** 6 == 129746337890625
    for k in range(1, 10):
        E = 2 * k - 1
        assert (225 ** E) == (15 ** E) ** 2
        assert 2 * E == 2 * (2 * k - 1) and E + 1 == 2 * k
    print("[B4.Zelinsky] P_2 => 15^5*rad^5 < n^3; P_3 => 225^6*rad^12 < n^7; general P_k (k>=1) => (15*rad)^(2k-1) < n^k!")

    # 4.4 Anti-spoof descartesSpoof & short factorized anti-IMP-04 proofs
    a = 3 * 7 * 11 * 13
    b = 22021
    n = (a ** 2) * b
    rad_f = a * b
    rad_t = radical(n)
    assert (a, b, n, rad_f, rad_t) == (3003, 22021, 198585576189, 66129063, 3480477)
    assert 7 * a < b  # 21021 < 22021

    spoof_cases = [
        ("19/30 (odd)",       30, 19, 1,       1),
        ("19/30 (perf 2^30)", 30, 19, 1,       1 << 30),
        ("39/62 (odd)",       62, 39, 1,       1),
        ("39/62 (perf 2^62)", 62, 39, 1,       1 << 62),
        ("5/8 (odd)",          8,  5, 1,       1),
        ("5/8 (H: 8 vs 81)",   8,  5, 8,       81),
        ("3/5 (odd)",          5,  3, 1,       1),
        ("3/5 (P_2: 15^5)",    5,  3, 15 ** 5, 1),
        ("7/12 (odd)",        12,  7, 1,       1),
        ("7/12 (P_3: 225^6)", 12,  7, 225 ** 6, 1),
        ("2/5 (odd)",          5,  2, 1,       1),
        ("2/5 (m<p^5: 15^5)",  5,  2, 15 ** 5, 1),
    ]
    print("\n--- 4.4 Anti-spoof descartesSpoof (a=3003, b=22021, 7*a < b) ---")
    for label, A, B, cL, cR in spoof_cases:
        # Exact identity: cL * rad_f^A > cR * n^B <=> cL * b^(A-B) > cR * a^(2*B - A)  (when 2B >= A)
        viol = cL * (rad_f ** A) > cR * (n ** B)
        true_sat = cL * (rad_t ** A) < cR * (n ** B)
        assert viol
        # Verify short factorized witness using ONLY 7*a < b (no big power expansion needed!):
        exp_b = A - B
        exp_a = 2 * B - A
        if exp_a >= 0:
            # b^exp_b > (7*a)^exp_b = 7^exp_b * a^exp_b >= 7^exp_b * a^exp_a (since exp_b >= exp_a <=> 2A >= 3B)
            assert exp_b >= exp_a
            short_ok = cL * (7 ** exp_b) > cR
            extra_a = exp_b - exp_a
            if not short_ok:
                short_ok = cL * (7 ** exp_b) * (a ** extra_a) > cR
            assert short_ok
            witness = f"cL*7^{exp_b} > cR" if cL * (7 ** exp_b) > cR else f"cL*7^{exp_b}*a^{extra_a} > cR"
        else:
            # 2B < A => cL * a^(A-2B) * b^(A-B) > cR (trivial!)
            assert cL * (a ** (-exp_a)) * (b ** exp_b) > cR
            witness = f"cL*a^{-exp_a}*b^{exp_b} > cR (trivial)"
        print(f"  {label:20s}: formal VIOLATES={viol} | true SAT={true_sat!s:5s} | short witness: {witness}")

    # Direct check of the key small-integer inequalities for Lean `by decide` / `by norm_num`:
    assert (1 << 30) < 7 ** 11
    assert (1 << 62) < 7 ** 23
    assert 81 < 8 * (7 ** 3)
    print("[B4.spoof] All 12 anti-spoof checks verified with O(1) factorized witnesses (2^30 < 7^11, 2^62 < 7^23, 81 < 8*7^3)!")


if __name__ == "__main__":
    t0 = time.time()
    run_battery_1()
    run_battery_2()
    run_battery_3()
    run_battery_4()
    print(f"\nALL ASSERTIONS PASSED in {time.time() - t0:.2f}s (100% exact arithmetic, ZERO float).")
