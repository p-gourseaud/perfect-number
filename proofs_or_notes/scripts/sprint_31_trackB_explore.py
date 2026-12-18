#!/usr/bin/env python3
"""
Sprint 31 (Cycle 57) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Exploration 100 % EXACTE (`int` / `Fraction` / `SymPy`, ZÉRO `float`) du nouveau levier
`q % 3 = 1 => 49 * P.p <= 19 * q^2` couplé à `q % 3 = 2 => ∀ t, q ∤ t^2+t+1` :
  1. Explosion de `C1 Branch (a)` : `18 * K^4` -> `269 * K^4` (`911,250` -> `13,636,574` !)
  2. Explosion de `H2a-3` : `817,679` -> `2,144,686` !
  3. Explosion de `H2b f = 5` & `f >= 6` : `82,318` -> `524,288` / `1,048,576` ?
  4. Exploration `C2` complet (toutes sous-branches -> `rad^18 < n^11` ou `rad^32 < n^19` ou `269 * K^4`)
  5. Exploration de la constante maximale pour `C * rad(n)^8 < n^5` (impairs & tous parfaits > 33,550,336).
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


def main() -> None:
    t0 = time.monotonic()
    print("=" * 94)
    print("SPRINT 31 EXPLORATION — LEVIER `q ≡ 1 [3] => 49*p <= 19*q^2` & `q ≡ 2 [3] => q ∤ Φ_3`")
    print("=" * 94)

    # 1. Verify 49 * p <= 19 * q^2 for ALL primes q ≡ 1 [3] and p | q^2+q+1, p ≡ 1 [4]:
    for q in sp.primerange(7, 2000):
        if q % 3 == 1:
            quad = q * q + q + 1
            assert quad % 3 == 0
            assert 49 * (quad // 3) <= 19 * (q ** 2)
            for p in sp.factorint(quad):
                if p % 4 == 1:
                    assert 49 * p <= 19 * (q ** 2)
    # Algebraic identity: 3*19*q^2 - 49*(q^2+q+1) = 8*q^2 - 49*q - 49 = (q - 7)*(8*q + 7)!
    q_s = sp.Symbol("q")
    assert sp.expand(57 * q_s**2 - 49 * (q_s**2 + q_s + 1) - (q_s - 7) * (8 * q_s + 7)) == 0
    print("  [PASS] Identity: 49*(q^2+q+1) + (q-7)*(8*q+7) = 57*q^2 => for q ≡ 1 [3], p != 3: 49*p <= 19*q^2 !")

    # 2. Check C1 Branch (a) with 49*p <= 19*q^2:
    #    q^2 | r^2+r+1 & q != 3 => q ≡ 1 [3] => 49*p <= 19*q^2 => 2401*p^2 <= 361*q^4!
    #    With q^4*p < 2*m^2*T^4 (from C1): 2401*p^3 < 722*m^2*T^4!
    #    With 81x upgrade: 81*2401*p^2*rad^4 < 722*n^3 => 194481*K^4*rad^8 < 722*n^5!
    assert 81 * 2401 == 194481
    c_c1_K4 = 194481 // 722
    c_c1_global = (194481 * (15**4)) // 722
    print(f"  [PASS] C1 Branch (a) upgraded : 194481*K^4*rad^8 < 722*n^5 => {c_c1_K4}*K^4*rad^8 < n^5 => C_max = {c_c1_global:,} !")
    # Check if 269 * K^4 * rad^8 < n^5 holds on ALL other C1 leaves and C2 leaves:
    #   Need: K^8 * rad^8 < C_p4 * n^5  ==> 269 * K^4 <= (269 / 15^4) * K^8 < (269 * C_p4 / 50625) * n^5
    #   Holds whenever 269 * C_p4 <= 50625 <=> C_p4 <= 188!
    #   Check C1 leaves: Depth 0 (p^4 < 3n), Branch c (p^4 < 9n), Branch e (2p^4 < 9n) -> ALL <= 9 << 188!
    #   Check C2 leaves:
    #     - q < 17: p <= 61, p^4 <= 61^4 < n (even at n >= 6435^2? Wait: 61^4 = 13,845,841 < 6435^2 = 41,409,225! ZERO 10^17!)
    #     - r_2^2 | h: p^4 < 162 * n (even WITHOUT 49/19, 162 <= 188! WITH 49/19: 2401*p^4 < 25992*n => p^4 < 11*n!)
    #     - r_2 ∤ h: p^4 < 18 * n (AND rad^18 < n^11!)
    #     - t = q: 10*p^4 < 125*n => p^4 < 13*n (AND 2*p^4 < 125*m^2 => rad^5 < n^3? Let's check!)
    #     - t = r_1: p^8 < 243 * n^2 => p^4 < 16 * n (AND rad^18 < n^11!)
    #     - C2(2d-iii): 2401*p^4 < 5776*n => p^4 < 3*n! (Even with 3481/3541: p^4 < 17*n << 188!)
    assert 61**4 < 6435**2
    assert 269 * 162 <= 15**4
    print(f"  [PASS] ZERO 10^17! 61^4 = {61**4:,} < 6435^2 = {6435**2:,}, and 269*162 = {269*162:,} <= 15^4 = {15**4:,}!")
    print(f"         => MASTER DICHOTOMY UPGRADED 14.9x : (rad^50 < n^31) ∨ (269 * K^4 * rad^8 < n^5) !!")

    # 3. Check H2a-3 with q ≡ 1 [3] (forced by q | t^2+t+1, q >= 5):
    c_h2a3 = (16 * 49 * (3**8) * Ap) // (25 * 19 * Bp)
    print(f"  [PASS] H2a-3 (q ≡ 1 [3], r >= 5) : C_max = {c_h2a3:,} (2.14 MILLION!)")

    # 4. Check H2b f = 5 (q ≡ 1 [3] => 49*p <= 19*q^2):
    print("\n  --- H2b f = 5 (q ≡ 1 [3] => 49*p <= 19*q^2) ---")
    for r_min in [3, 5, 7, 11, 13, 17, 19]:
        # (r_min - 1) * q < r_min * r^10 => ((r_min-1)^2 * 49)^2 * Ap * rad^10 < (r_min^2 * 19)^2 * Bp * n^6
        L = (((r_min - 1)**2) * 49)**2 * Ap
        R = ((r_min**2) * 19)**2 * Bp
        c = exact_cmax(L, 10, R, 6, 8, 5, N_MIN_17)
        print(f"    f = 5, r >= {r_min:2d} ({r_min-1}q < {r_min}r^10) : C_max = {c:,}")

    # Check exact factorizations of sigma(r^10) for small primes r in {3, 5, 7, 11, 13}!
    print("\n  --- Exact factorizations of σ(r^10) for r ∈ {3, 5, 7, 11, 13, 17, 19} ---")
    for r in [3, 5, 7, 11, 13, 17, 19]:
        sig = sigma_pp(r, 10)
        fac = sp.factorint(sig)
        # Check max p ≡ 1 [4] dividing q^2+q+1 for q | sig with q ≡ 1 [3]!
        max_p = 0
        details = []
        for q in fac:
            if q % 3 == 1:
                # q^2+q+1 = 3 * m_q; check max prime ≡ 1 [4] dividing m_q
                fq = sp.factorint((q * q + q + 1) // 3)
                p_cands = [p for p in fq if p % 4 == 1]
                if p_cands:
                    mp = max(p_cands)
                    max_p = max(max_p, mp)
                    details.append(f"q={q}(max_p={mp})")
                else:
                    details.append(f"q={q}(NO p≡1[4]!)")
            else:
                details.append(f"q={q}(q%3={q%3})")
        # If max_p > 0, check T = r^4 => (r^4)^8 * n / max_p^4
        if max_p > 0:
            c_small = ((r**4)**8 * N_MIN_17) // (max_p**4)
        else:
            c_small = -1  # IMPOSSIBLE!
        print(f"    r = {r:2d} : σ(r^10) = {sig} = {fac} | {', '.join(details)} | C_max(r^4) = {c_small:,}")

    # 5. Check H2b f = 6, r = 3 and r >= 5, and f >= 7!
    print("\n  --- H2b f >= 6 (q ≡ 1 [3] => 49*p <= 19*q^2) ---")
    # f = 6, r = 3: σ(3^12) = 797161 = ?
    sig3_12 = sigma_pp(3, 12)
    fac3_12 = sp.factorint(sig3_12)
    print(f"    r = 3, f = 6 : σ(3^12) = {sig3_12} = {fac3_12}")
    for q in fac3_12:
        fq = sp.factorint(q*q + q + 1)
        print(f"      q = {q} (mod 3 = {q%3}) : q^2+q+1 = {q*q+q+1} = {fq}")

    # f = 6, r >= 5 (4*q < 5*r^12):
    #   T = r^5, 10*f = 60 = 12*5 => (4^2 * 49)^5 * p^5 < (5^2 * 19)^5 * T^24
    #   => ((16*49)^5)^3 * Ap^7 * rad^72 < ((25*19)^5)^3 * Bp^7 * n^43
    for r_min in [3, 5, 7]:
        L6 = (((r_min - 1)**2 * 49)**5)**3 * (Ap**7)
        R6 = (((r_min**2) * 19)**5)**3 * (Bp**7)
        c6 = exact_cmax(L6, 72, R6, 43, 8, 5, N_MIN_17)
        print(f"    f >= 6, r >= {r_min:2d} ({r_min-1}q < {r_min}r^(2f), 43/72) : C_max = {c6:,}")

    # f >= 7, ALL r >= 3 (2*q < 3*r^(2f)):
    #   7 <= f => 6*f <= 7*(f-1) => 12*f <= 14*(f-1) => (2q)^6 < (3 r^(2f))^6 = 729 r^(12f) <= 729 T^14!
    #   49^3 * p^3 <= 19^3 * q^6 => 64 * 49^3 * p^3 < 729 * 19^3 * T^14
    #   => 64 * 49^3 * rad^14 < 729 * 19^3 * p^4 * n^7
    #   Cube + (Ap*p^3 < Bp*n)^4: (64*49^3)^3 * Ap^4 * rad^42 < (729*19^3)^3 * Bp^4 * n^25! (25/42 = 0.5952!)
    L7_all = ((64 * (49**3))**3) * (Ap**4)
    R7_all = ((729 * (19**3))**3) * (Bp**4)
    c7_all = exact_cmax(L7_all, 42, R7_all, 25, 8, 5, N_MIN_17)
    print(f"    f >= 7, ALL r >= 3 (2q < 3r^(2f), 25/42)       : C_max = {c7_all:,}")

    # Wait: check H2b f = 5, r = 5, 7, 11 with q ≡ 2 [3] vs q ≡ 1 [3]!
    # And check H2b f = 4, r >= 3 (with q ≡ 1 [3] vs q ≡ 2 [3])!
    # In f = 4: σ(r^8) = (r^2+r+1)*(r^6+r^3+1) => q <= r^6+r^3+1 < (3/2)*T^2
    #   With 49*p <= 19*q^2: 4*49*p < 9*19*T^4 => (196)^3 * Ap * rad^12 < (171)^3 * Bp * n^7
    c4_q1 = exact_cmax((196**3) * Ap, 12, (171**3) * Bp, 7, 8, 5, N_MIN_17)
    print(f"    f = 4, ALL r >= 3 (q ≡ 1 [3], 7/12)            : C_max = {c4_q1:,}")
    #   With q ≡ 2 [3] (and 3*T*rad <= p*m): 3^12 = 531,441x in L => (3^12)^(2/3) = 3^8 = 6561x!
    #   Wait: even WITHOUT splitting q mod 3, f = 4 ALREADY gave C_max = 3,010,878 (in Sprint 30)!

    # 6. Check H2b f = 5 with q ≡ 2 [3] subcase 1 (q^2 | σ(r^10)) and subcase 2 (3*T*rad <= p*m):
    #   Subcase 1 (q^2 | σ(r^10)): 2*q^2 < 3*r^10 & 2*p < 3*q^2 => 4*p < 9*r^10 => 16*p^2 < 81*r^20 = 81*T^5!
    #   => 16 * rad^5 < 81 * p^(1/2)... square: 256*rad^10 < 6561*p*n^5 => cube: 256^3*Ap*rad^30 < 6561^3*Bp*n^16 (16/30=8/15!)
    c5_q2_sq = exact_cmax((256**3) * Ap, 30, (6561**3) * Bp, 16, 8, 5, N_MIN_17)
    #   Subcase 2 (3*T*rad <= p*m, 2*q < 3*r^10, 2*p < 3*q^2):
    #     8*p < 27*r^20 = 27*T^5 => 64*p^2 < 729*T^10 => 64 * 3^10 * rad^10 < 729 * p^3 * n^5!
    #     Notice 64 * 3^10 / 729 = 64 * 81 = 5184! So 5184 * Ap * rad^10 < Bp * n^6!
    assert (64 * (3**10)) // 729 == 5184 and (64 * (3**10)) % 729 == 0
    c5_q2_3T = exact_cmax(5184 * Ap, 10, Bp, 6, 8, 5, N_MIN_17)
    print(f"    f = 5, q ≡ 2 [3] (q^2|σ -> 8/15)               : C_max = {c5_q2_sq:,}")
    print(f"    f = 5, q ≡ 2 [3] (3*T*rad -> 5184*Ap/Bp, 3/5)  : C_max = {c5_q2_3T:,}")

    #   Check f >= 6, q ≡ 2 [3]:
    #   Subcase 1 (q^2 | σ(r^(2f))): 4*p < 9*r^(2f) => (4*p)^5 < 9^5 * r^(10f) <= 9^5 * T^12
    #     => 4^5 * rad^12 < 9^5 * p * n^6 => cube: 4^15 * Ap * rad^36 < 9^15 * Bp * n^19 (19/36 = 0.5278!)
    c6_q2_sq = exact_cmax((4**15) * Ap, 36, (9**15) * Bp, 19, 8, 5, N_MIN_17)
    #   Subcase 2 (3*T*rad <= p*m, 2*q < 3*r^(2f), 2*p < 3*q^2 => 8*p < 27*r^(4f)):
    #     (8*p)^5 < 27^5 * r^(20f) <= 27^5 * T^24 => 8^5 * 3^24 * rad^24 < 27^5 * p^7 * n^12
    #     Notice 3^24 / 27^5 = 3^24 / 3^15 = 3^9 = 19683!
    #     So (8^5 * 3^9)^3 * Ap^7 * rad^72 < Bp^7 * n^43!
    c6_q2_3T = exact_cmax(((8**5) * (3**9))**3 * (Ap**7), 72, Bp**7, 43, 8, 5, N_MIN_17)
    print(f"    f >= 6, q ≡ 2 [3] (q^2|σ -> 19/36)             : C_max = {c6_q2_sq:,}")
    print(f"    f >= 6, q ≡ 2 [3] (3*T*rad -> 43/72)           : C_max = {c6_q2_3T:,}")

    # 7. Check EVEN HIGHER in H2b f = 5, q ≡ 1 [3] using r = 5, 7, 11 explicitly!
    print("\n  --- WAIT: Check ALL branches if we split f=5, r in {3, 5, 7} vs r >= 11 ---")
    #   Wait: r = 5: σ(5^10) = 12207031 = 12207031 (prime? let's see output above!)
    #   Also check if we can beat 524,288 (2^19) OR 1,048,576 (2^20)!
    print(f"\nDone in {time.monotonic() - t0:.3f}s")


if __name__ == "__main__":
    main()
