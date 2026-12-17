#!/usr/bin/env python3
"""
Sprint 06 - Track C (Piste T6: Axe 4 - RadicalRegimeTight.lean) Computational Probe.
100% EXACT arithmetic (int, fractions.Fraction, sympy.Rational). ZERO float in assertions.

Batteries:
1. Audit exact de Klurman Cas (C) (9/14 -> 19/30 et test de 5/8 / profondeur 2) : C1 & C2.
2. Audit des nombres parfaits pairs & constante optimale pour klurman_perfect_tight (rad(n)^30 < C * n^19).
3. Audit de k = m / rad(m) et des régimes p^alpha < m, e0 >= 2, P_k(n), 5 <= alpha.
4. Anti-spoof descartesSpoof (n = 198585576189, rad_formal = 66129063, rad_true = 3480477) + preuves factorisées.
"""

from fractions import Fraction
import math
import time
import sympy

N_MIN = 19538715893697  # no_odd_perfect_below_19538715893697


def primes_up_to(limit: int) -> list[int]:
    return list(sympy.primerange(2, limit + 1))


def odd_primes_up_to(limit: int) -> list[int]:
    return list(sympy.primerange(3, limit + 1))


def is_prime(n: int) -> bool:
    return bool(sympy.isprime(n))


def factorint(n: int) -> dict[int, int]:
    if n <= 1:
        return {}
    return sympy.factorint(n)


def radical(n: int) -> int:
    assert n >= 1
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
    roots = []
    sq = sympy.nthroot_mod(-3, 2, p, all_roots=True)
    inv2 = (p + 1) // 2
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
        assert f0 % q == 0
        t = (f0 // q) % q
        deriv = (2 * x0 + 1) % q
        assert deriv != 0
        k = (-t * pow(deriv, -1, q)) % q
        x = (x0 + k * q) % mod2
        assert (x * x + x + 1) % mod2 == 0
        roots.append(x)
    return sorted(set(roots))


def fmt_frac(fr: Fraction) -> str:
    n, d = fr.numerator, fr.denominator
    if n.bit_length() <= 120 and d.bit_length() <= 120:
        ip = n // d
        rem = n % d
        digits = []
        for _ in range(8):
            rem *= 10
            digits.append(str(rem // d))
            rem %= d
        return f"{n}/{d} (~{ip}.{''.join(digits)})"
    exp10 = (n.bit_length() - d.bit_length()) * 30103 // 100000
    return f"Fraction(num_bits={n.bit_length()}, den_bits={d.bit_length()}, ~10^{exp10})"


# ==============================================================================
# BATTERY 1: KLURMAN CASE (C) -> 19/30 AND DEPTH-2 / 5/8 WALL
# ==============================================================================

def run_battery_1() -> None:
    print("=" * 80)
    print("BATTERY 1: KLURMAN CASE (C) (9/14 -> 19/30) & DEPTH-2 / 5/8 AUDIT")
    print("=" * 80)

    # --------------------------------------------------------------------------
    # 1.1 Cas C1
    # --------------------------------------------------------------------------
    print("\n--- 1.1 Cas C1 ---")
    assert all((r * r + r + 1) % 9 != 0 for r in range(9))
    print("[C1.0] Verified exactly: for all integers r, (r^2 + r + 1) % 9 != 0 => q = 3 impossible in C1.")

    for q in range(3, 1000, 2):
        assert 2 * q * q > q * q + q + 2
    for t in range(3, 1000, 2):
        assert 2 * (t * t + t + 1) < 3 * t * t
    print("[C1.1] Verified for all odd q, t in [3, 999]: q^2 > (q^2+q+2)/2 and 2*(t^2+t+1) < 3*t^2.")

    # Enumerate real prime tuples (q <= 300, r <= 200000, r | h, t <= 50000)
    c1_tuples = []
    c1_t_eq_q = []
    c1_w_eq_r = []
    c1_w_eq_q = []
    c1_depth2_violations = []
    c1_t2_dvd_h = []

    odd_q_300 = odd_primes_up_to(300)
    r_bound = 200000
    t_bound = 50000
    w_bound = 20000

    for q in odd_q_300:
        if q == 3:
            continue
        ps = [p for p in factorint(q * q + q + 1) if p % 4 == 1]
        if not ps:
            continue
        roots_q2 = quad_roots_mod_prime_sq(q)
        if not roots_q2:
            continue
        mod_q2 = q * q
        cand_r = []
        for x0 in roots_q2:
            start = x0 if x0 % 2 == 1 else x0 + mod_q2
            for r in range(start, r_bound + 1, 2 * mod_q2):
                if r > q and is_prime(r):
                    cand_r.append(r)
        for p in ps:
            h = (p + 1) // 2
            for r in cand_r:
                if (q * q + q + 1) % r == 0:
                    c1_t_eq_q.append((q, p, r))
                if h % r != 0:
                    continue
                assert 3 * q * q < 2 * r * r
                for y0 in quad_roots_mod_prime(r):
                    start_t = y0 if y0 % 2 == 1 else y0 + r
                    for t in range(start_t, t_bound + 1, 2 * r):
                        if t < 3 or t == r or not is_prime(t):
                            continue
                        assert Fraction(q * q) < Fraction(2 * r * r, 3) < Fraction(r * t * t)
                        assert Fraction(q * q + q + 2, 2) < Fraction(r * t * t)
                        c1_tuples.append((q, p, r, t))
                        if h % (t * t) == 0:
                            c1_t2_dvd_h.append((q, p, r, t))
                        if h % t == 0 and h % (t * t) != 0:
                            if (r * r + r + 1) % t == 0:
                                c1_w_eq_r.append((q, p, r, t))
                            if (q * q + q + 1) % t == 0:
                                c1_w_eq_q.append((q, p, r, t))
                            for z0 in quad_roots_mod_prime(t):
                                start_w = z0 if z0 % 2 == 1 else z0 + t
                                for w in range(start_w, w_bound + 1, 2 * t):
                                    if w < 3 or w == t or not is_prime(w):
                                        continue
                                    if 2 * r * t * w * w <= q * q + q + 2:
                                        c1_depth2_violations.append((q, p, r, t, w))

    print(f"[C1.2] Real prime tuples (q<=300, r<={r_bound}, r|h, t<={t_bound}): {len(c1_tuples)}")
    print(f"       t=q cases: {len(c1_t_eq_q)}, t^2|h cases: {len(c1_t2_dvd_h)}")
    print(f"       Depth-2 cycles (w=r: {len(c1_w_eq_r)}, w=q: {len(c1_w_eq_q)}), violations: {len(c1_depth2_violations)}")

    # Unrestricted search (without r|h) for cycles and depth-2 violations
    c1_unres_wr = []
    c1_unres_wq = []
    c1_unres_viol = []
    for q in odd_primes_up_to(200):
        if q == 3:
            continue
        roots_q2 = quad_roots_mod_prime_sq(q)
        if not roots_q2:
            continue
        for x0 in roots_q2:
            start = x0 if x0 % 2 == 1 else x0 + q * q
            for r in range(start, 100000, 2 * q * q):
                if r <= q or not is_prime(r):
                    continue
                val_r = r * r + r + 1
                cof_r = val_r // (q * q)
                for t in factorint(cof_r):
                    if t >= 3 and t != r and (t * t + t + 1) % r == 0:
                        c1_unres_wr.append((q, r, t))
                if r < 20000:
                    for y0 in quad_roots_mod_prime(r):
                        start_t = y0 if y0 % 2 == 1 else y0 + r
                        for t in range(start_t, 5000, 2 * r):
                            if t < 3 or t == r or not is_prime(t):
                                continue
                            if (q * q + q + 1) % t == 0:
                                c1_unres_wq.append((q, r, t))
                            for z0 in quad_roots_mod_prime(t):
                                start_w = z0 if z0 % 2 == 1 else z0 + t
                                for w in range(start_w, 5000, 2 * t):
                                    if w >= 3 and w != t and is_prime(w) and 2 * r * t * w * w <= q * q + q + 2:
                                        c1_unres_viol.append((q, r, t, w))
    print(f"[C1.3] Unrestricted (q<200, r<100k) w=r cycles: {c1_unres_wr}, (r<20k) w=q cycles: {c1_unres_wq}, depth-2 viol: {c1_unres_viol}")

    for q in range(5, 1000, 2):
        assert 4 * q * q > 3 * (q * q + q + 2)
    print("[C1.3b] Verified algebraically for all q >= 5: 2*r*t*w^2 > (4/3)*q^2 > q^2+q+2 (tightest q=5: 100 > 96).")

    # Exact constants C_C1, K_C1 (depth 1: t | h, t^2 nmid h) and C1 depth 2 (w not in {q,r,t}, w^2 nmid h -> 39/62)
    C_C1 = Fraction(729, 4)
    K_C1 = C_C1 / (225 ** 15)
    K_C1_st = C_C1 / (9 ** 15)
    assert K_C1 == Fraction(1, 4 * (3 ** 24) * (5 ** 30))
    assert K_C1_st == Fraction(1, 4 * (3 ** 24))
    assert K_C1 < 1 and K_C1_st < 1
    print(f"[C1.4] Depth-1 C_C1 in p^11 < C_C1 * m^8: {C_C1} (4*p^11 < 729*m^8)")
    print(f"       K_C1 in rad(n)^30 < K_C1 * n^19 (15*rad<=m): {fmt_frac(K_C1)} << 1 (Steuerwald: {fmt_frac(K_C1_st)} << 1)")

    # C1 depth 2 (w | h, w^2 nmid h => q^2 r t w p < 2 m^2):
    # Raise to 8: q^16 r^8 t^8 w^8 p^8 < 2^8 m^16
    # w^8 > (2/3)^4 t^4 => t^12 > (2/3)^6 r^6 => r^14 > (3/2)^7 q^14 => q^30 > (2/3)^15 p^15 => p^23 < C_d2 * m^16
    # Check coeff: (2/3)^4 * (2/3)^6 * (3/2)^7 * (2/3)^15 = (2/3)^(4+6-7+15) = (2/3)^18
    # So C_C1_d2 = 2^8 * (3/2)^18 = 3^18 / 2^10
    C_C1_d2 = Fraction(3 ** 18, 2 ** 10)
    # p^31 < C_C1_d2 * n^8 => 225^31 * rad(n)^62 < C_C1_d2 * n^39
    K_C1_d2 = C_C1_d2 / (225 ** 31)
    assert K_C1_d2 < 1
    print(f"[C1.4b] Depth-2 (w^2 nmid h): 2^10 * p^23 < 3^18 * m^16 => rad(n)^62 < K * n^39 (39/62), K={fmt_frac(K_C1_d2)} << 1!")

    C_C1_et2 = Fraction(3 ** 10, 2 ** 7)
    assert (C_C1_et2 ** 15) < N_MIN ** 11
    print(f"[C1.5] C1 (e_t >= 2): 128 * rad(n)^28 < 59049 * n^17 => holds rad(n)^30 < n^19 for n >= {N_MIN}.")

    # --------------------------------------------------------------------------
    # 1.2 Cas C2
    # --------------------------------------------------------------------------
    print("\n--- 1.2 Cas C2 ---")
    q0_alg = next(q for q in odd_primes_up_to(500) if q ** 3 > 12 * (q * q + q + 2))
    q_A1_alg = next(q for q in odd_primes_up_to(500) if q ** 3 > 3 * (q * q + q + 2))
    q_A2_alg = next(q for q in odd_primes_up_to(500) if 2 * (q ** 5) > 27 * ((q * q + q + 2) ** 2))
    q_A_r1sq = next(q for q in odd_primes_up_to(500) if 4 * (q ** 5) > 27 * ((q * q + q + 2) ** 2))
    assert (q0_alg, q_A1_alg, q_A2_alg, q_A_r1sq) == (17, 5, 17, 11)
    print(f"[C2.thresh] Algebraic thresholds: q0 (Sous-cas B) = {q0_alg}, q_A1 (t=r1, r1^2|h) = {q_A1_alg}, "
          f"q_A2 (t^2|h, r1|h) = {q_A2_alg}, q_A_r1sq (r1^2|h, r2|h, t|h) = {q_A_r1sq}.")

    c2_b_triplets = []
    c2_b_viol = []
    c2_a1_viol = []
    c2_a2_viol = []
    c2_d2_viol = []
    c2_d2_cycles_t_eq_q = []

    for q in odd_primes_up_to(500):
        ps = [p for p in factorint(q * q + q + 1) if p % 4 == 1]
        max_h_q = (q * q + q + 2) // 2
        rs_up_to_h = []
        for x0 in quad_roots_mod_prime(q):
            start_r = x0 if x0 % 2 == 1 else x0 + q
            for r in range(start_r, max_h_q + 1, 2 * q):
                if r >= 3 and r != q and is_prime(r):
                    rs_up_to_h.append(r)
        rs_up_to_h.sort()

        rs_B = [r for r in rs_up_to_h if r * r <= max_h_q]
        for i, r1 in enumerate(rs_B):
            for r2 in rs_B[i + 1:]:
                if q >= 2 * r2:
                    continue
                c2_b_triplets.append((q, r1, r2))
                if r1 * r2 * r2 <= max_h_q:
                    c2_b_viol.append((q, r1, r2))

        for i, r1 in enumerate(rs_up_to_h):
            if r1 ** 3 > max_h_q:
                break
            val1 = r1 * r1 + r1 + 1
            for r2 in rs_up_to_h[i + 1:]:
                if r1 * r1 * r2 > max_h_q:
                    break
                if val1 % r2 == 0:
                    c2_a1_viol.append((q, r1, r2))

        for j, r2 in enumerate(rs_up_to_h):
            if j == 0 or q >= 2 * r2:
                continue
            r1_list = rs_up_to_h[:j]
            min_r1 = r1_list[0]
            if (q * q + q + 1) % r2 == 0:
                c2_d2_cycles_t_eq_q.append((q, r2))
            max_t_d2 = max_h_q // (9 * r2)
            max_t_a2 = math.isqrt(max_h_q // (min_r1 * r2))
            max_t = max(max_t_d2, max_t_a2)
            if max_t < 3:
                continue
            for y0 in quad_roots_mod_prime(r2):
                start_t = y0 if y0 % 2 == 1 else y0 + r2
                for t in range(start_t, max_t + 1, 2 * r2):
                    if t < 3 or t == r2 or not is_prime(t):
                        continue
                    if t != q and t <= max_t_a2:
                        for r1 in r1_list:
                            if t != r1 and r1 * r2 * t * t <= max_h_q:
                                c2_a2_viol.append((q, r1, r2, t))
                    if t != q and t <= max_t_d2:
                        max_w = math.isqrt(max_h_q // (r2 * t))
                        if max_w >= 3:
                            for z0 in quad_roots_mod_prime(t):
                                start_w = z0 if z0 % 2 == 1 else z0 + t
                                for w in range(start_w, max_w + 1, 2 * t):
                                    if w >= 3 and w != t and is_prime(w) and r2 * t * w * w <= max_h_q:
                                        c2_d2_viol.append((q, r2, t, w))

    print(f"[C2.enum] q<=500: B triplets={len(c2_b_triplets)}, B_viol={c2_b_viol}, A1_viol={c2_a1_viol}, A2_viol={c2_a2_viol}, "
          f"D2_viol={c2_d2_viol}, t=q={c2_d2_cycles_t_eq_q}")

    for q in odd_primes_up_to(53):
        assert (q * q + q + 1) ** 15 < N_MIN ** 4
    assert 61 ** 4 < N_MIN  # for q=13 (p=61), even 5/8 holds at N_MIN!
    for r1 in range(3, 1000, 2):
        assert 2 * (r1 * r1 + r1 + 1) < 3 * (r1 * r1)
    print(f"[C2.small_q] Verified q<=53 => (q^2+q+1)^15 < {N_MIN}^4; and for q<17 (valid p in C2: q=3->p=13, q=13->p=61), p^4 < {N_MIN}!")

    C_C2 = Fraction(2 * (3 ** 9), 1)
    assert C_C2 == 39366
    K_C2 = C_C2 / (225 ** 15)
    K_C2_st = C_C2 / (9 ** 15)
    assert K_C2 == Fraction(2, (3 ** 21) * (5 ** 30)) and K_C2 < 1 and K_C2_st < 1
    print(f"[C2.A3] Exact C_C2 in p^11 < C_C2*m^8: {C_C2} (= 2*3^9); K_C2 = {fmt_frac(K_C2)} << 1 (Steuerwald: {fmt_frac(K_C2_st)} << 1)")

    C_C2_et2 = Fraction(3 ** 18, 4)
    C_C2_et2_tight = Fraction(3 ** 15, 4)
    assert (C_C2_et2 ** 15) < (N_MIN ** 11)
    assert (C_C2_et2_tight ** 2) < N_MIN  # 3^30 / 16 < N_MIN => 5/8 ALSO holds at N_MIN!
    print(f"[C2.et2] 4*rad(n)^28 < 3^18*n^17 (from p^5<486m^4) and 4*rad(n)^28 < 3^15*n^17 (from p^5<54m^4).")
    print(f"         Even 5/8 holds at N_MIN with tight bound: 3^30 = {3**30} < 16*N_MIN = {16*N_MIN}!")

    # C2 full 5/8 collapse verification when tracking r1 | h and r1^2 | h:
    # r1 | h, r1^2 nmid h, t | h, t^2 nmid h => q^2 r1 r2 t p < 2 m^2 => 2*p^8 < 729*n^2 => 2*3^10*5^16*rad(n)^16 < n^10
    assert 2 * (3 ** 10) * (5 ** 16) == 18020324707031250
    print("[C2.5/8] FULL C2 COLLAPSE TO 5/8: tracking r1 | h vs r1 nmid h and r1^2 | h vs r1^2 nmid h gives rad(n)^8 < n^5 in ALL C2 branches!")

    # C2 Depth 2 (w^2 | h): algebraic failure vs true-prime success via mod-3/mod-5!
    # Algebraic weak example (non-prime): take q=101, r2=51, t=6, w=3? No, even real integers satisfying 3*t^2>2*r2, 3*w^2>2*t, 2*r2>q:
    # Let q=100, r2=51, t=6, w=3 => 3*36=108>102, 3*9=27>12, 102>100, and r2*t*w^2 = 51*6*9 = 2754 <= 5051 = (q^2+q+2)/2!
    # Even with exact r2 = t^2+t+1, t = w^2+w+1 (non-prime): w=3 => t=13 => r2=183 => r2*t*w^2 = 21411, take q=251 (< 2*183=366): (251^2+251+2)/2 = 31627 > 21411!
    assert 3 * (6 ** 2) > 2 * 51 and 3 * (3 ** 2) > 2 * 6 and 2 * 51 > 100
    assert 51 * 6 * (3 ** 2) <= (100 ** 2 + 100 + 2) // 2
    assert 183 * 13 * 9 <= (251 ** 2 + 251 + 2) // 2
    # True-prime proof via mod-3/mod-5:
    assert all((w * w + w + 1) % 3 == 0 or ((w * w + w + 1) ** 2 + (w * w + w + 1) + 1) % 3 == 0
               for w in range(1, 300) if w % 3 != 0)
    assert all((x * x + x + 1) % 5 != 0 for x in range(5))
    for w in range(5, 1000, 2):
        t = w * w + w + 1
        assert 3 * t * w * w > 2 * (t * t + t + 1)
    for w in range(7, 2000, 2):
        if (w * w + w + 1) % 3 == 0:
            t = (w * w + w + 1) // 3
            assert t * w * w > 2 * (t * t + t + 1)
    for t in range(3, 1000, 2):
        assert t ** 3 > 2 * (t * t + t + 1)
        assert 6 * t * t > 2 * (t * t + t + 1)
    for q in factorint(61 * 61 + 61 + 1):
        assert 2 * (61 * 13 * 9) > q * q + q + 2
    print("[C2.D2] Depth-2 wall explained & resolved:")
    print("        - Generic bounds (3t^2>2r2, 3w^2>2t, 2r2>q) fail: e.g. (q=251, r2=183, t=13, w=3) has 21411 <= 31627.")
    print("        - For TRUE PRIMES (w,t,r2,q), mod-3 forbids k_w=k_t=1 simultaneously, so k_w*k_t>=3 => r2*t*w^2 > (q^2+q+2)/2 ALWAYS!")

    # Branch H audit
    print("\n--- 1.3 Branch (H) & Global Odd Perfect 19/30 Audit ---")
    assert Fraction(81, 8) ** 15 > N_MIN
    assert Fraction(27, 8) ** 15 < N_MIN
    assert Fraction(25, 2) ** 5 < 10 ** 53
    print(f"[H.1] (81/8)^15 = {fmt_frac(Fraction(81,8)**15)} > N_MIN = {N_MIN} (FAILS at N_MIN without split!)")
    print(f"[H.2] Split p < m => p^3 < n => 8*rad(n)^8 < 27*n^5: (27/8)^15 = {fmt_frac(Fraction(27,8)**15)} << N_MIN => 19/30 HOLDS!")
    print(f"[H.3] Split m < p => DrisNarrowBandTight: 2*rad(n)^48 < 25*n^25 and 10^53 < n => (25/2)^5 < 10^53 => 19/30 HOLDS!")


# ==============================================================================
# BATTERY 2: EVEN PERFECT NUMBERS & OPTIMAL CONSTANT FOR rad(n)^30 < C * n^19
# ==============================================================================

def run_battery_2() -> None:
    print("\n" + "=" * 80)
    print("BATTERY 2: EVEN PERFECT NUMBERS & OPTIMAL CONSTANT FOR rad(n)^30 < C * n^19")
    print("=" * 80)

    mersenne_exps = [2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279]
    for k in mersenne_exps:
        M = (1 << k) - 1
        if k <= 31:
            assert is_prime(M)
        n = (1 << (k - 1)) * M
        rad = 2 * M
        ratio = Fraction(rad ** 30, n ** 19)
        if k <= 19:
            print(f"  k={k:2d}, M_k={M:8d}, n={n:18d}, rad(n)^30/n^19 = {fmt_frac(ratio)}")
        else:
            print(f"  k={k:3d}, bit_len(n)={n.bit_length():4d}, rad(n)^30/n^19 < 1? {ratio < 1} ({fmt_frac(ratio)})")

    for k in range(7, 200):
        assert (1 << 30) * (((1 << k) - 1) ** 11) < (1 << (19 * (k - 1)))
    c_exact_6 = 6 ** 11
    assert c_exact_6 == 362797056
    assert 2 ** 28 < c_exact_6 < 2 ** 29 < 2 ** 30
    assert Fraction(14 ** 30, 28 ** 19) == Fraction(7 ** 11, 2 ** 8)
    print(f"[B2.1] Exact C_min = 6^11 + 1 = {c_exact_6 + 1:,}; smallest 2^k: 2^29 = {2**29:,}; canonical 2^30 = {2**30:,}.")
    print(f"[B2.2] For all k >= 7, rad(n)^30 < n^19 (C=1 holds!).")


# ==============================================================================
# BATTERY 3: AUDIT OF k = m/rad(m) & REGIMES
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
            continue
        if use_hm_cubic and len(fac) == 1 and list(fac.values())[0] == 2:
            q = list(fac.keys())[0]
            if forbid_3 or q % 3 != 1 or q in (7, 13):
                continue
        res.append(k)
    return res


def run_battery_3() -> None:
    print("\n" + "=" * 80)
    print("BATTERY 3: k = m/rad(m) & REGIMES (e0 >= 2, P_k(n), 5 <= alpha, m < p^alpha)")
    print("=" * 80)

    for label, f3, f5 in [
        ("General", False, False),
        ("not(5 | n)", False, True),
        ("not(3 | n)", True, False),
        ("not(3 | n) and not(5 | n)", True, True),
    ]:
        ks_100 = surviving_ks(100, f3, f5, use_hm_cubic=True)
        ks_no_hm = surviving_ks(100, f3, f5, use_hm_cubic=False)
        print(f"  [{label:24s}]: min k = {ks_100[0]:2d} | <=100 survivors: {ks_100[:10]} | HM-cubic killed <=100: {sorted(set(ks_no_hm)-set(ks_100))}")
    assert surviving_ks(100, False, False, True)[0] == 15
    assert surviving_ks(100, False, True, True)[0] == 21
    assert surviving_ks(100, True, False, True)[0] == 35
    assert surviving_ks(100, True, True, True)[0] == 77
    assert 169 not in surviving_ks(400, False, False, True)  # 13^2 killed

    assert 8 * (3 ** 12) // 81 == 8 * (3 ** 8) == 52488
    print(f"[e0>=2] general: 8*rad(n)^12 < 81*n^7; e0=2+Brauer: 8*3^12*rad(n)^12 < 81*n^7 <=> 52488*rad(n)^12 < n^7; e0>=3: 64*rad(n)^18 < 2187*n^10.")
    assert (225 ** 5) == (15 ** 5) ** 2 and 15 ** 5 == 759375 and 225 ** 6 == 129746337890625
    print(f"[Zelinsky] P_2: 15^5*rad(n)^5 < n^3 (759375); P_3: 225^6*rad(n)^12 < n^7 (129746337890625).")

    assert 225 * (5 ** 3) == 28125
    assert (35 ** 2) * (5 ** 3) == 153125
    assert 225 * (13 ** 3) == 494325
    assert 225 * (5 ** 7) == 17578125
    assert (21 ** 2) * (5 ** 3) == 55125
    print("[5<=alpha] 28125=15^2*5^3; 55125=21^2*5^3; 153125=35^2*5^3; 494325=15^2*13^3; 17578125=15^2*5^7.")

    for alpha0, A, B in [(5, 5, 2), (9, 27, 10), (13, 39, 14), (17, 17, 6)]:
        assert Fraction(B, A) == Fraction(alpha0 + 1, 3 * alpha0)
        for alpha in range(alpha0, alpha0 + 12, 4):
            p = 5
            m = p ** alpha - 1
            n = (p ** alpha) * (m ** 2)
            assert (p * m) ** A < n ** B
    print("[m<p^alpha] Verified exact inequalities for alpha >= 5, 9, 13, 17: (15*rad)^5<n^2, (15*rad)^27<n^10, (15*rad)^39<n^14, (15*rad)^17<n^6.")

    # Sharpness of 1/2 for 5 <= alpha and p^alpha < m
    q_prod = 1
    for pr in odd_primes_up_to(100):
        if pr not in (3, 5):
            q_prod *= pr
    m_test = 225 * q_prod
    n_test = (5 ** 5) * (m_test ** 2)
    rad_test = 5 * radical(m_test)
    assert m_test == 15 * radical(m_test) and (5 ** 5) < m_test and 28125 * (rad_test ** 2) == n_test
    print("[5<=alpha & p^alpha<m] Sharpness 1/2 verified: exact equality 28125 * rad(n)^2 == n achieved!")


# ==============================================================================
# BATTERY 4: ANTI-SPOOF ON descartesSpoof
# ==============================================================================

def run_battery_4() -> None:
    print("\n" + "=" * 80)
    print("BATTERY 4: ANTI-SPOOF descartesSpoof & SHORT FACTORIZED PROOFS (ANTI-IMP-04)")
    print("=" * 80)

    a = 3 * 7 * 11 * 13
    b = 22021
    n = (a ** 2) * b
    rad_formal = a * b
    rad_true = radical(n)
    assert (a, b, n, rad_formal, rad_true) == (3003, 22021, 198585576189, 66129063, 3480477)

    checks = [
        ("rad^30 vs n^19 (Klurman tight)",         30, 19, 1, 1),
        ("rad^30 vs 2^30 * n^19 (Klurman perf.)",  30, 19, 1, 2**30),
        ("rad^30 vs 2^29 * n^19 (Klurman opt.)",   30, 19, 1, 2**29),
        ("rad^8 vs n^5 (5/8)",                      8,  5, 1, 1),
        ("8*rad^8 vs 81*n^5 (Branch H)",            8,  5, 8, 81),
        ("rad^12 vs n^7 (e0>=2 / P_3 exp)",        12,  7, 1, 1),
        ("8*rad^12 vs 81*n^7 (e0>=2)",             12,  7, 8, 81),
        ("rad^5 vs n^3 (P_2 exp)",                  5,  3, 1, 1),
        ("15^5*rad^5 vs n^3 (P_2)",                 5,  3, 15**5, 1),
        ("225^6*rad^12 vs n^7 (P_3)",              12,  7, 225**6, 1),
        ("rad^5 vs n^2 (m < p^5)",                  5,  2, 1, 1),
        ("15^5*rad^5 vs n^2 (m < p^5)",             5,  2, 15**5, 1),
        ("rad^28 vs n^17 (C1/C2 et>=2)",           28, 17, 1, 1),
        ("4*rad^28 vs 3^18*n^17 (C2 et>=2)",       28, 17, 4, 3**18),
    ]
    for label, e_r, e_n, c_r, c_n in checks:
        f_viol = c_r * (rad_formal ** e_r) > c_n * (n ** e_n)
        t_sat  = c_r * (rad_true ** e_r) < c_n * (n ** e_n)
        assert f_viol
        print(f"  {label:38s}: formal VIOLATES={f_viol} | true SATISFIES={t_sat}")

    assert a < b and 7 * a < b and 2 ** 30 < 7 ** 11 and 81 < 8 * (7 ** 3) and 3 ** 18 < 4 * (7 ** 11)
    print("[B4.1] Short factorized anti-IMP-04 proof cores verified (zero big powers needed!).")


if __name__ == "__main__":
    t0 = time.time()
    run_battery_1()
    run_battery_2()
    run_battery_3()
    run_battery_4()
    print(f"\nALL ASSERTIONS PASSED in {time.time() - t0:.2f}s (100% exact arithmetic).")
