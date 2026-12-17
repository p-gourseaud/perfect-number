#!/usr/bin/env python3
"""
Sprint 03 - Track C (T4: LockBTightBounds.lean) Computational Probe.
Exact integer / Fraction / SymPy verification of all 5 test suites in SPEC.md Section 3.
ZERO float arithmetic for final verdicts.
"""

import math
import time
from fractions import Fraction
import sympy


def squarefree_part_and_root_from_fac(fac: dict[int, int]) -> tuple[int, int]:
    """From exact prime factorization dict {p: e}, return (s, w) with n = s * w^2, s squarefree."""
    s = 1
    w = 1
    for p, e in fac.items():
        if e % 2 == 1:
            s *= p
        if e >= 2:
            w *= p ** (e // 2)
    return s, w


def merge_fac(f1: dict[int, int], f2: dict[int, int]) -> dict[int, int]:
    out = dict(f1)
    for p, e in f2.items():
        out[p] = out.get(p, 0) + e
    return out


def squarefree_part_and_root(n: int) -> tuple[int, int]:
    """Return exact (s, w) such that n = s * w^2 with s squarefree, s > 0, w > 0."""
    assert n > 0
    fac = sympy.factorint(n)
    s, w = squarefree_part_and_root_from_fac(fac)
    assert s * (w ** 2) == n
    return s, w


def sigma1_prime_pow(p: int, e: int) -> int:
    """Exact sigma_1(p^e) = sum_{i=0}^e p^i."""
    return (p ** (e + 1) - 1) // (p - 1)


def omega_distinct(n: int) -> int:
    """Number of distinct prime factors of n."""
    return len(sympy.factorint(n))


def radical(n: int) -> int:
    """Exact radical of n."""
    res = 1
    for p in sympy.factorint(n):
        res *= p
    return res


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def test_1_mod_24_congruences_and_bounds():
    print("=== TEST 1: Mod 24 congruences & bounds on s0, s1, s2, sA, sB, P.s, P.v ===")
    t0 = time.time()

    primes_10000 = [p for p in sympy.primerange(5, 10001) if p % 4 == 1]
    boundary_primes = [5, 13, 17, 41, 53, 97, 197, 313]
    for bp in boundary_primes:
        assert bp in primes_10000, f"Boundary prime {bp} missing"

    failures = []
    min_by_mod24 = {1: {}, 5: {}, 13: {}, 17: {}}
    boundary_records = {}
    count_cases = 0

    for r in [1, 3, 5]:
        p_limit = 10000 if r in (1, 3) else 200
        for p in primes_10000:
            if p > p_limit:
                continue
            count_cases += 1
            k = 3 * r
            Q = p ** r

            if Q % 24 != p % 24:
                failures.append(("Q%24!=p%24", p, r, Q % 24, p % 24))
            if p % 24 not in (1, 5, 13, 17):
                failures.append(("p%24 not in {1,5,13,17}", p, r, p % 24))

            F0 = (Q + 1) // 2
            F1 = Q ** 2 - Q + 1
            F2 = Q ** 2 + Q + 1
            Ar = sigma1_prime_pow(p, r - 1)
            A_val = sigma1_prime_pow(p, k - 1)
            B_val = (p ** k + 1) // 2
            assert A_val == Ar * F2
            assert B_val == F0 * F1
            assert math.gcd(A_val, B_val) == 1

            fac_F0 = sympy.factorint(F0)
            fac_F1 = sympy.factorint(F1)
            fac_F2 = sympy.factorint(F2)
            fac_Ar = sympy.factorint(Ar) if Ar > 1 else {}
            fac_A = merge_fac(fac_Ar, fac_F2)
            fac_B = merge_fac(fac_F0, fac_F1)

            s0, y0 = squarefree_part_and_root_from_fac(fac_F0)
            s1, z1 = squarefree_part_and_root_from_fac(fac_F1)
            s2, z2 = squarefree_part_and_root_from_fac(fac_F2)
            sA, x = squarefree_part_and_root_from_fac(fac_A)
            sB, y = squarefree_part_and_root_from_fac(fac_B)

            assert s0 * y0 ** 2 == F0
            assert s1 * z1 ** 2 == F1
            assert s2 * z2 ** 2 == F2
            assert sA * x ** 2 == A_val
            assert sB * y ** 2 == B_val

            Ps = sA * sB
            Pv = x * y

            if z1 % 3 == 0 or z2 % 3 == 0 or (z1 ** 2) % 24 != 1 or (z2 ** 2) % 24 != 1:
                failures.append(("z1/z2 mod 3 or sq mod 24", p, r, z1, z2))

            if not (219 <= s1 * s2 and 217 <= Ps):
                failures.append(("universal 219<=s1*s2 / 217<=Ps", p, r, s1, s2, Ps))

            m24 = p % 24
            if m24 == 1:
                if not (
                    s1 % 24 == 1
                    and s2 % 24 == 3
                    and s0 % 4 == 1
                    and 73 <= s1
                    and 3 <= s2
                    and 219 <= s1 * s2
                    and 73 <= sB
                    and 219 <= Ps
                ):
                    failures.append(("m24==1", p, r, s0, s1, s2, sA, sB, Ps))
            elif m24 == 5:
                if not (
                    s1 % 24 == 21
                    and s2 % 24 == 7
                    and s0 % 4 == 3
                    and 21 <= s1
                    and 7 <= s2
                    and 3 <= s0
                    and 651 <= s1 * s2
                    and 217 <= Ps
                ):
                    failures.append(("m24==5", p, r, s0, s1, s2, sA, sB, Ps))
            elif m24 == 13:
                if not (
                    s1 % 24 == 13
                    and s2 % 24 == 15
                    and s0 % 12 == 7
                    and 13 <= s1
                    and 39 <= s2
                    and 7 <= s0
                    and 1443 <= s1 * s2
                    and 481 <= Ps
                    and ((r % 3 != 0) <= (1443 <= Ps))
                ):
                    failures.append(("m24==13", p, r, s0, s1, s2, sA, sB, Ps))
                if r % 3 == 0 and Ps < 1443:
                    min_by_mod24[13].setdefault("r3_lt_1443", []).append((p, r, sA, sB, Ps))
            elif m24 == 17:
                if not (
                    s1 % 24 == 9
                    and s2 % 24 == 19
                    and 57 <= s1
                    and 19 <= s2
                    and 2451 <= s1 * s2
                    and 817 <= Ps
                ):
                    failures.append(("m24==17 core", p, r, s0, s1, s2, sA, sB, Ps))
                # SPECIFICALLY TEST SPEC.md line 127 claim: s0 % 12 == 1 !
                if s0 % 12 != 1:
                    failures.append(("SPEC_BUG m24==17 s0%12!=1", p, r, s0, y0, s0 % 12, s0 % 4))

            rec = min_by_mod24[m24]
            for name, val in [("s0", s0), ("s1", s1), ("s2", s2), ("s1*s2", s1 * s2), ("sA", sA), ("sB", sB), ("Ps", Ps)]:
                if name not in rec or val < rec[name][0]:
                    rec[name] = (val, p, r)

            if r == 1 and p in boundary_primes:
                boundary_records[p] = {
                    "p%24": m24,
                    "s0": s0,
                    "y0": y0,
                    "s1": s1,
                    "z1": z1,
                    "s2": s2,
                    "z2": z2,
                    "s1*s2": s1 * s2,
                    "sA": sA,
                    "sB": sB,
                    "Ps": Ps,
                }

    by_cat = {}
    for f in failures:
        by_cat.setdefault(f[0], []).append(f)

    print(f"Tested {count_cases} (p, r) pairs in {time.time() - t0:.2f}s.")
    print("Failure categories:", {k: len(v) for k, v in by_cat.items()})
    for cat, items in by_cat.items():
        print(f"  Category {cat}: first 5 examples = {items[:5]}")
    print("Minima by p % 24:", min_by_mod24)
    print("Boundary primes (r = 1):")
    for p in boundary_primes:
        print(f"  p={p}: {boundary_records[p]}")
    return by_cat, min_by_mod24, boundary_records


def test_2_mod_3_split():
    print("\n=== TEST 2: p % 3 == 1 vs p % 3 == 2 on s0, s1, sB, y, P.v ===")
    t0 = time.time()
    primes_5000 = [p for p in sympy.primerange(5, 5001) if p % 4 == 1]
    failures = []
    count = 0
    subbranch_counts = {"p3_1": 0, "p3_2_div": 0, "p3_2_ndiv": 0}

    for r in [1, 3, 5]:
        p_limit = 5000 if r in (1, 3) else 100
        for p in primes_5000:
            if p > p_limit:
                continue
            count += 1
            k = 3 * r
            Q = p ** r
            F0 = (Q + 1) // 2
            F1 = Q ** 2 - Q + 1
            F2 = Q ** 2 + Q + 1
            Ar = sigma1_prime_pow(p, r - 1)

            fac_F0 = sympy.factorint(F0)
            fac_F1 = sympy.factorint(F1)
            fac_F2 = sympy.factorint(F2)
            fac_Ar = sympy.factorint(Ar) if Ar > 1 else {}
            fac_A = merge_fac(fac_Ar, fac_F2)
            fac_B = merge_fac(fac_F0, fac_F1)

            s0, y0 = squarefree_part_and_root_from_fac(fac_F0)
            s1, z1 = squarefree_part_and_root_from_fac(fac_F1)
            sA, x = squarefree_part_and_root_from_fac(fac_A)
            sB, y = squarefree_part_and_root_from_fac(fac_B)
            Ps = sA * sB
            Pv = x * y

            if p % 3 == 1:
                subbranch_counts["p3_1"] += 1
                if not (math.gcd(s0, s1) == 1 and sB == s0 * s1 and y == y0 * z1):
                    failures.append(("p%3==1", p, r, s0, s1, sB, y, y0, z1))
                if p % 8 == 5:
                    if not (2 <= len(fac_B) and 3 <= len(fac_A) + len(fac_B)):
                        failures.append(("p%3==1 & p%8==5", p, r, sB, Ps))
            else:
                assert p % 3 == 2
                if not (y % 3 == 0 and Pv % 3 == 0 and 3 <= y and 3 <= Pv):
                    failures.append(("p%3==2 base", p, r, y, Pv))
                if s0 % 3 == 0:
                    subbranch_counts["p3_2_div"] += 1
                    if not (
                        sB % 3 != 0
                        and s0 * s1 == 9 * sB
                        and y == 3 * y0 * z1
                        and math.gcd(s0, s1) == 3
                    ):
                        failures.append(("p%3==2 & 3|s0", p, r, s0, s1, sB, y, y0, z1))
                else:
                    subbranch_counts["p3_2_ndiv"] += 1
                    if not (
                        y0 % 3 == 0
                        and sB % 3 == 0
                        and s0 * s1 == sB
                        and y == y0 * z1
                        and math.gcd(s0, s1) == 1
                        and Ps % 3 == 0
                    ):
                        failures.append(("p%3==2 & not 3|s0", p, r, s0, s1, sB, y, y0, z1, Ps))

    print(f"Tested {count} (p, r) pairs in {time.time() - t0:.2f}s. Subbranches={subbranch_counts}")
    print(f"Failures: {len(failures)} {failures[:5]}")
    return failures


def test_3_not_three_dvd_k():
    print("\n=== TEST 3: Branch not (3 | k) ===")
    t0 = time.time()
    primes_2000 = [p for p in sympy.primerange(5, 2001) if p % 4 == 1]
    failures = []
    count = 0
    saw_5_dvd_sA = None

    for k in [5, 7, 11, 13]:
        for p in primes_2000:
            count += 1
            A_val = sigma1_prime_pow(p, k - 1)
            B_val = (p ** k + 1) // 2
            fac_A = sympy.factorint(A_val)
            sA, x = squarefree_part_and_root_from_fac(fac_A)

            if sA % 3 == 0 or sA < 5:
                failures.append(("3|sA or sA<5", p, k, sA))
            if p % 8 == 1 and sA % 8 != k % 8:
                failures.append(("p%8==1 sA%8", p, k, sA % 8, k % 8))
            if p % 8 == 5 and sA % 8 != (3 * k - 2) % 8:
                failures.append(("p%8==5 sA%8", p, k, sA % 8, (3 * k - 2) % 8))
            if k % 5 != 0:
                pf = [q for q, e in fac_A.items() if e % 2 == 1]
                if sA < 7 or any(q < 7 for q in pf):
                    failures.append(("5 not dvd k", p, k, sA, pf))
            else:
                if p == 41 and k == 5 and sA % 5 == 0:
                    saw_5_dvd_sA = (p, k, sA, sympy.factorint(sA))
            if p % 3 == 2 and p % 9 != 8:
                # 3 | sB iff v_3(B_val) is odd (since A_val is coprime to B_val and 3 not dvd sA)
                if v_p(B_val, 3) % 2 != 1:
                    failures.append(("p%3==2 & p%9!=8", p, k, v_p(B_val, 3)))

    print(f"Tested {count} (p, k) pairs in {time.time() - t0:.2f}s.")
    print(f"Failures: {len(failures)} {failures[:5]}")
    print(f"k=5, p=41 witness for 5 | sA: {saw_5_dvd_sA}")
    return failures, saw_5_dvd_sA


def test_4_abc_exponents_and_constants():
    print("\n=== TEST 4: Exact ABC exponent inequalities, helper constants, K < 1, log 13 bug ===")

    ineqs = {
        "3^63 < 2^125": (3 ** 63 < 2 ** 125, 3 ** 63, 2 ** 125),
        "4^155 < 2^450": (4 ** 155 < 2 ** 450, 4 ** 155, 2 ** 450),
        "8^339 < 2^1275": (8 ** 339 < 2 ** 1275, 8 ** 339, 2 ** 1275),
        "3^21 < 101^5": (3 ** 21 < 101 ** 5, 3 ** 21, 101 ** 5),
        "3^126 < 2^250": (3 ** 126 < 2 ** 250, 3 ** 126, 2 ** 250),
    }
    for name, (ok, lhs, rhs) in ineqs.items():
        print(f"  {name}: {ok} (ratio={float(Fraction(lhs, rhs)):.6e})")
        assert ok

    assert 3 ** 25 < 2 ** 50
    for alpha in range(5, 100, 4):
        assert 25 * alpha <= 46 * alpha - 104
        assert 50 <= 23 * alpha - 52
    for alpha in range(9, 100, 4):
        assert 50 * alpha <= 69 * alpha - 156
        assert 4 ** 25 < 2 ** 75
    for alpha in range(17, 100, 4):
        assert 75 * alpha <= 92 * alpha - 208
        assert 8 ** 25 < 2 ** 100

    for k in range(3, 100, 2):
        alpha = 2 * k - 1
        assert 2 * alpha <= 14 * k - 32
    assert 6561 ** 2 == 3 ** 16
    for k in range(5, 100, 2):
        alpha = 2 * k - 1
        assert 5 * alpha <= 19 * k - 42
        assert 4 * alpha <= 23 * k - 75
    for k in range(9, 100, 2):
        alpha = 2 * k - 1
        assert 6 * alpha <= 23 * k - 75
    for r in range(3, 100, 2):
        alpha = 6 * r - 1
        assert alpha <= 23 * r - 50

    print("  All exact exponent monotonicities (including 0 < K < 1 without max) verified!")

    # Check SPEC.md lines 211 & 246 Real.log 13 bug!
    p_ex, alpha_ex = 5, 5
    sA_ex, _ = squarefree_part_and_root(sigma1_prime_pow(p_ex, 2))
    sB_ex, _ = squarefree_part_and_root((p_ex ** 3 + 1) // 2)
    s_ex = sA_ex * sB_ex
    assert s_ex == 217
    lhs_log13 = (2 ** 25) * (13 ** (23 * alpha_ex - 52))
    rhs_K1 = s_ex ** 25
    lhs_log5 = (2 ** 25) * (5 ** (23 * alpha_ex - 52))
    print(f"  Check SPEC_BUG log 13 at (p=5, alpha=5, s=217, K=1):")
    print(f"    2^25 * 13^63 < 217^25 ? {lhs_log13 < rhs_K1} (LHS={lhs_log13:.3e}, RHS={rhs_K1:.3e})")
    print(f"    2^25 *  5^63 < 217^25 ? {lhs_log5 < rhs_K1} (LHS={lhs_log5:.3e}, RHS={rhs_K1:.3e})")

    for r_test in [3, 5, 7, 9]:
        s0_t, _ = squarefree_part_and_root((5 ** r_test + 1) // 2)
        ok13 = 13 ** (23 * r_test - 50) < (3 ** 25) * (s0_t ** 25)
        ok5 = 5 ** (23 * r_test - 50) < (3 ** 25) * (s0_t ** 25)
        print(f"    p=5, r={r_test}, s0={s0_t}: 13^(23r-50) < 3^25*s0^25 ? {ok13}; 5^(23r-50) < 3^25*s0^25 ? {ok5}")

    # Empirical ABC test (K === 1) on (p, alpha), 5 <= p <= 200, alpha in {5, 9, 13, 17, 29}
    primes_200 = [p for p in sympy.primerange(5, 201) if p % 4 == 1]
    emp_failures = []
    max_rat = None

    for p in primes_200:
        for alpha in [5, 9, 13, 17, 29]:
            k = (alpha + 1) // 2
            fac_A = sympy.factorint(sigma1_prime_pow(p, k - 1))
            fac_B = sympy.factorint((p ** k + 1) // 2)
            sA, x = squarefree_part_and_root_from_fac(fac_A)
            sB, y = squarefree_part_and_root_from_fac(fac_B)
            s = sA * sB
            v = x * y

            lhs = (2 ** 25) * (p ** (23 * alpha - 52))
            rhs = s ** 25
            if not (lhs < rhs):
                emp_failures.append(("euler_1_24", p, alpha))
            rat = Fraction(lhs, rhs)
            if max_rat is None or rat > max_rat[0]:
                max_rat = (rat, p, alpha)

            if not (3 * (p ** alpha) < s ** 2):
                emp_failures.append(("3*p^a < s^2", p, alpha))
            if not (p ** 2 < s):
                emp_failures.append(("p^2 < s", p, alpha))
            if not (6 * (v ** 2) < s):
                emp_failures.append(("6*v^2 < s", p, alpha))
            if alpha >= 9 and not (4 * ((p ** alpha) ** 2) < s ** 3):
                emp_failures.append(("4*p^2a < s^3", p, alpha))
            if alpha >= 17 and not (8 * ((p ** alpha) ** 3) < s ** 4):
                emp_failures.append(("8*p^3a < s^4", p, alpha))
            if not (p ** alpha < 6561 * (sB ** 8)):
                emp_failures.append(("sB 6561", p, alpha))
            if alpha >= 9 and not (p ** alpha < 101 * (sB ** 5)):
                emp_failures.append(("sB 101", p, alpha))
            if alpha >= 9 and not (p ** alpha < sA ** 7):
                emp_failures.append(("sA^7", p, alpha))
            if alpha >= 17 and not (p ** alpha < sA ** 5):
                emp_failures.append(("sA^5", p, alpha))
            if alpha >= 17 and k % 3 == 0:
                r = k // 3
                s0, _ = squarefree_part_and_root((p ** r + 1) // 2)
                if not (p ** alpha < (3 ** 25) * (s0 ** 25)):
                    emp_failures.append(("s0^25", p, alpha))

    print(f"  Empirical K=1 ABC checks on (5<=p<=200, alpha in {{5,9,13,17,29}}): failures={emp_failures}")
    print(f"  Max ratio (2^25*p^(23a-52))/s^25: {float(max_rat[0]):.6e} at (p={max_rat[1]}, alpha={max_rat[2]})")
    return emp_failures


def test_5_descartes_spoof_and_p3():
    print("\n=== TEST 5: Anti-spoof filter (descartesSpoof & p=3) ===")
    p_d, alpha_d = 22021, 1
    m_d = 3 * 7 * 11 * 13
    n_d = p_d * (m_d ** 2)
    assert n_d == 198585576189
    rad_m_d = radical(m_d)
    assert rad_m_d == m_d
    # In SpoofFactorization, sigma(m^2) = p_d^alpha_d * s_d * u_d^2 and sigma(p_d^alpha_d) = 2 * s_d * v_d^2
    sig_m2 = sigma1_prime_pow(3, 2) * sigma1_prime_pow(7, 2) * sigma1_prime_pow(11, 2) * sigma1_prime_pow(13, 2)
    assert sig_m2 % p_d == 0
    s_d, u_d = squarefree_part_and_root(sig_m2 // p_d)
    s_d2, v_d = squarefree_part_and_root((p_d + 1) // 2)
    assert s_d == s_d2 == 91
    assert u_d == 3 and v_d == 11
    d_d = s_d * (u_d ** 2)
    assert d_d == 819
    print(f"  descartesSpoof: n={n_d}, p={p_d}, alpha={alpha_d}, m={m_d}, rad(m)={rad_m_d}")
    print(f"    15 * rad(m) <= m ? {15 * rad_m_d <= m_d} (15*rad(m)={15*rad_m_d}, m={m_d})")
    print(f"    5 <= alpha ? {5 <= alpha_d}")
    print(f"    s_d = {s_d}, u_d = {u_d}, v_d = {v_d}, d_d = {d_d}; 217 <= s_d ? {217 <= s_d}")
    assert not (15 * rad_m_d <= m_d)
    assert not (5 <= alpha_d)
    assert not (217 <= s_d)
    assert 3 % 4 != 1
    print("  Anti-spoof & p=3 checks PASSED.")


if __name__ == "__main__":
    test_1_mod_24_congruences_and_bounds()
    test_2_mod_3_split()
    test_3_not_three_dvd_k()
    test_4_abc_exponents_and_constants()
    test_5_descartes_spoof_and_p3()
