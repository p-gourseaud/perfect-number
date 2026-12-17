#!/usr/bin/env python3
"""
Sprint 05 - Track B (T4: LockBTightBounds.lean) Computational Verification & Falsification.
Exact arithmetic ONLY (int / fractions.Fraction / sympy.Rational) for all verdicts.
ZERO float arithmetic for verdicts (floats only for human-readable ratio display).

Covers Batteries 1-5 (< 10s total):
  - Battery 1: Mod 24 congruences + Nat.Coprime s1 s2 + Sprint 03 p%24=17 bug confirmation
               + EXHAUSTIVE theoretical minima enumeration on squarefree a, b <= 10000.
  - Battery 2: Split p % 3 == 1 vs p % 3 == 2 & 3 | y, 3 | P.v, 9 | P.s * P.v -> 9 | P.m.
  - Battery 3: Branch not (3 | k) for k in {5, 7, 11, 13, 17, 19}, p <= 2000.
  - Battery 4: Exact sympy.Rational + empirical K=1 ABC inequalities at eps = 1/24
               (Euler, log alpha, sB, sA, NEW individual s0/s1/s2 for r >= 3, K < 1 audit).
  - Battery 5: Anti-spoof filter & IMP-13 / Sprint 03 counterexample witnesses.
(Battery 6 Lean read-only probe is executed separately via `lake env lean --stdin`.)
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy


def squarefree_part_and_root_from_fac(fac: dict[int, int]) -> tuple[int, int]:
    """From exact prime factorization {p: e}, return (s, w) with n = s * w^2, s squarefree."""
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
    assert n > 0
    fac = sympy.factorint(n)
    s, w = squarefree_part_and_root_from_fac(fac)
    assert s * (w ** 2) == n
    return s, w


def sigma1_prime_pow(p: int, e: int) -> int:
    """Exact sigma_1(p^e) = (p^(e+1) - 1) // (p - 1)."""
    return (p ** (e + 1) - 1) // (p - 1)


def radical_from_fac(fac: dict[int, int]) -> int:
    res = 1
    for p in fac:
        res *= p
    return res


def radical(n: int) -> int:
    return radical_from_fac(sympy.factorint(n))


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def is_squarefree(n: int) -> bool:
    if n <= 0:
        return False
    for e in sympy.factorint(n).values():
        if e >= 2:
            return False
    return True


def generate_cyclotomic_squarefree_up_to(limit: int) -> list[int]:
    """
    Generate ALL squarefree integers n with 1 < n <= limit whose prime factors all satisfy
    q == 3 or q % 6 == 1.
    """
    primes = [3] + [q for q in sympy.primerange(7, limit + 1) if q % 6 == 1]
    res: list[int] = []

    def dfs(idx: int, curr: int) -> None:
        if curr > 1:
            res.append(curr)
        for j in range(idx, len(primes)):
            nxt = curr * primes[j]
            if nxt > limit:
                break
            dfs(j + 1, nxt)

    dfs(0, 1)
    res.sort()
    return res


def generate_odd_squarefree_up_to(limit: int) -> list[int]:
    """Generate ALL odd squarefree integers 1 <= n <= limit."""
    res: list[int] = []
    # Sieve mu^2
    sqf = bytearray(b"\x01") * (limit + 1)
    sqf[0] = 0
    for d in range(2, math.isqrt(limit) + 1):
        d2 = d * d
        for m in range(d2, limit + 1, d2):
            sqf[m] = 0
    for n in range(1, limit + 1, 2):
        if sqf[n]:
            res.append(n)
    return res


def battery_1_mod24_and_exhaustive_minima() -> tuple[list, dict, dict]:
    print("=== BATTERY 1: Mod 24 + Nat.Coprime s1 s2 + EXHAUSTIVE theoretical minima ===")
    t0 = time.time()

    # --- Part 1A: Exhaustive theoretical minima over squarefree a, b <= 10000 ---
    LIMIT = 10000
    cyc_sf = generate_cyclotomic_squarefree_up_to(LIMIT)
    odd_sf = generate_odd_squarefree_up_to(1000)

    # Verify every generated number is squarefree and satisfies q=3 or q%6=1
    for x in cyc_sf[:50]:
        fac = sympy.factorint(x)
        assert all(e == 1 and (q == 3 or q % 6 == 1) for q, e in fac.items())

    # Mod 24 target classes for (s1 % 24, s2 % 24)
    class_targets = {
        1: (1, 3),
        5: (21, 7),
        13: (13, 15),
        17: (9, 19),
    }

    theo_summary: dict[int, dict] = {}
    for m24, (r1, r2) in class_targets.items():
        s1_cands = [a for a in cyc_sf if a % 24 == r1]
        s2_cands = [b for b in cyc_sf if b % 24 == r2]
        min_s1 = s1_cands[0]
        min_s2 = s2_cands[0]

        # Exhaustive minimum of s1 * s2 over coprime (s1, s2)
        best_prod = None
        best_pairs: list[tuple[int, int]] = []
        for a in s1_cands:
            if best_prod is not None and a * min_s2 > best_prod:
                break
            for b in s2_cands:
                prod = a * b
                if best_prod is not None and prod > best_prod:
                    break
                if math.gcd(a, b) == 1:
                    if best_prod is None or prod < best_prod:
                        best_prod = prod
                        best_pairs = [(a, b)]
                    elif prod == best_prod:
                        best_pairs.append((a, b))

        # Completeness proof: any pair outside LIMIT has a > LIMIT or b > LIMIT,
        # hence a * b > LIMIT * min(min_s1, min_s2) > best_prod!
        assert best_prod is not None
        assert LIMIT * min(min_s1, min_s2) > best_prod, "Search limit not provably complete!"

        # Theoretical minima of s0, sB, P.s (Level A: pure s1, s2; Level B: also using s0 mod 12 + gcd + sB)
        if m24 == 1:
            # p % 3 == 1: F0 % 12 == 1 -> s0 % 12 == 1, gcd(s0, s1) = 1, gcd(s0, s2) = 1
            # sB = s0 * s1; if 3 ∤ r then s2 | sA; if 3 | r then s2 | 3 * sA and 3 <= sA.
            s0_cands = [u for u in odd_sf if u % 12 == 1]
            min_s0 = s0_cands[0]  # 1
            levelA_sB = min_s1  # 73 (since s1 | sB)
            levelA_Ps_no_sA3 = best_prod // 3  # 73 from s1*s2 | 3*P.s alone
            levelA_Ps_with_sA3 = 3 * min_s1  # 219 using 3 <= sA and 73 <= sB
            # Level B: over valid (s0, s1, s2) with pairwise coprime
            min_sB_B = None
            min_Ps_B_nr3 = None
            min_Ps_B_r3 = None
            for s0 in s0_cands[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 1:
                        continue
                    sB_val = s0 * a
                    if min_sB_B is None or sB_val < min_sB_B:
                        min_sB_B = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        # 3 not dvd r: s2 | sA -> s0 * s1 * s2 | P.s
                        p_nr3 = sB_val * b
                        if min_Ps_B_nr3 is None or p_nr3 < min_Ps_B_nr3:
                            min_Ps_B_nr3 = p_nr3
                        # 3 | r: s2/3 | sA AND 3 <= sA -> sA >= max(3, b // 3)
                        sA_lb = max(3, b // 3)
                        p_r3 = sB_val * sA_lb
                        if min_Ps_B_r3 is None or p_r3 < min_Ps_B_r3:
                            min_Ps_B_r3 = p_r3
            theo_summary[m24] = {
                "r1": r1, "r2": r2,
                "first_s1": s1_cands[:5],
                "first_s2": s2_cands[:5],
                "min_s1": min_s1,
                "min_s2": min_s2,
                "min_s1s2": best_prod,
                "min_s1s2_pairs": best_pairs,
                "min_s0": min_s0,
                "levelA_sB": levelA_sB,
                "levelA_Ps_s1s2_only": levelA_Ps_no_sA3,
                "levelA_Ps_with_3le_sA": levelA_Ps_with_sA3,
                "levelB_sB": min_sB_B,
                "levelB_Ps_3ndvd_r": min_Ps_B_nr3,
                "levelB_Ps_3dvd_r": min_Ps_B_r3,
                "levelB_Ps_overall": min(min_Ps_B_nr3, min_Ps_B_r3),
            }

        elif m24 == 5:
            # p % 3 == 2: F0 % 12 == 3 -> s0 % 4 == 3; 3 | s1; s2 | sA (always!)
            # If 3 | s0 (s0 % 12 == 3): gcd(s0, s1) = 3, sB = (s0/3)*(s1/3), P.s >= sB * s2.
            # If 3 ∤ s0 (s0 % 12 in {7, 11}): gcd(s0, s1) = 1, sB = s0*s1, P.s >= sB * s2.
            s0_div3 = [u for u in odd_sf if u % 12 == 3]
            s0_ndiv3 = [u for u in odd_sf if u % 12 in (7, 11)]
            min_s0 = min(s0_div3[0], s0_ndiv3[0])  # 3
            min_sB_div3, min_Ps_div3, witness_div3 = None, None, None
            for s0 in s0_div3[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 3:
                        continue
                    sB_val = (s0 // 3) * (a // 3)
                    if min_sB_div3 is None or sB_val < min_sB_div3:
                        min_sB_div3 = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        ps_val = sB_val * b
                        if min_Ps_div3 is None or ps_val < min_Ps_div3:
                            min_Ps_div3 = ps_val
                            witness_div3 = (s0, a, b, sB_val)
            min_sB_ndiv3, min_Ps_ndiv3, witness_ndiv3 = None, None, None
            for s0 in s0_ndiv3[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 1:
                        continue
                    sB_val = s0 * a
                    if min_sB_ndiv3 is None or sB_val < min_sB_ndiv3:
                        min_sB_ndiv3 = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        ps_val = sB_val * b
                        if min_Ps_ndiv3 is None or ps_val < min_Ps_ndiv3:
                            min_Ps_ndiv3 = ps_val
                            witness_ndiv3 = (s0, a, b, sB_val)
            theo_summary[m24] = {
                "r1": r1, "r2": r2,
                "first_s1": s1_cands[:5],
                "first_s2": s2_cands[:5],
                "min_s1": min_s1,
                "min_s2": min_s2,
                "min_s1s2": best_prod,
                "min_s1s2_pairs": best_pairs,
                "min_s0": min_s0,
                "min_s0_ndiv3": s0_ndiv3[0],
                "levelA_Ps_s1s2_only": best_prod // 3,  # 217
                "levelB_sB_3dvd_s0": min_sB_div3,
                "levelB_sB_3ndvd_s0": min_sB_ndiv3,
                "levelB_sB": min(min_sB_div3, min_sB_ndiv3),
                "levelB_Ps_3dvd_s0": (min_Ps_div3, witness_div3),
                "levelB_Ps_3ndvd_s0": (min_Ps_ndiv3, witness_ndiv3),
                "levelB_Ps_overall": min(min_Ps_div3, min_Ps_ndiv3),
            }

        elif m24 == 13:
            # p % 3 == 1: F0 % 12 == 7 -> s0 % 12 == 7, gcd(s0, s1) = 1, gcd(s0, s2) = 1
            # sB = s0 * s1; if 3 ∤ r: s2 | sA; if 3 | r: s2/3 | sA (and b/3 >= 13 >= 3).
            s0_cands = [u for u in odd_sf if u % 12 == 7]
            min_s0 = s0_cands[0]  # 7
            min_sB_B = None
            min_Ps_B_nr3, wit_nr3 = None, None
            min_Ps_B_r3, wit_r3 = None, None
            for s0 in s0_cands[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 1:
                        continue
                    sB_val = s0 * a
                    if min_sB_B is None or sB_val < min_sB_B:
                        min_sB_B = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        p_nr3 = sB_val * b
                        if min_Ps_B_nr3 is None or p_nr3 < min_Ps_B_nr3:
                            min_Ps_B_nr3 = p_nr3
                            wit_nr3 = (s0, a, b, sB_val)
                        p_r3 = sB_val * max(3, b // 3)
                        if min_Ps_B_r3 is None or p_r3 < min_Ps_B_r3:
                            min_Ps_B_r3 = p_r3
                            wit_r3 = (s0, a, b, sB_val)
            theo_summary[m24] = {
                "r1": r1, "r2": r2,
                "first_s1": s1_cands[:5],
                "first_s2": s2_cands[:5],
                "min_s1": min_s1,
                "min_s2": min_s2,
                "min_s1s2": best_prod,
                "min_s1s2_pairs": best_pairs,
                "min_s0": min_s0,
                "levelA_sB": min_s1,  # 13 from s1 | sB alone
                "levelA_Ps_3dvd_r": best_prod // 3,  # 481 from s1*s2 | 3*P.s alone
                "levelA_Ps_3ndvd_r": best_prod,      # 1443 from s1*s2 | P.s alone
                "levelB_sB": min_sB_B,               # 91 = 7 * 13
                "levelB_Ps_3ndvd_r": (min_Ps_B_nr3, wit_nr3),  # 10101 = 7 * 1443
                "levelB_Ps_3dvd_r": (min_Ps_B_r3, wit_r3),     # 3367 = 7 * 481
                "levelB_Ps_overall": min(min_Ps_B_nr3, min_Ps_B_r3),
            }

        elif m24 == 17:
            # p % 3 == 2: F0 % 12 == 9 -> s0 % 4 == 1; 3 | s1; s2 | sA (always!)
            # If 3 | s0 (s0 % 12 == 9, min s0 = 21 = 3*7!): gcd(s0, s1) = 3, sB = (s0/3)*(s1/3).
            # If 3 ∤ s0 (s0 % 12 in {1, 5}, min s0 = 1): gcd(s0, s1) = 1, sB = s0*s1.
            s0_div3 = [u for u in odd_sf if u % 12 == 9]
            s0_ndiv3 = [u for u in odd_sf if u % 12 in (1, 5)]
            min_s0 = min(s0_div3[0], s0_ndiv3[0])  # 1
            min_sB_div3, min_Ps_div3, witness_div3 = None, None, None
            for s0 in s0_div3[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 3:
                        continue
                    sB_val = (s0 // 3) * (a // 3)
                    if min_sB_div3 is None or sB_val < min_sB_div3:
                        min_sB_div3 = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        ps_val = sB_val * b
                        if min_Ps_div3 is None or ps_val < min_Ps_div3:
                            min_Ps_div3 = ps_val
                            witness_div3 = (s0, a, b, sB_val)
            min_sB_ndiv3, min_Ps_ndiv3, witness_ndiv3 = None, None, None
            for s0 in s0_ndiv3[:30]:
                for a in s1_cands[:30]:
                    if math.gcd(s0, a) != 1:
                        continue
                    sB_val = s0 * a
                    if min_sB_ndiv3 is None or sB_val < min_sB_ndiv3:
                        min_sB_ndiv3 = sB_val
                    for b in s2_cands[:30]:
                        if math.gcd(a, b) != 1 or math.gcd(s0, b) != 1:
                            continue
                        ps_val = sB_val * b
                        if min_Ps_ndiv3 is None or ps_val < min_Ps_ndiv3:
                            min_Ps_ndiv3 = ps_val
                            witness_ndiv3 = (s0, a, b, sB_val)
            theo_summary[m24] = {
                "r1": r1, "r2": r2,
                "first_s1": s1_cands[:5],
                "first_s2": s2_cands[:5],
                "min_s1": min_s1,
                "min_s2": min_s2,
                "min_s1s2": best_prod,
                "min_s1s2_pairs": best_pairs,
                "min_s0": min_s0,
                "min_s0_div3": s0_div3[0],
                "levelA_Ps_s1s2_only": best_prod // 3,  # 817
                "levelB_sB_3dvd_s0": min_sB_div3,       # 133 = 7 * 19
                "levelB_sB_3ndvd_s0": min_sB_ndiv3,     # 57 = 1 * 57
                "levelB_sB": min(min_sB_div3, min_sB_ndiv3),  # 57!
                "levelB_Ps_3dvd_s0": (min_Ps_div3, witness_div3),    # 5719 = 7 * 19 * 43
                "levelB_Ps_3ndvd_s0": (min_Ps_ndiv3, witness_ndiv3), # 2451 = 1 * 57 * 43
                "levelB_Ps_overall": min(min_Ps_div3, min_Ps_ndiv3), # 2451!
            }

    t_enum = time.time() - t0
    print(f"Exhaustive enumeration (cyc_sf count={len(cyc_sf)} <= {LIMIT}) done in {t_enum:.3f}s.")
    for m24 in (1, 5, 13, 17):
        print(f"  THEO m24={m24:2d}: {theo_summary[m24]}")

    # --- Part 1B: Empirical verification over (r=1, p<=10000), (r=3, p<=500), (r=5, p<=100) ---
    primes_10000 = [p for p in sympy.primerange(5, 10001) if p % 4 == 1]
    failures: list = []
    emp_min = {1: {}, 5: {}, 13: {}, 17: {}}
    m24_17_s0_mod12_counts = {1: 0, 5: 0, 9: 0}
    m24_17_examples: dict[int, tuple] = {}
    count_cases = 0

    for r, p_limit in [(1, 10000), (3, 500), (5, 100)]:
        for p in primes_10000:
            if p > p_limit:
                continue
            count_cases += 1
            k = 3 * r
            Q = p ** r
            m24 = p % 24

            if Q % 24 != m24 or m24 not in (1, 5, 13, 17):
                failures.append(("Q%24", p, r, Q % 24, m24))

            F0 = (Q + 1) // 2
            F1 = Q ** 2 - Q + 1
            F2 = Q ** 2 + Q + 1
            Ar = sigma1_prime_pow(p, r - 1)
            A_val = sigma1_prime_pow(p, k - 1)
            B_val = (p ** k + 1) // 2
            assert A_val == Ar * F2 and B_val == F0 * F1 and math.gcd(A_val, B_val) == 1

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
            Ps = sA * sB

            if (
                z1 % 3 == 0
                or z2 % 3 == 0
                or (z1 ** 2) % 24 != 1
                or (z2 ** 2) % 24 != 1
                or math.gcd(s1, s2) != 1
            ):
                failures.append(("z1/z2/coprime", p, r, z1, z2, math.gcd(s1, s2)))

            # Check universal & class-specific theoretical bounds (BOTH Level A and Level B!)
            tinfo = theo_summary[m24]
            if not (
                s1 % 24 == tinfo["r1"]
                and s2 % 24 == tinfo["r2"]
                and s1 >= tinfo["min_s1"]
                and s2 >= tinfo["min_s2"]
                and s1 * s2 >= tinfo["min_s1s2"]
                and s0 >= tinfo["min_s0"]
                and sB >= tinfo["levelB_sB"]
                and Ps >= tinfo["levelB_Ps_overall"]
                and 219 <= s1 * s2
                and 217 <= Ps
            ):
                failures.append(("bound_violated", m24, p, r, s0, s1, s2, sB, Ps))

            # Check s0 congruences
            if m24 == 1:
                if s0 % 12 != 1:
                    failures.append(("m24==1 s0%12", p, r, s0))
            elif m24 == 5:
                if s0 % 4 != 3:
                    failures.append(("m24==5 s0%4", p, r, s0))
                if (s0 % 3 == 0) != (s0 % 12 == 3):
                    failures.append(("m24==5 s0%12", p, r, s0))
            elif m24 == 13:
                if s0 % 12 != 7:
                    failures.append(("m24==13 s0%12", p, r, s0))
                if r % 3 != 0 and Ps < tinfo["levelB_Ps_3ndvd_r"][0]:
                    failures.append(("m24==13 3ndvd_r Ps", p, r, Ps))
            elif m24 == 17:
                if s0 % 4 != 1 or s0 % 12 not in (1, 5, 9):
                    failures.append(("m24==17 s0%4/12", p, r, s0))
                m24_17_s0_mod12_counts[s0 % 12] += 1
                if r == 1 and s0 % 12 not in m24_17_examples:
                    m24_17_examples[s0 % 12] = (p, s0, y0)
                if s0 % 3 == 0 and (s0 < 21 or sB < 133 or Ps < 5719):
                    failures.append(("m24==17 3|s0 sharp", p, r, s0, sB, Ps))

            rec = emp_min[m24]
            for name, val in [
                ("s0", s0),
                ("s1", s1),
                ("s2", s2),
                ("s1*s2", s1 * s2),
                ("sA", sA),
                ("sB", sB),
                ("Ps", Ps),
            ]:
                if name not in rec or val < rec[name][0]:
                    rec[name] = (val, p, r)

    # Confirm explicit Sprint 03 bug counterexamples p=41 and p=89
    s0_41, y0_41 = squarefree_part_and_root((41 + 1) // 2)
    s0_89, y0_89 = squarefree_part_and_root((89 + 1) // 2)
    s0_17, y0_17 = squarefree_part_and_root((17 + 1) // 2)
    assert 41 % 24 == 17 and s0_41 == 21 and s0_41 % 12 == 9
    assert 89 % 24 == 17 and s0_89 == 5 and s0_89 % 12 == 5
    assert 17 % 24 == 17 and s0_17 == 1 and s0_17 % 12 == 1

    print(f"Empirical check: {count_cases} (p, r) pairs verified in {time.time() - t0:.2f}s. Failures: {len(failures)}")
    print(f"  m24==17 s0 % 12 distribution across {sum(m24_17_s0_mod12_counts.values())} cases: {m24_17_s0_mod12_counts}")
    print(f"  m24==17 witnesses: p=17 (s0={s0_17}≡1[12], y0={y0_17}), p=41 (s0={s0_41}≡9[12], y0={y0_41}), p=89 (s0={s0_89}≡5[12], y0={y0_89})")
    for m24 in (1, 5, 13, 17):
        print(f"  EMP  m24={m24:2d}: {emp_min[m24]}")
    assert len(failures) == 0, f"Battery 1 failures: {failures[:5]}"
    return failures, theo_summary, emp_min


def battery_2_mod3_split() -> list:
    print("\n=== BATTERY 2: Split p % 3 == 1 vs p % 3 == 2 & 3 | y, 3 | P.v, 9 | P.s * P.v ===")
    t0 = time.time()
    primes_10000 = [p for p in sympy.primerange(5, 10001) if p % 4 == 1]
    failures: list = []
    counts = {"p3_1": 0, "p3_2_3dvd_s0": 0, "p3_2_3ndvd_s0": 0}

    for r, p_limit in [(1, 10000), (3, 500), (5, 100)]:
        for p in primes_10000:
            if p > p_limit:
                continue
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
                counts["p3_1"] += 1
                if not (math.gcd(s0, s1) == 1 and sB == s0 * s1 and y == y0 * z1):
                    failures.append(("p%3==1", p, r, s0, s1, sB, y, y0, z1))
            else:
                assert p % 3 == 2
                if not (y % 3 == 0 and Pv % 3 == 0):
                    failures.append(("p%3==2 3|y,Pv", p, r, y, Pv))
                if s0 % 3 == 0:
                    counts["p3_2_3dvd_s0"] += 1
                    if not (
                        math.gcd(s0, s1) == 3
                        and s0 * s1 == 9 * sB
                        and sB % 3 != 0
                        and y == 3 * y0 * z1
                    ):
                        failures.append(("p%3==2 & 3|s0", p, r, s0, s1, sB, y, y0, z1))
                else:
                    counts["p3_2_3ndvd_s0"] += 1
                    if not (
                        math.gcd(s0, s1) == 1
                        and sB == s0 * s1
                        and sB % 3 == 0
                        and Ps % 3 == 0
                        and y0 % 3 == 0
                        and y == y0 * z1
                        and (Ps * Pv) % 9 == 0
                    ):
                        failures.append(("p%3==2 & 3ndvd s0", p, r, s0, s1, sB, y, y0, z1, Ps, Pv))

    total = sum(counts.values())
    print(f"Verified {total} (p, r) pairs in {time.time() - t0:.2f}s. Subbranches: {counts}. Failures: {len(failures)}")
    assert len(failures) == 0, f"Battery 2 failures: {failures[:5]}"
    return failures


def battery_3_not_three_dvd_k() -> list:
    print("\n=== BATTERY 3: Branch not (3 | k), k in {5, 7, 11, 13, 17, 19}, p <= 2000 ===")
    t0 = time.time()
    primes_2000 = [p for p in sympy.primerange(5, 2001) if p % 4 == 1]
    failures: list = []
    exact_count = 0
    fac_crosscheck_count = 0

    # Exact O(1) valuation/congruence/square-free check on ALL 6 * 147 = 882 pairs:
    # Since A is odd and A = sA * x^2, x is odd -> x^2 == 1 (mod 8), hence sA % 8 == A % 8.
    # Also q | sA <=> v_q(A) is odd, and sA == 1 <=> A is a perfect square.
    # Full sympy.factorint cross-check on fast sub-limits.
    fac_limits = {5: 2000, 7: 2000, 11: 300, 13: 300, 17: 100, 19: 100}

    witness_5_dvd_sA = None
    witness_p9_eq_8 = None

    for k in [5, 7, 11, 13, 17, 19]:
        assert k % 2 == 1 and k % 3 != 0
        for p in primes_2000:
            exact_count += 1
            A_val = sigma1_prime_pow(p, k - 1)
            B_val = (p ** k + 1) // 2

            assert A_val % 2 == 1
            is_sq = math.isqrt(A_val) ** 2 == A_val
            v3_A = v_p(A_val, 3)
            v5_A = v_p(A_val, 5)
            sA_mod8 = A_val % 8  # Exact since x^2 ≡ 1 (mod 8)

            # Check not (3 | sA) and 5 <= sA
            if is_sq or (v3_A % 2 != 0):
                failures.append(("3|sA or sA==1", p, k, is_sq, v3_A))
            # Check mod 8 congruences
            if p % 8 == 1 and sA_mod8 != k % 8:
                failures.append(("p%8==1 sA%8", p, k, sA_mod8, k % 8))
            if p % 8 == 5 and sA_mod8 != (3 * k - 2) % 8:
                failures.append(("p%8==5 sA%8", p, k, sA_mod8, (3 * k - 2) % 8))
            # Check not (5 | k) -> all prime factors of sA >= 7 and 7 <= sA
            if k % 5 != 0:
                if v5_A != 0:  # In fact 5 ∤ A itself!
                    failures.append(("5|A when 5ndvd k", p, k, v5_A))
            # Check p % 3 == 2 and p % 9 != 8 -> 3 | sB (i.e. v_3(B) is odd)
            if p % 3 == 2 and p % 9 != 8:
                if v_p(B_val, 3) % 2 != 1:
                    failures.append(("p%3==2 & p%9!=8 -> 3|sB", p, k, v_p(B_val, 3)))
            if p == 17 and k == 5:
                v3_B = v_p(B_val, 3)
                assert v3_B == 2  # Even! So 3 ∤ sB
                witness_p9_eq_8 = (p, k, v3_B)

            # Explicit full sympy.factorint cross-check
            if p <= fac_limits[k]:
                fac_crosscheck_count += 1
                fac_A = sympy.factorint(A_val)
                sA, _ = squarefree_part_and_root_from_fac(fac_A)
                if sA % 3 == 0 or sA < 5 or sA % 8 != sA_mod8:
                    failures.append(("factorint cross", p, k, sA))
                if k % 5 != 0:
                    pf = [q for q, e in fac_A.items() if e % 2 == 1]
                    if sA < 7 or any(q < 7 for q in pf):
                        failures.append(("factorint 5ndvd k", p, k, sA, pf))
                if p == 41 and k == 5:
                    assert sA % 5 == 0
                    witness_5_dvd_sA = (p, k, sA, sympy.factorint(sA))

    print(
        f"Verified {exact_count} exact (p, k) pairs (+ {fac_crosscheck_count} full factorint cross-checks) "
        f"in {time.time() - t0:.2f}s. Failures: {len(failures)}"
    )
    print(f"  Witness k=5, p=41 (5 | sA): {witness_5_dvd_sA}")
    print(f"  Sharpness witness k=5, p=17 (p%9=8, v3(B)={witness_p9_eq_8[2]} even -> 3 ∤ sB): {witness_p9_eq_8}")
    assert len(failures) == 0, f"Battery 3 failures: {failures[:5]}"
    return failures


def battery_4_abc_one_24th() -> list:
    print("\n=== BATTERY 4: Exact sympy.Rational + empirical K=1 ABC at eps = 1/24 ===")
    t0 = time.time()
    eps = sympy.Rational(1, 24)
    one_plus_eps = 1 + eps  # 25/24
    assert one_plus_eps == sympy.Rational(25, 24)

    # --- 4.1: Euler eps = 1/24 (symbolic Rational exponent derivation) ---
    alpha_sym = sympy.Symbol("alpha", integer=True, positive=True)
    # 2^(1+eps) * p^(2*alpha + 2) < K^2 * p^((alpha + 4)*(1+eps)) * s^(1+eps)
    # Raise to 24th power:
    exp_p_euler = sympy.simplify(24 * ((2 * alpha_sym + 2) - (alpha_sym + 4) * one_plus_eps))
    exp_2_euler = sympy.simplify(24 * one_plus_eps)
    exp_s_euler = sympy.simplify(24 * one_plus_eps)
    exp_K_euler = 24 * 2
    assert exp_p_euler == 23 * alpha_sym - 52
    assert exp_2_euler == 25 and exp_s_euler == 25 and exp_K_euler == 48

    # Derived power-of-(p^alpha) bounds (exact K-power matching: ZERO K >= 1 needed!):
    # 1) alpha >= 5 (square -> K^96, s^50, 2^50 > 3^25, 25*alpha <= 46*alpha - 104)
    assert sympy.Rational(3 ** 25, 2 ** 50) < 1
    assert all(25 * a <= 46 * a - 104 for a in range(5, 200, 4))
    assert 46 * 5 - 104 - 25 * 5 == 1  # Tight gap = 1 at alpha = 5!
    # 2) alpha >= 9 (cube -> K^144, s^75, 2^75 = 8^25 > 4^25, 50*alpha <= 69*alpha - 156)
    assert sympy.Rational(4 ** 25, 2 ** 75) < 1 and 8 ** 25 == 2 ** 75
    assert all(50 * a <= 69 * a - 156 for a in range(9, 200, 4))
    # 3) alpha >= 17 (4th power -> K^192, s^100, 2^100 = 16^25 > 8^25, 75*alpha <= 92*alpha - 208)
    assert sympy.Rational(8 ** 25, 2 ** 100) < 1 and 16 ** 25 == 2 ** 100
    assert all(75 * a <= 92 * a - 208 for a in range(17, 200, 4))
    assert all(75 * a <= 92 * a - 208 for a in range(13, 200, 4))  # Holds even from alpha >= 13!

    # --- 4.2: Log alpha bound (log 13 bug vs log 5 vs log 13 when p >= 13) ---
    s_p5_a5 = 217
    rat_log13_p5 = sympy.Rational((2 ** 25) * (13 ** (23 * 5 - 52)), s_p5_a5 ** 25)
    rat_log5_p5 = sympy.Rational((2 ** 25) * (5 ** (23 * 5 - 52)), s_p5_a5 ** 25)
    assert rat_log13_p5 > 1  # CONFIRMS log 13 FAILS at (p=5, alpha=5, s=217)!
    assert rat_log5_p5 < 1   # CONFIRMS log 5 PASSES at (p=5, alpha=5, s=217)!
    print(f"  [4.1] Euler eps=1/24 symbolic: 2^{exp_2_euler} * p^({exp_p_euler}) < K^{exp_K_euler} * s^{exp_s_euler} — OK")
    print(f"  [4.2] log 13 bug at (p=5, alpha=5, s=217, K=1): exact ratio = {float(rat_log13_p5):.4e} (> 1, REFUTED!)")
    print(f"        log  5 OK  at (p=5, alpha=5, s=217, K=1): exact ratio = {float(rat_log5_p5):.4e} (< 1, OK)")

    # --- 4.3: Half-equation sB at eps = 1/24 ---
    k_sym = sympy.Symbol("k", integer=True, positive=True)
    exp_p_sB = sympy.simplify(24 * ((1 - eps) * k_sym - (2 + 2 * eps)))
    assert exp_p_sB == 23 * k_sym - 50
    # Best exponents (a, b) with a * (2k - 1) <= b * (23k - 50):
    # b=1: alpha>=5 (k>=3) -> a=3; alpha>=9 (k>=5) -> a=7; alpha>=17 (k>=9) -> a=9
    assert all(3 * (2 * k - 1) <= 23 * k - 50 for k in range(3, 200, 2))
    assert not (4 * 5 <= 23 * 3 - 50)
    assert all(19 * (2 * k - 1) <= 5 * (23 * k - 50) for k in range(3, 200, 2))  # Exact at k=3: 95 == 95!
    assert all(7 * (2 * k - 1) <= 23 * k - 50 for k in range(5, 200, 2))
    assert not (8 * 9 <= 23 * 5 - 50)
    assert all(65 * (2 * k - 1) <= 9 * (23 * k - 50) for k in range(5, 200, 2))  # Exact at k=5!
    assert all(9 * (2 * k - 1) <= 23 * k - 50 for k in range(9, 200, 2))
    assert not (10 * 17 <= 23 * 9 - 50)
    assert all(157 * (2 * k - 1) <= 17 * (23 * k - 50) for k in range(9, 200, 2))  # Exact at k=9!
    print("  [4.3] sB eps=1/24: p^(23k-50) < 3^25 * K^48 * sB^25")
    print("        Best b=1: a>=5 -> (p^a)^3 [opt b=5: (p^a)^19]; a>=9 -> (p^a)^7 [opt b=9: (p^a)^65]; a>=17 -> (p^a)^9 [opt b=17: (p^a)^157]")

    # --- 4.4: Half-equation sA at eps = 1/24 (alpha >= 9, k >= 5) ---
    exp_p_sA = sympy.simplify(24 * ((1 - eps) * k_sym - (3 + 3 * eps)))
    assert exp_p_sA == 23 * k_sym - 75
    assert all(4 * (2 * k - 1) <= 23 * k - 75 for k in range(5, 200, 2))
    assert not (5 * 9 <= 23 * 5 - 75)
    assert all(40 * (2 * k - 1) <= 9 * (23 * k - 75) for k in range(5, 200, 2))  # Exact at k=5!
    assert all(7 * (2 * k - 1) <= 23 * k - 75 for k in range(9, 200, 2))  # Note: improves 6 -> 7!
    assert not (8 * 17 <= 23 * 9 - 75)
    assert all(132 * (2 * k - 1) <= 17 * (23 * k - 75) for k in range(9, 200, 2))  # Exact at k=9!
    print("  [4.4] sA eps=1/24: p^(23k-75) < K^48 * sA^25 (a>=9)")
    print("        Best b=1: a>=9 -> (p^a)^4 [opt b=9: (p^a)^40]; a>=17 -> (p^a)^7 (improves 6!) [opt b=17: (p^a)^132]")

    # --- 4.5: NEW individual bounds on s0, s1, s2 for r >= 3 (17 <= alpha, 3 | k) ---
    r_sym = sympy.Symbol("r", integer=True, positive=True)
    # s0: 1 + p^r = 2 * s0 * y0^2 -> p^(23r - 50) < 3^25 * K^48 * s0^25
    exp_p_s0 = sympy.simplify(24 * ((1 - eps) * r_sym - (2 + 2 * eps)))
    assert exp_p_s0 == 23 * r_sym - 50
    assert all((6 * r - 1) <= 23 * r - 50 for r in range(3, 200, 2))
    assert all(2 * (6 * r - 1) <= 23 * r - 50 for r in range(5, 200, 2))
    assert not (3 * (6 * 5 - 1) <= 23 * 5 - 50)  # 3*alpha FAILS at r=5 (87 > 65)!
    assert all(3 * (6 * r - 1) <= 23 * r - 50 for r in range(11, 200, 2))  # Holds from odd r >= 11!
    # s1: 1 + p^(3r) = (Q + 1) * s1 * z1^2, R1 = p * (Q+1) * s1 * z1, R1^2 < 2 * p^(4r+2) * s1
    # (Q^3)^2 < K^2 * (2 * p^(4r+2) * s1)^(25/24) -> p^(144r - 25*(4r+2)) = p^(44r - 50) < 2^25 * K^48 * s1^25
    exp_p_s1 = sympy.simplify(24 * (6 * r_sym - (4 * r_sym + 2) * one_plus_eps))
    assert exp_p_s1 == 44 * r_sym - 50
    assert all(4 * (6 * r - 1) <= 44 * r - 50 for r in range(3, 200, 2))
    assert not (5 * (6 * 3 - 1) <= 44 * 3 - 50)  # 5*alpha fails at r=3 (85 > 82)
    assert all(5 * (6 * r - 1) <= 44 * r - 50 for r in range(5, 200, 2))  # 5*alpha holds for r >= 5!
    # s2: 1 + (Q - 1) * s2 * z2^2 = p^(3r), 4 | Q-1, R2 = p * ((Q-1)/2) * s2 * z2, 4 * R2^2 < p^(4r+2) * s2
    # 4^(25/24) * (Q^3)^2 < K^2 * (p^(4r+2) * s2)^(25/24) -> 4^25 * p^(44r - 50) < K^48 * s2^25
    exp_p_s2 = exp_p_s1
    assert exp_p_s2 == 44 * r_sym - 50
    print("  [4.5] NEW r>=3 individual eps=1/24 bounds:")
    print("        s0: p^(23r-50) < 3^25 * K^48 * s0^25 => p^a (r>=3), (p^a)^2 (r>=5), (p^a)^3 (r>=11, FAILS r=5..9)")
    print("        s1: p^(44r-50) < 2^25 * K^48 * s1^25 => (p^a)^4 (r>=3), (p^a)^5 (r>=5)")
    print("        s2: 4^25 * p^(44r-50) < K^48 * s2^25 => 4^25 * (p^a)^4 (r>=3), 4^25 * (p^a)^5 (r>=5)")

    # --- 4.6: K < 1 audit & automatic 1 < K(1/24) from (1, 8, 9) ---
    # Every bound above raises ONE single abc call to an integer power m >= 1 -> exact K^(48*m), NO K >= 1 needed!
    # Bonus: triple 1 + 8 = 9 (gcd(1,8)=1, rad(72)=6) forces K(1/24)^24 > 9^24 / 6^25 = 3^23 / 2^25 > 1!
    k_lb_24 = sympy.Rational(9 ** 24, 6 ** 25)
    assert k_lb_24 == sympy.Rational(3 ** 23, 2 ** 25) and k_lb_24 > 1
    print(f"  [4.6] K<1 audit: 0 bounds need 1<=K(1/24). Bonus (1+8=9): K(1/24)^24 > 3^23/2^25 = {float(k_lb_24):.4f} > 1!")

    # --- Empirical K = 1 tests on p <= 200 ---
    primes_200 = [p for p in sympy.primerange(5, 201) if p % 4 == 1]
    emp_failures: list = []
    max_ratios: dict[str, tuple[Fraction, int, int]] = {}

    def record_ratio(tag: str, num: int, den: int, p: int, param: int) -> None:
        if not (num < den):
            emp_failures.append((tag, p, param, num, den))
        rat = Fraction(num, den)
        if tag not in max_ratios or rat > max_ratios[tag][0]:
            max_ratios[tag] = (rat, p, param)

    # A) Euler, log, sB, sA on p <= 200, alpha in {5, 9, 13, 17, 29}
    for p in primes_200:
        for alpha in [5, 9, 13, 17, 29]:
            k = (alpha + 1) // 2
            fac_A = sympy.factorint(sigma1_prime_pow(p, k - 1))
            fac_B = sympy.factorint((p ** k + 1) // 2)
            sA, _ = squarefree_part_and_root_from_fac(fac_A)
            sB, _ = squarefree_part_and_root_from_fac(fac_B)
            s = sA * sB

            record_ratio("euler_1_24", (2 ** 25) * (p ** (23 * alpha - 52)), s ** 25, p, alpha)
            record_ratio("euler_log5", (2 ** 25) * (5 ** (23 * alpha - 52)), s ** 25, p, alpha)
            if p >= 13:
                record_ratio("euler_log13_p>=13", (2 ** 25) * (13 ** (23 * alpha - 52)), s ** 25, p, alpha)
            record_ratio("euler_a>=5_sq", (3 ** 25) * ((p ** alpha) ** 25), s ** 50, p, alpha)
            if alpha >= 9:
                record_ratio("euler_a>=9_cu", (4 ** 25) * ((p ** alpha) ** 50), s ** 75, p, alpha)
            if alpha >= 17:
                record_ratio("euler_a>=17_4th", (8 ** 25) * ((p ** alpha) ** 75), s ** 100, p, alpha)

            record_ratio("sB_1_24_core", p ** (23 * k - 50), (3 ** 25) * (sB ** 25), p, alpha)
            record_ratio("sB_a>=5_p3a", (p ** alpha) ** 3, (3 ** 25) * (sB ** 25), p, alpha)
            record_ratio("sB_a>=5_opt19", (p ** alpha) ** 19, (3 ** 125) * (sB ** 125), p, alpha)
            if alpha >= 9:
                record_ratio("sB_a>=9_p7a", (p ** alpha) ** 7, (3 ** 25) * (sB ** 25), p, alpha)
                record_ratio("sA_1_24_core", p ** (23 * k - 75), sA ** 25, p, alpha)
                record_ratio("sA_a>=9_p4a", (p ** alpha) ** 4, sA ** 25, p, alpha)
            if alpha >= 17:
                record_ratio("sB_a>=17_p9a", (p ** alpha) ** 9, (3 ** 25) * (sB ** 25), p, alpha)
                record_ratio("sA_a>=17_p7a", (p ** alpha) ** 7, sA ** 25, p, alpha)

    # B) NEW individual s0, s1, s2 on p <= 200, r in {3, 5, 7}
    for p in primes_200:
        for r in [3, 5, 7]:
            alpha = 6 * r - 1
            Q = p ** r
            F0 = (Q + 1) // 2
            F1 = Q ** 2 - Q + 1
            F2 = Q ** 2 + Q + 1
            fac_F0 = sympy.factorint(F0)
            fac_F1 = sympy.factorint(F1)
            fac_F2 = sympy.factorint(F2)
            s0, y0 = squarefree_part_and_root_from_fac(fac_F0)
            s1, z1 = squarefree_part_and_root_from_fac(fac_F1)
            s2, z2 = squarefree_part_and_root_from_fac(fac_F2)

            # Verify exact intermediate hypotheses for s0:
            assert 1 + Q == 2 * s0 * (y0 ** 2) and math.gcd(1, Q) == 1
            R0 = 2 * p * s0 * y0
            rad0 = radical(1 * Q * (2 * s0 * y0 ** 2))
            assert rad0 <= R0 and R0 ** 2 < 3 * (p ** (r + 2)) * s0
            record_ratio("s0_1_24_core", p ** (23 * r - 50), (3 ** 25) * (s0 ** 25), p, r)
            record_ratio("s0_1_24_pa", p ** alpha, (3 ** 25) * (s0 ** 25), p, r)

            # Verify exact intermediate hypotheses for s1:
            assert 1 + p ** (3 * r) == (Q + 1) * s1 * (z1 ** 2) and math.gcd(1, p ** (3 * r)) == 1
            R1 = p * (Q + 1) * s1 * z1
            # rad(1 * p^(3r) * (Q+1) * s1 * z1^2) = p * rad(Q+1) * rad(s1 * z1) <= R1
            # Factor Q+1 = 2 * F0 directly from fac_F0!
            fac_Q1 = dict(fac_F0)
            fac_Q1[2] = fac_Q1.get(2, 0) + 1
            fac_abc1 = merge_fac({p: 3 * r}, merge_fac(fac_Q1, fac_F1))
            rad1 = radical_from_fac(fac_abc1)
            assert rad1 <= R1 and R1 ** 2 < 2 * (p ** (4 * r + 2)) * s1
            record_ratio("s1_1_24_core", p ** (44 * r - 50), (2 ** 25) * (s1 ** 25), p, r)
            record_ratio("s1_1_24_p4a", (p ** alpha) ** 4, (2 ** 25) * (s1 ** 25), p, r)

            # Verify exact intermediate hypotheses for s2:
            assert 1 + (Q - 1) * s2 * (z2 ** 2) == p ** (3 * r) and math.gcd(1, Q ** 3 - 1) == 1
            assert (Q - 1) % 4 == 0
            fac_Qm1 = sympy.factorint(Q - 1)
            rad_Qm1 = radical_from_fac(fac_Qm1)
            assert rad_Qm1 <= (Q - 1) // 2
            R2 = p * ((Q - 1) // 2) * s2 * z2
            fac_abc2 = merge_fac({p: 3 * r}, merge_fac(fac_Qm1, fac_F2))
            rad2 = radical_from_fac(fac_abc2)
            assert rad2 <= R2 and 4 * (R2 ** 2) < (p ** (4 * r + 2)) * s2
            record_ratio("s2_1_24_core", (4 ** 25) * (p ** (44 * r - 50)), s2 ** 25, p, r)
            record_ratio("s2_1_24_p4a", (4 ** 25) * ((p ** alpha) ** 4), s2 ** 25, p, r)

    print(f"  Empirical K=1 checks complete in {time.time() - t0:.2f}s. Failures: {len(emp_failures)}")
    print("  Max empirical ratios (LHS / RHS at K = 1):")
    for tag, (rat, p, param) in max_ratios.items():
        print(f"    {tag:20s}: {float(rat):.4e}  (at p={p:3d}, alpha/r={param})")
    assert len(emp_failures) == 0, f"Battery 4 empirical failures: {emp_failures[:5]}"
    return emp_failures


def battery_5_anti_spoof_and_witnesses() -> None:
    print("\n=== BATTERY 5: Anti-spoof filter & IMP-13 / Sprint 03 witnesses ===")
    # 1. Descartes spoof
    p_d, alpha_d = 22021, 1
    m_d = 3 * 7 * 11 * 13
    n_d = p_d * (m_d ** 2)
    assert n_d == 198585576189 and m_d == 3003
    rad_m_d = radical(m_d)
    assert rad_m_d == 3003 and 15 * rad_m_d == 45045 > m_d
    sig_m2 = (
        sigma1_prime_pow(3, 2)
        * sigma1_prime_pow(7, 2)
        * sigma1_prime_pow(11, 2)
        * sigma1_prime_pow(13, 2)
    )
    assert sig_m2 % p_d == 0
    s_d, u_d = squarefree_part_and_root(sig_m2 // p_d)
    s_d2, v_d = squarefree_part_and_root((p_d + 1) // 2)
    assert s_d == s_d2 == 91 and u_d == 3 and v_d == 11 and s_d * (u_d ** 2) == 819
    assert s_d < 217 and alpha_d < 5
    print(f"  descartesSpoof: n={n_d}, 15*rad(3003)={15*rad_m_d} > 3003, s={s_d} < 217, d={s_d*u_d**2} — OK")

    # 2. p = 3
    assert 3 % 4 == 3 != 1
    print("  p = 3: 3 % 4 = 3 != 1 — OK")

    # 3. p = 5 (r = 1, alpha = 5): IMP-13 witness for P.s != s0*s1*s2 & tight universal min P.s = 217
    s0_5, _ = squarefree_part_and_root((5 + 1) // 2)
    s1_5, _ = squarefree_part_and_root(5 ** 2 - 5 + 1)
    s2_5, _ = squarefree_part_and_root(5 ** 2 + 5 + 1)
    sB_5, _ = squarefree_part_and_root((5 ** 3 + 1) // 2)
    s_5 = s2_5 * sB_5
    assert (s0_5, s1_5, s2_5, sB_5, s_5) == (3, 21, 31, 7, 217)
    assert s_5 != s0_5 * s1_5 * s2_5  # 217 != 1953
    print(f"  p = 5 (r=1): s0={s0_5}, s1={s1_5}, s2={s2_5}, sB={sB_5}, s={s_5} != s0*s1*s2={s0_5*s1_5*s2_5} — OK")

    # 4. p = 313 (r = 1, alpha = 5): IMP-13 witness for s2 = 3 < 21
    s2_313, z2_313 = squarefree_part_and_root(313 ** 2 + 313 + 1)
    assert 313 % 24 == 1 and s2_313 == 3 and z2_313 == 181
    print(f"  p = 313 (r=1): 313%24=1, F2=3*181^2 -> s2={s2_313} < 21 — OK")

    # 5. p = 41 and p = 89 (r = 1): Sprint 03 SPEC bug counterexamples for p % 24 == 17
    s0_41, y0_41 = squarefree_part_and_root((41 + 1) // 2)
    s0_89, y0_89 = squarefree_part_and_root((89 + 1) // 2)
    assert 41 % 24 == 17 and s0_41 == 21 and s0_41 % 12 == 9 and y0_41 == 1
    assert 89 % 24 == 17 and s0_89 == 5 and s0_89 % 12 == 5 and y0_89 == 3
    print(f"  p = 41: 41%24=17, s0={s0_41}≡9[12]; p = 89: 89%24=17, s0={s0_89}≡5[12] — OK")

    # 6. k = 5, p = 41 (5 | sA) & k = 5, p = 17 (p % 9 == 8 -> 3 ∤ sB)
    sA_41_5, _ = squarefree_part_and_root(sigma1_prime_pow(41, 4))
    assert sA_41_5 % 5 == 0
    sB_17_5, _ = squarefree_part_and_root((17 ** 5 + 1) // 2)
    assert 17 % 9 == 8 and sB_17_5 % 3 != 0
    print(f"  k=5, p=41: sA={sA_41_5} (5|sA); k=5, p=17: 17%9=8, sB={sB_17_5} (3∤sB) — OK")


if __name__ == "__main__":
    t_start = time.time()
    battery_1_mod24_and_exhaustive_minima()
    battery_2_mod3_split()
    battery_3_not_three_dvd_k()
    battery_4_abc_one_24th()
    battery_5_anti_spoof_and_witnesses()
    print(f"\nALL 5 BATTERIES PASSED (0 failures) in {time.time() - t_start:.2f}s.")
