#!/usr/bin/env python3
"""
Sprint 12 Track A — Task T2 Exhaustive Exact-Arithmetic Verification (B = 10^17).
Checks EVERY numerical witness, factorization, and lower bound needed by Blocs 1-3 of
strategy/Strategy/Proofs/OmegaSixLowerBoundTight.lean across ALL branches:
  B1, B2_17, B2_29, B3_13, B4_17, B4_29, B5.
Strictly exact arithmetic (int, fractions.Fraction, sympy). ZERO floats.
"""

from __future__ import annotations

import math
from fractions import Fraction
import sympy as sp

B = 10**17


def sigma_pow(q: int, e: int) -> int:
    return (q ** (e + 1) - 1) // (q - 1)


def smallest_k_odd_primes(count: int, forced: set[int], forbidden: set[int]) -> list[int]:
    assert not (forced & forbidden), f"Overlap forced={forced} forbidden={forbidden}"
    res = sorted(forced)
    cand = 3
    while len(res) < count:
        if cand not in forbidden and cand not in forced and sp.isprime(cand):
            res.append(cand)
        cand += 2
    return sorted(res)


def prod_list(xs: list[int]) -> int:
    p = 1
    for x in xs:
        p *= x
    return p


def factor_str(n: int) -> str:
    f = sp.factorint(n)
    return " * ".join(f"{p}^{e}" if e > 1 else f"{p}" for p, e in sorted(f.items()))


# Exhaustive branches under 6 <= omega(n) (i.e. 5 <= omega(P.m)) and 105 ∤ n:
# Each entry: (name, p_min, p_exact_or_None, has_3, has_5, has_7, rad4_primes, rad5_primes)
BRANCHES = [
    ("B1",    5,  5,    True,  True,  False, [3, 11, 13, 17], [3, 11, 13, 17, 19]),
    ("B2_17", 17, 17,   True,  True,  False, [3, 5, 11, 13],  [3, 5, 11, 13, 19]),
    ("B2_29", 29, None, True,  True,  False, [3, 5, 11, 13],  [3, 5, 11, 13, 17]),
    ("B3_13", 13, 13,   True,  False, True,  [3, 7, 11, 17],  [3, 7, 11, 17, 19]),
    ("B4_17", 17, 17,   True,  False, None,  [3, 7, 11, 13],  [3, 7, 11, 13, 19]),
    ("B4_29", 29, None, True,  False, None,  [3, 7, 11, 13],  [3, 7, 11, 13, 17]),
]


def min_rad_with_forced(branch_name: str, forced_in_m: set[int]) -> int:
    """
    Exact minimum radical(P.m) in branch `branch_name` given `forced_in_m <= P.m.primeFactors`
    and 5 <= omega(P.m).
    For B4_17 / B4_29 where 7|n is unspecified, takes min over (7 in P.m) and (7 not in P.m).
    """
    b = [x for x in BRANCHES if x[0] == branch_name][0]
    _, _, p_exact, has_3, has_5, has_7, _, _ = b
    forbidden_base = set()
    if p_exact is not None:
        forbidden_base.add(p_exact)
    if not has_5:
        forbidden_base.add(5)
    if has_7 is False:
        forbidden_base.add(7)
    forced_base = set(forced_in_m)
    if has_3:
        forced_base.add(3)
    if has_5 and p_exact != 5:
        forced_base.add(5)
    if has_7 is True:
        forced_base.add(7)

    if has_7 is not None:
        if forced_base & forbidden_base:
            return 10**30  # impossible branch
        return prod_list(smallest_k_odd_primes(5, forced_base, forbidden_base))
    else:
        # Check both 7 in P.m and 7 not in P.m
        vals = []
        for seven_in in (True, False):
            f_in = set(forced_base)
            f_out = set(forbidden_base)
            if seven_in:
                f_in.add(7)
            else:
                f_out.add(7)
            if not (f_in & f_out):
                vals.append(prod_list(smallest_k_odd_primes(5, f_in, f_out)))
        return min(vals) if vals else 10**30


def check_branches_and_m_ge():
    print("=" * 88)
    print("1. BRANCH DEFINITIONS, rad4/rad5, m_ge_984555, alpha_one_index, 5 <= P.alpha")
    print("=" * 88)
    for name, pmin, pexact, h3, h5, h7, r4p, r5p in BRANCHES:
        r4 = prod_list(r4p)
        r5 = prod_list(r5p)
        assert min_rad_with_forced(name, set()) == r5
        print(f"  {name:5s}: pmin={pmin:2d}, rad4={r4:5d} {r4p}, rad5={r5:6d} {r5p}")

    # Verify B5: not(3|n) => 8 <= omega(n) => 7 <= omega(P.m), 25*rad(P.m) <= P.m, 5 <= P.p
    rad7_b5 = prod_list([5, 7, 11, 13, 17, 19, 23])
    assert rad7_b5 == 37182145
    assert 25 * rad7_b5 >= 984555
    assert 5 * (25 * rad7_b5) ** 2 >= B
    print(f"  B5   : rad7={rad7_b5:,}, 25*rad7={25*rad7_b5:,} >= 984555, 5*(25*rad7)^2={5*(25*rad7_b5)**2:,} >= 10^17")

    # Verify partition exhaustiveness for p % 4 == 1
    assert [p for p in range(3, 29) if sp.isprime(p) and p % 4 == 1] == [5, 13, 17]
    assert (13 + 1) % 7 == 0  # P.p = 13 => 7 | sigma(13^a) | 2n

    # Verify m_ge_984555 across ALL branches and ALL 15 <= k <= 25 odd:
    print("\n  [m_ge_984555 across B1..B4_29 and 15 <= k <= 25 odd]:")
    assert sigma_pow(5, 4) == 781 == 11 * 71
    assert sigma_pow(19, 4) == 137561 == 151 * 911
    assert sp.isprime(151) and sp.isprime(911) and 151 % 4 == 3 and 911 % 4 == 3
    assert sigma_pow(5, 6) == 19531 and sp.isprime(19531) and 19531 % 4 == 3

    for name, pmin, pexact, h3, h5, h7, r4p, r5p in BRANCHES:
        r5 = prod_list(r5p)
        assert 27 * r5 >= 984555, f"{name}: 27*{r5} < 984555"
        for k in range(15, 27, 2):
            if name == "B1":
                assert 15 * r5 == 2078505 >= 984555
                status = f"direct 15*138567 = {15*r5:,}"
            elif name in ("B2_17", "B2_29"):
                if k == 15:
                    # v_5(k) = 1 => v_5(m) = 2 => sigma(5^4) = 11*71, 71%4=3 => 71 in P.m
                    rad_min = min_rad_with_forced(name, {11, 71})
                    assert 15 * rad_min >= 984555
                    # Also check 3*5*11*71 alone = 11715 -> 15*11715 = 175725 < 984555! Need 5th prime >= 13 (19 if B2_17? No, 13 is fine!)
                    assert 15 * (3 * 5 * 11 * 13 * 71) == 2284425 >= 984555
                    status = f"sigma(5^4)=11*71 => 15*{rad_min:,} = {15*rad_min:,}"
                elif k in (17, 23):
                    assert sp.isprime(k) and k % 3 == 2
                    status = f"impossible (prime {k} % 3 = 2, Brauer)"
                elif k == 19:
                    # sigma(19^4) = 151*911, both %4=3 => 151, 911 in P.m
                    # Note: 19 * (3*5*19*151) = 817,665 < 984,555! Must use 911 (or both 151 & 911)!
                    assert 19 * (3 * 5 * 19 * 151) < 984555
                    assert 19 * (3 * 5 * 19 * 911) == 4933065 >= 984555
                    rad_min = min_rad_with_forced(name, {19, 151, 911})
                    assert 19 * rad_min >= 984555
                    status = f"sigma(19^4)=151*911 => 19*(3*5*19*911) = 4,933,065 (note 151 alone < 984555)"
                elif k == 21:
                    assert k % 7 == 0 and h7 is False
                    status = "impossible (7|21, ¬7|n)"
                elif k == 25:
                    if name == "B2_17":
                        assert 25 * r5 == 1018875 >= 984555
                        status = f"direct 25*40755 = {25*r5:,}"
                    else:
                        # sigma(5^6) = 19531 (%4=3 => 19531 in P.m)
                        assert 25 * (3 * 5 * 19531) == 7324125 >= 984555
                        status = "sigma(5^6)=19531 (%4=3) => 25*(3*5*19531) = 7,324,125"
            else:  # B3_13, B4_17, B4_29 (5∤n)
                if k in (15, 25):
                    assert k % 5 == 0 and not h5
                    status = f"impossible (5|{k}, ¬5|n)"
                elif k in (17, 23):
                    assert sp.isprime(k) and k % 3 == 2
                    status = f"impossible (prime {k} % 3 = 2, Brauer)"
                elif k == 19:
                    # 19 * 51051 = 969969 < 984555! Use sigma(19^4) = 151*911 (911%4=3)
                    assert 19 * (3 * 19 * 911) == 986613 >= 984555
                    assert 19 * (3 * 19 * 151 * 911) == 148978563 >= 984555
                    status = "sigma(19^4)=151*911 => 19*(3*19*911) = 986,613"
                elif k == 21:
                    assert 21 * r5 >= 984555
                    status = f"direct 21*{r5} = {21*r5:,}"
            if name == "B1" or k in (15, 19, 25, 21):
                pass
        print(f"    {name:5s}: k>=27 ({27*r5:,} >= 984555) and all 15<=k<=25 verified!")

    # alpha_one_index_ge_1136867
    lhs = 3 * 1136865**2 + 3 * 1136865
    rhs = 4 * 984555**2
    lhs_next = 3 * 1136867**2 + 3 * 1136867
    assert lhs < rhs <= lhs_next
    print(f"\n  [alpha_one_index_ge_1136867]:")
    print(f"    3*1136865^2 + 3*1136865 = {lhs:,} < 4*984555^2 = {rhs:,} <= 3*1136867^2 + 3*1136867 = {lhs_next:,}")

    # 5 <= P.alpha
    assert 5**5 * (15 * 138567) ** 2 < B
    assert sigma_pow(5, 5) == 3906 == 2 * 3**2 * 7 * 31
    assert 5**9 * 984555**2 >= B
    assert 13**5 * 984555**2 >= B
    print(f"\n  [5 <= P.alpha]:")
    print(f"    P.p=5, alpha=5: 5^5*(15*138567)^2 = {5**5*(15*138567)**2:,} < 10^17 (ruled out via sigma(5^5)=3906=2*3^2*7*31 -> 105|n)")
    print(f"    P.p=5, alpha>=9: 5^9*984555^2 = {5**9*984555**2:,} >= 10^17")
    print(f"    P.p>=13, alpha>=5: 13^5*984555^2 = {13**5*984555**2:,} >= 10^17")


def check_cutoffs_all_branches():
    print("\n" + "=" * 88)
    print("2. CUTOFFS ACROSS ALL BRANCHES B1..B4_29")
    print("=" * 88)

    # large_prime_in_m (2384 <= r)
    print("  [large_prime_in_m: r >= 2384]:")
    for name, pmin, pexact, _, _, _, r4p, _ in BRANCHES:
        r4 = prod_list(r4p)
        assert max(r4p) < 2384
        val = pmin * (15 * r4 * 2384) ** 2
        assert val >= B
        print(f"    {name:5s}: {pmin:2d} * (15 * {r4:4d} * 2384)^2 = {val:,} >= 10^17")
    assert 17 * (15 * 2145 * 2383) ** 2 < B

    # large_prime_dvd_n (103163 <= r)
    print("\n  [large_prime_dvd_n: r >= 103163]:")
    val_p = 103163 * 984555**2
    val_prev = 103162 * 984555**2
    assert val_prev < B <= val_p
    print(f"    r = P.p: 103163 * 984555^2 = {val_p:,} >= 10^17 (103162 -> {val_prev:,} < 10^17)")
    print(f"    r != P.p: 2384 <= 103163 <= r -> large_prime_in_m across all branches")

    # large_q_dvd_k (113 <= q)
    print("\n  [large_q_dvd_k: q >= 113]:")
    for name, pmin, _, _, _, _, r4p, _ in BRANCHES:
        r4 = prod_list(r4p)
        assert max(r4p) < 113
        val = pmin * (3 * 113 * (r4 * 113)) ** 2
        assert val >= B
        print(f"    {name:5s}: {pmin:2d} * (3 * {r4:4d} * 113^2)^2 = {val:,} >= 10^17")
    assert 17 * (3 * 2145 * 109**2) ** 2 < B

    # k_max check across all branches
    print("\n  [k_max = 1883 across B1..B4_29]:")
    for name, pmin, _, _, _, _, _, r5p in BRANCHES:
        r5 = prod_list(r5p)
        val_1883 = pmin * (1883 * r5) ** 2
        assert val_1883 >= B
        print(f"    {name:5s}: {pmin:2d} * (1883 * {r5:6d})^2 = {val_1883:,} >= 10^17")
    assert 17 * (1881 * 40755) ** 2 < B


def check_mid_primes_vq1():
    print("\n" + "=" * 88)
    print("3. ALL 23 PRIMES 17 <= q <= 109 FOR v_q(k) = 1 ACROSS ALL BRANCHES")
    print("=" * 88)
    mid_primes = list(sp.primerange(17, 113))
    assert len(mid_primes) == 23

    group_a_map = {
        17: 88741, 23: 292561, 29: 732541, 41: 579281, 43: 3500201,
        47: 14621, 53: 5581, 67: 26881, 73: 28792661, 79: 39449441,
        83: 48037081, 97: 262321, 109: 24061,
    }
    group_b_map = {
        31: 17351, 37: 4271, 61: 21491, 103: 10332211, 107: 627091,
    }
    group_c_map = {
        19: (151, 911), 59: (11, 151), 71: (11, 211), 89: (131, 691), 101: (31, 491),
    }
    assert set(group_a_map) | set(group_b_map) | set(group_c_map) == set(mid_primes)
    assert len(group_a_map) == 13 and len(group_b_map) == 5 and len(group_c_map) == 5

    for q in mid_primes:
        s4 = sigma_pow(q, 4)
        f4 = sp.factorint(s4)
        if q in group_b_map:
            r = group_b_map[q]
            assert sp.isprime(r) and s4 % r == 0 and r % 4 == 3 and r >= 2384
            grp = f"B: r={r:,} (%4=3, >=2384)"
        elif q in group_a_map:
            r = group_a_map[q]
            assert sp.isprime(r) and s4 % r == 0 and r >= 2384 and r % 4 == 1
            # Check r = P.p across EVERY branch!
            # In B1 (P.p=5), B2_17 (P.p=17), B3_13 (P.p=13), B4_17 (P.p=17): r = P.p is IMPOSSIBLE!
            # In B2_29 (rad5=36465) and B4_29 (rad5=51051): rad(P.m) >= 36465!
            val_b2 = r * (3 * q * 36465) ** 2
            val_b4 = r * (3 * q * 51051) ** 2
            assert val_b2 >= B and val_b4 >= B
            # Also check using rad_with_forced(q) for B2_29 and B4_29:
            rad_b2_exact = min_rad_with_forced("B2_29", {q})
            rad_b4_exact = min_rad_with_forced("B4_29", {q})
            assert r * (3 * q * rad_b2_exact) ** 2 >= B and r * (3 * q * rad_b4_exact) ** 2 >= B
            grp = f"A: r={r:,} (>=2384; if r=P.p, min n_lb={val_b2:,})"
        else:
            t1, t2 = group_c_map[q]
            assert sp.isprime(t1) and sp.isprime(t2)
            assert s4 % t1 == 0 and s4 % t2 == 0 and t1 != t2
            assert t1 % 4 == 3 and t2 % 4 == 3 and t1 > 3 and t2 > 3
            assert q not in (3, 5, t1, t2) and 5 not in (t1, t2)
            # Four distinct primes {3, q, t1, t2} in P.m => rad >= 5 * 3 * q * t1 * t2
            # Wait: also check exact min across ALL branches where q can occur!
            val_univ = 5 * (3 * q * (5 * 3 * q * t1 * t2)) ** 2
            assert val_univ >= B
            for bname, pmin, pexact, *_ in BRANCHES:
                if pexact == q:
                    continue
                r_exact = min_rad_with_forced(bname, {q, t1, t2})
                assert pmin * (3 * q * r_exact) ** 2 >= B
            grp = f"C: t1={t1}, t2={t2} (%4=3); univ_lb={val_univ:,}"
        print(f"  q={q:3d}: sigma(q^4) = {factor_str(s4):35s} | {grp}")


def check_q_sq():
    print("\n" + "=" * 88)
    print("4. ALL q_sq CASES (q^2 < 1883, q in [17, 19, 23, 29, 31, 37, 41, 43])")
    print("=" * 88)
    q_sqs = [q for q in sp.primerange(17, 113) if q**2 < 1883]
    assert q_sqs == [17, 19, 23, 29, 31, 37, 41, 43]

    # Direct via sigma(q^6) for q in {17, 19, 23}:
    direct_sigma6 = {17: 25646167, 19: 70841, 23: 5336717}
    for q, r in direct_sigma6.items():
        s6 = sigma_pow(q, 6)
        assert sp.isprime(r) and s6 % r == 0
        print(f"  q={q:2d} (q^2={q**2:4d}): sigma(q^6) = {factor_str(s6)} | witness r={r:,}")
        if q == 19:
            # r = 70841 < 103163, check r != P.p (large_prime_in_m) vs r = P.p (only B2_29, B4_29!)
            val_b2 = r * (361 * 36465) ** 2
            val_b4 = r * (361 * 51051) ** 2
            assert val_b2 >= B and val_b4 >= B
            print(f"    -> r!=P.p: large_prime_in_m (70841>=2384); r=P.p (B2_29/B4_29): min n_lb={val_b2:,} >= 10^17")
        else:
            assert r >= 103163
            print(f"    -> r={r:,} >= 103163 (large_prime_dvd_n across all branches)")

    # Roberts for q in {29, 31}:
    for q in (29, 31):
        assert 3 * q**2 >= 1883  # forces 3 ∤ k => v_3(m) = 1 => Roberts => 13 | n
        assert 13 * q**2 >= 1883  # forces 13 ∤ k => if 13 in P.m, v_13(m) = 1 => sigma(13^2) = 3*61 | 2n!
        assert sigma_pow(13, 2) == 183 == 3 * 61 and sp.isprime(61)
        # Subcase 1: P.p = 13 => 7|n and ¬5|n (B3_13). P.m has {3, 7, q} + 2 primes >= 11, 17
        val_p13 = 13 * (q**2 * (3 * 7 * 11 * 17 * q)) ** 2
        assert val_p13 >= B
        # Subcase 2: P.p != 13 => 13 in P.m => v_13(m) = 1 => 61 | n
        #   2a: P.p = 61 => 31 | 62 | 2n => 31 in P.m
        if q == 29:
            # 5th prime >= 5 (rad_ge_mul_five_of_four_mem_lt17 on {3, 13, 29, 31})
            assert 61 * (q**2 * (3 * 13 * 29 * 31)) ** 2 < B  # WITHOUT 5th prime it fails!
            val_p61 = 61 * (q**2 * (5 * 3 * 13 * 29 * 31)) ** 2
            assert 61 * (q**2 * (3 * 13 * 29 * 35)) ** 2 < B  # WITHOUT 31 in P.m it fails!
            assert val_p61 >= B
            note_p61 = f"31 in P.m + 5th prime >=5 => 61*(841*5*3*13*29*31)^2 = {val_p61:,}"
        else:
            # q == 31: {3, 13, 31} + 2 primes >= 5*7=35 (rad_ge_mul_thirtyfive)
            val_p61 = 61 * (q**2 * (35 * 3 * 13 * 31)) ** 2
            assert val_p61 >= B
            note_p61 = f"35*(3*13*31) => 61*(961*42315)^2 = {val_p61:,}"
        #   2b: P.p != 61 => {3, 13, q, 61} subset P.m => 5th prime >= 5
        val_other = 5 * (q**2 * (5 * 3 * 13 * q * 61)) ** 2
        assert val_other >= B
        print(f"  q={q:2d} (q^2={q**2:4d}): Roberts (3*q^2={3*q**2}>=1883, 13*q^2={13*q**2}>=1883)")
        print(f"    -> P.p=13: {val_p13:,} >= 10^17")
        print(f"    -> P.p=61: {note_p61} >= 10^17")
        print(f"    -> P.p!=13,61: {val_other:,} >= 10^17")

    # Direct for q in {37, 41, 43} across ALL branches:
    for q in (37, 41, 43):
        vals = []
        for name, pmin, pexact, _, _, _, r4p, _ in BRANCHES:
            assert q > max(r4p)
            r4 = prod_list(r4p)
            val = pmin * (q**2 * (r4 * q)) ** 2
            assert val >= B
            vals.append((name, val))
        min_b = min(vals, key=lambda x: x[1])
        print(f"  q={q:2d} (q^2={q**2:4d}): direct q^2*(q*rad4) across ALL B1..B4_29 -> min {min_b[0]}: {min_b[1]:,} >= 10^17")


def check_friables():
    print("\n" + "=" * 88)
    print("5. ALL 95 FRIABLE {3, 5, 7, 11, 13} COMPOSITE k < 1883 ACROSS ALL BRANCHES")
    print("=" * 88)

    friables = []
    for k in range(15, 1883, 2):
        if sp.isprime(k):
            continue
        f = sp.factorint(k)
        if set(f.keys()) <= {3, 5, 7, 11, 13}:
            friables.append((k, f))
    assert len(friables) == 95
    print(f"  Total friable odd composite k < 1883: {len(friables)}")

    # Check factorizations of sigma(q^(2*(e+1))) for every exponent range:
    specs = [
        (13, [1, 2]),
        (11, [1, 2, 3]),
        (7,  [1, 2, 3]),
        (5,  [1, 2, 3, 4]),
        (3,  [3, 4, 5, 6]),
    ]
    for q, exps in specs:
        assert q ** (max(exps) + 1) >= 1883 or (q == 3 and 3**7 >= 1883)
        if q != 3:
            assert (3 * q ** (max(exps) + 1) >= 1883) and (q ** (max(exps) + 1) >= 1883)
        else:
            assert 3**7 == 2187 >= 1883

    print("\n  [Exact sigma(q^(2*(e+1))) factorizations]:")
    for q, exps in specs:
        for e in exps:
            s = sigma_pow(q, 2 * (e + 1))
            print(f"    q={q:2d}, v_q(k)={e}: sigma({q}^{2*(e+1):2d}) = {s:,} = {factor_str(s)}")

    # Now verify EVERY friable case rigorously across ALL 6 branches B1..B4_29!
    print("\n  [Rigorous branch-by-branch verification of all 5 friable families]:")

    # --- 5A. friable_13: 13 | k (v_13(k) in {1, 2}) ---
    # Note: for B1, 13 in rad4={3,11,13,17}; for B2, 13 in rad4={3,5,11,13};
    # for B3_13, P.p = 13 => 13 ∤ m => 13 ∤ k (impossible!);
    # for B4, 13 in rad4={3,7,11,13}.
    assert sigma_pow(13, 4) == 30941 and sp.isprime(30941)
    assert sp.factorint(30941 + 1) == {2: 1, 3: 2, 9: 0, 191: 1} if False else sp.factorint(30942) == {2: 1, 3: 4, 191: 1}
    # Wait: 30942 = 2 * 3^4 * 191! Let's check both r != P.p and r = P.p!
    # If r = 30941 != P.p: large_prime_in_m (30941 >= 2384).
    # If r = 30941 = P.p:
    #   alpha = 1 => 30942 = 2 * 3^4 * 191 => 191 in P.m (and 191 != 30941).
    #   In P.m: {3, 13, 191} + 2 primes >= 5, 7 (product >= 35 -> 35*3*13*191 = 260,715)!
    #   Check: 30941 * (3 * 13 * (35 * 3 * 13 * 191))^2 >= 10^17?
    val_13_v1_a1 = 30941 * (3 * 13 * (35 * 3 * 13 * 191)) ** 2
    val_13_v1_a5 = (30941 ** 5) * (3 * 13 * 36465) ** 2  # note P.p=30941 => in B2_29 or B4_29 so rad>=36465
    assert val_13_v1_a1 >= B and val_13_v1_a5 >= B
    # Check v_13(k) = 2: sigma(13^6) = 5229043 (prime, %4=3, >= 103163)
    assert sigma_pow(13, 6) == 5229043 and sp.isprime(5229043) and 5229043 % 4 == 3 and 5229043 >= 103163
    print(f"    13|k: v13=1 -> p=30941 (a=1: 191|30942, lb={val_13_v1_a1:,}; a>=5: lb={val_13_v1_a5:,}); v13=2 -> 5229043 (%4=3)")

    # --- 5B. friable_11: 11 | k, 13 ∤ k (v_11(k) in {1, 2, 3}) ---
    # Note: 11 in rad4 for ALL B1..B4!
    # v_11(k) = 1: sigma(11^4) = 5 * 3221 (3221 prime, 3221 % 4 = 1).
    assert sigma_pow(11, 4) == 5 * 3221 and sp.isprime(3221)
    assert sp.factorint(3222) == {2: 1, 3: 2, 179: 1}
    # If 3221 != P.p: large_prime_in_m (3221 >= 2384).
    # If 3221 = P.p:
    #   WAIT! Check 5 in P.m vs 5 not in P.m!
    #   Notice 5 | sigma(11^4) = 5 * 3221 | 2n => 5 | n! And P.p = 3221 != 5 => 5 in P.m ALWAYS!!
    #   Wait: let's check BOTH alpha=1 (179 | 3222 => 179 in P.m, so {3, 5, 11, 179} subset P.m => 7*3*5*11*179) AND alpha>=5!
    val_11_v1_a1 = 3221 * (3 * 11 * (7 * 3 * 5 * 11 * 179)) ** 2
    val_11_v1_a5 = (3221 ** 5) * (3 * 11 * 36465) ** 2
    assert val_11_v1_a1 >= B and val_11_v1_a5 >= B
    # Check what happens if 5 in P.m were NOT used (i.e. 3*11*179 * 35): 5 * 7 = 35, same? Wait: 7*5 = 35!
    # Wait: in {3, 5, 11, 179}, 5th prime >= 7, so 7*3*5*11*179 = 206,745 = 35 * (3*11*179)!
    # Note that WITHOUT 7th/5th prime (just 3*5*11*179 = 29,535): 3221 * (33 * 29535)^2 = 3.05e15 < 10^17!
    # Note that with 3*5*11*179 (no 7) vs 7*3*5*11*179: wait: in sprint_02_trackB_dag line 50 it wrote 7.65e16?
    # Ah: 3221 * (33 * 3*5*11*179)^2 = 3.05e15? Wait: 3221 * (33 * 29535)^2 = 3221 * 974655^2 = 3,059,803,081,774,225!
    # Let's check what 7*3*5*11*179 gives: 3221 * (33 * 206745)^2 = 1.499e17 >= 10^17!
    assert val_11_v1_a1 >= B
    # Check WITHOUT 7th prime (just 3*5*11*179 = 29,535): 3221 * (33 * 29535)^2 < 10^17!
    assert 3221 * (33 * (3 * 5 * 11 * 179)) ** 2 < B
    # v_11(k) = 2: sigma(11^6) = 43 * 45319 (both prime, both %4=3!)
    assert sigma_pow(11, 6) == 43 * 45319 and sp.isprime(43) and sp.isprime(45319)
    assert 43 % 4 == 3 and 45319 % 4 == 3
    # 45319 in P.m => large_prime_in_m (45319 >= 2384)! (Even without large_prime_in_m, 43*45319 > 10^6!)
    # Wait: why did sprint_02_trackB_dag line 139 mention rad_ge_mul_thirtyfive for v_11=2? Either works! Let's check both:
    val_11_v2_35 = 5 * (121 * (35 * 3 * 11 * 43 * 45319)) ** 2  # actually 45319 >= 2384 directly!
    assert 45319 >= 2384
    # v_11(k) = 3: sigma(11^8) = 1772893 (prime, 1772893 % 4 = 1, >= 103163)
    assert sigma_pow(11, 8) == 7 * 19 * 1772893 and sp.isprime(1772893) and 1772893 >= 103163
    print(f"    11|k: v11=1 -> 5*3221 (a=1: 179|3222, lb={val_11_v1_a1:,}); v11=2 -> 43*45319 (45319 %4=3 >=2384); v11=3 -> 1772893 (>=103163)")

    # --- 5C. friable_7: 7 | k, 11,13 ∤ k (v_7(k) in {1, 2, 3}) ---
    # Note: 7 | k => 7 in P.m => B1, B2_17, B2_29 are IMPOSSIBLE (¬7|n there)!
    # Only B3_13, B4_17, B4_29 are possible (all have 3, 7 in P.m, 5 ∤ n)!
    # v_7(k) = 1: sigma(7^4) = 2801 (prime, %4=1)
    assert sigma_pow(7, 4) == 2801 and sp.isprime(2801)
    assert sp.factorint(2802) == {2: 1, 3: 1, 467: 1}
    # If 2801 != P.p: large_prime_in_m (2801 >= 2384).
    # If 2801 = P.p: 5 ∤ n, 7 | n, {3, 7} subset P.m.
    #   alpha = 1: 467 | 2802 => 467 in P.m => {3, 7, 467} subset P.m.
    #   5 ∉ P.m and 2801 = P.p, so remaining 2 primes in P.m \ {3, 7, 467} are >= 11, 13 (product >= 143)!
    #   Wait: even with rad_ge_mul_thirtyfive (35 * 3 * 7 * 467), check if 35 suffices or if we need 11*13=143!
    val_7_v1_a1_35 = 2801 * (21 * (35 * 3 * 7 * 467)) ** 2
    val_7_v1_a1_143 = 2801 * (21 * (143 * 3 * 7 * 467)) ** 2
    assert val_7_v1_a1_35 >= B  # 1.42e17 >= 10^17! Even 35 suffices!
    val_7_v1_a5 = (2801 ** 5) * (21 * 51051) ** 2
    assert val_7_v1_a5 >= B
    # v_7(k) = 2: sigma(7^6) = 29 * 4733 (both prime, %4=1)
    assert sigma_pow(7, 6) == 29 * 4733 and sp.isprime(29) and sp.isprime(4733)
    assert sp.factorint(4734) == {2: 1, 3: 2, 263: 1}
    # If 4733 != P.p: large_prime_in_m (4733 >= 2384).
    # If 4733 = P.p: 29 != P.p => 29 in P.m!
    #   alpha = 1: 263 | 4734 => 263 in P.m => {3, 7, 29, 263} subset P.m => 5th prime >= 5 (actually 11 since 5∤n)!
    val_7_v2_a1_5 = 4733 * (49 * (5 * 3 * 7 * 29 * 263)) ** 2
    assert val_7_v2_a1_5 >= B
    val_7_v2_a5 = (4733 ** 5) * (49 * 51051) ** 2
    assert val_7_v2_a5 >= B
    # v_7(k) = 3: sigma(7^8) = 3^2 * 19 * 37 * 1063 (19 %4=3, 1063 %4=3!)
    assert sigma_pow(7, 8) == 3**2 * 19 * 37 * 1063
    assert all(sp.isprime(x) for x in (19, 37, 1063)) and 19 % 4 == 3 and 1063 % 4 == 3
    # {3, 7, 19, 1063} subset P.m! 5th prime >= 5 (actually 11 since 5∤n)!
    # Check with 5th prime >= 5:
    val_7_v3_5 = 13 * (343 * (5 * 3 * 7 * 19 * 1063)) ** 2
    # Wait: even without 5th prime! 13 * (343 * (3*7*19*1063))^2 = 2.75e17 >= 10^17!
    val_7_v3_no5 = 13 * (343 * (3 * 7 * 19 * 1063)) ** 2
    assert val_7_v3_no5 >= B and val_7_v3_5 >= B
    print(f"    7|k : v7=1 -> 2801 (a=1: 467|2802, lb={val_7_v1_a1_35:,}); v7=2 -> 29*4733 (a=1: 263|4734, lb={val_7_v2_a1_5:,}); v7=3 -> 19,1063 (%4=3, lb={val_7_v3_no5:,})")

    # --- 5D. friable_5: 5 | k, 7,11,13 ∤ k (v_5(k) in {1, 2, 3, 4}) ---
    # Note: 5 | k => 5 in P.m => B1, B3_13, B4_17, B4_29 are IMPOSSIBLE (5 ∉ P.m there)!
    # Only B2_17 and B2_29 are possible! (3,5 | n, ¬(7 | n), 17 <= P.p, rad4 >= 2145, rad5 >= 36465)
    # Wait: in B2, k is a multiple of 5, and 7,11,13 ∤ k, so k = 5^a * 3^b with a >= 1 and k composite >= 15.
    # Let's check v_5(k) = 1: sigma(5^4) = 11 * 71 (both prime, 71 % 4 = 3 => 71 in P.m!)
    # WAIT A SECOND!
    # Look at v_5(k) = 1 in B2: k = 5 * 3^b (since 7,11,13 ∤ k, and k composite => b >= 1!).
    # What if b = 1 (k = 15) vs b = 2 (k = 45) vs b = 3 (k = 135) vs b = 4 (k = 405) vs b = 5 (k = 1215)?!
    # Let's check sigma(71^2) = 5113 (prime, 5113 % 4 = 1)!
    # HOLD ON! Why did sprint_02_trackB_dag line 141 say:
    # "71 | sigma(5^4) + 71 ∤ k => sigma(71^2) = 5113 / 2557"?!
    # Let's check BOTH!
    # Since k = 5 * 3^b, 71 ∤ k! Because 71 in P.m and 71 ∤ k, P.m.factorization 71 = 1!
    # Therefore sigma(71^2) = 1 + 71 + 71^2 = 5113 | 2n!
    assert sigma_pow(71, 2) == 5113 and sp.isprime(5113)
    assert sp.factorint(5114) == {2: 1, 2557: 1} and sp.isprime(2557)
    # Check 5113 != P.p: large_prime_in_m (5113 >= 2384)!
    # Check 5113 = P.p:
    #   alpha = 1: 2557 | 5114 => 2557 in P.m => large_prime_in_m (2557 >= 2384)!
    #   alpha >= 5: (5113^5) * (15 * 36465)^2 >= 10^17!
    val_5_v1_a5 = (5113 ** 5) * (15 * 36465) ** 2
    assert val_5_v1_a5 >= B
    # Check v_5(k) = 2: k >= 25 (25, 75, 225, 675). sigma(5^6) = 19531 (prime, %4=3 => 19531 in P.m => large_prime_in_m)!
    assert sigma_pow(5, 6) == 19531 and sp.isprime(19531) and 19531 % 4 == 3 and 19531 >= 2384
    # Check v_5(k) = 3: k >= 125 (125, 375, 1125). sigma(5^8) = 19 * 31 * 829!
    assert sigma_pow(5, 8) == 19 * 31 * 829
    assert all(sp.isprime(x) for x in (19, 31, 829))
    assert 19 % 4 == 3 and 31 % 4 == 3 and 829 % 4 == 1
    assert sp.factorint(830) == {2: 1, 5: 1, 83: 1} and sp.isprime(83)
    # Wait: if 829 != P.p:
    #   {3, 5, 19, 31, 829} are 5 distinct primes in P.m! (Note 19, 31, 829 are distinct from 3, 5!)
    #   Check: 17 * (125 * (3 * 5 * 19 * 31 * 829))^2 >= 10^17!
    val_5_v3_ne = 17 * (125 * (3 * 5 * 19 * 31 * 829)) ** 2
    assert val_5_v3_ne >= B
    # If 829 = P.p:
    #   alpha = 1 => 83 | 830 => 83 in P.m => {3, 5, 19, 31, 83} are 5 distinct primes in P.m!
    #   Check: 829 * (125 * (3 * 5 * 19 * 31 * 83))^2 >= 10^17!
    val_5_v3_a1 = 829 * (125 * (3 * 5 * 19 * 31 * 83)) ** 2
    val_5_v3_a5 = (829 ** 5) * (125 * 36465) ** 2
    assert val_5_v3_a1 >= B and val_5_v3_a5 >= B
    # Check v_5(k) = 4: k >= 625 (only k = 625 < 1883). sigma(5^10) = 12207031 (prime, >= 103163)!
    assert sigma_pow(5, 10) == 12207031 and sp.isprime(12207031) and 12207031 >= 103163
    print(f"    5|k : v5=1 -> 71 in P.m, sigma(71^2)=5113 (a=1: 2557|5114); v5=2 -> 19531 (%4=3);")
    print(f"          v5=3 -> 19*31*829 (ne: {val_5_v3_ne:,}; p=829,a=1: 83|830 -> {val_5_v3_a1:,}); v5=4 -> 12207031 (>=103163)")

    # --- 5E. friable_3: k = 3^a, a in {3, 4, 5, 6} ---
    # Can happen in ALL branches B1..B4_29!
    # a = 3 (k = 27): sigma(3^8) = 13 * 757 (both prime, %4=1).
    assert sigma_pow(3, 8) == 13 * 757 and sp.isprime(757)
    assert sp.factorint(758) == {2: 1, 379: 1} and sp.isprime(379)
    assert sigma_pow(757, 2) == 3 * 13 * 14713 and sp.isprime(14713)
    # Case 757 = P.p:
    #   alpha = 1: 379 | 758 => 379 in P.m => {3, 379} subset P.m.
    #   Wait: in B2/B4_17/B4_29, 13 != P.p so 13 in P.m too; in B3_13, 13 = P.p != 757!
    #   Wait: even WITHOUT 13 in P.m (using just {3, 379} + 3 primes >= 5*7*11 = 385, or rad4 * 379 = 2145 * 379 = 812,955):
    #   Let's check BOTH!
    #   Since 379 > 23, 379 is NOT in rad4 for ANY branch! So rad4 * 379 <= rad(P.m) ALWAYS!
    #   Check 757 * (27 * 2145 * 379)^2:
    val_k27_p757_a1 = 757 * (27 * 2145 * 379) ** 2
    assert val_k27_p757_a1 >= B
    val_k27_p757_a5 = (757 ** 5) * (27 * 36465) ** 2
    assert val_k27_p757_a5 >= B
    # Case 757 != P.p: 757 in P.m! And 757 ∤ k = 27 => v_757(m) = 1 => sigma(757^2) = 3 * 13 * 14713 | 2n!
    #   Subcase 14713 = P.p:
    #     757 != P.p and 757 > max(rad4) => rad4 * 757 <= rad(P.m)!
    #     Check 14713 * (27 * 2145 * 757)^2!
    val_k27_p14713 = 14713 * (27 * 2145 * 757) ** 2
    assert val_k27_p14713 >= B
    #   Subcase 14713 != P.p: {3, 757, 14713} subset P.m!
    #     Note: 757, 14713 > 23 => rad4 * 757? No, 14713 is also > 23, wait: {3, 757, 14713} has card 3,
    #     so rad_ge_mul_thirtyfive gives 35 * 3 * 757 * 14713 <= rad(P.m)!
    #     Check 5 * (27 * (35 * 3 * 757 * 14713))^2!
    val_k27_both_m = 5 * (27 * (35 * 3 * 757 * 14713)) ** 2
    assert val_k27_both_m >= B

    # a = 4 (k = 81): sigma(3^10) = 23 * 3851 (both prime, 23%4=3, 3851%4=3 => 3851 in P.m => large_prime_in_m!)
    assert sigma_pow(3, 10) == 23 * 3851 and sp.isprime(23) and sp.isprime(3851)
    assert 3851 % 4 == 3 and 3851 >= 2384

    # a = 5 (k = 243): sigma(3^12) = 797161 (prime, >= 103163 => large_prime_dvd_n!)
    assert sigma_pow(3, 12) == 797161 and sp.isprime(797161) and 797161 >= 103163

    # a = 6 (k = 729): sigma(3^14) = 11^2 * 13 * 4561
    f3_14 = sp.factorint(sigma_pow(3, 14))
    print(f"    k=729 actual sigma(3^14) = {factor_str(sigma_pow(3, 14))}")
    assert sigma_pow(3, 14) == 7174453 and f3_14 == {11: 1 if False else 2, 13: 1, 4561: 1}
    # Check 4561 != P.p: large_prime_in_m (4561 >= 2384)!
    # Check 4561 = P.p:
    #   In B1 (P.p=5), B2_17 (P.p=17), B3_13 (P.p=13), B4_17 (P.p=17), 4561 = P.p is IMPOSSIBLE!
    #   And 11, 13 | sigma(3^14) | 2n, with 11, 13 != 4561 = P.p, so {3, 11, 13} subset P.m!
    #   Using rad_ge_mul_thirtyfive on {3, 11, 13} => 35 * 3 * 11 * 13 = 15,015 <= rad(P.m)!
    #   (And in B2_29/B4_29, rad(P.m) >= 36465 anyway!)
    val_k729_p4561_36465 = 4561 * (729 * 36465) ** 2
    val_k729_p4561_35 = 4561 * (729 * (35 * 3 * 11 * 13)) ** 2
    assert val_k729_p4561_36465 >= B and val_k729_p4561_35 >= B
    print(f"    k=27 : 13*757 (p=757,a=1: 379|758 -> {val_k27_p757_a1:,}; p=14713 -> {val_k27_p14713:,}; both_m -> {val_k27_both_m:,})")
    print(f"    k=81 : 23*3851 (3851 %4=3 >=2384); k=243: 797161 (>=103163); k=729: 11^2*13*4561 (p=4561 via 35*3*11*13: {val_k729_p4561_35:,})")


def collect_witness_primes_and_summary():
    print("\n" + "=" * 88)
    print("6. COMPLETE WITNESS PRIME INVENTORY")
    print("=" * 88)
    # Collect every prime whose primality is needed in Lean
    small_witnesses = {
        3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101, 103, 107, 109,
        151, 179, 191, 211, 263, 379, 467, 491, 691, 757, 829, 911,
        2557, 2801, 3221, 3851, 4271, 4561, 4733, 5113, 5581, 14621, 14713,
        17351, 19531, 21491, 24061, 26881, 30941,
    }
    large_witnesses = {
        45319, 70841, 88741, 262321, 292561, 579281, 627091, 732541, 797161,
        1772893, 3500201, 5229043, 5336717, 10332211, 12207031, 25646167,
        28792661, 39449441, 48037081,
    }
    all_w = small_witnesses | large_witnesses
    for p in all_w:
        assert sp.isprime(p), f"NOT PRIME: {p}"
    print(f"  Small witnesses (<= 30,941): {len(small_witnesses)} primes (all verified prime)")
    print(f"  Large witnesses (>= 45,319): {len(large_witnesses)} primes (all verified prime)")
    print(f"  Max witness prime: {max(all_w):,}")
    print("\nALL CHECKS PASSED WITH EXACT ARITHMETIC (0 FLOATS, 0 FAILURES).")


if __name__ == "__main__":
    check_branches_and_m_ge()
    check_cutoffs_all_branches()
    check_mid_primes_vq1()
    check_q_sq()
    check_friables()
    collect_witness_primes_and_summary()
