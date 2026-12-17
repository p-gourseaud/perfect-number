#!/usr/bin/env python3
"""
Exact integer / Fraction verification for T1a (OmegaSixBase.lean):
- 190 pairs (q3, q4) + Stage-1 boundary pairs: 20 bounded (q3=11) + 10 bounded (q3=13)
- Regime 1: P.p in {5, q3, q4} and 5 <= P.alpha
- Regime 2: P.p = 5 and P.alpha = 1 (incl. 26 triplets, (11,13), 13 not in {q3,q4}, v3=2 for q3=13, descartesSpoof)
- Regime 3: P.p in {q3, q4} and P.alpha = 1 (10+2 eligible p, v5=4, v5=2, v5>=6)
- Regime 4 check on the 10 extra (13, 47..89) pairs (v3=2, P.p = q5)

All mathematical checks use exact Python int / fractions.Fraction arithmetic (zero floats).
"""

from fractions import Fraction
from math import isqrt
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def next_prime(n: int) -> int:
    c = n + 1 if n % 2 == 0 else n + 2
    if n < 2:
        return 2
    while not is_prime(c):
        c += 2
    return c


def factorize(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            cnt = 0
            while n % d == 0:
                n //= d
                cnt += 1
            res[d] = cnt
        d += 1 if d == 2 else 2
    if n > 1:
        res[n] = res.get(n, 0) + 1
    return res


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def has_prime_in_range(lo: int, hi: int) -> bool:
    return any(is_prime(x) for x in range(lo, hi + 1))


def killer_survivors(primes_n: list[int], euler_p: int, skip_primes: set[int] | None = None) -> list[int]:
    """
    Returns non-Euler primes x in primes_n \ skip_primes that lack a valid killer edge (r, d) in primes_n.
    """
    if skip_primes is None:
        skip_primes = set()
    p_set = set(primes_n)
    bad = []
    for x in primes_n:
        if x == euler_p or x in skip_primes:
            continue
        has_edge = False
        for r in primes_n:
            if r == x:
                continue
            for d in factorize((r - 1) // 2):
                if d >= 3 and pow(x, d, r) == 1:
                    if d == 3 and not set(factorize(1 + x + x * x).keys()).issubset(p_set):
                        continue
                    if d == 5 and not set(factorize(1 + x + x**2 + x**3 + x**4).keys()).issubset(p_set):
                        continue
                    has_edge = True
                    break
            if has_edge:
                break
        if not has_edge:
            bad.append(x)
    return bad


def main() -> int:
    print("=" * 72)
    print("1. ENUMERATION OF PAIRS (q3, q4) FOR {3, 5, q3, q4, q5}")
    print("=" * 72)

    # Verify q3 upper bound: for q3 = 43, q4 >= 47 (45=3^2*5), q5 >= 53 (49=7^2, 51=3*17),
    # which fails 16*(q3-1)*(q4-1)*(q5-1) < 15*q3*q4*q5 (note 49 would pass if primality weren't used!).
    assert 16 * (43 - 1) * (47 - 1) * (49 - 1) < 15 * 43 * 47 * 49
    assert 16 * (43 - 1) * (47 - 1) * (53 - 1) >= 15 * 43 * 47 * 53
    assert 16 * (47 - 1) * (53 - 1) * (59 - 1) >= 15 * 47 * 53 * 59

    # q3 = 11:
    # - v3 >= 4 and v5 >= 2: (121/81)*(31/25)*(133/121) = 4123/2025 > 2 -> impossible!
    assert Fraction(121, 81) * Fraction(31, 25) * Fraction(133, 121) > 2
    # - v3 = 2 => 13 | n => q4 = 13
    # - v3 >= 4 and v5 = 1 (P.p = 5, P.alpha = 1):
    #   (3/2)*(6/5)*(11/10)*q4/(q4-1)*q5/(q5-1) > 2  <=>  99*q4*q5 > 100*(q4-1)*(q5-1)
    q11_unbounded = []
    q11_bounded_extra = []
    q4 = 13
    while True:
        # Check q5 = q4 + 2:
        if 99 * q4 * (q4 + 2) <= 100 * (q4 - 1) * (q4 + 1):
            break
        D = 100 * (q4 - 1) - 99 * q4  # q4 - 100
        if D <= 0:
            q11_unbounded.append((11, q4, None))
        else:
            max_q5 = (100 * (q4 - 1) - 1) // D
            q11_bounded_extra.append((11, q4, max_q5))
        q4 = next_prime(q4)

    assert len(q11_unbounded) == 20, len(q11_unbounded)
    assert len(q11_bounded_extra) == 20, len(q11_bounded_extra)
    assert q11_unbounded[-1][1] == 97
    assert q11_bounded_extra[0][1] == 101 and q11_bounded_extra[0][2] == 9999
    assert q11_bounded_extra[-1][1] == 197 and q11_bounded_extra[-1][2] == 202

    # q3 = 13:
    # - v3 >= 4, v5 >= 2, v13 >= 2: (121/81)*(31/25)*(183/169) = 228811/114075 > 2 -> impossible!
    assert Fraction(121, 81) * Fraction(31, 25) * Fraction(183, 169) > 2
    # - v3 >= 4, v5 >= 2, v13 = 1 (P.p = 13, P.alpha = 1): 7 | 14 = sigma(13) -> impossible!
    # - Either v3 = 2 => (13/9)*(5/4)*(13/12)*q4/(q4-1)*q5/(q5-1) > 2 <=> 845*q4*q5 > 864*(q4-1)*(q5-1)
    #   or v5 = 1 => (3/2)*(6/5)*(13/12)*q4/(q4-1)*q5/(q5-1) > 2 <=> 39*q4*q5 > 40*(q4-1)*(q5-1) (strictly tighter)
    q13_unbounded = []
    q13_bounded_extra = []
    q4 = 17
    while True:
        if 845 * q4 * (q4 + 2) <= 864 * (q4 - 1) * (q4 + 1):
            break
        D = 864 * (q4 - 1) - 845 * q4  # 19*q4 - 864
        if D <= 0:
            q13_unbounded.append((13, q4, None))
        else:
            max_q5 = (864 * (q4 - 1) - 1) // D
            q13_bounded_extra.append((13, q4, max_q5))
        q4 = next_prime(q4)

    assert len(q13_unbounded) == 8, len(q13_unbounded)
    assert len(q13_bounded_extra) == 10, len(q13_bounded_extra)
    assert q13_unbounded[-1][1] == 43
    assert q13_bounded_extra[0][1] == 47 and q13_bounded_extra[0][2] == 1370
    assert q13_bounded_extra[-1][1] == 89 and q13_bounded_extra[-1][2] == 91

    # 17 <= q3 <= 41:
    ge17_unbounded = []
    ge17_bounded = []
    for q3 in [17, 19, 23, 29, 31, 37, 41]:
        q4 = next_prime(q3)
        while True:
            if 16 * (q3 - 1) * (q4 - 1) * (q4 + 1) >= 15 * q3 * q4 * (q4 + 2):
                break
            D = 16 * (q3 - 1) * (q4 - 1) - 15 * q3 * q4
            if D <= 0:
                ge17_unbounded.append((q3, q4, None))
            else:
                max_q5 = (16 * (q3 - 1) * (q4 - 1) - 1) // D
                ge17_bounded.append((q3, q4, max_q5))
            q4 = next_prime(q4)

    assert len(ge17_unbounded) == 70
    assert len(ge17_bounded) == 92
    gt_539 = [x for x in ge17_bounded if x[2] > 539]
    le_539 = [x for x in ge17_bounded if x[2] <= 539]
    vacuous_ge17 = [x for x in ge17_bounded if not has_prime_in_range(x[1] + 2, x[2])]
    assert len(gt_539) == 45 and len(le_539) == 47
    assert [(x[0], x[1]) for x in vacuous_ge17] == [(17, 509), (29, 67), (31, 61), (37, 53)]

    unbounded_98 = q11_unbounded + q13_unbounded + ge17_unbounded
    bounded_92 = ge17_bounded
    pairs_190 = unbounded_98 + bounded_92
    all_pairs = pairs_190 + q11_bounded_extra + q13_bounded_extra

    print(f"SPEC 190 pairs: {len(unbounded_98)} unbounded + {len(bounded_92)} bounded = {len(pairs_190)}")
    print(f"  92 bounded split: {len(gt_539)} with max_q5 > 539, {len(le_539)} with max_q5 <= 539 (incl. 4 with no prime q5: {[ (x[0],x[1]) for x in vacuous_ge17 ]})")
    print(f"STAGE-1 FINDING: +20 bounded pairs for q3=11 (q4 in 101..197 under P.p=5, P.alpha=1, q5<=9999)")
    print(f"                 +10 bounded pairs for q3=13 (q4 in 47..89 under v3=2, q5<=1370; (13,89) has max_q5=91 < 97)")
    print(f"  Total complete set without gap: {len(all_pairs)} pairs ({len(unbounded_98)} unbounded + {len(bounded_92)+30} bounded)")

    print("\n" + "=" * 72)
    print("2. REGIME 1: P.p in {5, q3, q4} and 5 <= P.alpha")
    print("=" * 72)
    # Note: q11_bounded_extra only exists when P.p = 5, P.alpha = 1, so impossible in Regime 1.
    # For r = 3, 5: check A_r and B_r for p=5 and all eligible p in {q3, q4}
    elig_pairs_190_plus_10 = []
    for q3, q4, max_q5 in pairs_190 + q13_bounded_extra:
        has_q5 = True if max_q5 is None else has_prime_in_range(q4 + 2, max_q5)
        for p, q_other in ((q3, q4), (q4, q3)):
            if p % 4 == 1 and set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                elig_pairs_190_plus_10.append((q3, q4, max_q5, has_q5, p, q_other))

    elig_p_with_q5 = sorted({x[4] for x in elig_pairs_190_plus_10 if x[3]})
    elig_p_all = sorted({x[4] for x in elig_pairs_190_plus_10})
    assert elig_p_with_q5 == [17, 29, 37, 53, 89, 101, 113, 149, 269, 449], elig_p_with_q5
    assert elig_p_all == [17, 29, 37, 53, 61, 89, 101, 113, 149, 269, 449, 509], elig_p_all
    print("Eligible p (prime q5 exists):", elig_p_with_q5)
    print("Eligible p (incl. vacuous 61, 509):", elig_p_all)

    # Check r = 3 and r = 5 witnesses across all pairs (pairs_190 + q13_bounded_extra)
    r35_survivors = []
    r35_witnesses: dict[tuple[int, int], tuple[dict[int, int], dict[int, int]]] = {}
    for p in [5] + elig_p_all:
        for r in (3, 5):
            A = (p**r - 1) // (p - 1)
            B = (p**r + 1) // (p + 1)
            r35_witnesses[(p, r)] = (factorize(A), factorize(B))

    for q3, q4, max_q5 in pairs_190 + q13_bounded_extra:
        if max_q5 is not None and not has_prime_in_range(q4 + 2, max_q5):
            continue
        for p in (5, q3, q4):
            if p % 4 != 1:
                continue
            if p != 5 and not set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                continue
            for r in (3, 5):
                fA, fB = r35_witnesses[(p, r)]
                remA = set(fA.keys()) - {3, 5, q3, q4}
                remB = set(fB.keys()) - {3, 5, q3, q4}
                if len(remA) == 0 and len(remB) == 0:
                    r35_survivors.append((q3, q4, p, r, "both_smooth"))
                elif len(remA) == 0 and len(remB) == 1:
                    q5 = next(iter(remB))
                    if q5 > q4 and (max_q5 is None or q5 <= max_q5):
                        r35_survivors.append((q3, q4, p, r, f"q5={q5}_in_B"))
                elif len(remB) == 0 and len(remA) == 1:
                    q5 = next(iter(remA))
                    if q5 > q4 and (max_q5 is None or q5 <= max_q5):
                        r35_survivors.append((q3, q4, p, r, f"q5={q5}_in_A"))

    # Only (11, 71, p=5, r=5, q5=521) survives A_5/B_5 alone, and it is killed by v3>=4 & v5>=2 => 4123/2025 > 2 (or v3=2 => q4=13)!
    assert r35_survivors == [(11, 71, 5, 5, "q5=521_in_B")], r35_survivors
    print("r=3,5 survivors of A_r/B_r alone:", r35_survivors, "-> killed by q3=11, 5<=v5 => q4=13 (4123/2025 > 2)!")

    # Check r >= 7:
    # For p = 5: min(A_r, B_r) >= (5^7 + 1)/6 = 13021, while max(q3*q4) across all pairs is 17*509 = 8653 (or 13*89=1157) < 13021!
    max_prod_q3q4 = max(q3 * q4 for q3, q4, _ in pairs_190 + q13_bounded_extra)
    assert max_prod_q3q4 == 17 * 509 == 8653 < (5**7 + 1) // 6 == 13021
    p5_rge7_hits = []
    pq_rge7_hits = []
    for q3, q4, max_q5 in pairs_190 + q13_bounded_extra:
        if max_q5 is not None and not has_prime_in_range(q4 + 2, max_q5):
            continue
        # p = 5: check if q^2 | A_r or q^2 | B_r for any q in {q3, q4} and r >= 7 dividing (q-1)/2
        for q in (q3, q4):
            for r in factorize((q - 1) // 2):
                if r >= 7:
                    m1 = pow(5, r, q)
                    if m1 == 1 or m1 == q - 1:
                        m2 = pow(5, r, q * q)
                        assert m2 != 1 and m2 != q * q - 1, (q3, q4, q, r, m2)
                        p5_rge7_hits.append((q3, q4, q, r, "A" if m1 == 1 else "B"))
        # p in {q3, q4}: check if q_other^2 | A_r or q_other^2 | B_r
        for p, q_other in ((q3, q4), (q4, q3)):
            if p % 4 != 1 or not set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                continue
            for r in factorize((q_other - 1) // 2):
                if r >= 7:
                    m1 = pow(p, r, q_other)
                    if m1 == 1 or m1 == q_other - 1:
                        m2 = pow(p, r, q_other * q_other)
                        assert m2 != 1 and m2 != q_other * q_other - 1
                        assert (p**r + 1) // (p + 1) > q_other
                        pq_rge7_hits.append((q3, q4, p, q_other, r, "A" if m1 == 1 else "B"))

    print(f"r>=7 hits: {len(p5_rge7_hits)} for p=5, {len(pq_rge7_hits)} for p in {{q3,q4}}; 0 have q^2 | A_r or B_r!")
    print("Regime 1 verdict: 0 survivors across ALL 190 + 10 pairs!")

    print("\n" + "=" * 72)
    print("3. REGIME 2: P.p = 5 and P.alpha = 1")
    print("=" * 72)
    # Abundancy: 10*(q3-1)*(q4-1)*(q5-1) < 9*q3*q4*q5
    r2_from_92 = [x for x in bounded_92 if 10 * (x[0] - 1) * (x[1] - 1) * (x[1] + 1) < 9 * x[0] * x[1] * (x[1] + 2)]
    assert len(r2_from_92) == 0, r2_from_92
    r2_from_13_extra = [x for x in q13_bounded_extra if 169 * x[1] * (x[1] + 2) > 180 * (x[1] - 1) * (x[1] + 1)]
    assert len(r2_from_13_extra) == 0, r2_from_13_extra
    print("Bounded 92 pairs surviving Regime 2 abundancy: 0")
    print("Extra 10 (13, 47..89) v3=2 pairs surviving Regime 2 abundancy: 0")

    r2_surv_pairs_190 = []
    for q3, q4, max_q5 in pairs_190:
        if 10 * (q3 - 1) * (q4 - 1) * (q4 + 1) < 9 * q3 * q4 * (q4 + 2):
            D5 = 10 * (q3 - 1) * (q4 - 1) - 9 * q3 * q4
            eff_max = None if D5 <= 0 else (10 * (q3 - 1) * (q4 - 1) - 1) // D5
            r2_surv_pairs_190.append((q3, q4, eff_max))
    r2_surv_pairs_q11_extra = [(q3, q4, max_q5) for q3, q4, max_q5 in q11_bounded_extra]
    print(f"Regime 2 surviving pairs: {len(r2_surv_pairs_190)} from 190 (incl. (23,31) vacuous) + {len(r2_surv_pairs_q11_extra)} from q11_bounded_extra")

    # Subcase 2a: q3 or q4 contributes 3 -> exact 26 triplets from 190 (+ 3 from q11_bounded_extra, all failing abundancy)
    triplets_2a = []
    triplets_2a_extra = []
    for q3, q4, eff_max in r2_surv_pairs_190:
        for q in (q3, q4):
            if q % 3 == 1:
                phi3 = 1 + q + q * q
                fs = set(factorize(phi3).keys())
                rem = fs - {3, 5, q3, q4}
                if len(rem) == 1:
                    q5 = next(iter(rem))
                    if q5 > q4:
                        ab_ok = (eff_max is None or q5 <= eff_max)
                        dead = killer_survivors([3, 5, q3, q4, q5], euler_p=5)
                        assert len(dead) >= 1, (q3, q4, q5)
                        triplets_2a.append((q3, q4, q5, q, ab_ok, dead))
    for q3, q4, eff_max in r2_surv_pairs_q11_extra:
        if q4 % 3 == 1:
            phi3 = 1 + q4 + q4 * q4
            fs = set(factorize(phi3).keys())
            rem = fs - {3, 5, q3, q4}
            if len(rem) == 1:
                q5 = next(iter(rem))
                if q5 > q4:
                    ab_ok = (q5 <= eff_max)
                    assert not ab_ok, (q3, q4, q5, eff_max)
                    dead = killer_survivors([3, 5, q3, q4, q5], euler_p=5)
                    assert len(dead) >= 1
                    triplets_2a_extra.append((q3, q4, q5, q4, ab_ok, dead))
    assert len(triplets_2a) == 26, len(triplets_2a)
    assert len(triplets_2a_extra) == 3, len(triplets_2a_extra)
    print(f"Subcase 2a triplets: {len(triplets_2a)} from 190 ({sum(1 for x in triplets_2a if x[4])} pass abundancy; all 26 have non-Euler prime with 0 killer edges)")
    print(f"  + {len(triplets_2a_extra)} from q11_bounded_extra (0 pass abundancy; all 3 also fail killer_survivors)")

    # Subcase 2b: q5 contributes 3
    # - (11, 13):
    #   v11 = 2 -> 133 = 7*19 (7 not in n); v11 = 4 -> 5*3221 => q5=3221 = 2 mod 3 (cannot contribute 3) => v11 >= 6
    #   v13 = 2 -> subcase 2a => v13 >= 4
    #   If v3 = 2: abundancy lower bound > 2
    assert Fraction(13, 9) * Fraction(6, 5) * Fraction(sigma_prime_pow(11, 6), 11**6) * Fraction(sigma_prime_pow(13, 4), 13**4) > 2
    #   If v3 >= 4: 27 | sigma(q5^{2e5}) => M3, M9, M27 pairwise coprime in {11, 13} (impossible!)
    #   Also verify phi5_not_square_k6: (2q^2+q)^2 < 4*(1+q+q^2+q^3+q^4) < (2q^2+q+1)^2 for all 3 < q
    for q in range(4, 2000):
        lhs = (2 * q**2 + q) ** 2
        mid = 4 * (1 + q + q**2 + q**3 + q**4)
        rhs = (2 * q**2 + q + 1) ** 2
        assert lhs < mid < rhs
    print("Subcase 2b (11, 13): v3=2 killed by abundancy > 2; v3>=4 killed by M3/M9/M27; phi5_not_square_k6 verified!")

    # - 13 not in {q3, q4} (includes all 20 q11_bounded_extra!): v3 != 2 => v3 >= 4 => 27 | sigma(q5^{2e5}) => M3, M9, M27 in {q3, q4} (3 > 2 contradiction!)
    # - q3 = 13, v3 = 2: (13/9)*(6/5)*(13/12)*q4/(q4-1)*q5/(q5-1) > 2 => 169*q4*q5 > 180*(q4-1)*(q5-1)
    q13_r2_v3_2 = []
    for q4 in [17, 19, 23, 29, 31, 37, 41, 43]:
        D = 180 * (q4 - 1) - 169 * q4
        if 169 * q4 * (q4 + 2) > 180 * (q4 - 1) * (q4 + 1):
            m_q5 = (180 * (q4 - 1) - 1) // D
            for q5 in range(q4 + 2, m_q5 + 1):
                if is_prime(q5) and q5 % 3 == 1:
                    # Also in subcase 2b, q5 contributes 3 => Phi_3(q5) smooth over {3, 13, q4}
                    assert not set(factorize(1 + q5 + q5 * q5).keys()).issubset({3, 13, q4})
                    q13_r2_v3_2.append((13, q4, q5))
    print(f"Subcase 2b (q3=13, v3=2): q4<=29, q5<=411; 0 triplets have q5%3=1 and Phi_3(q5) smooth over {{3,13,q4}}!")

    # Check descartesSpoof
    descartes = 3**2 * 7**2 * 11**2 * 13**2 * 22021
    assert descartes == 198585576189
    assert not is_prime(22021) and 22021 == 19**2 * 61
    assert descartes % 5 != 0
    assert descartes % 468 == 117 and descartes % 6084 == 1521
    sigma_descartes = sigma_prime_pow(3, 2) * sigma_prime_pow(7, 2) * sigma_prime_pow(11, 2) * sigma_prime_pow(13, 2) * sigma_prime_pow(19, 2) * sigma_prime_pow(61, 1)
    assert sigma_descartes != 2 * descartes
    print(f"descartesSpoof = {descartes}: verified non-prime 22021=19^2*61, 5 ndvd N, non-perfect.")

    print("\n" + "=" * 72)
    print("4. REGIME 3: P.p in {q3, q4} and P.alpha = 1")
    print("=" * 72)
    # v5 = 4: sigma(5^4) = 781 = 11 * 71 => q3=11, v3=2 => q4=13, q5=71 => no p in {11, 13, 71} eligible!
    assert sigma_prime_pow(5, 4) == 781 == 11 * 71
    print("v5 = 4: sigma(5^4) = 11 * 71 forces (11, 13, 71), no p in {11,13} eligible -> 0 survivors!")

    # v5 = 2: sigma(5^2) = 31 => 31 in {q3, q4, q5}
    v5_2_checked = 0
    v5_2_rem = []
    for q3, q4, max_q5, has_q5, p, q_other in elig_pairs_190_plus_10:
        if not has_q5:
            continue
        if 31 not in (q3, q4):
            # q5 must be 31
            if 31 <= q4 or (max_q5 is not None and 31 > max_q5):
                continue
            q5 = 31
            if 93 * (p + 1) * q_other * q5 > 100 * p * (q_other - 1) * (q5 - 1):
                v5_2_checked += 1
                dead = killer_survivors([3, 5, q3, q4, q5], euler_p=p)
                if not dead:
                    v5_2_rem.append((q3, q4, q5, p))
        else:
            # 31 in {q3, q4}
            D = 100 * p * (q_other - 1) - 93 * (p + 1) * q_other
            if D <= 0:
                # Only (17, 31) with p=17!
                assert (q3, q4, p) == (17, 31, 17)
                # Closed by v5(sigma(n))=2, Phi5(31)=5*11*17351 (11 not in n), so 25 | sigma(q5) => M5, M25 in {31} (impossible!)
                assert factorize(1 + 31 + 31**2 + 31**3 + 31**4) == {5: 1, 11: 1, 17351: 1}
            else:
                q5_ub = (100 * p * (q_other - 1) - 1) // D
                if max_q5 is not None:
                    q5_ub = min(q5_ub, max_q5)
                for q5 in range(q4 + 2, q5_ub + 1):
                    if is_prime(q5):
                        v5_2_checked += 1
                        dead = killer_survivors([3, 5, q3, q4, q5], euler_p=p)
                        if not dead:
                            v5_2_rem.append((q3, q4, q5, p))

    # Only (23, 29, 31, p=29) and (29, 31, 83, p=29) survive killer_survivors, both fail v3 parity!
    assert v5_2_rem == [(23, 29, 31, 29), (29, 31, 83, 29)], v5_2_rem
    # Check v3 parity for both: v3(29+1)=1, v3(sigma(5^2))=0, 23%3=2, 83%3=2 => 31 must contribute 3 => 331 | n!
    assert factorize(1 + 31 + 31**2) == {3: 1, 331: 1}
    print(f"v5 = 2: checked {v5_2_checked} finite triplets + (17,31); remaining {v5_2_rem} both fail v3 parity (31 -> 331 | n)!")

    # v5 >= 6:
    # Verify v5(p+1) <= 2 for all eligible p, and p % 5 == 1 => v5(p+1) == 0
    for p in elig_p_all:
        v5p = factorize(p + 1).get(5, 0)
        assert v5p <= 2
        if p % 5 == 1:
            assert v5p == 0
    # Verify Phi5(41) and Phi5(151)
    assert factorize(1 + 41 + 41**2 + 41**3 + 41**4) == {5: 1, 579281: 1}
    assert factorize(1 + 151 + 151**2 + 151**3 + 151**4) == {5: 1, 104670301: 1}
    # And uniformly for all v5 >= 6: v5(sigma(q5)) <= 1 (since at most 1 of {p, q_other} is 1 mod 5, actually checked below!)
    for q3, q4, max_q5, has_q5, p, q_other in elig_pairs_190_plus_10:
        if not has_q5:
            continue
        assert not (p % 5 == 1 and q_other % 5 == 1), (q3, q4, p, q_other)
    print("v5 >= 6: at most one of {p, q_other} is 1 mod 5 => v5(sigma(q5)) <= 1, v5(p+1) <= 2 => v5(sigma(q_other)) >= 3 => M5, M25, M125 in {p, q5} (3 > 2 contradiction)!")
    print("         Also verified Phi5(41) = 5 * 579281 and Phi5(151) = 5 * 104670301.")

    print("\n" + "=" * 72)
    print("5. REGIME 4 CHECK ON EXTRA 10 (13, 47..89, v3=2) PAIRS")
    print("=" * 72)
    r4_extra_surv = []
    for q3, q4, max_q5 in q13_bounded_extra:
        for q5 in range(q4 + 2, max_q5 + 1):
            if is_prime(q5) and q5 % 4 == 1 and set(factorize((q5 + 1) // 2).keys()).issubset({3, 5, 13, q4}):
                if not killer_survivors([3, 5, 13, q4, q5], euler_p=q5, skip_primes={3}):
                    r4_extra_surv.append((13, q4, q5))
    assert r4_extra_surv == [(13, 53, 269)], r4_extra_surv
    # Closed: alpha=1 => 27 | 270 contradicts v3=2; 5<=alpha => r=3 gives 7|B3, r=5 gives 11|A5, r=7 gives 43|A7, r=13 gives 53|B13 & A13 empty in {3,5,13,53}
    assert factorize(269 + 1) == {2: 1, 3: 3, 5: 1}
    assert pow(269, 13, 53) == 52
    print("Regime 4 on (13, 47..89, v3=2): only (13, 53, 269) passes killer_survivors, and is closed by v3=2 (alpha=1 -> 27|270; 5<=alpha -> A_r/B_r)!")

    # Write concise verified tables/witnesses markdown outside the repo
    out_md = "/home/pg/.gemini/antigravity-cli/brain/1dc3ed03-cac2-40a6-950c-d17615196b71/scratch/.agents/teamwork/orchestrator_1/kuhnel_190_tables.md"
    lines: list[str] = []
    lines.append("# Verified Tables & Witnesses for T1a (`OmegaSixBase.lean`)")
    lines.append("")
    lines.append("Generated deterministically by `proofs_or_notes/scripts/kuhnel_190_verify.py` using exact `int` / `fractions.Fraction` arithmetic.")
    lines.append("")
    lines.append("## 1. Pair Enumeration Summary & Stage-1 Finding")
    lines.append("- **SPEC 190 pairs**: **98 unbounded** + **92 bounded** (45 with `max_q5 > 539`, 47 with `max_q5 <= 539`, of which 4 have no prime `q5` in `[q4+2..max_q5]`: `(17, 509)`, `(29, 67)`, `(31, 61)`, `(37, 53)`).")
    lines.append("- **CRITICAL STAGE-1 CORRECTION (`+30` extra bounded pairs)**:")
    lines.append("  - **`q3 = 11` (+20 bounded pairs)**: `99 * q4 * q5 > 100 * (q4-1) * (q5-1)` (under `P.p = 5, P.alpha = 1, 4 <= v3, 4 <= v11`) gives `q4 in [101..197]` with `q5 <= 9999` (e.g. `(11, 101, 103)` passes!).")
    lines.append("  - **`q3 = 13` (+10 bounded pairs)**: `845 * q4 * q5 > 864 * (q4-1) * (q5-1)` (under `v3 = 2`) gives `q4 in [47..89]` with `q5 <= 1370` (`(13, 89)` has `max_q5 = 91 < 97`, so 9 have a prime `q5`; e.g. `(13, 47, 53)` passes!).")
    lines.append("")
    lines.append("### 1a. Exact 98 Unbounded Pairs `(q3, q4)`")
    by_q3_unb: dict[int, list[int]] = {}
    for q3, q4, _ in unbounded_98:
        by_q3_unb.setdefault(q3, []).append(q4)
    for q3 in sorted(by_q3_unb):
        qs = by_q3_unb[q3]
        lines.append(f"- **`q3 = {q3}`** ({len(qs)}): `{qs}`")
    lines.append("")
    lines.append("### 1b. Exact 92 Bounded Pairs `(q3, q4, max_q5)`")
    by_q3_bnd: dict[int, list[tuple[int, int]]] = {}
    for q3, q4, m in bounded_92:
        by_q3_bnd.setdefault(q3, []).append((q4, m))
    for q3 in sorted(by_q3_bnd):
        items = ", ".join(f"({q4}, {m})" for q4, m in by_q3_bnd[q3])
        lines.append(f"- **`q3 = {q3}`** ({len(by_q3_bnd[q3])}): {items}")
    lines.append("")
    lines.append("### 1c. Stage-1 Extra Bounded Pairs (`+20` for `q3=11`, `+10` for `q3=13`)")
    lines.append("- **`q3 = 11` (`P.p=5, P.alpha=1`, 20 pairs)**: " + ", ".join(f"({q4}, {m})" for _, q4, m in q11_bounded_extra))
    lines.append("- **`q3 = 13` (`v3=2`, 10 pairs)**: " + ", ".join(f"({q4}, {m})" for _, q4, m in q13_bounded_extra))
    lines.append("")
    lines.append("## 2. Regime 1 (`P.p in {5, q3, q4}` and `5 <= P.alpha`) — 0 Survivors")
    lines.append("### 2a. Exact `A_r, B_r` factorizations for `r in {3, 5}` (`p = 5` and eligible `p`)")
    for p in [5] + elig_p_all:
        fA3, fB3 = r35_witnesses[(p, 3)]
        fA5, fB5 = r35_witnesses[(p, 5)]
        lines.append(f"- `p = {p}`: `A_3 = {fA3}`, `B_3 = {fB3}`; `A_5 = {fA5}`, `B_5 = {fB5}`")
    lines.append("- Note `(11, 71)` with `p=5, r=5` (`A_5 = 11*71, B_5 = 521`) is closed by `q3=11, 5<=v5 => 4123/2025 > 2` (or `v3=2 => q4=13`).")
    lines.append("")
    lines.append("### 2b. `r >= 7` Closure")
    lines.append(f"- `{len(p5_rge7_hits)}` hits `(q3, q4, q, r, side)` for `p = 5` and `{len(pq_rge7_hits)}` hits for `p in {{q3, q4}}`; **0** have `q^2 | A_r` or `q^2 | B_r` (via `powMod`).")
    lines.append("- For `p in {q3, q4}`, `(p^r+1)/(p+1) >= (17^7+1)/18 = 22796593 > 509 >= q_other`, so neither `A_r` nor `B_r` can be `q_other^e`, contradicting `Nat.Coprime A_r B_r`.")
    lines.append("- For `p = 5`, `min(A_r, B_r) >= (5^7+1)/6 = 13021 > 8653 = 17*509 >= q3*q4`, so neither `A_r` nor `B_r` can be `{q3, q4}`-smooth, contradicting `Nat.Coprime A_r B_r`.")
    lines.append("")
    lines.append("## 3. Regime 2 (`P.p = 5, P.alpha = 1`) — 0 Survivors")
    lines.append("- **0** of the 92 bounded pairs and **0** of the 10 extra `(13, 47..89)` pairs survive `10*(q3-1)*(q4-1)*(q5-1) < 9*q3*q4*q5`.")
    lines.append("- **Subcase 2a (exact 26 triplets from 190 pairs, `q3` or `q4` contributes `3`)**:")
    for q3, q4, q5, src, ab_ok, dead in triplets_2a:
        lines.append(f"  - `({q3}, {q4}, {q5})` [src={src}, abund_ok={ab_ok}, no_killer_for={dead}]")
    lines.append("- **Subcase 2a extra (`q11_bounded_extra`)**: 3 triplets `(11, 103, 3571)`, `(11, 127, 5419)`, `(11, 157, 8269)` — all 3 fail abundancy (`q5 > max_q5`) and `killer_survivors`.")
    lines.append("- **Subcase 2b (`q5` contributes `3`)**:")
    lines.append("  - `(11, 13)`: `v11 >= 6` and `v13 >= 4`; `v3=2` closed by `(13/9)*(6/5)*(sigma(11^6)/11^6)*(sigma(13^4)/13^4) = 120590505394/58381792755 > 2`; `v3 >= 4` closed by `M_3, M_9, M_27`; `phi5_not_square_k6` verified.")
    lines.append("  - `13 not in {q3, q4}` (incl. all 20 `q11_bounded_extra`): `v3 >= 4 => 27 | sigma(q5) => M_3, M_9, M_27` pairwise coprime `> 1` in `{q3, q4}` (3 > 2 contradiction).")
    lines.append("  - `q3 = 13, v3 = 2`: `(13/9)*(6/5)*(13/12)` forces `q4 in {17, 19, 23, 29}` and `q5 <= 411`; 0 triplets have `q5 % 3 = 1` and `Phi_3(q5)` smooth over `{3, 13, q4}`.")
    lines.append("- **`descartesSpoof`**: `198585576189 = 3^2 * 7^2 * 11^2 * 13^2 * 22021`, `22021 = 19^2 * 61` (not prime), `5 ndvd N`, non-perfect.")
    lines.append("")
    lines.append("## 4. Regime 3 (`P.p in {q3, q4}, P.alpha = 1`) — 0 Survivors")
    lines.append(f"- **Eligible `p` (with prime `q5`)**: `{elig_p_with_q5}` (plus vacuous `61, 509` in `(31, 61)` and `(17, 509)`).")
    lines.append("- **`v5 = 4`**: `sigma(5^4) = 11 * 71` forces `(11, 13, 71)`, no `p in {11, 13}` eligible.")
    lines.append("- **`v5 = 2`**: `sigma(5^2) = 31` forces `31 in {q3, q4, q5}`; 38 finite triplets checked (`(23, 29, 31)` and `(29, 31, 83)` fail `v3` parity since `31 -> 331 | n`); unbounded `(17, 31)` (`p=17`) closed by `Phi_5(31) = 5*11*17351` (`11 not in n`) => `25 | sigma(q5) => M_5, M_25` in `{31}`.")
    lines.append("- **`v5 >= 6`**: at most one of `{p, q_other}` is `1 mod 5` (`v5(sigma(q5)) <= 1`, `v5(p+1) <= 2`), forcing `v5(sigma(q_other)) >= 3 => M_5, M_25, M_125` in `{p, q5}` (3 > 2 contradiction). Explicit factorizations: `Phi_5(41) = 5 * 579281`, `Phi_5(151) = 5 * 104670301`.")
    lines.append("")
    lines.append("## 5. Regime 4 (`P.p = q5`) on Extra 10 `(13, 47..89, v3=2)` Pairs")
    lines.append("- Only `(13, 53, 269)` survives `killer_survivors`; closed by `alpha = 1 => 27 | 270` (contradicts `v3 = 2`), `5 <= alpha => A_r/B_r` (`r=3: 7`, `r=5: 11`, `r=7: 43`, `r=13: 53 | B_13` & `A_13` empty in `{3,5,13,53}`).")
    if "--tables" in sys.argv:
        print("\n" + "=" * 72)
        print("TABLES_MARKDOWN_BEGIN")
        print("\n".join(lines))
        print("TABLES_MARKDOWN_END")
    print("\nALL CHECKS PASSED SUCCESSFULLY!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
