#!/usr/bin/env python3
"""
Exact integer / Fraction verification of Sprint 08 Spec-audit edge cases for T1a
(OmegaSixRegimes.lean):
1. Regime 1 r = q (6 pairs) mod q^3 and r = 3, 5 condition across all 181 pairs.
2. Regime 2 boundedPairsQ13K6 under 4 <= v3: 7 surviving pairs, Subcase 2a rem check,
   all 22 primes q5 in [67..175] for (13, 61, q5), and explicit (13, q4, q5) triplets.
3. Regime 2 Subcase 2b q3 = 13, v3 = 2: [17, 19, 23, 29, 31], q4=31 vacuous (max_q5=33),
   and 0 smooth Phi_3(q5) for q4 in [17, 19, 23, 29].
4. Regime 2 Subcase 2a & Regime 3 v5 = 2: every killed triplet has a witness x <= 2400
   (hence 1 + x + x^2 + x^3 + x^4 < 2^45).

All checks use exact int / fractions.Fraction arithmetic (zero floats).
"""

from fractions import Fraction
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
    if n < 2:
        return 2
    c = n + 1 if n % 2 == 0 else n + 2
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


def strip_primes(x: int, ps: list[int]) -> int:
    for p in ps:
        while x % p == 0:
            x //= p
    return x


def has_prime_in_range(lo: int, hi: int) -> bool:
    return any(is_prime(x) for x in range(lo, hi + 1))


def killer_survivors(primes_n: list[int], euler_p: int) -> list[int]:
    p_set = set(primes_n)
    bad = []
    for x in primes_n:
        if x == euler_p:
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


def build_pair_tables():
    q11_unb, q11_bnd = [], []
    q4 = 13
    while 99 * q4 * (q4 + 2) > 100 * (q4 - 1) * (q4 + 1):
        D = 100 * (q4 - 1) - 99 * q4
        (q11_unb if D <= 0 else q11_bnd).append((11, q4, None if D <= 0 else (100 * (q4 - 1) - 1) // D))
        q4 = next_prime(q4)

    q13_unb, q13_bnd = [], []
    q4 = 17
    while 845 * q4 * (q4 + 2) > 864 * (q4 - 1) * (q4 + 1):
        D = 864 * (q4 - 1) - 845 * q4
        (q13_unb if D <= 0 else q13_bnd).append((13, q4, None if D <= 0 else (864 * (q4 - 1) - 1) // D))
        q4 = next_prime(q4)

    ge17_unb, ge17_bnd = [], []
    for q3 in [17, 19, 23, 29, 31, 37, 41]:
        q4 = next_prime(q3)
        while 16 * (q3 - 1) * (q4 - 1) * (q4 + 1) < 15 * q3 * q4 * (q4 + 2):
            D = 16 * (q3 - 1) * (q4 - 1) - 15 * q3 * q4
            (ge17_unb if D <= 0 else ge17_bnd).append((q3, q4, None if D <= 0 else (16 * (q3 - 1) * (q4 - 1) - 1) // D))
            q4 = next_prime(q4)

    return q11_unb, q11_bnd, q13_unb, q13_bnd, ge17_unb, ge17_bnd


def main() -> int:
    q11_unb, q11_bnd, q13_unb, q13_bnd, ge17_unb, ge17_bnd = build_pair_tables()
    pairs_190 = q11_unb + q13_unb + ge17_unb + ge17_bnd
    # 181 pairs for Regime 1 (q3=11 forces q4=13 when 5 <= P.alpha)
    pairs_181 = [(11, 13, None)] + q13_unb + q13_bnd + ge17_unb + ge17_bnd
    assert len(pairs_181) == 181, len(pairs_181)

    print("=" * 72)
    print("1. REGIME 1 EDGE CASES: r = q (mod q^3) & r = 3, 5 ON 181 PAIRS")
    print("=" * 72)

    expected_rq_pairs = {(13, 53), (17, 101), (17, 509), (19, 37), (19, 113), (31, 61)}
    rq_hits = []
    for q3, q4, _ in pairs_181:
        for p in (5, q3, q4):
            if p % 4 != 1:
                continue
            if p != 5 and not set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                continue
            for q in (q3, q4):
                if q == p:
                    continue
                m2 = pow(p, q, q * q)
                if m2 == 1 or m2 == q * q - 1:
                    m3 = pow(p, q, q * q * q)
                    assert m3 != 1 and m3 != q * q * q - 1, (q3, q4, p, q, m3)
                    assert (p**q + 1) // (p + 1) > q * q
                    rq_hits.append((q3, q4, p, q, m2, m3))

    assert {(x[0], x[1]) for x in rq_hits} == expected_rq_pairs, rq_hits
    assert len(rq_hits) == 6, rq_hits
    for q3, q4, p, q, m2, m3 in rq_hits:
        side = "A" if m2 == 1 else "B"
        print(f"  r=q hit ({q3}, {q4}), p={p}, r=q={q} ({side}): p^q mod q^2 = {m2}, p^q mod q^3 = {m3} (not in {{1, {q**3 - 1}}})")

    r35_checked = 0
    for q3, q4, _ in pairs_181:
        for p in (5, q3, q4):
            if p % 4 != 1:
                continue
            if p != 5 and not set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                continue
            for r in (3, 5):
                A = (p**r - 1) // (p - 1)
                B = (p**r + 1) // (p + 1)
                remA = strip_primes(A, [3, 5, q3, q4])
                remB = strip_primes(B, [3, 5, q3, q4])
                assert (1 < remA and 1 < remB) or (remA % 7 == 0) or (remB % 7 == 0), (
                    q3, q4, p, r, remA, remB
                )
                r35_checked += 1
    print(f"  r=3,5 check passed on all {r35_checked} (pair, eligible_p, r) tuples across 181 pairs!")

    print("\n" + "=" * 72)
    print("2. REGIME 2: boundedPairsQ13K6 UNDER 4 <= v3 & SUBCASE 2a")
    print("=" * 72)
    q13_surv_v3_ge4 = []
    for q3, q4, m5 in q13_bnd:
        if 39 * q4 * (q4 + 2) > 40 * (q4 - 1) * (q4 + 1):
            D5 = 40 * (q4 - 1) - 39 * q4
            ub_v5 = (40 * (q4 - 1) - 1) // D5
            q13_surv_v3_ge4.append((q3, q4, m5, ub_v5))
    assert [x[1] for x in q13_surv_v3_ge4] == [47, 53, 59, 61, 67, 71, 73], q13_surv_v3_ge4
    print("  7 surviving pairs in boundedPairsQ13K6 under 4<=v3, v5=1:", [(x[1], x[3]) for x in q13_surv_v3_ge4])

    # Subcase 2a on these 7 pairs
    sub2a_q13_triplets = []
    for q3, q4, m5, ub_v5 in q13_surv_v3_ge4:
        for q in (13, q4):
            if q % 3 == 1:
                phi3 = 1 + q + q * q
                rem = strip_primes(phi3, [3, 5, 13, q4])
                assert rem == 1 or 1 < rem
                if q == 13 and q4 == 61:
                    assert rem == 1
                elif q == 13:
                    assert rem == 61
                    if 61 > q4:
                        sub2a_q13_triplets.append((13, q4, 61, ub_v5, 61 <= ub_v5))
                else:
                    if is_prime(rem) and rem > q4:
                        sub2a_q13_triplets.append((13, q4, rem, ub_v5, rem <= ub_v5))
                    else:
                        # (13, 67): 1+67+67^2 = 3 * 7^2 * 31 -> rem = 1519 (composite)
                        assert not is_prime(rem)

    assert [(x[0], x[1], x[2], x[4]) for x in sub2a_q13_triplets] == [
        (13, 47, 61, True),
        (13, 53, 61, True),
        (13, 59, 61, True),
        (13, 61, 97, True),
        (13, 73, 1801, False),
    ], sub2a_q13_triplets

    for q3, q4, q5, ub_v5, ab_ok in sub2a_q13_triplets:
        dead = killer_survivors([3, 5, q3, q4, q5], euler_p=5)
        assert dead and any(x <= 2400 for x in dead), (q3, q4, q5, dead)
        w = min(x for x in dead if x <= 2400)
        assert 1 + w + w**2 + w**3 + w**4 < 2**45
        print(f"  Triplet ({q3}, {q4}, {q5}) [ub_v5={ub_v5}, abund_ok={ab_ok}]: killer_survivors={dead}, witness={w} <= 2400")

    # (13, 67) and (13, 71) check
    assert strip_primes(1 + 67 + 67**2, [3, 5, 13, 67]) == 1519 and factorize(1519) == {7: 2, 31: 1}
    assert 71 % 3 == 2
    print("  (13, 67): 1+67+67^2 = 3 * 7^2 * 31 (rem=1519 composite); (13, 71): 71 % 3 = 2 (no 2a triplet).")

    # All 22 primes q5 in [67..175] for (13, 61, q5)
    primes_67_175 = [q for q in range(67, 176) if is_prime(q)]
    assert len(primes_67_175) == 22, len(primes_67_175)
    q61_witnesses = []
    for q5 in primes_67_175:
        dead = killer_survivors([3, 5, 13, 61, q5], euler_p=5)
        assert dead and any(x <= 2400 for x in dead), (q5, dead)
        w = min(x for x in dead if x <= 2400)
        assert 1 + w + w**2 + w**3 + w**4 < 2**45
        q61_witnesses.append((q5, w))
    print(f"  All {len(primes_67_175)} primes q5 in [67..175] for (13, 61, q5) have killer witness <= 2400 (max={max(w for _, w in q61_witnesses)}):")
    print("   ", q61_witnesses)

    print("\n" + "=" * 72)
    print("3. REGIME 2 SUBCASE 2b: q3 = 13, v3 = 2")
    print("=" * 72)
    r2b_q13_q4s = []
    for q3, q4, m5 in q13_unb + q13_bnd:
        if 180 * (q4 - 1) * (q4 + 1) < 169 * q4 * (q4 + 2):
            D = 180 * (q4 - 1) - 169 * q4
            max_q5 = (180 * (q4 - 1) - 1) // D
            r2b_q13_q4s.append((q4, max_q5))
            if q4 == 31:
                assert max_q5 == 33
                assert not has_prime_in_range(33, 33)
            else:
                for q5 in range(q4 + 2, max_q5 + 1):
                    if is_prime(q5) and q5 % 3 == 1:
                        assert not set(factorize(1 + q5 + q5 * q5).keys()).issubset({3, 5, 13, q4})
    assert [x[0] for x in r2b_q13_q4s] == [17, 19, 23, 29, 31], r2b_q13_q4s
    print("  q4 satisfying 180*(q4-1)*(q4+1) < 169*q4*(q4+2):", r2b_q13_q4s)
    print("  q4=31 has max_q5=33 (0 primes in [33..33]); q4 in [17,19,23,29] have 0 smooth Phi_3(q5)!")

    print("\n" + "=" * 72)
    print("4. REGIME 2a & REGIME 3 (v5=2): ALL WITNESSES <= 2400 (Phi_5(x) < 2^45)")
    print("=" * 72)
    assert 1 + 2400 + 2400**2 + 2400**3 + 2400**4 < 2**45

    # Regime 2a on pairs_190 + q11_bnd
    r2a_max_w = 0
    r2a_count = 0
    for q3, q4, _ in pairs_190 + q11_bnd:
        if 10 * (q3 - 1) * (q4 - 1) * (q4 + 1) < 9 * q3 * q4 * (q4 + 2):
            for q in (q3, q4):
                if q % 3 == 1:
                    rem_set = set(factorize(1 + q + q * q).keys()) - {3, 5, q3, q4}
                    if len(rem_set) == 1:
                        q5 = next(iter(rem_set))
                        if q5 > q4:
                            dead = killer_survivors([3, 5, q3, q4, q5], euler_p=5)
                            assert dead and any(x <= 2400 for x in dead), (q3, q4, q5, dead)
                            w = min(x for x in dead if x <= 2400)
                            assert 1 + w + w**2 + w**3 + w**4 < 2**45
                            r2a_max_w = max(r2a_max_w, w)
                            r2a_count += 1
    assert r2a_count == 29, r2a_count
    print(f"  Regime 2a (all {r2a_count} triplets from 190 + q11_bnd): max witness = {r2a_max_w} <= 2400 (Phi_5(w) < 2^45)")

    # Regime 3 v5=2 finite triplets
    r3_count = 0
    r3_killed = 0
    r3_max_w = 0
    r3_rem = []
    for q3, q4, max_q5 in pairs_190 + q13_bnd:
        if max_q5 is not None and not has_prime_in_range(q4 + 2, max_q5):
            continue
        for p, qo in ((q3, q4), (q4, q3)):
            if p % 4 != 1 or not set(factorize((p + 1) // 2).keys()).issubset({3, 5, q3, q4}):
                continue
            if 31 not in (q3, q4):
                q5 = 31
                if q5 > q4 and (max_q5 is None or q5 <= max_q5):
                    if 93 * (p + 1) * qo * q5 > 100 * p * (qo - 1) * (q5 - 1):
                        r3_count += 1
                        dead = killer_survivors([3, 5, q3, q4, q5], euler_p=p)
                        if not dead:
                            r3_rem.append((q3, q4, q5, p))
                        else:
                            assert any(x <= 2400 for x in dead), (q3, q4, q5, p, dead)
                            w = min(x for x in dead if x <= 2400)
                            assert 1 + w + w**2 + w**3 + w**4 < 2**45
                            r3_max_w = max(r3_max_w, w)
                            r3_killed += 1
            else:
                D = 100 * p * (qo - 1) - 93 * (p + 1) * qo
                if D > 0:
                    q5_ub = (100 * p * (qo - 1) - 1) // D
                    if max_q5 is not None:
                        q5_ub = min(q5_ub, max_q5)
                    for q5 in range(q4 + 2, q5_ub + 1):
                        if is_prime(q5):
                            r3_count += 1
                            dead = killer_survivors([3, 5, q3, q4, q5], euler_p=p)
                            if not dead:
                                r3_rem.append((q3, q4, q5, p))
                            else:
                                assert any(x <= 2400 for x in dead), (q3, q4, q5, p, dead)
                                w = min(x for x in dead if x <= 2400)
                                assert 1 + w + w**2 + w**3 + w**4 < 2**45
                                r3_max_w = max(r3_max_w, w)
                                r3_killed += 1

    assert r3_count == 38 and r3_killed == 36
    assert r3_rem == [(23, 29, 31, 29), (29, 31, 83, 29)], r3_rem
    print(f"  Regime 3 v5=2: {r3_killed}/{r3_count} finite triplets killed with witness <= 2400 (max={r3_max_w} <= 2400, Phi_5(w) < 2^45); remaining {r3_rem} fail v3 parity.")

    print("\nALL EDGE CHECKS PASSED SUCCESSFULLY!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
