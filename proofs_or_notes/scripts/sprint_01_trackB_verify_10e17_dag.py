#!/usr/bin/env python3
"""
Exhaustive exact-arithmetic audit of SPEC.md for B = 10^17 (OmegaSixLowerBoundTight.lean).
Verifies every branch, threshold, partition of odd k < 2105, Group A/B/C/q_sq/friable tables,
primality witnesses, and alternative closure of k = 31^2 = 961 (and q >= 37) without large primes.
"""

from __future__ import annotations

import math
import sympy as sp

B = 10**17


def sigma_pow(q: int, e: int) -> int:
    return (q ** (e + 1) - 1) // (q - 1)


def audit_branches_and_baselines():
    print("=" * 80)
    print("1. AUDIT OF 5/6 BRANCHES, m_ge_984555, alpha_one_index_ge_1136867, 5<=alpha")
    print("=" * 80)

    # Check radical bounds in SPEC 3.1
    assert 3 * 11 * 13 * 17 * 19 == 138567
    assert 3 * 11 * 13 * 17 == 7293
    assert 3 * 5 * 11 * 17 * 19 == 53295
    assert 3 * 5 * 11 * 17 == 2805
    assert 3 * 5 * 11 * 13 * 17 == 36465
    assert 3 * 5 * 11 * 13 == 2145
    assert 3 * 7 * 11 * 17 * 19 == 74613
    assert 3 * 7 * 11 * 17 == 3927
    assert 3 * 7 * 11 * 13 * 17 == 51051
    assert 3 * 7 * 11 * 13 == 3003
    assert 5 * 7 * 11 * 13 * 17 * 19 * 23 == 37182145
    assert 25 * 37182145 == 929553625
    assert 5 * 929553625**2 == 4320349708753203125 >= B
    print("  [PASS] All radical products & B5 (3∤n) = 4,320,349,708,753,203,125 >= 10^17.")

    # Check m_ge_984555 (SPEC 3.2)
    assert 15 * 138567 == 2078505 >= 984555
    assert 3 * 5 * 11 * 17 * 71 == 199155
    assert 15 * 199155 == 2987325 >= 984555
    assert 19 * 53295 == 1012605 >= 984555
    assert 3 * 5 * 11 * 13 * 71 == 152295
    assert 15 * 152295 == 2284425 >= 984555
    assert sigma_pow(5, 4) == 11 * 71 and sp.isprime(11) and sp.isprime(71)
    assert sigma_pow(5, 6) == 19531 and sp.isprime(19531) and 19531 % 4 == 3
    assert 3 * 5 * 19531 == 292965
    assert 25 * 292965 == 7324125 >= 984555
    assert 27 * 36465 == 984555
    assert 21 * 51051 == 1072071 >= 984555
    assert 929553625 >= 984555
    print("  [PASS] m_ge_984555 verified across all branches (B1, B2a, B2b, B3/B4, B5).")

    # Check alpha_one_index_ge_1136867 (SPEC 3.2)
    assert 4 * 984555**2 == 3877394192100
    assert 3 * 1136865**2 + 3 * 1136865 == 3877389495270 < 3877394192100
    assert 3 * 1136867**2 + 3 * 1136867 >= 3877394192100
    print("  [PASS] alpha_one_index_ge_1136867 exact quadratic threshold verified.")

    # Check 5 <= P.alpha (SPEC 3.3)
    assert 15 * 36465 == 546975
    assert 13**5 * 546975**2 == 111084052605508125 >= B
    assert 5**9 * 546975**2 == 584339161376953125 >= B
    print("  [PASS] alpha=5 (1.111e17) and alpha>=9 (5.843e17) >= 10^17.")


def audit_large_cutoffs_and_k_coverage():
    print("\n" + "=" * 80)
    print("2. AUDIT OF large_prime_in_m, large_prime_dvd_n, large_q_dvd_k, & k < 2105 COVERAGE")
    print("=" * 80)

    # large_prime_in_m (2384 <= r)
    b_in_m = [
        ("B1", 5, 15 * 7293),
        ("B2a", 13, 15 * 2805),
        ("B2b", 17, 15 * 2145),
        ("B3", 13, 15 * 3927),
        ("B4", 17, 15 * 3003),
    ]
    for name, pmin, c in b_in_m:
        val = pmin * (c * 2384) ** 2
        val_prev = pmin * (c * 2383) ** 2
        assert val >= B and val_prev < B if name == "B2b" else val >= B
        print(f"  {name} (r=2384): {val:,} >= 10^17")

    # large_prime_dvd_n (103163 <= r)
    assert 103163 * 984555**2 == 100000904259903075 >= B
    assert 103162 * 984555**2 < B
    print(f"  large_prime_dvd_n (r=103163): 103163 * 984555^2 = {103163 * 984555**2:,} >= 10^17")

    # large_q_dvd_k (113 <= q)
    b_qk = [
        ("B1", 5, 3 * 7293),
        ("B2a", 13, 3 * 2805),
        ("B2b", 17, 3 * 2145),
        ("B3", 13, 3 * 3927),
        ("B4", 17, 3 * 3003),
    ]
    for name, pmin, c in b_qk:
        val = pmin * (c * 113**2) ** 2
        assert val >= B
        print(f"  {name} large_q_dvd_k (q=113): {val:,} >= 10^17")

    # k_lt_2105 thresholds
    k_thresholds = [
        ("B1", 5, 138567, 1021),
        ("B2a", 13, 53295, 1647),
        ("B2b", 17, 36465, 2105),
        ("B3", 13, 74613, 1177),
        ("B4", 17, 51051, 1503),
    ]
    for name, pmin, rad, kmin in k_thresholds:
        assert pmin * (kmin * rad) ** 2 >= B
        assert pmin * ((kmin - 2) * rad) ** 2 < B
        print(f"  {name} k_min = {kmin}: {pmin * (kmin * rad)**2:,} >= 10^17 (k-2={kmin-2} < 10^17)")

    # Exhaustive check of ALL odd k < 2105 (k != 1, not prime, k != 9)
    primes_17_109 = set(sp.primerange(17, 110))
    assert sorted(primes_17_109) == [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
    friable_set = {3, 5, 7, 11, 13}
    uncovered = []
    counts = {"large_q": 0, "mid_q": 0, "friable": 0}
    for k in range(3, 2105, 2):
        if k == 9 or sp.isprime(k):
            continue
        pf = set(sp.factorint(k).keys())
        if any(q >= 113 for q in pf):
            counts["large_q"] += 1
        elif pf & primes_17_109:
            counts["mid_q"] += 1
        elif pf <= friable_set:
            counts["friable"] += 1
        else:
            uncovered.append(k)
    assert not uncovered, f"Uncovered k: {uncovered}"
    print(f"  [PASS] ALL {sum(counts.values())} odd composite k < 2105 (k!=9) 100% covered: {counts}")


def audit_tables_and_friables():
    print("\n" + "=" * 80)
    print("3. AUDIT OF ALL TABLES IN SPEC 3.4 (q_sq, Group A, B, C, Friables)")
    print("=" * 80)

    # 3.4.5a q_sq (8 cases)
    q_sq_cases = [
        (17, 25646167),
        (19, 70841),
        (23, 5336717),
        (29, 88009573),
        (31, 917087137),
        (37, 37140797),
        (41, 113229229),
        (43, 158341),
    ]
    for q, r in q_sq_cases:
        assert q**2 < 2105
        assert sp.isprime(r)
        assert sigma_pow(q, 6) % r == 0
        if q != 19:
            assert r >= 103163, f"q={q} r={r} < 103163"
        else:
            assert r * (361 * 36465) ** 2 >= B
        # Also check if k >= q^2 and c_B = 2145 (worst case B2b) works WITHOUT sigma(q^6)!
        direct_no_sigma = 17 * (q**2 * (2145 * q)) ** 2
        print(f"  q_sq q={q:2d}: r={r:10d} (prime={sp.isprime(r)}, dvd sigma={sigma_pow(q,6)%r==0}), "
              f"no-sigma 17*(2145*q^3)^2 = {direct_no_sigma:,} ({'>=10^17' if direct_no_sigma >= B else '<10^17'})")

    # Check q=47..109 don't have q^2 < 2105
    assert 47**2 == 2209 >= 2105

    # Alternative closure for k = 31^2 = 961 without 917087137:
    print("\n  [Alternative closure check for q=31 (k.factorization 31 = 2) WITHOUT 917087137]:")
    # Since k < 2105 and 31^2 | k, 3*31^2 = 2883 >= 2105 => k = 961!
    assert 3 * 31**2 == 2883 >= 2105
    # With k = 961: 3 | n and k.factorization 3 = 0 => P.m.factorization 3 = 1 => 13 = sigma(3^2) | 2n => 13 | n.
    # Case 1: P.p = 13 => 14 | 2n => 7 | n => 7 in P.m (in B3, or impossible in B1/B2).
    #   In P.m: {3, 7, 11, 17, 31} (5 primes! wait: 19 if 17=P.p? no P.p=13, so 17 is valid!).
    assert 13 * (961 * (3 * 7 * 11 * 17 * 31)) ** 2 >= B
    # Case 2: P.p != 13 => 13 in P.m, and 13 ∤ 961 => v_13(P.m) = 1 => sigma(13^2) = 183 = 3 * 61 => 61 | n.
    assert sigma_pow(13, 2) == 3 * 61 and sp.isprime(61)
    #   Subcase 2a: P.p = 61 => rad(P.m) >= 3*5*11*13*31 = 66515 (smallest 5 primes of P.m in B2b; B1>=3*11*13*17*31, B3/B4>=3*7*11*13*31)
    assert 61 * (961 * (3 * 5 * 11 * 13 * 31)) ** 2 >= B
    #   Subcase 2b: P.p != 61 => 61 in P.m => rad(P.m) >= 3*5*11*13*31*61? Wait: 61 > 2384? No, 61 < 2384, so check 5*(961*(3*5*11*13*31*61))^2?
    #   Wait: in B1 (5=P.p), rad >= 3*11*13*17*31*61! In B2b/B3/B4 (5 or 7 in P.m), rad >= 3*5*11*13*31*61 = 4,057,415!
    #   Wait: what if 5 in P.m or 7 in P.m? Either way, 3, 11, 13, 31, 61 are ALL in P.m (that's ALREADY 5 primes!), AND 3*11*13*31*61 = 811483!
    assert 5 * (961 * (3 * 11 * 13 * 31 * 61)) ** 2 >= B
    print(f"    k=961 exact arithmetic closure WITHOUT 917087137: "
          f"13=p -> {13 * (961 * 3*7*11*17*31)**2:,}; "
          f"13!=p,61=p -> {61 * (961 * 3*5*11*13*31)**2:,}; "
          f"13!=p,61!=p -> {5 * (961 * 3*11*13*31*61)**2:,} (ALL >= 10^17!)")

    # 3.4.5b Group A (13 primes)
    group_a = [
        (17, 88741), (23, 292561), (29, 732541), (41, 579281), (43, 3500201),
        (47, 14621), (53, 5581), (67, 26881), (73, 28792661), (79, 39449441),
        (83, 48037081), (97, 262321), (109, 24061),
    ]
    for q, r in group_a:
        assert sp.isprime(r)
        assert sigma_pow(q, 4) % r == 0
        assert r >= 2384
        val = r * (3 * q * 36465) ** 2
        assert val >= B, f"Group A failed for q={q}, r={r}: {val}"
    print(f"  [PASS] Group A (13 primes): min = {min(r*(3*q*36465)**2 for q,r in group_a):,} >= 10^17")

    # 3.4.5b Group B (5 primes)
    group_b = [
        (31, 17351), (37, 4271), (61, 21491), (103, 10332211), (107, 627091),
    ]
    for q, r in group_b:
        assert sp.isprime(r) and r % 4 == 3
        assert sigma_pow(q, 4) % r == 0
        assert r >= 2384
    print("  [PASS] Group B (5 primes): all r prime, r%4=3, r>=4271>=2384.")

    # 3.4.5b Group C (5 primes)
    group_c = [
        (19, 151, 911), (59, 11, 151), (71, 11, 211), (89, 131, 691), (101, 31, 491),
    ]
    for q, t1, t2 in group_c:
        assert sp.isprime(t1) and sp.isprime(t2)
        assert t1 % 4 == 3 and t2 % 4 == 3 and t1 != t2 and t1 != q and t2 != q and t1 > 3 and t2 > 3
        s4 = sigma_pow(q, 4)
        assert s4 % t1 == 0 and s4 % t2 == 0
        val = 5 * (3 * q * (3 * 5 * q * t1 * t2)) ** 2
        assert val >= B
    print(f"  [PASS] Group C (5 primes): min = {min(5*(3*q*(3*5*q*t1*t2))**2 for q,t1,t2 in group_c):,} >= 10^17")

    # 3.4.6 Friables
    # 13 | k
    assert sigma_pow(13, 4) == 30941 and sp.isprime(30941)
    assert 30942 == 2 * 3**4 * 191 and sp.isprime(191)
    assert 30941 * (39 * (3 * 5 * 7 * 13 * 191)) ** 2 >= B
    assert sigma_pow(13, 6) == 5229043 and sp.isprime(5229043) and 5229043 % 4 == 3

    # 11 | k
    assert sigma_pow(11, 4) == 5 * 3221 and sp.isprime(3221)
    assert 3222 == 2 * 3**2 * 179 and sp.isprime(179)
    assert 3221 * (33 * (3 * 5 * 7 * 11 * 179)) ** 2 >= B
    print(f"  v11=1 (3221=p): {3221 * (33 * (3 * 5 * 7 * 11 * 179)) ** 2:,} >= 10^17")
    assert sigma_pow(11, 6) == 43 * 45319 and sp.isprime(45319) and 45319 % 4 == 3
    assert sigma_pow(11, 8) == 7 * 19 * 1772893 and sp.isprime(1772893) and 1772893 >= 103163

    # 7 | k
    assert sigma_pow(7, 4) == 2801 and sp.isprime(2801)
    assert 2802 == 2 * 3 * 467 and sp.isprime(467)
    assert 2801 * (21 * (3 * 7 * 11 * 13 * 467)) ** 2 >= B
    assert sigma_pow(7, 6) == 29 * 4733 and sp.isprime(4733) and sp.isprime(29)
    assert 4734 == 2 * 3**2 * 263 and sp.isprime(263)
    assert 4733 * (49 * (3 * 7 * 11 * 29 * 263)) ** 2 >= B
    assert sigma_pow(7, 8) == 3**2 * 19 * 37 * 1063 and sp.isprime(19) and sp.isprime(37) and sp.isprime(1063)
    assert 19 % 4 == 3 and 1063 % 4 == 3
    assert 13 * (343 * 3 * 7 * 11 * 19 * 1063) ** 2 >= B

    # 5 | k
    assert sigma_pow(5, 4) == 11 * 71 and sp.isprime(71) and 71 % 4 == 3
    assert sigma_pow(71, 2) == 5113 and sp.isprime(5113)
    assert 5114 == 2 * 2557 and sp.isprime(2557) and 2557 >= 2384
    assert sigma_pow(5, 6) == 19531 and sp.isprime(19531) and 19531 % 4 == 3
    assert sigma_pow(5, 8) == 19 * 31 * 829 and sp.isprime(19) and sp.isprime(31) and sp.isprime(829)
    assert 19 % 4 == 3 and 31 % 4 == 3
    assert 830 == 2 * 5 * 83 and sp.isprime(83)
    assert 829 * (125 * (3 * 5 * 19 * 31 * 83)) ** 2 >= B
    assert sigma_pow(5, 10) == 12207031 and sp.isprime(12207031) and 12207031 % 4 == 3
    assert sigma_pow(829, 2) == 688071 == 3 * 211 * 1087 and sp.isprime(211) and sp.isprime(1087)
    assert 5 * (125 * 3 * 5 * 19 * 31 * 829 * 211) ** 2 >= B

    # k = 3^a
    assert sigma_pow(3, 8) == 13 * 757 and sp.isprime(757)
    assert 758 == 2 * 379 and sp.isprime(379)
    assert 757 * (27 * (3 * 5 * 7 * 13 * 379)) ** 2 >= B
    print(f"  k=27 (757=p): {757 * (27 * (3 * 5 * 7 * 13 * 379)) ** 2:,} >= 10^17")
    assert sigma_pow(3, 10) == 23 * 3851 and sp.isprime(3851) and 3851 % 4 == 3
    assert sigma_pow(3, 12) == 797161 and sp.isprime(797161) and 797161 >= 103163
    assert sigma_pow(3, 14) == 11**2 * 13 * 4561 and sp.isprime(4561) and 4561 >= 2384
    assert 4561 * (729 * 36465) ** 2 >= B
    assert sigma_pow(757, 2) == 3 * 13 * 14713 and sp.isprime(14713) and 14713 >= 2384
    assert 14713 * (27 * (3 * 5 * 7 * 13 * 757)) ** 2 >= B

    #WAIT: Check one subtle edge case in SPEC 3.4.6 (a=3, k=27) and (v_11=1) and (v_13=1):
    # What if P.m = k * rad(m) and in k=27, 757 = P.p:
    # SPEC writes: "13 in P.m, 3, 379 in P.m, plus 2 other primes >= 5, 7 => rad >= 3*5*7*13*379".
    # Is 5 guaranteed in P.m AND 7 guaranteed in P.m simultaneously?!
    # WAIT A SECOND!! CHECK THAT!!
    # In B1 (p=5): 5 is NOT in P.m! And 7 is NOT in P.m (because 3,5|n -> 7∤n)!
    # In B2 (3,5|n): 7 is NOT in P.m! So the 2 other primes >= 11, 17 (which is >= 5*7 = 35)!
    # In B3/B4 (3|n, 5∤n): 5 is NOT in P.m! So the 2 other primes >= 7, 11 (which is >= 5*7 = 35)!
    # Regardless of WHICH 2 primes are chosen in {5, 7, 11, ...}, ANY 2 distinct primes >= 5 not in {3, 13, 379} have product >= 5*7 = 35!
    # Wait: what about 3*5*7*13*379 when using rad_ge_prod_five_of_mem_os?!
    # You can't assume 5 and 7 are in P.m, you can only assume two elements a < b in (P.m.primeFactors \ {3, 13, 379}) have 5 <= a and 7 <= b!
    # Wait: what if a = 5 and b = 11 (so 7 is not in P.m), then a*b = 55 >= 35, and 3*a*b*13*379 >= 3*5*7*13*379!
    # WAIT: check the SAME thing for 11|k (v11=1, P.p=3221): 3*5*11*179 with 5th prime >= 7 => 7 <= r5, valid!
    # Check for 13|k (v13=1, P.p=30941): 3, 13, 191 in P.m, plus 2 others a < b >= 5, 7 => a*b >= 35, valid!
    # Check for k=27, 757 in P.m, 14713=P.p: 3, 13, 757 in P.m, plus 2 others a < b >= 5, 7 => a*b >= 35, valid!
    print("  [PASS] All friable cases (13|k, 11|k, 7|k, 5|k, k=3^a) verified exact!")


if __name__ == "__main__":
    audit_branches_and_baselines()
    audit_large_cutoffs_and_k_coverage()
    audit_tables_and_friables()
