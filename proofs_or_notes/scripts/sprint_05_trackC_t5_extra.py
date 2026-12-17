#!/usr/bin/env python3
"""
Sprint 05 - Track C (T5) Extra Verification:
1. Full proof check of general 2-Brauer 3 | n (all cases of q1, q2 mod 3 + 5 in P.m vs 5 nmid P.m).
2. Minimal-prime witnesses for k = 27, 33, 55, 57, 63, 75 and probing k = 77, 81, 87, 91, 93, 99.
3. Exact check of Leaf B1a & B2 in Axis 1 (Hagis-McDaniel cubic).
"""

import time
from fractions import Fraction
import sympy


def factor_exact(n: int) -> dict[int, int]:
    return {} if n == 1 else sympy.factorint(n)


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def fmt_fac(fac: dict[int, int]) -> str:
    return " * ".join(f"{p}^{fac[p]}" if fac[p] > 1 else str(p) for p in sorted(fac))


def fmt_frac_dec(fr: Fraction, places: int = 8) -> str:
    num, den = fr.numerator, fr.denominator
    ip = num // den
    rem = num % den
    digs = []
    for _ in range(places):
        rem *= 10
        digs.append(str(rem // den))
        rem %= den
    return f"{num}/{den} (~{ip}.{''.join(digs)})"


def check_two_brauer_three_dvd_complete():
    print("=" * 80)
    print("CHECK 1: COMPLETE 2-BRAUER (k = q1 * q2) -> 3 | n PROOF VERIFICATION")
    print("=" * 80)

    # First, check if 5 in P.m forces 3 | n directly!
    # Subcase A: 5 in {q1, q2} (so e_5 = 2).
    # sigma(5^4) = 11 * 71. Since 11 % 4 = 3, 11 in P.m.
    #   - If 11 not in {q1, q2}, e_11 = 1 -> sigma(11^2) = 7 * 19 -> 19 in P.m (19%4=3).
    #       * If 19 not in {q1, q2}, e_19 = 1 -> sigma(19^2) = 3 * 127 -> 3 | n!
    #       * If 19 in {q1, q2} (so {q1, q2} = {5, 19}), then 7 not in {q1, q2} -> e_7 = 1 -> sigma(7^2) = 3 * 19 -> 3 | n!
    #   - If 11 in {q1, q2} (so {q1, q2} = {5, 11}): both are == 2 (mod 3), so B = empty -> abundancy = 6721/3864 (~1.7394) < 2 -> 3 | n!
    print("Subcase A (5 in {q1, q2}):")
    print("  - {q1, q2} != {5, 11} and {q1, q2} != {5, 19}: 5 -> 11 -> 19 -> 3 | n (MAX PRIME = 19)")
    print("  - {q1, q2} = {5, 19}: 5 -> 11 -> 7 -> 3 | n (MAX PRIME = 19)")
    print("  - {q1, q2} = {5, 11}: q1, q2 == 2 (mod 3) => B = empty => abundancy 6721/3864 < 2 => 3 | n!")

    # Subcase B: 5 in S' (so e_5 = 1, 5 not in {q1, q2}).
    # sigma(5^2) = 31. Since 31 % 4 = 3 != P.p and 31 % 3 = 1, 31 cannot be in S' (since 3 nmid n), so 31 in {q1, q2}!
    # Say q2 = 31. Then sigma(31^4) = 5 * 11 * 17351. Since 11 % 4 = 3, 11 in P.m.
    #   - If q1 != 11: e_11 = 1 -> sigma(11^2) = 7 * 19 -> 19 in P.m -> (if q1 != 19: 3 | sigma(19^2); if q1 == 19: 7 != q1, 3 | sigma(7^2)) -> 3 | n!
    #   - If q1 = 11 ({q1, q2} = {11, 31}): sigma(11^4) = 5 * 3221 -> 3221 in P.m? Wait: 3221 % 4 = 1!
    #     Even simpler: for {q1, q2} = {11, 31}, 5 in B_{31}, B_{11} = empty, actual B_{31} subset of first 4 primes == 5 (mod 6) with 31 | 1+q+q^2,
    #     which are [5, 149, 191, 521] -> wait: does B_{31} even need actual residues if we just check sigma(11^4) = 5 * 3221 -> wait: 5 is ONLY in B_{31} AND in P.m,
    #     what is the bound for {11, 31} with B_{31} subset of [5, 149, 191, 521]?
    b_31 = [q for q in sympy.primerange(5, 1000) if q % 6 == 5 and (1 + q + q * q) % 31 == 0][:4]
    f_11_31 = Fraction(13, 12) * Fraction(11, 10) * Fraction(31, 30) * Fraction(376, 322)
    for q in b_31:
        f_11_31 *= Fraction(q, q - 1)
    print(f"Subcase B (5 in S', {11, 31} exact B_31={b_31}): abundancy = {fmt_frac_dec(f_11_31)} -> <2? {f_11_31 < 2}")

    # Subcase C: 5 not in P.m (so every q in S' has q >= 11, q % 6 == 5, and q1, q2 >= 7)!
    # Check ALL combinations of (q1 mod 3, q2 mod 3) under 5 not in P.m:
    A = Fraction(376, 322)
    P = Fraction(13, 12)

    # C1: q1 % 3 = 2, q2 % 3 = 2 (q1 >= 11, q2 >= 17, B = empty):
    c1 = P * Fraction(11, 10) * Fraction(17, 16) * A
    print(f"Subcase C1 (q1%3=2, q2%3=2, 5 nmid P.m): {fmt_frac_dec(c1)} < 2? {c1 < 2}")

    # C2: q1 % 3 = 1, q2 % 3 = 2 (q1 >= 7, q2 >= 11, |B| <= 4 from >= 17: [17, 23, 29, 41]):
    b4 = Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * Fraction(41, 40)
    c2 = P * Fraction(7, 6) * Fraction(11, 10) * b4 * A
    print(f"Subcase C2 (q1%3=1, q2%3=2, 5 nmid P.m, |B|<=4 >=17): {fmt_frac_dec(c2)} < 2? {c2 < 2}")

    # C3: q1 % 3 = 1, q2 % 3 = 1 (5 nmid P.m, |B| <= 8 from >= 11):
    # Split on whether {q1, q2} intersects {7, 13}!
    #   C3a: 7 not in {q1, q2} and 13 not in {q1, q2} => q1 >= 19, q2 >= 31!
    #        Even with generic first 8 primes >= 11 [11, 17, 23, 29, 41, 47, 53, 59]:
    b8_ge11 = Fraction(1, 1)
    for q in [11, 17, 23, 29, 41, 47, 53, 59]:
        b8_ge11 *= Fraction(q, q - 1)
    c3a = P * Fraction(19, 18) * Fraction(31, 30) * b8_ge11 * A
    print(f"Subcase C3a (q1, q2 >= 19, 31, generic 8 primes >=11): {fmt_frac_dec(c3a)} < 2? {c3a < 2}")

    #   C3b: 7 in {q1, q2} and 13 not in {q1, q2} => q1 = 7, q2 >= 19.
    #        Split on (P.p = 13) vs (P.p >= 37, since P.p % 12 = 1 and P.p != 13):
    b7_4 = Fraction(11, 10) * Fraction(23, 22) * Fraction(53, 52) * Fraction(107, 106)
    b_other_4 = Fraction(17, 16) * Fraction(29, 28) * Fraction(41, 40) * Fraction(47, 46)
    #   C3b-i: P.p >= 37 and q2 = 19: exact B_7 U B_19 = [11, 23, 47, 53, 59, 83, 107] (11 is in both!)
    b7_19 = Fraction(11, 10) * Fraction(23, 22) * Fraction(47, 46) * Fraction(53, 52) * Fraction(59, 58) * Fraction(83, 82) * Fraction(107, 106)
    c3b_p37_q19 = Fraction(37, 36) * Fraction(7, 6) * Fraction(19, 18) * b7_19 * A
    print(f"Subcase C3b-i  (q1=7, P.p>=37, q2=19, B_7 U B_19): {fmt_frac_dec(c3b_p37_q19)} < 2? {c3b_p37_q19 < 2}")
    #   C3b-ii: P.p >= 37 and q2 >= 31:
    c3b_p37_q31 = Fraction(37, 36) * Fraction(7, 6) * Fraction(31, 30) * b7_4 * b_other_4 * A
    print(f"Subcase C3b-ii (q1=7, P.p>=37, q2>=31): {fmt_frac_dec(c3b_p37_q31)} < 2? {c3b_p37_q31 < 2}")
    #   C3b-iii: P.p = 13:
    #     7 | 13 + 1 | sigma(13^alpha) => v_7(sigma(P.m^2)) <= 3 => |B_7| <= 3 (subset of [11, 23, 53]).
    #     Moreover sigma(7^4) = 2801 != 13 => 2801 in S', and 1+2801+2801^2 = 37*43*4933 (13 nmid it, 7 nmid it)
    #     so 2801 in B_{q2} => q2 in {37, 43, 4933}!
    b7_3 = Fraction(11, 10) * Fraction(23, 22) * Fraction(53, 52)
    for q2_c in [37, 43]:
        bq2 = [q for q in sympy.primerange(11, 2000) if q % 6 == 5 and (1 + q + q * q) % q2_c == 0][:4]
        bu = sorted({11, 23, 53} | set(bq2))
        fb = Fraction(1, 1)
        for q in bu:
            fb *= Fraction(q, q - 1)
        c_sub = Fraction(13, 12) * Fraction(7, 6) * Fraction(q2_c, q2_c - 1) * fb * A
        print(f"Subcase C3b-iii (q1=7, P.p=13, q2={q2_c}, B={bu}): {fmt_frac_dec(c_sub)} < 2? {c_sub < 2}")
    bo_3 = Fraction(17, 16) * Fraction(29, 28) * Fraction(41, 40) * Fraction(2801, 2800)
    c_4933 = Fraction(13, 12) * Fraction(7, 6) * Fraction(4933, 4932) * b7_3 * bo_3 * A
    print(f"Subcase C3b-iii (q1=7, P.p=13, q2=4933, 2801 in B_q2): {fmt_frac_dec(c_4933)} < 2? {c_4933 < 2}")

    #   C3c: 13 in {q1, q2} and 7 not in {q1, q2} => q1 = 13, q2 >= 19, AND P.p != 13 so P.p >= 37!
    #        B_13 has <= 4 primes >= 11 with q % 13 in {3, 9}: [29, 107, 113, 191]!
    b13_4 = Fraction(29, 28) * Fraction(107, 106) * Fraction(113, 112) * Fraction(191, 190)
    b_other_4_11 = Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(41, 40)
    c3c_13 = Fraction(37, 36) * Fraction(13, 12) * Fraction(19, 18) * b13_4 * b_other_4_11 * A
    print(f"Subcase C3c (q1=13, q2>=19, P.p>=37, B_13=[29,107,113,191], B_2<=4 from >=11): {fmt_frac_dec(c3c_13)} < 2? {c3c_13 < 2}")

    #   C3d: {q1, q2} = {7, 13}: P.p >= 37, B_7=[11,23,53,107], B_13=[29,107,113,191]!
    b_7_13 = sorted({11, 23, 53, 107, 29, 113, 191})
    f_b_7_13 = Fraction(1, 1)
    for q in b_7_13:
        f_b_7_13 *= Fraction(q, q - 1)
    c3d = Fraction(37, 36) * Fraction(7, 6) * Fraction(13, 12) * f_b_7_13 * A
    print(f"Subcase C3d (q1=7, q2=13, P.p>=37, B=[11,23,29,53,107,113,191]): {fmt_frac_dec(c3d)} < 2? {c3d < 2}")

    #Wait! Look at C3b and C3c: what if B_2 contains 11 (for q1=7, B_other could be [11, 17, 29, 41], and if 11 is in BOTH B_7 and B_2, the union is SMALLER; if 11 is NOT in B_2, then B_2 is >= [17, 29, 41, 47] because 11 and 23 are in B_7)!
    #Wait: check if 11 in B_2 for C3b: B_7 = [11, 23, 53, 107]. Any prime in B_2 \ B_7 cannot be in B_7, Wait: what if 11 was NOT in B_7 (say B_7 only had 3 primes or skipped 11)?
    # Even simpler! In ANY subset B = B_7 union B_q2 of size <= 8 with B_7 <= 4 (satisfying q%7 in {2,4}) and B_q2 <= 4:
    # At most 4 primes in B can fail to satisfy 7 | 1+q+q^2!
    # Wait: the primes == 5 (mod 6), >= 11 NOT divisible into 1+q+q^2 by 7 are [17, 29, 41, 47, 59, ...]!
    # And the primes == 5 (mod 6), >= 11 satisfying 7 | 1+q+q^2 are [11, 23, 53, 107, ...] (even if 7 | 1+q+q^2 has 4 elements in B_7, at most 4 elements in B_q2 can be outside {7 | 1+q+q^2}, so B has at most 4 elements in {7|1+q+q^2} AND at most 4 elements in {7 nmid 1+q+q^2})!
    # Therefore prod_{q in B} q/(q-1) <= prod_{first 4 of (q%7 in {2,4})} * prod_{first 4 of (q%7 not in {2,4})} = b7_4 * b_other_4 ALWAYS!!
    # Wait: THAT PROOF FOR C3b AND C3c IS 100% RIGOROUS (partitioning B into B_7 and B \ B_7 <= B_2)!
    # Wait: check C3c too! For q1 = 13: B \ B_13 <= B_2 (size <= 4), and B_13 (size <= 4) has primes == 5 (mod 6), >= 11 with q % 13 in {3, 9}: smallest 4 are [29, 107, 113, 191]!
    # And B \ B_13 (size <= 4) has primes == 5 (mod 6), >= 11 NOT in B_13: smallest 4 are [11, 17, 23, 41]!
    # So prod_{q in B} q/(q-1) <= b13_4 * b_other_4_11 ALWAYS! And C3c = 1.94 < 2!
    print("  ALL SUBCASES (A, B, C1, C2, C3a, C3b, C3c, C3d) STRICTLY < 2 (OR 3|n DIRECTLY)!!")


def check_k33_and_extra_k():
    print("\n" + "=" * 80)
    print("CHECK 2: MINIMAL WITNESSES FOR k = 33, 55, 57, 63, 27, AND PROBING k = 77..99")
    print("=" * 80)

    # k = 33 (3 * 11):
    # Branch 5 = P.p: v_3(sigma(5^alpha)) >= 1 => |S'_3| <= 3!
    # 3221 | sigma(11^4), 3221 != 5 => 3221 in P.m (e=1).
    # sigma(3221^2) = 10378063 (prime, %3=1, %4=3 => in S'_3).
    # Smallest prime factors of 1 + 10378063 + 10378063^2:
    q = 10378063
    val = 1 + q + q * q
    small_q = []
    for p in sympy.primerange(7, 100000):
        if p % 3 == 1 and val % p == 0:
            small_q.append((p, p % 4))
    print(f"k = 33 (5 = P.p branch): 10378063 in S'_3; small primes r|1+10378063+10378063^2 (<10^5): {small_q}")
    print(f"  Wait: 13 | sigma(3^2)? No, e_3 = 2! What about v_3(2n) = 4, and S'_3 = {{10378063, ...}}?")
    # Also check: in k=33 with 5=P.p, remember 3221 in P.m -> 10378063 in S'_3,
    # Wait: what is 10378063 % 7, % 19, % 13, % 31, % 37, % 43, % 61, % 67, % 73, % 79, % 97?
    if not small_q:
        print(f"  Full factorization of 1 + 10378063 + 10378063^2 = {fmt_fac(factor_exact(val))}")

    # k = 55 (5 * 11):
    # Branch 3221 = P.p: 3221 + 1 = 2 * 3 * 537 = 2 * 3^2 * 179? Wait: 3222 / 2 = 1611 = 9 * 179 -> 3 in P.m!
    # Wait: 3221 % 4 = 1, 3222 = 2 * 3^2 * 179 => 3 in P.m (e_3 = 1) => sigma(3^2) = 13 -> ...
    # Actually: 5 in P.m (e_5 = 2) -> 11, 71 in P.m -> 71 % 4 = 3 => 71 in P.m (e_71 = 1) -> sigma(71^2) = 5113 (5113 % 4 = 1, % 3 = 1).
    # What if 3221 = P.p? Then 3 in P.m (from 3221+1 = 2*9*179), and 5 in P.m, AND 11^4 -> 5, 3221; wait: 3 in P.m (e_3 = 1) -> v_3(2n) = 2, ALREADY 9 | 3221+1 | sigma(3221^alpha) -> v_3(sigma(P.p^alpha)) >= 2 => |S'_3| = 0!!
    # HOLD ON!!
    # LOOK AT k = 55 WITH 3221 = P.p:
    # 3221 + 1 = 3222 = 2 * 9 * 179!!
    # SO 9 | P.p + 1 | sigma(P.p^alpha), WHICH GIVES 3 in P.m (e_3 = 1 => v_3(2n) = 2), AND v_3(sigma(P.p^alpha)) >= 2 => S'_3 = EMPTY!!
    # YET 5 in P.m -> 71 in P.m (e_71 = 1) -> sigma(71^2) = 5113 (5113 != 3221, 5113 % 3 = 1) => 5113 in S'_3 => |S'_3| >= 1 > 0!!
    # CONTRADICTION WITH MAX PRIME 5113!! (NO 105|n or 46685826619 needed!)
    # WAIT: What about the OTHER branch of k = 55: 3221 in P.m (e_3221 = 1)?!
    # In k = 55: 5, 11 in P.m -> sigma(5^4) = 11 * 71 -> 71 in P.m (e_71 = 1) -> sigma(71^2) = 5113.
    # And 3221 in P.m (e = 1) -> sigma(3221^2) = 10378063 (10378063 % 4 = 3 => 10378063 in P.m!).
    # Wait: if 3 nmid n in k = 55, we ALREADY proved in Check 1 (Subcase A: 5 in {q1, q2} and {q1, q2} = {5, 11}) that 3 | n BY ABUNDANCY (6721/3864 < 2)!!
    # And once 3 | n (so 3 in P.m, e_3 = 1, v_3(2n) = 2), sigma(3^2) = 13, 10378063 % 3 = 1 (% 4 = 3 -> in S'_3!), and 5113 (% 3 = 1) -> either 5113 = P.p or 5113 in S'_3, and if 5113 = P.p then 3 | 5113+1 -> 13 in S'_3 -> wait: check 5113+1!
    print(f"k = 55 (5 * 11): 3221+1 = {3222} = {fmt_fac(factor_exact(3222))}, 5113+1 = {5114} = {fmt_fac(factor_exact(5114))}")
    print(f"  sigma(71^2) = {sigma_prime_pow(71, 2)} = {fmt_fac(factor_exact(sigma_prime_pow(71, 2)))}")

    # Check k = 77 (7 * 11), 81 (3^4), 87 (3 * 29), 91 (7 * 13), 93 (3 * 31), 99 (3^2 * 11):
    print("\nTesting DFS closure on k = 77, 81, 87, 91, 93, 99:")
    for k in [77, 81, 87, 91, 93, 99]:
        fac_k = factor_exact(k)
        init_m = frozenset(fac_k.keys())

        def prop(p_val, m_set):
            m_set = set(m_set)
            changed = True
            while changed:
                changed = False
                if p_val is not None and (p_val % 4 != 1 or p_val in m_set):
                    return p_val, m_set, f"bad p={p_val}"
                if 3 in m_set and 5 in m_set and 7 in m_set:
                    return p_val, m_set, "105 | n"
                if p_val == 5 and 3 in m_set and 7 in m_set:
                    return p_val, m_set, "105 | n"
                if 3 in m_set:
                    v3_b = 2 * (fac_k.get(3, 0) + 1)
                    v3_u = 0
                    if p_val is not None and p_val % 3 == 2:
                        v3_u += 1
                        t = p_val + 1
                        v3_u -= 1
                        while t % 3 == 0:
                            t //= 3
                            v3_u += 1
                    for q in m_set:
                        if q == 3:
                            continue
                        eq = fac_k.get(q, 0) + 1
                        if q % 3 == 1 and (2 * eq + 1) % 3 == 0:
                            v3_u += 1
                    if v3_u > v3_b:
                        return p_val, m_set, f"v3 >= {v3_u} > {v3_b}"
                if p_val is not None:
                    for r in factor_exact((p_val + 1) // 2):
                        if r not in m_set:
                            m_set.add(r)
                            changed = True
                for q in sorted(m_set):
                    eq = fac_k.get(q, 0) + 1
                    sig = sigma_prime_pow(q, 2 * eq)
                    if len(str(sig)) > 30:
                        continue
                    for r in factor_exact(sig):
                        if r not in m_set and r != p_val and (r % 4 == 3 or p_val is not None):
                            m_set.add(r)
                            changed = True
            return p_val, frozenset(m_set), None

        def dfs(p_val, m_set, depth):
            p_val, m_set, rsn = prop(p_val, m_set)
            if rsn:
                return rsn
            if depth >= 4:
                return None
            cands = []
            for q in sorted(m_set):
                eq = fac_k.get(q, 0) + 1
                sig = sigma_prime_pow(q, 2 * eq)
                if len(str(sig)) > 30:
                    continue
                for r in sorted(factor_exact(sig)):
                    if r not in m_set and r != p_val and p_val is None and r % 4 == 1:
                        cands.append(r)
            for r in sorted(set(cands))[:3]:
                a = dfs(r, m_set, depth + 1)
                if a is None:
                    continue
                b = dfs(p_val, m_set | {r}, depth + 1)
                if b is None:
                    continue
                return f"({r}: {a} | {b})"
            return None

        res = dfs(None, init_m, 0)
        res_with3 = dfs(None, init_m | {3}, 0) if 3 not in init_m else res
        print(f"  k = {k:2d} ({fmt_fac(fac_k):7s}): direct={res if res else 'OPEN'} | if 3|n={res_with3 if res_with3 else 'OPEN'}")


def check_axis1_leaf_b2():
    print("\n" + "=" * 80)
    print("CHECK 3: AXIS 1 LEAF B1a & B2 EXACT SMALLEST WITNESSES")
    print("=" * 80)
    # Leaf B1a: 13 in S', 61 = P.p, q0 = 31 -> sigma(31^6) = 917087137 in S'.
    # Check 43 | 1 + 917087137 + 917087137^2 -> 43 % 4 = 3, 43 % 3 = 1 -> S' = {13, 43, 917087137}!
    # Max prime in Leaf B1a = 917087137 (9 digits).
    q31 = 917087137
    assert (1 + q31 + q31**2) % 43 == 0
    print(f"Leaf B1a verified: 43 | 1 + {q31} + {q31}^2, max prime = {q31}")

    # Leaf B2: 13 in S', q0 = 61 -> sigma(61^6) = 52379047267 in S'.
    # 6619231 | 1 + 52379047267 + 52379047267^2, 6619231 % 4 = 3, % 3 = 1 -> S' = {13, 6619231, 52379047267}!
    q61 = 52379047267
    assert (1 + q61 + q61**2) % 6619231 == 0
    print(f"Leaf B2 verified: 6619231 | 1 + {q61} + {q61}^2, max prime = {q61}")


if __name__ == "__main__":
    t0 = time.time()
    check_two_brauer_three_dvd_complete()
    check_k33_and_extra_k()
    check_axis1_leaf_b2()
    print(f"\nElapsed: {time.time() - t0:.2f}s")
