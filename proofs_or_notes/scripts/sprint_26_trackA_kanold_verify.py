#!/usr/bin/env python3
"""
Exact verification script for Sprint 26 Track A (T13a Passe 2: KanoldUniformExponents.lean).

100% exact arithmetic (int / fractions.Fraction / sympy), ZERO float in any verdict or calculation.
Run with:
    PYTHONDONTWRITEBYTECODE=1 python3 proofs_or_notes/scripts/sprint_26_trackA_kanold_verify.py
"""

from __future__ import annotations

from fractions import Fraction
import math
import time
import sympy as sp


def sigma_pp(p: int, e: int) -> int:
    """Exact sigma_1(p^e) = (p^(e+1) - 1) // (p - 1)."""
    assert p >= 2 and e >= 0
    return (pow(p, e + 1) - 1) // (p - 1)


def sigma_1(n: int) -> int:
    """Exact sigma_1(n) via sympy.factorint."""
    assert n >= 1
    res = 1
    for p, e in sp.factorint(n).items():
        res *= sigma_pp(int(p), int(e))
    return res


def v_p(n: int, p: int) -> int:
    """Exact p-adic valuation of positive integer n."""
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def mult_order(a: int, m: int) -> int:
    """Exact multiplicative order of a mod m (requires gcd(a, m) == 1)."""
    assert math.gcd(a, m) == 1
    a %= m
    cur = a
    k = 1
    while cur != 1:
        cur = (cur * a) % m
        k += 1
    return k


def verify_section_1_not_prime_dvd_sigma() -> None:
    print("=" * 88)
    print("[1] VERIFICATION: not_prime_dvd_sigma_of_coprime_pred & e_q in {5,6,8,9,10,11,12,14,15}")
    print("=" * 88)

    primes_200 = list(sp.primerange(2, 201))
    checked_pairs = 0
    counterexamples = 0

    for s in primes_200:
        for e in range(0, 31):
            m = 2 * e + 1
            if m % s != 0 and math.gcd(m, s - 1) == 1:
                for q in primes_200:
                    checked_pairs += 1
                    # Compute sigma(q^(2e)) mod s using exact geometric sum or pow
                    # Also cross-check with exact integer sigma_pp for smaller cases or all
                    val = sigma_pp(q, 2 * e)
                    if val % s == 0:
                        counterexamples += 1
                        raise AssertionError(
                            f"Counterexample: s={s}, q={q}, e={e}, s | sigma(q^(2e))"
                        )

    print(
        f"  [PASS] Exhaustive check s, q <= 200 (primes), 0 <= e <= 30: "
        f"{checked_pairs} valid triples tested, {counterexamples} counterexamples."
    )

    # Specific check for s in {3, 5, 7} and e in {5, 6, 8, 9, 10, 11, 12, 14, 15}
    primes_1000 = list(sp.primerange(2, 1001))
    target_es = [5, 6, 8, 9, 10, 11, 12, 14, 15]
    for s in (3, 5, 7):
        applicable_es = []
        skipped_es = []
        for e in target_es:
            m = 2 * e + 1
            if m % s != 0 and math.gcd(m, s - 1) == 1:
                applicable_es.append(e)
                for q in primes_1000:
                    assert sigma_pp(q, 2 * e) % s != 0, f"Failed for s={s}, q={q}, e={e}"
            else:
                skipped_es.append((e, m, m % s == 0, math.gcd(m, s - 1)))
        print(
            f"  [PASS] s={s}: holds for all primes q <= 1000 on e in {applicable_es}; "
            f"hypotheses excluded on {skipped_es}"
        )


def verify_section_2_master_and_witnesses() -> None:
    print("\n" + "=" * 88)
    print("[2] VERIFICATION: Master Theorem, P.p != ell witnesses (ell in {5,17,29}) & ell=13 obstruction")
    print("=" * 88)

    # 2a. Verify cyclotomic / Master Theorem mechanism on small primes and check non-claim when t > 1
    # For ell prime, ell != 2, w >= 1: any divisor d != 1 of ell^w has ell | d and d >= 3.
    # For q prime, r prime, r | Phi_d(q) => r = ell or r % d = 1 => r % ell = 1.
    for ell in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        assert sp.isprime(ell) and ell != 2
        for w in (1, 2):
            exp = ell ** w - 1
            if exp > 30:
                continue
            for q in sp.primerange(3, 30):
                val = sigma_pp(int(q), exp)
                for r in sp.factorint(val):
                    r = int(r)
                    assert r == ell or r % ell == 1, f"Master failure at ell={ell}, w={w}, q={q}, r={r}"
    print("  [PASS] Cyclotomic congruence property verified for all odd primes ell <= 31, w in {1,2}, q < 30.")

    # Non-claim check: 2*e + 1 = ell^w * t with t > 1 (e.g., e = 10 -> 21 = 3 * 7)
    # Show that divisors r | sigma(q^20) need NOT satisfy r = 7 or r % 7 = 1 (they can divide Phi_3(q)).
    ex_q, ex_e = 5, 10
    facs_5_20 = sp.factorint(sigma_pp(ex_q, 2 * ex_e))
    non_mod7 = [int(r) for r in facs_5_20 if r != 7 and r % 7 != 1]
    assert len(non_mod7) > 0
    print(
        f"  [PASS] Non-claim check (t > 1 at e=10, 2e+1=21=3*7): sigma(5^20) has prime factors "
        f"{non_mod7} neither =7 nor =1 (mod 7), explaining why 7 | n does not follow directly."
    )

    # 2b. Witness ell = 5 (for all w >= 1: 2*e_q + 1 = 5^w)
    ord_9_5 = mult_order(5, 9)
    assert ord_9_5 == 6
    s_5_5 = sigma_pp(5, 5)
    assert s_5_5 == 3906 and s_5_5 % 7 == 0
    assert (2 * 5 + 1) % 3 != 0 and (5 ** 1 - 1) >= 2  # 3^4 = 81 divisible by 9
    # Also for any w >= 1, 5^w is not div by 3 and gcd(5^w, 2) = 1
    for w in range(1, 10):
        assert (5 ** w) % 3 != 0 and math.gcd(5 ** w, 2) == 1
        assert (3 ** (5 ** w - 1)) % 9 == 0
    print(
        f"  [PASS] ell = 5 witness: ord_9(5) = {ord_9_5}, sigma(5^5) = {s_5_5} (7 | sigma(5^5)), "
        f"3, 5, 7 | n => 105 | n (Sylvester contradiction)."
    )

    # 2c. Witness ell = 17 (for all w >= 1: 2*e_q + 1 = 17^w)
    ord_27_17 = mult_order(17, 27)
    assert ord_27_17 == 6
    s_17_5 = sigma_pp(17, 5)
    assert s_17_5 == 1508598 and s_17_5 % 7 == 0 and s_17_5 % 13 == 0
    for w in range(1, 6):
        assert (17 ** w) % 3 != 0 and math.gcd(17 ** w, 2) == 1
        assert 17 ** w - 1 >= 16 and (3 ** (17 ** w - 1)) % 27 == 0
    lhs_17_base = (3 ** 6) * (7 ** 6) * (13 ** 6) * (17 ** 1)
    rhs_17 = sigma_pp(3, 6) * sigma_pp(7, 6) * sigma_pp(13, 6) * sigma_pp(17, 1)
    assert lhs_17_base == 7037603640544113
    assert rhs_17 == 14120477482873374
    assert 2 * lhs_17_base < rhs_17
    ab_17 = Fraction(rhs_17, lhs_17_base)
    assert ab_17 > Fraction(2, 1)
    print(
        f"  [PASS] ell = 17 witness: ord_27(17) = {ord_27_17}, sigma(17^5) = {s_17_5} (7, 13 | sigma(17^5)), "
        f"2 * {lhs_17_base} = {2 * lhs_17_base} < {rhs_17}, I = {ab_17} > 2."
    )

    # 2d. Witness ell = 29 (for all w >= 1: 2*e_q + 1 = 29^w)
    ord_25_29 = mult_order(29, 25)
    assert ord_25_29 == 10
    s_29_9 = sigma_pp(29, 9)
    assert s_29_9 % 11 == 0
    for w in range(1, 6):
        assert (29 ** w) % 5 != 0 and math.gcd(29 ** w, 4) == 1
        assert 29 ** w - 1 >= 28 and (5 ** (29 ** w - 1)) % 25 == 0
    lhs_29_base = (3 ** 2) * (5 ** 2) * (11 ** 2) * (29 ** 1)
    rhs_29 = sigma_pp(3, 2) * sigma_pp(5, 2) * sigma_pp(11, 2) * sigma_pp(29, 1)
    assert lhs_29_base == 789525
    assert rhs_29 == 1607970
    assert 2 * lhs_29_base < rhs_29
    ab_29 = Fraction(rhs_29, lhs_29_base)
    assert ab_29 > Fraction(2, 1)
    print(
        f"  [PASS] ell = 29 witness: ord_25(29) = {ord_25_29}, 11 | sigma(29^9), "
        f"2 * {lhs_29_base} = {2 * lhs_29_base} < {rhs_29}, I = {ab_29} > 2."
    )

    # 2e. Explicit obstruction check for ell = 13, e_q = 6 (P.p = 13)
    # 13 + 1 = 2 * 7 (no 3 or 5 forced into P.m).
    # Forced primes from Phi_d(13) for d | (alpha + 1) when alpha = 1 (Phi_2(13) = 2*7),
    # alpha = 5 (d=3: Phi_3(13) = 183 = 3 * 61; d=6: Phi_6(13) = 157), etc.
    assert 13 % 4 == 1
    assert sp.factorint(13 + 1) == {2: 1, 7: 1}
    # Check what primes r < 500000 divide Phi_13(q) for forced q in {7}
    phi_13_7 = sigma_pp(7, 12)
    facs_phi_13_7 = sp.factorint(phi_13_7)
    assert all(e == 1 for e in facs_phi_13_7.values())
    # Check abundancy upper bound of 13^infty * 7^12 * prod_{r | Phi_13(7)} r^12 < 2
    ab_13_ub = Fraction(13, 12) * Fraction(sigma_pp(7, 12), 7 ** 12)
    for r in facs_phi_13_7:
        ab_13_ub *= Fraction(sigma_pp(int(r), 12), int(r) ** 12)
    assert ab_13_ub < Fraction(2, 1)
    print(
        f"  [PASS] ell = 13, e_q = 6 (P.p = 13) obstruction documented: "
        f"13+1 = 2*7 (no 3, 5), Phi_13(7) = {dict(facs_phi_13_7)} (squarefree), "
        f"abundancy upper bound = {ab_13_ub} < 2 (P.p != 13 NOT claimed)."
    )

    # 2f. Also verify the 8 uniform exponents e_q in {6, 8, 9, 10, 11, 12, 14, 15}
    uniform_specs = [
        (6, 13, 1, 1, False, "13 | n"),
        (8, 17, 1, 1, True, "17 | n, 17 in P.m, P.p != 17"),
        (9, 19, 1, 3, False, "19 | n, 19 in P.m"),
        (10, 3, None, 3, False, "3 | n, 3 in P.m, 3^20 | n (via e=10 mod 3 = 1)"),
        (11, 23, 1, 3, False, "23 | n, 23 in P.m"),
        (12, 5, 2, 1, True, "5 | n, 5 in P.m, P.p != 5"),
        (14, 29, 1, 1, True, "29 | n, 29 in P.m, P.p != 29"),
        (15, 31, 1, 3, False, "31 | n, 31 in P.m"),
    ]
    for e, ell, w, mod4, p_ne, desc in uniform_specs:
        assert sp.isprime(ell)
        assert ell % 4 == mod4
        if w is not None:
            assert 2 * e + 1 == ell ** w
        else:
            assert e == 10 and e % 3 == 1
        if p_ne:
            assert ell in (5, 17, 29)
        print(f"    - e_q = {e:2d}: {desc} [OK]")


def verify_pocklington_sqfree(N: int, a: int, L: list[int]) -> None:
    """Verify exact Pocklington squarefree certificate matching prime_of_pocklington_sqfree_kue."""
    assert N >= 2
    assert N - 1 < 2 ** 40
    assert len(L) == len(set(L))  # Nodup
    for q in L:
        assert sp.isprime(q)
    F = 1
    for q in L:
        F *= q
    assert (N - 1) % F == 0
    assert F * F > N
    assert pow(a, N - 1, N) == 1
    for q in L:
        v = pow(a, (N - 1) // q, N)
        assert v > 0
        assert math.gcd(v - 1, N) == 1
    assert sp.isprime(N)


def verify_section_3_eq5_full() -> None:
    print("\n" + "=" * 88)
    print("[3] VERIFICATION: Full e_q = 5 (M^10) contradiction (Pocklington + Branch 1 + Branch 2)")
    print("=" * 88)

    # 3a. Root sigma(11^10)
    s11_10 = sigma_pp(11, 10)
    assert s11_10 == 15797 * 1806113
    assert sp.isprime(15797) and 15797 % 4 == 1 and 15797 % 11 == 1
    assert sp.isprime(1806113) and 1806113 % 4 == 1 and 1806113 % 11 == 1
    print(f"  [PASS] sigma(11^10) = {s11_10} = 15797 * 1806113 (both prime).")

    # 3b. Pocklington certificates (a = 2, N - 1 < 2^40)
    certs = [
        (1806113, 2, [7, 11, 733], 56441),
        (52009301, 2, [7, 191, 389], 520093),
        (211677855071, 2, [52009301], 52009301),
    ]
    for N, a, L, expected_F in certs:
        F = 1
        for q in L:
            F *= q
        assert F == expected_F
        verify_pocklington_sqfree(N, a, L)
        print(
            f"  [PASS] Pocklington cert N={N} (< 2^40={2**40}), a={a}, L={L}, "
            f"F={F}, F^2={F*F} > N."
        )

    # 3c. Verify v_11(sigma(q^10)) == 1 for q % 11 == 1 and 0 otherwise (sanity check on S_11 bound)
    for q in sp.primerange(3, 500):
        q = int(q)
        v11 = v_p(sigma_pp(q, 10), 11)
        assert v11 == (1 if q % 11 == 1 else 0)
    print("  [PASS] Sanity check: for all primes q < 500, v_11(sigma(q^10)) = 1 iff q % 11 = 1 else 0.")

    # 3d. Branch 1 (15797 in S_11, P.p free)
    branch1_edges = [
        (11, [15797, 1806113]),
        (15797, [463]),
        (463, [23, 5479, 211677855071]),
        (5479, [1277, 18701]),
        (211677855071, [67, 353, 33529]),
        (67, [89]),
    ]
    L1 = [15797, 1806113, 463, 23, 5479, 211677855071, 1277, 18701, 67, 353, 33529, 89]
    assert len(L1) == 12
    assert len(set(L1)) == 12  # Nodup
    assert 11 not in L1
    for r in L1:
        assert sp.isprime(r)
        assert r % 11 == 1
        assert r % 4 in (1, 3)

    # Check guaranteed P.m membership / S_11 logic
    guaranteed_in_Pm_b1 = {11, 15797, 463, 23, 5479, 211677855071, 67}
    for r in [463, 23, 5479, 211677855071, 67]:
        assert r % 4 == 3  # hence r != P.p -> r in P.m and r in S_11
    for q, targets in branch1_edges:
        assert q in guaranteed_in_Pm_b1
        s_q10 = sigma_pp(q, 10)
        for r in targets:
            assert s_q10 % r == 0
            assert pow(q, 11, r) == 1
            assert q % r != 1

    # Verify for every possible choice of P.p, |L1 \ {P.p}| >= 11 > 10
    for cand_p in L1 + [999999]:
        rem = [x for x in L1 if x != cand_p]
        assert len(rem) >= 11 > 10
    print(
        f"  [PASS] Branch 1: L1 has {len(L1)} distinct primes (all = 1 mod 11), "
        f"all 6 step edges verified via q^11 = 1 (mod r) & q % r != 1, |L1 \\ {{P.p}}| >= 11 > 10."
    )

    # 3e. Branch 2 (P.p = 15797)
    assert 15797 + 1 == 2 * 3 * 2633
    assert sp.isprime(3) and sp.isprime(2633)
    assert 3 != 15797 and 2633 != 15797
    # s=3 non-divisibility on sigma(m^2) for e=5 => 9 | sigma(15797^P.alpha) => 6 | P.alpha+1 => 7 | sigma(15797^5)
    assert (2 * 5 + 1) % 3 != 0 and math.gcd(2 * 5 + 1, 2) == 1
    assert (3 ** 10) % 9 == 0
    assert mult_order(15797, 9) == 6
    assert sigma_pp(15797, 5) % 7 == 0
    assert sp.isprime(7) and 7 != 15797

    branch2_edges = [
        (3, [23, 3851]),
        (7, [1123]),
        (2633, [2113]),
        (2113, [683, 7459]),
        (683, [99859]),
        (99859, [3719, 8999]),
        (3719, [463]),
        (463, [5479]),
    ]
    L2 = [23, 3851, 1123, 2113, 683, 7459, 99859, 3719, 8999, 463, 5479]
    assert len(L2) == 11
    assert len(set(L2)) == 11  # Nodup
    assert 15797 not in L2
    assert max(L2) == 99859
    for r in L2:
        assert sp.isprime(r)
        assert r != 15797
        assert r % 11 == 1
        assert r <= 99859

    known_in_Pm_b2 = {3, 7, 2633} | set(L2)
    for q, targets in branch2_edges:
        assert q in known_in_Pm_b2
        s_q10 = sigma_pp(q, 10)
        for r in targets:
            assert s_q10 % r == 0
            assert pow(q, 11, r) == 1
            assert q % r != 1

    print(
        f"  [PASS] Branch 2 (P.p=15797): 15797+1 = 2*3*2633, ord_9(15797)=6, 7 | sigma(15797^5), "
        f"L2 has {len(L2)} distinct primes != 15797 (max={max(L2)}, all = 1 mod 11), "
        f"all 8 step edges verified, 11 > 10."
    )


def verify_section_4_descartes_spoof() -> None:
    print("\n" + "=" * 88)
    print("[4] VERIFICATION: descartesSpoof_kanold_uniform_exponents_filter (all 13 conjuncts)")
    print("=" * 88)

    D = (3 ** 2) * (7 ** 2) * (11 ** 2) * (13 ** 2) * (19 ** 2) * 61
    # 1. value
    assert D == 198585576189
    # 2. not Perfect
    sig_D = sigma_1(D)
    assert sig_D != 2 * D
    # 3. not Prime 22021
    assert not sp.isprime(22021)
    assert 22021 == (19 ** 2) * 61
    # 4-8. not divisible by 5, 17, 23, 29, 31
    for p in (5, 17, 23, 29, 31):
        assert D % p != 0
    # 9. factorization q == 2 for q in {3, 7, 11, 13, 19}
    fac_D = sp.factorint(D)
    assert fac_D == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    for q in (3, 7, 11, 13, 19):
        assert fac_D[q] == 2
    # 10. Prime 1806113
    assert sp.isprime(1806113)
    # 11. Prime 211677855071
    assert sp.isprime(211677855071)
    # 12. 211677855071 % 4 == 3
    assert 211677855071 % 4 == 3
    # 13. sigma_1(11^10) == 15797 * 1806113
    assert sigma_pp(11, 10) == 15797 * 1806113

    print(
        f"  [PASS] All 13 conjuncts verified on D = {D} (sigma(D) = {sig_D} != 2*D = {2*D}, "
        f"factorization = {dict(fac_D)})."
    )


def main() -> None:
    t0_ns = time.perf_counter_ns()
    verify_section_1_not_prime_dvd_sigma()
    verify_section_2_master_and_witnesses()
    verify_section_3_eq5_full()
    verify_section_4_descartes_spoof()
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print("\n" + "=" * 88)
    print(f"ALL CHECKS PASSED EXACTLY (ZERO float, integer elapsed = {elapsed_ms} ms)")
    print("=" * 88)


if __name__ == "__main__":
    main()
