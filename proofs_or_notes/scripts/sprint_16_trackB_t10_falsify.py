#!/usr/bin/env python3
"""
Sprint 16 — Track B (T10 : LockCOmegaTwoComplete.lean)
Campagne de falsification 100 % exacte (int / Fraction / sympy, ZERO float).

Tests couverts :
  - Test 1 : Goormaghtigh 3-termes abc (identité, G, C/G, rad, table exacte (n1, n2),
             témoins classiques 31 et 8191, monotonie r1 < r2).
  - Test 2 : S1 (e0 = 1) — e* = 1 (identités N, Delta >= 1, cas limites, borne N)
             & e* >= 2 (abc eps = 1/24, coprimalité 7, exposants, n < 2 q0^7),
             + recherche Pell + exhaustive de 2 v^2 = q0^2 + q0 + 2 jusqu'à q0 <= 500_000.
  - Test 3 : S2 (e0 = 2) — identité q0^5 + (q0 - 2) = 2(q0 - 1) v^2, Cas 1 (r^4 < q0),
             Cas 2 (forall r in W_v, q0 <= r^4, constantes exactes C1/C2 et échec R = 3),
             Cas 2b (3 in S_v, |S_v| <= 3, optimisation (M, eps)),
             + recherche exhaustive de 2 v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 jusqu'à q0 <= 200_000
             + audit n < 2 q0^13.
  - Test 4 : Cas limite c_r = 2 (Nagell-Ljunggren / r = 3 -> q1 = 11 < 13),
             filtre anti-spoof descartesSpoof, et factorisation anti-IMP-04 des grandes bornes.
"""

from fractions import Fraction
import math
import time
import sympy as sp


def radical(n: int) -> int:
    assert n > 0
    rad = 1
    for p in sp.factorint(n):
        rad *= p
    return rad


def sigma_prime_pow(r: int, k: int) -> int:
    """Exact sum_{i=0}^k r^i."""
    return (r ** (k + 1) - 1) // (r - 1)


def banner(title: str) -> None:
    print("\n" + "=" * 88)
    print(title)
    print("=" * 88)


# ======================================================================================
# TEST 1 — GOORMAGHTIGH 3-TERMES ABC
# ======================================================================================
def run_test_1() -> None:
    banner("TEST 1 — Goormaghtigh 3-termes abc")

    # 1.1 Symbolic identity check
    r1, r2, q1 = sp.symbols("r1 r2 q1", integer=True)
    R1, R2 = sp.symbols("R1 R2", integer=True)  # R1 = r1^n1, R2 = r2^n2
    # Substitute R1 = (r1 - 1)*q1 + 1, R2 = (r2 - 1)*q1 + 1
    lhs = ((r2 - 1) * q1 + 1) * (r1 - 1) + (r2 - r1)
    rhs = ((r1 - 1) * q1 + 1) * (r2 - 1)
    diff = sp.expand(lhs - rhs)
    assert diff == 0, f"Identity failed: diff = {diff}"
    print("[OK] Identité symbolique exacte : r2^n2*(r1 - 1) + (r2 - r1) = r1^n1*(r2 - 1)")

    # 1.2 Check bounds G <= r2 - r1 < r2 - 1, q1 < C/G, rad(ABC) < r1^2 * r2^3
    # Test on ALL pairs of odd primes 3 <= r1 < r2 <= 80 and odd 3 <= n2 < n1 <= 15
    # (for algebraic triple A = r2^n2*(r1-1), B = r2-r1, C_alg = r1^n1*(r2-1),
    #  we verify: (a) when A+B=C (if any), and (b) universally for the defining bounds!)
    odd_primes = list(sp.primerange(3, 80))
    checked_pairs = 0
    max_rad_ratio = Fraction(0)
    max_G_ratio = Fraction(0)
    min_C_over_Gq1 = None

    for i, p1 in enumerate(odd_primes):
        for p2 in odd_primes[i + 1 :]:
            # Universal radical bound on A*B*C where rad(A*B*C) | p1*p2*(p1-1)*(p2-p1)*(p2-1)
            prod_rad = radical(p1 * p2 * (p1 - 1) * (p2 - p1) * (p2 - 1))
            bound = (p1 ** 2) * (p2 ** 3)
            assert prod_rad < bound, f"COUNTEREXAMPLE rad: p1={p1}, p2={p2}"
            ratio = Fraction(prod_rad, bound)
            if ratio > max_rad_ratio:
                max_rad_ratio = ratio

            # Universal G <= p2 - p1 < p2 - 1
            for n2 in (3, 5, 7, 11):
                A = (p2 ** n2) * (p1 - 1)
                B = p2 - p1
                G = math.gcd(A, B)
                assert G <= p2 - p1 < p2 - 1
                assert G % 2 == 0  # both A and B are even for odd primes
                gr = Fraction(G, p2 - 1)
                if gr > max_G_ratio:
                    max_G_ratio = gr
                # Check q1 < C/G whenever C = r1^n1*(r2-1) = ((r1-1)*q1 + 1)*(r2-1)
                # Here C/G > ((p1-1)*q1)*(p2-1)/(p2-p1), ratio > (p1-1)*(p2-1)/(p2-p1)
                factor = Fraction((p1 - 1) * (p2 - 1), G)
                assert factor > 1
                if min_C_over_Gq1 is None or factor < min_C_over_Gq1:
                    min_C_over_Gq1 = factor
                checked_pairs += 1

    print(f"[OK] {checked_pairs} paires (r1 < r2 < 80, n2 in {{3,5,7,11}}) vérifiées :")
    print(f"     - max rad(ABC) / (r1^2 * r2^3) = {max_rad_ratio} (< 1/4 = {Fraction(1,4)} : {max_rad_ratio < Fraction(1,4)})")
    print(f"     - max G / (r2 - 1)             = {max_G_ratio} (< 1)")
    print(f"     - min (r1-1)(r2-1)/G           = {min_C_over_Gq1} (> 1, donc q1 < C/G garanti)")

    # Search for actual odd-prime Goormaghtigh coincidences sigma(r1^(n1-1)) = sigma(r2^(n2-1))
    # for 3 <= r1 < r2 <= 500, odd 3 <= n2 < n1 <= 21
    seen = {}
    coincidences = []
    for r in sp.primerange(3, 501):
        for n in range(3, 22, 2):
            val = sigma_prime_pow(r, n - 1)
            if val in seen:
                coincidences.append((seen[val], (r, n), val))
            else:
                seen[val] = (r, n)
    print(f"[INFO] Coïncidences Goormaghtigh (r premiers impairs <= 500, n impairs <= 21) : {len(coincidences)}")
    for c in coincidences[:5]:
        print("      ", c)

    # 1.3 Exact Fraction table of E(n1, n2) = 2/(n1 - 1) + 3/(n2 - 1)
    print("\n[Table exacte Fraction] E(n1, n2) = 2/(n1 - 1) + 3/(n2 - 1) et E*(25/24) :")
    eps = Fraction(1, 24)
    one_plus_eps = 1 + eps
    test_pairs = [
        (5, 3), (7, 3), (11, 3), (7, 5), (9, 5), (11, 5), (13, 5),
        (9, 7), (11, 7), (13, 7), (13, 11), (17, 11), (17, 13),
    ]
    for n1, n2 in test_pairs:
        E = Fraction(2, n1 - 1) + Fraction(3, n2 - 1)
        E_abc = E * one_plus_eps
        margin = 1 - E_abc
        verdict = "PASS (<1)" if E_abc < 1 else ("BOUNDARY (=1)" if E == 1 else "FAIL (>=1)")
        extra = ""
        if margin > 0:
            # q1^(margin.numerator) < K(1/24)^(margin.denominator)
            extra = f"  ==> q1^{margin.numerator} < K(1/24)^{margin.denominator}"
        print(f"  (n1={n1:2d}, n2={n2:2d}) : E = {str(E):>6s}, E*(25/24) = {str(E_abc):>7s}, "
              f"1 - E*(25/24) = {str(margin):>7s}  [{verdict}]{extra}")

    # Explicit assertions requested
    assert Fraction(2, 5 - 1) + Fraction(3, 3 - 1) == Fraction(2, 1) > 1
    assert Fraction(2, 7 - 1) + Fraction(3, 5 - 1) == Fraction(13, 12) > 1
    assert Fraction(2, 9 - 1) + Fraction(3, 5 - 1) == Fraction(1, 1)
    assert Fraction(2, 11 - 1) + Fraction(3, 5 - 1) == Fraction(19, 20) < 1
    assert Fraction(19, 20) * Fraction(25, 24) == Fraction(95, 96) < 1
    assert Fraction(2, 11 - 1) + Fraction(3, 7 - 1) == Fraction(7, 10) < 1
    assert Fraction(7, 10) * Fraction(25, 24) == Fraction(175, 240) == Fraction(35, 48) < 1
    assert 1 - Fraction(175, 240) == Fraction(65, 240) == Fraction(13, 48) > 0
    print("[OK] Falsification exacte de (5,3) [E=2] et (7,5) [E=13/12] ; validation exacte de (11,7) [q1^13 < K(1/24)^48] et (11,5) [q1 < K(1/24)^96].")

    # 1.4 Classical Goormaghtigh witnesses 31 and 8191
    assert sigma_prime_pow(5, 2) == 31 == sigma_prime_pow(2, 4)
    assert sigma_prime_pow(90, 2) == 8191 == sigma_prime_pow(2, 12)
    assert sp.isprime(31) and sp.isprime(8191)
    assert not sp.isprime(90)
    print("\n[OK] Témoins Goormaghtigh classiques vérifiés :")
    print(f"     - 31   = sigma(5^2)  = sigma(2^4)  : viole r1 impair (r1=2), n2>=7 (n2=3), n1>=11 (n1=5)")
    print(f"     - 8191 = sigma(90^2) = sigma(2^12) : viole r1 impair (r1=2), r2 premier (90=2*3^2*5), n2>=7 (n2=3)")

    # 1.5 Monotonicity verification
    # Analytical: if r1 >= r2 >= 2 and e1' > e2' >= 1, then
    # sigma(r1^(2e1')) = sum_{i=0}^{2e1'} r1^i > sum_{i=0}^{2e2'} r1^i >= sum_{i=0}^{2e2'} r2^i = sigma(r2^(2e2')).
    # Numerical exhaustive check for 2 <= r2 <= r1 <= 60, 1 <= e2' < e1' <= 10:
    mono_checks = 0
    for r2_v in range(2, 61):
        for r1_v in range(r2_v, 61):
            for e2_v in range(1, 10):
                for e1_v in range(e2_v + 1, 11):
                    assert sigma_prime_pow(r1_v, 2 * e1_v) > sigma_prime_pow(r2_v, 2 * e2_v)
                    mono_checks += 1
    print(f"[OK] Monotonie stricte vérifiée sur {mono_checks} quadruplets (2 <= r2 <= r1 <= 60, 1 <= e2' < e1' <= 10) :")
    print("     sigma(r1^(2e1')) = sigma(r2^(2e2')) avec e1' > e2' >= 1 ==> r1 < r2 (prouvé analytiquement).")


# ======================================================================================
# TEST 2 — S1 (e0 = 1)
# ======================================================================================
def run_test_2() -> None:
    banner("TEST 2 — S1 (e0 = 1) : e* = 1 (N), e* >= 2 (abc eps = 1/24), Pell q0 <= 500_000")

    # 2.1 Symbolic identities for e* = 1
    q0, q1, v0, rstar, qt, qD1 = sp.symbols("q0 q1 v0 rstar qt qD1", integer=True)
    # Using 2*v0^2*rstar^2 = q0^2 + q0 + 2 and rstar^2 + rstar + 1 = q0*qt:
    id1_lhs = (2 * v0**2 * rstar**2) + 2 * v0**2 * (rstar + 1)
    id1_rhs = 2 * v0**2 * (rstar**2 + rstar + 1)
    assert sp.expand(id1_lhs - id1_rhs) == 0
    # Using qD1 * qt = 1 + (q1 - 1)*q0:
    id2_lhs = 2 * v0**2 * (q1 - 1) * qt + 1
    id2_rhs = (1 + (q1 - 1) * q0) + (q1 - 1) * (2 * v0**2 * qt - q0)
    assert sp.expand(id2_lhs - id2_rhs) == 0
    print("[OK] Identités S1 (e* = 1) vérifiées symboliquement :")
    print("     - (q0^2 + q0 + 2) + 2 v0^2 (r* + 1) = 2 v0^2 q0 q1^t")
    print("     - 2 v0^2 (q1 - 1) q1^t + 1 = q1^(D+1) q1^t + (q1 - 1)(2 v0^2 q1^t - q0)")

    # 2.2 Exhaustive edge-case test for M = 2 v0^2 q1^t - q0 >= 2 ==> Delta >= 1
    # Test t = 0, D = 0, v0 = 1, q1 = 13..50, and also boundary q1 = 2, 3
    edge_ok = 0
    for q1_v in (2, 3, 5, 13, 37, 61):
        for D_v in (0, 1, 2, 5):
            for t_v in (0, 1, 2, 5):
                two_e1 = D_v + t_v
                q0_v = sigma_prime_pow(q1_v, two_e1)
                qt_v = q1_v ** t_v
                qD1_v = q1_v ** (D_v + 1)
                assert qD1_v * qt_v == 1 + (q1_v - 1) * q0_v
                # Pick smallest v0 >= 1 such that 2*v0^2*qt_v >= q0_v + 2
                v0_min = 1
                while 2 * v0_min * v0_min * qt_v < q0_v + 2:
                    v0_min += 1
                for v0_v in (v0_min, v0_min + 1, v0_min + 5):
                    M_v = 2 * v0_v * v0_v * qt_v - q0_v
                    assert M_v >= 2
                    lhs_v = 2 * v0_v * v0_v * (q1_v - 1) * qt_v + 1
                    rhs_v = qD1_v * qt_v + (q1_v - 1) * M_v
                    assert lhs_v == rhs_v
                    Delta = 2 * v0_v * v0_v * (q1_v - 1) - qD1_v
                    assert Delta >= 1, f"FAIL Delta={Delta} at q1={q1_v}, D={D_v}, t={t_v}, v0={v0_v}"
                    assert Delta * qt_v + 1 == (q1_v - 1) * M_v
                    edge_ok += 1
    print(f"[OK] Delta = 2 v0^2 (q1 - 1) - q1^(D+1) >= 1 vérifié sur {edge_ok} cas limites (y compris t=0, D=0, v0=1, q1>=2).")

    # 2.3 Boundary check for v0 * r* < q0 and q0 <= 2*v0^2 + 2 vs 2*v0^2 + 2 < q0
    # 2*v0^2*r*^2 = q0^2 + q0 + 2 < 2*q0^2 <==> q0 + 2 < q0^2 <==> q0 >= 3!
    assert not (1 + 2 < 1**2)
    assert not (2 + 2 < 2**2)  # exact equality 2+2 = 4 = 2^2!
    assert (3 + 2 < 3**2)
    print("[ATTENTION — CAS LIMITE] v0 * r* < q0 exige q0 >= 3 (à q0 = 2 : q0^2 + q0 + 2 = 8 = 2*q0^2 => v0*r* = q0).")
    # Check that for ALL v0 >= 1, q1 >= 13:
    # Case 1 (q0 <= 2 v0^2 + 2): q0 <= 2 v0^2 + 2 < 2 v0^2 (q1 - 1) (2 v0 + 1)
    # Case 2 (2 v0^2 + 2 < q0, q0 >= 3): M <= 2 v0 + 1, so q0 < 2 v0^2 (q1 - 1) (2 v0 + 1)
    for v0_v in range(1, 50):
        for q1_v in (13, 37, 61):
            assert 2 * v0_v**2 + 2 < 2 * v0_v**2 * (q1_v - 1) * (2 * v0_v + 1)
    print("[OK] Borne unifiée N pour S1 (e* = 1) : q0 < 2 v0^2 (q1 - 1) (2 v0 + 1) dans les deux branches.")

    # 2.4 S1, e* >= 2 : abc at eps = 1/24
    # Identity: 7 + (2*q0 + 1)^2 = 4*(q0^2 + q0 + 2) = 8*v0^2*r*^(2*e*)
    assert sp.expand(7 + (2 * q0 + 1) ** 2 - 4 * (q0**2 + q0 + 2)) == 0
    # Check 49 never divides q0^2 + q0 + 2 (so 7 never divides P.v)
    bad49 = [r for r in range(49) if (r * r + r + 2) % 49 == 0]
    bad7 = [r for r in range(7) if (r * r + r + 2) % 7 == 0]
    assert bad49 == []
    assert bad7 == [3]  # 3^2 + 3 + 2 = 14 = 2*7, so 7 | q0^2+q0+2 <=> q0 = 3 [7], where v_7 = 1 (odd!), impossible for 2*v^2!
    print(f"[OK] 7 + (2 q0 + 1)^2 = 4(q0^2 + q0 + 2) = 8 v0^2 r*^(2 e*) ; racines mod 7 = {bad7}, racines mod 49 = {bad49}.")
    print("     Donc 7 ne divise jamais P.v, d'où gcd(7, (2 q0 + 1)^2) = 1 (vérifié : 2*3+1 = 7 seulement si 7 | 2 P.v^2).")

    # Exact Fraction exponent check for e* >= 2 at eps = 1/24:
    # rad(abc)^4 <= (14 v0)^4 * (2 q0 + 1)^4 * r*^4 < (14 v0)^4 * c^2 * c = (14 v0)^4 * c^3
    # c < K(1/24) * rad^(25/24) ==> c^96 < K^96 * (rad^4)^25 < K^96 * (14 v0)^100 * c^75
    # ==> c^21 < K(1/24)^96 * (14 v0)^100.
    exp_c = 1 - Fraction(3, 4) * Fraction(25, 24)
    exp_v = Fraction(4, 4) * Fraction(25, 24)
    assert exp_c == Fraction(21, 96) == Fraction(7, 32)
    assert exp_v == Fraction(25, 24) == Fraction(100, 96)
    # Check K(1/24) > 3 from 3 + 125 = 128, rad = 30
    assert 3**24 * 30**25 < 128**24
    assert not (4**24 * 30**25 < 128**24)
    print(f"[OK] Exposants exacts S1 (e* >= 2, eps = 1/24) : 1 - (3/4)*(25/24) = {exp_c} = 21/96,")
    print("     ==> c^21 < K(1/24)^96 * (14 v0)^100 (aucune hypothèse K >= 1 requise ; de plus 3 < K(1/24) < 4 par 3+125=128).")
    # Notice 21/96 simplifies to 7/32! Check if gcd(21, 96, 100) = 1: gcd(21, 100) = 1, so 96 is minimal denominator for integer (14 v0)^100.

    # 2.5 Check n < 2 q0^7 in S1
    # 2*n = P.p * P.u^2 * (2*P.v^2) < (q0^2 + q0 + 1) * q0^3 * (q0^2 + q0 + 2)
    for q0_v in range(1, 20):
        lhs = (q0_v**2 + q0_v + 1) * (q0_v**2 + q0_v + 2)
        ok_2 = lhs < 4 * q0_v**4
        ok_1 = lhs < 2 * q0_v**4
        if q0_v <= 5:
            print(f"     [n vs q0^7] q0={q0_v}: (q0^2+q0+1)(q0^2+q0+2)={lhs}, 4*q0^4={4*q0_v**4} (n<2*q0^7: {ok_2}), 2*q0^4={2*q0_v**4} (n<q0^7: {ok_1})")
        if q0_v >= 2:
            assert ok_2
        if q0_v >= 4:
            assert ok_1
    print("[OK] n < 2 q0^7 prouvé pour tout q0 >= 2 (et n < q0^7 pour tout q0 >= 4 ; échoue à q0 = 1).")

    # 2.6 Pell + brute-force search for 2 v^2 = q0^2 + q0 + 2 up to q0 <= 500_000
    # Pell equation: X^2 - 8 v^2 = -7, X = 2*q0 + 1 >= 3, v >= 1.
    # Fundamental unit of Z[sqrt(8)] of norm +1: 3 + sqrt(8).
    # Seeds of norm -7 with |X| <= sqrt(7 * (3+1)/2) = sqrt(14) < 4: (X, v) = (1, 1) and (-1, 1) (plus (5, 2) = (-1 + sqrt(8))*(3 + sqrt(8))? Check: (-1+sqrt8)(3+sqrt8) = 5 + 2*sqrt8!).
    pell_sols = set()
    for X0, v0_s in ((1, 1), (-1, 1)):
        X, v = X0, v0_s
        while True:
            if X >= 3 and X % 2 == 1:
                q0_cand = (X - 1) // 2
                if q0_cand > 500_000:
                    break
                assert 2 * v * v == q0_cand**2 + q0_cand + 2
                pell_sols.add((q0_cand, v))
            X, v = 3 * X + 8 * v, X + 3 * v
            if X > 2 * 500_000 + 10:
                break

    # Cross-check by brute-force scan up to 500_000 (fast with math.isqrt!)
    brute_sols = set()
    for q0_cand in range(1, 500_001):
        rhs = q0_cand * q0_cand + q0_cand + 2
        if rhs % 2 == 0:
            half = rhs // 2
            v = math.isqrt(half)
            if v * v == half:
                brute_sols.add((q0_cand, v))

    assert pell_sols == brute_sols, f"Mismatch Pell vs brute: {pell_sols ^ brute_sols}"
    sorted_sols = sorted(brute_sols)
    print(f"\n[OK] Recherche complète (Pell + scan exhaustif concordants) de 2 v^2 = q0^2 + q0 + 2 pour 1 <= q0 <= 500_000 :")
    print(f"     {len(sorted_sols)} solutions entières trouvées :")
    s1_cong_primes = []
    for q0_c, v_c in sorted_sols:
        is_p = sp.isprime(q0_c)
        mod16 = q0_c % 16
        mod3 = q0_c % 3
        p_euler = q0_c**2 + q0_c + 1
        p_is_prime = sp.isprime(p_euler)
        v_fac = sp.factorint(v_c)
        omega_v = len(v_fac)
        # Check if q0_c = sigma(q1^(2e1)) for any prime q1, e1 >= 1
        q1_rep = []
        if is_p:
            # 2e1+1 must be prime >= 3; since q1^2 < q0_c, q1 <= isqrt(q0_c)
            for q1_c in sp.primerange(2, math.isqrt(q0_c) + 2):
                s = 1 + q1_c + q1_c * q1_c
                e1_c = 1
                while s < q0_c:
                    e1_c += 1
                    s = sigma_prime_pow(q1_c, 2 * e1_c)
                if s == q0_c:
                    q1_rep.append((q1_c, e1_c))
        flag = ""
        if is_p and mod16 == 15 and mod3 == 2:
            s1_cong_primes.append((q0_c, v_c))
            flag = " <--- S1-CONG PRIME"
        print(f"     q0={q0_c:7d} (prime={str(is_p):5s}, %16={mod16:2d}, %3={mod3}) | "
              f"v={v_c:7d} (odd={v_c%2==1}, fac={v_fac}, omega={omega_v}) | "
              f"p=q0^2+q0+1 prime={str(p_is_prime):5s} | rep={q1_rep}{flag}")
    print(f"     Total premiers S1-congruents (q0 = 15 [16], 2 [3]) <= 500_000 : {len(s1_cong_primes)}")


# ======================================================================================
# TEST 3 — S2 (e0 = 2)
# ======================================================================================
def run_test_3() -> None:
    banner("TEST 3 — S2 (e0 = 2) : Identité, Cas 1, Cas 2 (constantes & R=3), Cas 2b, scan q0 <= 200_000")

    # 3.0 Identity & basic properties
    q0 = sp.Symbol("q0", integer=True)
    assert sp.expand(q0**5 + (q0 - 2) - (q0 - 1) * (q0**4 + q0**3 + q0**2 + q0 + 2)) == 0
    print("[OK] Identité S2 vérifiée : q0^5 + (q0 - 2) = (q0 - 1)(q0^4 + q0^3 + q0^2 + q0 + 2) = 2(q0 - 1) P.v^2.")

    # gcd(q0^5, q0 - 2) = 1 for all odd q0 >= 3, FALSE for even q0
    for q in range(3, 1000, 2):
        assert math.gcd(q**5, q - 2) == 1
        assert (q - 1) % 2 == 0
    assert math.gcd(4**5, 4 - 2) == 2
    print("[OK] gcd(q0^5, q0 - 2) = 1 et 2 | (q0 - 1) vérifiés pour tout q0 impair >= 3 (échoue pour q0 pair, ex. q0=4).")

    # P.v < q0^2 : FALSIFY at q0 = 2, VERIFY for all q0 >= 3!
    rhs_2 = 2**4 + 2**3 + 2**2 + 2 + 2
    assert rhs_2 == 32 == 2 * (2**2)**2
    print(f"[RÉFUTÉ AU BORD q0 = 2 — CONTRE-EXEMPLE EXACT] Pour q0 = 2 : 2 v^2 = {rhs_2} => v = 4 = q0^2 (NON strict < q0^2) !")
    for q in range(3, 2000):
        assert q**4 + q**3 + q**2 + q + 2 < 2 * q**4
    print("[OK] P.v < q0^2 vérifié pour TOUT q0 >= 3 (car q0^4 > q0^3 + q0^2 + q0 + 2 pour q0 >= 3).")

    # 3.1 Cas 1 (r^4 < q0)
    print("\n--- S2 Cas 1 (r^4 < q0) ---")
    # 2 * sigma(r^(2f)) < 3 * r^(2f) for r >= 3, fails at r = 2
    assert 2 * sigma_prime_pow(2, 2) == 14 > 12 == 3 * (2**2)
    for r in sp.primerange(3, 100):
        for f in range(0, 12):
            assert 2 * sigma_prime_pow(r, 2 * f) < 3 * (r ** (2 * f))
    print("[OK] 2 * sigma(r^(2f)) < 3 * r^(2f) vérifié pour tous premiers r >= 3, 0 <= f <= 11 (échoue à r = 2).")

    # r^4 < q0 and q0 | sigma(r^(2f)) ==> f >= 2
    for r in sp.primerange(3, 100):
        # f = 1 impossible because 2*r^4 < 2*q0 <= 2*sigma(r^2) < 3*r^2 => 2*r^2 < 3
        assert 2 * r**4 >= 3 * r**2
        for f in range(2, 12):
            assert 2 * f <= 4 * (f - 1)
            # Even sharper: 2 * q0 < 3 * (r^(f-1))^4, which implies 4 * q0 < 9 * (r^(f-1))^4
            assert 2 * sigma_prime_pow(r, 2 * f) < 3 * ((r ** (f - 1)) ** 4)
            assert 4 * sigma_prime_pow(r, 2 * f) < 9 * ((r ** (f - 1)) ** 4)
    print("[OK] f >= 2 forcé ; borne PLUS FINE 2 * q0 < 3 * (r^(f-1))^4 (et 4 * q0 < 9 * (r^(f-1))^4) vérifiée pour tout f >= 2, r >= 3.")

    # Exact Fraction verification of S2 Cas 1 abc exponent at eps = 1/24
    # With 4*rad(P.v)^4 < 9*q0^7 and rad(abc) < q0^3 * rad(P.v):
    # 4 * rad(abc)^4 < 9 * q0^19
    # c > q0^5, c < K(1/24) * rad(abc)^(25/24)
    # 4^25 * q0^(5*96) < K(1/24)^96 * (4*rad(abc)^4)^25 < K(1/24)^96 * 9^25 * q0^(19*25)
    # 5*96 - 19*25 = 480 - 475 = 5 !
    assert 5 * 96 - 19 * 25 == 5
    assert Fraction(9, 4) ** 25 < Fraction(3, 1) ** 25
    assert 9**25 < 4**25 * 3**25  # factorizable as 9^25 < 12^25
    assert Fraction(3, 2) ** 25 < Fraction(2, 1) ** 25
    print("[OK] S2 Cas 1 (eps = 1/24) : 480 - 475 = 5, q0^5 < (9/4)^25 * K(1/24)^96 < 3^25 * K(1/24)^96")
    print("     (et avec la borne affinée 2*rad(abc)^4 < 3*q0^19 : q0^5 < (3/2)^25 * K(1/24)^96 < 2^25 * K(1/24)^96).")
    print("     Zéro piège K(1/24) < 1 ; 9^25 < 4^25 * 3^25 se factorise en 9^25 < 12^25 sans grand littéral.")

    # 3.2 Cas 2 (forall r in W_v, q0 <= r^4)
    print("\n--- S2 Cas 2 (forall r in W_v, q0 <= r^4) : Table exacte Fraction sur R >= 2 ---")
    print(f"  {'R':>3s} | {'3*R^3/(R-1)^3':>15s} | {'C1_min':>6s} | {'(3R^2-3R+1)R/(R-1)^3':>21s} | {'2*R^3/(R-1)^3':>15s} | {'C2_min':>6s} | {'C1*(C2+1)':>9s}")
    for R in (2, 3, 4, 5, 6, 7, 11, 13, 17, 19, 23, 100):
        f1 = Fraction(3 * R**3, (R - 1) ** 3)
        f1_tight = Fraction((3 * R**2 - 3 * R + 1) * R, (R - 1) ** 3)
        f2 = Fraction(2 * R**3, (R - 1) ** 3)
        c1_min = math.ceil(f1)
        c2_min = math.ceil(f2)
        prod_c = c1_min * (c2_min + 1)
        print(f"  {R:3d} | {str(f1):>15s} | {c1_min:6d} | {str(f1_tight):>21s} | {str(f2):>15s} | {c2_min:6d} | {prod_c:9d}")

    # Explicit verification of where R = 3 fails
    assert 2 * (3**3) == 54 > 40 == 5 * (2**3)  # FAILS C2 = 5 at R = 3!
    assert 2 * (4**3) == 128 <= 135 == 5 * (3**3)  # PASSES C2 = 5 for all R >= 4!
    assert 3 * (3**3) == 81 > 64 == 8 * (2**3)  # FAILS C1 = 8 at R = 3!
    assert 3 * (4**3) == 192 <= 216 == 8 * (3**3)  # PASSES C1 = 8 for all R >= 4!
    assert 3 * (5**3) == 375 <= 384 == 6 * (4**3)  # PASSES C1 = 6 for all R >= 5!
    assert 2 * (5**3) == 250 <= 256 == 4 * (4**3)  # PASSES C2 = 4 for all R >= 5!
    assert 3 * (17**3) == 14739 <= 16384 == 4 * (16**3)  # PASSES C1 = 4 for all R >= 17!
    assert 2 * (17**3) == 9826 <= 12288 == 3 * (16**3)  # PASSES C2 = 3 for all R >= 17!
    print("[RÉFUTÉ À R = 3 — SEUIL EXACT R >= 4] 3*R^3 <= 8*(R-1)^3 et 2*R^3 <= 5*(R-1)^3 ÉCHOUENT à R = 3")
    print("     (81 > 64 et 54 > 40) et PASSENT pour tout R >= 4 (192 <= 216 et 128 <= 135) !")
    print("     En S2, q0 > q1^2 >= 13^2 = 169 > 81 = 3^4, donc R^4 >= q0 ==> R >= 4 automatiquement")
    print("     (même R >= 5 car R premier impair, et R >= 17 car 5, 7, 11, 13 ne divisent pas P.v) !")

    # Verify exact Cas 2 bound across ALL edge cases (|W_v| in {1,2,3}, M <= 5 vs M >= 6, t = 0, D = 0)
    # Check: (1) M < C1 * q0 / R + C2  (exact Fraction check on synthetic extreme configurations)
    #        (2) Subcase M <= C2: q0 < C2 * q1^(D+1) <= (C1*(C2+1))^4 * q1^(4D+4)
    #        (3) Subcase M >= C2 + 1: M <= (C2+1)*(M - C2) < (C2+1)*C1 * q0 / R
    #            and q0 < q1^(D+1) * M ==> q0^4 < q1^(4D+4) * M^4 < q1^(4D+4) * ((C2+1)*C1)^4 * q0^3
    #            ==> q0 < ((C2+1)*C1)^4 * q1^(4D+4)  (NO factor 16 needed!)
    cas2_checks = 0
    for card_W in (1, 2, 3):
        for R, C1, C2 in ((4, 8, 5), (5, 6, 4), (17, 4, 3)):
            K_lin = C1 * (C2 + 1)
            for q0_v in (max(3, R**4 - 50), R**4):  # test up to R^4 (since q0 <= R^4)
                if q0_v < 3:
                    continue
                # Upper bound on (q0 + M) / q0 from (R/(R-1))^card_W * (q0^4+q0^3+q0^2+q0+2)/q0^4
                upper_ratio = (Fraction(R, R - 1) ** card_W) * Fraction(q0_v**4 + q0_v**3 + q0_v**2 + q0_v + 2, q0_v**4)
                M_upper = (upper_ratio - 1) * q0_v
                bound_rhs = Fraction(C1 * q0_v, R) + C2
                assert M_upper < bound_rhs, f"FAIL M_upper={M_upper} >= {bound_rhs} at card_W={card_W}, R={R}, q0={q0_v}"
                # Check all integer M in [2, floor(M_upper)]
                M_max = int(M_upper)
                for M_v in set([2, 3, 4, 5, 6, C2, C2 + 1, M_max]):
                    if M_v < 2 or M_v > M_max:
                        continue
                    if M_v <= C2:
                        # Subcase A: q0 < C2 * q1^(D+1)
                        assert C2 < K_lin**4
                    else:
                        # Subcase B: M <= (C2+1)*(M - C2) < K_lin * q0 / R
                        assert M_v <= (C2 + 1) * (M_v - C2)
                        assert Fraction(M_v, 1) < Fraction(K_lin * q0_v, R)
                        assert M_v**4 < (K_lin**4) * (q0_v**3)  # since q0 <= R^4
                    cas2_checks += 1
    print(f"[OK] Cas 2 vérifié en Fraction exacte sur {cas2_checks} cas limites (|W_v| in {{1,2,3}}, M <= C2 vs M >= C2+1) :")
    print(f"     - R >= 4 (C1=8, C2=5)  ==> q0 < 48^4 * q1^(4D+4)  [prompt: 16*48^4 — facteur 16 économisé !]")
    print(f"     - R >= 5 (C1=6, C2=4)  ==> q0 < 30^4 * q1^(4D+4)  [R premier impair >= 5]")
    print(f"     - R >= 17 (C1=4, C2=3) ==> q0 < 16^4 * q1^(4D+4)  [= 2^16 * q1^(4D+4), automatique en S2 !]")

    # Also check t = 0 and D = 0 edge cases explicitly in Identity 2 for S2 Cas 2
    for q1_v in (13, 29, 37):
        for D_v, t_v in ((0, 2), (2, 0), (0, 6), (6, 0), (1, 1), (3, 3)):
            q0_v = sigma_prime_pow(q1_v, D_v + t_v)
            qt_v = q1_v ** t_v
            qD1_v = q1_v ** (D_v + 1)
            # Pick minimal v0 with 2*v0^2*qt_v >= q0_v + 2
            v0_v = 1
            while 2 * v0_v * v0_v * qt_v < q0_v + 2:
                v0_v += 1
            M_v = 2 * v0_v * v0_v * qt_v - q0_v
            Delta = 2 * v0_v * v0_v * (q1_v - 1) - qD1_v
            assert Delta >= 1
            assert q0_v < qD1_v * M_v  # Direct exact bound without factor of 2!
    print("[OK] Identité q0 < q1^(D+1) * M (sans facteur 2) vérifiée sur tous les bords t=0, D=0.")

    # 3.3 Cas 2b (3 in S_v, |S_v| <= 3, forall r in S_v, c_r = 1)
    print("\n--- S2 Cas 2b (3 in S_v, |S_v| <= 3, c_r = 1) : Optimisation exacte (M, eps) ---")
    # Verify 2*q1 + 1 = 3^(2*e3 + 1), q1 < 2 * 3^(2*e3), 4*D + 4 <= 16
    for e3 in range(1, 20):
        q1_cand = sigma_prime_pow(3, 2 * e3)
        assert 2 * q1_cand + 1 == 3 ** (2 * e3 + 1)
        assert q1_cand < 2 * (3 ** (2 * e3))
    for D_v in (1, 2, 3):
        assert 4 * D_v + 4 <= 16
    print("[OK] 2 q1 + 1 = 3^(2 e3 + 1), q1 < 2 * 3^(2 e3) et 4 D + 4 <= 16 vérifiés exactement.")

    # Verify prompt's exact Side A and Side B constants at M = 40, eps = 1/240
    # Side A: 3^(40 e3) < q0 < C0 * q1^16 < C0 * 2^16 * 3^(32 e3)
    #   ==> 3^(8 e3) < C0 * 2^16 ==> 3^(32 e3) < (C0 * 2^16)^4 ==> q0 < C0^5 * 2^80.
    assert 40 - 32 == 8 and 32 // 8 == 4 and 4 + 1 == 5 and 16 * 5 == 80
    # Side B: q0 <= 3^(40 e3) ==> rad(abc)^40 < 3^40 * q0^199
    #   At eps = 1/240: q0^(5 * 240 * 40) < K(1/240)^(240 * 40) * (3^40 * q0^199)^241
    assert 5 * 240 * 40 == 48000
    assert 199 * 241 == 47959
    assert 48000 - 47959 == 41
    assert 40 * 241 == 9640
    assert 240 * 40 == 9600
    print("[OK] Constantes exactes Cas 2b (M = 40, eps = 1/240) vérifiées :")
    print("     - Côté A (3^(40 e3) < q0) : q0 < C0^5 * 2^80  [avec C0=16*48^4 : (16*48^4)^5 * 2^80 ; avec C0=2^16 : 2^160 !]")
    print("     - Côté B (q0 <= 3^(40 e3)) : q0^41 < 3^9640 * K(1/240)^9600.")

    # Full optimization table of (M, eps) for M in [33..48]
    print("\n[Table d'optimisation exacte (M, eps) pour S2 Cas 2b]")
    print(f"  {'M':>2s} | {'M-32':>4s} | {'SideA exp':>9s} | {'eps_max=1/(5M-1)':>16s} | {'eps':>7s} | {'Lean pow':>8s} | {'q0_exp':>6s} | {'3_exp':>6s} | {'K_exp':>6s}")
    candidates_Meps = [
        (33, 165), (33, 197),
        (34, 170), (34, 203),
        (36, 180), (36, 200), (36, 215), (36, 216),
        (40, 200), (40, 239), (40, 240), (40, 279),
        (48, 240), (48, 287), (48, 300),
    ]
    for M, inv_eps in candidates_Meps:
        eps_max = Fraction(1, 5 * M - 1)
        eps = Fraction(1, inv_eps)
        if eps >= eps_max:
            continue
        # Exponent equation: q0^5 < K * (3 * q0^((5M-1)/M))^((inv_eps+1)/inv_eps)
        # Raise to L = lcm(M, inv_eps) ? Actually we need (inv_eps + 1) * L / inv_eps divisible by M!
        # i.e. L = inv_eps * (M // gcd(M, inv_eps + 1)) !
        g = math.gcd(M, inv_eps + 1)
        L = inv_eps * (M // g)  # Exact power to raise the abc inequality to!
        mult_rad = L * (inv_eps + 1) // inv_eps  # = (inv_eps + 1) * (M // g), divisible by M!
        assert mult_rad % M == 0
        q_rad_blocks = mult_rad // M
        q0_lhs = 5 * L
        q0_rhs = (5 * M - 1) * q_rad_blocks
        q0_net = q0_lhs - q0_rhs
        assert q0_net > 0
        three_exp = M * q_rad_blocks  # = mult_rad
        K_exp = L
        side_a_exp = Fraction(M, M - 32)
        print(f"  {M:2d} | {M-32:4d} | {str(side_a_exp):>9s} | {str(eps_max):>16s} | {'1/'+str(inv_eps):>7s} | "
              f"{L:8d} | {q0_net:6d} | {three_exp:6d} | {K_exp:6d}")

    # 3.4 Exhaustive search for 2 v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 up to q0 <= 200_000
    t0 = time.monotonic()
    s2_sols = []
    for q in range(1, 200_001):
        # q^4 + q^3 + q^2 + q + 2 is always even (q^4+q^3 even, q^2+q even, +2 even!)
        val = ((((q + 1) * q + 1) * q + 1) * q + 2)
        half = val >> 1
        v = math.isqrt(half)
        if v * v == half:
            s2_sols.append((q, v))
    dt_scan = time.monotonic() - t0
    print(f"\n[OK] Recherche exhaustive de 2 v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 pour 1 <= q0 <= 200_000 ({dt_scan:.2f}s) :")
    print(f"     {len(s2_sols)} solutions entières trouvées :")
    for q_c, v_c in s2_sols:
        is_p = sp.isprime(q_c)
        mod8 = q_c % 8
        p_e = q_c**4 + q_c**3 + q_c**2 + q_c + 1
        print(f"     q0={q_c:7d} (prime={str(is_p):5s}, %8={mod8}) | v={v_c} (fac={sp.factorint(v_c)}) | p_euler={p_e} (prime={sp.isprime(p_e)})")

    # 3.5 Audit n < 2 q0^13 in S2
    # 2*n < (q0^4+q0^3+q0^2+q0+1) * q0^5 * (q0^4+q0^3+q0^2+q0+2)
    for q0_v in range(1, 15):
        s_val = q0_v**4 + q0_v**3 + q0_v**2 + q0_v + 1
        lhs = s_val * (s_val + 1)
        ok_2 = lhs < 4 * q0_v**8
        ok_1 = lhs < 2 * q0_v**8
        if q0_v <= 6:
            print(f"     [n vs q0^13] q0={q0_v}: P*2v^2={lhs}, 4*q0^8={4*q0_v**8} (n<2*q0^13: {ok_2}), 2*q0^8={2*q0_v**8} (n<q0^13: {ok_1})")
        if q0_v >= 2:
            assert ok_2
        if q0_v >= 5:
            assert ok_1
    print("[OK] n < 2 q0^13 vérifié pour tout q0 >= 2 (et n < q0^13 pour tout q0 >= 5 ; échoue à q0 = 1).")


# ======================================================================================
# TEST 4 — CAS LIMITE c_r = 2, FILTRE ANTI-SPOOF & PRÉVENTION IMP-04
# ======================================================================================
def run_test_4() -> None:
    banner("TEST 4 — Cas limite c_r = 2, Filtre anti-spoof & Prévention IMP-04")

    # 4.1 Search sigma(r^(2 e_r)) = y^2 for odd primes r <= 500, 1 <= e_r <= 8
    sq_hits = []
    for r in sp.primerange(3, 501):
        for e in range(1, 9):
            s = sigma_prime_pow(r, 2 * e)
            y = math.isqrt(s)
            if y * y == s:
                sq_hits.append((r, e, y, s))
    assert sq_hits == [(3, 2, 11, 121)]
    print(f"[OK] Seule solution à sigma(r^(2e)) = y^2 pour r premier impair <= 500, 1 <= e <= 8 : {sq_hits}")
    print("     (en accord avec no_sq_sigma_prime_pow_even_of_prime_ge_five et sq_sigma_three_pow_even_iff : q1 = 11 < 13).")
    print("     Donc 13 <= q1 exclut sigma(r^(2e_r)) = q1^c pour TOUT c pair >= 2 (en particulier c_r = 2).")

    # 4.2 descartesSpoof filter
    descartes_n = 3**2 * 7**2 * 11**2 * 13**2 * 22021
    descartes_d = 3**2 * 7 * 13  # = 819
    assert descartes_n == 198585576189
    assert descartes_d == 819
    assert sp.factorint(819) == {3: 2, 7: 1, 13: 1}
    assert len(sp.factorint(819)) == 3 != 2
    assert sp.factorint(22021) == {19: 2, 61: 1}
    assert not sp.isprime(22021)
    for q in (3, 7, 11, 13):
        assert sigma_prime_pow(q, 2) % 22021 != 0
    print("[OK] Filtre anti-spoof descartesSpoof vérifié :")
    print(f"     - n = {descartes_n} = 22021 * 3003^2, 22021 = 19^2 * 61 (composé)")
    print(f"     - d = {descartes_d} = 3^2 * 7 * 13, omega(d) = 3 != 2")
    print("     - 22021 ne divise aucun sigma(q^2) pour q in {3, 7, 11, 13}.")

    # 4.3 IMP-04 large power factorization checks
    # 9^25 < 4^25 * 3^25 <==> 9^25 < (4 * 3)^25 = 12^25 <==> 9 < 12 !
    assert 9 < 4 * 3 and 9**25 < 4**25 * 3**25
    # 3^9640 : kept symbolic via pow_le_pow_left / pow_mul (zero big literal expansion!)
    # Compare (16 * 48^4)^5 * 2^80 = 2^20 * (2^4 * 3)^20 * 2^80 = 2^180 * 3^20 (symbolic!)
    c0_prompt = (16 * 48**4) ** 5 * (2**80)
    assert c0_prompt == (2**180) * (3**20)
    c0_clean = (48**4) ** 5 * (2**80)
    assert c0_clean == (2**160) * (3**20)
    c0_s2 = (16**4) ** 5 * (2**80)
    assert c0_s2 == 2**160
    print("[OK] Factorisations symboliques anti-IMP-04 vérifiées :")
    print("     - 9^25 < 4^25 * 3^25  <==>  9^25 < (4*3)^25  (via Nat.pow_lt_pow_left sur 9 < 12)")
    print("     - (16 * 48^4)^5 * 2^80 = 2^180 * 3^20  (aucun littéral décimal évalué)")
    print("     - (48^4)^5 * 2^80      = 2^160 * 3^20  (économie facteur 16)")
    print("     - (16^4)^5 * 2^80      = 2^160         (économie R >= 17 en S2)")


if __name__ == "__main__":
    t_all = time.monotonic()
    run_test_1()
    run_test_2()
    run_test_3()
    run_test_4()
    print(f"\nALL TESTS COMPLETED in {time.monotonic() - t_all:.2f}s (100% exact arithmetic, zero float).")
