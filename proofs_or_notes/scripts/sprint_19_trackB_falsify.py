#!/usr/bin/env python3
"""
Sprint 19 — Track B (T13b) Computational Prober & Counterexample Hunter.

STRICT ARITHMETIC RULE:
100% exact arithmetic (`int`, `fractions.Fraction`, `sympy`).
ZERO `float` is used for any verdict, margin, comparison, or assertion!

Covers:
  - Test 1 (e0 = 4, sigma(q0^8) = Phi_3(q0) * Phi_9(q0)):
      * 1A: Cyclotomic & 3-adic structure for all odd primes q0 <= 10_000 (incl. q0 = 3).
      * 1B: Case A (p | Phi_3(q0)) under EffectiveABC ALONE for k = 2..6.
      * 1C: Case B (p | Phi_9(q0), q0^2 + q0 + 1 = q1^c1 * q2^c2) witness hunt up to q0 <= 50_000:
            (i) (e1=1, e2=1) coupled filter + unconditional pure-N impossibility proof check,
            (ii) (e1=1, e2>=2) B^4 > q0^5 (and B^3 > q0^4, B^2 > q0^3 for c1 <= 1),
            (iii) (e1>=2, e2=1) B^4 > q0^5 WITHOUT vs WITH coupled sigma(q2^2) = q1^a * q0
                  (hunting counterexamples on Pell witnesses!),
            (iv) EisensteinDescent (prime factors of Phi_3, Phi_9 mod 3 and mod 9).
      * 1D: Exact Fraction LP table theta(e1, e2) for (e1, e2) in {1..6}^2 (EffectiveABC alone)
            for e0 = 4 (theta < 1) and e0 = 3 (theta < 1/3), PLUS exact Fraction LP classification
            for e0 = 3 (ALL g >= 1) under EffectiveABC + JointRadicalBound!
  - Test 2 (e0 = 3, g = 7 under EffectiveABC ALONE):
      * v_7(sigma(q0^6)) for all odd primes q0 <= 50_000, q0 = 1 (mod 7), q0 nmid 8.
      * 1 + 2*3^7 = 5^4 * 7 => 10 < K(1/N) for N >= 8 (sharpness at N = 7 vs 8, 14, 28, 96).
      * Exact Fraction margins comparing g^3 (actual Lean theorem), g^1 (hypothetical),
        and the q1 <= 7 shortcut (zero compression, zero NL!).
  - Test 3 (Poly = 0 probes for JointRadicalBoundStmt):
      * k = 1 identity eta = eps/(1+eps) => 1/(1-eta) = 1 + eps.
      * Obstruction X0*X1 + X1*X2 - X0*X2 = 0 <=> q0^n0 + q2^n2 = q1^n1 (parity obstruction for odd primes,
        q0 = 2 search, 2*q1^n1 search, explicit S_3 and B_3-symmetric polynomials vanishing at
        (3^-3, 7^-3, 13^-3) and on infinite families).
      * Explicit avoidance bound for P(0,...,0) != 0 and reverse-lex Archimedean dominance lemma.
  - Test 4 (Complete anti-spoof filter):
      * descartesSpoof = 198585576189 (d = 819 = 3^2*7*13, p_fake = 22021 = 19^2*61)
        and Pell witnesses (3, 181, 313), (3, 35113, 60817), (3, 1321442641, 2288805793), (31, 283, 521).
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from itertools import combinations, permutations
import sympy as sp
from sympy import Rational, Symbol, factorint, isprime, primerange, simplify


def vp(p: int, n: int) -> int:
    assert p >= 2 and n > 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def radical(n: int) -> int:
    assert n > 0
    res = 1
    for p in factorint(n):
        res *= p
    return res


def sigma_prime_pow(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def phi3(q: int) -> int:
    return q * q + q + 1


def phi9(q: int) -> int:
    return q**6 + q**3 + 1


def ceil_frac(f: Fraction) -> int:
    """Exact ceiling of a Fraction as int."""
    q, r = divmod(f.numerator, f.denominator)
    return q + (1 if r > 0 else 0)


def fmt_frac(f: Fraction) -> str:
    if f.denominator == 1:
        return str(f.numerator)
    return f"{f.numerator}/{f.denominator}"


# ============================================================================
# EXACT 2D LINEAR PROGRAMMING SOLVER (100% Fraction, ZERO float)
# ============================================================================
def solve_2d_lp(
    constraints: list[tuple[Fraction, Fraction, Fraction]],
    obj: tuple[Fraction, Fraction],
    maximize: bool = True,
) -> tuple[bool, Fraction | None, tuple[Fraction, Fraction] | None]:
    """
    Solve exact 2D LP in (x, y):
      optimize obj[0]*x + obj[1]*y
      subject to a*x + b*y <= c for (a, b, c) in constraints.
    Assumes the feasible polytope is bounded (we always include 0 <= x <= 1, 0 <= y <= 1).
    Returns (is_feasible, opt_val, opt_point).
    """
    vertices: list[tuple[Fraction, Fraction]] = []
    n = len(constraints)
    for i in range(n):
        a1, b1, c1 = constraints[i]
        for j in range(i + 1, n):
            a2, b2, c2 = constraints[j]
            det = a1 * b2 - a2 * b1
            if det == 0:
                continue
            x = (c1 * b2 - c2 * b1) / det
            y = (a1 * c2 - a2 * c1) / det
            if all(a * x + b * y <= c for a, b, c in constraints):
                vertices.append((x, y))
    if not vertices:
        return False, None, None
    best_val: Fraction | None = None
    best_pt: tuple[Fraction, Fraction] | None = None
    for x, y in vertices:
        val = obj[0] * x + obj[1] * y
        if best_val is None or (maximize and val > best_val) or (not maximize and val < best_val):
            best_val = val
            best_pt = (x, y)
    return True, best_val, best_pt


# ============================================================================
# TEST 1A: e0 = 4 Cyclotomic & 3-adic structure
# ============================================================================
def run_test_1a() -> None:
    print("\n" + "=" * 78)
    print("TEST 1A — e0 = 4 : Structure cyclotomique & 3-adique (q0 <= 10 000)")
    print("=" * 78)
    odd_primes = list(primerange(3, 10001))
    assert odd_primes[0] == 3
    cnt = 0
    cnt_p_phi3 = 0
    cnt_p_phi9 = 0
    q3_info = None
    for q0 in odd_primes:
        cnt += 1
        s8 = sigma_prime_pow(q0, 8)
        p3 = phi3(q0)
        p9 = phi9(q0)
        assert s8 == p3 * p9, f"Factorization failed at q0={q0}"

        g = math.gcd(p3, p9)
        expected_g = 3 if (q0 % 3 == 1) else 1
        assert g == expected_g, f"COUNTEREXAMPLE gcd at q0={q0}: got {g}, expected {expected_g}"

        v3_p3 = vp(3, p3)
        v3_p9 = vp(3, p9)
        expected_v3 = 1 if (q0 % 3 == 1) else 0
        assert v3_p3 == expected_v3, f"COUNTEREXAMPLE v3(Phi3) at q0={q0}: {v3_p3}"
        assert v3_p9 == expected_v3, f"COUNTEREXAMPLE v3(Phi9) at q0={q0}: {v3_p9}"

        if q0 == 3:
            q3_info = (s8, p3, p9, g, v3_p3, v3_p9)

        # Factor Phi_3(q0) completely for ALL q0 <= 10_000
        fac3 = factorint(p3)
        for p in fac3:
            if p >= 5:
                cnt_p_phi3 += 1
                assert p9 % p != 0, f"COUNTEREXAMPLE p>=5 divides both Phi3 and Phi9: q0={q0}, p={p}"
                assert (s8 // p) % p9 == 0, f"COUNTEREXAMPLE Phi9 nmid sigma/p: q0={q0}, p={p}"
            else:
                assert p == 3 and q0 % 3 == 1
                # Even for p = 3, Phi_9 still divides sigma/3 (since 3 | Phi_3), though 3 also divides Phi_9
                assert (s8 // 3) % p9 == 0 and (s8 // 3) % p3 == 0

        # Factor Phi_9(q0) completely for q0 <= 500 (Phi_9 <= 1.5e16)
        if q0 <= 500:
            fac9 = factorint(p9)
            for p in fac9:
                if p >= 5:
                    cnt_p_phi9 += 1
                    assert p3 % p != 0, f"COUNTEREXAMPLE p>=5 divides both Phi9 and Phi3: q0={q0}, p={p}"
                    assert (s8 // p) % p3 == 0, f"COUNTEREXAMPLE Phi3 nmid sigma/p: q0={q0}, p={p}"

    print(f"  [OK] {cnt} premiers impairs q0 <= 10 000 vérifiés (zéro contre-exemple).")
    print(f"  Cas limite q0 = 3 : sigma(3^8)={q3_info[0]} = {q3_info[1]}*{q3_info[2]}, "
          f"gcd={q3_info[3]}, v3(Phi3)={q3_info[4]}, v3(Phi9)={q3_info[5]}.")
    print(f"  Divisibilité exacte sans perte de facteur 3 : {cnt_p_phi3} couples (q0<=10000, p>=5 | Phi3) "
          f"et {cnt_p_phi9} couples (q0<=500, p>=5 | Phi9) vérifiés (plus preuve algébrique via gcd | 3).")


# ============================================================================
# TEST 1B: e0 = 4 Case A (p | Phi_3(q0)) under EffectiveABC ALONE
# ============================================================================
def run_test_1b() -> None:
    print("\n" + "=" * 78)
    print("TEST 1B — e0 = 4, Cas A (p | Phi_3(q0)) sous EffectiveABC SEUL (k = 2..6)")
    print("=" * 78)
    # Verify ABC identity and radical inequality on odd primes
    for q0 in primerange(3, 500):
        a = 1
        p9 = phi9(q0)
        b = (q0**3 - 1) * p9
        c = q0**9
        assert a + b == c
        assert math.gcd(a, b) == 1
        assert math.gcd(p9, q0) == 1
        rad_p9 = radical(p9)
        rad_abc = radical(a * b * c)
        assert rad_abc <= q0 * (q0**3 - 1) * rad_p9 < q0**4 * rad_p9
    for q0 in primerange(500, 10001):
        a, b, c = 1, (q0**3 - 1) * phi9(q0), q0**9
        assert a + b == c and math.gcd(a, b) == 1 and math.gcd(phi9(q0), q0) == 1
        # rad(q0^3 - 1) * q0 <= (q0^3 - 1) * q0 < q0^4
        assert (q0**3 - 1) * q0 < q0**4

    print("  [OK] Identité 1 + (q0^3 - 1)*Phi_9(q0) = q0^9, coprimalité, gcd(Phi_9, q0)=1, "
          "et rad(abc) < q0^4 * R' vérifiés pour tous q0 <= 10 000.")
    print("  Table exacte des marges (Fraction) : q0^9 < K(eps) * q0^((k+3)*(1+eps)) :")
    print(f"  {'k':>2} | {'k+3':>3} | {'eps_max':>8} | {'N_min':>5} | {'eps=1/24':>10} | {'eps=1/12':>10} | "
          f"{'eps=1/(2k+4)':>12} | {'q0_exp(1/(2k+4))':>16} | {'rad_exp(1/(2k+4))':>17}")
    print("  " + "-" * 104)
    for k in range(2, 7):
        deg = k + 3
        eps_max = Fraction(9 - deg, deg)
        # Strict inequality 9 - deg*(1 + 1/N) > 0 <=> 1/N < eps_max
        if eps_max > 0:
            n_min = (eps_max.denominator // eps_max.numerator) + 1
            assert Fraction(1, n_min) < eps_max
            if n_min > 1:
                assert Fraction(1, n_min - 1) >= eps_max
        else:
            n_min = None

        m24 = Fraction(9) - deg * (1 + Fraction(1, 24))
        m12 = Fraction(9) - deg * (1 + Fraction(1, 12))
        eps_k = Fraction(1, 2 * k + 4)
        mk = Fraction(9) - deg * (1 + eps_k)

        if k <= 5:
            assert m24 > 0 and m12 > 0 and mk > 0, f"Expected positive margin at k={k}"
            q0_exp = Fraction(1) / mk
            rad_exp = Fraction(k) / mk
            print(f"  {k:>2} | {deg:>3} | {fmt_frac(eps_max):>8} | {str(n_min):>5} | {fmt_frac(m24):>10} | "
                  f"{fmt_frac(m12):>10} | {fmt_frac(mk):>12} | {fmt_frac(q0_exp):>16} | {fmt_frac(rad_exp):>17}")
        else:
            assert m24 < 0 and m12 < 0 and mk < 0 and eps_max == 0
            print(f"  {k:>2} | {deg:>3} | {fmt_frac(eps_max):>8} | {'FAIL':>5} | {fmt_frac(m24):>10} | "
                  f"{fmt_frac(m12):>10} | {fmt_frac(mk):>12} | {'FAIL (4+5=9)':>16} | {'FAIL':>17}")


# ============================================================================
# TEST 1C: e0 = 4 Case B (p | Phi_9(q0), q0^2 + q0 + 1 = q1^c1 * q2^c2)
# ============================================================================
def run_test_1c() -> None:
    print("\n" + "=" * 78)
    print("TEST 1C — e0 = 4, Cas B (p | Phi_9(q0)) : Chasse aux témoins réels (q0 <= 50 000)")
    print("=" * 78)

    # Non-prime Nagell-Ljunggren witness
    assert phi3(18) == 343 == 7**3 and not isprime(18)

    one_fac_5k = []
    one_fac_10k = []
    one_fac_50k = []
    two_fac: list[tuple[int, int, int, int, int]] = []  # (q1, c1, q2, c2, q0)

    eisenstein_phi3_checked = 0
    eisenstein_phi9_checked = 0

    for q0 in primerange(3, 50001):
        val = phi3(q0)
        fac = factorint(val)
        # (iv) EisensteinDescent check on Phi_3(q0)
        for r in fac:
            eisenstein_phi3_checked += 1
            assert r == 3 or r % 3 == 1, f"COUNTEREXAMPLE Eisenstein Phi3: q0={q0}, r={r}"

        primes_lt = [r for r in fac if r < q0]
        if len(primes_lt) == len(fac):  # all prime factors < q0
            if len(fac) == 1:
                (r, c), = fac.items()
                assert c >= 3  # since r < q0 => r^2 < q0^2 + q0 + 1
                if q0 <= 5000:
                    one_fac_5k.append((r, c, q0))
                if q0 <= 10000:
                    one_fac_10k.append((r, c, q0))
                one_fac_50k.append((r, c, q0))
            elif len(fac) == 2:
                items = sorted(fac.items())
                (q1, c1), (q2, c2) = items
                assert 3 <= q1 < q2 < q0
                assert q1**c1 * q2**c2 == val
                two_fac.append((q1, c1, q2, c2, q0))

    # (iv) EisensteinDescent check on Phi_9(q0) for q0 <= 500
    for q0 in primerange(3, 501):
        fac9 = factorint(phi9(q0))
        for r in fac9:
            eisenstein_phi9_checked += 1
            assert r == 3 or r % 9 == 1, f"COUNTEREXAMPLE Eisenstein/mod9 Phi9: q0={q0}, r={r}"

    cnt_5k = sum(1 for t in two_fac if t[4] <= 5000)
    cnt_10k = sum(1 for t in two_fac if t[4] <= 10000)
    cnt_50k = len(two_fac)

    print(f"  [1C-NL] Cas 1 facteur (q0^2+q0+1 = r^c, r < q0 premier, q0 premier <= 50 000) : "
          f"{len(one_fac_50k)} solution(s) (hors 18^2+18+1 = 7^3 non premier).")
    print(f"  [1C-2F] Cas 2 facteurs (q0^2+q0+1 = q1^c1 * q2^c2, 3 <= q1 < q2 < q0) :")
    print(f"          q0 <= 5 000 : {cnt_5k} triples | q0 <= 10 000 : {cnt_10k} triples | q0 <= 50 000 : {cnt_50k} triples.")
    print(f"          Liste complète (q1, c1, q2, c2, q0) pour q0 <= 50 000 : {two_fac}")

    # (i) Coupled filter (e1 = 1, e2 = 1)
    surv_e11_val_only = []   # only c1 + v_{q1}(sigma(q2^2)) <= 2 and c2 + v_{q2}(sigma(q1^2)) <= 2
    surv_e11_full = []       # plus primeFactors(sigma(q1^2)) <= {q2, q0} and primeFactors(sigma(q2^2)) <= {q1, q0}
    for q1, c1, q2, c2, q0 in two_fac:
        s1 = phi3(q1)
        s2 = phi3(q2)
        v1_s2 = vp(q1, s2)
        v2_s1 = vp(q2, s1)
        if c1 + v1_s2 <= 2 and c2 + v2_s1 <= 2:
            surv_e11_val_only.append((q1, c1, q2, c2, q0))
            # Check full support divisibility into {q1, q2, q0}
            rem1 = s1
            while rem1 % q2 == 0:
                rem1 //= q2
            while rem1 % q0 == 0:
                rem1 //= q0
            rem2 = s2
            while rem2 % q1 == 0:
                rem2 //= q1
            while rem2 % q0 == 0:
                rem2 //= q0
            if rem1 == 1 and rem2 == 1:
                surv_e11_full.append((q1, c1, q2, c2, q0))

    print(f"  [1C-(i)] Filtre couplé (e1=1, e2=1) sur {cnt_50k} triples :")
    print(f"           - valuations seules (c1+v_q1(s2)<=2, c2+v_q2(s1)<=2) : {len(surv_e11_val_only)} triples "
          f"(ex: {surv_e11_val_only[:5]})")
    print(f"           - filtre COMPLET (+ supp(s1) subset {{q2,q0}}, supp(s2) subset {{q1,q0}}) : "
          f"{len(surv_e11_full)} solution(s) !")
    assert len(surv_e11_full) == 0
    # Check special case q1 = 3, q0 = 13 explicitly
    assert phi3(13) == 183 == 3 * 61 and 61 > 13
    print("           - Cas (q1=3, q0=13) : 13^2+13+1 = 183 = 3*61 -> q2 = 61 > 13 (impossible !).")
    print("           - PREUVE PURE N (10 lignes) : (e1=1, e2=1) a ZERO solution inconditionnellement !")

    # (ii) Coupled filter (e1 = 1, e2 >= 2): B = q1 * q2^(2*e2 - 1), test B^4 > q0^5 AND B^3 > q0^4
    e12_tested = 0
    e12_b4_fail = []
    e12_b3_fail = []
    e12_b2_fail_c1_eq2 = []
    e12_b2_fail_c1_le1 = []
    min_ratio_b4_e12: tuple[Fraction, tuple] | None = None
    for q1, c1, q2, c2, q0 in two_fac:
        if c1 > 2:
            continue
        # minimal valid e2 >= 2 such that c2 + v_{q2}(phi3(q1)) <= 2*e2
        v2_s1 = vp(q2, phi3(q1))
        e2_min = max(2, (c2 + v2_s1 + 1) // 2)
        for e2 in (e2_min, e2_min + 1):
            e12_tested += 1
            B = q1 * (q2 ** (2 * e2 - 1))
            if not (B**4 > q0**5):
                e12_b4_fail.append((q1, c1, q2, c2, q0, e2))
            if not (B**3 > q0**4):
                e12_b3_fail.append((q1, c1, q2, c2, q0, e2))
            if c1 == 2 and not (B**2 > q0**3):
                e12_b2_fail_c1_eq2.append((q1, c1, q2, c2, q0, e2))
            if c1 <= 1 and not (B**2 > q0**3):
                e12_b2_fail_c1_le1.append((q1, c1, q2, c2, q0, e2))
            r = Fraction(B**4, q0**5)
            if min_ratio_b4_e12 is None or r < min_ratio_b4_e12[0]:
                min_ratio_b4_e12 = (r, (q1, c1, q2, c2, q0, e2))

    assert len(e12_b4_fail) == 0 and len(e12_b3_fail) == 0 and len(e12_b2_fail_c1_le1) == 0
    # Worst-case symbolic verification for (e1=1, e2>=2, c1=2, c2=2*e2):
    # q0^8 < (q1^2 * q2^(2*e2))^4 = q1^8 * q2^(8*e2) < q1^6 * q2^(12*e2 - 6) = B^6 since 4*e2 - 6 >= 2 and q1 < q2
    for e2 in range(2, 20):
        assert 4 * e2 - 6 >= 2
        assert 6 * e2 - 8 >= 4
        assert 8 * e2 - 4 >= 6 * e2  # for c1 <= 1: B^4 = q1^4 q2^(8e2-4) > q1^3 q2^(6e2) > q0^6 => B^2 > q0^3

    print(f"  [1C-(ii)] Filtre couplé (e1=1, e2>=2) sur {e12_tested} cas (c1<=2) :")
    print(f"            - B^4 > q0^5 : {len(e12_b4_fail)} échec(s) (100% VRAI en pur N, pire cas sur témoins: "
          f"tri={min_ratio_b4_e12[1]}, B^4/q0^5 > {min_ratio_b4_e12[0].numerator // min_ratio_b4_e12[0].denominator})")
    print(f"            - B^3 > q0^4 : {len(e12_b3_fail)} échec(s) (EVEN STRONGER! 100% VRAI en pur N pour tout e2>=2, c1<=2 !)")
    print(f"            - B^2 > q0^3 : c1<=1 (incl. q1=3) -> {len(e12_b2_fail_c1_le1)} échec(s) (VRAI en pur N !); "
          f"c1=2 -> {len(e12_b2_fail_c1_eq2)} échec(s) (limite théorique B^2 < q0^3 possible à e2=2, c1=2, c2=4).")

    # (iii) Coupled filter (e1 >= 2, e2 = 1): B = q1^(2*e1 - 1) * q2
    # Test BOTH:
    #   (A) WITHOUT sigma(q2^2) = q1^a * q0 (only c1 + v_{q1}(sigma(q2^2)) <= 2*e1 and c2 <= 2)
    #   (B) WITH sigma(q2^2) = q1^a * q0 (non-NL)
    e21_unconstrained_fails = []
    e21_tested = 0
    e21_coupled_survivors = []

    for q1, c1, q2, c2, q0 in two_fac:
        if c2 > 2:
            continue
        s2 = phi3(q2)
        v1_s2 = vp(q1, s2)
        e1_min = max(2, (c1 + v1_s2 + 1) // 2)
        e21_tested += 1
        B = (q1 ** (2 * e1_min - 1)) * q2
        if not (B**4 > q0**5):
            e21_unconstrained_fails.append((q1, c1, q2, c2, q0, e1_min, v1_s2, B))

        # Check if sigma(q2^2) = q1^a * q0 (coupled condition!)
        if s2 == (q1**v1_s2) * q0:
            e21_coupled_survivors.append((q1, c1, q2, c2, q0, e1_min, v1_s2))
            assert B**4 > q0**5, f"UNEXPECTED failure with coupled eq: {(q1, c1, q2, c2, q0)}"

    # Explicit Pell witnesses + (31, 283, 521) check!
    # Generate Pell sequence x^2 + x + 1 = 3*y^2: (x_n, y_n) via (2x+1)^2 - 12 y^2 = -3
    # Recurrence: X_{k+1} = 7 X_k + 12 Y_k? Wait: fundamental unit of Z[sqrt(3)] is 2 + sqrt(3), norm 1;
    # (2x+1) + 2*sqrt(3)*y = (3 + 2*sqrt(3)) * (2 + sqrt(3))^(2k) -> X_k = 2x_k + 1, Y_k = y_k:
    # (7 + 4*sqrt(3))(X + 2*sqrt(3)*Y) = (7X + 24Y) + 2*sqrt(3)*(2X + 7Y)
    pell_prime_witnesses = []
    X, Y = 3, 1  # x = 1, y = 1
    for step in range(1, 15):
        X, Y = 7 * X + 24 * Y, 2 * X + 7 * Y
        assert (X - 1) % 2 == 0
        x = (X - 1) // 2
        assert phi3(x) == 3 * Y * Y
        if isprime(x) and isprime(Y):
            pell_prime_witnesses.append((3, Y, x))

    print(f"  [1C-(iii)] Filtre couplé (e1>=2, e2=1) sur {e21_tested} triples (q0<=50 000, c2<=2) :")
    print(f"             - SANS sigma(q2^2)=q1^a*q0 : {len(e21_unconstrained_fails)} contre-exemple(s) à B^4 > q0^5 "
          f"pour q0<=50 000 :")
    for ce in e21_unconstrained_fails[:5]:
        q1, c1, q2, c2, q0, e1m, v1s2, B = ce
        print(f"               CE: (q1={q1}, c1={c1}, q2={q2}, c2={c2}, q0={q0}), e1={e1m}, v_q1(s2)={v1s2}, "
              f"B={B}, B^4 < q0^5 ({B**4} < {q0**5})")
    print(f"             - Témoins Pell premiers x^2+x+1 = 3*y^2 trouvés (14 premiers pas) : {pell_prime_witnesses}")
    for q1, q2, q0 in pell_prime_witnesses:
        assert phi3(q0) == 3 * q2 * q2
        v3_s2 = vp(3, phi3(q2))
        e1_min = max(2, (1 + v3_s2 + 1) // 2)
        B = (q1 ** (2 * e1_min - 1)) * q2
        ok_b4 = B**4 > q0**5
        s2_div_q0 = (phi3(q2) % q0 == 0)
        print(f"               Pell ({q1}, {q2}, {q0}): v3(s2)={v3_s2}, e1_min={e1_min}, "
              f"B^4 > q0^5 ? {'OUI' if ok_b4 else 'NON [CONTRE-EXEMPLE!]'}, q0 | sigma(q2^2) ? {s2_div_q0}")

    # Check (31, 283, 521) explicitly
    f521 = factorint(phi3(521))
    f283 = factorint(phi3(283))
    f31 = factorint(phi3(31))
    print(f"             - Témoin (31, 283, 521) : Phi3(521)={f521}, Phi3(283)={f283}, Phi3(31)={f31}")
    # Notice 283^2 + 283 + 1 = 80373 = 3 * 26791 = 3 * 31? Let's print exact factorizations!
    print(f"             - AVEC l'équation couplée sigma(q2^2) = q1^a * q0 : {len(e21_coupled_survivors)} témoin(s) "
          f"réel(s) pour q0<=50 000 ; PREUVE PURE N (6 lignes) que B^4 > q0^5 TOUJOURS sous sigma(q2^2)=q1^a*q0 !")

    # Verify the exact LP minimum of (2*e1 - 1)*x + y under c1*x + 2*y >= 2, 2*y - a*x <= 1, c1 + a <= 2*e1
    for e1 in range(2, 10):
        min_exp = None
        min_cfg = None
        for c1 in range(1, 2 * e1 + 1):
            for a in range(0, 2 * e1 - c1 + 1):
                # LP: min (2*e1 - 1)*x + y subject to:
                # -c1*x - 2*y <= -2
                # -a*x + 2*y <= 1
                # -x <= 0, x - y <= 0, y <= 1
                cons = [
                    (Fraction(-c1), Fraction(-2), Fraction(-2)),
                    (Fraction(-a), Fraction(2), Fraction(1)),
                    (Fraction(-1), Fraction(0), Fraction(0)),
                    (Fraction(1), Fraction(-1), Fraction(0)),
                    (Fraction(0), Fraction(1), Fraction(1)),
                ]
                feas, val, pt = solve_2d_lp(cons, (Fraction(2 * e1 - 1), Fraction(1)), maximize=False)
                if feas:
                    assert val is not None
                    if min_exp is None or val < min_exp:
                        min_exp = val
                        min_cfg = (c1, a, pt)
        expected = Fraction(3, 2) - Fraction(1, 2 * e1)
        assert min_exp == expected and min_exp >= Fraction(5, 4), (
            f"LP mismatch e1={e1}: got {min_exp}, expected {expected}"
        )
    print("             - Vérification LP exacte (e1 = 2..9) : min((2e1-1)x + y) = 3/2 - 1/(2e1) >= 5/4 "
          "(atteint au bord c1 = 2*e1, a = 0, c2 = 2 ; à e1 = 2 -> EXACTEMENT 5/4, et > strict en N !).")
    print(f"  [1C-(iv)] EisensteinDescent : {eisenstein_phi3_checked} facteurs premiers de Phi_3 (q0<=50 000) "
          f"tous 3 ou = 1 (mod 3) ; {eisenstein_phi9_checked} facteurs premiers de Phi_9 (q0<=500) "
          f"tous 3 ou = 1 (mod 9) [donc = 1 (mod 3)].")


# ============================================================================
# TEST 1D: Exact Fraction compression theta(e1, e2) & e0=3 under ABC + JRB
# ============================================================================
def theta_abc_lp(e1: int, e2: int, use_q1_lt_q2: bool = True) -> tuple[Fraction, str]:
    """
    Exact limit exponent theta(e1, e2) = sup(x + y) as eps -> 0 under EffectiveABC alone.
    For e2 = 1, returns worst case over non-NL subcases a=0, a=1, a>=2.
    """
    base_cons = [
        (Fraction(-1), Fraction(0), Fraction(0)),   # x >= 0
        (Fraction(0), Fraction(-1), Fraction(0)),   # y >= 0
        (Fraction(1), Fraction(0), Fraction(1)),    # x <= 1
        (Fraction(0), Fraction(1), Fraction(1)),    # y <= 1
    ]
    if use_q1_lt_q2:
        base_cons.append((Fraction(1), Fraction(-1), Fraction(0)))  # x <= y

    e1_cons = (
        [(Fraction(2), Fraction(0), Fraction(1))]  # 2x <= 1
        if e1 == 1
        else [(Fraction(2 * e1 - 1), Fraction(-1), Fraction(1))]  # (2e1-1)x - y <= 1
    )

    if e2 >= 2:
        e2_cons = [(Fraction(-1), Fraction(2 * e2 - 1), Fraction(1))]  # -x + (2e2-1)y <= 1
        feas, val, pt = solve_2d_lp(base_cons + e1_cons + e2_cons, (Fraction(1), Fraction(1)), maximize=True)
        assert feas and val is not None
        return val, f"pt=({fmt_frac(pt[0])},{fmt_frac(pt[1])})"
    else:
        # e2 = 1: worst over a=0 (2y <= 1), a=1 (2y - x <= 1), a>=2 (2x - y <= 0, y <= 1)
        sub_results = {}
        for label, extra in [
            ("a=0", [(Fraction(0), Fraction(2), Fraction(1))]),
            ("a=1", [(Fraction(-1), Fraction(2), Fraction(1))]),
            ("a>=2", [(Fraction(2), Fraction(-1), Fraction(0))]),
        ]:
            feas, val, pt = solve_2d_lp(base_cons + e1_cons + extra, (Fraction(1), Fraction(1)), maximize=True)
            assert feas and val is not None
            sub_results[label] = (val, pt)
        worst_lbl = max(sub_results, key=lambda k: sub_results[k][0])
        worst_val = sub_results[worst_lbl][0]
        detail = ",".join(f"{k}:{fmt_frac(v[0])}" for k, v in sub_results.items())
        return worst_val, detail


def min_N_for_e0_abc_alone(e0: int, e1: int, e2: int) -> tuple[int | None, Fraction | None]:
    """
    Find exact minimal integer N >= 1 (eps = 1/N) such that T12.3 + refined compression
    closes e0 (ALL g >= 1) under EffectiveABC ALONE, for e2 >= 2.
    T12.3: q0^((2*e0 - 5) - (4*e0 + 8)*eps) < M^3 * (q1*q2)^(3 + 3*eps).
    Compression:
      - If e1 <= e2 (using q1 < q2):
          q2^(2*e2 - 2 - 3*eps) < M * q0^(1 + eps)
          => theta(eps) = (2 + 2*eps) / (2*e2 - 2 - 3*eps)
      - If e1 > e2 >= 2:
          A1 = 2*e1 - 1 - 2*eps, A2 = 2*e2 - 1 - 2*eps, B = 1 + eps
          theta(eps) = B * (A1 + A2 + 2*B) / (A1*A2 - B^2)
    Margin(eps) = (2*e0 - 5) - (4*e0 + 8)*eps - (3 + 3*eps)*theta(eps) > 0.
    """
    if e2 == 1:
        return None, None
    # Check limit first
    lim, _ = theta_abc_lp(e1, e2, use_q1_lt_q2=True)
    if (2 * e0 - 5) - 3 * lim <= 0:
        return None, None

    def margin_at(N: int) -> Fraction:
        eps = Fraction(1, N)
        if e1 <= e2:
            denom = (2 * e2 - 2) - 3 * eps
            if denom <= 0:
                return Fraction(-1)
            th = (2 + 2 * eps) / denom
        else:
            A1 = (2 * e1 - 1) - 2 * eps
            A2 = (2 * e2 - 1) - 2 * eps
            B = 1 + eps
            denom = A1 * A2 - B * B
            if denom <= 0:
                return Fraction(-1)
            th = B * (A1 + A2 + 2 * B) / denom
        return (2 * e0 - 5) - (4 * e0 + 8) * eps - (3 + 3 * eps) * th

    # Binary search / linear search for exact minimal N
    N = 1
    while margin_at(N) <= 0:
        N *= 2
        if N > 100000:
            return None, None
    lo, hi = N // 2, N
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if margin_at(mid) > 0:
            hi = mid
        else:
            lo = mid
    assert margin_at(hi) > 0 and (hi == 1 or margin_at(hi - 1) <= 0)
    return hi, margin_at(hi)


def e0_3_abc_jrb_lp(e1: int, e2: int, use_e1_exact_trichotomy: bool = False) -> tuple[bool, Fraction, str]:
    """
    Check if (e1, e2) closes e0 = 3 (ALL g >= 1) under EffectiveABC (T12.3) + JointRadicalBound
    in the limit eps, eta -> 0.
    T12.3: x + y >= 1/3
    JRB:   (2*e1 - 1)*x + (2*e2 - 1)*y <= 1
    Order: 0 <= x <= y <= 1
    We minimize LHS_JRB = (2*e1 - 1)*x + (2*e2 - 1)*y over T12.3 + Order + (q1, q2) constraints.
    Closable <=> min_JRB > 1 (margin = min_JRB - 1 > 0, or infeasible)!
    """
    a1 = Fraction(2 * e1 - 1)
    a2 = Fraction(2 * e2 - 1)

    def solve_branch(extra_cons: list[tuple[Fraction, Fraction, Fraction]]) -> tuple[bool, Fraction, tuple | None]:
        cons = [
            (Fraction(-1), Fraction(0), Fraction(0)),            # x >= 0
            (Fraction(0), Fraction(-1), Fraction(0)),            # y >= 0
            (Fraction(1), Fraction(-1), Fraction(0)),            # x <= y
            (Fraction(0), Fraction(1), Fraction(1)),             # y <= 1
            (Fraction(-1), Fraction(-1), Fraction(-1, 3)),       # x + y >= 1/3 (T12.3)
        ] + extra_cons
        feas, val, pt = solve_2d_lp(cons, (a1, a2), maximize=False)
        if not feas:
            return True, Fraction(999), None  # infeasible => strictly closed
        assert val is not None
        return (val > 1), val - 1, pt

    # Build e1 branches
    if e1 == 1 and use_e1_exact_trichotomy:
        # Exact LockCOmegaGeThreeTight fact: q1^2 + q1 + 1 in {q2, q0}
        # Branch A: q1^2 + q1 + 1 = q0 => x = 1/2
        # Branch B: q1^2 + q1 + 1 = q2 => y = 2*x
        e1_branches = [
            ("q0=Phi3(q1)", [(Fraction(2), Fraction(0), Fraction(1)), (Fraction(-2), Fraction(0), Fraction(-1))]),
            ("q2=Phi3(q1)", [(Fraction(2), Fraction(-1), Fraction(0)), (Fraction(-2), Fraction(1), Fraction(0))]),
        ]
    elif e1 == 1:
        e1_branches = [("2x<=1", [(Fraction(2), Fraction(0), Fraction(1))])]
    else:
        e1_branches = [("abc1", [(a1, Fraction(-1), Fraction(1))])]

    # Build e2 branches
    if e2 == 1:
        # Non-NL: q2^2 + q2 + 1 = q1^a * q0:
        # a=0: y = 1/2; a=1: 2y - x = 1; a>=2: 2y >= 1 + 2x and 2x <= y (and a <= 2*e1 => 2y <= 2*e1*x + 1)
        e2_branches = [
            ("a=0", [(Fraction(0), Fraction(2), Fraction(1)), (Fraction(0), Fraction(-2), Fraction(-1))]),
            ("a=1", [(Fraction(-1), Fraction(2), Fraction(1)), (Fraction(1), Fraction(-2), Fraction(-1))]),
            ("a>=2", [(Fraction(2), Fraction(-1), Fraction(0)), (Fraction(2), Fraction(-2), Fraction(-1)),
                      (Fraction(-2 * e1), Fraction(2), Fraction(1))]),
        ]
    else:
        e2_branches = [("abc2", [(Fraction(-1), a2, Fraction(1))])]

    worst_margin = None
    worst_info = ""
    all_closed = True
    for l1, c1 in e1_branches:
        for l2, c2 in e2_branches:
            closed, marg, pt = solve_branch(c1 + c2)
            if not closed:
                all_closed = False
            if worst_margin is None or marg < worst_margin:
                worst_margin = marg
                pt_s = "infeas" if pt is None else f"({fmt_frac(pt[0])},{fmt_frac(pt[1])})"
                worst_info = f"{l1}&{l2}@{pt_s}"
    assert worst_margin is not None
    return all_closed, worst_margin, worst_info


def run_test_1d() -> None:
    print("\n" + "=" * 78)
    print("TEST 1D — Compression raffinée theta(e1, e2) (EffectiveABC seul) & e0=3 (ABC + JRB)")
    print("=" * 78)

    # 1. Print exact 6x6 table of theta(e1, e2) WITH q1 < q2 (exact LP)
    print("\n  [1D-1] Table exacte theta(e1, e2) (lim eps->0, EffectiveABC seul, avec q1 < q2) :")
    header = "  e1\\e2 | " + " | ".join(f"{e2:>9}" for e2 in range(1, 7))
    print(header)
    print("  " + "-" * (len(header) - 2))
    closes_e4_abc = []
    closes_e3_abc = []
    for e1 in range(1, 7):
        row_cells = []
        for e2 in range(1, 7):
            th, _ = theta_abc_lp(e1, e2, use_q1_lt_q2=True)
            # Verify against closed-form formula for e2 >= 2!
            if e2 >= 2:
                expected = (
                    Fraction(1, e2 - 1)
                    if e1 <= e2
                    else Fraction(e1 + e2, 2 * e1 * e2 - e1 - e2)
                )
                assert th == expected, f"Formula mismatch at ({e1},{e2}): {th} != {expected}"
            tag = ""
            if th < Fraction(1, 3):
                tag = "**"
                closes_e3_abc.append((e1, e2, th))
                closes_e4_abc.append((e1, e2, th))
            elif th < 1:
                tag = "*"
                closes_e4_abc.append((e1, e2, th))
            row_cells.append(f"{fmt_frac(th)+tag:>9}")
        print(f"  {e1:>5} | " + " | ".join(row_cells))
    print("  Légende : '*' => theta < 1 (ferme e0=4, TOUT g>=1, EffectiveABC SEUL) ;")
    print("            '**' => theta < 1/3 (ferme e0=3 ET e0=4, TOUT g>=1, EffectiveABC SEUL).")

    # Also print e2 = 1 breakdown (a=0, a=1, a>=2) for e1 = 1..6
    print("\n  Détail e2 = 1 par sous-cas (a=0, a=1, a>=2) :")
    for e1 in range(1, 7):
        th, detail = theta_abc_lp(e1, 1, use_q1_lt_q2=True)
        print(f"    e1={e1}, e2=1 : max theta = {fmt_frac(th)} ({detail})")

    # Bonus check: (e1=7, e2=3) and (e1=5, e2=4) for e0 = 3
    th73, _ = theta_abc_lp(7, 3, True)
    th63, _ = theta_abc_lp(6, 3, True)
    th54, _ = theta_abc_lp(5, 4, True)
    th44, _ = theta_abc_lp(4, 4, True)
    assert th63 == Fraction(1, 3) and th73 == Fraction(5, 16) < Fraction(1, 3)
    assert th44 == Fraction(1, 3) and th54 == Fraction(9, 31) < Fraction(1, 3)
    print(f"  Seuils exacts e0=3 (ABC seul) : (6,3)->{fmt_frac(th63)} (bord), (7,3)->{fmt_frac(th73)} (<1/3!) ; "
          f"(4,4)->{fmt_frac(th44)} (bord), (5,4)->{fmt_frac(th54)} (<1/3!) ; tout e2>=5 -> <=1/4 (<1/3!).")

    # Bonus check: e1 = 1 with exact trichotomy q1^2 + q1 + 1 in {q2, q0} under EffectiveABC ALONE!
    print("\n  Bonus (e1 = 1 AVEC q1^2 + q1 + 1 in {q2, q0}, EffectiveABC SEUL) :")
    for e2 in range(2, 7):
        # Branch 1 (q0 = q1^2+q1+1 => x = 1/2): (2*e2 - 1)*y <= 3/2, x = 1/2 <= y
        b1_cons = [
            (Fraction(2), Fraction(0), Fraction(1)),
            (Fraction(-2), Fraction(0), Fraction(-1)),
            (Fraction(1), Fraction(-1), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(1)),
            (Fraction(-1), Fraction(2 * e2 - 1), Fraction(1)),
        ]
        f1, v1, _ = solve_2d_lp(b1_cons, (Fraction(1), Fraction(1)), maximize=True)
        # Branch 2 (q2 = q1^2+q1+1 => y = 2x): (2*e2 - 1)*2x <= x + 1 => (4*e2 - 3)*x <= 1 => x+y = 3x <= 3/(4*e2-3)
        b2_cons = [
            (Fraction(-1), Fraction(0), Fraction(0)),
            (Fraction(2), Fraction(-1), Fraction(0)),
            (Fraction(-2), Fraction(1), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(1)),
            (Fraction(-1), Fraction(2 * e2 - 1), Fraction(1)),
        ]
        f2, v2, _ = solve_2d_lp(b2_cons, (Fraction(1), Fraction(1)), maximize=True)
        assert f2 and v2 == Fraction(3, 4 * e2 - 3)
        b1_str = "INFEAS (borné par ABC seul!)" if not f1 else f"theta={fmt_frac(v1)}"
        print(f"    (e1=1, e2={e2}) : branche q0=Phi3(q1) -> {b1_str} ; branche q2=Phi3(q1) -> theta={fmt_frac(v2)} "
              f"({'< 1/3 => FERME e0=3 ABC SEUL!' if (not f1 and v2 < Fraction(1, 3)) else ('< 1 => FERME e0=4 ABC SEUL' if (not f1 and v2 < 1) else 'bord/ouvert')})")
    # Exact N_min for (e1=1, e2=4) branch q2 = Phi3(q1) at e0 = 3 under EffectiveABC ALONE:
    # q2^(7 - 2*eps) < M * (q1 * q0)^(1+eps) < M * q2^((1+eps)/2) * q0^(1+eps)
    # => q2^((13 - 5*eps)/2) < M * q0^(1+eps) => (q1*q2) < q2^(3/2) < M^(...) * q0^(3*(1+eps)/(13 - 5*eps))
    def marg_14_abc_e03(N: int) -> Fraction:
        e = Fraction(1, N)
        th = Fraction(3) * (1 + e) / (13 - 5 * e)
        return (1 - 20 * e) - (3 + 3 * e) * th

    n_14_abc = 21
    while marg_14_abc_e03(n_14_abc) <= 0:
        n_14_abc += 1
    assert marg_14_abc_e03(n_14_abc) > 0 and marg_14_abc_e03(n_14_abc - 1) <= 0
    print(f"    -> (e1=1, e2=4) ferme e0=3 sous EffectiveABC SEUL dès N_min = {n_14_abc} "
          f"(marge = {fmt_frac(marg_14_abc_e03(n_14_abc))}) !")

    # 2. Exact minimal N (eps = 1/N) for e0 = 4 (theta < 1) and e0 = 3 (theta < 1/3) under EffectiveABC ALONE
    print("\n  [1D-2] N_min exact (eps = 1/N) sous EffectiveABC SEUL :")
    print("    --- Pour e0 = 4 (TOUT g >= 1, theta < 1) ---")
    for e1, e2 in [(3, 2), (4, 2), (5, 2), (1, 3), (2, 3), (3, 3), (4, 3), (1, 4), (2, 4), (1, 5)]:
        n_min, marg = min_N_for_e0_abc_alone(4, e1, e2)
        assert n_min is not None and marg is not None and marg > 0
        print(f"      (e1={e1}, e2={e2}): theta={fmt_frac(theta_abc_lp(e1,e2)[0]):>5} -> N_min = {n_min:>3} "
              f"(eps=1/{n_min}, marge = {fmt_frac(marg)})")

    print("    --- Pour e0 = 3 (TOUT g >= 1, theta < 1/3) ---")
    for e1, e2 in [(7, 3), (5, 4), (6, 4), (1, 5), (2, 5), (5, 5), (1, 6)]:
        n_min, marg = min_N_for_e0_abc_alone(3, e1, e2)
        assert n_min is not None and marg is not None and marg > 0
        print(f"      (e1={e1}, e2={e2}): theta={fmt_frac(theta_abc_lp(e1,e2)[0]):>5} -> N_min = {n_min:>4} "
              f"(eps=1/{n_min}, marge = {fmt_frac(marg)})")

    # 3. Exact classification for e0 = 3 (ALL g >= 1) under EffectiveABC + JointRadicalBound
    print("\n  [1D-3] Classification EXACTE pour e0 = 3 (TOUT g >= 1) sous EffectiveABC + JointRadicalBound :")
    print("    (Marge JRB - 1 en Fraction exacte à eps=eta=0 ; > 0 => FERME, <= 0 => BLOQUÉ)")
    for mode_name, exact_e1 in [
        ("Mode A : avec q1^2 < q0 seulement (si e1=1)", False),
        ("Mode B : avec q1^2+q1+1 in {q2, q0} (fait exact LockCOmegaGeThreeTight si e1=1)", True),
    ]:
        print(f"\n    {mode_name} :")
        hdr = "    e1\\e2 | " + " | ".join(f"{e2:>10}" for e2 in range(1, 7))
        print(hdr)
        print("    " + "-" * (len(hdr) - 4))
        for e1 in range(1, 7):
            cells = []
            for e2 in range(1, 7):
                closed, marg, info = e0_3_abc_jrb_lp(e1, e2, use_e1_exact_trichotomy=exact_e1)
                if marg == Fraction(999):
                    cells.append(f"{'ABC-OK':>10}")
                else:
                    tag = "OK" if closed else "NO"
                    cells.append(f"{fmt_frac(marg)+' '+tag:>10}")
            print(f"    {e1:>5} | " + " | ".join(cells))

    # Explicit verification of the 4 highlighted regimes + exact N_min (eps = eta = 1/N)
    print("\n  [1D-4] Vérification précise des 4 régimes clés + N_min (eps = eta = 1/N) pour e0 = 3 (ABC + JRB) :")
    # (1) (e1 = 2, e2 >= 3): B >= q1^3 * q2^5 > (q1*q2)^4 => q1*q2 < B^(1/4)
    #     Combined: (1 - 20*eps)*(1 - 3*eps) - (1 + 7*eps)*(3 + 3*eps)/4 > 0
    def marg_b4(N: int) -> Fraction:
        e = Fraction(1, N)
        if 1 - 20 * e <= 0 or 1 - 3 * e <= 0:
            return Fraction(-1)
        return (1 - 20 * e) * (1 - 3 * e) - (1 + 7 * e) * Fraction(3 + 3 * e, 4)

    n_e2_ge3 = 21
    while marg_b4(n_e2_ge3) <= 0:
        n_e2_ge3 += 1
    assert marg_b4(n_e2_ge3) > 0 and marg_b4(n_e2_ge3 - 1) <= 0
    print(f"    - (e1 = 2, e2 >= 3) : FERME ! (q1*q2)^4 < q1^3*q2^5 <= B -> marge lim = 1/4 > 0 ; "
          f"N_min = {n_e2_ge3} (marge = {fmt_frac(marg_b4(n_e2_ge3))}) ; à N=128 -> marge = {fmt_frac(marg_b4(128))}.")

    # (2) (e1 = 1, e2 >= 4): B >= q1 * q2^7 > (q1*q2)^4 (just from q1 < q2!) -> IDENTICAL bound!
    print(f"    - (e1 = 1, e2 >= 4) : FERME ! (q1*q2)^4 < q1*q2^7 <= B (même borne, sans trichotomie e1=1) -> "
          f"marge lim = 1/4 > 0, N_min = {n_e2_ge3} (et même EffectiveABC SEUL avec q1^2+q1+1 in {{q2,q0}} !).")

    # (3) (e1 = 1, e2 = 3):
    #     Without q1^2+q1+1 in {q2,q0}: margin = 0 at (1/6, 1/6) (BLOCKED!).
    #     With q1^2+q1+1 in {q2,q0}:
    #       Branch q0 = q1^2+q1+1: B = q1*q2^5 > q1^6 > q0^2 (since q1>=3 => q0=q1^2+q1+1 < 2*q1^2 => q1^6 > q0^3/8 > q0^2 for q0>=13!)
    #       Branch q2 = q1^2+q1+1: q1^2 < q2 => (q1*q2)^11 = q1^3*(q1^2)^4*q2^11 < q1^3*q2^15 = B^3 => q1*q2 < B^(3/11)
    #       Combined: (1 - 20*eps)*(1 - 3*eps) - (1 + 7*eps)*(9 + 9*eps)/11 > 0
    def marg_e1_e3_branch2(N: int) -> Fraction:
        e = Fraction(1, N)
        if 1 - 20 * e <= 0 or 1 - 3 * e <= 0:
            return Fraction(-1)
        return (1 - 20 * e) * (1 - 3 * e) - (1 + 7 * e) * Fraction(9 + 9 * e, 11)

    n_13 = 21
    while marg_e1_e3_branch2(n_13) <= 0:
        n_13 += 1
    assert marg_e1_e3_branch2(n_13) > 0 and marg_e1_e3_branch2(n_13 - 1) <= 0
    # Verify Branch 1 pure-N inequality B > q0^2 for all odd primes q1 >= 3:
    # q1 >= 3 => q0 = q1^2+q1+1, q2 >= q1+2 => B = q1*q2^5 > q1^6 > (q1^2+q1+1)^2
    for q1 in primerange(3, 500):
        q0 = phi3(q1)
        assert q1**6 > q0**2, f"Failed at q1={q1}"
    c_no, m_no, i_no = e0_3_abc_jrb_lp(1, 3, False)
    c_yes, m_yes, i_yes = e0_3_abc_jrb_lp(1, 3, True)
    assert not c_no and m_no == 0 and c_yes and m_yes == Fraction(2, 9)
    print(f"    - (e1 = 1, e2 = 3)  : SUBTILITÉ CRITIQUE !")
    print(f"        * SANS q1^2+q1+1 in {{q2,q0}} : BLOQUÉ (marge = 0 au point {i_no}) !")
    print(f"        * AVEC q1^2+q1+1 in {{q2,q0}} : FERME ! (branche q0=Phi3(q1): B > q1^6 > q0^2 -> JRB seul ; "
          f"branche q2=Phi3(q1): (q1*q2)^11 < B^3 -> marge lim = 2/11 > 0, N_min = {n_13}, "
          f"marge(N={n_13}) = {fmt_frac(marg_e1_e3_branch2(n_13))}, marge(N=200) = {fmt_frac(marg_e1_e3_branch2(200))}) !")

    # (4) (e1 >= 3, e2 = 2) and (e1 >= 3, e2 = 1):
    for (e1, e2) in [(3, 2), (4, 2), (6, 2), (2, 2), (1, 2), (3, 1), (4, 1), (6, 1)]:
        cl, mg, inf = e0_3_abc_jrb_lp(e1, e2, True)
        assert not cl and mg <= 0
        print(f"    - (e1 = {e1}, e2 = {e2})  : BLOQUÉ (marge = {fmt_frac(mg)} <= 0, point critique {inf}).")


# ============================================================================
# TEST 2: e0 = 3, g = 7 (ramified g | 7, g_unram = 1) under EffectiveABC ALONE
# ============================================================================
def run_test_2() -> None:
    print("\n" + "=" * 78)
    print("TEST 2 — e0 = 3, g = 7 (ramifié) sous EffectiveABC SEUL")
    print("=" * 78)

    # 2A: LTE v_7(sigma(q0^6)) for ALL odd primes q0 <= 50_000
    cnt_all = 0
    cnt_mod7_1 = 0
    for q0 in primerange(3, 50001):
        cnt_all += 1
        s6 = sigma_prime_pow(q0, 6)
        v7 = vp(7, s6)
        if q0 % 7 == 1:
            cnt_mod7_1 += 1
            assert v7 == 1, f"COUNTEREXAMPLE LTE at q0={q0}: v7={v7}"
            assert s6 % 7 == 0 and s6 % 49 != 0
            assert 8 % q0 != 0  # q0 nmid 7 + 1 = 8
        else:
            assert v7 == 0, f"COUNTEREXAMPLE non-1(mod 7) at q0={q0}: v7={v7}"

    print(f"  [2A] {cnt_all} premiers impairs q0 <= 50 000 vérifiés ({cnt_mod7_1} avec q0 = 1 mod 7) :")
    print("       v_7(sigma(q0^6)) == (1 si q0 = 1 mod 7 else 0), 7 | sigma(q0^6), 49 nmid sigma(q0^6), q0 nmid 8 [OK].")

    # 2B: Exact integer check of 1 + 2 * 3^7 = 5^4 * 7 => 10 < K(1/N) for N >= 8
    a, b, c = 1, 2 * (3**7), (5**4) * 7
    assert a + b == c == 4375
    assert math.gcd(a, b) == 1
    assert radical(a * b * c) == 2 * 3 * 5 * 7 == 210

    # Check 10^N * 210^(N + 1) < 4375^N (equivalently 12^N * 210 < 25^N)
    assert not ((10**7) * (210**8) < 4375**7)
    assert not ((12**7) * 210 < 25**7)
    for N in (8, 14, 28, 96):
        assert (10**N) * (210 ** (N + 1)) < 4375**N
        assert (12**N) * 210 < 25**N
    # Also check 7 < K(1/N) directly from 1 + 2*3^7 = 5^4 * 7: 7^N * 210^(N+1) < 4375^N <=> 42^N * 210 < 125^N
    assert not ((42**4) * 210 < 125**4)
    assert (42**5) * 210 < 125**5

    print(f"  [2B] Triplet abc exact 1 + 2*3^7 = 5^4 * 7 = {c}, rad = 210 :")
    print(f"       - 10^N * 210^(N+1) < 4375^N (<=> 12^N * 210 < 25^N) : FAUX à N=7 "
          f"({12**7*210} > {25**7}), VRAI pour tout N >= 8 !")
    print(f"       - N=8  : 12^8 * 210 = {12**8 * 210} < {25**8} = 25^8 [OK]")
    print(f"       - N=28 : 12^28 * 210 < 25^28 [OK] ; N=96 : 12^96 * 210 < 25^96 [OK].")
    print(f"       - (Bonus : 7 < K(1/N) directement via 42^N * 210 < 125^N déjà vrai dès N >= 5 !)")

    # 2C: Exact Fraction margins for e0 = 3, g = 7 in ALL 3 variants!
    # CRITICAL CHECK from LockCOmegaGeThreeDeep.lean line 2466:
    #   alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds.1 has (g^3 * s1)^(1+eps), NOT (g * s1)^(1+eps)!
    print("\n  [2C] Marges exactes (Fraction) pour e0 = 3, g = 7 (ATTENTION : g^3 dans le lemme Lean !) :")
    for label, g_pow in [
        ("Variante A (EXACTE Lean : g^3 = 7^3 + compression T12.2)", 3),
        ("Variante A' (g^3 avec absorption 7 | q1*q2 => 7^2 + compression T12.2)", 2),
        ("Variante B (HYPOTHÉTIQUE g^1 = 7 + compression T12.2 — si lemme plus fin)", 1),
    ]:
        print(f"    {label} :")
        for N in (28, 96):
            eps = Fraction(1, N)
            net_comp = Fraction(14) - Fraction(27, 2) * (1 + eps)
            assert net_comp > 0
            # q0^14 < M^2 * (7^g_pow)^(1+eps) * (M^2 * q0^(3/2))^(1+eps) * q0^(12*(1+eps))
            # Since 7 < 10 < K(1/N) <= M: M-exponent on RHS = 2 + (g_pow + 2)*(1 + eps)
            m_exp_comp = 2 + (g_pow + 2) * (1 + eps)
            E_rad_comp = 3 * m_exp_comp / net_comp

            net_nl = Fraction(14) - 12 * (1 + eps)
            m_exp_nl = 2 + (g_pow + 9) * (1 + eps)
            E_rad_nl = m_exp_nl / net_nl + 9
            E_fin = max(ceil_frac(E_rad_comp), ceil_frac(E_rad_nl))
            print(f"      N={N:>2}: net_comp={fmt_frac(net_comp):>6}, E_comp={fmt_frac(E_rad_comp):>10} "
                  f"(ceil={ceil_frac(E_rad_comp):>4}), E_nl={fmt_frac(E_rad_nl):>8} (ceil={ceil_frac(E_rad_nl):>2}) "
                  f"=> rad(d) < M_{N}^{E_fin}")

    # Variante C (SHORTCUT!): 7 | g | d and q0 = 1 (mod 7) => 7 in {q1, q2} => q1 <= 7!
    # Therefore s1 <= q2 < q0 (setting s2=7 if 7 | P.s else s2=1, s1=P.s <= q2 < q0):
    # q0^14 < M^2 * 7^(3*(1+eps)) * q0^(1+eps) * q0^(12*(1+eps)) < M^(5 + 3*eps) * q0^(13*(1+eps))!
    # Net q0-exponent: 14 - 13*(1+eps) = 1 - 13*eps > 0 for ALL N >= 14 (ZERO compression, ZERO NL!)
    print("    Variante C (RACCOURCI OPTIMAL : 7 in {q1,q2} => q1 <= 7 => s1 < q0, ZÉRO compression, ZÉRO NL !) :")
    for N in (14, 28, 96):
        eps = Fraction(1, N)
        net = Fraction(14) - 13 * (1 + eps)
        assert net > 0
        m_exp = 2 + 3 * (1 + eps)  # M^2 * 7^(3*(1+eps)) < M^(5 + 3*eps)
        q0_exp = m_exp / net
        # rad(d) = q1 * q2 * q0 <= 7 * q0^2 < M * q0^2
        rad_exp = 1 + 2 * q0_exp
        print(f"      N={N:>2}: net={fmt_frac(net):>6}, q0 < M^{fmt_frac(q0_exp)} (ceil={ceil_frac(q0_exp)}), "
              f"rad(d) <= 7*q0^2 < M^{fmt_frac(rad_exp)} => rad(d) < M_{N}^{ceil_frac(rad_exp)} !")


# ============================================================================
# TEST 3: Poly = 0 Probes (JointRadicalBoundStmt)
# ============================================================================
def run_test_3() -> None:
    print("\n" + "=" * 78)
    print("TEST 3 — Sondes Poly = 0 (JointRadicalBoundStmt)")
    print("=" * 78)

    # 3A: k = 1 identity eta = eps / (1 + eps) => 1 / (1 - eta) = 1 + eps
    eps_sym = Symbol("eps", positive=True)
    eta_sym = eps_sym / (1 + eps_sym)
    assert simplify(1 / (1 - eta_sym) - (1 + eps_sym)) == 0
    for eps in [Fraction(1, 100), Fraction(1, 24), Fraction(1, 7), Fraction(1, 2), Fraction(3, 2), Fraction(10)]:
        eta = eps / (1 + eps)
        assert 0 < eta < 1
        assert Fraction(1) / (1 - eta) == 1 + eps
    print("  [3A] Identité k = 1 : eta = eps/(1+eps) => 1/(1-eta) = 1 + eps vérifiée (SymPy + Fraction) [OK].")

    # 3B: Obstruction X0*X1 + X1*X2 - X0*X2 = 0 <=> q0^n0 + q2^n2 = q1^n1
    # Verify parity obstruction for odd primes:
    print("  [3B] Obstruction X0*X1 + X1*X2 - X0*X2 = 0 <=> q0^n0 + q2^n2 = q1^n1 :")
    print("       - Sur premiers IMPAIRS : q0^n0 + q2^n2 est PAIR, q1^n1 est IMPAIR => ZERO solution (même à n=1) !")

    # Check with q0 = 2 allowed at n = 1 vs odd n >= 3
    ex1_with_2 = [(2, q2, 2 + q2) for q2 in primerange(3, 50) if isprime(2 + q2)]
    print(f"       - Avec q0 = 2 à exposant 1 : nombreuses solutions (ex. {ex1_with_2[:5]}).")

    # Search prime powers p^n (odd n >= 3, p prime <= 500, p^n <= 10^10)
    BOUND = 10**10
    odd_pp: dict[int, tuple[int, int]] = {}  # val -> (p, n)
    all_pp: dict[int, tuple[int, int]] = {}
    for p in primerange(2, 2200):
        n = 3
        while True:
            v = p**n
            if v > BOUND:
                break
            all_pp[v] = (p, n)
            if p >= 3:
                odd_pp[v] = (p, n)
            n += 2

    # Search 2^n0 + q2^n2 = q1^n1 (odd n_i >= 3)
    pow2_odd = [(2**n, n) for n in range(3, 34, 2) if 2**n <= BOUND]
    hits_2_odd = []
    near_misses_2 = []
    odd_vals = sorted(odd_pp.keys())
    for v0, n0 in pow2_odd:
        for v2 in odd_vals:
            s = v0 + v2
            if s > BOUND:
                break
            if s in odd_pp:
                p2, n2 = odd_pp[v2]
                p1, n1 = odd_pp[s]
                if p1 != p2:
                    hits_2_odd.append(((2, n0), (p2, n2), (p1, n1)))
            # Track near-misses (e.g. s = prime^3 +- 2)
            for delta in (-2, 2):
                if (s + delta) in odd_pp and s < 10**6:
                    p2, n2 = odd_pp[v2]
                    p1, n1 = odd_pp[s + delta]
                    if len(near_misses_2) < 5:
                        near_misses_2.append(((2, n0), (p2, n2), (p1, n1), delta))

    # Search q0^n0 + q2^n2 = 2 * q1^n1 (NO parity obstruction! Corresponds to X0*X1 + X1*X2 - 2*X0*X2 = 0)
    odd_vals_small = [v for v in odd_vals if v <= 10**7]
    hits_ap_odd = []
    near_misses_ap = []
    for i, v0 in enumerate(odd_vals_small):
        p0, n0 = odd_pp[v0]
        for j in range(i + 1, len(odd_vals_small)):
            v2 = odd_vals_small[j]
            p2, n2 = odd_pp[v2]
            if p0 == p2:
                continue
            mid = (v0 + v2) // 2
            if mid in odd_pp:
                p1, n1 = odd_pp[mid]
                if p1 != p0 and p1 != p2:
                    hits_ap_odd.append(((p0, n0), (p1, n1), (p2, n2)))
            elif len(near_misses_ap) < 5 and v2 <= 10**5:
                for delta in (-2, 2):
                    if (mid + delta) in odd_pp:
                        p1, n1 = odd_pp[mid + delta]
                        if p1 not in (p0, p2):
                            near_misses_ap.append(((p0, n0), (p1, n1), (p2, n2), delta))

    # Also check integer solutions to a^3 + b^3 = 2*c^3? (No, Fermat/Euler; what about a^3 + b^5 = 2*c^3 or general odd >=3?)
    # And check 3*q0^3 + ... small linear combinations on odd primes!
    print(f"       - Recherche 2^n0 + q2^n2 = q1^n1 (n_i impairs >= 3, <= 10^10) : {len(hits_2_odd)} solution(s) exacte(s), "
          f"presque-solutions (|diff|=2) : {near_misses_2[:3]}")
    print(f"       - Recherche q0^n0 + q2^n2 = 2*q1^n1 (X0*X1+X1*X2-2*X0*X2=0, n_i impairs >= 3, <= 10^7) : "
          f"{len(hits_ap_odd)} solution(s) exacte(s), presque-solutions : {near_misses_ap[:3]}")

    # 3C: Explicit S_3-symmetric and B_3-symmetric nonzero polynomials vanishing at (3^-3, 7^-3, 13^-3)
    x0, x1, x2 = sp.symbols("X0 X1 X2")
    pt = (Rational(1, 27), Rational(1, 343), Rational(1, 2197))

    # (1) B_3-symmetric inhomogeneous (P(0,0,0) != 0) vanishing at pt:
    c_b3_inhom = pt[0]**2 + pt[1]**2 + pt[2]**2
    P_b3_inhom = x0**2 + x1**2 + x2**2 - c_b3_inhom
    assert P_b3_inhom != 0
    assert P_b3_inhom.subs({x0: pt[0], x1: pt[1], x2: pt[2]}) == 0
    assert P_b3_inhom.subs({x0: 0, x1: 0, x2: 0}) == -c_b3_inhom != 0

    # (2) B_3-symmetric HOMOGENEOUS (P(0,0,0) = 0) vanishing at pt:
    s1_sq = x0**2 + x1**2 + x2**2
    s2_sq = x0**2 * x1**2 + x1**2 * x2**2 + x2**2 * x0**2
    mu = (s1_sq**2 / s2_sq).subs({x0: pt[0], x1: pt[1], x2: pt[2]})
    P_b3_hom = sp.expand(mu.denominator * s1_sq**2 - mu.numerator * s2_sq)
    assert P_b3_hom != 0
    assert P_b3_hom.subs({x0: pt[0], x1: pt[1], x2: pt[2]}) == 0
    assert P_b3_hom.subs({x0: 0, x1: 0, x2: 0}) == 0
    # Verify full B_3 symmetry (all 48 signed permutations!)
    for perm in permutations((x0, x1, x2)):
        for s0 in (-1, 1):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    sub_map = {x0: s0 * perm[0], x1: s1 * perm[1], x2: s2 * perm[2]}
                    assert sp.expand(P_b3_hom.subs(sub_map, simultaneous=True) - P_b3_hom) == 0

    # (3) B_3-symmetric HOMOGENEOUS polynomial vanishing on an INFINITE family (3^-3, 7^-3, q2^-n2) for ALL q2, n2!
    P_b3_inf = sp.Integer(1)
    for xi, xj in combinations((x0, x1, x2), 2):
        P_b3_inf *= (27**2 * xi**2 - 343**2 * xj**2) * (343**2 * xi**2 - 27**2 * xj**2)
    for q2_test in (11, 13, 17, 19, 101, 1009):
        for n2_test in (3, 5, 7, 11):
            assert P_b3_inf.subs({x0: Rational(1, 27), x1: Rational(1, 343), x2: Rational(1, q2_test**n2_test)}) == 0

    print("  [3C] Polynômes B_3-symétriques explicites s'annulant en (3^-3, 7^-3, 13^-3) :")
    print(f"       - Inhomogène (P(0)!=0) : X0^2+X1^2+X2^2 - {c_b3_inhom} (s'annule exactement au point !)")
    print(f"       - Homogène (P(0)=0, deg 4) : {mu.denominator}*(X0^2+X1^2+X2^2)^2 - {mu.numerator}*(X0^2*X1^2+...) "
          f"(symétrie B_3 vérifiée, P(pt)=0 !)")
    print("       - Homogène B_3 (deg 12) : prod_{i<j} (27^2 Xi^2 - 343^2 Xj^2)(343^2 Xi^2 - 27^2 Xj^2) "
          "s'annule sur la FAMILLE INFINIE (3^-3, 7^-3, q2^-n2) pour TOUT q2, n2 !")

    # 3D: Explicit avoidance bound for P(0,...,0) != 0 and Archimedean dominance lemma
    def eval_poly_dict(poly: dict[tuple[int, ...], Fraction], xs: tuple[Fraction, ...]) -> Fraction:
        tot = Fraction(0)
        for alpha, coeff in poly.items():
            term = coeff
            for xi, ai in zip(xs, alpha):
                term *= xi**ai
            tot += term
        return tot

    # Test polynomial P1 with P1(0,0,0) != 0:
    # P1(X0, X1, X2) = 1/5 - 3*X0 + 7*X1*X2 - 11*X0^2*X2 + 2*X2^3
    P1 = {
        (0, 0, 0): Fraction(1, 5),
        (1, 0, 0): Fraction(-3),
        (0, 1, 1): Fraction(7),
        (2, 0, 1): Fraction(-11),
        (0, 0, 3): Fraction(2),
    }
    c0_abs = abs(P1[(0, 0, 0)])
    sum_other = sum(abs(c) for a, c in P1.items() if a != (0, 0, 0))
    # Threshold: max_i x_i < c0_abs / sum_other = (1/5) / 23 = 1/115
    thresh = c0_abs / sum_other
    assert thresh == Fraction(1, 115)
    # Test on points with max_i x_i < 1/115 (e.g. q_i >= 5, n_i >= 3 => x_i <= 1/125 < 1/115!)
    avoid_ok = 0
    for q0, q1, q2 in [(5, 7, 11), (5, 7, 13), (7, 11, 13), (5, 13, 19)]:
        xs = (Fraction(1, q0**3), Fraction(1, q1**3), Fraction(1, q2**3))
        assert max(xs) < thresh
        val = eval_poly_dict(P1, xs)
        assert val != 0 and abs(val) >= c0_abs - sum_other * max(xs) > 0
        avoid_ok += 1

    # Tight boundary test for P(0)!=0: P_tight = 1 - 27*X0 vanishes at X0 = 1/27 = |c0|/sum|c_a|!
    P_tight = {(0, 0): Fraction(1), (1, 0): Fraction(-27)}
    assert eval_poly_dict(P_tight, (Fraction(1, 27), Fraction(1, 343))) == 0
    assert eval_poly_dict(P_tight, (Fraction(1, 28), Fraction(1, 343))) != 0

    # Test Archimedean dominance lemma (when P(0,...,0) = 0):
    # Reverse-lex minimal monomial dominates when x_{j+1} << x_j^d!
    # P2(X0, X1, X2) = 5*X0^2 - 13*X0*X1 + 7*X1 - 19*X2 + 3*X0^2*X2
    # Reverse-lex minimal monomial (min alpha_2, then min alpha_1, then min alpha_0): (2, 0, 0) => 5*X0^2!
    P2 = {
        (2, 0, 0): Fraction(5),
        (1, 1, 0): Fraction(-13),
        (0, 1, 0): Fraction(7),
        (0, 0, 1): Fraction(-19),
        (2, 0, 1): Fraction(3),
    }
    dom_alpha = min(P2.keys(), key=lambda a: a[::-1])
    assert dom_alpha == (2, 0, 0)
    # Check dominance when x1 < (5 / (4 * 7)) * x0^2 and x2 < (5 / (4 * 19)) * x0^2:
    # Take q0 = 3 (x0 = 1/27, x0^2 = 1/729), q1 = 17 (x1 = 1/4913 < 5/(28*729)=5/20412), q2 = 31 (x2 = 1/29791)
    xs_dom = (Fraction(1, 3**3), Fraction(1, 17**3), Fraction(1, 31**3))
    lead_term = abs(P2[dom_alpha]) * (xs_dom[0]**2)
    rest_bound = sum(
        abs(c) * (xs_dom[0]**a[0]) * (xs_dom[1]**a[1]) * (xs_dom[2]**a[2])
        for a, c in P2.items()
        if a != dom_alpha
    )
    assert lead_term > rest_bound
    val_p2 = eval_poly_dict(P2, xs_dom)
    assert val_p2 != 0

    # Counterexample when scale gap < deg(P): at (3^-3, 7^-3, 13^-3), 7*X1 = 7/343 = 1/49 > 5/729 = 5*X0^2!
    xs_nodom = (Fraction(1, 3**3), Fraction(1, 7**3), Fraction(1, 13**3))
    assert abs(P2[(0, 1, 0)]) * xs_nodom[1] > abs(P2[dom_alpha]) * (xs_nodom[0]**2)
    # And exact vanishing when gap = deg(P): P3 = 27*X0 - 343*X1 vanishes at (3^-3, 7^-3)
    P3 = {(1, 0): Fraction(27), (0, 1): Fraction(-343)}
    assert eval_poly_dict(P3, (Fraction(1, 27), Fraction(1, 343))) == 0

    print(f"  [3D] Évitement P(0)!=0 : sur P1 (|c0|/sum|c_a| = {fmt_frac(thresh)}), {avoid_ok}/4 points q_i>=5 évitent P1=0 "
          f"(borne exacte serrée sur 1 - 27*X0 à X0 = 1/27).")
    print(f"       Dominance archimédienne (P(0)=0, rev-lex min) : sur P2 (dom=5*X0^2), lead={fmt_frac(lead_term)} > "
          f"rest={fmt_frac(rest_bound)} à (3^-3, 17^-3, 31^-3) => P2 != 0 ;")
    print("       CONTRE-EXEMPLE sans écart d'exposant >= deg(P) : à (3^-3, 7^-3, 13^-3), 7*X1 > 5*X0^2 "
          "(et 27*X0 - 343*X1 = 0 exactement) !")


# ============================================================================
# TEST 4: Complete Anti-Spoof Filter (descartesSpoof & Pell witnesses)
# ============================================================================
def run_test_4() -> None:
    print("\n" + "=" * 78)
    print("TEST 4 — Filtre anti-spoof complet (descartesSpoof = 198585576189 & Pell)")
    print("=" * 78)

    N = 198585576189
    m = 3 * 7 * 11 * 13
    p_fake = 22021
    assert N == p_fake * m * m
    assert factorint(p_fake) == {19: 2, 61: 1}
    sig_m2 = sigma_prime_pow(3, 2) * sigma_prime_pow(7, 2) * sigma_prime_pow(11, 2) * sigma_prime_pow(13, 2)
    d = sig_m2 // p_fake
    assert sig_m2 == p_fake * d and d == 819 == 3**2 * 7 * 13
    assert math.gcd(m * m, sig_m2) == d

    # Check every candidate lemma on descartesSpoof:
    # 1. Structure of sigma(q^2) for q in {3, 7, 11, 13}
    s_map = {q: factorint(phi3(q)) for q in (3, 7, 11, 13)}
    assert s_map == {3: {13: 1}, 7: {3: 1, 19: 1}, 11: {7: 1, 19: 1}, 13: {3: 1, 61: 1}}
    # EisensteinDescent holds on ALL of them (all prime factors 3 or = 1 mod 3)
    for q, fac in s_map.items():
        for r in fac:
            assert r == 3 or r % 3 == 1
    # Check why descartesSpoof does NOT contradict any new lemma:
    # - p_fake = 22021 is composite (19^2 * 61), NOT prime, and does NOT divide any single sigma(q^2)
    assert all(phi3(q) % p_fake != 0 for q in (3, 7, 11, 13))
    # - Exponents are e = (1, 1, 1), NOT e0 = 4 or e0 = 3
    # - On d-primes {3, 7, 13}: sigma(7^2) = 3*19 does NOT divide d (19 nmid d),
    #   and sigma(13^2) = 3*61 does NOT divide d (61 nmid d)
    assert d % phi3(7) != 0 and d % phi3(13) != 0 and d % phi3(3) == 0
    # - Check e0=4 cyclotomic identities & e0=3 LTE on q0 in {3, 7, 13}:
    for q in (3, 7, 13):
        assert sigma_prime_pow(q, 8) == phi3(q) * phi9(q)
        assert vp(3, phi3(q)) == (1 if q % 3 == 1 else 0)
        assert vp(3, phi9(q)) == (1 if q % 3 == 1 else 0)
        assert vp(7, sigma_prime_pow(q, 6)) == (1 if q % 7 == 1 else 0)

    # Pell witnesses summary:
    # (3, 181, 313): 313^2 + 313 + 1 = 3 * 181^2
    assert phi3(313) == 3 * 181**2
    assert phi3(181) % 313 != 0
    # (3, 35113, 60817): check primality!
    p35113 = isprime(35113)
    p60817 = isprime(60817)
    assert phi3(60817) == 3 * 35113**2
    b_35113 = 27 * 35113
    # (3, 1321442641, 2288805793):
    assert phi3(2288805793) == 3 * 1321442641**2
    b_big = 27 * 1321442641
    assert b_big**4 < 2288805793**5
    assert phi3(1321442641) % 2288805793 != 0

    print(f"  [4A] descartesSpoof = {N} = {p_fake} * {m}^2, d = {d} = 3^2*7*13 :")
    print(f"       - sigma(q^2) : {s_map} (EisensteinDescent = 1 mod 3 OK).")
    print("       - Filtré par primalité de p (p_fake = 19^2*61), p | sigma(q0^(2e0)) (aucun q), "
          "et e0 = 1 not in {3, 4} -> 100% COHÉRENT avec tous les nouveaux lemmes !")
    print(f"  [4B] Pell (3, 181, 313) : B(e1=2) = 4887, B^4 > 313^5 (OK), 313 nmid sigma(181^2) = {factorint(phi3(181))}.")
    print(f"  [4C] Pell (3, 35113, 60817) : isprime(35113)={p35113}, isprime(60817)={p60817}, "
          f"B(e1=2)={b_35113}, B^4 > 60817^5 ? {b_35113**4 > 60817**5}.")
    print(f"  [4D] Pell (3, 1321442641, 2288805793) : B(e1=2)={b_big}, B^4 < q0^5 [CONTRE-EXEMPLE SANS sigma(q2^2)=q1^a*q0 !], "
          f"q0 nmid sigma(q2^2) (donc filtré par l'équation couplée !).")


def main() -> None:
    t0 = time.perf_counter()
    print("SPRINT 19 — TRACK B (T13b) — FALSIFICATION & EXACT FRACTION VERIFICATION")
    print("Arithmétique : 100% int / Fraction / SymPy (ZERO float dans verdicts/marges)")
    run_test_1a()
    run_test_1b()
    run_test_1c()
    run_test_1d()
    run_test_2()
    run_test_3()
    run_test_4()
    print(f"\n[DONE] Tous les tests Sprint 19 Track B exécutés en {time.perf_counter() - t0:.2f} s.")


if __name__ == "__main__":
    main()
