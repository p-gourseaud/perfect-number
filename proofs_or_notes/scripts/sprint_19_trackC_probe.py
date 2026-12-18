#!/usr/bin/env python3
"""
Sprint 19 — Track C Computational Probe (T13c)
100% exact arithmetic (int / Fraction / sympy) for all assertions and bounds.
Floating-point math.log is used strictly for human-readable display of ratios.

Batterie 1 — Axe 4 : Percée inconditionnelle rad(n)^8 < n^5 (5/8), constantes & test < 5/8.
Batterie 2 — Verrou B α = 5 (ResLockBAlpha5V5) : Sondage 13 ≤ p ≤ 100 000 & JointRadicalBound.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
from typing import Dict, List, Tuple

import sympy as sp
from sympy import factorint, isprime, primerange


def exact_nth_root_floor(num: int, den: int, k: int) -> int:
    """Return the largest integer C >= 0 such that C^k <= num / den (i.e. den * C^k <= num)."""
    assert den > 0 and k >= 1
    if num < 0:
        return -1
    if num == 0:
        return 0
    # Upper bound via bit length
    q = num // den
    if q == 0:
        return 0
    hi = 1 << ((q.bit_length() + k - 1) // k + 1)
    lo = 0
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if den * (mid ** k) <= num:
            lo = mid
        else:
            hi = mid - 1
    assert den * (lo ** k) <= num < den * ((lo + 1) ** k)
    return lo


def exact_ceil_div(num: int, den: int) -> int:
    assert den > 0
    return (num + den - 1) // den


def radical_from_factors(fac: Dict[int, int]) -> int:
    r = 1
    for p in fac:
        r *= p
    return r


def squarefree_and_sqrt_from_factors(fac: Dict[int, int]) -> Tuple[int, int]:
    """Given prime factorization of m > 0, return exact (s, y) with m = s * y^2 and s squarefree."""
    s = 1
    y = 1
    for p, e in fac.items():
        if e & 1:
            s *= p
        if e >= 2:
            y *= p ** (e // 2)
    return s, y


def vp(n: int, p: int) -> int:
    """Exact p-adic valuation of positive integer n."""
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def eisenstein_rep(n: int) -> Tuple[int, int] | None:
    """
    Find explicit (u, v) in N^2 with u^2 + u*v + v^2 = n for small/moderate n
    (used to exhibit explicit witnesses on extremal cases).
    """
    lim = math.isqrt(n)
    for u in range(lim + 1):
        # v^2 + u*v + (u^2 - n) = 0 => disc = 4*n - 3*u^2
        disc = 4 * n - 3 * u * u
        if disc < 0:
            break
        s = math.isqrt(disc)
        if s * s == disc and s >= u and (s - u) % 2 == 0:
            v = (s - u) // 2
            assert u * u + u * v + v * v == n
            return (u, v)
    return None


# =============================================================================
# BATTERIE 1 — Axe 4 : Percée rad(n)^8 < n^5 (5/8), constantes & < 5/8
# =============================================================================

def run_battery_1() -> None:
    t0 = time.perf_counter()
    print("=" * 88)
    print("BATTERIE 1 — AXE 4 : PERCÉE INCONDITIONNELLE rad(n)^8 < n^5 (5/8) & CONSTANTES")
    print("=" * 88)

    # -------------------------------------------------------------------------
    # 1A. Congruence q ≡ 1 (mod 6) & pairs (q, r) with q^2 | r^2 + r + 1
    # -------------------------------------------------------------------------
    print("\n--- 1A. Congruence q^2 | r^2 + r + 1 (q ≤ 200, r ≤ 10 000, premiers impairs) ---")
    mod9_vals = sorted({(r * r + r + 1) % 9 for r in range(9)})
    mod5_vals = sorted({(r * r + r + 1) % 5 for r in range(5)})
    assert 0 not in mod9_vals, "9 unexpectedly divides r^2+r+1!"
    assert 0 not in mod5_vals, "5 unexpectedly divides r^2+r+1!"
    print(f"Exact residues (r^2+r+1) mod 9 = {mod9_vals} (0 absent => 9 ∤ r^2+r+1 universel)")
    print(f"Exact residues (r^2+r+1) mod 5 = {mod5_vals} (0 absent => 5 ∤ r^2+r+1 universel)")

    odd_primes_q = [q for q in primerange(3, 201)]
    odd_primes_r = [r for r in primerange(3, 10001)]

    # Check which odd primes q <= 200 have ANY residue r mod q^2 with q^2 | r^2+r+1
    q_with_root_mod_q2 = []
    for q in odd_primes_q:
        q2 = q * q
        has_root = any((r * r + r + 1) % q2 == 0 for r in range(q2))
        if has_root:
            assert q % 6 == 1 and q >= 7, f"Counterexample to q ≡ 1 [MOD 6]: q={q}"
            q_with_root_mod_q2.append(q)
        else:
            assert q % 6 != 1, f"q ≡ 1 [MOD 6] unexpectedly has no root mod q^2: q={q}"
    print(f"Primes q ≤ 200 admitting a root of r^2+r+1 ≡ 0 (mod q^2): {len(q_with_root_mod_q2)} primes")
    print(f"  All satisfy q ≡ 1 [MOD 6] (q ≥ 7): {q_with_root_mod_q2[:12]} ...")

    # Enumerate ALL odd prime pairs (q, r) with q <= 200, r <= 10000, q^2 | r^2+r+1
    pairs_qr: List[Tuple[int, int, int]] = []  # (q, r, j=(r^2+r+1)//q^2)
    for q in odd_primes_q:
        q2 = q * q
        for r in odd_primes_r:
            quad = r * r + r + 1
            if quad % q2 == 0:
                j = quad // q2
                assert q % 6 == 1 and q >= 7
                assert 3 * q2 <= quad, f"FAILED 3*q^2 <= r^2+r+1 at q={q}, r={r}"
                assert 3 * q2 < 2 * r * r, f"FAILED 3*q^2 < 2*r^2 at q={q}, r={r}"
                assert j >= 3 and j % 2 == 1
                pairs_qr.append((q, r, j))

    print(f"Total odd prime pairs (q ≤ 200, r ≤ 10000) with q^2 | r^2+r+1: {len(pairs_qr)}")
    print("  ALL pass: q ≡ 1 [MOD 6] (q ≥ 7), 3*q^2 ≤ r^2+r+1, 3*q^2 < 2*r^2.")

    pairs_by_r = sorted(pairs_qr, key=lambda x: (x[1], x[0]))
    pairs_by_j = sorted(pairs_qr, key=lambda x: (x[2], x[0], x[1]))
    pairs_by_q = sorted(pairs_qr, key=lambda x: (x[0], x[1]))

    print("  Smallest 12 pairs sorted by r:")
    for q, r, j in pairs_by_r[:12]:
        ratio = Fraction(2 * r * r, 3 * q * q)
        print(f"    (q={q:3d}, r={r:4d}): r^2+r+1 = {j} * {q}^2, 2r^2/(3q^2) = {float(ratio):.6f}")

    print("  Smallest 10 quotients j = (r^2+r+1)/q^2:")
    for q, r, j in pairs_by_j[:10]:
        ratio = Fraction(2 * r * r, 3 * q * q)
        print(f"    j={j:3d} at (q={q:3d}, r={r:4d}): r^2+r+1 = {r*r+r+1} = {j}*{q}^2, 2r^2/(3q^2) = {float(ratio):.6f}")

    # Check if j = 3 is EVER attained for odd primes q, r (up to r <= 100000 via Pell search!)
    # r^2 + r + 1 = 3*q^2 <=> (2r+1)^2 - 12*q^2 = -3 <=> (2q)^2 - 3*((2r+1)/3)^2 = 1
    # Let x = 2q, y = (2r+1)/3; x^2 - 3*y^2 = 1 with x = 2*prime, y odd, r = (3y-1)/2 prime
    j3_prime_hits = []
    x_p, y_p = 2, 1
    for _ in range(15):
        if x_p % 2 == 0:
            q_cand = x_p // 2
            if (3 * y_p - 1) % 2 == 0:
                r_cand = (3 * y_p - 1) // 2
                if q_cand >= 3 and r_cand >= 3:
                    assert r_cand * r_cand + r_cand + 1 == 3 * q_cand * q_cand
                    if isprime(q_cand) and isprime(r_cand):
                        j3_prime_hits.append((q_cand, r_cand))
        x_p, y_p = 2 * x_p + 3 * y_p, x_p + 2 * y_p
    print(f"  Exact Pell search for j=3 (r^2+r+1 = 3*q^2, both odd primes, first 15 Pell sols): {j3_prime_hits}")
    if j3_prime_hits:
        q0, r0 = j3_prime_hits[0]
        print(f"    Smallest j=3 prime pair: q={q0}, r={r0} (q^2={q0*q0}, r^2+r+1={r0*r0+r0+1}=3*q^2) -> 3*q^2 <= r^2+r+1 is SHARP!")

    # -------------------------------------------------------------------------
    # 1B. Exact verification of the 5 termination cases (a)-(e) in Case C1
    # -------------------------------------------------------------------------
    print("\n--- 1B. Vérification exacte des 5 cas de terminaison (a)–(e) du Cas C1 (chaîne maximale) ---")

    # Exact constants
    c_a = Fraction(225 ** 2, 3)
    c_cj1 = Fraction(225 ** 4, 9)
    c_e = Fraction(225 ** 4, 3)
    assert c_a == 16875 and c_a.denominator == 1
    assert c_cj1 == 284765625 and c_cj1.denominator == 1
    assert c_e == 854296875 and c_e.denominator == 1
    print(f"  (a) e_t ≥ 2 : 225^2 / 3 = {c_a} (EXACT integer, 0 N_MIN)")
    print(f"  (c, j=1)    : 225^4 / 9 = {c_cj1} (EXACT integer, 0 N_MIN)")
    print(f"  (e) fresh t∤h: 225^4 / 3 = {c_e} (EXACT integer, 0 N_MIN)")

    # Verify algebraic elimination in (a), (c, j=1), (e) with exact SymPy rational exponents
    # Check (a):
    # Given: 3*q^4*p < 4*m^2*T^4 (T = t^(e_t-1)), 4*p^2 < 9*q^4, T*rad <= p*m, n = p*m^2, 225*rad^2 <= p*n
    # Step 1: 4*p^3 = (4*p^2)*p < 9*q^4*p = 3*(3*q^4*p) < 12*m^2*T^4 => p^3 < 3*m^2*T^4
    # Step 2: p^3*rad^4 < 3*m^2*(T*rad)^4 <= 3*m^2*(p*m)^4 = 3*p^4*m^6 = 3*p*(p*m^2)^3 = 3*p*n^3
    #         => p^2*rad^4 < 3*n^3
    # Step 3: 225^2 * rad^8 = (225*rad^2)^2 * rad^4 <= (p*n)^2 * rad^4 = (p^2*rad^4)*n^2 < 3*n^5
    #         => (225^2 / 3) * rad^8 < n^5 => 16875 * rad^8 < n^5
    q_s, p_s, m_s, rad_s, T_s, R_s, t_s = sp.symbols("q p m rad T R t", positive=True)
    n_s = p_s * m_s ** 2
    assert sp.simplify(3 * m_s ** 2 * (p_s * m_s) ** 4 - 3 * p_s * n_s ** 3) == 0
    assert sp.simplify(Fraction(9, 4) * Fraction(4, 3) - 3) == 0
    # Check 2*e_t <= 4*(e_t - 1) for e_t >= 2
    for e_t in range(2, 50):
        assert 2 * e_t <= 4 * (e_t - 1)
    assert not (2 * 1 <= 4 * (1 - 1))

    # Check (b): 5*(3*q^2) < 6*(q^2+q+1) <=> 9*q^2 - 6*q - 6 < 0 <=> 3*q^2 - 2*q - 2 < 0
    q_var = sp.Symbol("q", real=True)
    poly_b = 5 * (3 * q_var ** 2) - 6 * (q_var ** 2 + q_var + 1)
    assert sp.expand(poly_b) == 9 * q_var ** 2 - 6 * q_var - 6
    roots_b = sp.solve(poly_b, q_var)
    max_root_b = max(roots_b, key=lambda r: float(r))
    assert sp.simplify(max_root_b - (1 + sp.sqrt(7)) / 3) == 0
    # Verify poly_b > 0 for all q >= 2 (exact check: 1 + sqrt(7) < 5 => (1+sqrt(7))/3 < 5/3 < 2, since 7 < 16)
    assert 7 < 16  # => sqrt(7) < 4 => (1+sqrt(7))/3 < 5/3 < 2
    for q_int in range(2, 200):
        assert 5 * (3 * q_int ** 2) > 6 * (q_int ** 2 + q_int + 1)
    assert 5 * (3 * 1 ** 2) < 6 * (1 ** 2 + 1 + 1)  # fails at q=1 -> q>=2 sharp!
    # Also check 5*(p+1) <= 6*p for all p >= 5
    for p_int in range(5, 200):
        assert 5 * (p_int + 1) <= 6 * p_int
    assert 5 * (4 + 1) > 6 * 4
    print(f"  (b) e_t=1, t=q : 15q^2 - 6(q^2+q+1) = 9q^2-6q-6 > 0 ∀ q ≥ 2 (max root (1+√7)/3 ≈ {float(max_root_b):.6f} < 2); 5(p+1)≤6p ∀ p≥5.")

    # Check (c, j>=2) and (d): 3*q^2 < q^2 + q + 2 <=> 2*q^2 - q - 2 < 0
    poly_cd = 3 * q_var ** 2 - (q_var ** 2 + q_var + 2)
    assert sp.expand(poly_cd) == 2 * q_var ** 2 - q_var - 2
    roots_cd = sp.solve(poly_cd, q_var)
    max_root_cd = max(roots_cd, key=lambda r: float(r))
    assert sp.simplify(max_root_cd - (1 + sp.sqrt(17)) / 4) == 0
    assert 17 < 49  # => sqrt(17) < 7 => (1+sqrt(17))/4 < 2
    for q_int in range(2, 200):
        assert 3 * q_int ** 2 > q_int ** 2 + q_int + 2
    assert 3 * 1 ** 2 < 1 ** 2 + 1 + 2  # fails at q=1 -> q>=2 sharp!
    print(f"  (c, j≥2) & (d) : 3q^2 - (q^2+q+2) = 2q^2-q-2 > 0 ∀ q ≥ 2 (max root (1+√17)/4 ≈ {float(max_root_cd):.6f} < 2).")

    # Check (c, j=1): q^2 < 2*R and q^2*R*p < 2*m^2 => q^4*p < 4*m^2; with 4*p^2 < 9*q^4 => p^3 < 9*m^2 => p^4 < 9*n
    assert Fraction(9, 4) * 4 == 9
    # Check (e): 3*q^2 < 2*R*t^2 and q^2*R*t^2*p < 2*m^2 => 3*q^4*p < 4*m^2; with 4*p^2 < 9*q^4 => p^3 < 3*m^2 => p^4 < 3*n
    assert Fraction(9, 4) * Fraction(4, 3) == 3

    # Check telescoping abundance lemma on concrete synthetic odd prime chains of length k=1..6
    # Verify: prod_{i=1}^k sigma(r_i^2)/r_i^2 < 2 whenever prod_{i=1}^k r_i has sigma(R^2) < 2*R^2
    # Wait: even simpler, check that for ANY odd primes r_1 < ... < r_k, sigma(r_i^2)/r_i^2 = 1 + 1/r_i + 1/r_i^2,
    # and the telescoping cancellation (3*q^2 * prod_{i=1}^{k-1} r_i) / prod_{i=1}^k r_i^2 = 3*q^2 / (R * r_k)
    for k in [1, 2, 3, 5, 10]:
        syms = sp.symbols(f"r1:{k+1}", positive=True)
        R_expr = sp.prod(syms)
        prefix = sp.prod(syms[:-1]) if k > 1 else sp.Integer(1)
        assert sp.simplify((3 * q_s ** 2 * prefix) / (R_expr ** 2) - 3 * q_s ** 2 / (R_expr * syms[-1])) == 0
        # For (c, j>=2): extra factor r_k gives 3*q^2 * R / R^2 = 3*q^2 / R
        assert sp.simplify((3 * q_s ** 2 * prefix * syms[-1]) / (R_expr ** 2) - 3 * q_s ** 2 / R_expr) == 0
        # For (c, j=1): q^2 * r_k * prefix / R^2 = q^2 / R
        assert sp.simplify((q_s ** 2 * prefix * syms[-1]) / (R_expr ** 2) - q_s ** 2 / R_expr) == 0
        # For (d) & (e): extra factor sigma(t^2) >= r_k gives 3*q^2 * R / (R^2 * t^2) = 3*q^2 / (R * t^2)
        assert sp.simplify((3 * q_s ** 2 * prefix * syms[-1]) / (R_expr ** 2 * t_s ** 2) - 3 * q_s ** 2 / (R_expr * t_s ** 2)) == 0
        # For (a): extra factor sigma(t^(2e)) >= r_k gives 3*q^2 * R / (R^2 * t^(2e)) = 3*q^2 / (R * t^(2e))
    print("  Telescoping identities symbolically verified for chain lengths k ∈ {1, 2, 3, 5, 10}: ALL EXACT.")

    # -------------------------------------------------------------------------
    # 1C. Complete Branch-by-Branch Max Constant C in C * rad(n)^8 < n^5
    # -------------------------------------------------------------------------
    print("\n--- 1C. Constante maximale exacte C dans C * rad(n)^8 < n^5 sur TOUTES les branches ---")
    N_MIN_OLD = 19538715893697
    N_MIN_NEW = 10 ** 17

    # Each branch gives an inequality of the form:
    #   L * rad(n)^a < R * n^b   (with b/a <= 5/8)
    # To deduce C * rad(n)^8 < n^5:
    # Raise L * rad^a < R * n^b to power 8/g, where g = gcd(a, 8), let P = 8//g, Q = a//g.
    # Then L^P * (rad^8)^Q < R^P * n^(b*P).
    # We want C^Q * (rad^8)^Q < (n^5)^Q = n^(5*Q).
    # Gap exponent on n: D = 5*Q - b*P >= 0.
    # Sufficient condition (exact): R^P * C^Q <= L^P * N_MIN^D.
    # (If D == 0 and R^P * C^Q <= L^P, zero N_MIN is needed!)
    branches = [
        # (name, L, a, R, b, note)
        ("5 ≤ α (968877*rad^2 ≤ n, strict via n>1)", 968877, 2, 1, 1, "exp 1/2 = 0.5000"),
        ("Branch H1: v_q ≥ 2 (unifié: 8*rad^12 < 81*n^7)", 8, 12, 81, 7, "exp 7/12 = 0.5833"),
        ("  [alt] Branch H1a: v_q = 2 (Brauer: 52488*rad^12 < n^7)", 52488, 12, 1, 7, "exp 7/12 = 0.5833"),
        ("  [alt] Branch H1b: v_q ≥ 3 (64*rad^18 < 2187*n^10)", 64, 18, 2187, 10, "exp 5/9 = 0.5556"),
        ("Branch H2a: v_q=1, v_r = 2 (648*rad^8 < n^5)", 648, 8, 1, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Branch H2b: v_q=1, v_r ≥ 3 (512*rad^18 < 3^11*n^11)", 512, 18, 3 ** 11, 11, "exp 11/18 = 0.6111"),
        ("Case C2 q<17 (p^4 < n + 225*rad^2 ≤ p*n)", 225 ** 4, 8, 1, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2b): p^4 < 162*n", 225 ** 4, 8, 162, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2c): p^4 < 18*n", 225 ** 4, 8, 18, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2d-i): 2*p^4 < 25*n", 2 * (225 ** 4), 8, 25, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2d-ii): p^8 < 243*n^2", 225 ** 8, 16, 243, 10, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2d-iii) e_t ≥ 2: 4*rad^28 < 3^15*n^17", 4, 28, 3 ** 15, 17, "exp 17/28 = 0.6071"),
        ("Case C2 (2d-iii) e_t=1 (R1,T1): 2*p^8 < 729*n^2", 2 * (225 ** 8), 16, 729, 10, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2d-iii) e_t=1 (*,T0): p^4 < 27*n", 225 ** 4, 8, 27, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("Case C2 (2d-iii) e_t=1 (R0,*): 2*p^4 < 27*n", 2 * (225 ** 4), 8, 27, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("NEW Case C1 (base r_1 ∤ h): p^4 < 3*n", 225 ** 4, 8, 3, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("NEW Case C1 (a) e_t ≥ 2: p^2*rad^4 < 3*n^3", 225 ** 2, 8, 3, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("NEW Case C1 (c, j=1): p^4 < 9*n", 225 ** 4, 8, 9, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
        ("NEW Case C1 (e) fresh t ∤ h: p^4 < 3*n", 225 ** 4, 8, 3, 5, "exp 5/8 = 0.6250 (0 N_MIN)"),
    ]

    min_c_old = None
    min_c_new = None
    min_br_old = ""
    min_br_new = ""

    print(f"  {'Branch':<56} | {'C_max(19.5e12)':>15} | {'C_max(10^17)':>15} | Note")
    print("  " + "-" * 116)
    for name, L, a, R, b, note in branches:
        g = math.gcd(a, 8)
        P = 8 // g
        Q = a // g
        D = 5 * Q - b * P
        assert D >= 0, f"Exponent > 5/8 on {name}!"
        LP = L ** P
        RP = R ** P
        c_old = exact_nth_root_floor(LP * (N_MIN_OLD ** D), RP, Q)
        c_new = exact_nth_root_floor(LP * (N_MIN_NEW ** D), RP, Q)
        c_old_str = f"{c_old:,}" if c_old < 10 ** 12 else f">10^{len(str(c_old))-1}"
        c_new_str = f"{c_new:,}" if c_new < 10 ** 12 else f">10^{len(str(c_new))-1}"
        print(f"  {name:<56} | {c_old_str:>15} | {c_new_str:>15} | {note}")
        if not name.startswith("  [alt]"):
            if min_c_old is None or c_old < min_c_old:
                min_c_old = c_old
                min_br_old = name
            if min_c_new is None or c_new < min_c_new:
                min_c_new = c_new
                min_br_new = name

    print(f"\n  >>> GLOBAL BEST INTEGER C (current bounds, N_MIN = {N_MIN_OLD}): C = {min_c_old} (bottleneck: {min_br_old})")
    print(f"  >>> GLOBAL BEST INTEGER C (current bounds, N_MIN = 10^17): C = {min_c_new} (bottleneck: {min_br_new})")

    # Exact verification of the specific prompt formulas
    print("\n  Exact prompt threshold checks (N_MIN = 10^17):")
    # 1. Branch H v_r >= 3: (3^11 / 512)^4 * C^9 <= 10^17
    rhs_H = 512 ** 4 * N_MIN_NEW
    lhs_H_base = (3 ** 11) ** 4
    c_H_max = exact_nth_root_floor(rhs_H, lhs_H_base, 9)
    assert lhs_H_base * (c_H_max ** 9) <= rhs_H < lhs_H_base * ((c_H_max + 1) ** 9)
    n0_H_1 = exact_ceil_div(lhs_H_base, 512 ** 4)
    print(f"    Branch H, v_r ≥ 3 : (3^11/512)^4 = {Fraction(lhs_H_base, 512**4)} ≈ {lhs_H_base / 512**4:.4f} (n₀(C=1) = {n0_H_1:,})")
    print(f"      C_max(10^17) = {c_H_max}: C={c_H_max} => {lhs_H_base * c_H_max**9} ≤ {rhs_H}; C={c_H_max+1} => {lhs_H_base * (c_H_max+1)**9} > {rhs_H}")

    # 2. Case C2 (2d-iii) e_t >= 2: (3^15 / 4)^2 * C^7 <= 10^17
    rhs_C2 = 4 ** 2 * N_MIN_NEW
    lhs_C2_base = (3 ** 15) ** 2
    c_C2_max = exact_nth_root_floor(rhs_C2, lhs_C2_base, 7)
    assert lhs_C2_base * (c_C2_max ** 7) <= rhs_C2 < lhs_C2_base * ((c_C2_max + 1) ** 7)
    n0_C2_1 = exact_ceil_div(lhs_C2_base, 16)
    print(f"    Case C2 (2d-iii) e_t ≥ 2 : (3^15/4)^2 = {Fraction(lhs_C2_base, 16)} ≈ {lhs_C2_base / 16:.4f} (n₀(C=1) = {n0_C2_1:,})")
    print(f"      C_max(10^17) = {c_C2_max}: C={c_C2_max} => {lhs_C2_base * c_C2_max**7} ≤ {rhs_C2}; C={c_C2_max+1} => {lhs_C2_base * (c_C2_max+1)**7} > {rhs_C2}")

    # 3. Branch H v_q >= 2: 8*rad^12 < 81*n^7 => (81/8)^2 * C^3 <= 10^17
    rhs_Hq = 8 ** 2 * N_MIN_NEW
    lhs_Hq_base = 81 ** 2
    c_Hq_max = exact_nth_root_floor(rhs_Hq, lhs_Hq_base, 3)
    assert lhs_Hq_base * (c_Hq_max ** 3) <= rhs_Hq < lhs_Hq_base * ((c_Hq_max + 1) ** 3)
    print(f"    Branch H, v_q ≥ 2 : (81/8)^2 = {Fraction(lhs_Hq_base, 64)} ≈ {lhs_Hq_base/64:.6f}")
    print(f"      C_max(10^17) = {c_Hq_max:,} (and C_max(19.5e12) = {exact_nth_root_floor(64*N_MIN_OLD, 6561, 3):,})")

    # BONUS: What if we tighten p <= q^2+q+1 < (16/15)*q^2 (valid for ALL q >= 17) in C2 (2d-iii) e_t >= 2?
    # Verify 15*(q^2+q+1) < 16*q^2 for all q >= 17:
    # 16*q^2 - 15*q^2 - 15*q - 15 = q^2 - 15*q - 15; at q=17: 289 - 255 - 15 = 19 > 0!
    assert 17 * 17 - 15 * 17 - 15 == 19 > 0
    # In C2 (2d-iii) e_t >= 2:
    #   15*p < 16*q^2, q < 3*T^4 => 15*p < 144*T^8 => 5*p < 48*T^8 => 5*rad^8 < 48*p^3*n^4
    #   Also p^7: (15*p)^3 < (16*q^2)^3 => 3375*p^3 < 4096*q^6; q^6*p^2 < 16*m^4
    #   => 3375*p^7 < 4096*16*n^2 = 65536*n^2
    #   Combine (5*rad^8)^7 < (48*p^3*n^4)^7 = 48^7 * (p^7)^3 * n^28 < 48^7 * (65536/3375)^3 * n^34
    #   Wait: 5^7 * 3375^3 * rad^56 < 48^7 * 65536^3 * n^34!
    L_tight = (5 ** 7) * (3375 ** 3)
    R_tight = (48 ** 7) * (65536 ** 3)
    g_tr = math.gcd(L_tight, R_tight)
    L_tight //= g_tr
    R_tight //= g_tr
    c_C2_tight_new = exact_nth_root_floor(L_tight * N_MIN_NEW, R_tight, 7)
    c_C2_tight_old = exact_nth_root_floor(L_tight * N_MIN_OLD, R_tight, 7)
    print(f"    [BONUS tightening C2(2d-iii) e_t≥2 with 15p<16q^2 (q≥17)]: R/L ≈ {R_tight/L_tight:.4f},")
    print(f"      => C_max(19.5e12) = {c_C2_tight_old}, C_max(10^17) = {c_C2_tight_new} (no longer bottleneck if >5!)")

    # BONUS: What about Branch H v_r >= 3 if we tighten 2*p < 3*q^2 (note q >= 13 or q=3=>p=13)?
    # Even using ONLY p <= q^2+q+1 and q >= 5 (since q=3 => p=13 => p^4 < n):
    #   4*(q^2+q+1) < 5*q^2 for q >= 5 (25 - 20 - 4 = 1 > 0!).
    #   Then 4*p < 5*q^2 and 2*q < 3*r^(2f) => 16*p < 45*r^(4f) <= 45*(r^(f-1))^6
    #   => 16*rad^6 < 45*p^2*n^3 => 16^3*rad^18 < 45^3*(3*n)^2*n^9 = 45^3*9*n^11
    #   => (45^3*9 / 16^3)^4 * C^9 <= N_MIN
    assert 5 * 5 - 4 * 5 - 4 == 1 > 0
    L_Ht = (16 ** 3) ** 4
    R_Ht = (45 ** 3 * 9) ** 4
    c_Ht_old = exact_nth_root_floor(L_Ht * N_MIN_OLD, R_Ht, 9)
    c_Ht_new = exact_nth_root_floor(L_Ht * N_MIN_NEW, R_Ht, 9)
    print(f"    [BONUS tightening H(v_r≥3) with 4p<5q^2 (q≥5)]: (45^3*9/16^3)^4 ≈ {R_Ht/L_Ht:.4f},")
    print(f"      => C_max(19.5e12) = {c_Ht_old}, C_max(10^17) = {c_Ht_new}")
    print("  [Structural note on < 5/8]: Branches H2a (v_r=2), C2 (2b/2c/2d-i/2d-ii/2d-iii e_t=1), and C1 (a/c-j1/e)")
    print("    ALL have asymptotic exponent EXACTLY 5/8 (from p < O(n^(1/4)) + rad^2 <= p*n/225, or p^2*rad^4 < 3*n^3).")
    print("    Thus 5/8 is a strict structural barrier for this method; going < 5/8 requires breaking p < n^(1/4) or 225*rad^2 <= p*n.")

    # -------------------------------------------------------------------------
    # 1D. Even perfect numbers n = 2^(k-1) * (2^k - 1)
    # -------------------------------------------------------------------------
    print("\n--- 1D. Nombres parfaits pairs n = 2^(k-1) * (2^k - 1) (k ∈ {2,3,5,7,13,17,19,31}) ---")
    mersenne_ks = [2, 3, 5, 7, 13, 17, 19, 31]
    for k in mersenne_ks:
        M = (1 << k) - 1
        assert isprime(M), f"2^{k}-1 is not prime!"
        n = (1 << (k - 1)) * M
        rad_n = 2 * M
        rad8 = rad_n ** 8
        n5 = n ** 5
        pass_c1 = rad8 < n5
        pass_c2 = 2 * rad8 < n5
        pass_c3 = 3 * rad8 < n5
        pass_256 = rad8 < (2 ** 8) * n5
        assert pass_256, f"FAILED rad(n)^8 < 2^8 * n^5 at k={k}!"
        if k >= 7:
            assert pass_c1, f"FAILED rad(n)^8 < n^5 at k={k}!"
        else:
            assert not pass_c1, f"UNEXPECTED rad(n)^8 < n^5 at k={k}!"
        ratio_f = Fraction(n5, rad8)
        ratio_str = f"{float(ratio_f):.6f}" if k <= 13 else f"~2^{n5.bit_length() - rad8.bit_length()}"
        print(
            f"  k={k:2d} (n={'%d' % n if k<=7 else f'2^{k-1}*(2^{k}-1)'}): "
            f"rad^8<n^5: {str(pass_c1):5s} | 2*rad^8<n^5: {str(pass_c2):5s} | "
            f"3*rad^8<n^5: {str(pass_c3):5s} | rad^8<2^8*n^5: {str(pass_256):5s} | n^5/rad^8 = {ratio_str}"
        )
    # Also verify algebraic general proof for all k >= 7: 8 + 3k <= 5(k-1) <=> 13 <= 2k <=> k >= 7
    for k in range(2, 100):
        assert (8 + 3 * k <= 5 * (k - 1)) == (k >= 7)
    print("  Exact threshold for even perfect rad(n)^8 < n^5: k ≥ 7 (n ≥ 8128); k=2,3,5 FAIL.")
    print("  Exact bound rad(n)^8 < 2^8 * n^5 holds for ALL even perfect numbers k ≥ 2 (including n=6, 28, 496).")
    print(f"  Note: for n=8128 (k=7), exact ratio = {Fraction(8128**5, 254**8)} ≈ {float(Fraction(8128**5, 254**8)):.6f} -> C=2 passes, C=3 FAILS!")

    # -------------------------------------------------------------------------
    # 1E. Anti-spoof filter descartesSpoof
    # -------------------------------------------------------------------------
    print("\n--- 1E. Filtre anti-spoof : descartesSpoof ---")
    a = 3003
    b = 22021
    N_sp = a * a * b
    F_sp = a * b
    fac_N = factorint(N_sp)
    R_sp = radical_from_factors(fac_N)
    assert N_sp == 198585576189
    assert F_sp == 66129063
    assert R_sp == 3480477
    assert fac_N == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    assert F_sp ** 8 > N_sp ** 5
    assert F_sp ** 8 > (2 ** 8) * (N_sp ** 5)
    assert R_sp ** 8 < N_sp ** 5
    c_sp_true_max = (N_sp ** 5 - 1) // (R_sp ** 8)
    assert c_sp_true_max * (R_sp ** 8) < N_sp ** 5 <= (c_sp_true_max + 1) * (R_sp ** 8)
    ratio_F_N = Fraction(F_sp ** 8, N_sp ** 5)
    ratio_F_256N = Fraction(F_sp ** 8, (2 ** 8) * (N_sp ** 5))
    ratio_N_R = Fraction(N_sp ** 5, R_sp ** 8)
    # Check O(1) certificate 2^8 < 7^3 (for hviol_core 8 5 1 256)
    assert 2 ** 8 == 256 < 343 == 7 ** 3
    print(f"  N = {N_sp} = {fac_N}")
    print(f"  formal_rad F = {F_sp}, true_rad R = {R_sp}")
    print(f"  F^8 > N^5       : TRUE, exact ratio F^8 / N^5 = {ratio_F_N} ≈ {float(ratio_F_N):.4f}")
    print(f"  F^8 > 2^8 * N^5 : TRUE, exact ratio F^8 / (2^8*N^5) = {float(ratio_F_256N):.4f} (O(1) cert: 2^8 = 256 < 343 = 7^3!)")
    print(f"  R^8 < N^5       : TRUE, exact ratio N^5 / R^8 = {ratio_N_R} ≈ {float(ratio_N_R):.6f}")
    print(f"  Max C with C * true_rad^8 < N^5: C = {c_sp_true_max} (so C=3, 5, 648 all pass on true_rad, while 16875 fails!)")
    print(f"  [Batterie 1 completed in {time.perf_counter() - t0:.3f}s]")


# =============================================================================
# BATTERIE 2 — Verrou B α = 5 (ResLockBAlpha5V5) : p ≤ 100 000 & JointRadicalBound
# =============================================================================

def analyze_prime_alpha5(p: int) -> dict:
    assert p % 4 == 1 and isprime(p)
    half_p1 = (p + 1) // 2
    f1 = p * p - p + 1
    f2 = p * p + p + 1
    pm1 = p - 1

    fac0 = factorint(half_p1)
    fac1 = factorint(f1)
    fac2 = factorint(f2)
    fac_pm1 = factorint(pm1)

    s0, y0 = squarefree_and_sqrt_from_factors(fac0)
    s1, z1 = squarefree_and_sqrt_from_factors(fac1)
    s2, z2 = squarefree_and_sqrt_from_factors(fac2)

    assert half_p1 == s0 * y0 * y0
    assert f1 == s1 * z1 * z1
    assert f2 == s2 * z2 * z2

    g = math.gcd(s0, s1)
    assert 3 % g == 0, f"gcd(s0,s1) does not divide 3 at p={p}: g={g}"
    sB = (s0 * s1) // (g * g)
    assert sB * g * g == s0 * s1
    y = g * y0 * z1
    assert p ** 3 + 1 == 2 * sB * y * y
    assert math.gcd(s2, sB) == 1

    s = s2 * sB
    v = z2 * y
    sigma_p5 = (p + 1) * f1 * f2
    assert sigma_p5 == (p ** 6 - 1) // (p - 1)
    assert sigma_p5 == 2 * s * v * v

    # Verify mod 3 structure
    if p % 3 == 1:
        assert s % 3 == 0 and v % 3 != 0 and sB == s0 * s1 and g == 1
    elif p % 3 == 2:
        assert v % 3 == 0

    # Verify Eisenstein norm criterion (no prime q ≡ 2 mod 3 divides s1 or s2)
    for q in fac1:
        assert q == 3 or q % 3 == 1, f"Eisenstein failure in f1 at p={p}, q={q}"
    for q in fac2:
        assert q == 3 or q % 3 == 1, f"Eisenstein failure in f2 at p={p}, q={q}"

    # Verify PadicDualLTECriteria (k = 3, sA = s2, sB = sB, x = z2, y = y)
    # Part 1: odd primes ell | p - 1
    for ell in fac_pm1:
        if ell > 2:
            assert sB % ell != 0 and y % ell != 0, f"LTE part 1a fail at p={p}, ell={ell}"
            v_k = 1 if ell == 3 else 0
            assert (s2 % ell == 0) == (v_k % 2 == 1), f"LTE part 1b fail at p={p}, ell={ell}"
            if ell != 3:
                assert s2 % ell != 0 and z2 % ell != 0, f"LTE part 1c fail at p={p}, ell={ell}"

    # Part 2: odd primes ell | p + 1 (same as ell | (p+1)/2 since (p+1)/2 is odd!)
    for ell, e_ell in fac0.items():
        assert ell > 2
        assert s2 % ell != 0 and z2 % ell != 0, f"LTE part 2a fail at p={p}, ell={ell}"
        v_p1 = e_ell  # since ell is odd, v_ell(p+1) = v_ell((p+1)/2)
        v_k = 1 if ell == 3 else 0
        assert (sB % ell == 0) == ((v_p1 + v_k) % 2 == 1), f"LTE part 2b fail at p={p}, ell={ell}"

    # Exact radicals
    # sigma(p^5) = 2 * ((p+1)/2) * (p^2-p+1) * (p^2+p+1)
    primes_sigma = {2} | set(fac0) | set(fac1) | set(fac2)
    rad_sigma = 1
    for q in primes_sigma:
        rad_sigma *= q

    primes_f1_p = {p} | set(fac1)
    rad_p_f1 = 1
    for q in primes_f1_p:
        rad_p_f1 *= q

    primes_f2_p = {p} | set(fac2)
    rad_p_f2 = 1
    for q in primes_f2_p:
        rad_p_f2 *= q

    primes_f12_p = {p} | set(fac1) | set(fac2)
    rad_p_f12 = 1
    for q in primes_f12_p:
        rad_p_f12 *= q

    primes_p6m1 = {p} | set(fac_pm1) | primes_sigma
    rad_p_p6m1 = 1
    for q in primes_p6m1:
        rad_p_p6m1 *= q

    primes_p3m1 = {p} | set(fac_pm1) | set(fac2)
    rad_T0 = 1
    for q in primes_p3m1:
        rad_T0 *= q

    primes_p3p1 = {2, p} | set(fac0) | set(fac1)
    rad_T1 = 1
    for q in primes_p3p1:
        rad_T1 *= q

    lp = math.log(p)
    return {
        "p": p,
        "s0": s0, "y0": y0,
        "s1": s1, "z1": z1,
        "s2": s2, "z2": z2,
        "g": g, "sB": sB, "y": y,
        "s": s, "v": v,
        "s1s2": s1 * s2, "s0s2": s0 * s2, "s0s1": s0 * s1,
        "min_si": min(s0, s1, s2),
        "rad_sigma": rad_sigma,
        "rad_p_f1": rad_p_f1,
        "rad_p_f2": rad_p_f2,
        "rad_p_f12": rad_p_f12,
        "rad_p_p6m1": rad_p_p6m1,
        "rad_T0": rad_T0,
        "rad_T1": rad_T1,
        "log_s": math.log(s) / lp,
        "log_s0": math.log(s0) / lp,
        "log_s1": math.log(s1) / lp,
        "log_s2": math.log(s2) / lp,
        "log_sB": math.log(sB) / lp,
        "log_s1s2": math.log(s1 * s2) / lp,
        "log_s0s2": math.log(s0 * s2) / lp,
        "log_s0s1": math.log(s0 * s1) / lp,
        "log_min_si": math.log(min(s0, s1, s2)) / lp,
        "log_rad_sigma": math.log(rad_sigma) / lp,
        "log_rad_p_f1": math.log(rad_p_f1) / lp,
        "log_rad_p_f2": math.log(rad_p_f2) / lp,
        "log_rad_p_f12": math.log(rad_p_f12) / lp,
        "log_rad_p_p6m1": math.log(rad_p_p6m1) / lp,
        "q_abc6": 6.0 / (math.log(rad_p_p6m1) / lp),
        "q_abc3p": 3.0 / (math.log(rad_T0) / lp),
        "q_abc3m": math.log(p ** 3 + 1) / math.log(rad_T1),
    }


def fmt_row(d: dict) -> str:
    return (
        f"p={d['p']:5d} (mod3={d['p']%3}): s0={d['s0']}*{d['y0']}^2, "
        f"s1={d['s1']}*{d['z1']}^2, s2={d['s2']}*{d['z2']}^2, g={d['g']}, "
        f"sB={d['sB']}, s={d['s']} (log_p s={d['log_s']:.4f})"
    )


def run_battery_2() -> None:
    t0 = time.perf_counter()
    print("\n" + "=" * 88)
    print("BATTERIE 2 — VERROU B α = 5 (ResLockBAlpha5V5) : p ≡ 1 [MOD 4], 13 ≤ p ≤ 100 000")
    print("=" * 88)

    # Check p = 5 separately as boundary reference
    d5 = analyze_prime_alpha5(5)
    print(f"\n[Boundary reference p=5 (excluded by 13 ≤ p)]: {fmt_row(d5)}")
    print(f"  Note at p=5: s={d5['s']} (== 217, tight!), s1*s2={d5['s1s2']} (== 651 >= 219); p=5 is excluded in ResLockBAlpha5V5 by 13 ≤ p (Sylvester/Roberts).")

    primes_1mod4 = [p for p in primerange(13, 100001) if p % 4 == 1]
    rows: List[dict] = []
    for p in primes_1mod4:
        rows.append(analyze_prime_alpha5(p))
    by_p = {d["p"]: d for d in rows}
    N_p = len(rows)

    print(f"\nScanned {N_p} primes p ≡ 1 [MOD 4], 13 ≤ p ≤ 100 000 in {time.perf_counter() - t0:.3f}s.")
    print("  ALL universal invariants VERIFIED with 0 failures:")
    print("    - Exact 3-factorization & squarefreeness of s0, s1, s2, sB, s")
    print("    - gcd(s0, s1) | 3, sB * gcd(s0, s1)^2 = s0 * s1, gcd(s2, sB) = 1")
    print("    - p % 3 = 1 => 3 | s, 3 ∤ v, sB = s0 * s1; p % 3 = 2 => 3 | v")
    print("    - PadicDualLTECriteria (all odd ell | p-1 and all odd ell | p+1)")
    print("    - Eisenstein norm criterion (all prime factors of s1, s2 are 3 or ≡ 1 mod 3)")

    # Check ResLockBAlpha5V5 lower bounds 217 <= s and 219 <= s1*s2
    viol_217 = [d for d in rows if d["s"] < 217]
    viol_219 = [d for d in rows if d["s1s2"] < 219]
    print(f"  Check 217 ≤ s      : {len(viol_217)} violations (min s = {min(d['s'] for d in rows)} at p={min(rows, key=lambda d: d['s'])['p']})")
    print(f"  Check 219 ≤ s1*s2  : {len(viol_219)} violations (min s1*s2 = {min(d['s1s2'] for d in rows)} at p={min(rows, key=lambda d: d['s1s2'])['p']})")

    # -------------------------------------------------------------------------
    # 2A. Global minima & top-5 smallest values for s0, s1, s2, sB, s1*s2, s0*s2, s0*s1, s
    # -------------------------------------------------------------------------
    print("\n--- 2A. Minima exacts (top 5) des facteurs s0, s1, s2, sB, produits de paires, s ---")
    for key, label in [
        ("s0", "s0"), ("s1", "s1"), ("s2", "s2"), ("sB", "sB"),
        ("s1s2", "s1*s2"), ("s0s2", "s0*s2"), ("s0s1", "s0*s1"), ("s", "s"),
    ]:
        top = sorted(rows, key=lambda d: (d[key], d["p"]))[:5]
        print(f"  Min {label:5s}: " + ", ".join(f"{d[key]} (p={d['p']})" for d in top))

    # -------------------------------------------------------------------------
    # 2B. Minima of normalized log ratios log(X)/log(p) + density of s <= p^a
    # -------------------------------------------------------------------------
    print("\n--- 2B. Minima de log(X)/log(p) & densité de s / p^a ---")
    for key, label in [
        ("log_s", "log(s)/log(p)"),
        ("log_s0", "log(s0)/log(p)"),
        ("log_s1", "log(s1)/log(p)"),
        ("log_s2", "log(s2)/log(p)"),
        ("log_sB", "log(sB)/log(p)"),
        ("log_s1s2", "log(s1*s2)/log(p)"),
        ("log_s0s2", "log(s0*s2)/log(p)"),
        ("log_s0s1", "log(s0*s1)/log(p)"),
        ("log_min_si", "log(min(s0,s1,s2))/log(p)"),
    ]:
        top = sorted(rows, key=lambda d: (d[key], d["p"]))[:5]
        print(f"  Min {label:<26s}: " + ", ".join(f"{d[key]:.4f} (p={d['p']})" for d in top))

    # Exact integer threshold counts for s^b <= p^(5a) <=> log_p(s) <= 5a/b
    print("\n  Exact counts of primes with s <= p^(num/den) (exact integer comparison s^den <= p^num):")
    for num, den, desc in [
        (5, 2, "s <= p^(2.5)"),
        (3, 1, "s <= p^3      [EffectiveABC cutoff 5a<3b at α=5!]"),
        (7, 2, "s <= p^(3.5)"),
        (4, 1, "s <= p^4"),
        (9, 2, "s <= p^(4.5)"),
    ]:
        hits = [d for d in rows if (d["s"] ** den) <= (d["p"] ** num)]
        pct = 100.0 * len(hits) / N_p
        sample = ", ".join(f"p={d['p']}({d['log_s']:.3f})" for d in sorted(hits, key=lambda d: d["log_s"])[:6])
        print(f"    {desc:<52s}: {len(hits):4d} / {N_p} ({pct:5.2f}%)  [{sample}]")

    cnt_v1 = sum(1 for d in rows if d["v"] == 1)
    cnt_y0_gt1 = sum(1 for d in rows if d["y0"] > 1)
    cnt_z1_gt1 = sum(1 for d in rows if d["z1"] > 1)
    cnt_z2_gt1 = sum(1 for d in rows if d["z2"] > 1)
    cnt_g3 = sum(1 for d in rows if d["g"] == 3)
    print(f"  Square-factor statistics: v=1 (fully sqfree): {cnt_v1}/{N_p} ({100*cnt_v1/N_p:.2f}%), "
          f"y0>1: {cnt_y0_gt1}, z1>1: {cnt_z1_gt1}, z2>1: {cnt_z2_gt1}, g=3: {cnt_g3}")

    # Check primes with BOTH z1 > 1 and z2 > 1, or y0 > 1 and (z1>1 or z2>1)
    both_z1_z2 = [d for d in rows if d["z1"] > 1 and d["z2"] > 1]
    all_three_sq = [d for d in rows if d["y0"] > 1 and d["z1"] > 1 and d["z2"] > 1]
    print(f"  Primes with z1>1 ∧ z2>1: {len(both_z1_z2)} (min log_p(s1*s2) among them: "
          + ", ".join(f"p={d['p']}({d['log_s1s2']:.4f})" for d in sorted(both_z1_z2, key=lambda x: x["log_s1s2"])[:5]) + ")")
    print(f"  Primes with y0>1 ∧ z1>1 ∧ z2>1: {len(all_three_sq)} -> {[d['p'] for d in all_three_sq[:10]]}")

    # Check ABC pairwise thresholds on s1*s2 and s0*s2:
    # From LockBAlphaFiveAndPadicTight:
    #   s1*s2 >~ p^(38/25) = p^1.52 (asymptotic p^2)
    #   s0*s2 >~ p^(13/25) = p^0.52 (asymptotic p^1)
    #   sB    >~ p^(1/1)   (asymptotic p^1)
    low_s1s2 = [d for d in rows if d["s1s2"] ** 25 <= d["p"] ** 38]
    low_s1s2_2 = [d for d in rows if d["s1s2"] <= d["p"] ** 2]
    low_s0s2_1 = [d for d in rows if d["s0s2"] <= d["p"]]
    low_sB_1 = [d for d in rows if d["sB"] <= d["p"]]
    print(f"  Exact ABC pairwise cuts: s1*s2 <= p^(38/25): {len(low_s1s2)} hits; "
          f"s1*s2 <= p^2: {len(low_s1s2_2)} hits ({[d['p'] for d in low_s1s2_2]}); "
          f"s0*s2 <= p: {len(low_s0s2_1)} hits ({[d['p'] for d in low_s0s2_1]}); "
          f"sB <= p: {len(low_sB_1)} hits ({[d['p'] for d in low_sB_1]})")

    # -------------------------------------------------------------------------
    # 2C. Specific Pell / small-factor families (s2=3, s1=3, s0=1)
    # -------------------------------------------------------------------------
    print("\n--- 2C. Candidats Pell & petits facteurs (s2 ≤ 50, s1 ≤ 50, s0 = 1) ---")
    s2_eq3 = [d for d in rows if d["s2"] == 3]
    s2_le50 = sorted([d for d in rows if d["s2"] <= 50], key=lambda d: (d["s2"], d["p"]))
    s1_eq3 = [d for d in rows if d["s1"] == 3]
    s1_le50 = sorted([d for d in rows if d["s1"] <= 50], key=lambda d: (d["s1"], d["p"]))
    s0_eq1 = [d for d in rows if d["s0"] == 1]

    print(f"  s2 = 3 (Pell p^2+p+1 = 3*z2^2): {len(s2_eq3)} hit(s) <= 100000 -> {[d['p'] for d in s2_eq3]}")
    print(f"  s2 ≤ 50 ({len(s2_le50)} hits): " + ", ".join(f"p={d['p']}(s2={d['s2']},z2={d['z2']})" for d in s2_le50))
    print(f"  s1 = 3 (Pell p^2-p+1 = 3*z1^2): {len(s1_eq3)} hit(s) <= 100000 -> {[d['p'] for d in s1_eq3]}")
    print(f"  s1 ≤ 50 ({len(s1_le50)} hits): " + ", ".join(f"p={d['p']}(s1={d['s1']},z1={d['z1']})" for d in s1_le50))
    print(f"  s0 = 1 ((p+1)/2 = y0^2, i.e. p = 2*y0^2 - 1): {len(s0_eq1)} hits <= 100000")
    print("    First 15: " + ", ".join(f"p={d['p']}(y0={d['y0']})" for d in s0_eq1[:15]))
    print(f"    Check p=257 specifically: (257+1)/2 = 129 = 3*43 => s0={by_p[257]['s0']}, y0={by_p[257]['y0']} (NOT s0=1!)")

    # Explicit Eisenstein representations on key witnesses
    print("\n  Explicit Eisenstein norm forms s = u^2 + u*v + v^2 on key witnesses:")
    for pw in [13, 17, 37, 97, 241, 313]:
        dw = by_p[pw]
        r1 = eisenstein_rep(dw["s1"])
        r2 = eisenstein_rep(dw["s2"])
        print(f"    p={pw:3d}: s1={dw['s1']} = {r1[0]}^2+{r1[0]}*{r1[1]}+{r1[1]}^2, "
              f"s2={dw['s2']} = {r2[0]}^2+{r2[0]}*{r2[1]}+{r2[1]}^2")

    # -------------------------------------------------------------------------
    # 2D. Exact radical ratios & JointRadicalBound diagnostics
    # -------------------------------------------------------------------------
    print("\n--- 2D. Rapports radicaux exacts & diagnostic JointRadicalBound ---")
    for key, label in [
        ("log_rad_sigma", "log(rad(σ(p^5)))/log(p)"),
        ("log_rad_p_f1", "log(rad(p*(p^2-p+1)))/log(p)"),
        ("log_rad_p_f2", "log(rad(p*(p^2+p+1)))/log(p)"),
        ("log_rad_p_f12", "log(rad(p*(p^2-p+1)*(p^2+p+1)))/log(p)"),
        ("log_rad_p_p6m1", "log(rad(p*(p^6-1)))/log(p)"),
    ]:
        top = sorted(rows, key=lambda d: (d[key], d["p"]))[:5]
        print(f"  Min {label:<38s}: " + ", ".join(f"{d[key]:.4f} (p={d['p']})" for d in top))

    # Detailed table on extremal witnesses
    witness_ps = sorted({
        13, 17, 37, 97, 241, 257, 293, 313, 521, 653, 14197,
        min(rows, key=lambda d: d["log_s"])["p"],
        min(rows, key=lambda d: d["log_s1"])["p"],
        min(rows, key=lambda d: d["log_s2"])["p"],
        min(rows, key=lambda d: d["log_sB"])["p"],
        min(rows, key=lambda d: d["log_s1s2"])["p"],
        min(rows, key=lambda d: d["log_s0s2"])["p"],
        min(rows, key=lambda d: d["log_rad_sigma"])["p"],
        min(rows, key=lambda d: d["log_rad_p_f1"])["p"],
        min(rows, key=lambda d: d["log_rad_p_f2"])["p"],
        min(rows, key=lambda d: d["log_rad_p_f12"])["p"],
        min(rows, key=lambda d: d["log_rad_p_p6m1"])["p"],
    })
    print("\n  Tableau détaillé sur les témoins extrêmes:")
    print(f"  {'p':>5} | {'s0(y0)':>11} | {'s1(z1)':>14} | {'s2(z2)':>14} | {'lg s':>6} | {'lg r_σ':>6} | {'lg r_-':>6} | {'lg r_+':>6} | {'lg r_±':>6} | {'lg r_6':>6} | {'q6':>5} | {'q3+':>5} | {'q3-':>5}")
    print("  " + "-" * 128)
    for pw in witness_ps:
        d = by_p[pw]
        print(
            f"  {pw:5d} | {d['s0']:5d}({d['y0']:3d}) | {d['s1']:8d}({d['z1']:3d}) | "
            f"{d['s2']:8d}({d['z2']:3d}) | {d['log_s']:6.3f} | {d['log_rad_sigma']:6.3f} | "
            f"{d['log_rad_p_f1']:6.3f} | {d['log_rad_p_f2']:6.3f} | {d['log_rad_p_f12']:6.3f} | "
            f"{d['log_rad_p_p6m1']:6.3f} | {d['q_abc6']:5.3f} | {d['q_abc3p']:5.3f} | {d['q_abc3m']:5.3f}"
        )

    max_q6 = max(rows, key=lambda d: d["q_abc6"])
    max_q3p = max(rows, key=lambda d: d["q_abc3p"])
    max_q3m = max(rows, key=lambda d: d["q_abc3m"])
    cnt_q6_gt1 = sum(1 for d in rows if d["rad_p_p6m1"] < d["p"] ** 6)
    cnt_q3p_gt1 = sum(1 for d in rows if d["rad_T0"] < d["p"] ** 3)
    cnt_q3m_gt1 = sum(1 for d in rows if d["rad_T1"] < d["p"] ** 3 + 1)
    print(f"\n  Single-eq ABC 1+(p-1)σ(p^5)=p^6  : rad < c for {cnt_q6_gt1:3d}/{N_p} primes; max q6  = {max_q6['q_abc6']:.4f} at p={max_q6['p']}")
    print(f"  Single-eq ABC 1+(p-1)(p^2+p+1)=p^3: rad < c for {cnt_q3p_gt1:3d}/{N_p} primes; max q3+ = {max_q3p['q_abc3p']:.4f} at p={max_q3p['p']}")
    print(f"  Single-eq ABC 1+p^3=2*sB*y^2     : rad < c for {cnt_q3m_gt1:3d}/{N_p} primes; max q3- = {max_q3m['q_abc3m']:.4f} at p={max_q3m['p']}")

    # -------------------------------------------------------------------------
    # 2E. Exact symbolic proof of JointRadicalBound curve obstruction for p-only systems
    # -------------------------------------------------------------------------
    print("\n--- 2E. Analyse exacte (SymPy) : obstruction de courbe 1D pour JointRadicalBound en p seul ---")
    P_sym = sp.Symbol("p")
    X0, X1, X2, X3 = sp.symbols("X0 X1 X2 X3")
    # Candidate pure-p primitive ABC triplets:
    # T0: 1 + (p-1)*(p^2+p+1) = p^3           -> x0 = 1 / p^3
    # T1: 1 + p^3 = (p+1)*(p^2-p+1)           -> x1 = 1 / (p^3 + 1)
    # T2: 1 + p*(p-1) = p^2 - p + 1           -> x2 = 1 / (p^2 - p + 1)
    # T3: 2*p + (p^2-p+1) = p^2 + p + 1       -> x3 = 2*p / (p^2 + p + 1)
    # T4: 1 + (p-1)*sigma(p^5) = p^6          -> x4 = 1 / p^6
    x0 = 1 / P_sym ** 3
    x1 = 1 / (P_sym ** 3 + 1)
    x2 = 1 / (P_sym ** 2 - P_sym + 1)
    x3 = 2 * P_sym / (P_sym ** 2 + P_sym + 1)
    x4 = 1 / P_sym ** 6

    # Explicit nonzero polynomials vanishing identically for ALL p!
    Poly_01 = X1 * (1 + X0) - X0
    Poly_04 = X0 ** 2 - X1  # with X1 = x4
    # Relation between x0 = 1/p^3 and x2 = 1/(p^2-p+1):
    # Compute resultant in p of (x0*p^3 - 1) and (x2*(p^2-p+1) - 1)
    Poly_02 = sp.resultant(X0 * P_sym ** 3 - 1, X1 * (P_sym ** 2 - P_sym + 1) - 1, P_sym)
    Poly_23 = sp.resultant(X0 * (P_sym ** 2 - P_sym + 1) - 1, X1 * (P_sym ** 2 + P_sym + 1) - 2 * P_sym, P_sym)

    assert sp.simplify(Poly_01.subs({X0: x0, X1: x1})) == 0 and Poly_01 != 0
    assert sp.simplify(Poly_04.subs({X0: x0, X1: x4})) == 0 and Poly_04 != 0
    assert sp.simplify(Poly_02.subs({X0: x0, X1: x2})) == 0 and Poly_02 != 0
    assert sp.simplify(Poly_23.subs({X0: x2, X1: x3})) == 0 and Poly_23 != 0

    print("  [RÉFUTÉ pour tout système purement en p sans variable indépendante]")
    print(f"    (T0, T1) = (1/p^3, 1/(p^3+1))           annule P(X0,X1) = {Poly_01} ≡ 0 ∀ p!")
    print(f"    (T0, T4) = (1/p^3, 1/p^6)               annule P(X0,X1) = {Poly_04} ≡ 0 ∀ p!")
    print(f"    (T0, T2) = (1/p^3, 1/(p^2-p+1))         annule P(X0,X1) = {sp.factor(Poly_02)} ≡ 0 ∀ p!")
    print(f"    (T2, T3) = (1/(p^2-p+1), 2p/(p^2+p+1))  annule P(X0,X1) = {sp.factor(Poly_23)} ≡ 0 ∀ p!")
    print("    CONSÉQUENCE : Toute application de JointRadicalBoundStmt à k ≥ 2 équations en la seule")
    print("    variable p a ses ratios (a_i/c_i) sur une courbe algébrique de dim 1, donc l'oracle P ≠ 0")
    print("    peut légalement renvoyer un polynôme contenant toute la courbe (conclusion VACUEUSE)!")
    print("    En revanche, coupler {p} avec k ≥ 1 composantes de d (Percée 3A) ou avec une variable")
    print("    arithmétique indépendante de p (ex. q | s ou u, v d'Eisenstein non fonction rationnelle de p)")
    print("    évite cette dépendance identique (reste à borner la trace sur Poly = 0).")

    # Also check: WHAT IF one couples 1 + (p-1)*sigma(p^5) = p^6 with an Eisenstein eq A^2 + 3*B^2 = 4*s_i
    # or with a Pell-like equation? Wait: check the numerical exponent balance of the 2-eq system (T0, T1)
    # EVEN IGNORING the curve obstruction: c0*c1 = p^3*(p^3+1) ~ p^6 vs rad(2*p*(p-1)*sigma(p^5)) = rad(p*(p^6-1))!
    # Wait: rad(p*(p^6-1)) is IDENTICAL to the single equation T4: 1 + (p-1)*sigma(p^5) = p^6!
    print("\n  Comparaison bilan exposants (T0, T1) vs T4 seul:")
    print("    c(T0)*c(T1) = p^3*(p^3+1) ~ p^6, rad(T0,T1) = rad(p*(p^6-1)) = rad(T4), c(T4) = p^6!")
    print("    => Même sans obstruction de courbe, (T0, T1) n'apporte AUCUN gain sur T4 = 1+(p-1)σ(p^5)=p^6!")
    print("    Même avec T2 (c=p^2-p+1) + T3 (c=p^2+p+1) + T5 (c=p+1), prod(c) ~ p^11 vs rad ~ p^6, MAIS")
    print("    tous ces k-uplets vivent sur une courbe rationnelle de dim 1 (donc P = 0 les avale tous)!")

    # Check if Eisenstein norm eq 4*s1 = A1^2 + 3*B1^2 (or s1 = u1^2 + u1*v1 + v1^2) coupled with T4
    # has an independent ratio A1^2 / (4*s1) NOT a rational function of p!
    # Check exponent balance of (T4, Eisenstein on s1):
    #   T4: 1 + (p-1)*sigma(p^5) = p^6       (c0 = p^6,   rad divides p*(p-1)*s*v)
    #   E1: A1^2 + 3*B1^2 = 4*s1             (c1 = 4*s1,  rad divides 6*A1*B1*s1) -> adds A1*B1 ~ s1!
    #   WAIT: c1 ~ s1, new primes in rad(A1*B1) ~ s1 => NET GAIN = 0!
    print("\n  Check bilan exposants (T4 + équation normique d'Eisenstein A1^2 + 3*B1^2 = 4*s1):")
    print("    c1 = 4*s1 ~ s1, mais rad(A1*B1) peut atteindre ~ s1 => bilan net Δ = 0 (aucun gain ABC)!")

    print(f"\n  [Batterie 2 completed in {time.perf_counter() - t0:.3f}s]")


if __name__ == "__main__":
    t_start = time.perf_counter()
    run_battery_1()
    run_battery_2()
    print(f"\nTOTAL EXECUTION TIME: {time.perf_counter() - t_start:.3f}s")
