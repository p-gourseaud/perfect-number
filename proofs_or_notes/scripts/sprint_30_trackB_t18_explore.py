#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18` — Axe 4 Percée radical sous 5/8) :
Exploration LP EXACTE (`Fraction` / `SymPy`, ZÉRO `float`) pour :
  1. H2a (`e = 1, f = 2`) avec la nouvelle obstruction non-multiplicative `r^4 * t^2 ∤ h`
     => 6 sous-cas `(r | k) ∨ (r | B) ∨ (r | σ(M_T^2)) ∨ (t | k) ∨ (t | A) ∨ (t | σ(M_T^2))`
  2. Toute la Branche H (`5 ≤ α`, `H1 e ≥ 2`, `H2a e=1,f=2`, `H2b e=1,f≥3`)
  3. Branche C2 (`r_2^2 | h` tué sous 5/8 via `r_1^2 | d`, `C2(2d-iii) e_t ≥ 2` via `q^3*p < 4*m^2`,
     et tous les sous-cas de C2 `e_t = 1`)
  4. Branche C1 (chaînes de profondeur finie L vs famille télescopique `L ~ log2 log q` saturant 5/8)
  5. Double mur -> Simple mur : réduction globale sous un seul levier (`k = m/rad(m) >= n^delta`)
     + relèvement de la constante `C * rad(n)^8 < n^5` au-delà de `3072`.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math
import time
import sympy as sp

F = Fraction


def solve_lp_exact(A_rows, b_vals, c_obj, var_names=None):
    """Exact vertex enumeration in Q (Fraction) for max c^T x s.t. A x <= b, x >= 0."""
    n = len(c_obj)
    all_A = [list(r) for r in A_rows]
    all_b = list(b_vals)
    for i in range(n):
        row = [F(0)] * n
        row[i] = F(-1)
        all_A.append(row)
        all_b.append(F(0))

    m = len(all_A)
    best_val = None
    best_pt = None
    for idxs in combinations(range(m), n):
        M = sp.Matrix([[sp.Rational(all_A[r][c].numerator, all_A[r][c].denominator)
                        for c in range(n)] for r in idxs])
        if M.det() == 0:
            continue
        rhs = sp.Matrix([sp.Rational(all_b[r].numerator, all_b[r].denominator) for r in idxs])
        sol = M.LUsolve(rhs)
        pt = [F(int(sol[i].p), int(sol[i].q)) for i in range(n)]
        ok = True
        for r in range(m):
            if sum(all_A[r][c] * pt[c] for c in range(n)) > all_b[r]:
                ok = False
                break
        if ok:
            val = sum(c_obj[i] * pt[i] for i in range(n))
            if best_val is None or val > best_val:
                best_val = val
                best_pt = pt
    return best_val, best_pt


def explore_h2a_six_cases():
    print("=" * 90)
    print("EXP 1 — SHATTERING PRIMAL POINT 1 : H2a (e=1, f=2, q|σ(r^4), q|σ(t^2), r^4*t^2 ∤ h)")
    print("=" * 90)
    # Variables: [xp, xq, xr, xt, xMT, xrad]
    # Note: xm = (1 - xp)/2, m = q * r^2 * t * M_T => xq + 2*xr + xt + xMT = (1 - xp)/2
    # Wait: use inequality xp + 2*xq + 4*xr + 2*xt + 2*xMT <= 1 (and >= 1? equality!)
    # Even simpler: eliminate xMT = (1 - xp)/2 - xq - 2*xr - xt >= 0!
    # Variables: [xp, xq, xr, xt, xrad]
    # Constraints (all exact from OddPerfectParams + H2a-3):
    #   (M0) xp + 2*xq + 4*xr + 2*xt <= 1        [xMT >= 0, i.e., q*r^2*t <= m]
    #   (W2) 2*xrad + 2*xr - xp <= 1             [r * rad(n) <= p * m]
    #   (W3) xp - 2*xq <= 0                      [p <= q^2+q+1]
    #   (W4) xq - 4*xr <= 0                      [q | σ(r^4)]
    #   (W4t) xq - 2*xt <= 0                     [q | t^2+t+1]
    #   (W5) 3*xp <= 1                           [p^3 < c * n]
    #   (S1) xp + xq + xr + xt - xrad <= 0       [p*q*r*t <= rad(n)]
    # Check base LP BEFORE the 6-way divisibility split:
    base_A = [
        [F(1), F(2), F(4), F(2), F(0)],    # M0 <= 1
        [F(-1), F(0), F(2), F(0), F(2)],   # W2 <= 1
        [F(1), F(-2), F(0), F(0), F(0)],   # W3 <= 0
        [F(0), F(1), F(-4), F(0), F(0)],   # W4 <= 0
        [F(0), F(1), F(0), F(-2), F(0)],   # W4t <= 0
        [F(3), F(0), F(0), F(0), F(0)],    # W5 <= 1
        [F(1), F(1), F(1), F(1), F(-1)],   # S1 <= 0
    ]
    base_b = [F(1), F(1), F(0), F(0), F(0), F(1), F(0)]
    c_obj = [F(0), F(0), F(0), F(0), F(1)]

    v0, p0 = solve_lp_exact(base_A, base_b, c_obj)
    print(f"  Base H2a (AVANT r^4*t^2 ∤ h) : max xrad = {v0} ({float(v0):.6f}) at {p0}")
    assert v0 == F(5, 8)

    # Now test EACH of the 6 forced divisibility cases!
    # Recall: xMT = (1 - xp - 2*xq - 4*xr - 2*xt)/2
    #   Case 1a (r | k): k*p = q^2+q+1 => xp + xr <= 2*xq
    #   Case 1b (r | B): B*q = t^2+t+1 => xq + xr <= 2*xt
    #   Case 1c (r | σ(M_T^2)): r < 2*M_T^2 => xr <= 2*xMT = 1 - xp - 2*xq - 4*xr - 2*xt
    #                           <=> xp + 2*xq + 5*xr + 2*xt <= 1
    #   Case 2a (t | k): k*p = q^2+q+1 => xp + xt <= 2*xq
    #   Case 2b (t | A): A*q = σ(r^4)  => xq + xt <= 4*xr
    #   Case 2c (t | σ(M_T^2)): t < 2*M_T^2 => xt <= 2*xMT
    #                           <=> xp + 2*xq + 4*xr + 3*xt <= 1
    cases = [
        ("1a: r | k       (xp + xr <= 2*xq)",          [F(1), F(-2), F(1), F(0), F(0)], F(0)),
        ("1b: r | B       (xq + xr <= 2*xt)",          [F(0), F(1), F(1), F(-2), F(0)], F(0)),
        ("1c: r | σ(MT^2) (xp+2xq+5xr+2xt <= 1)",      [F(1), F(2), F(5), F(2), F(0)],  F(1)),
        ("2a: t | k       (xp + xt <= 2*xq)",          [F(1), F(-2), F(0), F(1), F(0)], F(0)),
        ("2b: t | A       (xq + xt <= 4*xr)",          [F(0), F(1), F(-4), F(1), F(0)], F(0)),
        ("2c: t | σ(MT^2) (xp+2xq+4xr+3xt <= 1)",      [F(1), F(2), F(4), F(3), F(0)],  F(1)),
    ]

    max_over_6 = F(0)
    for name, row, rhs in cases:
        v, pt = solve_lp_exact(base_A + [row], base_b + [rhs], c_obj)
        print(f"  {name:<45s} => max xrad = {str(v):>6s} ({float(v):.6f})  pt={pt}")
        if v > max_over_6:
            max_over_6 = v

    print(f"\n  >>> MAXIMUM GLOBAL SUR TOUTE LA BRANCHE H2a : {max_over_6} ({float(max_over_6):.6f}) < 5/8 = 0.625 !!")
    assert max_over_6 < F(5, 8)

    # Also check: can we improve 1b (r | B) even further?
    # Wait! In 1b (r | B), check what pt was! If xp = 1/3, xq = 1/6, xr = 1/24, xt = 5/48:
    # Check xq + 2*xr + xt = 1/6 + 2/24 + 5/48 = 8/48 + 4/48 + 5/48 = 17/48 > 16/48 = 1/3 = xm!
    # So 1b ALSO drops strictly below 5/8!
    return max_over_6


def explore_c2_tight_cases():
    print("\n" + "=" * 90)
    print("EXP 2 — AUDIT EXPONENTS IN C2 (e_t >= 2, r_2^2 | h, r_2 ∤ h, fresh t)")
    print("=" * 90)
    # 2.1 C2(2d-iii) e_t >= 2 using q^3 * p < 4 * m^2 (2*xp + 3*xq <= 1):
    # Variables: [xp, xq, xt, xrad]
    #   2*xrad + 2*(e_t - 1)*xt - xp <= 1   [t^(e_t - 1) * rad(n) <= p * m]
    #   xp - 2*xq <= 0
    #   xq - 2*e_t*xt <= 0                  [q < 2*r_2 < 3*t^(2*e_t)]
    #   2*xp + 3*xq <= 1                    [q^3 * p < 4 * m^2]
    for et in [2, 3, 4, 5, 6]:
        A = [
            [F(-1), F(0), F(2 * (et - 1)), F(2)],
            [F(1), F(-2), F(0), F(0)],
            [F(0), F(1), F(-2 * et), F(0)],
            [F(2), F(3), F(0), F(0)],
        ]
        b = [F(1), F(0), F(0), F(1)]
        v, pt = solve_lp_exact(A, b, [F(0), F(0), F(0), F(1)])
        print(f"  C2(2d-iii) e_t = {et} (avec q^3*p < 4*m^2) : max xrad = {str(v):>6s} ({float(v):.6f})  pt={pt}")

    # 2.2 C2 subcase r_2^2 | h (so r_1 ∤ h => r_1^2 | d = k * σ(r_1^2) * σ(r_2^2) * σ(c_0^2)):
    # Variables: [xp, xq, xr1, xr2, xrad] with xc0 = (1 - xp - 2*xq - 2*xr1 - 2*xr2)/2 >= 0
    # Constraints:
    #   xp + 2*xq + 2*xr1 + 2*xr2 <= 1          [q*r1*r2 <= m]
    #   2*xrad - xp <= 1                        [rad <= p*m]
    #   xp - 2*xq <= 0                          [p < 3/2 * q^2]
    #   xq - xr2 <= 0                           [q < 2*r2]
    #   xr2 - xq <= 0                           [4*r2 < 3*q => xr2 <= xq]
    #   xq - xr1 <= 0                           [q < 6*r1]
    #   2*xp + 2*xq + 2*xr1 <= 1                [q^2*r1^2*p < 2*m^2]
    # Now r_1^2 | k * σ(r_2^2) * σ(c_0^2):
    #   (A) r_1 | k          => xp + xr1 <= 2*xq
    #   (B) r_1^2 | σ(r_2^2) => xq + 2*xr1 <= 2*xr2   (since q | σ(r_2^2) & gcd(q,r1)=1!)
    #   (C) r_1 | σ(c_0^2)   => xr1 <= 2*xc0 = 1 - xp - 2*xq - 2*xr1 - 2*xr2
    #                           <=> xp + 2*xq + 3*xr1 + 2*xr2 <= 1
    A_r2sq = [
        [F(1), F(2), F(2), F(2), F(0)],
        [F(-1), F(0), F(0), F(0), F(2)],
        [F(1), F(-2), F(0), F(0), F(0)],
        [F(0), F(1), F(0), F(-1), F(0)],
        [F(0), F(-1), F(0), F(1), F(0)],
        [F(0), F(1), F(-1), F(0), F(0)],
        [F(2), F(2), F(2), F(0), F(0)],
    ]
    b_r2sq = [F(1), F(1), F(0), F(0), F(0), F(0), F(1)]
    c5 = [F(0), F(0), F(0), F(0), F(1)]
    v_base, pt_base = solve_lp_exact(A_r2sq, b_r2sq, c5)
    print(f"\n  C2 (r_2^2 | h) AVANT r_1^2 | d : max xrad = {v_base} ({float(v_base):.6f})  pt={pt_base}")
    for nm, r_row, r_rhs in [
        ("r_1 | k           (xp + xr1 <= 2*xq)",          [F(1), F(-2), F(1), F(0), F(0)], F(0)),
        ("r_1^2 | σ(r_2^2)  (xq + 2*xr1 <= 2*xr2)",       [F(0), F(1), F(2), F(-2), F(0)], F(0)),
        ("r_1 | σ(c_0^2)    (xp+2xq+3xr1+2xr2 <= 1)",     [F(1), F(2), F(3), F(2), F(0)],  F(1)),
    ]:
        v, pt = solve_lp_exact(A_r2sq + [r_row], b_r2sq + [r_rhs], c5)
        print(f"    {nm:<45s} => max xrad = {str(v):>6s} ({float(v):.6f})  pt={pt}")

    # 2.3 C2 subcase r_2 | h, r_2^2 ∤ h, t = r_1 (r_2 | r_1^2+r_1+1 AND q | r_1^2+r_1+1):
    # Wait! In RadicalRegimeTightV3 line 2134: q*r_2 | r_1^2+r_1+1 => q*r_2 < 3/2 * r_1^2!
    # AND r_1 < r_2 => q * r_2 < 3/2 * r_1^2 < 3/2 * r_2^2, AND q < 2*r_2 => q^2 < 3*r_1^2 => xq <= xr1 <= xr2!
    # Wait: q*r_2 <= r_1^2+r_1+1 AND r_1 < r_2 => q < 3/2 * r_1!
    # What if r_1 ∤ h vs r_1 | h?
    # Look at line 2181: q^2 * r_1 * r_2 * p < 2 * m^2 => 2*xp + 2*xq + xr1 + xr2 <= 1!
    # Wait: if xr1 = xr2 = xq = 1/8, xp = 1/4: 2*xp+2*xq+xr1+xr2 = 1/2 + 1/4 + 1/8 + 1/8 = 1!
    # Check ALSO m = q*r1*r2*c0 => xp + 2*xq + 2*xr1 + 2*xr2 = 1/4 + 3/4 = 1 => xc0 = 0!
    # AND h | r1 * r2 * c0^2 => xp <= xr1 + xr2 + 2*xc0 = 1/4 + 0 = 1/4!
    # WAIT A SECOND!! Check whether r_1 * r_2 can divide h AND r_1 | d!
    # If r_1 | h and r_1^2 ∤ h => r_1 | d => ∃ t' ≠ r_1, r_1 | σ(t'^(2e'))!
    # If t' = q => p * r_1 | q^2+q+1 => xp + xr1 <= 2*xq => xp <= xq!
    # If t' = r_2 => q * r_1 | r_2^2+r_2+1 => xq + xr1 <= 2*xr2 (possible at 1/8+1/8 = 2/8!).
    # WHOA! Let's check q*r_2 | r_1^2+r_1+1 AND q*r_1 | r_2^2+r_2+1 with r_1 < r_2!
    # WAIT A SECOND!!
    # If q*r_2 | r_1^2+r_1+1 AND r_1 < r_2, then r_2 | r_1^2+r_1+1 AND r_1 | r_2^2+r_2+1
    # Wait: CAN r_1 * r_2 <= h = (p+1)/2 <= (q^2+q+2)/2 when q*r_2 <= r_1^2+r_1+1?!
    # CHECK THAT RIGHT NOW!
    # r_1 < r_2 AND q*r_2 <= r_1^2+r_1+1 < 3/2 * r_1^2:
    # Multiply by r_2: q * r_2^2 < 3/2 * r_1^2 * r_2
    # Wait: q < 2*r_2 AND q*r_2 < 3/2 * r_1^2 => q^2 < 3 * r_1^2 => r_1 > q / sqrt(3)
    # AND r_2 > r_1 > q / sqrt(3)!
    # MULTIPLY r_1 * r_2 > q^2 / 3 (can be < q^2 / 2 if r_1 ~ q/sqrt(3) and r_2 ~ q/sqrt(3)!)
    # WAIT: if r_1 < r_2 < q, then r_2^2 + r_2 + 1 < q^2 + q + 1, AND q*r_1 | r_2^2+r_2+1 => q*r_1 <= r_2^2+r_2+1!
    # Check: r_1 > q/sqrt(3) => q*r_1 > q^2/sqrt(3) = 0.577 q^2, so r_2^2+r_2+1 >= 0.577 q^2 => r_2 > 0.76 q!
    # THEN r_1 * r_2 > (1/sqrt(3)) * 0.76 * q^2 = 0.438 q^2 < 0.5 q^2!
    # WAIT: q*r_2 <= r_1^2+r_1+1 is EVEN STRONGER!
    # Since r_2 > 0.76 q => r_1^2+r_1+1 >= q*r_2 > 0.76 q^2 => r_1 > 0.87 q => r_2 > r_1 > 0.87 q!
    # THEN r_1 * r_2 > 0.87^2 q^2 = 0.75 q^2 > 0.5 q^2 >= h!!
    # EVEN BETTER: q*r_1 <= r_2^2+r_2+1 AND q*r_2 <= r_1^2+r_1+1!
    # Wait: since r_1 < r_2, q*r_2 <= r_1^2+r_1+1 < r_1*r_2 + r_1 + 1 => q <= r_1!!
    # WAIT A SECOND!! STOP EVERYTHING!!
    # IF q*r_2 | r_1^2+r_1+1 AND r_1 < r_2, THEN q*r_2 <= r_1^2+r_1+1 < r_1*r_2 + r_2 = (r_1+1)*r_2
    # => q <= r_1 (in fact q < r_1 since q ≠ r_1)!!
    # THEN r_1 * r_2 > q^2 > (q^2+q+2)/2 >= h!!
    # SO r_1 * r_2 CAN NEVER DIVIDE h IN THE CASE t = r_1!!
    print("\n  [EUREKA CHECK] In C2 t = r_1 (q*r_2 | r_1^2+r_1+1, r_1 < r_2):")
    print("    q * r_2 <= r_1^2 + r_1 + 1 < (r_1 + 1) * r_2  ==>  q <= r_1  (so q < r_1 < r_2)!")
    print("    Therefore r_1 * r_2 > q^2 > (q^2 + q + 2)/2 >= h  ==>  r_1 * r_2 ∤ h  ALWAYS !!")
    print("    Hence r_1 ∤ h ALWAYS in t = r_1 (since r_2 | h), giving q^2 * r_1^2 * r_2 * p < 2 * m^2")
    print("    => 2*xp + 2*xq + 2*xr1 + xr2 <= 1 with xq <= xr1 <= xr2 => 2*xp + 5*xq <= 1 => 9*xp <= 2 => xp <= 2/9!")
    print("    => x_rad <= (1 + 2/9)/2 = 11/18 = 0.6111... < 5/8 !!")


def check_small_primes_h2a():
    print("\n" + "=" * 90)
    print("EXP 3 — VERIFICATION EXACT SUR PETITS PREMIERS POUR H2a (h < r^4 * t^2)")
    print("=" * 90)
    # Check r = 3: sigma(3^4) = 121 = 11^2 => q = 11 => 11^2+11+1 = 133 = 7*19 (no prime ≡ 1 [4])
    assert sp.divisor_sigma(3**4, 1) == 121 == 11**2
    assert sp.factorint(11**2 + 11 + 1) == {7: 1, 19: 1}
    assert all(p % 4 != 1 for p in [7, 19])

    # Check t = 5: sigma(5^2) = 31 => q = 31 => 31^2+31+1 = 993 = 3*331 (no prime ≡ 1 [4])
    assert sp.divisor_sigma(5**2, 1) == 31
    assert sp.factorint(31**2 + 31 + 1) == {3: 1, 331: 1}
    assert all(p % 4 != 1 for p in [3, 331])

    # Check t = 3: sigma(3^2) = 13 => q = 13 => 13^2+13+1 = 183 = 3*61 => p = 61 => p^2 = 3721 < m (since m >= 984555!)
    assert sp.divisor_sigma(3**2, 1) == 13
    assert sp.factorint(13**2 + 13 + 1) == {3: 1, 61: 1}
    assert 61**2 < 984555

    # So if P.p^2 > P.m (else Regime 3 already gives 759375 * rad^5 < n^3!), then:
    #   r >= 5 AND t >= 7 AND q >= 17 (in fact p > sqrt(984555) > 992 => q >= 32 => q >= 37)!
    assert 31**2 + 31 + 1 == 993
    # Actually m >= 984555 => p^2 > 984555 => p >= 993 (prime ≡ 1 [4] => p >= 997) => q^2+q+1 >= 997 => q >= 37!
    assert 31**2 + 31 + 1 < 997
    # Check: for r >= 5 and t >= 7:
    #   sigma(r^4) / r^4 <= sigma(5^4)/5^4 = 781/625
    #   sigma(t^2) / t^2 <= sigma(7^2)/7^2 = 57/49
    #   product = 781*57 / (625*49) = 44517 / 30625
    #   Compare with 2 * q^2 / (q^2 + q + 2): for q >= 13, 44517 * (q^2+q+2) < 2 * 30625 * q^2!
    #   Check: 2*30625 = 61250, 61250 - 44517 = 16733; for q >= 5: 16733*25 > 44517*7!
    assert 44517 == 781 * 57 and 30625 == 625 * 49
    assert 44517 * (5**2 + 5 + 2) < 2 * 30625 * (5**2)
    print("  [PASS] Pour r >= 5, t >= 7, q >= 5 : 44517*(q^2+q+2) < 61250*q^2 => h < r^4*t^2 EXACTEMENT!")
    print("         Et r=3 => q=11 (impossible), t=5 => q=31 (impossible), t=3 => p=61 (p^2 < 984555 <= m)!")


def verify_telescoping_c1_quasi_solution():
    print("\n" + "=" * 90)
    print("EXP 4 — FAMILLE TELESCOPIQUE C1 SATURANT EXACTEMENT rad(n) = Theta(n^(5/8))")
    print("=" * 90)
    # Check concrete rational exponent scaling for telescoping chain of depth L:
    #   xp = 1/4, xq = 1/8, x_{r_1} = 1/8, x_{r_2} = 1/16, ..., x_{r_L} = 1/2^(L+2), x_c = 1/2^(L+2)
    # Check all divisibility & inequality exponents for L = 1..12:
    for L in [1, 2, 3, 5, 8, 12]:
        xp = F(1, 4)
        xq = F(1, 8)
        xr = [F(1, 2**(i + 2)) for i in range(1, L + 1)]  # r_1..r_L
        xc = F(1, 2**(L + 2))
        xm = xq + sum(xr) + xc
        assert xm == F(3, 8), f"L={L}: xm={xm}"
        assert xp + 2 * xm == F(1)
        # h = (p+1)/2 divides r_1 * ... * r_L * c^2 (exponent sum = sum(xr) + 2*xc)
        xh_bound = sum(xr) + 2 * xc
        assert xh_bound == F(1, 4) == xp
        # Now what if chain stops at depth L (r_L ∤ h)?
        # Then r_L^2 | d => pushes xp <= 1 / (4 + 2^(-L))!
        xp_max_stop_L = F(1, 4 + F(1, 2**L))
        xrad_max_stop_L = (1 + xp_max_stop_L) / 2
        print(f"  Depth L={L:2d} : sum(xr)+2xc = {xh_bound} = xp ; si arrêt en L : xp <= {str(xp_max_stop_L):>7s}, xrad <= {str(xrad_max_stop_L):>9s} ({float(xrad_max_stop_L):.6f})")


if __name__ == "__main__":
    t0 = time.monotonic()
    explore_h2a_six_cases()
    explore_c2_tight_cases()
    check_small_primes_h2a()
    verify_telescoping_c1_quasi_solution()
    print(f"\nDone in {time.monotonic() - t0:.3f}s")
