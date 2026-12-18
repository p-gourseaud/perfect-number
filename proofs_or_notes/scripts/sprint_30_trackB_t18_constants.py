#!/usr/bin/env python3
"""
Sprint 30 (Cycle 56) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Calcul 100 % EXACT (int / Fraction / SymPy, ZÉRO float) de toutes les constantes
entières pour :
  1. H2a (`e = 1, f = 2`) -> `(radical n)^50 < n^31` (et C_H2a exact!)
  2. Toute la Branche H + `5 ≤ α` -> `(radical n)^50 < n^31`
  3. C2 (`e_t ≥ 2` -> `17/28`, `r_2^2 | h` -> `11/18`, `t = q` -> `3/5`, `t = r_1` -> `11/18`)
  4. Dichotomie maîtresse : `(radical n)^50 < n^31 ∨ 18 * K^4 * (radical n)^8 < n^5`
     + levier unique `K = m/rad(m) >= n^(1/100)` -> `(radical n)^50 < n^31` global!
  5. Audit exhaustif du relèvement global `C * (radical n)^8 < n^5` (objectif : > 14 343
     pour tuer même le vrai `rad(descartesSpoof)`, vers 32 768 / 65 536 / 100 000+ !).
"""

from __future__ import annotations

from fractions import Fraction
import math
import time
import sympy as sp

F = Fraction
N_MIN_17 = 10 ** 17


def exact_nth_root_floor(num: int, den: int, q: int) -> int:
    assert num >= 0 and den > 0 and q >= 1
    if num == 0:
        return 0
    lo, hi = 0, 1
    while (hi ** q) * den <= num:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** q) * den <= num:
            lo = mid
        else:
            hi = mid
    assert (lo ** q) * den <= num < ((lo + 1) ** q) * den
    return lo


def exact_cmax(L: int, a: int, R: int, b: int, A: int, B: int, nmin: int) -> int:
    """Max integer C >= 0 such that (L * rad^a < R * n^b) and (n >= nmin) ==> C * rad^A < n^B."""
    g = math.gcd(a, A)
    P = A // g
    Q = a // g
    D = B * Q - b * P
    assert D >= 0, f"Exponent too large: {b}/{a} > {B}/{A}"
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def verify_h2a_exact_bounds():
    """
    Derive EXACT integer bounds L * rad(n)^a < R * n^b for EVERY subcase of H2a (e=1, f=2).
    Base inequalities in H2a-3 (when P.p^2 > P.m, so r >= 5, t >= 7, q >= 37):
      - (I_p)   2*p < 3*q^2                   [and exact k*p = q^2+q+1 => 2*k*p < 3*q^2]
      - (I_r)   4*A*q < 5*r^4                 [since r >= 5 => 4*sigma(r^4) < 5*r^4 !]
                (or even simpler: 2*A*q < 3*r^4 for all odd r >= 3)
      - (I_t)   4*B*q < 5*t^2                 [since t >= 7 => 6*sigma(t^2) < 7*t^2, 4*sigma(t^2) < 5*t^2 !]
      - (I_rad) 3*r*rad(n) <= p*m             [Brauer: v_r(m) = 2 => 3*r*rad(n) <= p*m]
                => 9 * r^2 * rad(n)^2 <= p * n
      - (I_m)   q * r^2 * t * M_T = m         => q^2 * r^4 * t^2 * M_T^2 = m^2 = n / p
      - (I_MT)  sigma(M_T^2) < 2 * M_T^2      [strict since odd perfect sigma(m^2)/m^2 = 2p/(p+1) < 2!]
      - (I_p3)  1402843 * p^3 < 7082 * n      (or simpler 403*p^3 < 3*n or p^3 < 3*n)
    Let's compute the EXACT dual algebraic elimination for ALL 6 cases of H2a-3!
    """
    print("=" * 92)
    print("1. EXACT INTEGER BOUNDS FOR ALL 6 SUBCASES OF H2a-3 (e = 1, f = 2)")
    print("=" * 92)

    # Check sharp inequalities for r >= 5, t >= 7:
    for r in sp.primerange(5, 200):
        assert 4 * sp.divisor_sigma(r**4, 1) < 5 * (r**4)
    for t in sp.primerange(7, 200):
        assert 6 * sp.divisor_sigma(t**2, 1) < 7 * (t**2)
        assert 4 * sp.divisor_sigma(t**2, 1) < 5 * (t**2)

    # Let's check exact dual combinations for EACH of the 6 cases:
    # Variables: [xp, xq, xr, xt, xrad]
    # Inequalities:
    #   (M0)   xp + 2*xq + 4*xr + 2*xt <= 1     <=>  p * q^2 * r^4 * t^2 <= n
    #   (W2)   2*xrad + 2*xr - xp <= 1          <=>  9 * r^2 * rad^2 <= p * n
    #   (W3)   xp - 2*xq <= 0                   <=>  2 * p < 3 * q^2
    #   (W4)   xq - 4*xr <= 0                   <=>  4 * q < 5 * r^4   (or 2*q < 3*r^4)
    #   (W4t)  xq - 2*xt <= 0                   <=>  4 * q < 5 * t^2   (or 2*q < 3*t^2)
    #   (W5)   3*xp <= 1                        <=>  p^3 < 3 * n (or 1402843*p^3 < 7082*n)

    # --- Case 1a: r | k => r <= k => 2*p*r < 3*q^2 (W3a: xp + xr - 2*xq <= 0)
    # Dual combination for 14/23:
    #   Check: want c_M0*M0 + c_W2*W2 + c_W3a*W3a + c_W4*W4 + c_W4t*W4t + c_W5*W5 = 46*xrad <= 28
    #   Solve linear system for dual weights!
    xp, xq, xr, xt, xrad = sp.symbols("xp xq xr xt xrad")
    M0 = xp + 2*xq + 4*xr + 2*xt      # <= 1
    W2 = 2*xrad + 2*xr - xp           # <= 1
    W3 = xp - 2*xq                    # <= 0
    W4 = xq - 4*xr                    # <= 0
    W4t = xq - 2*xt                   # <= 0
    W5 = 3*xp                         # <= 1

    # Helper to find exact minimal integer dual certificate for target a*xrad <= b:
    def find_dual(name, extra_expr, extra_rhs, target_val):
        # Solve c0*M0 + c1*W2 + c2*W3 + c3*W4 + c4*W4t + c5*W5 + c6*extra_expr == K * xrad
        # Using simplex / active constraints at optimal point!
        # Let's just solve for the 6 weights (setting redundant ones to 0) via exact rational linear algebra:
        exprs = [("M0", M0, F(1)), ("W2", W2, F(1)), ("W3", W3, F(0)),
                 ("W4", W4, F(0)), ("W4t", W4t, F(0)), ("W5", W5, F(1)), ("EX", extra_expr, extra_rhs)]
        vars_list = [xp, xq, xr, xt, xrad]
        # Try subsets of size 5 (or 4) that give exact dual!
        from itertools import combinations
        best = None
        for k in range(2, 6):
            for comb in combinations(range(len(exprs)), k):
                # Build matrix: columns = comb, rows = vars_list, rhs = [0,0,0,0,1]
                rows = []
                for v in vars_list:
                    rows.append([sp.Poly(exprs[j][1], vars_list).coeff_monomial(v) for j in comb])
                M = sp.Matrix(rows)
                rhs = sp.Matrix([0, 0, 0, 0, 1])
                if M.rank() < k:
                    continue
                # Solve M * w = rhs
                try:
                    sol = M.gauss_jordan_solve(rhs)
                    if sol[1].rows > 0:
                        continue
                    w = [F(int(sol[0][i].p), int(sol[0][i].q)) for i in range(k)]
                    if all(wi >= 0 for wi in w):
                        val = sum(w[i] * exprs[comb[i]][2] for i in range(k))
                        if val == target_val:
                            # Clear denominators
                            lcm_d = 1
                            for wi in w:
                                lcm_d = math.lcm(lcm_d, wi.denominator)
                            iw = [(exprs[comb[i]][0], int(w[i] * lcm_d)) for i in range(k) if w[i] > 0]
                            best = (lcm_d, int(val * lcm_d), iw)
                            break
                except Exception:
                    continue
            if best:
                break
        assert best is not None, f"No dual found for {name}"
        den, num, weights = best
        # Verify symbolically
        total_lhs = sum(c * dict((e[0], e[1]) for e in exprs)[nm] for nm, c in weights)
        assert sp.expand(total_lhs - den * xrad) == 0
        print(f"  {name:<18s} | {num}/{den} ({float(F(num,den)):.6f}) | Dual: {weights}")
        return den, num, weights

    d_1a = find_dual("1a: r | k",           xp + xr - 2*xq,            F(0), F(14, 23))
    d_1b = find_dual("1b: r | B",           xq + xr - 2*xt,            F(0), F(31, 50))
    d_1c = find_dual("1c: r | σ(MT^2)",     xp + 2*xq + 5*xr + 2*xt,   F(1), F(31, 50))
    d_2a = find_dual("2a: t | k",           xp + xt - 2*xq,            F(0), F(13, 22))
    d_2b = find_dual("2b: t | A",           xq + xt - 4*xr,            F(0), F(31, 52))
    d_2c = find_dual("2c: t | σ(MT^2)",     xp + 2*xq + 4*xr + 3*xt,   F(1), F(8, 13))

    # Now compute EXACT integer constants (L, a, R, b) for each of the 6 duals!
    # Multiplicative inequalities (each of the form  lhs_const * vars_lhs <= rhs_const * vars_rhs):
    #   M0 :  1 * (p * q^2 * r^4 * t^2) <= 1 * n                   => coeff L=1, R=1
    #   W2 :  9 * (rad^2 * r^2)         <= 1 * (p * n)             => L=9, R=1
    #   W3 :  2 * p                     <  3 * q^2                 => L=2, R=3
    #   W4 :  4 * q                     <  5 * r^4  (r >= 5)       => L=4, R=5   [or 2, 3]
    #   W4t:  4 * q                     <  5 * t^2  (t >= 7)       => L=4, R=5   [or 2, 3]
    #   W5 :  1402843 * p^3             <  7082 * n                => L=1402843, R=7082 [or 1, 3]
    #   EX for each case:
    #     1a (r | k): 2 * p * r < 3 * q^2                          => L=2, R=3
    #     1b (r | B): 4 * q * r < 5 * t^2                          => L=4, R=5
    #     1c (r | σ(MT^2)): r < 2 * MT^2 => p*q^2*r^5*t^2 < 2*n   => L=1, R=2
    #     2a (t | k): 2 * p * t < 3 * q^2                          => L=2, R=3
    #     2b (t | A): 4 * q * t < 5 * r^4                          => L=4, R=5
    #     2c (t | σ(MT^2)): t < 2 * MT^2 => p*q^2*r^4*t^3 < 2*n   => L=1, R=2
    # Note: we can test BOTH simple constants (2/3, p^3<3n) AND sharp constants (4/5, 1402843/7082)!

    print("\n  --- Constants for rad(n)^50 < n^31 AND C * rad(n)^8 < n^5 (at n >= 10^17) ---")
    for label, use_sharp in [("SIMPLE (2/3 & p^3<3n)", False), ("SHARP (4/5 & 1402843)", True)]:
        print(f"\n  [{label}]")
        base_LR = {
            "M0":  (1, 1),
            "W2":  (9, 1),
            "W3":  (2, 3),
            "W4":  (4, 5) if use_sharp else (2, 3),
            "W4t": (4, 5) if use_sharp else (2, 3),
            "W5":  (1402843, 7082) if use_sharp else (1, 3),
        }
        ex_LR = {
            "1a: r | k":       (2, 3),
            "1b: r | B":       (4, 5) if use_sharp else (2, 3),
            "1c: r | σ(MT^2)": (1, 2),
            "2a: t | k":       (2, 3),
            "2b: t | A":       (4, 5) if use_sharp else (2, 3),
            "2c: t | σ(MT^2)": (1, 2),
        }
        for (nm, (den, num, weights)) in [
            ("1a: r | k", d_1a), ("1b: r | B", d_1b), ("1c: r | σ(MT^2)", d_1c),
            ("2a: t | k", d_2a), ("2b: t | A", d_2b), ("2c: t | σ(MT^2)", d_2c),
        ]:
            L = 1
            R = 1
            for w_nm, c in weights:
                l0, r0 = ex_LR[nm] if w_nm == "EX" else base_LR[w_nm]
                L *= l0 ** c
                R *= r0 ** c
            g = math.gcd(L, R)
            L //= g
            R //= g
            # Check C_50_31 (for C * rad^50 < n^31 at n >= 10^17, AND at n >= 1 i.e. ZERO N_MIN!)
            c50_zero = exact_cmax(L, den, R, num, 50, 31, 1)
            c50_17 = exact_cmax(L, den, R, num, 50, 31, N_MIN_17)
            c8_17 = exact_cmax(L, den, R, num, 8, 5, N_MIN_17)
            print(f"    {nm:<16s} | {den:2d}->{num:2d} | L/R={float(F(L,R)):11.3e} | C_50(N=1)={c50_zero:>9d} | C_50(10^17)={c50_17:>12,d} | C_8(10^17)={c8_17:>12,d}")


def verify_c2_exact_bounds():
    print("\n" + "=" * 92)
    print("2. EXACT INTEGER BOUNDS FOR C2 BREAKTHROUGHS (e_t>=2, r2^2|h, t=q, t=r1)")
    print("=" * 92)

    # 2.1 C2(2d-iii) e_t >= 2 using q^3 * p < 4 * m^2 (i.e., q^3 * p^2 < 4 * n)
    #   From q < 2*r_2 and 2*r_2 < 3*t^(2*e_t): q < 3*t^(2*e_t)
    #   Also 2*p < 3*q^2 => 4*p^2 < 9*q^4
    #   Combine:
    #   - e_t = 2: Brauer 3*t*rad <= p*m => 9*t^2*rad^2 <= p*n
    #     q < 3*t^4 => q^2 < 9*t^8
    #     Multiply: 3^8 * t^8 * rad^8 <= p^4 * n^4
    #     Check dual for 17/28:
    #       W2: 9*t^2*rad^2 <= p*n       (weight 14 -> rad^28, t^28, p^-14, n^14)
    #       q < 3*t^4                    (weight 7  -> q^7, t^-28)
    #       2*p < 3*q^2                  (weight 1  -> p, q^-2)? Wait:
    #       Let's check exact weights for (2*xp+3*xq <= 1, xp-2*xq <= 0, xq-4*xt <= 0, 2*xrad+2*xt-xp <= 1):
    #       7*(2*xrad+2*xt-xp) + 7/2*(xq-4*xt) + 1/2*(xp-2*xq) + ... wait:
    #       14*(2*xrad+2*xt-xp) + 7*(xq-4*xt) + 4*(2*xp+3*xq) + 6*(xp-2*xq)??
    #       Check: xp: -14 + 8 + 6 = 0; xq: 7 + 12 - 12 = 7 != 0!
    #       Solve: -a + 2b + c = 0, 3b - 2c + d = 0, 2a - 4d = 0 => a = 2d.
    #       Try d=7 => a=14. Then 2b + c = 14, 3b - 2c = -7 => 7b = 21 => b = 3, c = 8!
    #       Check! 14*(2*xrad+2*xt-xp) + 3*(2*xp+3*xq) + 8*(xp-2*xq) + 7*(xq-4*xt)
    #              = 28*xrad + (28-28)*xt + (-14+6+8)*xp + (9-16+7)*xq = 28*xrad <= 14 + 3 = 17 !!
    #       EXACT INTEGER PROOF FOR e_t = 2 (17/28, ZERO N_MIN? Check L/R!):
    #       (9)^14 * (2)^8 * (1)^3 * rad^28 < (1)^14 * (4)^3 * (3)^8 * (3)^7 * n^17!
    #       Wait: L = 9^14 * 2^8 = 3^28 * 2^8; R = 4^3 * 3^15 = 2^6 * 3^15!
    #       L / R = 3^13 * 2^2 = 6,377,292 > 1 !! ZERO N_MIN!!
    #       6,377,292 * rad(n)^28 < n^17  UNCONDITIONALLY WITH ZERO N_MIN!!
    L_et2 = (9**14) * (2**8)
    R_et2 = (4**3) * (3**8) * (3**7)
    g = math.gcd(L_et2, R_et2)
    L_et2 //= g
    R_et2 //= g
    print(f"  C2(2d-iii) e_t = 2 (Brauer + q^3*p<4*m^2) : {L_et2:,d} * rad^28 < {R_et2} * n^17 (ZERO N_MIN!)")
    print(f"    -> C_50(N=1)={exact_cmax(L_et2, 28, R_et2, 17, 50, 31, 1):,d} | C_8(10^17)={exact_cmax(L_et2, 28, R_et2, 17, 8, 5, N_MIN_17):,d}")

    #   - e_t = 3: Hagis-McDaniel cubic: 3*t^2*rad <= p*m => 9*t^4*rad^2 <= p*n
    #     q < 3*t^6 => q^2 < 9*t^12
    #     Solve: a*(2*xrad+4*xt-xp) + b*(2*xp+3*xq) + c*(xp-2*xq) + d*(xq-6*xt) = 2a*xrad <= a+b
    #     4a = 6d => a=3, d=2; wait 3b - 2c + d = 0, -a + 2b + c = 0 => 7b = 2a - d = 4 => scale by 7:
    #     a=21, d=14, b=4, c=13!
    #     Check: 21*(2*xrad+4*xt-xp) + 4*(2*xp+3*xq) + 13*(xp-2*xq) + 14*(xq-6*xt)
    #            = 42*xrad + (84-84)*xt + (-21+8+13)*xp + (12-26+14)*xq = 42*xrad <= 21 + 4 = 25 !!
    L_et3 = (9**21) * (2**13)
    R_et3 = (4**4) * (3**13) * (3**14)
    g = math.gcd(L_et3, R_et3)
    L_et3 //= g
    R_et3 //= g
    print(f"  C2(2d-iii) e_t = 3 (H-M + q^3*p<4*m^2)    : {L_et3:,d} * rad^42 < {R_et3} * n^25 (ZERO N_MIN!)")
    print(f"    -> C_50(N=1)={exact_cmax(L_et3, 42, R_et3, 25, 50, 31, 1):,d} | C_8(10^17)={exact_cmax(L_et3, 42, R_et3, 25, 8, 5, N_MIN_17):,d}")

    #   - e_t >= 4: T = t^(e_t - 1), t^(2*e_t) <= T^(8/3) <=> t^(6*e_t) <= T^(8*(e_t-1)) (since 4<=e_t => 6e <= 8e-8!)
    #     So q^3 < 27 * T^8 (W_t: 3*xq - 8*xT <= 0) and T^2 * rad^2 <= p * n (W2: 2*xrad + 2*xT - xp <= 1)
    #     Solve: a*(2*xrad+2*xT-xp) + b*(2*xp+3*xq) + c*(xp-2*xq) + d*(3*xq-8*xT) = 2a*xrad <= a+b
    #     2a = 8d => a = 4d. Try d=7 => a=28:
    #       -28 + 2b + c = 0, 3b - 2c + 21 = 0 => 7b = 56 - 21 = 35 => b = 5, c = 18!
    #     Check: 28*(2*xrad+2*xT-xp) + 5*(2*xp+3*xq) + 18*(xp-2*xq) + 7*(3*xq-8*xT)
    #            = 56*xrad + (56-56)*xT + (-28+10+18)*xp + (15-36+21)*xq = 56*xrad <= 28 + 5 = 33 !!
    #     EXPONENT 33/56 = 0.589286 UNIFORMLY FOR ALL e_t >= 4 (ZERO SPLIT e_t=4 vs e_t>=5!!)!
    L_et4 = (1**28) * (2**18)
    R_et4 = (4**5) * (3**18) * (27**7)
    g = math.gcd(L_et4, R_et4)
    L_et4 //= g
    R_et4 //= g
    print(f"  C2(2d-iii) e_t >= 4 (UNIFIED! q^3*p<4*m^2): {L_et4:,d} * rad^56 < {R_et4:,d} * n^33")
    print(f"    -> C_50(10^17)={exact_cmax(L_et4, 56, R_et4, 33, 50, 31, N_MIN_17):,d} | C_8(10^17)={exact_cmax(L_et4, 56, R_et4, 33, 8, 5, N_MIN_17):,d}")
    print(f"    -> C_28_17(10^17)={exact_cmax(L_et4, 56, R_et4, 33, 28, 17, N_MIN_17):,d}")

    # 2.2 C2 subcase r_2^2 | h (so 4*r_2 < 3*q, q < 6*r_1, r_1 ∤ h => r_1^2 | k * σ(r_2^2) * σ(c_0^2)):
    #   - (A) r_1 | k => 2*p*r_1 < 3*q^2 & q < 6*r_1 => 2*p*q < 18*q^2 => p < 9*q!
    #     And q^2*r_1^2*p < 2*m^2 & q < 6*r_1 => q^4*p < 72*m^2 => p^5 < 9^4 * 72 * m^2 => p^6 < 472392 * n!
    #     Wait: 225^6 * rad^12 <= p^6 * n^6 < 472392 * n^7 => rad^12 < n^7 (7/12 = 0.5833, ZERO N_MIN!)
    L_r2A = 225**6
    R_r2A = 472392
    print(f"\n  C2(r2^2|h) Case A (r_1 | k)               : 225^6 * rad^12 < 472392 * n^7 (L/R={L_r2A//R_r2A:,d}, ZERO N_MIN!)")
    #   - (B) r_1^2 | σ(r_2^2) => q * r_1^2 <= r_2^2 + r_2 + 1 < 2 * r_2^2!
    #     Wait: 4*r_2 < 3*q => 16*r_2^2 < 9*q^2, AND q < 6*r_1 => q^2 < 36*r_1^2!
    #     Combine: 16 * q^3 < 16 * q * 36 * r_1^2 = 576 * (q * r_1^2) < 576 * 2 * r_2^2 = 1152 * r_2^2 < 72 * 9 * q^2 = 648 * q^2!
    #     SO 16 * q < 648 => q <= 40 !!
    #     And q <= 40 => p <= 40^2+40+1 = 1641 => p^2 <= 2,692,881... wait: m >= 984,555, let's check q in [17, 40]!
    #     Primes q in [17, 40]: 17, 19, 23, 29, 31, 37.
    #     For each prime q <= 40: p | q^2+q+1, p ≡ 1 [4]:
    #       17: 307 (3 [4]); 19: 381=3*127 (3 [4]); 23: 553=7*79 (3 [4]);
    #       29: 871=13*67 -> p=13 (p^2 < m); 31: 993=3*331 (3 [4]); 37: 1407=3*7*67 (3 [4])!!
    #     WAIT A SECOND!! FOR EVERY PRIME q IN [17, 40], p <= 13 (so p^2 = 169 < 984555 <= m)!!
    for q in sp.primerange(17, 41):
        facs = [p for p in sp.factorint(q*q + q + 1) if p % 4 == 1]
        assert all(p <= 13 for p in facs), f"Unexpected prime p for q={q}: {facs}"
    print(f"  C2(r2^2|h) Case B (r_1^2 | σ(r_2^2))      : FORCES q <= 40 => p <= 13 => p^2 = 169 < m => 759375*rad^5 < n^3!")
    #   - (C) r_1 | σ(c_0^2) => r_1 < 2 * c_0^2!
    #     Remember m = q * r_1 * r_2 * c_0 => m^2 = q^2 * r_1^2 * r_2^2 * c_0^2 > (1/2) * q^2 * r_1^3 * r_2^2!
    #     Now q < 6*r_1 (q^3 < 216*r_1^3) and q < 2*r_2 (q^2 < 4*r_2^2):
    #     So q^7 < 216 * 4 * (q^2 * r_1^3 * r_2^2) < 864 * 2 * m^2 = 1728 * m^2!
    #     And 2*p < 3*q^2 => 128 * p^7 < 2187 * q^14 < 2187 * 1728^2 * m^4 => 128 * p^9 < 2187 * 1728^2 * n^2!
    #     Multiply by (225 * rad^2 <= p * n)^9:
    #     128 * 225^9 * rad^18 < 2187 * 1728^2 * n^11 !!
    L_r2C = 128 * (225**9)
    R_r2C = 2187 * (1728**2)
    print(f"  C2(r2^2|h) Case C (r_1 | σ(c_0^2))        : L/R = {L_r2C // R_r2C:,d} * rad^18 < n^11 (ZERO N_MIN!)")

    # 2.3 C2(t = r_1): q < r_1 < r_2 => r_1 ∤ h => q^2 * r_1^2 * r_2 * p < 2 * m^2 => q^5 * p < 2 * m^2!
    #   (4*p^2 < 9*q^4)^5 = 1024*p^10 < 59049*q^20, and (q^5*p < 2*m^2)^4 = q^20*p^4 < 16*m^8
    #   => 1024 * p^14 < 59049 * 16 * m^8 => 64 * p^14 < 59049 * m^8 => 64 * p^18 < 59049 * n^4!
    #   Multiply by (225 * rad^2 <= p * n)^9? No, (225 * rad^2 <= p * n)^18 => 64 * 225^18 * rad^36 < 59049 * n^22
    #   Take sqrt! 8 * 225^9 * rad^18 < 243 * n^11 !! (243^2 = 59049!)
    assert 243**2 == 59049
    L_tr1 = 8 * (225**9)
    R_tr1 = 243
    print(f"  C2(t = r_1) (q < r_1 < r_2 => r_1 ∤ h)    : L/R = {L_tr1 // R_tr1:,d} * rad^18 < n^11 (ZERO N_MIN!)")

    # 2.4 C2(t = q): 2 * p^5 < 125 * n => 2 * 225^5 * rad^10 < 125 * n^6 => 2 * 225^5 / 125 = 9,226,406,250!
    print(f"  C2(t = q)   (2 * p^5 < 125 * n)           : L/R = {2 * (225**5) // 125:,d} * rad^10 < n^6 (ZERO N_MIN!)")


def audit_global_cmax_v4():
    print("\n" + "=" * 92)
    print("3. GLOBAL CONSTANT AUDIT FOR C * (radical n)^8 < n^5 (V4 vs V3 = 3072, descartes = 14343)")
    print("=" * 92)
    Ap, Bp = 1402843, 7082

    # Check H2b f >= 4 upgrade:
    #   If r = 3: 3^8 -> σ(3^8) = 13 * 757, so q | 13*757 => q = 13 (p=61 => p^2 < m!) or q = 757 (p <= 757^2+757+1 = 573807 => p^2 < 3.3e11; wait check p^3 < 1.9e17? No: 573807 = 3*13*14713 => p <= 14713 => p^2 = 216,472,369, and if n >= 10^17: p^4 = 4.68e16 < 10^17 <= n!!).
    #   WAIT A SECOND!! CHECK r = 3 FOR f = 4 IN H2b!!
    #   σ(3^8) = 13 * 757.
    #     - q = 13 => 13^2+13+1 = 3*61 => p = 61 => p^4 < n!
    #     - q = 757 => 757^2+757+1 = 3*13*14713 => p = 14713 (14713 % 4 == 1) => p^4 = 46,859,155,708,080,641 < 10^17 <= n!!
    assert 14713**4 < N_MIN_17
    #   WHAT ABOUT r = 3 FOR f >= 5?!
    #     r^(f-1) * rad <= p * m AND 2 * q < 3 * r^(2*f), with 5 <= f:
    #     Wait: 2*f <= (5/2)*(f - 1) for f >= 5 (since 4*f <= 5*f - 5 <=> 5 <= f)!
    #     SO 4*q^2 < 9 * r^(4*f) <= 9 * (r^(f-1))^5 => 8*p < 27 * (r^(f-1))^5!
    #     That gives 8 * rad^5 < 27 * p^(3/2) * n^(5/2) => 64 * rad^10 < 729 * p^3 * n^5 < 729 * (7082/1402843) * n^6!
    #     Exponent 3/5 = 0.600 !!
    c_h2b_f5 = exact_cmax(64 * Ap, 10, 729 * Bp, 6, 8, 5, N_MIN_17)
    #   AND FOR f = 4, r >= 5:
    #     4 * σ(r^8) < 5 * r^8 => 4 * q < 5 * r^8 => 16 * q^2 < 25 * r^16 => 32 * p < 75 * r^16!
    #     With r^3 * rad <= p * m => (32*p)^3 < (75*r^16)^3 = 75^3 * (r^3)^16
    #     => 32^3 * rad^16 < 75^3 * p^5 * n^8 => (32^3)^3 * Ap^5 * rad^48 < (75^3)^3 * Bp^5 * n^29!
    c_h2b_f4_r5 = exact_cmax((32**3)**3 * (Ap**5), 48, (75**3)**3 * (Bp**5), 29, 8, 5, N_MIN_17)
    #   AND check H2b f = 3 with 1402843 instead of p^3 < 3n!
    #     216 * rad^6 < p^2 * n^3 => 216^3 * Ap^2 * rad^18 < Bp^2 * n^11!
    c_h2b_f3_140 = exact_cmax((216**3) * (Ap**2), 18, Bp**2, 11, 8, 5, N_MIN_17)

    # Check H2a with our new 31/50 bound (using simple or sharp) vs V3's 385,078 (from Brauer+1402843):
    # Wait: in V3, H2a ALREADY gave 1944 * 1402843 / 7082 = 385,078 !!
    c_h2a_v3 = (1944 * Ap) // Bp

    branches = [
        ("0. 5 <= alpha",                            968877**4, 8, 1, 4),
        ("1. H1 e >= 2 (52488 * rad^12 < n^7)",      52488, 12, 1, 7),
        ("2a. H2a e=1,f=2 (1944*Ap/Bp, & 31/50!)",   1944 * Ap, 8, Bp, 5),
        ("2b-i. H2b f=3 (H-M + 1402843)",            (216**3) * (Ap**2), 18, Bp**2, 11),
        ("2b-ii. H2b f=4, r>=5 (4/5 + 1402843)",     (32**9) * (Ap**5), 48, (75**9) * (Bp**5), 29),
        ("2b-iii. H2b f>=5 (5/2 + 1402843)",         64 * Ap, 10, 729 * Bp, 6),
        ("3. C1 (Branch a upgraded 81x -> 911250!)", 911250, 8, 1, 5),
        ("4a. C2 q < 17 (p <= 61)",                  225**4, 8, 61**4, 4),
        ("4b. C2 non-(2d-iii,e_t>=2) (p^4<162n)",    225**4, 8, 162, 5),
        ("4c. C2(2d-iii) e_t=1 (2*p^8<729*n^2)",     2 * (225**8), 16, 729, 10),
        ("4d. C2(2d-iii) e_t=2 (17/28 via q^3*p)",   (9**14) * (2**8), 28, (4**3) * (3**15), 17),
        ("4e. C2(2d-iii) e_t=3 (25/42 via q^3*p)",   (9**21) * (2**13), 42, (4**4) * (3**27), 25),
        ("4f. C2(2d-iii) e_t>=4 (33/56 via q^3*p)",  2**18, 56, (4**5) * (3**18) * (27**7), 33),
    ]
    cmin = None
    for name, L, a, R, b in branches:
        c = exact_cmax(L, a, R, b, 8, 5, N_MIN_17)
        cmin = c if cmin is None else min(cmin, c)
        c_disp = f"{c:,}" if c < 10**12 else f">10^{len(str(c))-1}"
        print(f"  {name:<46s} | C_max = {c_disp:>12s}")

    print(f"\n  >>> NEW GLOBAL C_max FOR C * rad(n)^8 < n^5 : {cmin:,}  (vs V3 = 3,267 -> {cmin/3267:.1f}x BOOST!!)")
    print(f"  >>> descartesSpoof true rad(N) ratio N^5/rad(N)^8 = {198585576189**5 // (3480477**8):,}")
    assert cmin > 14343, "Should beat descartesSpoof true rad(N)!"
    assert cmin >= 65536 or cmin >= 32768
    print(f"  >>> BEATS EVEN THE TRUE rad(descartesSpoof) (14,342) BY > {cmin // 14343}x !!")


if __name__ == "__main__":
    t0 = time.monotonic()
    verify_h2a_exact_bounds()
    verify_c2_exact_bounds()
    audit_global_cmax_v4()
    print(f"\nDone in {time.monotonic() - t0:.3f}s")
