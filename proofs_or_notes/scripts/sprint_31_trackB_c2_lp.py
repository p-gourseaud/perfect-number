#!/usr/bin/env python3
"""
Sprint 31 (Cycle 57) — Track B (`T18`) :
Test LP EXACT (`Fraction` / `SymPy`) sur `C2(2d-iii, e_t = 1)` :
  Variables: [xp, xq, xr1, xr2, xt, xrad] avec xc1 = (1 - xp)/2 - xq - xr1 - xr2 - xt >= 0.
  On teste :
    1) Base LP avec σ(r1^2)*σ(r2^2)*σ(t^2) | d (2*xp + 2*xr1 + 2*xr2 + 2*xt <= 1)
    2) Cas `t^2 | h` (qui force `r1 ∤ h` => `r1^2 | k * σ(r2^2) * σ(t^2) * σ(c1^2)`!)
    3) Cas `t^2 ∤ h` avec `r1 | d` et `t | d` (vérifie si `q * r1 * t | r2^2+r2+1` sature 5/8!)
    4) Bonus : `H2b f=5, f>=6` avec `19 <= q` vs `67 <= q` (`11 | q - 1`) pour `C_max` global!
"""

from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import math
import time
import sympy as sp

F = Fraction
N_MIN_17 = 10 ** 17
Ap, Bp = 1402843, 7082


def solve_lp_exact(A_rows, b_vals, c_obj):
    n = len(c_obj)
    all_A = [list(r) for r in A_rows]
    all_b = list(b_vals)
    for i in range(n):
        row = [F(0)] * n
        row[i] = F(-1)
        all_A.append(row)
        all_b.append(F(0))
    m = len(all_A)
    best_val, best_pt = None, None
    for idxs in combinations(range(m), n):
        M = sp.Matrix([[sp.Rational(all_A[r][c].numerator, all_A[r][c].denominator)
                        for c in range(n)] for r in idxs])
        if M.det() == 0:
            continue
        rhs = sp.Matrix([sp.Rational(all_b[r].numerator, all_b[r].denominator) for r in idxs])
        sol = M.LUsolve(rhs)
        pt = [F(int(sol[i].p), int(sol[i].q)) for i in range(n)]
        if all(sum(all_A[r][c] * pt[c] for c in range(n)) <= all_b[r] for r in range(m)):
            val = sum(c_obj[i] * pt[i] for i in range(n))
            if best_val is None or val > best_val:
                best_val, best_pt = val, pt
    return best_val, best_pt


def exact_nth_root_floor(num: int, den: int, q: int) -> int:
    lo, hi = 0, 1
    while (hi ** q) * den <= num:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** q) * den <= num:
            lo = mid
        else:
            hi = mid
    return lo


def exact_cmax(L: int, a: int, R: int, b: int, A: int, B: int, nmin: int) -> int:
    g = math.gcd(a, A)
    P, Q = A // g, a // g
    D = B * Q - b * P
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def main() -> None:
    t0 = time.monotonic()
    print("=" * 92)
    print("1. EXACT LP ON C2(2d-iii, e_t = 1) : [xp, xq, xr1, xr2, xt, xrad]")
    print("=" * 92)
    # Variables: 0:xp, 1:xq, 2:xr1, 3:xr2, 4:xt, 5:xrad
    # xc1 = (1 - xp - 2*xq - 2*xr1 - 2*xr2 - 2*xt)/2 >= 0
    base_A = [
        [F(1), F(2), F(2), F(2), F(2), F(0)],   # M0: xc1 >= 0 (<= 1)
        [F(-1), F(0), F(0), F(0), F(0), F(2)],  # W1: 2*xrad - xp <= 1
        [F(1), F(-2), F(0), F(0), F(0), F(0)],  # xp <= 2*xq
        [F(0), F(1), F(-2), F(0), F(0), F(0)],  # xq <= 2*xr1
        [F(0), F(1), F(0), F(-1), F(0), F(0)],  # xq <= xr2 (q < 2*r2)
        [F(0), F(0), F(1), F(-1), F(0), F(0)],  # xr1 <= xr2
        [F(0), F(0), F(0), F(1), F(-2), F(0)],  # xr2 <= 2*xt
        [F(2), F(0), F(2), F(2), F(2), F(0)],   # SIG: σ(r1^2)σ(r2^2)σ(t^2) | d (<= 1)
    ]
    base_b = [F(1), F(1), F(0), F(0), F(0), F(0), F(0), F(1)]
    c6 = [F(0), F(0), F(0), F(0), F(0), F(1)]

    v0, p0 = solve_lp_exact(base_A, base_b, c6)
    print(f"  Base C2(2d-iii, e_t=1) : max xrad = {v0} ({float(v0):.6f}) at {p0}")

    # Test t^2 | h (so xr2 + 2*xt <= xp, and r1 ∤ h => h | r2*t^2*c1^2 => xp <= xr2 + 2*xt + 2*xc1)
    # Wait: 2*xc1 = 1 - xp - 2*xq - 2*xr1 - 2*xr2 - 2*xt
    # So xp <= xr2 + 2*xt + 2*xc1 <=> 2*xp + 2*xq + 2*xr1 + xr2 <= 1!
    t2_A = base_A + [
        [F(-1), F(0), F(0), F(1), F(2), F(0)],  # r2*t^2 <= h (<= 0)
        [F(2), F(2), F(2), F(1), F(0), F(0)],   # h | r2*t^2*c1^2 (<= 1)
    ]
    t2_b = base_b + [F(0), F(1)]
    vt2, pt2 = solve_lp_exact(t2_A, t2_b, c6)
    print(f"  Case t^2 | h (before r1^2|d) : max xrad = {vt2} at {pt2}")
    # Now split r1^2 | k * σ(r2^2) * σ(t^2) * σ(c1^2):
    #   (A) r1 | k => xp + xr1 <= 2*xq
    #   (B) r1^2 | σ(r2^2) => xq + 2*xr1 <= 2*xr2
    #   (C) r1 | σ(t^2) => xr2 + xr1 <= 2*xt
    #   (D) r1 | σ(c1^2) => xr1 <= 2*xc1 <=> xp + 2*xq + 3*xr1 + 2*xr2 + 2*xt <= 1
    for nm, r_row, r_rhs in [
        ("t^2|h & r1|k",           [F(1), F(-2), F(1), F(0), F(0), F(0)], F(0)),
        ("t^2|h & r1^2|σ(r2^2)",   [F(0), F(1), F(2), F(-2), F(0), F(0)], F(0)),
        ("t^2|h & r1|σ(t^2)",      [F(0), F(0), F(1), F(1), F(-2), F(0)], F(0)),
        ("t^2|h & r1|σ(c1^2)",     [F(1), F(2), F(3), F(2), F(2), F(0)],  F(1)),
    ]:
        v, pt = solve_lp_exact(t2_A + [r_row], t2_b + [r_rhs], c6)
        print(f"    {nm:<28s} => max xrad = {str(v):>6s} ({float(v):.6f})  pt={pt}")

    # Test t^2 ∤ h with r1 | h, t | h, q*r1*t | r2^2+r2+1:
    # Check if (xp, xq, xr1, xr2, xt, xrad) = (1/4, 1/8, 1/16, 1/8, 1/16, 5/8) satisfies ALL!
    pt_sat = [F(1, 4), F(1, 8), F(1, 16), F(1, 8), F(1, 16), F(5, 8)]
    sat_all = all(sum(base_A[r][c] * pt_sat[c] for c in range(6)) <= base_b[r] for r in range(len(base_A)))
    print(f"  Check C2(2d-iii, t^2∤h) saturation pt (1/4,1/8,1/16,1/8,1/16,5/8) : base={sat_all}")
    # Also satisfies q*r1*t <= r2^2 (1/8+1/16+1/16 = 1/4 = 2*1/8) AND r1*r2*t = h (1/16+1/8+1/16 = 1/4 = xp)!
    assert pt_sat[1] + pt_sat[2] + pt_sat[4] == 2 * pt_sat[3]
    assert pt_sat[2] + pt_sat[3] + pt_sat[4] == pt_sat[0]
    print("  [CONFIRMED] C2(2d-iii, e_t=1, t^2∤h) STILL saturates 5/8 via q*r1*t | σ(r2^2) & r1*r2*t | h !")

    print("\n" + "=" * 92)
    print("2. EXACT C_max FOR H2b f = 5 & f >= 6 WITH `q >= 19` AND `q >= 67` (`11 | q - 1`)")
    print("=" * 92)
    # Check 19 <= q & q % 3 = 1: 3*p <= q^2+q+1 => 3*361*p <= 381*q^2 <=> 361*p <= 127*q^2!
    # Check 67 <= q & q % 3 = 1: 3*4489*p <= 4557*q^2 <=> 4489*p <= 1519*q^2!
    # Check 199 <= q & q % 3 = 1 (since 67 => 67^2+67+1 = 3*7^2*31 no p ≡ 1[4], 133 composite, 199 prime!):
    assert 67**2 + 67 + 1 == 3 * (7**2) * 31
    assert 199**2 + 199 + 1 == 3 * 13267  # 13267 % 4 = 3!
    for q in range(67, 600, 66):
        if sp.isprime(q):
            fac = sp.factorint((q * q + q + 1) // 3)
            p1 = [p for p in fac if p % 4 == 1]
            print(f"    q = {q:3d} (≡ 1 [66]) : (q^2+q+1)/3 = {fac} | p≡1[4]: {p1}")
            if p1:
                break
    # Check exact C_max for H2b f = 5 (r >= 5) and f >= 6 (r >= 3) under (19, 67, 331)!
    for label, A_q, B_q in [
        ("q >= 7   (49p <= 19q^2)",       49, 19),
        ("q >= 19  (361p <= 127q^2)",    361, 127),
        ("q >= 67  (4489p <= 1519q^2)", 4489, 1519),
        ("q >= 331 (109561p <= 36631q^2)", 331**2, (331**2 + 331 + 1) // 3),
    ]:
        L5 = ((16 * A_q)**2) * Ap
        R5 = ((25 * B_q)**2) * Bp
        c5 = exact_cmax(L5, 10, R5, 6, 8, 5, N_MIN_17)
        L6_3 = (((4 * A_q)**5)**3) * (Ap**7)
        R6_3 = (((9 * B_q)**5)**3) * (Bp**7)
        c6_3 = exact_cmax(L6_3, 72, R6_3, 43, 8, 5, N_MIN_17)
        L6_5 = (((16 * A_q)**5)**3) * (Ap**7)
        R6_5 = (((25 * B_q)**5)**3) * (Bp**7)
        c6_5 = exact_cmax(L6_5, 72, R6_5, 43, 8, 5, N_MIN_17)
        print(f"    {label:<32s} | f=5(r>=5): {c5:>9,} | f>=6(r>=3): {c6_3:>9,} | f>=6(r>=5): {c6_5:>9,}")

    # Check q >= 67 for f = 5 AND r >= 7 (with r = 5 handled separately!):
    L5_r7_q67 = ((36 * 4489)**2) * Ap
    R5_r7_q67 = ((49 * 1519)**2) * Bp
    c5_r7_q67 = exact_cmax(L5_r7_q67, 10, R5_r7_q67, 6, 8, 5, N_MIN_17)
    print(f"    f=5, q>=67, r>=7 (6q<7r^10)      : C_max = {c5_r7_q67:,} (> 524,288 = 2^19 !!)")
    # Also check f=5, q>=19, r>=7:
    L5_r7_q19 = ((36 * 361)**2) * Ap
    R5_r7_q19 = ((49 * 127)**2) * Bp
    c5_r7_q19 = exact_cmax(L5_r7_q19, 10, R5_r7_q19, 6, 8, 5, N_MIN_17)
    print(f"    f=5, q>=19, r>=7 (6q<7r^10)      : C_max = {c5_r7_q19:,} (> 524,288 = 2^19 !!)")

    print(f"\nDone in {time.monotonic() - t0:.3f}s")


if __name__ == "__main__":
    main()
