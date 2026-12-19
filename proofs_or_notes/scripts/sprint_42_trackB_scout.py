#!/usr/bin/env python3
"""
Sprint 42 Track B — Exact Symbolic/LP Explorer for Volet A Verrou C:
  ResLockCOmegaGe3G1V9 at omega(d) = 3, e0 = 1, g = 1 (the 1+1 split post-T25a!)
  + Subcase 1: v_{q0}(sigma(q1^(2e1))) = 1, v_{q0}(sigma(q2^(2e2))) = 1
  + Subcase 2: v_{q0}(sigma(q1^(2e1))) = 1, v_{q0}(sigma(q2^(2e2))) = 0, v_{q0}(sigma(r^(2e_r))) = 1

Uses 100% exact rational arithmetic (fractions.Fraction / sympy) — ZERO float.
"""
from fractions import Fraction
import sympy as sp


def analyze_subcase1_lp():
    """
    Subcase 1:
      sigma(q1^(2e1)) = q0 * q2^b1   (e1 >= 2, b1 >= 0)
      sigma(q2^(2e2)) = q0 * q1^b2   (e2 >= 2, b2 >= 0)
      with b1 <= 2*e2, b2 <= 2*e1.

    Log-size variables (normalized by log(M) where M = max(q0, q1, q2)):
      x0 = log(q0), x1 = log(q1), x2 = log(q2) >= 0.
    Exact asymptotic equalities (up to O(1)):
      (E1) 2*e1*x1 = x0 + b1*x2
      (E2) 2*e2*x2 = x0 + b2*x1

    From E1, E2 we can solve for x1, x2 in terms of x0 (or ratio x1/x2):
      x0 = 2*e1*x1 - b1*x2 = 2*e2*x2 - b2*x1
      => (2*e1 + b2)*x1 = (2*e2 + b1)*x2 !
      Since 2*e1 + b2 > 0 and 2*e2 + b1 > 0:
      Let t > 0 be a scale factor:
        x1 = (2*e2 + b1) * t
        x2 = (2*e1 + b2) * t
        x0 = (4*e1*e2 - b1*b2) * t
      Notice x0 > 0 iff b1*b2 < 4*e1*e2 (which ALWAYS holds since b1 <= 2*e2, b2 <= 2*e1,
      and equality b1=2*e2, b2=2*e1 would give sigma(q1^(2e1)) >= q0*q2^(2e2) > q2^(2e2)
      and sigma(q2^(2e2)) >= q0*q1^(2e1) > q1^(2e1), wait: sigma(q1^(2e1)) < 2*q1^(2e1)
      and sigma(q2^(2e2)) < 2*q2^(2e2) => q0^2 * q1^(2e1)*q2^(2e2) < 4*q1^(2e1)*q2^(2e2)
      => q0^2 < 4, IMPOSSIBLE!).

    Now check ALL THREE 3-term abc inequalities (for epsilon -> 0):
      (ABC-1) on 1 + (q1 - 1)*q0*q2^b1 = q1^(2e1 + 1):
              LHS = (2e1 + 1)*x1
              RHS_rad = 2*x1 + x0 + (x2 if b1 > 0 else 0)
              Gain1 = LHS - RHS_rad = (2e1 - 1)*x1 - x0 - (x2 if b1 > 0 else 0)
      (ABC-2) on 1 + (q2 - 1)*q0*q1^b2 = q2^(2e2 + 1):
              LHS = (2e2 + 1)*x2
              RHS_rad = 2*x2 + x0 + (x1 if b2 > 0 else 0)
              Gain2 = LHS - RHS_rad = (2e2 - 1)*x2 - x0 - (x1 if b2 > 0 else 0)
      (ABC-ELIM) on T1 - T2 = T3:
              T1 = (q2 - 1) * q1^(2e1 + 1 + b2)
              T2 = (q1 - 1) * q2^(2e2 + 1 + b1)
              T3 = (q2 - 1) * q1^b2 - (q1 - 1) * q2^b1 != 0
              D = gcd(q1 - 1, q2 - 1) <= min(q1, q2). Let d = log(D) in [0, min(x1, x2)].
              Wait: worst case for abc is d = 0 (since dividing T1 by D and rad by D^2..D^3
              only HELPS abc!). Wait: let's check D carefully!
              T1/D = ((q2-1)/D) * q1^(2e1+1+b2)  => log = x2 - d + (2e1+1+b2)*x1
              rad(T1/D * T2/D * |T3|/D) <= ((q2-1)/D)*q1 * ((q1-1)/D)*q2 * (|T3|/D)
              log(rad) <= (x2 - d + x1) + (x1 - d + x2) + (max(x2 + b2*x1, x1 + b1*x2) - d)
                       = 2*x1 + 2*x2 + max(x2 + b2*x1, x1 + b1*x2) - 3*d
              Wait: LHS - RHS_rad = (2e1 - 1 + b2)*x1 - x2 - max(x2 + b2*x1, x1 + b1*x2) + 2*d
              Since d >= 0, worst case is d = 0!
              Wait: also T1 = (q2-1)*q1^(2e1+1+b2) = (q1-1)*(q2-1)*q0*q1^b2*q2^b1 + ...
              So LHS = x1 + x2 + x0 + b2*x1 + b1*x2.
              RHS_rad (at d=0) = 2*x1 + 2*x2 + max(x2 + b2*x1, x1 + b1*x2).
              GainE = x0 + b2*x1 + b1*x2 - x1 - x2 - max(x2 + b2*x1, x1 + b1*x2)
                    = x0 - x1 - x2 + min(b1*x2 - x2, b2*x1 - x1).
    """
    print("=== SUBCASE 1: Exact symbolic check for all e1, e2 in [2..8], 0<=b1<=2e2, 0<=b2<=2e1 ===")
    survivors = []
    for e1 in range(2, 9):
        for e2 in range(e1, 9):
            for b1 in range(0, 2 * e2 + 1):
                for b2 in range(0, 2 * e1 + 1):
                    if b1 * b2 >= 4 * e1 * e2:
                        continue
                    x1 = Fraction(2 * e2 + b1)
                    x2 = Fraction(2 * e1 + b2)
                    x0 = Fraction(4 * e1 * e2 - b1 * b2)
                    g1 = (2 * e1 - 1) * x1 - x0 - (x2 if b1 > 0 else 0)
                    g2 = (2 * e2 - 1) * x2 - x0 - (x1 if b2 > 0 else 0)
                    gE = x0 - x1 - x2 + min(b1 * x2 - x2, b2 * x1 - x1)
                    mx = max(g1, g2, gE)
                    if mx <= 0:
                        survivors.append((e1, e2, b1, b2, x0, x1, x2, g1, g2, gE))
    print(f"Total survivors with max(Gain1, Gain2, GainE) <= 0 for 2 <= e1 <= e2 <= 8: {len(survivors)}")
    for s in survivors:
        e1, e2, b1, b2, x0, x1, x2, g1, g2, gE = s
        print(f"  SURVIVOR: e1={e1}, e2={e2}, b1={b1}, b2={b2} | x=(x0={x0}, x1={x1}, x2={x2}) | gains=({g1}, {g2}, {gE})")


def analyze_subcase1_general_symbolic():
    """
    Prove symbolically for ALL e1 >= 2, e2 >= 2, 0 <= b1 <= 2*e2, 0 <= b2 <= 2*e1
    with b1*b2 < 4*e1*e2 when max(g1, g2, gE) > 0!
    """
    print("\n=== SUBCASE 1: General symbolic analysis for ALL e1, e2 >= 2 ===")
    e1, e2, b1, b2 = sp.symbols('e1 e2 b1 b2', integer=True, positive=True)
    # Wait: let's test the boundary cases analytically!
    # Check Gain1 + Gain2 vs GainE!
    # Suppose b1 >= 1 and b2 >= 1:
    # g1 = (2e1 - 1)*x1 - x0 - x2
    # g2 = (2e2 - 1)*x2 - x0 - x1
    # gE_A (when b1*x2 - x2 <= b2*x1 - x1) = x0 - x1 + (b1 - 2)*x2
    # Look at g1 + g2 + 2*gE_A:
    # Wait: better, check g2 + gE_A!
    # g2 + gE_A = (2e2 - 1)*x2 - x0 - x1 + x0 - x1 + (b1 - 2)*x2 = (2e2 + b1 - 3)*x2 - 2*x1
    # Plug x1 = 2e2 + b1, x2 = 2e1 + b2:
    # (2e2 + b1 - 3)*(2e1 + b2) - 2*(2e2 + b1)
    # Let u = 2e2 + b1 (>= 5 if b1 >= 1), v = 2e1 + b2 (>= 5 if b2 >= 1).
    # Then g2 + gE_A = (u - 3)*v - 2*u = u*v - 3*v - 2*u = (u - 3)*(v - 2) - 6!
    # For u >= 5, v >= 5: (u - 3)*(v - 2) - 6 >= 2*3 - 6 = 0!
    # Equality ONLY at u = 5, v = 5 => (2e2+b1=5, 2e1+b2=5) => e1=e2=2, b1=b2=1!
    # WHOA!! CHECK THAT!!
    u, v = sp.symbols('u v', integer=True)
    expr = sp.expand((u - 3) * v - 2 * u - ((u - 3) * (v - 2) - 6))
    assert expr == 0
    print("IDENTITY PROVED: For b1>=1, b2>=1, if b1*x2 - x2 <= b2*x1 - x1:")
    print("  g2 + gE = (u - 3)*(v - 2) - 6  where u = 2e2 + b1 >= 5, v = 2e1 + b2 >= 5!")
    print("  Strictly > 0 EXCEPT at u=5, v=5 (e1=e2=2, b1=b2=1)!")
    # Wait: what if b1 = 0, b2 >= 1?
    # Then x1 = 2e2, x2 = 2e1 + b2, x0 = 4*e1*e2.
    # g1 = (2e1 - 1)*2e2 - 4*e1*e2 = -2*e2 < 0
    # g2 = (2e2 - 1)*(2e1 + b2) - 4*e1*e2 - 2*e2 = (2e2 - 1)*b2 - 2*e1 - 2*e2
    # Wait: b1*x2 - x2 = -x2, while b2*x1 - x1 = (b2 - 1)*x1 >= 0, so min = -x2!
    # Thus gE = x0 - x1 - 2*x2 = 4*e1*e2 - 2*e2 - 2*(2*e1 + b2) = 4*e1*e2 - 4*e1 - 2*e2 - 2*b2!
    # Compute 2*g2 + (2*e2 - 1)*gE !! Wait: simplify g2 and gE at b1 = 0:
    # g2 = (2e2 - 1)*b2 - 2*e1 - 2*e2
    # gE = 4*e1*e2 - 4*e1 - 2*e2 - 2*b2
    # Combine 2*g2 + (2e2 - 1)*gE:
    # Wait: coefficient of b2 cancels!
    comb = sp.expand(2 * ((2*e2 - 1)*b2 - 2*e1 - 2*e2) + (2*e2 - 1) * (4*e1*e2 - 4*e1 - 2*e2 - 2*b2))
    print("IDENTITY for b1=0, b2>=1:")
    print("  2*g2 + (2e2 - 1)*gE =", sp.factor(comb))
    # Evaluate at e1=2, e2=2:
    print("  At e1=2, e2=2:", comb.subs({e1: 2, e2: 2}))
    print("  At e1=2, e2=3:", comb.subs({e1: 2, e2: 3}))
    print("  At e1=3, e2=2:", comb.subs({e1: 3, e2: 2}))
    # Check ALL (e1, e2) >= 2 for comb <= 0:
    for E1 in range(2, 10):
        for E2 in range(2, 10):
            val = comb.subs({e1: E1, e2: E2})
            if val <= 0:
                print(f"    comb <= 0 at e1={E1}, e2={E2}: val={val}")


def analyze_subcase2_lp():
    """
    Subcase 2:
      omega(d) = 3, e0 = 1, g = 1, d.pf = {q0, q1, q2}
      v_{q0}(sigma(q1^(2e1))) = 1  (e1 >= 2)   => sigma(q1^(2e1)) = q0 * q2^b1
      v_{q0}(sigma(q2^(2e2))) = 0  (e2 >= 1)   => sigma(q2^(2e2)) = q1^c   (c >= 1)
      v_{q0}(sigma(r^(2e_r))) = 1  (e_r >= 2)  => sigma(r^(2e_r)) = q0 * q1^a_r * q2^b_r
        where r is a pure-v prime (r not in {q0, q1, q2}), and 2*r^(2e_r) <= (q0^2 + q0 + 2)/s.
      Also b1 + b_r <= 2*e2, c + a_r <= 2*e1, and s | q1*q2 (s >= 3).
      AND r^(2e_r) <= P.v^2 = (q0^2 + q0 + 2)/(2*s) => q0*q1^a_r*q2^b_r < 2*r^(2e_r) <= (q0^2 + q0 + 2)/s
      => q1^a_r * q2^b_r * s <= q0 (asymptotically: a_r*x1 + b_r*x2 + x_s <= x0).

    Let's check ALL 4 abc equations:
      (1) q2-equation: 1 + (q2 - 1)*q1^c = q2^(2e2 + 1)
          - If e2 = 1, c >= 3: ALREADY CLOSED by T25a Thm 3! (q1, q2 bounded by K(1/24)^13!)
          - If e2 = 1, c = 1: q1 = q2^2 + q2 + 1  (x1 = 2*x2)
          - If e2 = 1, c = 2: IMPOSSIBLE (q2^2 + q2 + 1 is never a square!)
          - If e2 >= 2, c >= 2: 2*e2 + 1 vs 2 + (2*e2)/c => since c >= 2, 2e2+1 - (2 + e2) = e2 - 1 >= 1 => q1, q2 BOUNDED!
          - If e2 >= 2, c = 1: q1 = sigma(q2^(2e2)) (x1 = 2*e2*x2)

      So for (q1, q2) we ONLY have two unbounded possibilities:
        (2A) q1, q2, e2 ALL BOUNDED by K(1/24)^C  (i.e. x1 = x2 = 0, and b1, b_r are bounded!)
             Then:
               sigma(q1^(2e1)) = q0 * q2^b1  =>  2*e1*x1_eff = x0  (Wait: q1 is bounded so e1 -> inf!)
               sigma(r^(2e_r)) = q0 * q1^a_r * q2^b_r
             CHECK ELIMINATION T1 - T2 = T3 when q1, q2, b1, b_r are O(1) (x1 = x2 = 0),
             while x0 = log(q0), xr = log(r), A = a_r * log(q1) (note a_r can grow with e1!):
               2*e_r * xr = x0 + A
               (ABC-r): (2*e_r + 1)*xr <= 2*xr + x0  => (2*e_r - 1)*xr <= x0
               (ABC-ELIM) on (r-1)*q1^(2e1+1+a_r)*q2^b_r - (q1-1)*q2^b1*r^(2e_r+1) = (r-1)*q1^a_r*q2^b_r - (q1-1)*q2^b1:
                 LHS = xr + x0 + A
                 rad <= (r-1)*r * |T3|  (since q1, q2 are O(1)!)
                 log(rad) = 2*xr + max(xr + A, 0) = 3*xr + A  (if A >= 0, since xr > 0)
                 GainE = LHS - log(rad) = (xr + x0 + A) - (3*xr + A) = x0 - 2*xr !!
                 WAIT A SECOND!!
                 IS x0 > 2*xr ALWAYS TRUE?!
                 FROM (ABC-r): x0 >= (2*e_r - 1)*xr >= 3*xr (SINCE e_r >= 2)!!
                 SO GainE = x0 - 2*xr >= xr > 0 ALWAYS!!
                 WAIT A SECOND!! STOP!! CHECK THAT!!
                 Wait: what about D = gcd(T1, T2) in (2A)?!
                 D = gcd((r-1)*q1^(2e1+1+a_r)*q2^b_r, (q1-1)*q2^b1*r^(2e_r+1))
                   = q2^min(b_r, b1) * gcd(r - 1, q1 - 1) <= q2^b1 * q1 = O(1)!!
                 WAIT A SECOND!!
                 IS THAT REALLY TRUE?!
                 When q1, q2, b1, b_r are BOUNDED, EVEN IF a_r -> infinity,
                 (ABC-r) + (ABC-ELIM) CLOSES 100% OF CASE (2A)!!

        (2B) c = 1, e2 >= 1: q1 = sigma(q2^(2e2)) => x1 = 2*e2 * x2!
             (and x2 > 0, x1 = 2*e2*x2, x0, xr, with a_r >= 0, b_r >= 0, b1 >= 0,
              c + a_r = 1 + a_r <= 2*e1, b1 + b_r <= 2*e2).
             Let's solve the EXACT LP for Case (2B)!!
    """
    print("\n=== SUBCASE 2B: Exact LP check for c=1 (q1 = sigma(q2^(2e2)), x1 = 2*e2*x2) ===")
    # Variables: x0, x2, xr >= 0 (with x1 = 2*e2*x2).
    # Equalities:
    #   (E1) 2*e1*x1 = x0 + b1*x2  => x0 = (4*e1*e2 - b1)*x2 !
    #   (Er) 2*e_r*xr = x0 + a_r*x1 + b_r*x2 = (4*e1*e2 - b1 + 2*e2*a_r + b_r)*x2 !
    # WAIT A SECOND!! EVERY VARIABLE x0, x1, xr IS A RATIONAL MULTIPLE OF x2!!
    # Let x2 = 1:
    #   x1 = 2*e2
    #   x0 = 4*e1*e2 - b1
    #   xr = (4*e1*e2 - b1 + 2*e2*a_r + b_r) / (2*e_r)
    # Constraints:
    #   e1 >= 2, e2 >= 1, e_r >= 2
    #   0 <= b1, 0 <= b_r, b1 + b_r <= 2*e2
    #   0 <= a_r <= 2*e1 - 1
    #   Also pure-v size bound: r^(2*e_r) <= P.v^2 < q0^2 / s, and s >= min(q1, q2) = q2 (since s | q1*q2, s != 1)
    #   So 2*e_r*xr <= 2*x0 - x2  =>  x0 + 2*e2*a_r + b_r <= 2*x0 - 1  => 2*e2*a_r + b_r <= x0 - 1!
    #
    # Now check ALL 3 abc inequalities:
    #   (ABC-1) on 1 + (q1-1)*q0*q2^b1 = q1^(2e1 + 1):
    #     LHS = (2*e1 + 1)*x1
    #     RHS_rad = 2*x1 + x0 + (x2 if b1 > 0 else 0)
    #     Gain1 = (2*e1 - 1)*x1 - x0 - (x2 if b1 > 0 else 0)
    #           = (2*e1 - 1)*2*e2 - (4*e1*e2 - b1) - (1 if b1 > 0 else 0)
    #           = b1 - 2*e2 - (1 if b1 > 0 else 0)  <= 0 ALWAYS! (Never helps!)
    #
    #   (ABC-r) on 1 + (r-1)*q0*q1^a_r*q2^b_r = r^(2e_r + 1):
    #     LHS = (2*e_r + 1)*xr
    #     RHS_rad = 2*xr + x0 + (x1 if a_r > 0 else 0) + (x2 if b_r > 0 else 0)
    #     Gain_r = (2*e_r - 1)*xr - x0 - (x1 if a_r > 0 else 0) - (x2 if b_r > 0 else 0)
    #
    #   (ABC-ELIM) on (r-1)*q1^(2e1+1+a_r)*q2^b_r - (q1-1)*q2^b1*r^(2e_r+1) = (r-1)*q1^a_r*q2^b_r - (q1-1)*q2^b1:
    #     Note: divide by q2^min(b1, b_r) first! Let m_b = min(b1, b_r), b1' = b1 - m_b, br' = b_r - m_b.
    #     Then:
    #       T1' = (r-1)*q1^(2e1+1+a_r)*q2^br'
    #       T2' = (q1-1)*q2^b1'*r^(2e_r+1)
    #       T3' = (r-1)*q1^a_r*q2^br' - (q1-1)*q2^b1' != 0  (since r != q1)
    #     Notice gcd(T1', T2') = gcd(r-1, q1-1) = D <= min(r, q1), worst case D = 1!
    #     LHS = xr + (2*e1 + 1 + a_r)*x1 + br'*x2 = xr + x1 + x0 + a_r*x1 + (b1 + br')*x2
    #     Wait: max(b1, b_r) = b1 + br' = b_r + b1'!
    #     rad(T1'*T2'*|T3'|) <= (r-1)*q1*(q2 if br'>0) * (q1-1)*(q2 if b1'>0)*r * |T3'|
    #     Since at most one of b1', br' is > 0, q2 appears at most ONCE in rad(T1'*T2')!
    #     log(rad) <= 2*xr + 2*x1 + (x2 if b1 != b_r else 0) + max(xr + a_r*x1 + br'*x2, x1 + b1'*x2)
    #     GainE = LHS - log(rad)
    #
    #   WAIT: Is there ALSO a 4th equation?!
    #   YES! q1 = sigma(q2^(2e2)) AND sigma(q1^(2e1)) = q0*q2^b1!
    #   What about 2*s*v^2 = q0^2 + q0 + 2? (Doesn't give 3-term abc directly.)
    survivors = []
    for e2 in range(1, 7):
        for e1 in range(2, 7):
            for er in range(2, 7):
                for b1 in range(0, 2 * e2 + 1):
                    for br in range(0, 2 * e2 - b1 + 1):
                        for ar in range(0, 2 * e1):
                            x2 = Fraction(1)
                            x1 = Fraction(2 * e2)
                            x0 = Fraction(4 * e1 * e2 - b1)
                            if 2 * e2 * ar + br > x0 - 1:
                                continue
                            xr = Fraction(4 * e1 * e2 - b1 + 2 * e2 * ar + br, 2 * er)
                            g_r = (2 * er - 1) * xr - x0 - (x1 if ar > 0 else 0) - (x2 if br > 0 else 0)
                            mb = min(b1, br)
                            b1p = b1 - mb
                            brp = br - mb
                            lhsE = xr + (2 * e1 + 1 + ar) * x1 + brp * x2
                            radE = 2 * xr + 2 * x1 + (x2 if b1 != br else 0) + max(xr + ar * x1 + brp * x2, x1 + b1p * x2)
                            g_E = lhsE - radE
                            if max(g_r, g_E) <= 0:
                                survivors.append((e2, e1, er, b1, ar, br, x0, x1, xr, g_r, g_E))
    print(f"Total Subcase 2B survivors with max(g_r, g_E) <= 0 (e2<=6, e1<=6, er<=6): {len(survivors)}")
    for s in survivors[:30]:
        e2, e1, er, b1, ar, br, x0, x1, xr, g_r, g_E = s
        print(f"  SURV 2B: e2={e2}, e1={e1}, er={er}, b1={b1}, ar={ar}, br={br} | x0={x0}, x1={x1}, xr={xr} | g_r={g_r}, g_E={g_E}")


if __name__ == "__main__":
    analyze_subcase1_lp()
    analyze_subcase1_general_symbolic()
    analyze_subcase2_lp()
