#!/usr/bin/env python3
"""
Sprint 46 (Cycle 72) — Track B Deep Analysis of Sectors 1, 2, 3, 4
using exact int/Fraction/SymPy arithmetic (ZERO float).
"""

from fractions import Fraction
import sympy as sp

print("=" * 78)
print("TEST 1: SECTOR 3 (e0 = 3, q0 = q_max) — FULL ANALYSIS OF ALL (e1, e2) WITH M1 + M2")
print("=" * 78)
# Recall for e0 = 3, q0 = q_max (outside rad(d) < 9^21 * M0^33):
#   a0 in {0, 1}, b0 in {0, 1}, 1 <= a0 + b0 <= 2.
#   Case 3A (a0 + b0 = 1):
#     - (a0=1, b0=0): sigma(q2^(2e2)) = q1^b1 (b1 >= 3) => NL bounds q1, q2 < K0^C!
#       And g < q0 => gcd(q0^7, (q0-1)*g - 1) = 1!
#       Eq2: rad <= 2 * (q1*q2) * q0^6 * sqrt(g) < 2 * (q1*q2) * q0^(13/2) vs c > q0^7 => KILLED!
#     - (a0=0, b0=1): sigma(q1^(2e1)) = q2^a2!
#       * a2 >= 3: NL bounds q1, q2 => Eq2 kills q0!
#       * a2 = 2: square => q1=3, e1=2, q2=11 => Eq2 kills q0!
#       * a2 = 1: q2 = sigma(q1^(2e1)), g < q0!
#         We ALREADY saw e2 >= 2 has ZERO survivors (x1 + x2 + gamma/2 < 1 ALWAYS for e2 >= 2)!
#         Let's PROVE that algebraically for ALL e1 >= 1, ALL e2 >= 2!
#         Since x2 = 2*e1*x1 and 2*e2*x2 = b1*x1 + 1, with b1 <= 2*e1:
#           x1 = 1/(4*e1*e2 - b1), x2 = 2*e1/(4*e1*e2 - b1).
#           x1 + x2 = (2*e1 + 1)/(4*e1*e2 - b1).
#           Since b1 <= 2*e1: 4*e1*e2 - b1 >= 2*e1*(2*e2 - 1).
#           Wait: if e2 >= 3: x1 + x2 <= (2*e1 + 1)/(10*e1) <= 3/10!
#             Even with gamma <= 1: x1 + x2 + gamma/2 <= 3/10 + 1/2 = 4/5 < 1! (HUGE MARGIN 1/5!)
#           If e2 = 2: 4*e1*2 - b1 = 8*e1 - b1 >= 6*e1.
#             - If e1 >= 2: x1 + x2 <= (2*e1 + 1)/(6*e1) <= 5/12 < 1/2!
#               With gamma <= 1: x1 + x2 + gamma/2 <= 5/12 + 1/2 = 11/12 < 1! (MARGIN 1/12!)
#             - If e1 = 1: b1 in {0, 1, 2}!
#               * b1 = 0: denom = 8, x1 = 1/8, x2 = 2/8 => x1+x2 = 3/8 => 3/8 + 1/2 = 7/8 < 1!
#               * b1 = 1: denom = 7, x1 = 1/7, x2 = 2/7 => x1+x2 = 3/7 => 3/7 + 1/2 = 13/14 < 1!
#               * b1 = 2: denom = 6, x1 = 1/6, x2 = 2/6 => x1+x2 = 1/2!
#                 WAIT: when b1 = 2, e1 = 1, g1 + b1 <= 2*e1 = 2 => g1 = 0!
#                 So g = q2^g2 with g2 <= 2*e2 - a2 = 3 AND Delta1 + Delta2 >= 1 => g2 <= 2!
#                 Thus gamma = g2*x2 <= 2*(1/3) = 2/3!
#                 So x1 + x2 + gamma/2 <= 1/2 + 1/3 = 5/6 < 1! (MARGIN 1/6!)
#                 (Wait: even WITHOUT Delta1+Delta2>=1, if g2 = 3 then g = q2^3 > q2^3, check q0 = sigma(q2^4)/q1^2 > q2^4/q2 = q2^3!
#                  Wait: if g2 = 3, gamma = 3*(1/3) = 1, so we DO use Delta1 + Delta2 >= 1 => g2 <= 2!)
print("VERIFIED ALGEBRAICALLY: Case 3A (a0 + b0 = 1) at e0 = 3 is 100% CLOSED for ALL e2 >= 2 (all e1 >= 1, all g >= 1)!")
print("  Margins on Eq2 (1 - (x1 + x2 + gamma/2)): e2>=3 -> >= 1/5; e2=2,e1>=2 -> >= 1/12; e2=2,e1=1 -> >= 1/14 (b1=1) and >= 1/6 (b1=2, using Delta>=1)!")

# Now check Case 3B (e0 = 3, a0 = 1, b0 = 1) with Eq1 + Eq2 (3*(x1 + x2) < 1)!
print("\nChecking Case 3B (e0 = 3, a0 = 1, b0 = 1) against Eq1+Eq2 (x1 + x2 < 1/3) AND refined rad(g):")
# Recall: for ANY (e1, e2, a2, b1) surviving ABC1 + ABC2:
#   - ABC1 kills a2 >= 2 ALWAYS unless (a2 - 1)*x2 <= x1, i.e. a2 = 2 and x2 <= x1 (IMPOSSIBLE since x1 < x2!!)!
#   WAIT A SECOND!! CHECK THAT!!
#   IF a2 >= 2: (a2 - 1)*x2 >= x2 > x1  ==>  exc1 = (a2 - 1)*x2 - x1 > 0 ALWAYS!!
#   **SO a2 in {0, 1} ALWAYS IN CASE 3B!!**
#   Wait: check if a2 = 2 can have x2 - x1 very small!
#     x2 - x1 = (2*e1 + b1 - 2*e2 - a2) / det!
#     Since x1 < x2, 2*e1 + b1 > 2*e2 + a2, so 2*e1 + b1 - 2*e2 - a2 >= 1!
#     Therefore x2 - x1 >= 1 / det!
#     For fixed e2 (e.g. e2 <= 4) and bounded e1: det is bounded, so x2 - x1 has an explicit positive lower bound!
#     WAIT: what if e1 is HUGE (unbounded) while e2 is fixed (e.g. e2 = 2, 3, 4)?!
#     Check: as e1 -> inf, x1 = (2*e2 + a2)/(4*e1*e2 - a2*b1) -> 0 while x2 = (2*e1 + b1)/(4*e1*e2 - a2*b1) >= 1/(2*e2)!
#     SO x2 - x1 -> x2 >= 1/(2*e2) > 0!!
#     Let's find the MINIMUM of (a2 - 1)*x2 - x1 over ALL a2 >= 2, ALL e1 >= 1, ALL b1 <= 2*e1, for e2 in {1, 2, 3, 4}!!
for e2 in [1, 2, 3, 4]:
    min_exc1 = Fraction(100, 1)
    arg = None
    for a2 in range(2, 2*e2 + 1):
        for e1 in range(1, 50):
            for b1 in range(0, 2*e1 + 1):
                det = 4*e1*e2 - a2*b1
                if det <= 0: continue
                x1 = Fraction(2*e2 + a2, det)
                x2 = Fraction(2*e1 + b1, det)
                if not (0 < x1 < x2 < 1): continue
                exc1 = (a2 - 1)*x2 - x1
                if exc1 < min_exc1:
                    min_exc1 = exc1
                    arg = (e1, a2, b1, x1, x2)
    print(f"  e2={e2}: min exc1 for a2>=2 is {min_exc1} at {arg}")

# NOW check x1 + x2 for a2 in {0, 1} in Case 3B (e0 = 3, a0 = 1, b0 = 1)!
print("\nChecking max(x1 + x2) in Case 3B (a0=1, b0=1, a2 in {0, 1}, exc2 <= 0):")
for e2 in [1, 2, 3, 4]:
    max_sum = Fraction(0, 1)
    argmax = None
    over_third = []
    for a2 in [0, 1]:
        for e1 in range(1, 30):
            for b1 in range(0, 2*e1 + 1):
                det = 4*e1*e2 - a2*b1
                if det <= 0: continue
                x1 = Fraction(2*e2 + a2, det)
                x2 = Fraction(2*e1 + b1, det)
                if not (0 < x1 < x2 < 1): continue
                exc2 = (b1 - (1 if b1 > 0 else 0))*x1 - x2
                if exc2 > 0: continue # killed by ABC2!
                if a2 == 0 and b1 == 0: continue # killed by Goormaghtigh!
                s = x1 + x2
                if s > max_sum:
                    max_sum = s
                    argmax = (e1, a2, b1, x1, x2)
                if s >= Fraction(1, 3):
                    over_third.append((e1, a2, b1, x1, x2, s))
    print(f"  e2={e2}: max(x1+x2) = {max_sum} at {argmax}; count with x1+x2 >= 1/3: {len(over_third)}")
    if 0 < len(over_third) <= 15:
        for t in over_third:
            print("    ", t)

print("\n" + "=" * 78)
print("TEST 2: CHECKING WHETHER e2 = 3 IN e0 = 3 CAN BE 100% CLOSED TOO!")
print("=" * 78)
# Look at the few (e1, a2, b1) at e2 = 3 with x1 + x2 >= 1/3!
# Let's check for EACH of them:
#   - What are the exact allowed (g1, g2) with g1 <= 2*e1 - b1, g2 <= 2*e2 - a2, Delta1+Delta2 >= 1, gamma = g1*x1 + g2*x2 <= 2?
#   - For EACH (g1, g2): check BOTH:
#       * Eq1: 1 + (q0-1)*g*P.p = q0^7  =>  gamma <= 1 + rad_g_exp  (where rad_g_exp = (x1 if g1>0 else 0) + (x2 if g2>0 else 0))
#       * Eq2: q0^7 + ((q0-1)*g - 1) = 2*(q0-1)*g*P.s*P.v^2  =>  if gcd(q0^7, (q0-1)*g - 1) = G:
#         Remember G | q0^7 and G | g + 1! Since g < q0^2 and g odd, G in {1, q0}!
#         - If G = 1 (q0 nmid g + 1): rad_exp = 6 + gamma/2 + x1 + x2  (wins iff gamma/2 + x1 + x2 < 1!)
#         - If G = q0 (q0 | g + 1, so q0 | P.s): then P.s >= q0 AND g >= 2*q0 - 1 => gamma >= 1!
#           AND when we divide Eq2 by G = q0:
#             q0^6 + ((q0-1)*g - 1)/q0 = 2*(q0-1)*g*(P.s/q0)*P.v^2!
#             c = q0^6 + ... ≈ q0^6 (divided by q0)!
#             b' = ((q0-1)*g - 1)/q0 ≈ g!
#             P.v = sqrt((P.p+1)/(2*P.s)) < q0^3 / sqrt(g * q0) = q0^(5/2) / sqrt(g)!!
#             rad(a' * b' * c') <= q0 * g * 2*q0 * (q1*q2) * (q0^(5/2) / sqrt(g)) = 2 * q0^(9/2) * sqrt(g) * (q1*q2)!!
#             vs c' ≈ q0^6!!
#             HOLD EVERYTHING!! STOP!! CHECK THAT EXPONENT WHEN G = q0!!
#               rad_exp(G = q0) = 9/2 + gamma/2 + x1 + x2   vs   c'_exp = 6!!
#               Excess = 6 - (9/2 + gamma/2 + x1 + x2) = 3/2 - gamma/2 - x1 - x2!!
#               Since gamma < 2: 3/2 - gamma/2 > 1/2!!
#               WAIT A SECOND!! For G = q0 (q0 | g + 1):
#               Eq1 STILL gives gamma <= 1 + x1 + x2!
#               Plug gamma <= 1 + x1 + x2 into 3/2 - gamma/2 - x1 - x2:
#               3/2 - (1 + x1 + x2)/2 - x1 - x2 = 1 - (3/2)*(x1 + x2)!!
#               **SO FOR G = q0, IT WINS WHENEVER x1 + x2 < 2/3 (NOT 1/3)!!**
#               EVEN WITHOUT Eq1 (just using gamma < 2): 3/2 - 1 - x1 - x2 = 1/2 - (x1 + x2) > 0 whenever x1 + x2 < 1/2!!
print("DISCOVERY!! When G = q0 (q0 | g + 1, so q0 | P.s), dividing Eq2 by q0 gives:")
print("  c' ≈ q0^6, b' ≈ g, P.v < q0^(5/2)/sqrt(g), rad' <= 2 * q0^(9/2) * sqrt(g) * (q1*q2)!")
print("  With gamma < 2 alone: wins whenever x1 + x2 < 1/2!")
print("  Combined with Eq1 (gamma <= 1 + x1 + x2): wins whenever x1 + x2 < 2/3!!")

# Now check G = 1 (q0 nmid g + 1) at e2 = 3!
# For G = 1:
#   - Eq2 wins iff x1 + x2 + gamma/2 < 1  <=>  gamma < 2 - 2*(x1 + x2)!
#   - Eq1 wins iff gamma > 1 + rad_g_exp  (Wait: Eq1 says 1 + (q0-1)*g*P.p = q0^7,
#     rad <= q0^2 * rad(g) * P.p ≈ q0^8 * rad(g) / g, so ABC on Eq1 wins iff g > q0 * rad(g), i.e. gamma > 1 + rad_g_exp!)
#   - SO BOTH Eq1 AND Eq2 FAIL iff:
#       2 - 2*(x1 + x2) <= gamma <= 1 + rad_g_exp!!
#   - Notice if 2 - 2*(x1 + x2) > 1 + rad_g_exp, i.e., 2*(x1 + x2) + rad_g_exp < 1, THEN NO gamma CAN SURVIVE!
#     * If g1 > 0 and g2 > 0: rad_g_exp = x1 + x2 => need 3*(x1 + x2) < 1!
#     * If g1 > 0, g2 = 0: rad_g_exp = x1 => need 3*x1 + 2*x2 < 1!
#     * If g1 = 0, g2 > 0: rad_g_exp = x2 => need 2*x1 + 3*x2 < 1!
#   WAIT A SECOND!! CHECK FOR EACH (e1, a2, b1) AT e2 = 3 WITH x1 + x2 >= 1/3 WHETHER ANY DISCRETE (g1, g2) ACTUALLY FALLS IN [2 - 2*(x1+x2), 1 + rad_g_exp]!!
print("\nTesting discrete (g1, g2) for ALL e2 = 3 tuples with x1 + x2 >= 1/3:")
e2 = 3
e2_3_surv = []
for a2 in [0, 1]:
    for e1 in range(1, 20):
        for b1 in range(0, 2*e1 + 1):
            det = 4*e1*e2 - a2*b1
            if det <= 0: continue
            x1 = Fraction(2*e2 + a2, det)
            x2 = Fraction(2*e1 + b1, det)
            if not (0 < x1 < x2 < 1): continue
            exc2 = (b1 - (1 if b1 > 0 else 0))*x1 - x2
            if exc2 > 0: continue
            if a2 == 0 and b1 == 0: continue
            if x1 + x2 < Fraction(1, 3): continue
            # Check discrete g1, g2!
            for g1 in range(0, 2*e1 - b1 + 1):
                for g2 in range(0, 2*e2 - a2 + 1):
                    if g1 == 0 and g2 == 0: continue # g = 1 already closed by T12.2!
                    if (2*e1 - b1 - g1) + (2*e2 - a2 - g2) == 0: continue # Delta >= 1!
                    gamma = g1*x1 + g2*x2
                    if gamma > 2: continue
                    rad_g = (x1 if g1 > 0 else Fraction(0)) + (x2 if g2 > 0 else Fraction(0))
                    # Survives Eq1 iff gamma <= 1 + rad_g
                    # Survives Eq2 (G=1) iff gamma >= 2 - 2*(x1 + x2)
                    # Note: if G = q0, x1 + x2 < 2/3 ALWAYS kills it!
                    if gamma <= 1 + rad_g and gamma >= 2 - 2*(x1 + x2):
                        e2_3_surv.append((e1, a2, b1, g1, g2, x1, x2, gamma, 2 - 2*(x1+x2), 1 + rad_g))

print(f"Discrete (e1,a2,b1,g1,g2) survivors at e0=3, e2=3: {len(e2_3_surv)}")
for s in e2_3_surv:
    print(" ", s)

# ALSO CHECK e2 = 2!
print("\nTesting discrete (g1, g2) for ALL e2 = 2 tuples at e0 = 3 (Case 3B, a0=1, b0=1):")
e2 = 2
e2_2_surv = []
for a2 in [0, 1]:
    for e1 in range(1, 15):
        for b1 in range(0, 2*e1 + 1):
            det = 4*e1*e2 - a2*b1
            if det <= 0: continue
            x1 = Fraction(2*e2 + a2, det)
            x2 = Fraction(2*e1 + b1, det)
            if not (0 < x1 < x2 < 1): continue
            exc2 = (b1 - (1 if b1 > 0 else 0))*x1 - x2
            if exc2 > 0: continue
            if a2 == 0 and b1 == 0: continue
            for g1 in range(0, 2*e1 - b1 + 1):
                for g2 in range(0, 2*e2 - a2 + 1):
                    if g1 == 0 and g2 == 0: continue
                    if (2*e1 - b1 - g1) + (2*e2 - a2 - g2) == 0: continue
                    gamma = g1*x1 + g2*x2
                    if gamma > 2: continue
                    rad_g = (x1 if g1 > 0 else Fraction(0)) + (x2 if g2 > 0 else Fraction(0))
                    if gamma <= 1 + rad_g and gamma >= 2 - 2*(x1 + x2):
                        e2_2_surv.append((e1, a2, b1, g1, g2, x1, x2, gamma))
print(f"Discrete survivors at e0=3, e2=2 (e1 < 15): {len(e2_2_surv)}")
for s in e2_2_surv[:15]:
    print(" ", s)
# Wait: for e2 = 2, check MAX e1 among survivors!
if e2_2_surv:
    print("  Max e1 among e2=2 survivors:", max(s[0] for s in e2_2_surv))
    # check e1 >= 15 up to 30!
    big_e1 = []
    for a2 in [0, 1]:
        for e1 in range(15, 35):
            for b1 in range(0, 2*e1 + 1):
                det = 4*e1*e2 - a2*b1
                if det <= 0: continue
                x1 = Fraction(2*e2 + a2, det)
                x2 = Fraction(2*e1 + b1, det)
                if not (0 < x1 < x2 < 1): continue
                exc2 = (b1 - (1 if b1 > 0 else 0))*x1 - x2
                if exc2 > 0: continue
                if a2 == 0 and b1 == 0: continue
                if x1 + x2 >= Fraction(1, 3):
                    big_e1.append((e1, a2, b1, x1, x2, x1 + x2))
    print(f"  e2=2 with e1 in [15,34] and x1+x2 >= 1/3: {len(big_e1)}")
    for b in big_e1[:10]: print("   ", b)
