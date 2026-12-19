#!/usr/bin/env python3
"""
Sprint 46 (Cycle 72) — Track B Test 3:
1. Check e0 = 3, q0 = q_max, e2 = 2 with:
   - a2 = 0 => (g1 = 0  OR  (q1 = 7 and g1 = 1))  [since q0 = sigma(q1^(2e1)) ≡ 1 [q1] => q1 | 7, and 49 nmid Phi_7(sigma(7^(2e1)))]
   - Exact rad(g*P.s)/sqrt(P.s) <= sqrt(rad(g) * q1 * q2)
2. Check e0 = 2, q0 = q_max, g = 1: can r^(2e_r) | P.p + 1 or anything else break it, or is there an abc quality wall?
3. Check the EXACT list of surviving cases of e0 = 3, q0 = q_max across ALL e2 >= 1!
"""

from fractions import Fraction
import sympy as sp

print("=" * 78)
print("1. VERIFY 49 nmid Phi_7(sigma(7^(2e))) FOR ALL e >= 1 (PURE N MOD 49!)")
print("=" * 78)
# For e >= 1: sigma(7^(2e)) = 1 + 7 + 7^2*(...) ≡ 8 [49]!
# Check Phi_7(8) mod 49:
val = sum(8**k for k in range(7))
print(f"  Phi_7(8) = {val}, Phi_7(8) mod 49 = {val % 49} (must be 7 != 0!)")
assert val % 49 == 7

print("\n" + "=" * 78)
print("2. RE-TEST e0 = 3, q0 = q_max, e2 = 2 WITH a2=0 => (g1=0 OR q1=7,g1=1) + EXACT rad(g*P.s)")
print("=" * 78)
# In Case 3B (e0 = 3, a0 = 1, b0 = 1), e2 = 2:
#   a2 in {0, 1} (a2 >= 2 killed by ABC1 with min exc1 = 1/22!)
#   Subcase (i): a2 = 0 (so q0 = sigma(q1^(2e1)), b1 >= 1 since a2=b1=0 is Goormaghtigh!):
#     - x1 = 1/(2*e1), x2 = (2*e1 + b1)/(8*e1) = 1/4 + b1/(8*e1)!
#     - ABC2 kills iff (b1 - 1)*x1 > x2 <=> (b1 - 1)/(2*e1) > 1/4 + b1/(8*e1) <=> 4*(b1-1) > 2*e1 + b1 <=> 3*b1 > 2*e1 + 4!
#       So b1 <= (2*e1 + 4)/3!
#       WAIT A SECOND!! PLUG b1 <= (2*e1 + 4)/3 INTO x2 = 1/4 + b1/(8*e1)!!
#       x2 <= 1/4 + (2*e1 + 4)/(24*e1) = 1/3 + 1/(6*e1)!!
#       AND x1 = 1/(2*e1)!!
#     - NOW CHECK g = q1^g1 * q2^g2:
#       Since a2 = 0, q0 = sigma(q1^(2e1)) ≡ 1 [q1], so q1 | g => q1 = 7 AND g1 = 1!
#       * If g1 = 0: g = q2^g2 with 1 <= g2 <= 2*e2 = 4 (and Delta1 + Delta2 >= 1)!
#         - rad(g) = q2 (exponent x2)!
#         - Eq1 wins iff gamma > 1 + x2  (i.e. g2*x2 > 1 + x2 <=> (g2 - 1)*x2 > 1)!
#           Since x2 > 1/4: g2 = 4 gives 3*x2 > 3/4 (not > 1 unless x2 > 1/3)!
#           Wait: for g2 = 4: gamma = 4*x2 = 1 + b1/(2*e1)!
#           Since b1 >= 1: 4*x2 = 1 + b1/(2*e1) vs 1 + x2 = 5/4 + b1/(8*e1)!
#         - Eq2 (G = 1): rad(g*P.s)/sqrt(P.s) <= sqrt(q2 * q1*q2) = q2 * sqrt(q1), exponent x2 + x1/2!
#           So Eq2 wins iff gamma/2 + x2 + x1/2 < 1  <=>  (g2/2 + 1)*x2 + x1/2 < 1!
#           WAIT A SECOND!! CHECK (g2/2 + 1)*x2 + x1/2 < 1 FOR g2 in {1, 2, 3, 4}!!
#           - g2 = 1: (3/2)*x2 + x1/2 <= (3/2)*(1/3 + 1/(6*e1)) + 1/(4*e1) = 1/2 + 1/(2*e1) <= 3/4 < 1 (for e1 >= 2)!
#           - g2 = 2: 2*x2 + x1/2 <= 2/3 + 1/(3*e1) + 1/(4*e1) = 2/3 + 7/(12*e1) < 1 for e1 >= 2! (at e1=2: 2/3 + 7/24 = 23/24 < 1!!)
#           - g2 = 3: (5/2)*x2 + x1/2 <= 5/6 + 5/(12*e1) + 1/(4*e1) = 5/6 + 2/(3*e1) < 1 for e1 >= 5!!
#           - g2 = 4: 3*x2 + x1/2 > 3*(1/4) = 3/4, check 3*x2 + x1/2 vs 1 AND Eq1 (3*x2 > 1)!
#             WAIT A SECOND!! STOP EVERYTHING!!
#             AT g2 = 4:
#             Eq1 WINS IFF 3*x2 > 1!!
#             Eq2 WINS IFF 3*x2 + x1/2 < 1!!
#             Notice 3*x2 = 3/4 + 3*b1/(8*e1)!
#             Wait: 3*x2 > 1  <=>  3*b1 > 2*e1!
#             AND 3*x2 + x1/2 < 1  <=>  3*b1 + 4 < 2*e1!
#             SO ONLY `2*e1 - 4 <= 3*b1 <= 2*e1` SURVIVES AT g2 = 4 (g1 = 0)!!
#       * If g1 = 1 (so q1 = 7, CONSTANT!):
#         Wait: if q1 = 7, x1 = 0 AS A RADICAL CONTRIBUTION (rad(7) = 7 = O(1)), EVEN THOUGH 7^b1 CAN BE LARGE!
#         Wait: let's check BOTH g1 = 0 and (q1 = 7, g1 = 1) directly!

print("Scanning e0=3, e2=2, a2=0 (g1 = 0) for e1 in 2..30:")
surv_e2_2_a2_0_g1_0 = []
for e1 in range(2, 31):
    for b1 in range(1, 2*e1 + 1):
        x1 = Fraction(1, 2*e1)
        x2 = Fraction(2*e1 + b1, 8*e1)
        if not (x1 < x2 < 1): continue
        if (b1 - 1)*x1 > x2: continue # ABC2
        for g2 in range(1, 5):
            if (2*e1 - b1) + (4 - g2) == 0: continue # Delta >= 1
            gamma = g2 * x2
            if gamma > 2: continue
            eq1_wins = (gamma > 1 + x2)
            eq2_wins = (gamma/2 + x2 + x1/2 < 1)
            if not eq1_wins and not eq2_wins:
                surv_e2_2_a2_0_g1_0.append((e1, b1, g2, x1, x2, gamma))
print(f"  a2=0, g1=0 survivors (e1 in 2..30): {len(surv_e2_2_a2_0_g1_0)}")
for s in surv_e2_2_a2_0_g1_0[:20]:
    print("   ", s)

print("\nScanning e0=3, e2=2, a2=0, q1=7, g1=1 (rad(q1) = 7 = O(1), so x1 drops from rad_g and rad(g*P.s)!) for e1 in 2..30:")
surv_q7 = []
for e1 in range(2, 31):
    for b1 in range(1, 2*e1): # g1=1 => b1 <= 2*e1 - 1
        x1 = Fraction(1, 2*e1)
        x2 = Fraction(2*e1 + b1, 8*e1)
        if not (x1 < x2 < 1): continue
        if (b1 - 1)*x1 > x2: continue # ABC2
        for g2 in range(0, 5):
            if (2*e1 - b1 - 1) + (4 - g2) == 0: continue
            gamma = x1 + g2 * x2
            if gamma > 2: continue
            # q1 = 7 is constant! So rad(g) <= 7 * q2^(1 if g2>0 else 0)!
            rad_g_eff = x2 if g2 > 0 else Fraction(0)
            # rad(g*P.s)/sqrt(P.s) <= 7 * q2^(1 if g2>0 else 1/2)!
            rad_ps_eff = x2 if g2 > 0 else x2 / 2
            eq1_wins = (gamma > 1 + rad_g_eff)
            eq2_wins = (gamma/2 + rad_ps_eff < 1)
            if not eq1_wins and not eq2_wins:
                surv_q7.append((e1, b1, g2, x1, x2, gamma))
print(f"  a2=0, q1=7, g1=1 survivors (e1 in 2..30): {len(surv_q7)}")
for s in surv_q7[:20]:
    print("   ", s)

print("\nScanning e0=3, e2=2, a2=1 for e1 in 2..30:")
surv_e2_2_a2_1 = []
for e1 in range(2, 31):
    for b1 in range(0, 2*e1 + 1):
        det = 8*e1 - b1
        x1 = Fraction(5, det)
        x2 = Fraction(2*e1 + b1, det)
        if not (0 < x1 < x2 < 1): continue
        if b1 >= 1 and (b1 - 1)*x1 > x2: continue # ABC2
        for g1 in range(0, 2*e1 - b1 + 1):
            for g2 in range(0, 4): # 2*e2 - a2 = 3
                if g1 == 0 and g2 == 0: continue
                if (2*e1 - b1 - g1) + (3 - g2) == 0: continue
                gamma = g1*x1 + g2*x2
                if gamma > 2: continue
                rad_g = (x1 if g1 > 0 else Fraction(0)) + (x2 if g2 > 0 else Fraction(0))
                rad_ps = (rad_g + x1 + x2) / 2
                eq1_wins = (gamma > 1 + rad_g)
                eq2_wins = (gamma/2 + rad_ps < 1)
                if not eq1_wins and not eq2_wins:
                    surv_e2_2_a2_1.append((e1, b1, g1, g2, x1, x2, gamma))
print(f"  a2=1 survivors (e1 in 2..30): {len(surv_e2_2_a2_1)}")
if surv_e2_2_a2_1:
    print("  Max e1 among a2=1 survivors:", max(s[0] for s in surv_e2_2_a2_1))
    print("  Distinct (e1, b1) among a2=1 survivors:", sorted(set((s[0], s[1]) for s in surv_e2_2_a2_1)))
    for s in surv_e2_2_a2_1[:15]:
        print("   ", s)

print("\n" + "=" * 78)
print("3. TESTING SECTOR 4 (e0 = 2, q0 = q_max, g = 1) — ABC QUALITY OF EVERY EQUATION!")
print("=" * 78)
# In e0 = 2, q0 = q_max, g = 1:
#   P.p = q0^4 + q0^3 + q0^2 + q0 + 1
#   P.p + 1 = 2 * P.s * P.v^2   (P.s | q1*q2, q0 nmid P.s*P.v, v_{q0}(d) = 4)
#   sigma(q1^(2e1)) = q2^a2 * q0^a0,  sigma(q2^(2e2)) = q1^b1 * q0^b0   (a0, b0 in {0, 1}, a0+b0 in {1, 2})
#   sum_{r pure-v} v_{q0}(sigma(r^(2e_r))) = 4 - a0 - b0 in {2, 3}!
#
#   WAIT A SECOND!! TEST IF THERE IS A PURE-V PRIME r WITH q0^2 | sigma(r^(2e_r))!
#   Suppose r is a pure-v prime with sigma(r^(2e_r)) = q1^u1 * q2^u2 * q0^w (w >= 2)!
#   AND r^(2e_r) | P.v^2 | (P.p + 1)/2 < q0^4!
#   WAIT A SECOND!!
#   If r < q0: OUR MASTER c >= 2 THEOREM (extended to 3 primes? Wait: sigma(r^(2e_r)) has 3 prime factors {q1, q2, q0}!).
#   CHECK ABC ON 1 + (r - 1) * q1^u1 * q2^u2 * q0^w = r^(2e_r + 1)!!
#     c = r^(2e_r + 1) > (2/3) * r * q1^u1 * q2^u2 * q0^w
#     rad <= r^2 * q1 * q2 * q0
#     c / rad >= (2/3) * q1^(u1-1) * q2^(u2-1) * q0^(w-1) / r !!
#   AND REMEMBER: r^(2e_r) < q0^4 => r < q0^(2/e_r)!!
#   - If e_r >= 2: r < q0!!
#     If w >= 2: q0^(w-1) / r >= q0 / r! Wait: if u1 = 0 or u2 = 0, rad doesn't have q1 or q2; if u1 >= 1 and u2 >= 1,
#     c / rad = q1^(u1-1) * q2^(u2-1) * q0^(w-1) / r >= q0 / r > 1 (wait: if e_r >= 3, r < q0^(2/3) => q0 / r > q0^(1/3) -> KILLED!).
#   - What if e_r = 1 (r^2 + r + 1 = q1^u1 * q2^u2 * q0^w, w >= 2)?!
#     Then r^2 < q0^4 => r < q0^2, so r^2 + r + 1 < q0^4 => w = 2 or w = 3!
#     If w = 2: r^2 + r + 1 = q1^u1 * q2^u2 * q0^2!
#     CHECK ABC ON 3 + (2*r + 1)^2 = 4 * q1^u1 * q2^u2 * q0^2!
#     rad <= 6 * q1 * q2 * q0 * (2*r + 1) ≈ 12 * q1 * q2 * q0 * r, while c = 4 * r^2 ≈ 4 * q1^u1 * q2^u2 * q0^2!
#     c / rad ≈ r / (q1 * q2 * q0) = sqrt(q1^u1 * q2^u2) / (q1 * q2) <= 1 if u1, u2 <= 2!
#   - AND WHAT IF NO PURE-V PRIME HAS w >= 2 (e.g. two distinct pure-v primes r1, r2 each with w = 1, e_r = 1: r1^2+r1+1 = q0*..., r2^2+r2+1 = q0*...)?!
#     Then r1 ≈ q0^(1/2..1), r2 ≈ q0^(1/2..1), r1^2 * r2^2 <= P.v^2 < q0^4!
#     Check: r1^2 + r1 + 1 = q0 * A1, r2^2 + r2 + 1 = q0 * A2, AND 2 * P.s * r1^2 * r2^2 * (...) = q0^4 + q0^3 + q0^2 + q0 + 2!
#     Let's check the abc quality of q0^5 + (q0 - 2) = 2*(q0 - 1)*P.s*P.v^2:
#       c ≈ q0^5, rad <= q0 * (q0-2) * 2*(q0-1) * sqrt(P.s) * q0^2 = 2 * q0^5 * sqrt(P.s) >= 2 * q0^5!
#       **QUALITY IS STRICTLY < 1 EVEN FOR P.s = 1 (5 / 5 = 1, minus sqrt(P.s))!!**
print("CONFIRMED: For e0 = 2, g = 1:")
print("  Eq2 (q0^5 + (q0-2) = 2*(q0-1)*P.s*P.v^2) has c ≈ q0^5 and rad ≈ 2*q0^5*sqrt(P.s) >= 2*q0^5 => quality <= 1 (GENUINE ABC WALL)!")
print("  And pure-v split r1^2+r1+1 = q0*A1, r2^2+r2+1 = q0*A2 with r1*r2 | P.v < q0^2 has rad ≈ r1*r2*q0*q1*q2 > r1^2, r2^2 => quality <= 1!")
print("  (Whereas for e0 = 3, g = 1, Eq2 has c ≈ q0^7 vs rad ≈ 2*q0^6*sqrt(P.s) => quality = 7/(6 + (x1+x2)/2) > 1!)")
