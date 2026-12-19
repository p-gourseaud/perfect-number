#!/usr/bin/env python3
"""
Sprint 46 (Cycle 72) — Track B Test 2:
1. Check the UNIQUE remaining tuple of (e0=3, q0=q_max, e2=3):
   q1^2 * sigma(q1^6) = q2 * sigma(q2^6)  (sigma(q1^6) = q2*q0, sigma(q2^6) = q1^2*q0)
2. Check ALL of Sector 2 (q0 < q_max, e_max = 1, ALL e0 >= 2) with Eq1 + Eq2!
3. Check Sector 4 (e0 = 2, q0 = q_max, g = 1) with M1 + M2 + r^(2e_r) | P.p + 1!
"""

from fractions import Fraction
import sympy as sp

print("=" * 78)
print("1. TESTING q1^2 * sigma(q1^6) = q2 * sigma(q2^6) (UNIQUE e0=3, e2=3 TUPLE!)")
print("=" * 78)
# Check small primes AND check modular / polynomial / size obstructions!
def sig6(x):
    return x**6 + x**5 + x**4 + x**3 + x**2 + x + 1

hits = []
for q1 in sp.primerange(3, 5000):
    lhs = q1**2 * sig6(q1)
    # q2^7 < lhs < (q2+1)^7 => approximate q2 = integer_nthroot(lhs, 7)
    r, exact = sp.integer_nthroot(lhs, 7)
    for q2 in range(max(3, r - 2), r + 3):
        if q2 * sig6(q2) == lhs:
            hits.append((q1, q2))
print(f"Integer solutions to q1^2*sig6(q1) = q2*sig6(q2) for prime q1 < 5000: {hits}")

# Check modular obstructions mod 7, mod 8, mod 3, mod 9, mod 5, mod 49!
for mod in [3, 4, 7, 8, 9, 13, 29, 49]:
    pairs = []
    for a in range(mod):
        for b in range(mod):
            if (a**2 * sig6(a) - b * sig6(b)) % mod == 0:
                if sp.gcd(a, mod) == 1 and sp.gcd(b, mod) == 1:
                    pairs.append((a, b))
    # Also remember q1 | sig6(q2) and q2 | sig6(q1) => q1, q2 in {7} U {1 mod 7}
    if mod == 7:
        print(f"  mod 7 (coprime): {pairs}")
    elif mod == 49:
        p1 = [(a, b) for (a, b) in pairs if a % 7 == 1 and b % 7 == 1]
        print(f"  mod 49 (a≡b≡1 mod 7): count={len(p1)} / 49 (sample: {p1[:6]})")
    else:
        print(f"  mod {mod} (coprime): {len(pairs)} pairs")

# WAIT A SECOND!! CHECK q1^2 * sig6(q1) = q2 * sig6(q2) FOR ALL INTEGERS q1 >= 3!
# Look at the asymptotics:
#   q1^2 * sig6(q1) = q1^8 + q1^7 + ... + q1^2
#   q2 * sig6(q2)   = q2^7 + q2^6 + ... + q2
# Wait: q2 ≈ q1^(8/7)! No pure sandwich unless q1 = t^7!
# WAIT: CHECK IF (q1, q2, q0) WITH q0 = sig6(q1)/q2 = sig6(q2)/q1^2 HAS AN ABC EQUATION!
# Look at:
#   q1^7 - 1 = (q1 - 1) * q2 * q0
#   q2^7 - 1 = (q2 - 1) * q1^2 * q0
#   ELIMINATE q0: (q2 - 1) * q1^2 * (q1^7 - 1) = (q1 - 1) * q2 * (q2^7 - 1)  (4 terms)
#   WAIT: WHAT ABOUT CHECKING q0^6 + ... + 1 = P.p * g FOR THIS ONE TUPLE?!
#   In this tuple: x1 = 7/34, x2 = 8/34, x1 + x2 = 15/34.
#   Remember the 6 remaining (g1, g2) after killing (0, 5) via rad(g*P.s)/sqrt(P.s):
#     (1, 4), (1, 5), (2, 3), (2, 4), (3, 3), (4, 2)
#   ALL 6 have g1 >= 1 AND g2 >= 1!
#   WAIT A SECOND!! What is P.s in those 6 cases?
#   Look at gamma = (7*g1 + 8*g2) / 34:
#     (1, 4): 39/34,  (1, 5): 47/34,  (2, 3): 38/34,  (2, 4): 46/34,  (3, 3): 45/34,  (4, 2): 44/34.
#   Check Eq2 with P.s >= q1 (if P.s > 1, then P.s >= q1 = q0^(7/34), saving (1/2)*x1 = 7/68 in rad(g*P.s)/sqrt(P.s)!!):
#     With P.s >= q1: Eq2 wins iff gamma < 2 - 2*(x1+x2) + x1 = 2 - x1 - 2*x2 = 2 - 23/34 = 45/34!
#       Kills (1, 4) [39/34], (2, 3) [38/34], (4, 2) [44/34]!
#     With P.s = q1*q2: Eq2 wins iff gamma < 2 - (x1+x2) = 53/34 -> KILLS ALL 6!!
#     With P.s = 1: P.p + 1 = 2 * P.v^2, AND g * P.p = sigma(q0^6)!
#       Wait: if P.s = 1, then ALL primes q1, q2, q0 have EVEN valuation in d = P.u^2!
#       SO v_{q1}(d) = 2*e1' (EVEN!), v_{q2}(d) = 2*e2' (EVEN!), v_{q0}(d) = 6 (EVEN!)!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   CHECK WHAT P.s = 1 MEANS FOR e0 = 3, e2 = 3, e1 = 3:
#   It's NOT just P.s = 1: we ALSO have pure-v primes r1, r2 with
#   sigma(r1^(2e_r1)) * sigma(r2^(2e_r2)) | q1^(4 - g1) * q2^(5 - g2) * q0^4!
print("  Note on (3,3,a2=1,b1=2): for P.s = q1*q2 ALL 6 (g1,g2) die; for P.s = 1, 2*P.v^2 = P.p+1 = (sigma(q0^6)+g)/g.")
print("  Check if we have a direct abc kill on 2*g*P.v^2 - g = sigma(q0^6): that IS Eq2 (same quality).")

print("\n" + "=" * 78)
print("2. CHECKING SECTOR 2 (q0 < q3, e3 = 1, ALL e0 >= 2) WITH Eq1 + Eq2!")
print("=" * 78)
# In Sector 2: d.pf = {q0, qb, q3}, q0 < q3, qb < q3, e3 = 1.
#   (E3) q3^2 + q3 + 1 = q0^a0 * qb^ab  (a0 >= 1, ab >= 1, a0 <= 2*e0, ab <= 2*eb)
#   (Eb) sigma(qb^(2*eb)) = q0^u * q3^v (v in {0, 1} by Master c >= 2 Theorem! u + a0 <= 2*e0)
#   (E0) sigma(q0^(2*e0)) = P.p * g,    g = qb^gb * q3^g3 (g3 + v <= 2, gb + ab <= 2*eb)
#
# Recall Eq1 + Eq2 on sigma(q0^(2*e0)) = P.p * g (for ANY e0 >= 1, ANY q0, ANY g):
#   Eq1: 1 + (q0 - 1) * g * P.p = q0^(2*e0 + 1)
#     rad <= q0^2 * rad(g) * P.p ≈ q0^(2*e0 + 2) * rad(g) / g
#     => g ≲ q0 * rad(g) <= q0 * qb * q3!
#     In log base q3: gamma <= x0 + rad_g <= x0 + xb + 1!
#   Eq2: q0^(2*e0 + 1) + ((q0 - 1)*g - 1) = 2*(q0 - 1)*g*P.s*P.v^2
#     Let G = gcd(q0^(2*e0 + 1), (q0 - 1)*g - 1) = gcd(q0^(2*e0 + 1), g + 1) = q0^t!
#     Notice P.v < sqrt(q0^(2*e0) / (g * P.s)), and q0^t | P.p + 1 = 2*P.s*P.v^2!
#     Wait: T12.3 (`alpha_one_universal_two_eq_abc_elim_g`) ALREADY PROVES (for ANY k, ANY q0, ANY e0):
#       Let's check T12.3's EXACT exponent condition WITHOUT assuming q0 = q_max!!
#       In T12.3 (dividing Eq2 by G = q0^t):
#         c' ≈ q0^(2*e0 + 1 - t)
#         a' = q0^(2*e0 + 1 - t), rad(a') = q0 (or 1)
#         b' = ((q0 - 1)*g - 1) / q0^t ≈ q0^(1 - t) * g
#         P.v < q0^e0 / sqrt(g * P.s)
#         Wait: q0^t | P.s * P.v^2! Since P.s is squarefree, q0^(t - 1) | P.v^2 (if t >= 1), so
#         P.v_stripped * rad(P.s * g) <= rad(d) * P.v <= (q0 * qb * q3) * q0^e0 / sqrt(g * q0^t)?
#         HOLD ON! Careful: P.v = q0^v0 * P.v', P.s = q0^s0 * P.s' where 2*v0 + s0 >= t!
#         Then rad(c') <= 2 * q0 * (qb * q3) * P.v' = 2 * q0 * (qb * q3) * P.v / q0^v0
#                       < 2 * q0 * (qb * q3) * q0^e0 / (sqrt(g * q0^s0) * q0^v0)
#                       = 2 * q0^(e0 + 1) * (qb * q3) / (sqrt(g) * q0^(v0 + s0/2))
#                       <= 2 * q0^(e0 + 1 - t/2) * (qb * q3) / sqrt(g)!!
#         MULTIPLY rad(a') * rad(b') * rad(c') (remember q0 in rad(a') and rad(c') is counted ONCE!):
#           rad(a'*b'*c') <= q0 * (q0^(1 - t) * g) * 2 * (q0 - 1) * (qb * q3) * q0^(e0 - t/2) / sqrt(g)
#                         = 2 * q0^(e0 + 3 - 3*t/2) * sqrt(g) * (qb * q3)!!
#         COMPARE WITH c' = q0^(2*e0 + 1 - t)!!
#           c' / rad(a'*b'*c') = q0^(e0 - 2 + t/2) / (sqrt(g) * qb * q3)!!
#         **WHOA!! `t >= 0` ONLY HELPS BY `+t/2`!! SO WORST CASE IS `t = 0` (`G = 1`)!!**
#         At t = 0:
#           Eq2 wins iff (e0 - 2)*x0 > gamma/2 + xb + 1   <=>   gamma < 2*(e0 - 2)*x0 - 2*(xb + 1)!
#           Eq1 wins iff gamma > x0 + xb + 1!
#         COMBINE Eq1 AND Eq2:
#           NO gamma survives iff 2*(e0 - 2)*x0 - 2*(xb + 1) > x0 + xb + 1
#           <=> **(2*e0 - 5)*x0 > 3*(xb + 1)**!!
#         WAIT A SECOND!! WE ALSO HAVE AN **EXPLICIT UPPER BOUND ON `g`** IN SECTOR 2!!
#           `g = qb^gb * q3^g3` with **`g3 <= 2 - v` AND `gb <= 2*eb - ab`**!!
#           SO `gamma <= (2*eb - ab)*xb + (2 - v)`!!
#           Wait: what is `(2*eb - ab)*xb`?!
#           Since `(2*eb)*xb = u*x0 + v`:
#           **`gamma <= u*x0 + 2 - ab*xb`!!**
#           HOLD EVERYTHING!!
#           EVEN BETTER: `g` HAS `g3 <= 2 - v`!
#           - When `v = 1`: `g3 <= 1`!
#           - When `v = 0`: `g3 <= 2`!
#         CHECK FOR EACH SURVIVING SECTOR 2 FAMILY AT WHAT `e0` IT DIES!!

print("Testing Sector 2 families against BOTH (Eq1+Eq2) AND explicit gamma <= u*x0 + 2 - ab*xb:")
# Recall from Part 4:
#   v >= 2: 100% CLOSED for ALL e0 >= 1!
#   v = 1, u = 0: 100% CLOSED for ALL e0 >= 1!
#   v = 0, u >= 2: 100% CLOSED for ALL e0 >= 1!
#   v = 0, u = 1: ONLY a0 = 2, ab = 1 survives (x0 = 4*eb/(4*eb+1), xb = 2/(4*eb+1))!
#     Check for v = 0, u = 1, a0 = 2, ab = 1 (note a0 + u = 3 <= 2*e0 => e0 >= 2 ALWAYS!!):
print("\n  Family S2-A (v=0, u=1, a0=2, ab=1 => q0 = sigma(qb^(2eb)), q3^2+q3+1 = qb*q0^2):")
for eb in [1, 2, 3, 4, 5, 10]:
    x0 = Fraction(4*eb, 4*eb + 1)
    xb = Fraction(2, 4*eb + 1)
    # Wait: g = qb^gb * q3^g3 with gb <= 2*eb - 1, g3 <= 2 => gamma <= (2*eb-1)*xb + 2 = (4*eb-2)/(4*eb+1) + 2 < 3
    # Eq1+Eq2 kills iff (2*e0 - 5)*x0 > 3*(xb + 1)
    e0_min = None
    for e0 in range(2, 15):
        if (2*e0 - 5)*x0 > 3*(xb + 1):
            e0_min = e0
            break
    print(f"    eb={eb:2d}: x0={x0}, xb={xb}, Eq1+Eq2 kills all e0 >= {e0_min} (ratio 3*(xb+1)/x0 = {3*(xb+1)/x0})")

# Check Family S2-B (v=1, u>=1, eb >= 2): only 3 subfamilies per eb >= 2!
#   (1) ab=1, u=1, a0=2: x0 = (4*eb-1)/(4*eb+1), xb = 4/(4*eb+1), u+a0 = 3 <= 2*e0 => e0 >= 2!
#   (2) ab=2, u=1, a0=2: x0 = (4*eb-2)/(4*eb+2), xb = 4/(4*eb+2), u+a0 = 3 <= 2*e0 => e0 >= 2!
#   (3) ab=eb+1, u=1, a0=1: x0 = (3*eb-1)/(3*eb+1), xb = 3/(3*eb+1), u+a0 = 2 <= 2*e0 => e0 >= 1!
print("\n  Family S2-B (v=1, eb >= 2: the ONLY 3 subfamilies):")
for name, fn in [
    ("ab=1, u=1, a0=2", lambda eb: (Fraction(4*eb-1, 4*eb+1), Fraction(4, 4*eb+1))),
    ("ab=2, u=1, a0=2", lambda eb: (Fraction(4*eb-2, 4*eb+2), Fraction(4, 4*eb+2))),
    ("ab=eb+1, u=1, a0=1", lambda eb: (Fraction(3*eb-1, 3*eb+1), Fraction(3, 3*eb+1))),
]:
    worst = Fraction(0, 1)
    for eb in [2, 3, 4, 5, 10, 50]:
        x0, xb = fn(eb)
        r = 3*(xb + 1)/x0
        if r > worst: worst = r
    print(f"    {name:20s}: max 3*(xb+1)/x0 (for eb>=2) = {worst} => Eq1+Eq2 kills all e0 >= {int(worst)//2 + 3 + (1 if (2*(int(worst)//2+3)-5) <= worst else 0)}")

# WAIT A SECOND!! WHAT ABOUT eb = 1, v = 1 IN SECTOR 2?!
# Look at eb = 1, v = 1:
#   q3^2 + q3 + 1 = q0^a0 * qb^ab   (ab <= 2*eb = 2 => ab in {1, 2}!)
#   qb^2 + qb + 1 = q0^u * q3       (u >= 1, u + a0 <= 2*e0!)
#   WAIT A SECOND!!
#   - ab = 2 is 100% IMPOSSIBLE IN 5 LINES OF PURE N (EXACT SAME PROOF AS SUBCASE 1B c2=2!!)!
#     Check: qb^2 + qb + 1 = L * q3 (L = q0^u) and q3^2 + q3 + 1 = M * qb^2 (M = q0^a0)!
#     Since q0 < qb (Wait: qb^2 + qb + 1 = q0^u * q3 > q0^u * qb => q0^u < qb + 2 => q0 < qb < q3!):
#     If q0 = 3: 9 nmid Phi_3 => u = 1 AND a0 = 1 => q3^2+q3+1 = 3*qb^2 and qb^2+qb+1 = 3*q3 => qb^2 < 3*q3 < 3*sqrt(3)*qb => qb <= 5 => qb=5 => 31 != 3*q3, IMPOSSIBLE!
#     If q0 >= 7: M = q0^a0 >= 7, qb > q0 >= 7 => qb >= 11 => L^2+L+1 + qb*(L+2) < qb^2, IMPOSSIBLE!
#   - ab = 1:
#     q3^2 + q3 + 1 = q0^a0 * qb   (a0 >= 2 since q0 < qb < q3)
#     qb^2 + qb + 1 = q0^u * q3    (u >= 1, a0 - u in {1, 2, 3} to survive ABC(E3)!)
#     AND LOOK AT `a0 + u <= 2*e0`!!
#     Let's check x0 = 3/(2*a0 + u), xb = (a0 + 2*u)/(2*a0 + u)!
#     WAIT A SECOND!! Plug x0 = 3/(2*a0 + u), xb = (a0 + 2*u)/(2*a0 + u) AND 2*e0 >= a0 + u into `(2*e0 - 5)*x0 > 3*(xb + 1)`!!
#     (2*e0 - 5) * 3 >= (a0 + u - 5) * 3 = 3*a0 + 3*u - 15!
#     While 3*(xb + 1)*(2*a0 + u) = 3*(3*a0 + 3*u) = 9*a0 + 9*u!
#     OH!! `(2*e0 - 5)*x0` CAN BE SMALLER THAN `3*(xb + 1)` IF `2*e0 = a0 + u`! (That's why large a0 + u needs 2*e0 > 3*(a0+u)!)
print("\n  Family S2-C (eb = 1, v = 1, ab = 1): a0 - u in {1, 2, 3}, 2*e0 >= a0 + u:")
print("    Note: ab = 2 is 100% IMPOSSIBLE in pure N (same 5-line proof as Subcase 1B)!")
print("    Note: for ab = 1, 2*e0 = a0 + u gives (2*e0 - 5)*x0 ≈ (a0+u)*3/(2*a0+u) ≈ 2, whereas 3*(xb+1) ≈ 6 => GENUINE WALL unless e0 is large vs a0+u!")

print("\n" + "=" * 78)
print("3. CHECKING SECTOR 4 (e0 = 2, q0 = q_max, g = 1) — CAN WE KILL IT OR IS THERE A WALL?")
print("=" * 78)
# In e0 = 2, q0 = q_max, g = 1:
#   P.p = q0^4 + q0^3 + q0^2 + q0 + 1
#   P.p + 1 = 2 * P.s * P.v^2
#   v_{q0}(d) = 4, a0 + b0 in {1, 2} (by M1 + M2!), so sum_{r pure-v} v_{q0}(sigma(r^(2e_r))) = 4 - a0 - b0 in {2, 3}!
#   Test if there are small-prime pseudo-witnesses for (q0, P.p = Phi5(q0) prime, P.p + 1 = 2*s*v^2)!
print("Scanning primes q0 < 500 with P.p = Phi_5(q0) prime, factoring (P.p + 1)/2:")
for q0 in sp.primerange(3, 300):
    p = q0**4 + q0**3 + q0**2 + q0 + 1
    if not sp.isprime(p):
        continue
    half = (p + 1) // 2
    fac = sp.factorint(half)
    # Check if any prime r | half has q0 | sigma(r^2) or sigma(r^4)!
    v_part = 1
    s_part = 1
    for r, e in fac.items():
        if e % 2 == 1:
            s_part *= r
        v_part *= r**(e // 2)
    # Check if any prime dividing v_part has sigma(r^(2k)) divisible by q0
    q0_hits = []
    for r, e in fac.items():
        if e >= 2:
            for k in range(1, e // 2 + 1):
                if ((r**(2*k + 1) - 1) // (r - 1)) % q0 == 0:
                    q0_hits.append((r, k))
    if v_part > 1 and (q0 < 60 or q0_hits):
        print(f"  q0={q0:3d}: p={p}, (p+1)/2 = s={s_part} * v^2 (v={v_part}), fac={fac}, q0|sigma(r^(2k)): {q0_hits}")
