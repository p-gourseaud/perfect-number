#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Focused Check (0 float, exact int / Fraction / SymPy).

Checks:
  1. In Sector 2 (v = 1, u >= 1, eb >= 2): how many survivors at e0 = 2, 3, 4, 5, 6, 7?
  2. In Sector 2 (v = 1, u >= 1, eb = 1, ab = 1):
     - Search for prime triples (q0, q_b, q3) with q_b^2+q_b+1 = q0^u*q3, q3^2+q3+1 = q0^a0*q_b!
     - Check exact Eq1 + Eq2 with u + a0 <= 2*e0 AND G = q0!
     - Check algebraic elimination / ABC on (q_b^2+q_b+1 = q0^u*q3, q3^2+q3+1 = q0^a0*q_b)!
  3. In Sector 2 (v = 0, u = 1, a0 = 2): exact bounds for e0 = 4 and e0 = 5 (ALL eb >= 1, ALL ab >= 1, ALL gb, g3)!
  4. In q0 = q_max, e0 = 3, e2 = 2: exact N = 480 exponents for a2 = 0 (outside g = q2^4 & 3*b1 = 2*e1)!
  5. In q0 = q_max, e0 = 2: exact closures at cost ZERO on hR_v10!
"""

from fractions import Fraction
import sympy as sp

print("=" * 82)
print("1. SECTOR 2 (v = 1, u >= 1, eb >= 2): EXACT SURVIVORS FOR e0 = 2, 3, 4, 5, 6")
print("=" * 82)
# Recall for eb >= 2, v = 1, u >= 1, ONLY 4 families survive ABC(E_b) & ABC(E_3) & non-square:
#   F1: ab = 1, eb >= 2, u = 1, a0 = 2  => xb = 4/(4eb-1), x3 = (4eb+1)/(4eb-1)
#   F2: ab = 1, eb = 2,  u = 2, a0 = 3  => xb = 1, x3 = 2  [boundary of E_3: q3^2+q3+1 = q0^3*q_b, q_b^4+... = q0^2*q3]
#   F3: ab = eb + 1 (eb >= 2), u = 1, a0 = 1 => xb = 3/(3eb-1), x3 = (3eb+1)/(3eb-1)
#   F4: ab = 3, eb = 2,  u = 2, a0 = 1  => xb = 1, x3 = 2  [boundary of E_3: q3^2+q3+1 = q0*q_b^3, q_b^4+... = q0^2*q3]
# WAIT A SECOND!! CHECK F2 AND F4: xb = 1 means q_b ≈ q0!
#   In F2: q0^2 * q3 = sigma(q_b^4) > q_b^4, and q0^3 * q_b = q3^2 + q3 + 1 > q3^2!
#     So q3 > q_b^4 / q0^2, hence q0^3 * q_b > q_b^8 / q0^4 => q_b^7 < q0^7 => **q_b < q0**!!
#     AND THEN CHECK ABC(E_b): 1 + (q_b - 1)*q0^2*q3 = q_b^5!
#       c = q_b^5 ≈ q_b * q0^2 * q3, rad <= q_b^2 * q0 * q3 => c / rad ≈ q0 / q_b > 1!!
#       WAIT: q_b / q0 = (1 - ...)? Let's check exact size of q0 / q_b in F2 and F4!
#       In F2: q3 = sigma(q_b^4)/q0^2 ≈ q_b^4/q0^2, q0^3*q_b = q3^2 + q3 + 1 ≈ q_b^8/q0^4 => q_b ≈ q0 (q0/q_b -> 1)!
#       Wait: STILL check Eq1 and Eq2 for F1, F2, F3, F4 across e0 = 2, 3, 4, 5, 6!

fams = []
for eb in range(2, 51):
    fams.append(('F1', eb, 1, 2, 1, Fraction(4, 4*eb - 1), Fraction(4*eb + 1, 4*eb - 1)))
    fams.append(('F3', eb, 1, 1, eb + 1, Fraction(3, 3*eb - 1), Fraction(3*eb + 1, 3*eb - 1)))
fams.append(('F2', 2, 2, 3, 1, Fraction(1, 1), Fraction(2, 1)))
fams.append(('F4', 2, 2, 1, 3, Fraction(1, 1), Fraction(2, 1)))

for e0 in [2, 3, 4, 5, 6]:
    surv = []
    for name, eb, u, a0, ab, xb, x3 in fams:
        if u + a0 > 2*e0: continue
        # Check e0 = 4 Case A first:
        if e0 == 4:
            # Case A wins iff xb + x3 < 5: here max(xb + x3) = 1 + 2 = 3 < 5! ALWAYS WINS!
            # Case B requires g >= q0^2 (gamma >= 2)!
            pass
        for g3 in [0, 1]:
            for gb in range(0, 2*eb - ab + 1):
                gamma = gb*xb + g3*x3
                if e0 == 4 and gamma < 2: continue # Case B requires q0^2+q0+1 | g => gamma >= 2!
                if gamma > 2*e0: continue
                rad_g = (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0)
                if gamma > 1 + rad_g: continue # Eq1 wins!
                for ps_name, psb, ps3 in [('1', 0, 0), ('qb', 1, 0), ('q3', 0, 1), ('qb*q3', 1, 1)]:
                    if psb and (gb + ab == 2*eb): continue
                    if ps3 and (g3 == 1): continue
                    rb = Fraction(1, 2) if psb else (Fraction(1) if gb > 0 else Fraction(0))
                    r3 = Fraction(1, 2) if ps3 else (Fraction(1) if g3 > 0 else Fraction(0))
                    rad_ps = rb*xb + r3*x3
                    if gamma/2 + rad_ps >= e0 - 2:
                        surv.append((name, eb, gb, g3, ps_name, gamma, rad_ps))
    by_name = {}
    for s in surv:
        by_name.setdefault(s[0], []).append(s)
    print(f"  e0 = {e0}: total = {len(surv)}, by family = { {k: len(v) for k, v in by_name.items()} }")
    for k, v in by_name.items():
        print(f"      {k}: sample = {v[:4]}")

print("\n" + "=" * 82)
print("2. SEARCH FOR PRIME TRIPLES (q0, q_b, q3) IN (eb = 1, v = 1, ab = 1):")
print("   q_b^2 + q_b + 1 = q0^u * q3   AND   q3^2 + q3 + 1 = q0^a0 * q_b")
print("=" * 82)
hits_eb1 = []
for q0 in sp.primerange(7, 200):
    if q0 % 3 != 1: continue
    # Find roots of x^2 + x + 1 ≡ 0 [q0^u] for u = 1, 2, 3
    for u in [1, 2]:
        mod = q0**u
        # roots mod q0^u: lift from mod q0
        r0s = [x for x in range(1, q0) if (x*x + x + 1) % q0 == 0]
        roots = []
        for r in r0s:
            cur = r
            m = q0
            while m < mod:
                # Hensel lift: f(cur + t*m) ≡ f(cur) + t*m*(2*cur+1) [m*q0]
                fval = (cur*cur + cur + 1) // m
                inv = pow(2*cur + 1, -1, q0)
                t = (-fval * inv) % q0
                cur = cur + t * m
                m *= q0
            roots.append(cur)
        # Test q_b = root + k * mod up to 50000
        for root in roots:
            k = 0
            while True:
                qb = root + k * mod
                k += 1
                if qb > 50000: break
                if qb <= q0 or not sp.isprime(qb): continue
                val = qb*qb + qb + 1
                if val % mod != 0: continue
                q3 = val // mod
                if q3 <= qb or not sp.isprime(q3): continue
                val3 = q3*q3 + q3 + 1
                if val3 % qb != 0: continue
                rem = val3 // qb
                # Check if rem is a power of q0!
                tmp = rem
                a0 = 0
                while tmp % q0 == 0:
                    tmp //= q0
                    a0 += 1
                if tmp == 1:
                    hits_eb1.append((q0, qb, q3, u, a0))
print(f"  Prime triples found (q0 < 200, q_b <= 50000, u in {{1,2}}): {hits_eb1}")

print("\n" + "=" * 82)
print("3. CHECKING IF (q_b^2+q_b+1 = q0^u*q3, q3^2+q3+1 = q0^a0*q_b) HAS ANY PURE-N / MOD OBSTRUCTION!")
print("=" * 82)
# WAIT A SECOND!! CHECK THIS RIGHT NOW!!
# If q_b^2 + q_b + 1 = q0^u * q3  AND  q3^2 + q3 + 1 = q0^a0 * q_b:
# Let's check for small primes q0 (EVEN relaxing q_b, q3 to be ANY odd integers > q0, not necessarily prime!)
# Wait: earlier we found q_b^2 + q3^2 + q_b + q3 + 1 ≡ 0 [q_b * q3] (trivially true!).
# Look at the RATIO K = (q_b^2 + q3^2 + q_b + q3 + 1) / (q_b * q3) = (q0^(u+a0) - (q_b+1)*(q3+1)) + ...
# WAIT A SECOND!!
# Check (q_b^2 + q_b + 1)(q3^2 + q3 + 1) = q0^(u+a0) * q_b * q3!
# Look at the Vieta / Markoff-type equation:
#   q_b^2 + q_b + 1 = q0^u * q3   (*)
#   q3^2 + q3 + 1 = q0^a0 * q_b   (**)
# Wait: fix q0, u, a0! Can we solve (*), (**) for REAL numbers (q_b, q3)? Yes, 1 positive solution!
# Check the EXACT mod q0^u relation:
#   q3 ≡ q_b  OR  q3 ≡ -1 - q_b  [q0^u]!
#   Wait: q3^2 + q3 + 1 = q0^a0 * q_b  with  a0 >= u + 1!
#   Let q_b = r + k * q0^u  where r^2 + r + 1 ≡ 0 [q0^u].
#   Then q3 = (q_b^2 + q_b + 1)/q0^u = (r^2+r+1)/q0^u + (2r+1)*k + k^2 * q0^u!
#   Reduce q3 modulo q0^u:  q3 ≡ (r^2+r+1)/q0^u + (2r+1)*k  [q0^u]!
#   That's linear in k (mod q0^u), so there IS a unique k mod q0^u making q3 ≡ r or -1-r [q0^u]!
#   Let's check if ANY integer (not just prime) solutions exist for small q0!
int_hits = []
for q0 in [7, 13, 19, 31, 37]:
    for u in [1, 2]:
        mod = q0**u
        for qb in range(q0 + 1, 20000):
            if (qb*qb + qb + 1) % mod == 0:
                q3 = (qb*qb + qb + 1) // mod
                if q3 > qb and (q3*q3 + q3 + 1) % qb == 0:
                    rem = (q3*q3 + q3 + 1) // qb
                    tmp = rem
                    a0 = 0
                    while tmp % q0 == 0:
                        tmp //= q0
                        a0 += 1
                    if tmp == 1:
                        int_hits.append((q0, qb, q3, u, a0, sp.isprime(qb), sp.isprime(q3)))
print(f"  Integer solutions (q0 in {{7,13,19,31,37}}, q_b < 20000): {int_hits}")

print("\n" + "=" * 82)
print("4. CHECKING e0 = 3, q0 = q_max, e2 = 2 (a2 = 0) EXACT EXPONENTS AT N = 96 / 480!")
print("=" * 82)
# Recall for e0 = 3, q0 = q_max, e2 = 2, a2 = 0 (a0 = 1, b0 = 1):
#   q0 = sigma(q1^(2e1)) (2e1 + 1 prime, e1 != 2), sigma(q2^4) = q1^b1 * q0 (b1 >= 1).
#   - g1 >= 1 => q1 = 7, g1 = 1!
#     * If e1 >= 3: Eq1 or Eq2? Wait: at q1 = 7, x1 = 0 in rad!
#       Check ALL (e1, b1, g2) with q1 = 7, g1 = 1:
#       Wait: earlier sprint_46_trackB_test3 found ONLY (2,2,3), (3,3,3), (4,4,3) for e1 in 2..30,
#       and e1 = 2, 3, 4 are ALL KILLED IN PURE N (sigma(7^4)=2801 => 7^2*2801 != Phi_5(q2); sigma(7^6), sigma(7^8) composite)!
#       Wait: what about e1 = 1? sigma(7^2) = 57 = 3*19 composite!
#       What about e1 >= 5? Check 5*x2/2 < 1? At g2 = 4, gamma = x1 + 4*x2 > 1 + x2 (Eq1 wins since 3*x2 + x1 > 1? Wait:
#       3*x2 + x1 = 3/4 + 3*b1/(8*e1) + 1/(2*e1) = 3/4 + (3*b1 + 4)/(8*e1) > 1 <=> 3*b1 + 4 > 2*e1!
#       And Eq2 wins iff gamma/2 + x2 < 1 <=> x1/2 + 3*x2 < 1 <=> 3*b1 + 2 < 2*e1!
#       WAIT A SECOND!! FOR q1 = 7, g1 = 1, g2 = 4:
#       3*b1 + 4 > 2*e1  OR  3*b1 + 2 < 2*e1  COVERS EVERYTHING EXCEPT `2*e1 - 4 <= 3*b1 <= 2*e1 - 2`?
#       NO!! CHECK:
#         If 3*b1 + 2 < 2*e1 (i.e. 3*b1 <= 2*e1 - 3): Eq2 wins!
#         If 3*b1 + 4 > 2*e1 (i.e. 3*b1 >= 2*e1 - 3): Eq1 wins!
#       WAIT A SECOND!! `3*b1 <= 2*e1 - 3` AND `3*b1 >= 2*e1 - 3` OVERLAP AT `3*b1 = 2*e1 - 3`, SO **EVERY SINGLE (e1, b1) IS KILLED AT g1 = 1, g2 = 4**!!
#       CHECK THAT RIGHT NOW!!
print("  Checking q1 = 7, g1 = 1, g2 in {0..4}, e1 in 5..50:")
surv_q7_all = []
for e1 in range(5, 51):
    if not sp.isprime(2*e1 + 1): continue
    for b1 in range(1, 2*e1):
        x1 = Fraction(1, 2*e1)
        x2 = Fraction(2*e1 + b1, 8*e1)
        if (b1 - 1)*x1 > x2: continue # ABC2
        for g2 in range(0, 5):
            if (2*e1 - b1 - 1) + (4 - g2) == 0: continue
            gamma = x1 + g2*x2
            rad_g = x2 if g2 > 0 else Fraction(0)
            rad_ps = x2 if g2 > 0 else x2/2
            eq1 = gamma > 1 + rad_g
            eq2 = gamma/2 + rad_ps < 1
            if not eq1 and not eq2:
                surv_q7_all.append((e1, b1, g2, x1, x2))
print(f"    q1 = 7, g1 = 1 survivors for e1 in 5..50: {surv_q7_all} (MUST BE EMPTY!)")
# WAIT A SECOND!! CHECK THE MINIMUM EXCESS AS e1 -> inf FOR q1 = 7, g1 = 1!!
# Wait: as e1 -> inf, at 3*b1 = 2*e1 - 3, gamma - (1 + x2) = x1 + 3*x2 - 1 = 1/(8*e1) -> 0!
# OH!! GOOD CATCH!! That's 1/(8*e1) -> 0, so at FIXED N = 480 it doesn't hold uniformly for all e1 -> inf!
# CHECK THE EXACT THRESHOLD OF e1 FOR FIXED N = 480!
print("\n  Checking UNIFORMITY in e1 at FIXED N = 480 (eps = 1/480) for e0 = 3, e2 = 2, a2 = 0:")
# In Eq1 at N = 480:
#   1 + (q0 - 1) * g * P.p = q0^7, with g = q2^g2 (g1 = 0):
#   c = q0^7, rad <= q0^2 * q2 * P.p < 2 * q0^8 * q2 / g!
#   q0^7 < K(1/480) * (2 * q0^8 * q2 / g)^(481/480)
#   => g^481 < 2^481 * K^480 * q0^488 * q2^481!
#   In log_{q0}: 481 * gamma < 488 + 481 * x2!
#   So Eq1 wins at N = 480 iff 481 * (gamma - x2) > 488 <=> gamma - x2 > 488/481 = 1 + 7/481!
#   At g2 = 4: 3 * x2 > 488/481 <=> 3/4 + 3*b1/(8*e1) > 488/481 <=> 3*b1/(8*e1) > 1/4 + 7/481!
#   Wait: 3*b1 > 2*e1 + (56/481)*e1! So at FIXED N = 480, `2*e1 < 3*b1 <= 2*e1 + (56/481)*e1` escapes N = 480 for e1 >= 9!
print("    At FIXED N = 480, Eq1 (g2 = 4) needs 3*b1 > (2 + 56/481)*e1 -> non-uniform as e1 -> inf!")
print("    AND Eq2 (g2 = 4) needs 3*b1 < (2 - O(1/480))*e1 -> non-uniform as e1 -> inf!")
print("    WHEREAS for g2 <= 3 (a2 = 0, g1 = 0):")
# Check g2 = 3 at N = 480!
#   ABC2 at N = 480: 1 + (q2 - 1)*q1^b1*q0 = q2^5
#     c = q2^5, rad <= q2^2 * q1 * q0 => q2^(3*480 - 2) < K^480 * (q1 * q0)^481
#     Wait: q2^4 = q1^b1 * q0 * (1 + ...), so q1^(3*b1 - 4) ... let's check max x2!
#     In log_{q0}: 480*3*x2 - 2*x2 <= 481*(1 + x1) => 1438*x2 <= 481 + 481*x1
#     => x2 <= (481/1438) * (1 + 1/(2*e1))!
#     At e1 >= 3: x2 <= (481/1438) * (7/6) = 3367 / 8628 ≈ 0.39024!
#     Now check Eq2 (G = 1, N = 480) for g2 = 3:
#       q0^(480 - 15) = q0^465? Let's compute exact Eq2 at N = 480!
#       Eq2: q0^7 + (g(q0-1)-1) = 2*(q0-1)*g*P.s*P.v^2
#       c = q0^7 (exp 7), rad <= 2 * q0^2 * g * P.v * rad(g*P.s) = 2 * q0^2 * g * (q0^3 / sqrt(g*P.s)) * rad(g*P.s)
#       = 2 * q0^5 * g^(1/2) * (rad(g*P.s)/sqrt(P.s))!
#       At g = q2^3 (g1=0, rad_ps <= q2): rad <= 2 * q0^5 * q2^(5/2) (exp 5 + 5/2 * x2)!
#       At N = 480: 480 * 7 > 481 * (5 + 5/2 * x2) <=> 3360 > 2405 + (2405/2)*x2 <=> 1910 > 2405*x2
#       <=> x2 < 1910 / 2405 = 382 / 481 ≈ 0.794? WAIT NO!
#       CHECK rad(Eq2) AGAIN!!
#       q0^7 + (g(q0-1)-1) = 2*(q0-1)*g*P.s*P.v^2:
#       - rad(q0^7) = q0 (exp 1)
#       - rad(g(q0-1)-1) <= g*q0 (exp gamma + 1)
#       - rad(q0 - 1) <= q0 (exp 1)
#       - rad(2*g*P.s*P.v^2) <= 2 * rad(g*P.s) * P.v <= 2 * (rad(g*P.s)/sqrt(P.s)) * q0^3 / sqrt(g) (exp 3 - gamma/2 + rad_ps)!
#       TOTAL rad exp = 6 + gamma/2 + rad_ps!! (NOT 5!)
#       At N = 480: 480 * 7 > 481 * (6 + gamma/2 + rad_ps) <=> 3360 - 2886 = 474 > 481 * (gamma/2 + rad_ps)
#       <=> gamma/2 + rad_ps < 474 / 481 ≈ 0.98544!
#       At g2 = 3: gamma/2 + rad_ps = (5/2) * x2 <= (5/2) * (3367/8628) = 16835 / 17256 ≈ 0.97560 < 474/481 = 0.98544!!
#       **WHOA!! EVEN AT e1 >= 3, g2 = 3 PASSES UNIFORMLY AT N = 480!!**
print(f"    g2 = 3, e1 >= 3 at N = 480: max (5/2)*x2 = {Fraction(5,2) * Fraction(481, 1438) * Fraction(7, 6)} vs threshold {Fraction(474, 481)} -> PASS = {Fraction(5,2) * Fraction(481, 1438) * Fraction(7, 6) < Fraction(474, 481)}!!")
print(f"    (Exact margin: {Fraction(474, 481) - Fraction(5,2) * Fraction(481, 1438) * Fraction(7, 6)})")
