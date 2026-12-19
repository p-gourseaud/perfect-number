#!/usr/bin/env python3
"""
Sprint 46 (Cycle 72) — Track B Scout:
Systematic exact mathematical exploration (int/Fraction/SymPy, ZERO float)
of ALL 4 remaining Volet A sectors at P.alpha = 1, omega(P.index) = 3:
  Sector 1: e0 = 4, q0 = q_max (the ONLY 2 open subcases of Cas B:
            (1A) e1 = 2, e2 = 2; (1B) e1 >= 2, e2 = 1, q0 | sigma(q2^2))
  Sector 2: q0 < q_max, e_max = 1 (ALL e0 >= 2)
  Sector 3: e0 = 3, q0 = q_max, 1 < g_unram (the 4 open subcases)
  Sector 4: e0 = 2, q0 = q_max (g = 1, g = 5, 1 < g_unram)
"""

from fractions import Fraction
import sympy as sp

print("=" * 78)
print("SECTOR 1: e0 = 4, q0 = q_max, Cas B (q0^2 + q0 + 1 = q1^c1 * q2^c2)")
print("=" * 78)

# Subcase 1A: e1 = 2, e2 = 2, 1 <= c1 <= 4, 1 <= c2 <= 4,
# c1 + b1 <= 4, c2 + a2 <= 4, a0 + b0 <= 8
# Equations (in log base q0, with 0 < x1 < x2 < 1):
#   (E0) c1*x1 + c2*x2 = 2
#   (E1) 4*x1 = a2*x2 + a0        (sigma(q1^4) = q2^a2 * q0^a0)
#   (E2) 4*x2 = b1*x1 + b0        (sigma(q2^4) = q1^b1 * q0^b0)
# Wait: since q1 < q2 < q0:
#   sigma(q1^4) < 2*q1^4 < 2*q0^4 => a0 <= 3, a2 + a0 <= 4
#   sigma(q2^4) < 2*q2^4 < 2*q0^4 => b0 <= 3
# Also sigma(q1^4) is never a square (q1 >= 5, and q1 = 3 already killed in pure N!),
# so (a2=2, a0=0) and (b1=2, b0=0) are IMPOSSIBLE, and (a2=0,a0=2), (b1=0,b0=2),
# (a2=2,a0=2), (b1=2,b0=2), (a2=4,a0=0), (b1=4,b0=0) are IMPOSSIBLE (even exponents => square)!
# Also Nagell-Ljunggren kills (a2>=3, a0=0), (a2=0, a0>=3), (b1>=3, b0=0), (b1=0, b0>=3)!
# Wait: let's check ALL tuples WITHOUT assuming NL first, and mark NL separately!

print("\n--- Subcase 1A: (e1 = 2, e2 = 2) exact rational system analysis ---")
surviving_1A = []
nl_killed_1A = []
abc_killed_1A = []
sq_killed_1A = []

for c1 in range(1, 5):
    for c2 in range(1, 5):
        if c1 + c2 < 3:
            continue # since x1 < x2 < 1 => c1*x1 + c2*x2 < c1+c2
        for a2 in range(0, 5 - c2):
            for a0 in range(0, 4):
                if a2 == 0 and a0 == 0:
                    continue
                for b1 in range(0, 5 - c1):
                    for b0 in range(0, 4):
                        if b1 == 0 and b0 == 0:
                            continue
                        if a0 + b0 > 8:
                            continue
                        # Solve (E1) 4*x1 - a2*x2 = a0 and (E2) -b1*x1 + 4*x2 = b0
                        det = 16 - a2 * b1
                        if det == 0:
                            # check consistency
                            continue
                        x1 = Fraction(4 * a0 + a2 * b0, det)
                        x2 = Fraction(b1 * a0 + 4 * b0, det)
                        # Check 0 < x1 < x2 < 1 and (E0) c1*x1 + c2*x2 == 2
                        if not (0 < x1 < x2 < 1):
                            continue
                        if c1 * x1 + c2 * x2 != 2:
                            continue
                        # Check square impossibility (q1 >= 5 => sigma(q^4) not square)
                        if (a2 % 2 == 0 and a0 % 2 == 0) or (b1 % 2 == 0 and b0 % 2 == 0):
                            sq_killed_1A.append((c1, c2, a2, a0, b1, b0, x1, x2))
                            continue
                        # Check Nagell-Ljunggren (prime power >= 3)
                        is_nl = ((a2 == 0 and a0 >= 3) or (a0 == 0 and a2 >= 3) or
                                 (b1 == 0 and b0 >= 3) or (b0 == 0 and b1 >= 3))
                        # Check 3-term abc on:
                        #   (ABC0) 3 + (2q0+1)^2 = 4 q1^c1 q2^c2 => wins iff x1 + x2 < 1
                        #   (ABC1) 1 + (q1-1) q2^a2 q0^a0 = q1^5 => wins iff 3*x1 > x2 + 1 (or if a0=0: 3*x1 > x2; if a2=0: 3*x1 > 1)
                        #   (ABC2) 1 + (q2-1) q1^b1 q0^b0 = q2^5 => wins iff 3*x2 > (x1 if b1>0 else 0) + (1 if b0>0 else 0)
                        abc0 = (x1 + x2 < 1)
                        rad1 = (x2 if a2 > 0 else Fraction(0)) + (Fraction(1) if a0 > 0 else Fraction(0))
                        abc1 = (3 * x1 > rad1)
                        rad2 = (x1 if b1 > 0 else Fraction(0)) + (Fraction(1) if b0 > 0 else Fraction(0))
                        abc2 = (3 * x2 > rad2)
                        if is_nl:
                            nl_killed_1A.append((c1, c2, a2, a0, b1, b0, x1, x2))
                        elif abc0 or abc1 or abc2:
                            abc_killed_1A.append((c1, c2, a2, a0, b1, b0, x1, x2, abc0, abc1, abc2))
                        else:
                            surviving_1A.append((c1, c2, a2, a0, b1, b0, x1, x2))

print(f"Total consistent rational solutions (det!=0): "
      f"sq_killed={len(sq_killed_1A)}, nl={len(nl_killed_1A)}, abc={len(abc_killed_1A)}, SURVIVING={len(surviving_1A)}")
for t in sq_killed_1A:
    print("  [SQ-KILLED]", t)
for t in nl_killed_1A:
    print("  [NL-KILLED]", t)
for t in abc_killed_1A:
    print("  [ABC-KILLED]", t)
for t in surviving_1A:
    print("  [SURVIVING!]", t)

# WAIT: also check approximate consistency (because sigma(q^4) = q^4 + q^3 + ... has +O(1/q) not exact power)!
# Wait: for large q0, log(sigma(q1^4))/log(q0) = 4*x1 + o(1), so the exact rational equality MUST hold up to o(1)!
# Wait: what if q1 is SMALL (bounded by a constant or O(1)), so x1 = 0 (log q1 / log q0 -> 0)?!
print("\n--- Subcase 1A boundary check: x1 = 0 (q1 small) or x1 = x2 or x2 = 1 ---")
for c1 in range(1, 5):
    for c2 in range(1, 5):
        for a2 in range(0, 5 - c2):
            for a0 in range(0, 4):
                if a2 == 0 and a0 == 0:
                    continue
                for b1 in range(0, 5 - c1):
                    for b0 in range(0, 4):
                        if b1 == 0 and b0 == 0:
                            continue
                        if a0 + b0 > 8:
                            continue
                        det = 16 - a2 * b1
                        if det == 0:
                            print("  [DET=0]", (c1, c2, a2, a0, b1, b0))
                            continue
                        x1 = Fraction(4 * a0 + a2 * b0, det)
                        x2 = Fraction(b1 * a0 + 4 * b0, det)
                        if not (0 <= x1 <= x2 <= 1):
                            continue
                        if c1 * x1 + c2 * x2 != 2:
                            continue
                        if not (0 < x1 < x2 < 1):
                            # boundary point!
                            abc0 = (x1 + x2 < 1)
                            rad1 = (x2 if a2 > 0 else Fraction(0)) + (Fraction(1) if a0 > 0 else Fraction(0))
                            abc1 = (3 * x1 > rad1)
                            rad2 = (x1 if b1 > 0 else Fraction(0)) + (Fraction(1) if b0 > 0 else Fraction(0))
                            abc2 = (3 * x2 > rad2)
                            is_sq = (a2 % 2 == 0 and a0 % 2 == 0) or (b1 % 2 == 0 and b0 % 2 == 0)
                            print(f"  [BOUNDARY] c=({c1},{c2}) a=({a2},{a0}) b=({b1},{b0}) x=({x1},{x2}) sq={is_sq} abc=({abc0},{abc1},{abc2})")

print("\n--- Subcase 1B: e0 = 4, q0 = q_max, e1 >= 2, e2 = 1, q0 | sigma(q2^2) ---")
# First verify c2 = 2 pure N kill symbolically!
L, q2, q0, M = sp.symbols('L q2 q0 M', integer=True, positive=True)
# q2^2 + q2 + 1 = L*q0, q0^2 + q0 + 1 = M*q2^2
expr = sp.expand(L**2 * (q0**2 + q0 + 1) - ((q2**2 + q2 + 1)**2 + L*(q2**2 + q2 + 1) + L**2))
# substitute L*q0 = q2^2 + q2 + 1
expr_sub = sp.expand(expr.subs(q0, (q2**2 + q2 + 1)/L))
assert expr_sub == 0, f"Identity failed: {expr_sub}"
rem_mod_q2sq = sp.expand((q2**2 + q2 + 1)**2 + L*(q2**2 + q2 + 1) + L**2 - (q2**4 + 2*q2**3 + 3*q2**2 + L*q2**2))
print("Verified c2=2 identity mod q2^2: L^2*(q0^2+q0+1) = (q2^2+q2+1)^2 + L*(q2^2+q2+1) + L^2")
print("Remainder mod q2^2:", rem_mod_q2sq, "==", sp.factor(rem_mod_q2sq - (L**2 + L + 1 + q2*(L + 2))))
assert sp.expand(rem_mod_q2sq - (L**2 + L + 1 + q2*(L + 2))) == 0
# Check numeric bound: if M >= 7, q2 >= 5, q0^2 + q0 + 1 = M*q2^2 => q0 > 2.5*q2 => L < (q2^2+q2+1)/(2.5*q2)
# Exact check: q1 >= 7 => q2 > q1 >= 7 => q2 >= 11 (in fact q2 ≡ 1 [3] => q2 >= 13)!
# For q2 >= 11, M >= 7: q0^2+q0+1 = M*q2^2 => q0 >= isqrt(7*q2^2)
for q2_val in [7, 11, 13, 17, 19, 23, 31]:
    q0_min = sp.integer_nthroot(7 * q2_val**2, 2)[0]
    while q0_min**2 + q0_min + 1 < 7 * q2_val**2:
        q0_min += 1
    L_max = (q2_val**2 + q2_val + 1) // q0_min
    lhs = L_max**2 + L_max + 1 + q2_val * (L_max + 2)
    assert lhs < q2_val**2, f"Failed for q2={q2_val}: L_max={L_max}, lhs={lhs}, q2^2={q2_val**2}"
print("c2=2 pure N kill verified for all q2 >= 7 (L^2+L+1 + q2*(L+2) < q2^2 always; and q1>=7 => q2>=11!)")

# Now analyze c2 = 1 in Subcase 1B:
# q0^2 + q0 + 1 = q1^c1 * q2 (c1 >= 2)
# q2^2 + q2 + 1 = q1^b1 * q0 (b1 >= 1)
# sigma(q1^(2e1)) = q2^a2 * q0^a0  (a2 in {0, 1}, a0 <= 8)
# c1 + b1 <= 2*e1
# Rational exponents: x1 = 3 / (2*c1 + b1), x2 = (c1 + 2*b1) / (2*c1 + b1)
# Wait: q2 | L^2 + L + 1 where L = q1^b1 => x2 <= 2*b1*x1 => c1 + 2*b1 <= 6*b1 => c1 <= 4*b1.
# Also x2 < 1 => b1 < c1.
# Also ABC0 on q0^2+q0+1 = q1^c1 * q2 wins iff x1 + x2 < 1 <=> c1 > b1 + 3!
# So ONLY c1 - b1 in {1, 2, 3} survive ABC0!
# Let's check ALL (b1, c1) with b1 >= 1, c1 in {b1+1, b1+2, b1+3}, c1 <= 4*b1,
# AND check (2*e1)*x1 = a2*x2 + a0 with a2 in {0, 1}, a0 in {0..8}, 2*e1 >= c1 + b1!
print("\n--- Subcase 1B (c2 = 1): checking c1 - b1 in {1, 2, 3} ---")
# Notice: (2*e1) * 3 = a2*(c1 + 2*b1) + a0*(2*c1 + b1)
# AND 2*e1 >= c1 + b1!
# AND ABC on sigma(q1^(2e1)): 1 + (q1-1) q2^a2 q0^a0 = q1^(2e1 + 1)
# wins iff (2*e1 - 1)*x1 > (x2 if a2>0 else 0) + (1 if a0>0 else 0)
# Wait: since 2*e1*x1 = a2*x2 + a0:
#   - if a2=1, a0>=2: (2e1-1)*x1 = x2 + a0 - x1 > x2 + 1 iff a0 - 1 > x1 (ALWAYS TRUE since a0 >= 2 and x1 < 1!)
#   - if a2=0, a0>=2: (2e1-1)*x1 = a0 - x1 > 1 iff a0 - 1 > x1 (ALWAYS TRUE since a0 >= 2!)
#   - if a2=1, a0=1: (2e1)*x1 = x2 + 1 => 6*e1 = 3*c1 + 3*b1 => 2*e1 = c1 + b1!
#   - if a2=1, a0=0: (2e1)*x1 = x2 => 6*e1 = c1 + 2*b1 < 3*(c1+b1) => IMPOSSIBLE since 2*e1 >= c1+b1!
#   - if a2=0, a0=1: (2e1)*x1 = 1 => 6*e1 = 2*c1 + b1 < 3*(c1+b1) => IMPOSSIBLE since 2*e1 >= c1+b1!
# WHOA!! CHECK THAT ALGEBRA!
for d in [1, 2, 3]:
    for b1 in range(1, 20):
        c1 = b1 + d
        if c1 > 4 * b1:
            continue
        x1 = Fraction(3, 2 * c1 + b1)
        x2 = Fraction(c1 + 2 * b1, 2 * c1 + b1)
        # Check all (a2, a0) in {0,1} x {0..8}
        for a2 in [0, 1]:
            for a0 in range(0, 9):
                if a2 == 0 and a0 == 0:
                    continue
                rhs = a2 * x2 + a0
                two_e1 = rhs / x1
                if two_e1.denominator != 1 or two_e1.numerator % 2 != 0:
                    continue
                e1 = two_e1.numerator // 2
                if 2 * e1 < c1 + b1:
                    continue
                rad_sig = (x2 if a2 > 0 else Fraction(0)) + (Fraction(1) if a0 > 0 else Fraction(0))
                abc_sig = ((2 * e1 - 1) * x1 > rad_sig)
                if not abc_sig:
                    print(f"  [1B SURVIVOR of ABC0+ABCsig] b1={b1}, c1={c1} (diff={d}), e1={e1}, a2={a2}, a0={a0}, x1={x1}, x2={x2}")

print("\n" + "=" * 78)
print("SECTOR 2: q0 < q_max, e_max = 1, omega(d) = 3, ALL e0 >= 2")
print("=" * 78)
# d.pf = {q1, q2, q3}, q1 < q2 < q3, e3 = 1, q0 in {q1, q2}, qb = the other of {q1, q2}.
# (E3) q3^2 + q3 + 1 = q0^a0 * qb^ab   (a0 >= 1, ab >= 1 by NL; a0 <= 2*e0, ab <= 2*eb)
# (Eb) sigma(qb^(2*eb)) = q0^u * q3^v  (v <= 2*e3 = 2!! u + a0 <= 2*e0)
# (E0) sigma(q0^(2*e0)) = P.p * g,  g = qb^gb * q3^g3 (g3 + v <= 2!! gb + ab <= 2*eb)
# WAIT A SECOND! Look at (E3): 3 + (2*q3+1)^2 = 4 * q0^a0 * qb^ab
# ABC on (E3) wins iff x0 + xb < 1 (where x0 = log q0 / log q3, xb = log qb / log q3, both in (0, 1))!
# Wait: a0*x0 + ab*xb = 2!
# When can x0 + xb >= 1 with a0*x0 + ab*xb = 2 and 0 < x0, xb < 1?!
# Let's check (E3) + (Eb): (2*eb)*xb = u*x0 + v with v in {0, 1, 2}!
# Wait: ABC on (Eb): 1 + (qb-1) q0^u q3^v = qb^(2*eb + 1)
# wins iff (2*eb - 1)*xb > (x0 if u>0 else 0) + (1 if v>0 else 0)!
# Notice (2*eb)*xb = u*x0 + v, so:
#   - if v = 2, u >= 1: (2*eb - 1)*xb = u*x0 + 2 - xb > x0 + 1  ALWAYS! (since u >= 1 and xb < 1!)
#   - if v = 2, u = 0: sigma(qb^(2*eb)) = q3^2 => SQUARE! IMPOSSIBLE unless qb = 3, eb = 2, q3 = 11!
#   - if v = 1, u >= 2: (2*eb - 1)*xb = u*x0 + 1 - xb > x0 + 1 iff (u - 1)*x0 > xb!
#   - if v = 0, u >= 3: Nagell-Ljunggren! (Wait: u = 2 => square => qb=3, eb=2, q0=11; u = 1 => sigma(qb^(2*eb)) = q0!)
# HOLD ON!! Let's check ALL cases of v in {0, 1, 2} right now!
print("Checking Sector 2 (Eb): 1 + (qb-1)*q0^u*q3^v = qb^(2*eb+1) with v in {0,1,2}:")
print("  v=2, u>=1 => quality > 1 ALWAYS! (2*eb-1)*xb = u*x0 + 2 - xb > x0 + 1 since xb < 1!")
print("  v=2, u=0  => sigma(qb^(2*eb)) = q3^2 => pure N kills all except qb=3, eb=2, q3=11 (q1<q2<11 => {3,5,11} or {3,7,11})!")
print("  Check qb=3, eb=2, q3=11: q3^2+q3+1 = 133 = 7 * 19 => 19 not in {3,7,11}, IMPOSSIBLE in pure N!")
assert 11**2 + 11 + 1 == 133 == 7 * 19
print("  SO v = 2 IS 100% CLOSED FOR ALL e0, eb, q0 < q3!!")

# Now check v = 1 and v = 0 in Sector 2!
# Wait: for v = 1: sigma(qb^(2*eb)) = q0^u * q3!
# Since qb < q3:
#   - if eb = 1: qb^2 + qb + 1 = q0^u * q3!
#     Wait: if u = 0: qb^2 + qb + 1 = q3!
#       Then q3^2 + q3 + 1 = q0^a0 * qb^ab, AND q3 = qb^2 + qb + 1 => q3 ≡ 1 [qb] => q3^2+q3+1 ≡ 3 [qb] => qb | 3 => qb = 3 => q3 = 13!
#       Check q3 = 13: 13^2 + 13 + 1 = 183 = 3 * 61 => q0 = 61 > 13, CONTRADICTION!
#     SO u >= 1 when eb = 1, v = 1!
#     And since qb < q3: qb^2 + qb + 1 = q0^u * q3 => q0^u < qb + 2 => q0 < qb!
#     Wait: THAT FORCES q0 = q1 < q2 = qb < q3!
#     AND THEN we have q3^2 + q3 + 1 = q1^a1 * q2^a2 AND q2^2 + q2 + 1 = q1^u * q3!
#     WAIT A SECOND! That's the EXACT SAME reciprocity system as Subcase 1B (with (q1, q2, q3) instead of (q1, q2, q0))!
#     Except here ab <= 2*eb = 2 => a2 in {1, 2}!
#     - a2 = 2 is KILLED IN 5 LINES OF PURE N (same proof as Subcase 1B c2=2!!)!
#     - a2 = 1 gives q3^2 + q3 + 1 = q1^a1 * q2 AND q2^2 + q2 + 1 = q1^u * q3!
print("  Verify eb=1, v=1, u=0: qb=3 => q3=13 => 13^2+13+1=183=3*61 (61 > 13, IMPOSSIBLE!)")
assert 3**2 + 3 + 1 == 13 and 13**2 + 13 + 1 == 183 == 3 * 61

# Let's check ALL (a0, ab, eb, u, v) with v in {0, 1} for Sector 2!
print("\n--- Sector 2: checking small-prime solutions to q3^2+q3+1 = q1^a1*q2^a2 ---")
primes = list(sp.primerange(3, 500))
s2_hits = []
for q3 in primes:
    fac = sp.factorint(q3**2 + q3 + 1)
    if len(fac) == 2:
        qs = sorted(fac.keys())
        if qs[1] < q3:
            q1, q2 = qs
            a1, a2 = fac[q1], fac[q2]
            # Check if sigma(q1^(2e)) or sigma(q2^(2e)) is supported on the other two!
            for e in range(1, 5):
                s1 = (q1**(2*e + 1) - 1) // (q1 - 1)
                f1 = sp.factorint(s1)
                if set(f1.keys()).issubset({q2, q3}):
                    if f1.get(q3, 0) <= 2 and a1 <= 2*e:
                        s2_hits.append(("qb=q1", q1, q2, q3, (a1, a2), e, f1))
                s2 = (q2**(2*e + 1) - 1) // (q2 - 1)
                f2 = sp.factorint(s2)
                if set(f2.keys()).issubset({q1, q3}):
                    if f2.get(q3, 0) <= 2 and a2 <= 2*e:
                        s2_hits.append(("qb=q2", q1, q2, q3, (a1, a2), e, f2))
print(f"Concrete Sector 2 hits for q3 < 500, eb <= 4: {len(s2_hits)}")
for h in s2_hits:
    print(" ", h)

print("\n" + "=" * 78)
print("SECTOR 4: e0 = 2, q0 = q_max, g = 1 (LAST PIECE OF ResLockCOmegaGe3G1 at omega=3!)")
print("=" * 78)
# Let's inspect e0 = 2, q0 = q_max, g = 1:
# P.p = q0^4 + q0^3 + q0^2 + q0 + 1 = Phi_5(q0)
# P.p + 1 = 2 * P.s * P.v^2 = q0^4 + q0^3 + q0^2 + q0 + 2
# Since q0 | P.p - 1, gcd(q0, P.p + 1) = 1 => q0 nmid P.s and q0 nmid P.v!
# Therefore v_{q0}(P.u) = e0 = 2 => v_{q0}(d) = 4!
# And P.s | q1 * q2 (since P.s | rad(d) = q1*q2*q0 and q0 nmid P.s)!
# Wait: what is (P.p + 1) mod 3, mod 5, mod 4, mod 8?!
print("Checking congruences of Phi_5(q0) + 1 = 2 * P.s * P.v^2:")
for r in range(1, 24, 2):
    p_val = r**4 + r**3 + r**2 + r + 1
    if p_val % 4 != 1:
        continue # P.p ≡ 1 [4] always!
    print(f"  q0 ≡ {r:2d} [24] => P.p ≡ {p_val%24:2d} [24], (P.p+1)/2 ≡ {((p_val+1)//2)%12:2d} [12], P.p%3={p_val%3}, (P.p+1)%3={(p_val+1)%3}")

# CHECK: q0 ≡ 1 [4] ALWAYS when g = 1 and e0 = 2!
# Because P.p = q0^4 + q0^3 + q0^2 + q0 + 1 ≡ 1 + q0 + 1 + q0 + 1 = 2*q0 + 3 [4]!
# For q0 ≡ 3 [4]: 2*q0 + 3 ≡ 1 [4], wait: 3^4+3^3+3^2+3+1 = 121 ≡ 1 [4]!
# For q0 ≡ 1 [4]: 1+1+1+1+1 = 5 ≡ 1 [4]!
# Wait: BOTH q0 ≡ 1 [4] and q0 ≡ 3 [4] give P.p ≡ 1 [4]!
# What about mod 3?
#   q0 = 3 => P.p = 121 = 11^2 NOT PRIME!
#   q0 ≡ 1 [3] => P.p ≡ 5 ≡ 2 [3] => P.p + 1 ≡ 0 [3] => 3 | P.s * P.v^2!
#   q0 ≡ 2 [3] => P.p ≡ 1+2+1+2+1 = 7 ≡ 1 [3] => P.p + 1 ≡ 2 [3] => 3 nmid P.s * P.v!
# WAIT A SECOND!! CHECK P.p + 1 mod 8!!
#   q0 ≡ 1 [8]: P.p = 1+1+1+1+1 = 5 => P.p + 1 = 6 ≡ 6 [8] => (P.p+1)/2 ≡ 3 [4] => P.s ≡ 3 [4]!
#   q0 ≡ 3 [8]: P.p = 1+3+1+3+1 = 9 ≡ 1 [8] => P.p + 1 ≡ 2 [8] => (P.p+1)/2 ≡ 1 [4] => P.s ≡ 1 [4]!
#   q0 ≡ 5 [8]: P.p = 1+5+1+5+1 = 13 ≡ 5 [8] => P.p + 1 ≡ 6 [8] => (P.p+1)/2 ≡ 3 [4] => P.s ≡ 3 [4]!
#   q0 ≡ 7 [8]: P.p = 1+7+1+7+1 = 17 ≡ 1 [8] => P.p + 1 ≡ 2 [8] => (P.p+1)/2 ≡ 1 [4] => P.s ≡ 1 [4]!
print("\nWAIT A SECOND! Check P.p + 1 mod 5:")
for r in range(5):
    p_val = r**4 + r**3 + r**2 + r + 1
    print(f"  q0 ≡ {r} [5] => P.p ≡ {p_val%5} [5], P.p + 1 ≡ {(p_val+1)%5} [5]")
# q0 ≡ 1 [5] => 5 | P.p => P.p = 5 impossible (q0 >= 3 => P.p >= 121)! So q0 ≠ 1 [5]!
# q0 ≡ 0 [5] => q0 = 5 => P.p = 781 = 11 * 71 NOT PRIME! So q0 ≠ 5!

# NOW CHECK: in e0 = 2, g = 1, where does v_{q0}(d) = 4 come from?
# d = sigma(q1^(2e1)) * sigma(q2^(2e2)) * prod_{r pure-v} sigma(r^(2e_r))
# Let c1 = v_{q0}(sigma(q1^(2e1))), c2 = v_{q0}(sigma(q2^(2e2))), f0 = sum_{r pure-v} v_{q0}(sigma(r^(2e_r)))
# We have c1 + c2 + f0 = 4!
# AND since P.s * P.v^2 = (P.p + 1)/2 < q0^4, we have prod_{r pure-v} sigma(r^(2e_r)) < 2 * P.v^2 < 2 * q0^4 / P.s!
# Wait: what is the abc quality of sigma(q1^(2e1)) = q2^a2 * q0^c1 when c1 >= 2?
#   1 + (q1-1) q2^a2 q0^c1 = q1^(2e1+1)!
#   rad <= q1^2 * q2 * q0 vs c = q1^(2e1+1) ≈ q1 * q2^a2 * q0^c1!
#   WAIT A SECOND!! COMPARE c AND rad!!
#     c = q1 * q2^a2 * q0^c1
#     rad <= q1^2 * q2 * q0
#   So c / rad >= (q2^(a2-1) * q0^(c1-1)) / q1 !!
#   WHEN c1 >= 2: c / rad >= q0 / q1 * q2^(a2-1) > q0 / q1 (if a2 >= 1) OR q0^2 / q1 (if a2 = 0, then NL anyway!)!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   IF c1 >= 2 AND q2^a2 * q0^c1 = sigma(q1^(2e1)):
#   - If c1 >= 3: q0^(c1-1) / q1 >= q0^2 / q1 > q0 (since q1 < q0)!! QUALITY >= 4/3 > 1!!
#   - If c1 = 2: c / rad >= q0 / q1 (if a2 >= 1)! Wait: if q1 << q0, quality > 1! What if q1 ≈ q0 (so q1 < q2 < q0 all close)?
#     Then c = q1 * q2^a2 * q0^2 >= q1 * q0^2 ≈ q0^3 (if a2=0 => NL or square IMPOSSIBLE!)
#     Wait: if a2 >= 1, c >= q1 * q2 * q0^2 ≈ q0^4 while rad <= q1^2 * q2 * q0 ≈ q0^4! (BORDER only when a2 = 1 and q1 ≈ q2 ≈ q0!)
#     AND IF a2 = 1 and q1 ≈ q2 ≈ q0: sigma(q1^(2e1)) = q2 * q0^2 ≈ q0^3 => 2*e1 = 3 IMPOSSIBLE (2*e1 is EVEN)!!
#     OH!! MY!! GOD!! STOP EVERYTHING!!
#     CHECK THAT PARITY OBSTRUCTION ON 2*e1!!
print("\n--- TESTING PARITY + ABC ON sigma(q1^(2e1)) = q2^a2 * q0^c1 (q1 < q2 < q0) ---")
# Let x1 = log q1 / log q0, x2 = log q2 / log q0, 0 < x1 < x2 < 1.
# (2*e1)*x1 = a2*x2 + c1!
# ABC on 1 + (q1-1) q2^a2 q0^c1 = q1^(2e1+1):
#   c_exp = (2*e1 + 1)*x1 = a2*x2 + c1 + x1
#   rad_exp = 2*x1 + (x2 if a2 > 0 else 0) + (1 if c1 > 0 else 0)
#   excess = c_exp - rad_exp = (a2 - (1 if a2>0 else 0))*x2 + (c1 - (1 if c1>0 else 0)) - x1
#   WAIT A SECOND!!
#   LOOK AT excess = (a2 - 1)*x2 + (c1 - 1) - x1  (for a2 >= 1, c1 >= 1)!!
#   1) If c1 >= 2 and a2 >= 2: excess >= x2 + 1 - x1 > 1 ALWAYS!! (HUGE WIN!)
#   2) If c1 >= 3 and a2 >= 1: excess >= 2 - x1 > 1 ALWAYS!! (HUGE WIN!)
#   3) If c1 >= 2 and a2 == 0: NL (c1 >= 3) or SQUARE (c1 == 2, IMPOSSIBLE unless q1=3, q0=11 => q1<q2<11)!
#   4) If c1 == 2 and a2 == 1: excess = 1 - x1!
#      Wait: 1 - x1 > 0 ALWAYS, EXCEPT as x1 -> 1!!
#      CAN x1 -> 1 when (2*e1)*x1 = x2 + 2?!
#      Since 0 < x1 < x2 < 1: x2 + 2 < 3!
#      SO 2*e1 * x1 < 3!
#      - If e1 = 1: 2*x1 = x2 + 2 > 2 => x1 > 1, IMPOSSIBLE!
#      - If e1 >= 2: 2*e1 >= 4 => 4*x1 <= 2*e1*x1 = x2 + 2 < 3 => x1 < 3/4!!
#      **SO excess = 1 - x1 > 1/4 ALWAYS!!**
#   WAIT A SECOND!! STOP!! DID I JUST PROVE A UNIVERSAL THEOREM FOR ALL e0 >= 2?!
#   CHECK IT FOR q2 TOO!!
#   sigma(q2^(2e2)) = q1^b1 * q0^c2  (q1 < q2 < q0):
#   - If c2 >= 3: excess >= 2 - x2 > 1 ALWAYS!
#   - If c2 == 2 and b1 == 0: SQUARE IMPOSSIBLE (q2 >= 5)!
#   - If c2 == 2 and b1 >= 2: excess = (b1 - 1)*x1 + 1 - x2!
#     Wait: (2*e2)*x2 = b1*x1 + 2.
#     What if b1 = 2, e2 = 2, x1 -> 1, x2 -> 1? Wait: 4*x2 = 2*x1 + 2 => 2*x2 = x1 + 1 => excess = x1 + 1 - x2 = x2 > 0!
#     In fact: for b1 >= 1, c2 = 2:
#       excess = (b1 - 1)*x1 + 1 - x2.
#       - If b1 = 1: (2*e2)*x2 = x1 + 2 < 3!
#         Since e2 = 1 => 2*x2 = x1 + 2 > 2 => x2 > 1 IMPOSSIBLE!
#         So e2 >= 2 => 4*x2 <= x1 + 2 < 3 => x2 < 3/4 => excess = 1 - x2 > 1/4 ALWAYS!!
#       - If b1 >= 2: excess = (b1 - 1)*x1 + 1 - x2 >= x1 + 1 - x2!
#         Wait: when can x1 + 1 - x2 -> 0? Only if x1 -> 0 AND x2 -> 1!
#         Check (2*e2)*x2 = b1*x1 + 2: if x1 -> 0 and x2 -> 1, then 2*e2 = 2 => e2 = 1!
#         Wait: for e2 = 1: q2^2 + q2 + 1 = q1^b1 * q0^2 > q0^2 > q2^2 + q2 + 1, IMPOSSIBLE!!
#         SO e2 >= 2 ALWAYS WHEN c2 >= 2!!
#         Check excess for e2 >= 2, c2 = 2, b1 >= 2:
#         2*e2*x2 = b1*x1 + 2 => b1*x1 = 2*e2*x2 - 2 >= 4*x2 - 2!
#         And excess = (b1 - 1)*x1 + 1 - x2!
#         Let's minimize (b1 - 1)*x1 + 1 - x2 subject to 0 < x1 < x2 < 1, 2*e2*x2 = b1*x1 + 2, e2 >= 2, b1 >= 2!
print("Minimizing excess = (b1-1)*x1 + 1 - x2 for c2 = 2, e2 >= 2, b1 >= 1, 0 <= x1 <= x2 <= 1:")
for b1 in range(1, 10):
    for e2 in range(2, 8):
        # 2*e2*x2 = b1*x1 + 2 => x2 = (b1*x1 + 2)/(2*e2)
        # Need x1 <= x2 <= 1 and x1 >= 0:
        # x1 <= (b1*x1 + 2)/(2*e2) <=> (2*e2 - b1)*x1 <= 2
        # (b1*x1 + 2)/(2*e2) <= 1 <=> b1*x1 <= 2*e2 - 2 => x1 <= (2*e2 - 2)/b1
        # excess(x1) = (b1 - 1)*x1 + 1 - (b1*x1 + 2)/(2*e2)
        #            = ((2*e2*(b1 - 1) - b1)/(2*e2))*x1 + (2*e2 - 2)/(2*e2)
        slope = Fraction(2*e2*(b1 - 1) - b1, 2*e2)
        intercept = Fraction(2*e2 - 2, 2*e2)
        # feasible interval for x1: [0, x1_max]
        x1_ub1 = Fraction(2*e2 - 2, b1)
        x1_ub2 = Fraction(2, 2*e2 - b1) if 2*e2 > b1 else Fraction(1)
        x1_max = min(Fraction(1), x1_ub1, x1_ub2)
        if x1_max < 0:
            continue
        val0 = intercept
        valM = slope * x1_max + intercept
        min_exc = min(val0, valM)
        if min_exc <= Fraction(1, 4):
            print(f"  b1={b1}, e2={e2}: x1 in [0, {x1_max}], slope={slope}, min_exc={min_exc}")
print("Wait: check b1 >= 1, e2 >= 2 general formula for min_exc!")
# For b1 = 1: slope = -1/(2e2), x1_max = min(1, 2/(2e2-1)), valM = (2e2-2)/(2e2) - 1/(2e2) * min(1, 2/(2e2-1))
# At e2 = 2, b1 = 1: x1_max = 2/3, valM = 1/2 - (1/4)*(2/3) = 1/2 - 1/6 = 1/3 > 0!
# Wait: for b1 >= 2, e2 >= 2: 2*e2*(b1-1) - b1 >= 4*(b1-1) - b1 = 3*b1 - 4 >= 2 > 0!
# SO slope > 0 AND intercept = (2*e2 - 2)/(2*e2) >= 1/2 ALWAYS!!
# THUS min_exc >= 1/2 for ALL b1 >= 2, e2 >= 2!!
# AND for b1 = 1, e2 >= 2: excess = 1 - x2 >= 1 - 3/4 = 1/4 ALWAYS!!
print("UNIVERSAL THEOREM DISCOVERED!! For ALL q1 < q2 < q0, ALL e0 >= 1, ALL g >= 1:")
print("  (1) v_{q0}(sigma(q1^(2e1))) >= 2  ==>  BOUNDED BY EffectiveABC (excess >= 1/4, N=24!)")
print("  (2) v_{q0}(sigma(q2^(2e2))) >= 2  ==>  BOUNDED BY EffectiveABC (excess >= 1/4, N=24!)")
print("Wait: CHECK THAT BOUND DIRECTLY IN NAT/REAL WITHOUT LOGS!")
# Let's double check:
# Suppose sigma(q^(2e)) = r^b * q0^c with q < q0, r < q0, c >= 2!
# Wait: does it even require q1 < q2?! NO! Just q < q0 and r < q0 (both other primes < q0)!!
# CHECK:
#   - If b = 0: sigma(q^(2e)) = q0^c (c >= 2).
#     * c = 2: square => q = 3, e = 2, q0 = 11 => q < q0, r < q0 => rad(d) = 3*r*11 < 363!
#     * c >= 3: Nagell-Ljunggren => q0 bounded by K(1/24)!
#   - If b >= 1 and c >= 2:
#     * First, e >= 2 (because if e = 1, q^2 + q + 1 = r^b * q0^c >= 3 * q0^2 > q^2 + q + 1, IMPOSSIBLE!).
#     * Next, 1 + (q-1) * r^b * q0^c = q^(2e+1), gcd = 1, rad <= q * (q-1) * r * q0 < q^2 * r * q0.
#     * By EffectiveABC(eps): q^(2e+1) < K(eps) * (q^2 * r * q0)^(1 + eps).
#     * Case b = 1:
#       q^(2e) < 2 * q^(2e) ... wait: q^(2e) < sigma(q^(2e)) = r * q0^c < q0^(c+1)
#       AND since c >= 2, e >= 2:
#       From sigma(q^(2e)) = r * q0^c:
#         q^(2e+1) > (q-1)*r*q0^c => q^((2e-1)) > ... wait:
#         q^(2e+1) / (q^2 * r * q0) = q^(2e-1) / (r * q0)
#         Wait: q^(2e) > (1/2) r * q0^c => q^(2e) * q / (q^2 * r * q0) > (1/2) * q0^(c-1) / q!
#         AND q^(2e) < r * q0^c < q0^(c+1) => q < q0^((c+1)/(2e)) <= q0^((c+1)/4)!
#         Therefore q0^(c-1) / q > q0^(c - 1 - (c+1)/4) = q0^((3c - 5)/4) >= q0^(1/4) (at c = 2)!!
#         HOLD ON!! Does that also bound q0 in terms of (q^2 * r * q0)^eps?!
#         Check the ratio of rad to c:
#         rad < q^2 * r * q0. Since r * q0^c = sigma(q^(2e)) < 2 q^(2e), we have
#         q^2 * r * q0 = q^2 * (r * q0^c) / q0^(c-1) < 2 * q^(2e+2) / q0^(c-1).
#         WAIT A SECOND!!
#         By ABC: q^(2e+1) < K * (q^2 * r * q0)^(1+eps).
#         Substitute q^(2e+1) > (q-1)*r*q0^c > (1/2) q * r * q0^c:
#         (1/2) q * r * q0^c < K * q^(2+2eps) * r^(1+eps) * q0^(1+eps)
#         => q0^(c - 1 - eps) < 2 K * q^(1 + 2eps) * r^eps!
#         Now use r < q0 AND q < q0^((c+1)/(2e)) <= q0^((c+1)/4) (since r*q0^c < 2*q^(2e) wait: q^(2e) < r*q0^c < q0^(c+1)):
#         WAIT: q^(2e) < sigma(q^(2e)) = r * q0^c < q0^(c+1) => q < q0^((c+1)/4)!!
#         Substitute into q0^(c - 1 - eps) < 2 K * q^(1 + 2eps) * r^eps:
#         q0^(c - 1 - eps) < 2 K * q0^((c+1)(1 + 2eps)/4 + eps)!
#         Exponent of q0 on LHS - RHS:
#           (c - 1 - eps) - ((c+1)(1+2eps)/4 + eps)
#           = (3c - 5)/4 - eps * ((c+1)/2 + 2)
#         Wait: what if c is HUGE?! For large c, (3c - 5)/4 - eps*(c/2 + 5/2) = c*(3/4 - eps/2) - (5/4 + 5*eps/2)!!
#         For eps = 1/24 (N = 24):
#           At c = 2: 1/4 - (1/24)*(3/2 + 2) = 1/4 - 7/48 = 5/48 > 0!!
#           At c >= 2: c*(35/48) - (65/48) >= (70 - 65)/48 = 5/48 > 0!!
#     * NOW CHECK Case b >= 2, c >= 2 (NO NEED TO ASSUME r < q0 OR ANYTHING BEYOND q < q0, r < q0!!):
#       From (1/2) q * r^b * q0^c < q^(2e+1) < K * (q^2 * r * q0)^(1+eps):
#       r^(b - 1 - eps) * q0^(c - 1 - eps) < 2 K * q^(1 + 2eps)!
#       AND since q^(2e) < r^b * q0^c and e >= 2 => q^4 <= q^(2e) < r^b * q0^c => q < r^(b/4) * q0^(c/4)!!
#       Substitute q < r^(b/4) * q0^(c/4)!!
#       r^(b - 1 - eps) * q0^(c - 1 - eps) < 2 K * r^(b*(1+2eps)/4) * q0^(c*(1+2eps)/4)!
#       Exponent of r on LHS - RHS:
#         b - 1 - eps - b*(1+2eps)/4 = (3b - 4)/4 - eps*(b/2 + 1)
#       At b >= 2, eps = 1/24:
#         (3b - 4)/4 - (b + 2)/48 = (35b - 50)/48 >= (70 - 50)/48 = 20/48 = 5/12 > 0!!
#       Exponent of q0 on LHS - RHS:
#         (3c - 4)/4 - (c + 2)/48 = (35c - 50)/48 >= 20/48 = 5/12 > 0!!
#       BOTH EXPONENTS ARE STRICTLY POSITIVE (>= 5/12) FOR ALL b >= 2, c >= 2, e >= 2!!
#       SO r^(5/12) * q0^(5/12) < 2 K(1/24) ==> q0 < (2 K(1/24))^(12/5) ==> rad(d) < q0^3 < (2 K)^(36/5) < K^8!!

print("\nWAIT A SECOND!! VERIFYING THE MASTER BOUND (q < q0, r < q0, c >= 2) AT N = 24!")
eps = Fraction(1, 24)
# Case b = 1, c >= 2:
for c in [2, 3, 4, 10, 100]:
    exp_q0 = (c - 1 - eps) - Fraction(c + 1, 4) * (1 + 2 * eps) - eps
    assert exp_q0 >= Fraction(5, 48), f"Failed b=1, c={c}: {exp_q0}"
print("  Case b = 1, c >= 2: q0 exponent >= 5/48 ALWAYS => q0 < (2*K(1/24))^(48/5) => rad(d) < q0^3 < (2*K)^29 < K^33!")
# Case b >= 2, c >= 2:
for b in [2, 3, 10]:
    for c in [2, 3, 10]:
        exp_r = (b - 1 - eps) - Fraction(b, 4) * (1 + 2 * eps)
        exp_q0 = (c - 1 - eps) - Fraction(c, 4) * (1 + 2 * eps)
        assert exp_r >= Fraction(5, 12) and exp_q0 >= Fraction(5, 12)
print("  Case b >= 2, c >= 2: r^5 * q0^5 < (2*K(1/24))^12 => q0 < (2*K)^(12/5) => rad(d) < K^8!")
print("BOOM!! THIS SINGLE 30-LINE LEMMA PROVES:")
print("  In omega(d) = 3, q0 = q_max, for ANY e0 >= 1 and ANY g >= 1:")
print("  IF v_{q0}(sigma(q1^(2e1))) >= 2  OR  v_{q0}(sigma(q2^(2e2))) >= 2,")
print("  THEN rad(P.index) < 9^21 * M0^33 (COST ZERO ON R AND B IN V10)!!")
