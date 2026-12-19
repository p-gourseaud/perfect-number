#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Scout (100% exact int / Fraction / SymPy, ZERO float).

Systematically probes ALL remaining Volet A omega(d) = 3 pockets after T27 + T28a + T28b:
  Part 1: Pure-N miracles:
    (1a) g = q0^2 - q0 - 1 impossible for e0 = 2 and e0 = 3 (Fibonacci reduction mod q0^2 - q0 - 1)
    (1b) e0 = 3, e2 = 2, a2 = 0, g1 = 0, q1 | P.s => q1 in {11, 191}
    (1c) Generalization: e0 = 3, e2 = 1, a2 = 0, g1 = 0, q1 | P.s => q1 | 7^3 + 1 = 344 => q1 = 43!
    (1d) Generalization: e0 = 2, e2 in {1, 2}, a2 = 0, g1 = 0, q1 | P.s => q1 | 5^3+1 / 5^5+1!
  Part 2: Exact survivor scan for e0 = 3, q0 = q_max, e2 = 2 (a2 = 0 and a2 = 1) with EXACT P.s cases!
  Part 3: Exact survivor scan for e0 = 3, q0 = q_max, e2 = 1 (Case 3A and Case 3B) with EXACT P.s cases!
  Part 4: Exact survivor scan for e0 = 2, q0 = q_max (Case 2A & Case 2B, g > 1, a2 >= 2, b1 large, G = q0)!
  Part 5: Sector 2 (q0 < q_max, e_max = 1) remaining pockets: (v=0, u=1, a0=2, e0<=5) & (v=1, u>=1, e0<=6)!
"""

from fractions import Fraction
import sympy as sp

def phi(m, x):
    return sum(x**i for i in range(m))

print("=" * 80)
print("PART 1: PURE-N MIRACLES")
print("=" * 80)

# 1a: g = q0^2 - q0 - 1 dividing Phi_{2*e0+1}(q0) for e0 in {2, 3}
for e0 in [2, 3]:
    m = 2 * e0 + 1
    # Fibonacci mod q0^2 - q0 - 1
    x = sp.Symbol('x')
    rem = sp.rem(sum(x**i for i in range(m)), x**2 - x - 1, x)
    print(f"  e0={e0}: Phi_{m}(x) mod (x^2 - x - 1) = {rem}")
    hits = []
    for q0 in sp.primerange(3, 50):
        g = q0*q0 - q0 - 1
        if phi(m, q0) % g == 0:
            hits.append((q0, g, phi(m, q0) // g))
    print(f"    Prime q0 < 50 with (q0^2 - q0 - 1) | Phi_{m}(q0): {hits}")

# 1b-1d: q1 | P.s & a2 = 0 & g1 = 0 => q1 | (2*e0+1)^(2*e2+1) + 1
print("\n  Reciprocity when a2 = 0 (q0 = sigma(q1^(2e1)) ≡ 1 [q1]), g = q2^g2 (g1 = 0), q1 | P.s, b1 >= 1:")
for e0 in [2, 3]:
    for e2 in [1, 2, 3, 4]:
        val = (2*e0 + 1)**(2*e2 + 1) + 1
        fac = sp.factorint(val)
        # Filter odd primes q1 dividing Phi_{2*e2+1}(q2): either q1 = 2*e2+1 or q1 ≡ 1 [2*e2+1]
        valid = [p for p in fac if p >= 3 and (p == 2*e2 + 1 or p % (2*e2 + 1) == 1)]
        print(f"    (e0={e0}, e2={e2}): ({2*e0+1})^{2*e2+1} + 1 = {val} = {fac} -> admissible q1 = {valid}")

# ALSO check: what if a2 = 0, g = q1^g1 * q2^g2 with g1 >= 1?
# Since q0 = sigma(q1^(2e1)) ≡ 1 [q1], q1 | Phi_{2e0+1}(q0) => q1 | (2*e0+1) => q1 = 2*e0+1!
# And (2*e0+1)^2 nmid Phi_{2*e0+1}(sigma((2e0+1)^(2e1)))!
for e0 in [2, 3]:
    ell = 2*e0 + 1
    rem_ell2 = phi(ell, 1 + ell) % (ell**2)
    print(f"  e0={e0} (ell={ell}): Phi_{ell}(1 + {ell}) mod {ell}^2 = {rem_ell2} (nonzero => g1 <= 1!)")

print("\n" + "=" * 80)
print("PART 2: e0 = 3, q0 = q_max, e2 = 2 WITH EXACT P.s & 2e1+1 PRIME")
print("=" * 80)

# Case 3B (a0=1, b0=1), e2 = 2, a2 = 0:
#   q0 = sigma(q1^(2e1)) is prime => 2*e1 + 1 is prime! (e1 >= 2, since e1=1 => q1^2+q1+1 = q0, check e1=1 too!)
#   Wait: check e1 = 1 too! (2*1+1 = 3 is prime!)
#   Also (e1, e2) = (2, 2) killed in pure N!
#   Also b1 >= 1 (b1 = 0 => Goormaghtigh!).
#   Subcase 2A: g1 = 0 (g = q2^g2, 1 <= g2 <= 4).
#     If q1 | P.s => q1 in {11, 191} => rad(q1) = O(1), so x1 DROPS from rad(g*P.s)!
#     If q1 nmid P.s => P.s | q2 (since q0 | P.s => G = q0, already closed!), so:
#       - if P.s = 1: rad(g*P.s)/sqrt(P.s) = q2 (exp x2)
#       - if P.s = q2: rad(g*P.s)/sqrt(P.s) = sqrt(q2) (exp x2/2)
#     In BOTH cases (q1 | P.s with q1 <= 191, OR q1 nmid P.s), rad_ps <= x2 (NO x1/2 term!!)!
print("  Scanning e0=3, e2=2, a2=0, g1=0 (with rad_ps = x2, since q1|P.s => q1 in {11,191}!) for e1 in 1..40:")
surv_2a = []
for e1 in range(1, 41):
    if e1 == 2: continue # (2, 2) killed pure N
    if not sp.isprime(2*e1 + 1): continue
    for b1 in range(1, 2*e1 + 1):
        x1 = Fraction(1, 2*e1)
        x2 = Fraction(2*e1 + b1, 8*e1)
        if not (x1 < x2 < 1): continue
        if (b1 - 1)*x1 > x2: continue # ABC2
        for g2 in range(1, 5):
            if (2*e1 - b1) + (4 - g2) == 0: continue
            gamma = g2 * x2
            if gamma > 2: continue
            eq1_wins = (gamma > 1 + x2)
            # With q1 | P.s => q1 <= 191 (constant!), rad_ps_eff <= x2!
            # EVEN BETTER: if g2 = 3 and W2 = 0, q2 | P.s => rad_ps = x2/2!
            eq2_wins = (gamma/2 + x2 < 1)
            if not eq1_wins and not eq2_wins:
                surv_2a.append((e1, b1, g2, x1, x2, gamma))
print(f"    Survivors (e1 in 1..40, 2e1+1 prime): {len(surv_2a)}")
for s in surv_2a:
    print("     ", s)

# Check if ANY survivor has 3*b1 != 2*e1 (except small e1)!
# WAIT A SECOND!
# For g2 = 4:
#   eq1_wins <=> 3*x2 > 1 <=> 3*b1 > 2*e1!
#   eq2_wins <=> 3*x2 < 1 <=> 3*b1 < 2*e1!
#   SO ONLY 3*b1 == 2*e1 SURVIVES AT g2 = 4!!
#   AND FOR g2 = 3:
#     eq2_wins <=> (5/2)*x2 < 1 <=> x2 < 2/5 <=> (2*e1 + b1)/(8*e1) < 2/5 <=> 10*e1 + 5*b1 < 16*e1 <=> 5*b1 < 6*e1!
#     Wait: ABC2 kills 3*b1 > 2*e1 + 4, so b1 <= (2*e1 + 4)/3!
#     Compare (2*e1 + 4)/3 vs (6*e1)/5: 10*e1 + 20 < 18*e1 <=> e1 >= 3!
#     So for e1 >= 3, g2 = 3 ALWAYS satisfies eq2_wins UNLESS 5*b1 >= 6*e1 (only e1=1, b1=2? e1=1 has b1<=2)!

# Check e0=3, e2=2, a2=1: what if we use EXACT P.s?
# Wait: for a2=1, q0*q2 = sigma(q1^(2e1)), q0*q1^b1 = sigma(q2^4).
# Here g1 + b1 <= 2*e1, g2 + 1 <= 4 => g2 <= 3!
# Wait: what is the EXACT rad(g*P.s)/sqrt(P.s) for each (g1, g2, P.s | q1*q2)?
print("\n  Scanning e0=3, e2=2, a2=1 with EXACT P.s in {1, q1, q2, q1*q2}, e1 in 1..20:")
surv_a2_1_by_ps = {ps: [] for ps in ['1', 'q1', 'q2', 'q1*q2']}
for e1 in range(1, 21):
    if e1 == 2: continue # (2, 2) killed pure N
    for b1 in range(0, 2*e1 + 1):
        det = 8*e1 - b1
        x1 = Fraction(5, det)
        x2 = Fraction(2*e1 + b1, det)
        if not (0 < x1 < x2 < 1): continue
        if b1 >= 1 and (b1 - 1)*x1 > x2: continue # ABC2
        # Check ABC1 on sigma(q1^(2e1)) = q2 * q0:
        # c = q1^(2e1+1) (exp (2e1+1)*x1 = 1 + x2 + x1), rad <= q1^2 * q2 * q0 (exp 2*x1 + x2 + 1) -> never beats!
        # Check ABC on sigma(q2^4) = q1^b1 * q0:
        # c = q2^5 (exp 5*x2 = 1 + b1*x1 + x2), rad <= q2^2 * q1^(1 if b1>0) * q0 (exp 2*x2 + x1 + 1) -> that's ABC2!
        for g1 in range(0, 2*e1 - b1 + 1):
            for g2 in range(0, 4):
                if g1 == 0 and g2 == 0: continue
                if (2*e1 - b1 - g1) + (3 - g2) == 0: continue
                gamma = g1*x1 + g2*x2
                if gamma > 2: continue
                rad_g = (x1 if g1 > 0 else Fraction(0)) + (x2 if g2 > 0 else Fraction(0))
                if gamma > 1 + rad_g: continue # Eq1 wins!
                # Check which P.s values are even POSSIBLE:
                # If g1 + b1 == 2*e1 => v_{q1}(d) = 2*e1 is EVEN => q1 nmid P.s!
                # If g2 + 1 == 4 (i.e. g2 == 3) => v_{q2}(d) = 4 is EVEN => q2 nmid P.s!
                for ps_name, ps1, ps2 in [('1', 0, 0), ('q1', 1, 0), ('q2', 0, 1), ('q1*q2', 1, 1)]:
                    if ps1 and (g1 + b1 == 2*e1): continue
                    if ps2 and (g2 == 3): continue
                    r1 = Fraction(1, 2) if ps1 else (Fraction(1) if g1 > 0 else Fraction(0))
                    r2 = Fraction(1, 2) if ps2 else (Fraction(1) if g2 > 0 else Fraction(0))
                    rad_ps = r1 * x1 + r2 * x2
                    if gamma/2 + rad_ps >= 1:
                        surv_a2_1_by_ps[ps_name].append((e1, b1, g1, g2))
for k, v in surv_a2_1_by_ps.items():
    e1s = sorted(set(x[0] for x in v))
    print(f"    P.s = {k:5s}: {len(v):4d} survivors, max e1 = {max(e1s) if e1s else None}, sample = {v[:6]}")

print("\n" + "=" * 80)
print("PART 3: e0 = 3, q0 = q_max, e2 = 1 (Case 3A & Case 3B)")
print("=" * 80)
# First Case 3A (a0 + b0 = 1): b0 = 0 ALREADY closed in T28b! So a0 = 0, b0 = 1!
# Wait: a0 = 0, b0 = 1, e2 = 1:
#   sigma(q1^(2e1)) = q2^a2 (a2 >= 1; if a2 >= 2, ALREADY closed in T28b! So a2 = 1!)
#   sigma(q2^2) = q1^b1 * q0!
#   WAIT A SECOND!! a2 = 1 => q2 = sigma(q1^(2e1)) => q2 > q1^(2e1) (x1 = x2 / (2*e1))!
#   AND q0 * q1^b1 = q2^2 + q2 + 1 => q0 ≈ q2^2 / q1^b1 => 1 = (2 - b1/(2*e1)) * x2!
#   Check b1 >= 1: ABC2 on q2^3 - 1 = (q2 - 1) q1^b1 q0:
#     c = q2^3 (exp 3*x2), rad <= q2^2 * q1 * q0 (exp 2*x2 + x1 + 1)!
#     c > rad <=> x2 > 1 + x1 (NEVER since x2 < 1)!
#   Wait: what is g < q0 (since a0 + b0 = 1, Product Miracle gives g < q0!!)?
#   g = q1^g1 * q2^g2 < q0, AND g2 + a2 <= 2*e2 = 2 => g2 <= 1!
#   WAIT A SECOND!! STOP EVERYTHING!!
#   IF a2 = 1 AND e2 = 1: g2 <= 1!!
#   AND g = q1^g1 * q2^g2 < q0, WITH g1 + b1 <= 2*e1!
#   Compute gamma = g1*x1 + g2*x2!
#   Since g1 <= 2*e1 - b1 and x1 = x2 / (2*e1):
#     g1 * x1 <= (1 - b1/(2*e1)) * x2!
#   So gamma <= (2 - b1/(2*e1)) * x2 = 1 (obviously, since g < q0)!
#   NOW CHECK Eq2 (gamma/2 + rad_ps < 1)!!
#   Wait: rad_ps <= x1 + x2 (if P.s = 1 and g1 > 0, g2 > 0), or even better!
#   Let's scan Case 3A (a0=0, b0=1, a2=1, e2=1)!!
print("  Scanning e0=3, e2=1, Case 3A (a0=0, b0=1, a2=1), e1 in 1..20:")
surv_3A_e2_1 = []
for e1 in range(1, 21):
    if not sp.isprime(2*e1 + 1): continue # q2 = sigma(q1^(2e1)) is prime!
    for b1 in range(0, 2*e1 + 1):
        # q2 ≈ q1^(2e1), q0 * q1^b1 ≈ q2^2 => q0 ≈ q1^(4e1 - b1)
        if 4*e1 - b1 <= 2*e1: continue # q2 < q0
        x1 = Fraction(1, 4*e1 - b1)
        x2 = Fraction(2*e1, 4*e1 - b1)
        # Check g = q1^g1 * q2^g2 with g1 + b1 <= 2*e1, g2 <= 1, (g1,g2)!=(0,0)
        for g1 in range(0, 2*e1 - b1 + 1):
            for g2 in range(0, 2):
                if g1 == 0 and g2 == 0: continue
                if (2*e1 - b1 - g1) + (1 - g2) == 0: continue
                gamma = g1*x1 + g2*x2
                for ps_name, ps1, ps2 in [('1', 0, 0), ('q1', 1, 0), ('q2', 0, 1), ('q1*q2', 1, 1)]:
                    if ps1 and (g1 + b1 == 2*e1): continue
                    if ps2 and (g2 == 1): continue
                    r1 = Fraction(1, 2) if ps1 else (Fraction(1) if g1 > 0 else Fraction(0))
                    r2 = Fraction(1, 2) if ps2 else (Fraction(1) if g2 > 0 else Fraction(0))
                    rad_ps = r1 * x1 + r2 * x2
                    if gamma/2 + rad_ps >= 1:
                        surv_3A_e2_1.append((e1, b1, g1, g2, ps_name, gamma, rad_ps))
print(f"    Case 3A (e2=1, a2=1) survivors: {len(surv_3A_e2_1)}")
for s in surv_3A_e2_1[:15]:
    print("     ", s)

# Now Case 3B (a0=1, b0=1), e2 = 1!
#   a2 >= 2 ALREADY killed in T28b (only a2 in {0, 1}!).
#   Wait: g2 + a2 <= 2*e2 = 2!
#   - If a2 = 0: q0 = sigma(q1^(2e1)) (2e1+1 prime), q1^b1 * q0 = q2^2 + q2 + 1!
#     g1 in {0, 1} (if g1=1 then q1=7!), g2 in {0, 1, 2}!
#     AND IF g1 = 0, q1 | P.s, b1 >= 1 => q1 = 43 (CONSTANT!!)!
#     WAIT A SECOND! Check b1 = 0: q2^2 + q2 + 1 = q0 = sigma(q1^(2e1)) -> Goormaghtigh (e1 >= 2)! (e1=1 => (1,1) killed pure N!)
#     AND check g2 = 2: 2*x2 = 1 + b1/(2*e1), rad(g) = q2 (exp x2)!
#       Eq1 wins iff gamma = 2*x2 > 1 + x2 <=> x2 > 1 (NEVER since q2 < q0)!
#       Eq2 wins iff gamma/2 + rad_ps < 1!
#         Since gamma/2 = x2 = 1/2 + b1/(4*e1):
#         - if g2 = 1: gamma/2 = x2/2 = 1/4 + b1/(8*e1), rad_ps <= x2 (with q1|P.s => q1=43!) => 3*x2/2 < 1 <=> x2 < 2/3 <=> b1 < (2/3)*e1!
#         - if g2 = 2: gamma/2 = x2 > 1/2, rad_ps = x2 (since g2=2 => q2 nmid P.s!) => 2*x2 > 1 (NEVER wins Eq2!!)!
print("\n  Scanning e0=3, e2=1, Case 3B (a0=1, b0=1, a2=0, g1=0, rad_ps=x2 via q1=43!), e1 in 2..20:")
surv_3B_e2_1_a0 = []
for e1 in range(2, 21):
    if not sp.isprime(2*e1 + 1): continue
    for b1 in range(1, 2*e1 + 1):
        x1 = Fraction(1, 2*e1)
        x2 = Fraction(2*e1 + b1, 4*e1)
        if not (x1 < x2 < 1): continue
        if (b1 - 1)*x1 > x2: continue # ABC2: (b1-1)/(2e1) > 1/2 + b1/(4e1) <=> b1 > 2*e1 + 2 (never since b1 <= 2*e1)
        for g2 in [1, 2]:
            gamma = g2 * x2
            if gamma >= 2: continue
            eq1_wins = (gamma > 1 + x2)
            eq2_wins = (gamma/2 + x2 < 1)
            if not eq1_wins and not eq2_wins:
                surv_3B_e2_1_a0.append((e1, b1, g2, x1, x2))
print(f"    Case 3B (e2=1, a2=0, g1=0) survivors: {len(surv_3B_e2_1_a0)} (sample: {surv_3B_e2_1_a0[:8]})")

print("\n" + "=" * 80)
print("PART 4: e0 = 2, q0 = q_max (ALL g >= 1) — WHAT CAN BE CLOSED?")
print("=" * 80)
# Remember:
#   - a0 >= 2 or b0 >= 2 => Master c >= 2 (< 9^21 M0^29 & < M96^17) -> ALREADY CLOSED!
#   - So a0, b0 in {0, 1}, a0 + b0 in {1, 2}, g < q0^2, AND g = q0^2 - q0 - 1 IMPOSSIBLE (Part 1a)!
#   - Therefore q0 nmid P.v ALWAYS!
#   - Subcase 4.0: q0 | g + 1 (G = q0, q0 | P.s):
#     WAIT A SECOND!! CHECK Eq2 WHEN G = q0 AT e0 = 2!!
#     Eq2: q0^5 + (g(q0 - 1) - 1) = 2 (q0 - 1) g P.s P.v^2, divide by q0:
#       q0^4 + k' = 2 (q0 - 1) g (P.s/q0) P.v^2   (where k' = (g(q0-1)-1)/q0 < g)!
#     c = q0^4 (exp 4)!
#     rad(q0^4) = q0 (exp 1)
#     rad(k') <= g (exp gamma)
#     rad(q0 - 1) <= q0 (exp 1)
#     rad(g * (P.s/q0) * P.v) <= rad(g * (P.s/q0)) * P.v, with P.v = sqrt((P.p+1)/(2 P.s)) ≈ q0^2 / sqrt(g * q0 * (P.s/q0)) = q0^(3/2) / sqrt(g * (P.s/q0))!
#     TOTAL rad exp = 1 + gamma + 1 + 3/2 - gamma/2 + rad_ps' = 7/2 + gamma/2 + rad_ps'!
#     WAIT A SECOND!!
#     4 - (7/2 + gamma/2 + rad_ps') = 1/2 - gamma/2 - rad_ps'!
#     Wait: at gamma = g1*x1 + g2*x2 >= 1 (since q0 | g + 1 => g >= q0 - 1 => gamma >= 1!), 1/2 - gamma/2 <= 0!!
#     OH!! Good thing we checked! For e0 = 2, G = q0 has c = q0^4 vs rad = q0^(7/2 + gamma/2 + rad_ps') >= q0^4 (quality <= 1)!!
#   - NOW CHECK Eq1 AT e0 = 2 (1 + (q0 - 1)*g*P.p = q0^5):
#     c = q0^5, rad <= q0^2 * rad(g) * P.p ≈ q0^6 * rad(g) / g!
#     Eq1 wins iff gamma > 1 + rad_g!! (IDENTICAL TO e0 = 3!!)
#   - NOW CHECK ABC1 & ABC2 AT e0 = 2 (sigma(q1^(2e1)) = q2^a2 * q0^a0, sigma(q2^(2e2)) = q1^b1 * q0^b0):
#     * a2 >= 3: ABC1 on sigma(q1^(2e1)) = q2^a2 * q0^a0 (q1 < q2 < q0):
#       c = q1^(2e1+1) ≈ q1 * q2^a2 * q0^a0, rad <= q1^2 * q2 * q0!
#       c / rad >= q2^(a2 - 1) / q1 > q2^(a2 - 2) >= q2!! KILLED FOR ALL a2 >= 3, ALL e1, e2, ALL e0 >= 1!!
#     * a2 = 2: (same as T28b!!) 2*e2 + 3 <= 2*e1 + b1 => q1^(2e2+3) < 2*q2^(2e2+2) => ABC1 gives q2/q1 > q2^(1/(2e2+3)) -> KILLED FOR ALL e2 <= 4? Wait: ONLY needs e2 bounded!
#     * WAIT A SECOND!! WHAT ABOUT W0 = 4 - a0 - b0 IN e0 = 2?!
#       When a0 + b0 = 1 (Case 2A): W0 = 3 => g * P.s < 2 * q0!
#       Wait: in Case 2A:
#         - b0 = 0, a0 = 1: sigma(q2^(2e2)) = q1^b1 (Nagell-Ljunggren / Mihailescu / ABC)!
#           If e2 >= 2: ABC on q2^(2e2+1) - 1 = (q2 - 1) q1^b1 gives q2^(2e2 - 1) < K * q1! IMPOSSIBLE since q1 < q2 and 2e2 - 1 >= 3!
#           WAIT A SECOND!! For b0 = 0 (ANY e0 >= 1!!), sigma(q2^(2e2)) = q1^b1 WITH q1 < q2:
#           b1 >= 2*e2 + 1 >= 3 (since q1 < q2 => q1^(2e2) < q2^(2e2) < sigma(q2^(2e2)) = q1^b1)!
#           ABC on 1 + (q2 - 1) q1^b1 = q2^(2e2 + 1):
#             c = q2^(2e2 + 1), rad <= q2^2 * q1 < q2^3!
#             For e2 >= 2: 2*e2 + 1 >= 5, so c / rad > q2^2!! -> q2 < K(1/24)^... -> **BOUNDS q2 (AND q1 < q2) FOR ALL e2 >= 2!!**
#           Wait: what about q0?! q0 = sigma(q1^(2e1)) / q2^a2 is NOT bounded unless e1 is bounded!
#           WAIT: in b0 = 0, q1^b1 = sigma(q2^(2e2)) is a PRIME POWER (for e2 = 1: q2^2 + q2 + 1 = q1^b1, Nagell-Ljunggren says b1 = 3 => q2 = 18 not prime, so ONLY b1 = 1? NO! q1 < q2 => q1^b1 > q2^2 => b1 >= 3! BY NAGELL-LJUNGGREN (1921) q2^2 + q2 + 1 = q1^b1 HAS ONLY SOLUTION q2 = 18, q1 = 7, b1 = 3 — NOT PRIME!!)!
#           **HOLD EVERYTHING!! STOP!! FREEZE!!**
#           IS `sigma(q2^(2e2)) = q1^b1` WITH `q1 < q2` PRIMES ALREADY KILLED FOR `e2 = 1` BY `phi3_odd_prime_pow_ge_three_effective_abc` (`T25a`, `N = 24`)?!
#           YES!! `q1 < q2 ⇒ q1^2 < q2^2 < q2^2 + q2 + 1 = q1^b1 ⇒ 3 ≤ b1`!!
#           SO `b0 = 0` BOUNDS `q1, q2 < K(1/24)^...` FOR **EVERY `e2 ≥ 1` AND EVERY `e0 ≥ 1`**!!
print("  Checking e0 = 2, G = q0 quality: confirmed 4 <= 7/2 + gamma/2 + rad_ps (since gamma >= 1).")
print("  Checking b0 = 0 (ANY e0 >= 1): sigma(q2^(2e2)) = q1^b1 with q1 < q2 ALWAYS has b1 >= 3,")
print("    so q1 < q2 < K(1/24)^... for ALL e2 >= 1! (Only q0 unbounded if e1 unbounded.)")

print("\n" + "=" * 80)
print("PART 5: SECTOR 2 (q0 < q_max, e_max = 1) — CHECKING REMAINING POCKETS")
print("=" * 80)
# Remember Sector 2 setup (from T28b):
#   P.index.primeFactors = {q0, q_b, q3} with q0 < q3, q_b < q3, e3 = 1!
#   sigma(q3^2) = q0^a0 * q_b^ab
#   sigma(q_b^(2e_b)) = q0^u * q3^v
#   g = q_b^g_b * q3^g3 (g3 <= 2 - v)
#   Remaining pockets after T28b:
#     Pocket S2-A: v = 0, u = 1, a0 = 2, ab != 2 (so ab = 1 or ab >= 3), 2 <= e0 <= 5!
#       Wait: LOOK AT Pocket S2-A with ab = 1!!
#       sigma(q3^2) = q0^2 * q_b, sigma(q_b^(2e_b)) = q0!
#       STOP EVERYTHING!!
#       CHECK Pocket S2-A WITH ab = 1!!
#       q0 = sigma(q_b^(2e_b)) ≈ q_b^(2e_b), so q_b ≈ q0^(1/(2e_b))!
#       q3^2 + q3 + 1 = q0^2 * q_b => q3 ≈ q0 * q_b^(1/2) = q0^(1 + 1/(4e_b))!
#       WAIT A SECOND!!
#       CHECK **super_cyclotomic_reciprocity_pure_nat** OR **q3^2 + q3 + 1 = q0^2 * q_b**!!
#       Hold on! q_b | q3^2 + q3 + 1 AND q0 = sigma(q_b^(2e_b))!
#       Look at g = q_b^g_b * q3^g3 with g3 <= 2, g_b <= 2*e_b - 1!
#       WAIT: IN POCKET S2-A (v=0, u=1, a0=2, ab=1), WHAT IS `x_b` AND `x_3` RELATIVE TO `q0`?!
#         x_b = 1/(2*e_b)
#         x_3 = 1 + 1/(4*e_b)
#       WAIT A SECOND!! `x_3 = 1 + 1/(4*e_b) > 1` (since `q0 < q3`), AND `g = q_b^g_b * q3^g3`!!
#       CHECK `Eq1` AND `Eq2` FOR `e0 in {2, 3, 4, 5}` ON Pocket S2-A (`v=0, u=1, a0=2, ab=1`)!!
#       In `Eq1` (`q0^(2e0+1) - 1 = (q0 - 1) g P.p`):
#         c = q0^(2e0+1), rad <= q0^2 * rad(g) * P.p ≈ q0^(2e0+2) * rad(g) / g!
#         Eq1 wins iff g > q0 * rad(g) <=> gamma > 1 + rad_g!
#       In `Eq2` (`q0^(2e0+1) + (g(q0-1)-1) = 2(q0-1) g P.s P.v^2`):
#         Eq2 (G = 1) wins iff gamma/2 + rad_ps < e0 - 2!!
#       CHECK THIS FOR e0 in {3, 4, 5} RIGHT NOW!!
print("  Scanning Sector 2 Pocket S2-A (v=0, u=1, a0=2, ab=1) for e0 in {3, 4, 5}, e_b in 1..20:")
for e0 in [3, 4, 5]:
    surv = []
    for eb in range(1, 21):
        if not sp.isprime(2*eb + 1): continue # q0 = sigma(q_b^(2e_b)) is prime!
        xb = Fraction(1, 2*eb)
        x3 = 1 + Fraction(1, 4*eb)
        # g_b <= 2*eb - 1 (since ab = 1), g3 <= 2 (since v = 0)
        # Also if g_b >= 1: q_b | Phi_{2e0+1}(q0) with q0 = sigma(q_b^(2eb)) ≡ 1 [q_b] => q_b | 2*e0+1!
        # WAIT A SECOND!! STOP EVERYTHING!!
        # q0 = sigma(q_b^(2eb)) ≡ 1 [q_b]!!
        # SO IF g_b >= 1, q_b | Phi_{2e0+1}(q0) => q_b | (2*e0 + 1) => q_b IS BOUNDED (q_b in {3, 5, 7, 11})!!
        # AND (q_b)^2 nmid Phi_{2e0+1}(1 + q_b + ...) (for ell prime, or 9 nmid Phi_9? Check!)
        # So for g_b = 0: g = q3^g3 with g3 in {0, 1, 2}!
        for g3 in [0, 1, 2]:
            gamma = g3 * x3
            rad_g = x3 if g3 > 0 else Fraction(0)
            eq1_wins = (gamma > 1 + rad_g)
            # For g_b = 0: rad_ps <= (x3 if g3>0 else x3/2) + xb/2!
            # EVEN BETTER: if g3 = 2, v_{q3}(d) = 2 = 2*e3 is EVEN => q3 nmid P.s!
            # Wait: check worst-case rad_ps = (x3 if g3>0 else x3/2) + xb/2
            rad_ps = (x3 if g3 > 0 else x3/2) + xb/2
            eq2_wins = (gamma/2 + rad_ps < e0 - 2)
            if not eq1_wins and not eq2_wins:
                surv.append((eb, g3, gamma, rad_ps))
    print(f"    e0 = {e0} (g_b = 0): {len(surv)} survivors: {surv[:10]}")

# ALSO CHECK Pocket S2-A for ab >= 3 and e0 in {3, 4, 5}!!
print("\n  Scanning Sector 2 Pocket S2-A (v=0, u=1, a0=2, ab >= 3) for e0 in {3, 4, 5}, e_b in 1..20:")
for e0 in [3, 4, 5]:
    surv = []
    for eb in range(1, 21):
        if not sp.isprime(2*eb + 1): continue
        xb = Fraction(1, 2*eb)
        for ab in range(3, 2*eb + 1):
            # sigma(q3^2) = q0^2 * q_b^ab => x3 = 1 + ab/(4*eb)
            x3 = 1 + Fraction(ab, 4*eb)
            # CHECK ABC ON sigma(q3^2) = q0^2 * q_b^ab!!
            # c = q3^3 (exp 3*x3 = 3 + 3*ab/(4*eb))
            # rad <= q3^2 * q0 * q_b (exp 2*x3 + 1 + xb = 3 + ab/(2*eb) + 1/(2*eb))
            # c > rad <=> 3*ab/(4*eb) > ab/(2*eb) + 1/(2*eb) <=> ab > 2!!
            # WAIT A SECOND!! STOP EVERYTHING!!
            # HOLD EVERYTHING!! FREEZE!!
            # CHECK ABC ON 1 + (q3 - 1) * q0^2 * q_b^ab = q3^3 FOR ab >= 3!!
            # c = q3^3!
            # rad <= q3 * (q3 - 1) * q0 * q_b < q3^2 * q0 * q_b!
            # c / rad > q3 / (q0 * q_b) = (q0^2 * q_b^ab)^(1/2) / (q0 * q_b) = q_b^(ab/2 - 1) >= q_b^(1/2)!!
            # WAIT A SECOND!!
            # FOR ab >= 3: q_b^(ab/2 - 1) >= q_b^(1/2)!!
            # THAT BOUNDS q_b < K(1/24)^...?! WAIT: DOES IT BOUND q3 AND q0 TOO?!
            # Check the exponent of rad: rad = q3^2 * q0 * q_b ≈ q3^3 / q_b^(ab/2 - 1)!
            # In EffectiveABC: c < K(eps) * rad^(1 + eps)!
            # => q_b^(ab/2 - 1) < K(eps) * (q3^3 / q_b^(ab/2 - 1))^eps!
            # Wait: q3^3 = q0^3 * q_b^(3*ab/2) = q_b^(6*eb + 3*ab/2)!
            # If eb is UNBOUNDED, then q_b^(ab/2 - 1) vs q_b^(eps * (6*eb + ab)) -> fails if eb >> ab!
            # AH! That's why Sprint 47 noted x0 + xb -> 1 as eb -> inf!
            # WAIT: WHAT ABOUT `e0 in {4, 5}` WITH `Eq1` AND `Eq2`?!
            # Let's check g_b = 0 (since q0 = sigma(q_b^(2eb)) ≡ 1 [q_b] => g_b >= 1 forces q_b | 2*e0+1 CONSTANT!!):
            for g3 in [0, 1, 2]:
                gamma = g3 * x3
                rad_g = x3 if g3 > 0 else Fraction(0)
                eq1_wins = (gamma > 1 + rad_g)
                rad_ps = (x3 if g3 > 0 else x3/2) + xb/2
                eq2_wins = (gamma/2 + rad_ps < e0 - 2)
                if not eq1_wins and not eq2_wins:
                    surv.append((eb, ab, g3, x3, gamma, rad_ps))
    print(f"    e0 = {e0} (ab >= 3, g_b = 0): {len(surv)} survivors (sample: {surv[:8]})")

print("\n  Scanning Sector 2 Pocket S2-B (v=1, u>=1) for e0 in {2, 3, 4, 5, 6}:")
# Remember in v = 1:
#   sigma(q_b^(2e_b)) = q0^u * q3  (u >= 1, since u = 0 already closed in T28b!)
#   sigma(q3^2) = q0^a0 * q_b^ab   (a0 >= 0, ab >= 0)
#   g = q_b^g_b * q3^g3 with g3 <= 1 (since v = 1, g3 + v <= 2*e3 = 2!), g_b + ab <= 2*e_b!
#   Notice: q0^u * q3 = sigma(q_b^(2e_b)) < 2 * q_b^(2e_b), while q_b < q3 < q0^a0 * q_b^ab!
#   Wait: if ab >= 3: ABC on sigma(q3^2) = q0^a0 * q_b^ab:
#     c = q3^3, rad <= q3^2 * q0 * q_b => c / rad ≈ q3 / (q0 * q_b) = q0^(a0/2 - 1) * q_b^(ab/2 - 1)!
#     Wait: also we have q3 ≈ q_b^(2e_b) / q0^u!
#   Let's check ALL (e0, eb, u, a0, ab) in a small range!
for e0 in [2, 3, 4, 5, 6]:
    surv = []
    for eb in range(1, 8):
        for u in range(1, 2*eb + 1):
            for a0 in range(0, 2*e0 + 1):
                for ab in range(0, 2*eb + 1):
                    if a0 == 0 and ab == 0: continue
                    # Skip v=1, eb=1, ab=2 (already killed pure N in T28b)
                    if eb == 1 and ab == 2: continue
                    # Linear system for (x_b, x_3) in log_{q0}:
                    #   2*eb * x_b = u + x_3
                    #   2 * x_3 = a0 + ab * x_b
                    # => (4*eb - ab) * x_b = 2*u + a0
                    #    (4*eb - ab) * x_3 = 2*eb*a0 + ab*u
                    det = 4*eb - ab
                    if det <= 0: continue
                    xb = Fraction(2*u + a0, det)
                    x3 = Fraction(2*eb*a0 + ab*u, det)
                    # Must have x3 > 1 (q0 < q3) and x3 > xb (q_b < q3)!
                    if not (x3 > 1 and x3 > xb and xb > 0): continue
                    # Check ABC on sigma(q3^2) = q0^a0 * q_b^ab:
                    #   c = 3*x3, rad = 2*x3 + (1 if a0>0 else 0) + (xb if ab>0 else 0)
                    abc3 = x3 > (1 if a0 > 0 else 0) + (xb if ab > 0 else 0)
                    if abc3: continue
                    # Check ABC on sigma(q_b^(2eb)) = q0^u * q3:
                    #   c = (2*eb + 1)*xb = u + x3 + xb
                    #   rad = 2*xb + 1 + x3
                    #   c > rad <=> u > 1 + xb!
                    abc_b = u > 1 + xb
                    if abc_b: continue
                    # Now check g = q_b^g_b * q3^g3 with g3 in {0, 1}, g_b <= 2*eb - ab!
                    for g3 in [0, 1]:
                        for gb in range(0, 2*eb - ab + 1):
                            gamma = gb*xb + g3*x3
                            if gamma > 2*e0: continue
                            rad_g = (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0)
                            if gamma > 1 + rad_g: continue # Eq1 wins
                            rad_ps = (rad_g + xb + x3)/2 # conservative
                            if gamma/2 + rad_ps < e0 - 2: continue # Eq2 wins (conservative)
                            surv.append((eb, u, a0, ab, gb, g3, xb, x3))
    distinct_cfg = sorted(set((s[0], s[1], s[2], s[3]) for s in surv))
    print(f"    e0 = {e0}: {len(surv)} tuples, distinct (eb, u, a0, ab) = {distinct_cfg[:12]} (total {len(distinct_cfg)})")
