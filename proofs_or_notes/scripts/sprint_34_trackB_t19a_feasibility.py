#!/usr/bin/env python3
"""
Sprint 34 Track B — Detailed feasibility test for T19-A (GoalNoOddPerfectBelow 10^18 / 10^19 / 10^20)
AND deep check for T19-B (ResLockBNot3 / ResLockBAlphaGe17 / ResLockCAlphaGe5).
100% exact int / Fraction / SymPy arithmetic.
"""
import math
import sympy as sp

print("=== PART A: T19-A FEASIBILITY FOR 10^18, 10^19, 10^20 ===")

# Recall how OmegaSixLowerBoundTight.lean proved 10^17 <= n:
# 1. If 3 ∤ n: 8 <= omega(n). With Hagis-McDaniel cubic (k != 1, q, q^2) and 3 ∤ k => k >= 35!
#    Let's verify EXACTLY the minimum of p * (k * rad(m))^2 over ALL 8 primes >= 5 with p = 1 (mod 4)!
primes_ge5 = list(sp.primerange(5, 100))
# The 8 smallest primes >= 5 are [5, 7, 11, 13, 17, 19, 23, 29].
# Any set of 8 primes >= 5 with one p = 1 mod 4:
# Case p in {5, 13, 17, 29}: rad(m) >= prod(8 smallest) / p
# Case p >= 37: rad(m) >= prod(7 smallest = 5*7*11*13*17*19*23 = 37182145)
p8 = [5, 7, 11, 13, 17, 19, 23, 29]
P8 = math.prod(p8)
P7 = math.prod(p8[:7])
print("3 ∤ n (8 <= omega(n)), k >= 35 (from Steuerwald + Brauer + Hagis-McDaniel cubic):")
for p in [5, 13, 17, 29]:
    radm = P8 // p
    val = p * (35 * radm)**2
    print(f"  p={p:2d}: p * (35 * radm)^2 = {val:.3e} (> 10^19? {val >= 10**19}, > 10^20? {val >= 10**20})")
val37 = 37 * (35 * P7)**2
print(f"  p>=37: 37 * (35 * P7)^2   = {val37:.3e} (> 10^19? {val37 >= 10**19}, > 10^20? {val37 >= 10**20})")

# Wait: for 3 ∤ n and 10^20, the ONLY branch below 10^20 is p=29 (4.91e19) and p>=37 (6.26e19)!
# If k >= 50: 29 * (50 * (P8//29))^2 = 1.002e20!
# What odd k < 50 have 3 ∤ k and k != 1, q, q^2?
k_not3 = [k for k in range(3, 51, 2) if k % 3 != 0 and not sp.isprime(k) and not (math.isqrt(k)**2 == k and sp.isprime(math.isqrt(k)))]
print(f"  3 ∤ n, k < 51 not 1, q, q^2: {k_not3}")
# ONLY k = 35!! (5*7!)
# And if k = 35: e_5 = 2, e_7 = 2, all other e_q = 1!
# Wait: sigma(5^4) = 781 = 11 * 71 => 71 | n! If 71 | m, rad(m) gets boosted by 71/23 > 3 -> n > 9 * 4.91e19 > 4e20!!
# Even if p = 71: 71 * (35 * P7)^2 = 1.20e20 > 10^20!!
print(f"  3 ∤ n, k = 35 => 71 | sigma(5^4) => min n >= {71 * (35 * P7)**2:.3e} > 10^20!!")

# Now check 3 | n!
# Suppose target is TARGET in {10^18, 10^19, 10^20}.
# First, compute the exact threshold for:
# (1) a prime r | m (with r >= R_m): n >= TARGET
#     Worst branch for rad(m) with r | m:
#     If 5 | m: {3, 5, 11, 13, r} (p >= 17), rad(m) >= 2145 * r, k >= 15 -> m >= 32175 * r, n >= 17 * (32175 * r)^2 = 1.7598e10 * r^2
#     (Wait: check p = 5: {3, 11, 13, 17, r}, rad(m) >= 7293 * r, n >= 5 * (15 * 7293 * r)^2 = 5.984e10 * r^2)
#     (Check p = 13: {3, 5, 11, 17, r}, rad(m) >= 2805 * r, n >= 13 * (15 * 2805 * r)^2 = 2.301e10 * r^2)
#     (Check 5 ∤ n, 7 | n: p = 17, {3, 7, 11, 13, r} -> rad(m) >= 3003 * r -> bigger!)
#     Wait: EVEN BETTER! For k >= 15, we actually know from OmegaSixLowerBoundTight that 984555 <= m,
#     Wait: if r | m is a LARGE prime (r >= 20), does r give m >= 32175 * r? YES!
#     Wait: can we boost k >= 15? Recall k = 15 (3*5) -> e_3=2, e_5=2 -> sigma(5^4)=11*71, sigma(3^4)=11^2 -> 71|n!
#     What is the smallest possible k with 3|n? k=15, 21, 27, 33, 35, 39, 45...
# (2) a prime r | n (could be r = P.p!):
#     If r = P.p: n >= r * m^2 >= r * 984555^2 = 9.693e11 * r!
#     For 10^18: r >= 1_031_620! For 10^19: r >= 10_316_192! For 10^20: r >= 103_161_915!
#     Wait: if r = P.p, then ALSO r = 1 (mod 4)! So if r = 3 (mod 4), r CANNOT be P.p, hence r | m!!
#     AND for r | m: n >= 1.7598e10 * r^2!
#     For 10^18: r >= 7539! For 10^19: r >= 23838! For 10^20: r >= 75382!

for exp in [18, 19, 20]:
    T = 10**exp
    R_m = math.isqrt(T // (17 * 32175**2)) + 1
    R_p = T // (984555**2) + 1
    K_cut = math.isqrt(T // (17 * 40755**2)) + 1
    # Non-friable q >= 17 dividing k: k >= 3*q (Wait: can k = q^2? NO, killed by Hagis-McDaniel cubic!!
    # Can k = q? NO, killed by Brauer!! So if q | k, then k >= 3*q ALWAYS!
    # Wait: what if 3 ∤ k? Then k >= 5*q > 3*q! So k >= 3*q ALWAYS!)
    Q_cut = int((T / (17 * (3 * 2145)**2))**0.25) + 1
    while 17 * (3 * 2145 * Q_cut**2)**2 < T:
        Q_cut += 1
    while 17 * (3 * 2145 * (Q_cut - 1)**2)**2 >= T:
        Q_cut -= 1
    print(f"\nTarget 10^{exp}:")
    print(f"  K_cut (k >= K_cut -> n >= T)         = {K_cut}")
    print(f"  Q_cut (q | k, q >= Q_cut -> n >= T)  = {Q_cut}  (#primes in [17, Q_cut-1] = {len(list(sp.primerange(17, Q_cut)))})")
    print(f"  R_m   (r | m, r >= R_m -> n >= T)    = {R_m}")
    print(f"  R_p   (r | n, r >= R_p -> n >= T)    = {R_p}")

    # Check non-friable primes q in [17, Q_cut-1] dividing k (so e_q >= 2):
    # Wait: for each such q, e_q = 2 -> sigma(q^4) | 2n!
    # Check if EVERY q in [17, Q_cut-1] has a prime factor r of sigma(q^4) that either:
    #   - has r = 3 (mod 4) and r >= R_m (instant kill!)
    #   - or has r >= R_p (instant kill!)
    #   - or has r >= R_m AND if r = P.p, check r * (3 * q^2 * 2145)^2 >= T!!
    #     WAIT A SECOND! If q | k AND r = P.p, then m >= 3 * q^2 * 2145 (if 5|m, or 7293 if p=5, wait r >= R_m >= 7539 != 5,13,17!),
    #     so p = r >= R_m AND m >= 3 * 2145 * q^2 = 6435 * q^2 (if 5|n) or 3 * 3003 * q^2 (if 7|n)!
    #     Thus n >= r * (6435 * q^2)^2!!
    survivors_q4 = []
    for q in sp.primerange(17, Q_cut):
        s4 = q**4 + q**3 + q**2 + q + 1
        facs = sp.factorint(s4)
        killed = False
        for r in facs:
            # Check if r = P.p kills it AND r | m kills it!
            kill_if_m = (17 * (3 * 2145 * q**2 * r // q)**2 >= T) if False else (17 * (3 * 2145 * q * r)**2 >= T)
            # More carefully: if r | m (r != q since gcd(q, sigma(q^4))=1):
            # If r >= 17 (r not in {3,5,11,13}): rad(m) >= 3*5*11*q*r = 165*q*r (if 5|m, p>=17) -> wait: {3,5,11,13} has 4 primes, plus q and r makes 6 primes in m!
            # So rad(m) >= 3*5*11*q*r (Wait: if p=13, 3*5*11*q*r; if p=5, 3*11*13*q*r; if p>=17, 3*5*11*13*q*r if r != 13!)
            # Safe universal lower bound for distinct primes q, r >= 17 in m:
            # rad(m) >= 3 * 11 * q * r (at least 5 primes in m: 3, 5 or 7, 11, q, r -> wait: if p=5, 3*11*13*q*r = 429*q*r, p*rad^2 = 5*(429*q*r)^2;
            # if p=13, 3*5*11*q*r = 165*q*r, p*rad^2 = 13*(165*q*r)^2; if p>=17, 3*5*11*13*q*r? wait if r>=19, 3*5*11*q*r = 165*q*r, p*rad^2 >= 17*(165*q*r)^2!)
            # Even better: k >= 3*q! So m = k * rad(m) >= 3*q * (165*q*r) = 495 * q^2 * r!
            # And p >= 5 (if p=5 then 429, else p>=13 and 165): min p*(3*q*rad)^2 >= 13 * (495 * q^2 * r)^2!
            kill_m = (r >= 17 and 13 * (495 * q**2 * r)**2 >= T)
            kill_p = (r % 4 == 3) or (r * (6435 * q**2)**2 >= T)
            if kill_m and kill_p:
                killed = True
                break
        if not killed:
            survivors_q4.append((q, facs))
    print(f"  Survivors for e_q = 2 (q in [17, {Q_cut-1}]): {len(survivors_q4)} -> {survivors_q4[:8]}")

    # Check if e_q >= 3: then q^2 | k -> k >= 3*q^2 (by Hagis-McDaniel cubic k != q^2!!),
    # so m >= 3*q^2 * (2145*q) = 6435 * q^3, n >= 17 * (6435 * q^3)^2 = 7.04e8 * q^6!
    q_e3_cut = 17
    while 17 * (6435 * q_e3_cut**3)**2 < T:
        q_e3_cut += 1
    print(f"  For e_q >= 3 (k >= 3*q^2): automatic for q >= {q_e3_cut} (primes in [17, {q_e3_cut-1}]: {list(sp.primerange(17, q_e3_cut))})")

    # Now check {3,5,7,11,13}-smooth k < K_cut!
    # Look at the 5 buckets from OmegaSixLowerBoundTight.lean: 13|k, 11|k, 7|k, 5|k (sub {3,5}), k=3^a!
    # For EACH prime q in {13, 11, 7, 5, 3}, what exponents e = v_q(m) >= 2 are possible with q^(e-1) < K_cut,
    # and which ones have a prime factor r | sigma(q^(2e)) that IMMEDIATELY kills n < T?!
    print(f"  Checking sigma(q^(2e)) for q in {{3,5,7,11,13}} and q^(e-1) < K_cut={K_cut}:")
    for q in [13, 11, 7, 5, 3]:
        e = 2
        surv_e = []
        while q**(e - 1) < K_cut:
            s = (q**(2*e + 1) - 1) // (q - 1)
            facs = sp.factorint(s)
            # Check if any prime factor r >= R_m kills it (both as r|m and as r=P.p)
            # Note: if r = P.p, n >= r * max(984555, ...)^2!
            killed = False
            for r in facs:
                kill_m = (r >= R_m)
                kill_p = (r % 4 == 3) or (r >= R_p)
                if kill_m and kill_p:
                    killed = True
                    break
            if not killed:
                surv_e.append((e, facs))
            e += 1
        print(f"    q={q:2d} (max e={e-1}): surviving e -> {surv_e}")
