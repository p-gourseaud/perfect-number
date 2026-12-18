#!/usr/bin/env python3
"""
Sprint 34 Track B — Scout script exploring BOTH T19-A (GoalNoOddPerfectBelow > 10^17)
and T19-B (Verrou B 9 <= alpha & Verrou C 5 <= alpha preimages / ABC / pure N).
Uses exact arithmetic (int / Fraction / SymPy). Zero floats in assertions.
"""
from fractions import Fraction
import math
import sympy as sp

print("=== SCOUT PART 1: T19-A (GoalNoOddPerfectBelow > 10^17) ===")

# Recall OmegaSixLowerBoundTight.lean branches (with 3 | n):
# Branch 1: 3|n, 5|n, 7∤n, p=5  -> rad(m) >= 3*11*13*17*19 = 138567, p*rad(m)^2 = 5*138567^2
# Branch 2: 3|n, 5|n, 7∤n, p=17 -> rad(m) >= 3*5*11*13*19  = 40755,  p*rad(m)^2 = 17*40755^2
# Branch 3: 3|n, 5|n, 7∤n, p>=29-> rad(m) >= 3*5*11*13*17  = 36465,  p*rad(m)^2 = 29*36465^2
# (Wait: what about p=13 in 3|n, 5|n, 7∤n? In Branch 1-3 why no p=13? Because 13 | n => rad(m) >= 3*5*11*17*19 = 53295, 13*53295^2 = 3.69e10!)
# Branch 4: 3|n, 5∤n, 7|n, p=13 -> rad(m) >= 3*7*11*17*19  = 74613
# Branch 5: 3|n, 5∤n, 7|n, p=17 -> rad(m) >= 3*7*11*13*19  = 57057
# Branch 6: 3|n, 5∤n, 7|n, p>=29-> rad(m) >= 3*7*11*13*17  = 51051

branches = [
    ("B1 (3,5; p=5)",   5,  3*11*13*17*19),
    ("B1b(3,5; p=13)", 13,  3*5*11*17*19),
    ("B2 (3,5; p=17)", 17,  3*5*11*13*19),
    ("B3 (3,5; p>=29)",29,  3*5*11*13*17),
    ("B4 (3,7; p=13)", 13,  3*7*11*17*19),
    ("B5 (3,7; p=17)", 17,  3*7*11*13*19),
    ("B6 (3,7; p>=29)",29,  3*7*11*13*17),
]
for name, pmin, radm in branches:
    base = pmin * radm * radm
    k18 = math.isqrt(10**18 // base) + 1
    k19 = math.isqrt(10**19 // base) + 1
    k20 = math.isqrt(10**20 // base) + 1
    print(f"  {name:16s}: base = {base:14d} | k for 10^18: {k18:6d}, 10^19: {k19:6d}, 10^20: {k20:6d}")

# Check 3 ∤ n (8 <= omega(n) from GrunAndMinFac!):
# Smallest 8 primes >= 5: 5, 7, 11, 13, 17, 19, 23, 29
# Wait: p >= 5 (1 mod 4). Smallest p * rad(m)^2 for 8 primes >= 5:
primes8 = [5, 7, 11, 13, 17, 19, 23, 29]
prod8 = math.prod(primes8)
min_not3 = min(p * (prod8 // p)**2 for p in primes8 if p % 4 == 1)
print(f"  3∤n (8 primes): min p*rad(m)^2 = {min_not3:.3e}, with k>=15: {min_not3 * 225:.3e}")
# Wait: with 3∤n, k = m/rad(m) >= 5*7 or 5^2? At least k >= 25 (since 3∤k and Brauer: not all e_q=1, not single e_q=2, not single e_q=3 -> k >= 5*7=35 or 5^2=25 -> wait: 5^2 means single q=5 with e=3 -> KILLED by Hagis-McDaniel cubic!! So k >= 35!)
print(f"  3∤n with k>=35: {min_not3 * 35**2:.3e} (already > 10^19!!)")
# Even better! For 3∤n, what is min k?
# k is odd, 3∤k, k != 1 (Steuerwald), k != q (Brauer), k != q^2 (Hagis-McDaniel cubic!).
# Smallest odd integer with 3∤k that is not 1, q, q^2: 5*7 = 35!
# Wait: what about 5^3 = 125? 35 < 125!
# And what if p=29? prod8/29 = 5*7*11*13*17*19*23 = 37182145. 29 * 37182145^2 * 35^2 = 4.91e19!
# Wait: what if p >= 37 and 8 primes are 5,7,11,13,17,19,23,p? Then p * (prod7)^2 = 37 * 37182145^2 * 35^2 = 6.26e19!
# Check 10^20 for 3∤n!
print(f"  3∤n exact min (p=29, k=35): {29 * (prod8 // 29)**2 * 35**2}")

# Count {3,5,7,11,13}-smooth odd k < Kmax (excluding k=1, q, q^2, 3*5? no 15 is allowed):
def count_smooth(Kmax, primes):
    res = [1]
    for q in primes:
        new_res = []
        for x in res:
            v = x
            while v < Kmax:
                new_res.append(v)
                v *= q
        res = new_res
    # Filter out k=1, prime q, prime square q^2 (killed by Steuerwald/Brauer/Hagis-McDaniel)
    filtered = [x for x in sorted(res) if x >= 15 and not sp.isprime(x) and not (math.isqrt(x)**2 == x and sp.isprime(math.isqrt(x)))]
    return filtered

for Kmax in [1883, 6000, 19000, 60000]:
    sm5 = count_smooth(Kmax, [3, 5, 7, 11, 13])
    sm6 = count_smooth(Kmax, [3, 5, 7, 11, 13, 17])
    print(f"  Kmax = {Kmax:6d}: {{3,5,7,11,13}}-smooth k count = {len(sm5):4d} | {{3..17}}-smooth = {len(sm6):4d}")

# WAIT A SECOND! What does 3072 * rad(n)^8 < n^5 give for k = m/rad(m)?
# n = p^a * k^2 * rad(m)^2, rad(n) = p * rad(m).
# 3072 * p^8 * rad(m)^8 < p^{5a} * k^{10} * rad(m)^{10}
# For alpha = 1: 3072 * p^3 < k^{10} * rad(m)^2
# Wait: that gives an UPPER bound on p in terms of k and rad(m), not a lower bound on n!
# WAIT: What about combining with n < 10^20?
# If n < B, then rad(n)^8 < B^5 / 3072 -> rad(n) < (B^5/3072)^{1/8}.
# For B = 10^18: rad(n) < (10^90 / 3072)^{1/8} = 6.5e10. (Not small.)
# For B = 10^20: rad(n) < 1.15e12.
# What about 2^21 * rad(n)^8 < n^5 (from T18)?
# For B = 10^18: rad(n) < 2.88e10. Still huge.
# What about LARGE prime q | m? If q | m (and q != p), then rad(m) >= q * (min prod of 4 other primes in m)!
# Wait: min prod of 4 primes in m (with 3|n, 105∤n):
# If 5|m: {3, 5, 11, 13} -> prod = 2145. With p >= 17 (wait: p could be 5 if 5 not in m, then {3,11,13,17} = 7293).
# If q >= Q_cut in m: p * (k * 2145 * q)^2 >= 17 * (15 * 2145 * q)^2 = 17 * 32175^2 * q^2 = 1.76e10 * q^2!
# For 10^18: q >= sqrt(10^18 / 1.76e10) = 7538!
# For 10^20: q >= 75380!
# What if q | k (so q^2 | m!)? Then q^2 * 2145 | m, and even better, k >= q (actually if k = q or q^2 killed, so k >= 3*q!).
# Then m >= 3 * q * 2145 * q = 6435 * q^2 (if q >= 17)!
# Wait: n >= 17 * (6435 * q^2)^2 = 7.04e8 * q^4!!
# For 10^18: q >= (10^18 / 7.04e8)^(1/4) = 195!!
# For 10^20: q >= (10^20 / 7.04e8)^(1/4) = 614!!
# WHOA! Only q^4 grows fast, wait: in OmegaSixLowerBoundTight.lean for 10^17,
# why was the cutoff 1883? Because k < 1883 was smooth over {3,5,7,11,13} OR had q >= 17 dividing k!
# For q >= 17 dividing k: if q >= 195, n >= 10^18 IMMEDIATELY!
# And for 17 <= q < 195 (only 38 primes!!), q | k forces e_q >= 2 -> sigma(q^(2 e_q)) | 2n!
# WAIT A SECOND! Even for 10^20: q >= 614 -> n >= 10^20 IMMEDIATELY!
# Wait: if k >= 3*q and rad(m) >= 2145*q (actually min rad(m)/q * p^(1/2)):
for q_min in [17, 100, 195, 350, 614]:
    # Worst branch: 3,5|n, p=17, rad(m) >= 3*5*11*13*q = 2145*q, k >= 3*q -> m >= 6435*q^2, n >= 17*(6435*q^2)^2
    n_min_b2 = 17 * (6435 * q_min**2)**2
    # Branch p=5: 3,5|n, p=5, rad(m) >= 3*11*13*17*q = 7293*q, k >= 3*q -> m >= 21879*q^2, n >= 5*(21879*q^2)^2
    n_min_b1 = 5 * (21879 * q_min**2)**2
    # Branch p=13: 3,5|n, p=13, rad(m) >= 3*5*11*17*q = 2805*q, k >= 3*q -> m >= 8415*q^2, n >= 13*(8415*q^2)^2
    n_min_b1b = 13 * (8415 * q_min**2)**2
    # Branch p>=29: 3,5|n, p>=29, rad(m) >= 3*5*11*13*q = 2145*q, k >= 3*q -> n >= 29*(6435*q^2)^2
    n_min_b3 = 29 * (6435 * q_min**2)**2
    print(f"  q_min={q_min:3d} | k>=3q: min n = {min(n_min_b1, n_min_b1b, n_min_b2, n_min_b3):.3e}")

print("\n=== SCOUT PART 2: T19-B (Verrou B 9 <= alpha & Verrou C 5 <= alpha) ===")

# Test 1: Pure N bound on q | sigma(p^alpha) with p^a | q^2 + q + 1
# Check for small primes p = 1 (mod 4), alpha = 5, 9, 13, 17, 21, 25, 29
print("Checking max v_p(q^2+q+1) for primes q | sigma(p^alpha):")
max_ratio = Fraction(0)
best_examples = []
for p in [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101]:
    for alpha in [5, 9, 13, 17, 21, 25, 29]:
        if p**(alpha + 1) > 10**25:
            continue
        sig = (p**(alpha + 1) - 1) // (p - 1)
        facs = sp.factorint(sig)
        k = (alpha + 1) // 2
        for q in facs:
            if q == 2:
                continue
            val = q*q + q + 1
            a = 0
            while val % p == 0:
                val //= p
                a += 1
            if a >= 2:
                r = Fraction(a, k)
                if r > max_ratio:
                    max_ratio = r
                best_examples.append((a, k, alpha, p, q))
print(f"  Max a/k observed (for a>=2): {max_ratio}")
for ex in sorted(best_examples, key=lambda x: (-Fraction(x[0], x[1]), -x[0]))[:10]:
    print(f"    a={ex[0]}, k={ex[1]}, alpha={ex[2]}, p={ex[3]}, q={ex[4]} (a/k={Fraction(ex[0],ex[1])})")

# Test 2: Exact ABC exponent table for q in S_p (m < p^alpha) as function of (alpha, e, a, eps=1/N)
# From (Eq-q): 1 + (q-1) p^a D = q^(2e+1)
# (B1): p^((N+1)(a-1)) < K(1/N)^N * q^(N + 2e + 2)
# (B2): q^((3N+1)e - N - 2) < K(1/N)^N * p^((N+1)(alpha+1))
# Wait: check (B1) and (B2) exponents!
# Let eps = 1/N.
# q^(2e+1) < K * R^(1 + 1/N) => q^(N(2e+1)) < K^N * R^(N+1).
# (B1): p^(a-1) * R < q^(2e+2)
#   => p^((N+1)(a-1)) * q^(N(2e+1)) < K^N * q^((N+1)(2e+2))
#   => p^((N+1)(a-1)) < K^N * q^(2e + 2N + 2)  WAIT! Check that!
#   (N+1)(2e+2) - N(2e+1) = 2Ne + 2N + 2e + 2 - 2Ne - N = N + 2e + 2! YES!
#   Check N=24: 24 + 2e + 2 = 2e + 26! MATCHES LockBAlphaFiveJointRadical line 1191!
# (B2): q^e * R < q^2 * p^(alpha + 1)
#   => q^((N+1)e + N(2e+1)) < K^N * q^(2(N+1)) * p^((N+1)(alpha+1))
#   => q^((3N+1)e - N - 2) < K^N * p^((N+1)(alpha+1))
#   Check N=24: 73e - 26 and 25*(alpha+1)! MATCHES line 1148 (25*6 = 150)!
# Eliminate q:
#   LHS p exp: (N+1) * (a - 1) * ((3N+1)e - N - 2)
#   RHS p exp: (N+1) * (alpha + 1) * (N + 2e + 2)
#   K exp:     N * (((3N+1)e - N - 2) + (N + 2e + 2)) = N * (3N + 3) * e = 3 N (N + 1) e!!
#   Divide ALL exponents by (N + 1)!!
#   p^((a - 1)((3N+1)e - N - 2) - (alpha + 1)(N + 2e + 2)) < K(1/N)^(3 N e)!!
# WHOA!! CHECK THAT SIMPLIFICATION! (N+1) CANCELS OUT COMPLETELY!!
print("\nExact (B1)+(B2) ABC condition: (a-1)*((3N+1)e - N - 2) > (alpha+1)*(N + 2e + 2)")
for N in [24, 48, 96]:
    print(f"  N = {N} (eps = 1/{N}):")
    for e in [1, 2, 3, 4, 5]:
        cL = (3*N + 1)*e - N - 2
        cR = N + 2*e + 2
        ratio = Fraction(cR, cL)
        print(f"    e={e}: a - 1 > ({cR}/{cL})*(alpha+1) = {float(ratio):.4f}*(alpha+1)  [inv={float(1/ratio):.2f}]")

# WAIT A SECOND! What if we use q^e * R < (q^2 / 15) * p^(alpha + 1) (since 15*rad(m) <= m) OR even better:
# Wait: what about Verrou C (5 <= alpha, p^alpha < m)?
# In Verrou C, m is NOT < p^alpha, instead we have m >= p^alpha!
# Wait: what is the Euler ABC bound (4v)^(N+1) < K(1/N)^N * p^(alpha + N + 2) in Verrou B AND Verrou C?!
# IT DOES NOT USE m < p^alpha AT ALL!!
# Check: 1 + (p-1)*2*s*v^2 = p^(alpha+1), rad <= p*(p-1)/4 * 2*s*v < p^(alpha+2)/(4v)!
# So (4v)^(N+1) < K(1/N)^N * p^(alpha + N + 2) holds for EVERY odd perfect number with 5 <= alpha (BOTH Verrou B AND Verrou C)!!
print("\nEuler ABC bound (4v)^(N+1) < K(1/N)^N * p^(alpha + N + 2) [valid for ALL alpha >= 5, Verrou B & C!]:")
# Wait: this immediately bounds s from below for ALL alpha >= 5:
# 2*s*v^2 = sigma(p^alpha) > p^alpha => 2^3 * 2*s*v^2 = 16*s*v^2 = s * (4v)^2 > 8*p^alpha
# Raise to N+1: s^(N+1) * (4v)^(2(N+1)) > 8^(N+1) * p^((N+1)*alpha)
# Substitute (4v)^(2(N+1)) < K(1/N)^(2N) * p^(2*alpha + 2N + 4):
# 8^(N+1) * p^((N-1)*alpha - 2N - 4) < K(1/N)^(2N) * s^(N+1)!!
for N in [24, 48, 96]:
    print(f"  N={N}: 8^{N+1} * p^({N-1}*alpha - {2*N+4}) < K(1/{N})^{2*N} * s^{N+1}")
    # Check for alpha = 5, 9, 13, 17:
    for alpha in [5, 9, 13, 17]:
        exp_p = (N - 1)*alpha - (2*N + 4)
        print(f"    alpha={alpha:2d}: p^{exp_p} < K^{2*N} * s^{N+1}  (s > p^({exp_p/(N+1):.3f}) = (p^alpha)^({exp_p/((N+1)*alpha):.4f}))")

# Test 3: Check a_q for q | s, e = 1 in ResLockBAlphaGe17 (3 | k, Q = p^r, r = k/3)
# AND in ResLockBNot3 (3 ∤ k)!
# Wait: can we bound a_q for q | s, e = 1 BETTER than a_q < k = (alpha+1)/2?!
# Wait: suppose q | sigma(p^alpha) and p^a | q^2 + q + 1.
# We ALREADY know:
#   - If q | (p^k + 1)/2: 2*M*q = p^k + 1 => 4*M^2*(q^2+q+1) = p^(2k) + 2(M+1)*p^k + (4M^2 + 2M + 1).
#     WAIT A SECOND! Look at p^a | (4M^2 + 2M + 1) when a <= k!!
#     Let's check: if a <= k, then p^a | 4M^2 + 2M + 1 => 4M^2 + 2M + 1 >= p^a => 2M >= p^(a/2) - 1!
#     THEN q = (p^k + 1)/(2M) <= p^(k - a/2) + 1!
#     THEN q^2 + q + 1 <= p^(2k - a) + ...!!
#     NOW COMPARE WITH p^a <= q^2 + q + 1!!
#     p^a <= p^(2k - a)  ==>  2a <= 2k  ==>  a <= k! (Wait: that's sharp! If M ~ p^(a/2), q ~ p^(k - a/2), q^2 ~ p^(2k - a) >= p^a iff a <= k!)
#   - OH!! WAIT A SECOND!! WHAT ABOUT 3 | k (Q = p^r, k = 3r)??
#     Look at q | Q^2 +- Q + 1 (so M*q = Q^2 +- Q + 1):
#     M^2*(q^2+q+1) = Q^4 +- 2Q^3 + (M+3)Q^2 +- (M+2)Q + (M^2+M+1)!
#     If p^a | q^2+q+1 with a <= r: p^a | M^2+M+1 => M >= p^(a/2) => q <= Q^2 / p^(a/2) = p^(2r - a/2) => q^2 <= p^(4r - a).
#     Wait: if r < a <= 2r: p^a | +- (M+2)p^r + (M^2+M+1) => STILL M^2 + M + 1 = t*p^r, so M >= p^(r/2)!
#     Wait: for a = 2r: p^(2r) | +-(M+2)p^r + (M^2+M+1)!
#     Check if p^(2r) | q^2+q+1 is possible when q | p^(2r) +- p^r + 1!
#     Wait: for r=1 (alpha=5), 2r = 2! Can p^2 | q^2+q+1 when q | p^2 +- p + 1?!
#     Let's test!
print("\nChecking p^(2r) | q^2+q+1 for q | p^(2r) +- p^r + 1 (e.g. r=1: p^2 | q^2+q+1, q | p^2+-p+1):")
hits_2r = []
for p in sp.primerange(5, 500):
    if p % 4 != 1:
        continue
    for r in [1, 3]:
        Q = p**r
        if Q > 10**7:
            continue
        for sign in [-1, 1]:
            val = Q*Q + sign*Q + 1
            for q in sp.factorint(val):
                if (q*q + q + 1) % (Q*Q) == 0:
                    hits_2r.append((p, r, sign, q))
print(f"  Hits for p^(2r) | q^2+q+1: {hits_2r[:10]} (total {len(hits_2r)})")
