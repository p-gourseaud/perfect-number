#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B: Testing the Vieta/Markoff kill of
  q_b^2 + q_b + 1 = q0^u * q3   AND   q3^2 + q3 + 1 = q0^a0 * q_b
for ALL odd primes q0, ALL 1 <= u < a0!
Exact arithmetic only (ZERO float).
"""

import sympy as sp

# Recall exact algebra:
#   A = q0^u,  B = q0^a0 = D * A  (D = q0^(a0 - u), 1 <= u < a0)
#   K = (q3 + A + 1)/q_b = (q_b + B + 1)/q3  (K >= 3)
#   M = A^2 * K^2 - 4*A^2 - 2*A*K - 4*A - 3 = (A*K - 1)^2 - 4*(A^2 + A + 1) = Z^2 (perfect square!)
#   AND A | (K + 1)^2 * (K^2 - K + 1)
#   AND 2*A*D = A*K^3 - 3*A*K - (K + 1)^2 +/- (K^2 - 1)*Z!
#
# FIRST: Check ALL integer pairs (A, K) with 3 <= A <= 1000, 3 <= K <= 2*A + 2
# where M(A, K) is a perfect square!!
print("1. Scanning ALL integers 3 <= A <= 500, 3 <= K <= 2*A + 2 where M(A, K) is a perfect square:")
sq_hits = []
for A in range(3, 501):
    # M = (A*K - 1)^2 - 4*(A^2 + A + 1) = Z^2
    # => 4*(A^2 + A + 1) = (A*K - 1 - Z) * (A*K - 1 + Z) = u_fac * v_fac (both even!)
    # Let 2*s = A*K - 1 - Z, 2*t = A*K - 1 + Z, so s * t = A^2 + A + 1, s < t, and s + t = A*K - 1!
    # WHOA!! STOP EVERYTHING!!
    # READ THAT LINE AGAIN!!
    #   s * t = A^2 + A + 1   AND   s + t = A*K - 1  (i.e. A | s + t + 1)!!
    N = A*A + A + 1
    for s in sp.divisors(N):
        t = N // s
        if s >= t: continue
        if (s + t + 1) % A == 0:
            K = (s + t + 1) // A
            if K >= 3:
                Z = t - s
                assert (A*K - 1)**2 - 4*N == Z*Z
                # Compute both roots for D = (A*K^3 - 3*A*K - (K+1)^2 +/- (K^2-1)*Z) / (2*A)
                for sign in [+1, -1]:
                    num = A*K**3 - 3*A*K - (K + 1)**2 + sign*(K**2 - 1)*Z
                    if num > 0 and num % (2*A) == 0:
                        D = num // (2*A)
                        # Check if B = D*A gives integer x, y!
                        B = D * A
                        if (B + K*A + K + 1) % (K**2 - 1) == 0:
                            x = (B + K*A + K + 1) // (K**2 - 1)
                            y = (K*B + A + K + 1) // (K**2 - 1)
                            if x > 1 and y > x and x*x + x + 1 == A*y and y*y + y + 1 == B*x:
                                # Check if A and D are powers of the SAME prime!
                                fA = sp.factorint(A)
                                fD = sp.factorint(D)
                                same_prime = (len(fA) == 1 and len(fD) == 1 and list(fA.keys()) == list(fD.keys()))
                                if A <= 50 or same_prime:
                                    sq_hits.append((A, K, s, t, D, x, y, same_prime))
print(f"  Found {len(sq_hits)} solutions with A <= 50 or (A, D powers of same prime, A <= 500):")
for h in sq_hits[:25]:
    print("   ", h)
same_p = [h for h in sq_hits if h[7]]
print(f"\n  Solutions where A = q0^u and D = q0^(a0-u) (SAME PRIME q0, A <= 500): {len(same_p)}")
for h in same_p[:20]:
    print("    SAME PRIME:", h)

# WAIT A SECOND!! CHECK WHAT s AND t ACTUALLY ARE IN TERMS OF (x, y, A, B)!!
print("\n2. Symbolic formula for s, t, Z, K in terms of A, D, x, y:")
# Remember:
#   s * t = A^2 + A + 1
#   s + t = A*K - 1
#   t - s = Z
# WAIT A SECOND!!
# IF A = q0^u IS A PRIME POWER, WHAT ARE THE FACTORS s, t OF A^2 + A + 1?!
# Look at `s = 1, t = A^2 + A + 1`:
#   s + t + 1 = A^2 + A + 3 -> A | 3 -> A = 3! (And at A = 3: K = (9+3+1+1+1)/3 = 5!)
# WHAT ABOUT `A = q0` PRIME (u = 1) WITH `K <= 2*A + 2`?!
#   If s * t = A^2 + A + 1 and s + t = A*K - 1 with K <= 2*A + 2:
#   Since s + t = A*K - 1 <= 2*A^2 + 2*A - 1, wait: for s >= 1, t = (A^2+A+1)/s!
#   - s = 1 => t = A^2 + A + 1 => s + t + 1 = A^2 + A + 3 (div by A iff A = 3!)
#   - s = 2 => impossible (A^2 + A + 1 is odd!)
#   - s >= 3 => t <= (A^2 + A + 1)/3 => s + t <= A^2/3 + A/3 + 4 => K <= A/3 + 1!!
# WAIT A SECOND!! CHECK ALL SAME-PRIME SOLUTIONS FOR PRIME POWERS A = q0^u <= 50000!!
print("\n3. Scanning ALL prime powers A = q0^u <= 50000 (q0 prime, q0 % 3 == 1):")
pp_hits = []
for q0 in sp.primerange(7, 50000):
    if q0 % 3 != 1: continue
    A = q0
    u = 1
    while A <= 50000:
        N = A*A + A + 1
        # Check if A | s + t + 1 for any divisor s < sqrt(N) of N!
        # Wait: A | s + t + 1  <=>  s^2 + s + 1 ≡ 0 [A] (since s*t = A^2 + A + 1 ≡ 1 [A] => t ≡ s^-1 => s + t + 1 ≡ s + s^-1 + 1 = (s^2+s+1)/s [A]!!)
        # WAIT A SECOND!! STOP EVERYTHING!!
        # CHECK THAT!!
        #   s * t = A^2 + A + 1 ≡ 1 [A]
        #   s + t + 1 ≡ 0 [A]  <=>  s^2 + s + s*t ≡ 0 [A]  <=>  s^2 + s + 1 ≡ 0 [A]!!
        # NOW COMPUTE D IN TERMS OF (s, t, A)!!
        if A <= 5000:
            for s in sp.divisors(N):
                t = N // s
                if s >= t: continue
                if (s + t + 1) % A == 0:
                    K = (s + t + 1) // A
                    if K < 3: continue
                    Z = t - s
                    for sign in [+1, -1]:
                        num = A*K**3 - 3*A*K - (K + 1)**2 + sign*(K**2 - 1)*Z
                        if num > 0 and num % (2*A) == 0:
                            D = num // (2*A)
                            # Check if D is a power of q0!
                            tmp = D
                            d_exp = 0
                            while tmp % q0 == 0:
                                tmp //= q0
                                d_exp += 1
                            if tmp == 1 and d_exp >= 1:
                                B = D * A
                                if (B + K*A + K + 1) % (K**2 - 1) == 0:
                                    x = (B + K*A + K + 1) // (K**2 - 1)
                                    y = (K*B + A + K + 1) // (K**2 - 1)
                                    if x > 1 and y > x and x*x + x + 1 == A*y and y*y + y + 1 == B*x:
                                        pp_hits.append((q0, u, u+d_exp, K, s, t, x, y, sp.isprime(x), sp.isprime(y)))
        A *= q0
        u += 1
print(f"  Same-prime solutions for A = q0^u <= 5000 (q0 % 3 == 1): {len(pp_hits)}")
for h in pp_hits[:20]:
    print("   ", h)
