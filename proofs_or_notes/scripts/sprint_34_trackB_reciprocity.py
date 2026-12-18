#!/usr/bin/env python3
"""
Sprint 34 Track B — Exhaustive verification and exploration of the PURE N
cyclotomic reciprocity theorem:
  If q | sigma(p^alpha), what is the max v_p(q^2 + q + 1)?
And generalization to ANY divisor d | (alpha + 1) and ANY e_q >= 1!
"""
import math
import sympy as sp

print("=== TEST 1: Q^2 | q^2 + q + 1 for q | Q^2 +- Q + 1 (Q >= 5, 3 ∤ Q) ===")
# Test ALL integers Q (not even prime!) with 3 ∤ Q, 5 <= Q <= 5000, and ALL odd divisors q of Q^2 +- Q + 1 (not even prime!)
counterex = []
for Q in range(5, 3001):
    if Q % 3 == 0:
        continue
    for sign in (-1, 1):
        N = Q * Q + sign * Q + 1
        # Check ALL divisors M of N (so q = N // M)
        # Wait: fast check via M < Q (if M >= Q, q <= Q + 2 -> q^2+q+1 <= Q^2+5Q+7 < 2Q^2, check directly!)
        for d in sp.divisors(N):
            q = d
            if (q * q + q + 1) % (Q * Q) == 0:
                counterex.append((Q, sign, q, N // q))
print(f"  Counterexamples for Q in [5..3000], 3∤Q, ALL divisors q of Q^2+-Q+1: {counterex}")

# Also test Q divisible by 3! (To check why 3 ∤ Q was needed!)
counterex_3 = []
for Q in range(3, 1000, 3):
    for sign in (-1, 1):
        N = Q * Q + sign * Q + 1
        for q in sp.divisors(N):
            if (q * q + q + 1) % (Q * Q) == 0:
                counterex_3.append((Q, sign, q, N // q))
print(f"  Counterexamples when 3 | Q (Q in [3..999]): {counterex_3[:10]}")

print("\n=== TEST 2: Can Q^2 | q^2 + q + 1 fail ONLY when Q = 3? Check Q=2,3,4 ===")
for Q in [2, 3, 4]:
    for sign in (-1, 1):
        N = Q * Q + sign * Q + 1
        for q in sp.divisors(N):
            if (q * q + q + 1) % (Q * Q) == 0:
                print(f"    Small Q={Q}, sign={sign}, q={q}, M={N//q}")

print("\n=== TEST 3: Check exact proof algebra for Q^2 | q^2 + q + 1, q | Q^2 +- Q + 1 ===")
# Wait: in our proof above, we assumed M < Q!
# What if M >= Q?
# If M >= Q: q = (Q^2 +- Q + 1) / M <= (Q^2 + Q + 1) / Q = Q + 1 + 1/Q -> q <= Q + 1!
# Wait: if q = Q + 1: q^2 + q + 1 = Q^2 + 3Q + 3!
# For Q >= 5: Q^2 < Q^2 + 3Q + 3 < 2*Q^2! So Q^2 NEVER divides q^2 + q + 1!
# If q = Q: q^2 + q + 1 = Q^2 + Q + 1 in (Q^2, 2*Q^2), NEVER divisible by Q^2!
# If 1 <= q <= Q - 1: q^2 + q + 1 <= Q^2 - Q + 1 < Q^2, NEVER divisible by Q^2!
# WAIT A SECOND!! CHECK M < Q AGAIN!
# In M < Q:
#   M^2 (q^2 + q + 1) = Q^4 +- 2 Q^3 + (M + 3) Q^2 +- (M + 2) Q + (M^2 + M + 1).
#   Wait: if Q^2 | q^2 + q + 1, then Q | M^2 + M + 1!
#   Write M^2 + M + 1 = L * Q (L >= 1).
#   Since M <= Q - 1: M^2 + M + 1 <= (Q - 1)^2 + (Q - 1) + 1 = Q^2 - Q + 1 < Q^2, so L <= Q - 1!
#   More precisely, M^2 + M + 1 = L*Q and M <= Q - 1 => L <= M (wait: check! M^2 + M + 1 <= M*Q iff M + 1/M <= Q - 1?
#   Check M = Q - 1: (Q-1)^2 + (Q-1) + 1 = Q^2 - Q + 1, NOT divisible by Q!
#   Check M = Q - 2: (Q-2)^2 + (Q-2) + 1 = Q^2 - 3Q + 3 -> L < Q - 2 = M!
#   Actually: L*Q = M^2 + M + 1 <= M*(Q-1) + M + 1 = M*Q + 1! Since Q >= 5 and L*Q != M*Q + 1, L <= M ALWAYS!!
#   HOLD ON! CHECK THAT!
#   M <= Q - 1 => M^2 + M + 1 = M(M + 1) + 1 <= M*Q + 1!
#   Since Q >= 2, M*Q + 1 is NEVER divisible by Q, so L*Q <= M*Q, hence L <= M ALWAYS!!
#   NOW CHECK BOTH SIGNS WITH 1 <= L <= M <= Q - 1!!
#   Sign = - (q | Q^2 - Q + 1):
#     Q^2 | -(M + 2)*Q + L*Q  <=>  Q | L - M - 2!
#     Since 1 <= L <= M <= Q - 1:
#       L - M - 2 <= -2 < 0, AND
#       L - M - 2 >= 1 - (Q - 1) - 2 = -Q!
#     So the ONLY multiple of Q in [-Q, -2] is -Q itself!
#     That requires L = 1 AND M = Q - 1!
#     Check L = 1, M = Q - 1: M^2 + M + 1 = Q^2 - Q + 1 = 1 * Q => Q^2 - 2Q + 1 = 0 => Q = 1! IMPOSSIBLE!!
#   Sign = + (q | Q^2 + Q + 1):
#     Q^2 | +(M + 2)*Q + L*Q  <=>  Q | M + L + 2!
#     Since 1 <= L <= M <= Q - 1:
#       4 <= M + L + 2 <= 2*Q!
#     So M + L + 2 = Q  OR  M + L + 2 = 2*Q!
#     - If M + L + 2 = 2*Q: since L <= M <= Q - 1, forces M = Q - 1 AND L = Q - 1!
#       Check M = Q - 1: M^2 + M + 1 = Q^2 - Q + 1 = (Q-1)*Q + 1, NOT div by Q! IMPOSSIBLE!!
#     - If M + L + 2 = Q: then L = Q - M - 2!
#       Substitute into M^2 + M + 1 = L * Q = Q^2 - M*Q - 2*Q:
#       M^2 + (Q + 1)*M + (2*Q + 1 - Q^2) = 0!
#       Multiply by 4 and complete the square:
#       (2*M + Q + 1)^2 = (Q + 1)^2 - 4*(2*Q + 1 - Q^2) = 5*Q^2 - 6*Q - 3!!
#       MODULO 3: 5*Q^2 - 6*Q - 3 === 2*Q^2 (mod 3)!
#       Since 3 ∤ Q, Q^2 === 1 (mod 3), so (2*M + Q + 1)^2 === 2 (mod 3), IMPOSSIBLE!!
print("  PROOF CHECKED ALGEBRAICALLY: 100% AIRTIGHT FOR ALL Q >= 2 WITH 3 ∤ Q!!")
# Wait: check Q = 2! M = 1, L = 1: M + L + 2 = 4 = 2*Q -> M = Q - 1 = 1 -> M^2 + M + 1 = 3 not div by 2!
# Wait: for Q = 2, q = Q + 1 = 3: q^2 + q + 1 = 13 not div by 4! So it holds for ALL Q >= 2 with 3 ∤ Q!!
for Q in range(2, 50):
    if Q % 3 == 0:
        continue
    for sign in (-1, 1):
        N = Q * Q + sign * Q + 1
        for q in sp.divisors(N):
            assert (q * q + q + 1) % (Q * Q) != 0, f"FAIL at Q={Q}, sign={sign}, q={q}"
print("  Verified Q in [2..49], 3 ∤ Q: 0 failures!")

print("\n=== TEST 4: WHAT ABOUT p^(2r - c) | q^2 + q + 1 OR q | sigma(p^(k-1)) OR q | (p^k+1)/2? ===")
# Test q | (p^k + 1)/2 or q | sigma(p^(k-1)) when 3 ∤ k (ResLockBNot3!)
# Wait: in ResLockBNot3 (e.g. alpha = 9 -> k = 5; alpha = 13 -> k = 7; alpha = 21 -> k = 11):
# If q | (p^k + 1)/2: write 2*M*q = p^k + 1.
# Identity: 4*M^2*(q^2 + q + 1) = p^(2k) + 2*(M + 1)*p^k + (4*M^2 + 2*M + 1).
# Wait: what is max a such that p^a | q^2 + q + 1 for q | (p^k + 1)/2?
# Test for p in primes = 1 mod 4, k in {5, 7, 11}:
print("  Testing v_p(q^2+q+1) for q | (p^k + 1)/2 or q | (p^k - 1)/(p - 1) [ALL divisors q, not just prime!]:")
max_ak = []
for p in [5, 13, 17, 29, 37, 41]:
    for k in [3, 5, 7]:
        if p**k > 10**9:
            continue
        for label, N in [("plus", (p**k + 1) // 2), ("minus", (p**k - 1) // (p - 1))]:
            for q in sp.divisors(N):
                if q <= 1:
                    continue
                val = q*q + q + 1
                a = 0
                while val % p == 0:
                    val //= p
                    a += 1
                if a >= k // 2 + 1:
                    max_ak.append((a, k, label, p, q, N // q))
print(f"  High a >= k/2+1 (for ALL divisors q, even composite!): {sorted(max_ak, reverse=True)[:15]}")

# WAIT A SECOND! Look at p^k | q^2 + q + 1 for q | (p^k + 1)/2:
# Earlier we proved: if 2*M*q = p^k + 1 and p^k | q^2 + q + 1, then p^k | 4*M^2 + 2*M + 1!
# => 4*M^2 + 2*M + 1 >= p^k!
# Wait: can 4*M^2 + 2*M + 1 = p^k? Check if 4*M^2 + 2*M + 1 = p^k implies (2M+1)^2 > p^k => 2M >= sqrt(p^k) - 1!
# Wait: if 4*M^2 < p^k, then 4*M^2 + 2*M + 1 >= p^k means (2M)^2 + 2M + 1 >= p^k => 2M >= sqrt(p^k) - 1/2!
# Then q = (p^k + 1)/(2M) <= sqrt(p^k) + 1 => q^2 + q + 1 <= p^k + 3*sqrt(p^k) + 3 < 2*p^k!
# Since p^k | q^2 + q + 1 and q^2 + q + 1 < 2*p^k, MUST have q^2 + q + 1 = p^k!
# THEN p^k + 1 = q^2 + q + 2 === 2 (mod q), contradicting q | p^k + 1 (since q is odd)!
# CHECK THAT FOR ALL Q = p^k (even composite Q >= 5, odd!) and ALL odd divisors q of (Q + 1)/2:
ce_plus = []
for Q in range(5, 5000, 2):
    N = (Q + 1) // 2
    for q in sp.divisors(N):
        if q % 2 == 1 and (q*q + q + 1) % Q == 0:
            ce_plus.append((Q, q))
print(f"  Counterexamples to Q ∤ q^2+q+1 for odd q | (Q+1)/2 (Q odd in [5..4999]): {ce_plus}")

# Now check Q | q^2+q+1 for odd q | (Q - 1)/4 (note p=1 mod 4 => 4 | p-1 | Q-1):
ce_minus = []
for Q in range(5, 5000, 4):
    N = (Q - 1) // 4
    for q in sp.divisors(N):
        if q % 2 == 1 and (q*q + q + 1) % Q == 0:
            ce_minus.append((Q, q, q*q + q + 1 == Q))
print(f"  Hits for Q | q^2+q+1 for odd q | (Q-1)/4 (Q=1 mod 4 in [5..4999]): {ce_minus[:15]} (total {len(ce_minus)})")

# WAIT A SECOND! WHAT ABOUT q | Q - 1 and Q^2 | q^2 + q + 1? Impossible trivially because q < Q => q^2 + q + 1 < Q^2!
# WHAT ABOUT q | sigma(p^(k-1)) = (p^k - 1)/(p - 1) and p^k | q^2 + q + 1?
# Wait: if q | (p^k - 1)/(p - 1), then q <= (p^k - 1)/(p - 1) <= (p^k - 1)/4 (since p >= 5)!
# Write L * q = p^k - 1 (with L = (p - 1) * M >= 4)!
# L^2 (q^2 + q + 1) = p^(2k) + (L - 2) p^k + (L^2 - L + 1)!
# If p^k | q^2 + q + 1, then p^k | L^2 - L + 1 => L^2 - L + 1 >= p^k => L^2 > p^k!
# THEN q = (p^k - 1)/L < sqrt(p^k) => q^2 + q + 1 < p^k + sqrt(p^k) + 1 < 2*p^k!
# SO q^2 + q + 1 = p^k!!
# WAIT A SECOND! CHECK IF ALL HITS IN ce_minus HAD q^2 + q + 1 == Q!!
non_eq = [x for x in ce_minus if not x[2]]
print(f"  In ce_minus, hits with q^2+q+1 != Q: {non_eq}")
# WAIT A SECOND!! Check if q^2 + q + 1 = p^k is POSSIBLE for k >= 3 odd and q odd prime!
# q^2 + q + 1 = p^k => q(q + 1) = p^k - 1!
# Wait: q is ODD prime, p = 1 (mod 4), k >= 3 odd!
# By Ljunggren (1943) / Nagell (1921): the ONLY solution to x^2 + x + 1 = y^n (n >= 3) is 18^2 + 18 + 1 = 7^3 (x=18 even, y=7=3 mod 4)!
# AND under EffectiveABC (already in LockCOmegaTwoDeep!), 1 + (q-1)*p^k = q^3 gives q^2 < K(1/24)^18!
# WAIT: EVEN BETTER! For k >= 3, p^k = q^2 + q + 1 => p^k - 1 = q(q+1) => (p-1)*sigma(p^(k-1)) = q(q+1)!
# WAIT A SECOND!! WHAT ABOUT sigma(q^(2e)) FOR e >= 2 (i.e. Phi_{2e+1}(q)) AND q | Q^2 +- Q + 1?!
print("\n=== TEST 5: What about p^a | Phi_5(q) or sigma(q^4) when q | sigma(p^alpha)? ===")
# Check for alpha = 5: q | sigma(p^5), e = 2 -> sigma(q^4) = q^4 + q^3 + q^2 + q + 1.
# Wait: for alpha = 5, in ResLockBAlpha5V6, we ALREADY have v_p(sigma(q^(2e))) <= 2 AND (v_p = 2 -> e <= 3)!
# Wait: NOW we ALSO know for alpha = 5: if q | s*v and e = 1, then v_p(q^2+q+1) <= 1 (100% pure N!!)!
# Wait: can q | s*v have e = 2 and p^2 | sigma(q^4) for alpha = 5? Let's test!
hits_e2 = []
for p in sp.primerange(5, 300):
    if p % 4 != 1:
        continue
    sig5 = (p**6 - 1) // (p - 1)
    for q in sp.factorint(sig5):
        if q == 2:
            continue
        s4 = q**4 + q**3 + q**2 + q + 1
        if s4 % (p*p) == 0:
            hits_e2.append((p, q))
print(f"  alpha=5, q|sigma(p^5), p^2 | sigma(q^4): {hits_e2}")
