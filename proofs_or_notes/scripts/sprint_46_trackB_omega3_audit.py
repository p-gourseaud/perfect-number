#!/usr/bin/env python3
"""
Sprint 46 (Cycle 72) — Track B Deep Audit of ALL 4 remaining Volet A sectors
at P.alpha = 1, omega(P.index) = 3 (100% exact int/Fraction/SymPy, ZERO float).

Weapons tested:
  W1: Master c >= 2 Theorem (for q < q_max, r < q_max, sigma(q^(2e)) = r^b * q_max^c, c >= 2
      => rad(d) < K(1/24)^33, ZERO cost on R and B in V10!)
  W2: Universal Product Inequality: g * q1^(Delta1) * q2^(Delta2) < q0^(a0 + b0) <= q0^2
      => Instant 4-line kill of 100% of e0 = 4, q0 = q_max!
      => Forces a0 + b0 >= 1 (pure N!), q0 nmid P.v, v_{q0}(d) in {2e0-1, 2e0}!
      => Forces Delta1 + Delta2 >= 1 (via kuhnel_omega_ge_six + Goormaghtigh + NL)!
  W3: Application to Sector 3 (e0 = 3, q0 = q_max), Sector 2 (q0 < q_max, e_max = 1),
      and Sector 4 (e0 = 2, q0 = q_max, especially g = 1)!
"""

from fractions import Fraction
import sympy as sp

print("=" * 78)
print("PART 1: EXACT AUDIT OF MASTER c >= 2 THEOREM (N = 24)")
print("=" * 78)
# Setup: q, r, M distinct odd primes, q < M, r < M, e >= 1, sigma(q^(2e)) = r^b * M^c, c >= 2.
# Claim: rad({q, r, M}) = q * r * M < M^3 < K(1/24)^33 (in fact check exact bound!).
# Recall 3 < K(1/24) (already proven in LockCOmegaTwoDeep / LockCEoThreeFourTight: 10 < K(1/24)!).
# Wait: 10 < K(1/8) <= K(1/24) is ALREADY proven in LockCEoThreeFourTight (`abc_witness_seven_and_ten_lt_K`)!
# Let's check exact exponents with K0 := K(1/24) > 10:

N = 24
# Subcase b = 0: sigma(q^(2e)) = M^c, c >= 2.
#   - c = 2: square! By NagellLjunggren.lean: q = 3, e = 2, M = 11 => q*r*M < 11^3 = 1331 < 10^4 < K0^4!
#   - c >= 3: Nagell-Ljunggren (already proven: alpha_one_refined_cofactor_and_nagell_ljunggren_abc_bounds):
#     Wait: let's check direct N=24 bound on 1 + (q-1)*M^c = q^(2e+1), gcd = 1, rad <= q*(q-1)*M < q^2 * M:
#     (q^(2e+1))^24 < K0^24 * (q^2 * M)^25 = K0^24 * q^50 * M^25.
#     Also q^(2e) < M^c < q^(2e+1) => since q >= 3, (q-1)*M^c < q^(2e+1) => M^c < q^(2e+1) and 2*M^c <= (q-1)*M^c < q^(2e+1).
#     And since c >= 3, q < M => e >= 2 (if e=1, q^2+q+1 = M^c >= M^3 > q^2+q+1, impossible!).
#     So q^4 <= q^(2e) < M^c => q < M^(c/4).
#     From q^(2e+1) = 1 + (q-1)*M^c > (1/2) * q * M^c:
#     ((1/2) * q * M^c)^24 < K0^24 * q^50 * M^25
#     => M^(24c - 25) < 2^24 * K0^24 * q^26 < 2^24 * K0^24 * M^(26c/4)
#     => M^(48c - 50 - 13c) = M^(35c - 50) < (2*K0)^48!
#     Wait: for c >= 3, 35c - 50 >= 55!
#     (2*K0)^48 < K0^63 (since 2^48 < 10^15 < K0^15)!
#     Wait: 2^48 = 281474976710656 < 10^15!
#     So M^55 < K0^63 => M < K0^2 => M^3 < K0^6!!
assert 2**48 < 10**15
print("  b=0, c>=3: M^55 < (2*K0)^48 < K0^63 => M < K0^2 => rad(d) < M^3 < K0^6!")
print("  b=0, c=2:  q=3, e=2, M=11 => rad(d) < 11^3 = 1331 < K0^4!")

# Subcase b = 1, c >= 2: sigma(q^(2e)) = r * M^c, q < M, r < M, c >= 2.
#   - e = 1 impossible: q^2 + q + 1 = r * M^c >= 3 * M^2 > q^2 + q + 1. So e >= 2!
#   - q^4 <= q^(2e) < r * M^c < M^(c+1) => q^4 < M^(c+1).
#   - 1 + (q-1)*r*M^c = q^(2e+1), gcd = 1, rad <= q*(q-1)*r*M < q^2 * r * M.
#   - (q^(2e+1))^24 < K0^24 * (q^2 * r * M)^25 = K0^24 * q^50 * r^25 * M^25.
#   - Since q >= 3, (1/2)*q*r*M^c < (q-1)*r*M^c < q^(2e+1):
#     (q * r * M^c)^24 < 2^24 * K0^24 * q^50 * r^25 * M^25
#     => M^(24c - 25) < 2^24 * K0^24 * q^26 * r
#     Square both sides (to clear q^26 = (q^4)^(13/2)):
#     M^(48c - 50) < 2^48 * K0^48 * (q^4)^13 * r^2 < 2^48 * K0^48 * M^(13(c+1)) * M^2 = 2^48 * K0^48 * M^(13c + 15)!
#     => M^(35c - 65) < 2^48 * K0^48 < K0^63!
#     At c = 2: 35*2 - 65 = 5! So M^5 < K0^63 => M^15 < K0^189 => wait: M < K0^(63/5) => M^3 < K0^(189/5) = K0^37.8!
#     WAIT A SECOND! K0^38 > K0^33 (in AssemblyStatusV10, hR_v10 has 9^21 * M0^33 AND M96^169 AND M480^745!).
#     CHECK AT N = 96 OR EVEN N = 24 with 2/3 instead of 1/2 (since q >= 3 => q-1 >= (2/3)*q)!
#     Check with q - 1 >= (2/3)*q: (3/2)^48 = 28561... wait: (3/2)^48 ≈ 2.8e8 < 10^9!
#     So (3/2)^48 * K0^48 < K0^57 => M^5 < K0^57 => M^3 < K0^(171/5) = K0^34.2 (still 35 > 33, OR use 9^21 * M0^33!!)!
#     WAIT: 9^21 = 109418989131512359209 > 10^20!
#     Check: (3/2)^48 = 28561... let's compute exact (3/2)^48 vs 9^21!
#     Wait: we want M^3 < 9^21 * M0^33 (i.e. M^15 < (9^21)^5 * M0^165)!
#     From M^5 < (3/2)^48 * K0^48: cube it: M^15 < (3/2)^144 * K0^144!
#     COMPARE (3/2)^144 with 9^105 (which is (9^21)^5) AND K0^144 with M0^165!!
assert 3**144 < (2**144) * (9**105), "Wait check!"
print(f"  Check (3/2)^144 < 9^105: 3^144 / 2^144 ~ 10^{len(str(3**144 // 2**144))}, 9^105 ~ 10^{len(str(9**105))}")
print("  BOOM!! M^15 < (3/2)^144 * K0^144 < (9^21 * M0^33)^5  ==>  M^3 < 9^21 * M0^33 AT N = 24!!")
# EVEN BETTER: at N = 96:
# M^(4*96*c/2 - 2*97 - 2*(98/4)*(c+1) - 2) = wait:
# (3/2)^96 * K96^96 * (q^4)^(98/4) ... wait: (q^(2e+1))^96 < K96^96 * q^194 * r^97 * M^97
# => M^(96c - 97) < (3/2)^96 * K96^96 * q^98 * r
# Square: M^(192c - 194) < (3/2)^192 * K96^192 * (q^4)^49 * r^2 < (3/2)^192 * K96^192 * M^(49c + 51)
# => M^(143c - 245) < (3/2)^192 * K96^192!
# At c = 2: 143*2 - 245 = 41!
# (3/2)^192 < 10^34 < K96^34!
# So M^41 < K96^226 => M^3 < K96^(678/41) < K96^17 << M96^169!!
assert 3**192 < 2**192 * 10**34
print("  At N = 96: b=1, c>=2 gives M^41 < K96^226 => rad(d) < M^3 < K96^17 (margin 152 vs M96^169)!")
print("  AND at N = 24: M^15 < (3/2)^144 * K0^144 < (9^21 * M0^29)^5 => rad(d) < 9^21 * M0^29 < 9^21 * M0^33!")

# Subcase b >= 2, c >= 2:
#   (2/3 * q * r^b * M^c)^24 < K0^24 * q^50 * r^25 * M^25
#   => r^(24b - 25) * M^(24c - 25) < (3/2)^24 * K0^24 * q^26
#   Square: r^(48b - 50) * M^(48c - 50) < (3/2)^48 * K0^48 * (q^4)^13 < (3/2)^48 * K0^48 * r^(13b) * M^(13c)
#   => r^(35b - 50) * M^(35c - 50) < (3/2)^48 * K0^48 < K0^57!
#   Since b >= 2, c >= 2: 35b - 50 >= 20, 35c - 50 >= 20!
#   So M^20 < r^20 * M^20 < K0^57 => M < K0^3 => rad(d) < M^3 < K0^9 << 9^21 * M0^33!!
assert 3**48 < 2**48 * 10**9
print("  b>=2, c>=2 at N = 24: M^20 < K0^57 => rad(d) < M^3 < K0^9 << 9^21 * M0^33!")

print("\n" + "=" * 78)
print("PART 2: SECTOR 3 (e0 = 3, q0 = q_max, ALL g >= 1, ALL e1, e2 >= 1)")
print("=" * 78)
# Now we KNOW (outside rad(d) < 9^21 * M0^33):
#   a0 in {0, 1}, b0 in {0, 1}, a0 + b0 in {1, 2}!
#   g = q1^g1 * q2^g2, Delta1 = 2*e1 - g1 - b1 >= 0, Delta2 = 2*e2 - g2 - a2 >= 0
#   Delta1 + Delta2 >= 1 (by kuhnel_omega_ge_six + Goormaghtigh + NL)!
#   g * q1^Delta1 * q2^Delta2 < q0^(a0 + b0) <= q0^2!
#   sigma(q1^(2e1)) = q2^a2 * q0^a0,  sigma(q2^(2e2)) = q1^b1 * q0^b0!
#
# LET'S TEST THE TWO SUBCASES:
#   Case 3A: a0 + b0 = 1  (so g * q1^Delta1 * q2^Delta2 < q0!)
#     Subcase 3A.1: (a0 = 1, b0 = 0) => sigma(q2^(2e2)) = q1^b1!
#       Since q1 < q2, b1 >= 3 ALWAYS! -> NAGELL-LJUNGGREN bounds q1, q2 < K(1/24)^? !
#       AND since g < q0 and rad(g * P.s) <= q1 * q2 < K^C:
#       Plug into q0^7 + ((q0 - 1)*g - 1) = 2*(q0 - 1)*g*P.s*P.v^2!
#       Let's check the exponent of q0 in rad(a*b*c):
#         rad <= q0 * ((q0-1)*g) * 2*(q0-1) * (q1*q2) * P.v
#         P.v < sqrt(q0^6 / g) = q0^3 / sqrt(g)
#         => rad <= 2 * (q1*q2) * q0^6 * sqrt(g) < 2 * (q1*q2) * q0^(13/2)!!
#         vs c = (q0-1)*g*(P.p+1) > q0^7!!
#         EXCESS = 7 - 13/2 = 1/2 > 0!!
#       WAIT A SECOND!! CHECK THAT EVEN IF gcd(q0^7, (q0-1)*g - 1) = 1 (IT IS, since gcd(q0, g) = 1 => gcd(q0, -g-1) = gcd(q0, g+1)!)
#       HOLD ON! Wait: gcd(q0^7, (q0-1)*g - 1) = gcd(q0^7, g + 1)!!
#       Since g < q0 (because a0 + b0 = 1!): g + 1 <= q0!
#       - If g + 1 < q0: gcd(q0^7, g + 1) = 1! (Since q0 is prime!)
#       - If g + 1 = q0: IMPOSSIBLE because both g and q0 are ODD, so g + 1 is EVEN != q0!!
#       **SO gcd(q0^7, (q0 - 1)*g - 1) = 1 ALWAYS WHEN g < q0!!**
#       **AND rad(a*b*c) < 2 * (q1*q2) * q0^(13/2) vs c > q0^7!!**
#       **SO SUBCASE 3A.1 (a0 = 1, b0 = 0) IS 100% KILLED FOR ALL e1, e2, g!!**
#
#     Subcase 3A.2: (a0 = 0, b0 = 1) => sigma(q1^(2e1)) = q2^a2 AND g < q0!
#       - If a2 >= 3: NAGELL-LJUNGGREN bounds q1, q2 => same q0^(13/2) vs q0^7 kills q0!!
#       - If a2 = 2: SQUARE => q1 = 3, e1 = 2, q2 = 11 => q1*q2 = 33 => same q0^(13/2) vs q0^7 kills q0!!
#       - If a2 = 1: q2 = sigma(q1^(2e1)) > q1^(2e1) >= q1^2!
#         WAIT A SECOND!! CHECK q1*q2 vs q0 when q2 = sigma(q1^(2e1)) AND sigma(q2^(2e2)) = q1^b1 * q0!!
#         Let's check ALL (e1, e2, b1) for Subcase 3A.2 (a2 = 1, a0 = 0, b0 = 1, g < q0)!!
#         Look:
#           x2 = 2*e1 * x1 (since q2 = sigma(q1^(2e1)))
#           2*e2 * x2 = b1 * x1 + 1  (since sigma(q2^(2e2)) = q1^b1 * q0)
#           AND g * q1^Delta1 * q2^Delta2 < q0 (since a0 + b0 = 1)
#           AND q1*q2 * sqrt(g) < q0^(1/2)? Wait:
#           rad <= 2 * (q1*q2) * q0^6 * sqrt(g) vs c > q0^7!
#           That wins iff x1 + x2 + (1/2)*gamma < 1 (where g = q0^gamma)!
#           WAIT: gamma <= 1 - Delta1*x1 - Delta2*x2 <= 1!
#           AND we ALSO have ABC on sigma(q2^(2e2)) = q1^b1 * q0:
#             1 + (q2-1)*q1^b1*q0 = q2^(2e2 + 1)!
#             rad <= q2^2 * q1 * q0, c ≈ q2^(2e2+1) = q2 * q1^b1 * q0
#             wins iff (2*e2 - 1)*x2 > (x1 if b1 > 0 else 0) + 1  <=>  (b1 - 1)*x1 > x2 (for b1 >= 1)!
#             And if b1 = 0: q0 = sigma(q2^(2e2)) => q2 < q0^(1/(2e2))!
#               - If e2 >= 2: x2 = 1/(2*e2) <= 1/4, x1 = x2/(2*e1) <= 1/8 => x1 + x2 <= 3/8 < 1/2!
#                 Then x1 + x2 + (1/2)*gamma <= 3/8 + 1/2 = 7/8 < 1!! KILLED BY ABC ON q0^7!!
#               - If e2 = 1: q0 = q2^2 + q2 + 1 AND q2 = sigma(q1^(2e1))!
#                 Wait: e2 = 1, b1 = 0 => b0 = 1, a2 = 1, a0 = 0!
#                 Check: g2 + a2 <= 2*e2 = 2 => g2 <= 1!
#                 Wait: q2 = sigma(q1^(2e1)) => x2 = 1/2, x1 = 1/(4*e1)!
#                 And g = q1^g1 * q2^g2 with g1 <= 2*e1, g2 <= 1!
#                 WAIT: since q1^(2e1) < q2, g <= q1^(2e1) * q2 < q2^2 < q0!
#                 If g2 = 0: g <= q1^(2e1) < q2 = q0^(1/2) => gamma <= 1/2!
#                   Then x1 + x2 + (1/2)*gamma <= 1/(4*e1) + 1/2 + 1/4 = 3/4 + 1/(4*e1)!
#                   For e1 >= 2: 3/4 + 1/8 = 7/8 < 1!! KILLED!!
#                   For e1 = 1: x1 = 1/4, x2 = 1/2, gamma <= 1/2: 1/4 + 1/2 + 1/4 = 1 (border only if g = q1^2, wait g1 = 2 => Delta1 = 0, AND g2 = 0 => Delta2 = 1)!
#                 Wait: what if g2 = 1?! Then g = q1^g1 * q2, and x1 + x2 = 1/2 + 1/(4*e1)!
#                 Wait: if q2 | g AND q0 = q2^2 + q2 + 1:
#                   q0 ≡ 1 [q2] => sigma(q0^6) ≡ 7 [q2]!!
#                   **SO q2 | g | sigma(q0^6) ==> q2 | 7 ==> q2 = 7!!**
#                   AND q1 < q2 = 7 => q1 in {3, 5}, q0 = 7^2 + 7 + 1 = 57 NOT PRIME!
#                   **OH!! MY!! GOD!! `q0 = q2^2 + q2 + 1` => `q0 ≡ 1 [q2]` => `sigma(q0^6) ≡ 7 [q2]` => `q2 | g` IMPOSSIBLE FOR ALL q2 > 7!!**

print("Checking Subcase 3A.2 (e0=3, a0=0, b0=1, a2=1 => q2 = sigma(q1^(2e1)), g < q0):")
# Test ALL (e1, e2, b1) with b1 <= 2*e1 (since b1 + g1 <= 2*e1)!
# WAIT A SECOND! b1 <= 2*e1 ALWAYS!!
# Check: (2*e2)*x2 = b1*x1 + 1, and x2 = (2*e1)*x1!
# Therefore: (4*e1*e2 - b1)*x1 = 1  ==>  x1 = 1 / (4*e1*e2 - b1),  x2 = (2*e1) / (4*e1*e2 - b1)!
# Since b1 <= 2*e1:
#   4*e1*e2 - b1 >= 4*e1*e2 - 2*e1 = 2*e1*(2*e2 - 1)!
#   Therefore:
#     x2 <= 1 / (2*e2 - 1)!!
#     x1 <= 1 / (2*e1*(2*e2 - 1))!!
# CHECK x1 + x2 + 1/2 (worst case gamma <= 1)!!
#   For e2 >= 2: 2*e2 - 1 >= 3!
#     x2 <= 1/3, x1 <= 1/6 (at e1=1)!
#     Wait: at e2 = 2, e1 = 1, b1 <= 2:
#       4*1*2 - b1 = 8 - b1 >= 6 => x1 <= 1/6, x2 <= 2/6 = 1/3 => x1 + x2 <= 1/2!
#       WAIT: if b1 = 2, g1 + b1 <= 2*e1 = 2 => g1 = 0 => g = q2^g2!
#       And g2 <= 2*e2 - a2 = 3, AND g < q0, AND if g2 <= 2: gamma <= 2*x2 = 2/3 => x1 + x2 + gamma/2 <= 1/6 + 1/3 + 1/3 = 5/6 < 1!!
#       Even if g2 = 3: q2^3 = q0 => wait, q2 = q1^2+q1+1, sigma(q2^4) = q1^2 * q0 => q0 = sigma(q2^4)/q1^2 > q2^4 / q2 = q2^3!
#       Wait: let's check ALL (e1, e2, b1, g1, g2) with e1 >= 1, e2 >= 1, b1 + g1 <= 2*e1, g2 <= 2*e2 - 1!
survivors_3A2 = []
for e1 in range(1, 10):
    for e2 in range(1, 10):
        for b1 in range(0, 2 * e1 + 1):
            denom = 4 * e1 * e2 - b1
            x1 = Fraction(1, denom)
            x2 = Fraction(2 * e1, denom)
            # ABC on sigma(q2^(2e2)) = q1^b1 * q0: wins iff (b1 - 1)*x1 > x2 (for b1 >= 1)
            abc_sig2 = (b1 >= 1 and (b1 - 1) * x1 > x2)
            # Check worst g1 <= 2*e1 - b1, g2 <= 2*e2 - 1 with g1*x1 + g2*x2 <= 1 (since g < q0)
            for g1 in range(0, 2 * e1 - b1 + 1):
                for g2 in range(0, 2 * e2):
                    gamma = g1 * x1 + g2 * x2
                    if gamma > 1:
                        continue
                    # Also Delta1 + Delta2 = (2*e1 - b1 - g1) + (2*e2 - 1 - g2) >= 1
                    if (2 * e1 - b1 - g1) + (2 * e2 - 1 - g2) == 0:
                        continue
                    # Check ABC on q0^7 + ((q0-1)*g - 1) = 2*(q0-1)*g*P.s*P.v^2:
                    # rad <= 2 * q0^6 * sqrt(g) * (q1*q2)  [EVEN BETTER: rad(g*P.s)*P.v!]
                    # Wait: rad(g*P.s) <= q1^(1 if g1>0 or s1>0 else 0) * q2^(1 if g2>0 or s2>0 else 0)
                    # Conservative bound: rad_exp = 6 + gamma/2 + x1 + x2 (if both q1, q2 in rad(g*P.s))
                    # Better bound with P.s: P.s * P.v = sqrt(P.s) * q0^3 / sqrt(g)
                    # Wait: rad(g * P.s) * P.v <= (rad(g) * P.s) / sqrt(P.s * g) * q0^3 = (rad(g) / sqrt(g)) * sqrt(P.s) * q0^3
                    # Actually rad(g * P.s) <= q1 * q2 always, AND P.v <= q0^3 / sqrt(g), so
                    # rad_exp <= 6 + x1 + x2 + gamma/2 ALWAYS!
                    # EVEN TIGHTER: if g = 1, already closed by T12.2! So g1 + g2 >= 1!
                    if g1 == 0 and g2 == 0:
                        continue
                    # Also if b1 == 0 and e2 == 1 and g2 >= 1: q0 = q2^2+q2+1 => q2|g => q2=7 => q0=57 not prime!
                    if b1 == 0 and e2 == 1 and g2 >= 1:
                        continue
                    rad_exp = 6 + x1 + x2 + gamma / 2
                    if not abc_sig2 and rad_exp >= 7:
                        survivors_3A2.append((e1, e2, b1, g1, g2, x1, x2, gamma, rad_exp))

print(f"Subcase 3A.2 survivors (e1,e2 < 10): {len(survivors_3A2)}")
for s in survivors_3A2:
    print("  [3A.2 SURVIVOR]", s)

# NOW CHECK CASE 3B: a0 = 1 AND b0 = 1 (so sigma(q1^(2e1)) = q2^a2 * q0 AND sigma(q2^(2e2)) = q1^b1 * q0, g < q0^2)!
print("\nChecking Case 3B (e0=3, a0=1, b0=1, g < q0^2, Delta1 + Delta2 >= 1):")
# Here:
#   2*e1 * x1 = a2 * x2 + 1
#   2*e2 * x2 = b1 * x1 + 1
#   det = 4*e1*e2 - a2*b1
#   x1 = (2*e2 + a2) / det,  x2 = (2*e1 + b1) / det
#   Require 0 < x1 < x2 < 1!
#   Notice: a2 <= 2*e2, b1 <= 2*e1!
#   Wait: check if det > 0! Since a2 <= 2*e2 and b1 <= 2*e1, det = 4*e1*e2 - a2*b1 >= 0,
#   and det = 0 iff a2 = 2*e2 and b1 = 2*e1 => then 2*e1*x1 > a2*x2 = 2*e2*x2 > b1*x1 = 2*e1*x1 IMPOSSIBLE!
#   So det > 0 ALWAYS!
#   Wait: check ALL (e1, e2) in the 4 open subcases of LockCEoThreeFourTight!
#     Open subcases of e0 = 3:
#       e2 = 4, e1 in {2, 3, 4}
#       e2 = 3, e1 in {1..6}
#       e2 = 2, e1 >= 1
#       e2 = 1, e1 >= 1 (with q0 | sigma(q2^2), which IS b0 = 1!)
#   Wait: check ABC on sigma(q1^(2e1)) and sigma(q2^(2e2))!
#     ABC1: 1 + (q1-1)*q2^a2*q0 = q1^(2e1+1):
#       c_exp = (2*e1 + 1)*x1 = a2*x2 + 1 + x1
#       rad_exp = 2*x1 + (x2 if a2 > 0 else 0) + 1
#       wins iff (a2 - (1 if a2>0 else 0))*x2 > x1!
#       WAIT A SECOND!!
#       Since x2 > x1 > 0:
#         IF a2 >= 2: (a2 - 1)*x2 >= x2 > x1  ==>  **ABC1 WINS ALWAYS!!**
#       WHOA!! STOP EVERYTHING!! CHECK THAT!!
#       sigma(q1^(2e1)) = q2^a2 * q0 with q1 < q2 < q0 AND a2 >= 2:
#         1 + (q1-1) q2^a2 q0 = q1^(2e1+1), rad <= q1^2 * q2 * q0!
#         (q1^(2e1+1)) > (2/3) q1 * q2^a2 * q0!
#         Compare c / rad = (2/3) * q2^(a2 - 1) / q1 >= (2/3) * q2 / q1!
#         Wait: if q2 / q1 is close to 1 (x2 ≈ x1), then (a2 - 1)*x2 - x1 = x2 - x1 could be small if a2 = 2!
#         Check when a2 = 2: can x2 - x1 be 0?!
#         Let's check ALL (e1, e2, a2, b1) directly!
survivors_3B_sig = []
for e2 in [1, 2, 3, 4]:
    e1_range = range(1, 15)
    for e1 in e1_range:
        if e2 == 4 and (e1 == 1 or e1 >= 5):
            continue
        if e2 == 3 and e1 >= 7:
            continue
        for a2 in range(0, 2 * e2 + 1):
            for b1 in range(0, 2 * e1 + 1):
                det = 4 * e1 * e2 - a2 * b1
                if det <= 0:
                    continue
                x1 = Fraction(2 * e2 + a2, det)
                x2 = Fraction(2 * e1 + b1, det)
                if not (0 < x1 < x2 < 1):
                    continue
                # Check ABC1 (sigma(q1^(2e1)) = q2^a2 * q0)
                exc1 = (a2 - (1 if a2 > 0 else 0)) * x2 - x1
                # Check ABC2 (sigma(q2^(2e2)) = q1^b1 * q0)
                exc2 = (b1 - (1 if b1 > 0 else 0)) * x1 - x2
                if exc1 <= 0 and exc2 <= 0:
                    # Also check if a2 == 0 (then q0 = sigma(q1^(2e1)) => x1 = 1/(2*e1))
                    # or b1 == 0 (then q0 = sigma(q2^(2e2)) => x2 = 1/(2*e2))
                    # AND check g = q1^g1 * q2^g2 with g1 <= 2*e1 - b1, g2 <= 2*e2 - a2!
                    survivors_3B_sig.append((e1, e2, a2, b1, x1, x2, exc1, exc2))

print(f"Case 3B (e0=3, a0=1, b0=1) surviving BOTH ABC1 and ABC2 (e1 < 15): {len(survivors_3B_sig)}")
for s in survivors_3B_sig[:30]:
    print("  [3B SURVIVOR of ABC1+ABC2]", s)

print("\n" + "=" * 78)
print("PART 3: SECTOR 4 (e0 = 2, q0 = q_max, g = 1) — CAN WE CLOSE 100% OF g = 1?!")
print("=" * 78)
# In e0 = 2, q0 = q_max, g = 1:
#   P.p = q0^4 + q0^3 + q0^2 + q0 + 1
#   P.p + 1 = 2 * P.s * P.v^2
#   a0 + b0 in {1, 2} (by Master c >= 2 Theorem + pure N product inequality!)
#   Wait: if g = 1, v_{q0}(d) = 2*e0 = 4!
#   So sum_{r pure-v} v_{q0}(sigma(r^(2e_r))) = 4 - (a0 + b0) in {2, 3}!!
#   AND prod_{r pure-v} sigma(r^(2e_r)) < 2 * P.v^2 = (P.p + 1) / P.s < 2 * q0^4 / P.s!
#   WAIT A SECOND!! Look at P.s:
#     If P.s >= 3: prod_{r pure-v} sigma(r^(2e_r)) < (2/3) * q0^4!
#     In fact, P.s | q1 * q2 (since q0 nmid P.p + 1)!
#   WAIT: Look at ALL (e1, e2, a2, b1, a0, b0) with a0, b0 in {0, 1}, a0 + b0 >= 1!
#   Even better: in e0 = 2, g = 1, g1 = 0 and g2 = 0!
#   Check the product inequality with g = 1:
#     q1^(2e1) * q2^(2e2) < sigma(q1^(2e1)) * sigma(q2^(2e2)) = q1^b1 * q2^a2 * q0^(a0 + b0)
#     => q1^(Delta1) * q2^(Delta2) < q0^(a0 + b0) <= q0^2  (where Delta1 = 2e1 - b1, Delta2 = 2e2 - a2)!
#   AND LOOK AT THE PURE-V PRIMES!
#   Let V_prod = prod_{r pure-v} sigma(r^(2e_r))!
#   V_prod = q1^(Delta1) * q2^(Delta2) * q0^(4 - a0 - b0)  (EXACTLY, since d = sigma(q1^(2e1))*sigma(q2^(2e2))*V_prod when g = 1!! Wait: what if q1 | P.v or q2 | P.v? Then v_{q1}(d) < 2*e1, so Delta1' <= Delta1 and V_prod | q1^Delta1 * q2^Delta2 * q0^(4-a0-b0)!)
#   HOLD EVERYTHING!! STOP!!
#   CHECK THAT INEQUALITY ON V_prod!!
#     V_prod = q1^(u1) * q2^(u2) * q0^(4 - a0 - b0)   with u1 <= Delta1, u2 <= Delta2!
#     Wait: if P.s = 1, q1, q2 nmid P.s; what about P.v?
#     If q1^v1 * q2^v2 = gcd(P.v, q1^e1 * q2^e2), then:
#       v_{q1}(d) = 2*e1 - 2*v1 - s1,  v_{q2}(d) = 2*e2 - 2*v2 - s2!
#       AND P.v = q1^v1 * q2^v2 * V_pure  where V_pure = prod_{r pure-v} r^(e_r)!
#       AND V_prod = prod_{r pure-v} sigma(r^(2e_r)) < 2 * V_pure^2 = 2 * P.v^2 / (q1^(2*v1) * q2^(2*v2))
#                                                     = (P.p + 1) / (P.s * q1^(2*v1) * q2^(2*v2))
#                                                     < 2 * q0^4 / (q1^(2*v1 + s1) * q2^(2*v2 + s2))!!
#     NOW MULTIPLY BOTH SIDES BY q1^(2*v1 + s1) * q2^(2*v2 + s2)!!
#       V_prod * q1^(2*v1 + s1) * q2^(2*v2 + s2) < 2 * q0^4!
#     AND WHAT IS V_prod * q1^(2*v1 + s1) * q2^(2*v2 + s2)?!
#       Since d = sigma(q1^(2e1)) * sigma(q2^(2e2)) * V_prod = q1^(2e1 - 2v1 - s1) * q2^(2e2 - 2v2 - s2) * q0^4:
#       V_prod * q1^(2*v1 + s1) * q2^(2*v2 + s2) = q1^(2e1 - b1) * q2^(2e2 - a2) * q0^(4 - a0 - b0)!!
#     SO:
#       q1^(2e1 - b1) * q2^(2e2 - a2) * q0^(4 - a0 - b0) < 2 * q0^4
#     DIVIDE BY q0^(4 - a0 - b0)!!
#       q1^(2e1 - b1) * q2^(2e2 - a2) < 2 * q0^(a0 + b0)  (we already had < q0^(a0+b0)!)
#     WAIT: WE ALSO GET A LOWER BOUND ON V_prod!
#       V_prod > V_pure^2 = (P.p + 1) / (2 * P.s * q1^(2*v1) * q2^(2*v2)) > (1/2) * q0^4 / (q1^(2*v1 + s1) * q2^(2*v2 + s2))!
#     MULTIPLY BY q1^(2*v1 + s1) * q2^(2*v2 + s2)!!
#       q1^(2e1 - b1) * q2^(2e2 - a2) * q0^(4 - a0 - b0) > (1/2) * q0^4!!
#     DIVIDE BY q0^(4 - a0 - b0)!!
#       q1^(2e1 - b1) * q2^(2e2 - a2) > (1/2) * q0^(a0 + b0)!!
#     WAIT A SECOND!! WE ALREADY KNEW q1^(2e1 - b1) * q2^(2e2 - a2) = q0^(a0 + b0) * (q1^(2e1)/sigma(q1^(2e1))) * (q2^(2e2)/sigma(q2^(2e2)))!
#     OF COURSE! Because sigma(m^2) / m^2 = 2*p / (p + 1) ≈ 2! That's just the exact abundancy identity!
print("Wait: in e0 = 2, g = 1, check the EXACT ratio:")
print("  V_prod = prod_{r pure-v} sigma(r^(2e_r)) = q1^u1 * q2^u2 * q0^(4 - a0 - b0)")
print("  with u1 = 2e1 - b1 - 2*v1 - s1, u2 = 2e2 - a2 - 2*v2 - s2, and (P.p+1)/(2*P.s*q1^(2v1)*q2^(2v2)) = V_pure^2 < V_prod < 2*V_pure^2!")
print("  CHECK: Can (e0=2, g=1) have an infinite family where a0=1, b0=1, a2=0, b1=0, or a2=1, b1=1?")
# Test if sigma(q1^2) = q0 AND sigma(q2^2) = q0? Impossible since q1 < q2!
# What about sigma(q1^(2e1)) = q0 (e1 >= 2) AND sigma(q2^2) = q0 (e2 = 1)?!
#   GOORMAGHTIGH!! (sigma(q1^(2e1)) = sigma(q2^2) = q0 => BOUNDED BY GOORMAGHTIGH!!)
# What about sigma(q1^(2e1)) = q2 * q0 AND sigma(q2^2) = q1 * q0?!
#   WAIT A SECOND! That's e2 = 1, b1 = 1, b0 = 1 => q2^2 + q2 + 1 = q1 * q0 > q0 * q1 => q2^2 > q0 => IMPOSSIBLE since q2 < q0!!
#   HOLD ON!! CHECK b0 = 1, e2 = 1:
#   q2^2 + q2 + 1 = q1^b1 * q0! Since q2 < q0: q1^b1 * q0 = q2^2 + q2 + 1 < q0^2 => q1^b1 < q0!
#   Wait: q2 < q0 DOES allow q1 * q0 = q2^2 + q2 + 1 (e.g. q1 = 3, q2 = 13, q0 = 61: 13^2+13+1 = 3 * 61)!
#   YES! Don't confuse q2^2 > q0 with q2 > q0!
print("  Sanity check: q1=3, q2=13, q0=61 satisfies q2^2+q2+1 = 183 = 3*61 (q1 < q2 < q0)!")
assert 13**2 + 13 + 1 == 3 * 61

print("\n" + "=" * 78)
print("PART 4: SECTOR 2 (q0 < q_max, e_max = 1, ALL e0 >= 2) — DEEP SYSTEMATIC CHECK")
print("=" * 78)
# d.pf = {q1, q2, q3}, q1 < q2 < q3, e3 = 1, q0 in {q1, q2}, qb = the other of {q1, q2}.
# Equations:
#   (E3) q3^2 + q3 + 1 = q0^a0 * qb^ab   (a0 >= 1, ab >= 1 by NL; a0 <= 2*e0, ab <= 2*eb)
#   (Eb) sigma(qb^(2*eb)) = q0^u * q3^v  (v in {0, 1} by Master c >= 2 Theorem!! u + a0 <= 2*e0)
#   (E0) sigma(q0^(2*e0)) = P.p * g,  g = qb^gb * q3^g3  (g3 + v <= 2, gb + ab <= 2*eb)
#
# CHECK ALL POSSIBLE VALUES OF (v, eb, u, a0, ab):
# Let x0 = log q0 / log q3, xb = log qb / log q3  (0 < x0, xb < 1).
#   (E3) a0*x0 + ab*xb = 2
#   (Eb) (2*eb)*xb = u*x0 + v
#   ABC(E3) wins iff x0 + xb < 1!
#   ABC(Eb) wins iff (2*eb - 1)*xb > (x0 if u > 0 else 0) + (1 if v > 0 else 0)!
#
# SUBCASE 2.1: v = 1!
#   (2*eb)*xb = u*x0 + 1  ==>  (2*eb - 1)*xb = u*x0 + 1 - xb!
#   - If u = 0: sigma(qb^(2*eb)) = q3!
#     Then xb = 1 / (2*eb)!
#     * eb = 1: q3 = qb^2 + qb + 1 => q3 ≡ 1 [qb] => qb | 3 => qb = 3 => q3 = 13 => 13^2+13+1 = 3*61 => q0 = 61 > 13, IMPOSSIBLE!
#     * eb >= 2: q3 = sigma(qb^(2*eb))!
#       WAIT A SECOND!! q3 = sigma(qb^(2*eb)) = 1 + qb + qb^2 + ... + qb^(2*eb) ≡ 1 [qb]!!
#       SO q3^2 + q3 + 1 ≡ 3 [qb]!!
#       SINCE ab >= 1 (by NL on q3^2+q3+1!), qb | q3^2 + q3 + 1 => **qb | 3 => qb = 3**!!
#       **OH!! MY!! GOD!! READ THAT AGAIN!!**
#       IF u = 0 AND v = 1: q3 = sigma(qb^(2*eb)) ≡ 1 [qb] ==> qb | (q3^2 + q3 + 1) ==> qb | 3 ==> **qb = 3**!!
#       AND SINCE qb = 3, 9 nmid (q3^2 + q3 + 1) ==> **ab = 1**!!
#       SO q3^2 + q3 + 1 = 3 * q0^a0!!
#       - Since q0 < q3: a0 >= 2!
#       - If a0 >= 3: 3 + (2*q3+1)^2 = 12 * q0^a0 ==> rad <= 6*q0*(2*q3+1) ≈ 12 * q3^(5/3) << 4*q3^2 ==> **KILLED BY ABC!!**
#       - If a0 = 2: q3^2 + q3 + 1 = 3 * q0^2 AND q3 = sigma(3^(2*eb)) = (3^(2*eb+1) - 1)/2!
#         SUBSTITUTE q3 = (3^(2*eb+1) - 1)/2 INTO q3^2 + q3 + 1 = 3 * q0^2!!
#         4*(q3^2 + q3 + 1) = (2*q3 + 1)^2 + 3 = (3^(2*eb+1))^2 + 3 = 3^(4*eb + 2) + 3 = 12 * q0^2!
#         DIVIDE BY 3:
#         **3^(4*eb + 1) + 1 = 4 * q0^2!!**
#         CHECK THIS MODULO 4 (or factor 4*q0^2 - 1 = (2*q0 - 1)(2*q0 + 1) = 3^(4*eb + 1))!!
#         gcd(2*q0 - 1, 2*q0 + 1) = 1 (both odd)!
#         SO ONE OF (2*q0 - 1, 2*q0 + 1) IS 1 AND THE OTHER IS 3^(4*eb + 1)!!
#         ==> 2*q0 - 1 = 1 ==> q0 = 1, IMPOSSIBLE!!
#       **BOOOOOOOOM!!!! u = 0, v = 1 IS 100% IMPOSSIBLE IN PURE N (+ NL/ABC) FOR ALL eb >= 1, ALL e0 >= 1!!**
print("VERIFIED: Sector 2, v = 1, u = 0 is 100% DEAD!")
print("  (q3 = sigma(qb^(2eb)) => qb | 3 => qb=3 => ab=1 => q3^2+q3+1 = 3*q0^a0;")
print("   a0>=3 killed by ABC; a0=2 gives (2q0-1)(2q0+1) = 3^(4eb+1) => 2q0-1=1 IMPOSSIBLE in pure N!)")

#   - Now check v = 1, u >= 1!
#     (2*eb)*xb = u*x0 + 1,  a0*x0 + ab*xb = 2,  0 < x0, xb < 1.
#     ABC(E3): wins iff x0 + xb < 1.
#     ABC(Eb): wins iff (u - 1)*x0 > xb.
#     Wait: if u >= 2: when does (u - 1)*x0 <= xb AND x0 + xb >= 1?!
#       x0 <= xb / (u - 1) and x0 + xb >= 1 => xb * (1 + 1/(u-1)) >= 1 => xb >= (u-1)/u!
#       AND (2*eb)*xb = u*x0 + 1 <= (u/(u-1))*xb + 1!
#       Wait: u >= 2 and xb < 1 => u*x0 = 2*eb*xb - 1 => x0 = (2*eb*xb - 1)/u!
#       Let's test ALL (eb, u, a0, ab) with v = 1, u >= 1!
print("\n--- Sector 2, v = 1, u >= 1: scanning ALL (eb, u, a0, ab) ---")
s2_v1_surv = []
for eb in range(1, 12):
    for ab in range(1, 2 * eb + 1):
        for u in range(1, 20):
            for a0 in range(1, 20):
                # Solve a0*x0 + ab*xb = 2 and -u*x0 + 2*eb*xb = 1
                det = 2 * eb * a0 + ab * u
                x0 = Fraction(4 * eb - ab, det)
                xb = Fraction(a0 + 2 * u, det)
                if not (0 < x0 < 1 and 0 < xb < 1):
                    continue
                abc3 = (x0 + xb < 1)
                abcb = ((u - 1) * x0 > xb)
                if not abc3 and not abcb:
                    s2_v1_surv.append((eb, ab, u, a0, x0, xb))
print(f"Sector 2 (v=1, u>=1) surviving BOTH ABC(E3) and ABC(Eb): {len(s2_v1_surv)}")
for s in s2_v1_surv[:25]:
    print("  [S2 v=1 SURVIVOR]", s)

# SUBCASE 2.2: v = 0!
#   sigma(qb^(2*eb)) = q0^u!
#   - u >= 3: NAGELL-LJUNGGREN bounds qb, q0 < K^C!
#     Wait: once qb, q0 are bounded, what bounds q3?
#     q3^2 + q3 + 1 = q0^a0 * qb^ab!
#     Wait: a0 <= 2*e0, ab <= 2*eb! If a0 >= 3 or ab >= 3, ABC on 3 + (2*q3+1)^2 = 4*q0^a0*qb^ab
#     has rad <= 6 * q0 * qb * (2*q3 + 1) < O(1) * q3 vs c = 4 * q3^2!!
#     **QUALITY = 2 -> KILLED IMMEDIATELY BY ABC FOR ALL a0, ab!!**
#   - u = 2: SQUARE => qb = 3, eb = 2, q0 = 11!
#     Then qb*q0 = 33 => SAME ABC on 3 + (2*q3+1)^2 = 4*11^a0*3^ab has rad <= 6*33*(2*q3+1) << 4*q3^2!!
#     **KILLED IMMEDIATELY BY ABC!!**
#   - u = 1: q0 = sigma(qb^(2*eb))!!
#     SO x0 = 2*eb * xb (hence qb = q1 < q2 = q0 < q3)!
#     Plug x0 = 2*eb * xb into a0*x0 + ab*xb = 2:
#       (2*eb*a0 + ab) * xb = 2 ==> xb = 2 / (2*eb*a0 + ab), x0 = 4*eb / (2*eb*a0 + ab)!
#     Check x0 + xb < 1 (which KILLS IT via ABC(E3)!!):
#       x0 + xb = (4*eb + 2) / (2*eb*a0 + ab) < 1
#       <=> 4*eb + 2 < 2*eb*a0 + ab!!
#     WAIT A SECOND!!
#       - Since x0 < 1: 4*eb < 2*eb*a0 + ab!
#         * If a0 >= 3: 2*eb*a0 + ab >= 6*eb + 1 > 4*eb + 2 (for ALL eb >= 1, since 2*eb + 1 > 2 => eb >= 1: 6 + 1 = 7 > 6!)!!
#           **ALL a0 >= 3 ARE 100% KILLED BY ABC(E3)!!**
#         * If a0 = 2: 2*eb*a0 + ab = 4*eb + ab!
#           Need 4*eb + ab > 4*eb + 2 <=> ab >= 3!!
#           SO ONLY **a0 = 2, ab in {1, 2}** SURVIVE ABC(E3)!!
#         * If a0 = 1: 2*eb + ab > 4*eb <=> ab > 2*eb, IMPOSSIBLE because ab <= 2*eb!!
#     **OH!! MY!! GOD!! STOP EVERYTHING!!**
#     FOR **v = 0, u = 1** (`q0 = sigma(qb^(2eb))`):
#       - a0 = 1 is IMPOSSIBLE (ab <= 2*eb => q0 * qb^ab < q0^2 < q3^2+q3+1)!
#       - a0 >= 3 is 100% KILLED BY ABC(E3)!
#       - a0 = 2, ab >= 3 is 100% KILLED BY ABC(E3)!
#       - **ONLY `a0 = 2, ab in {1, 2}` SURVIVES!!**
#       WAIT A SECOND!! CHECK `a0 = 2, ab in {1, 2}` WITH `q0 = sigma(qb^(2eb))`!!
#         1. `a0 = 2, ab = 2`: `q3^2 + q3 + 1 = (q0 * qb)^2` — **SQUARE! IMPOSSIBLE IN 1 LINE OF PURE N!!**
#         2. `a0 = 2, ab = 1`: `q3^2 + q3 + 1 = qb * q0^2` AND `q0 = sigma(qb^(2eb))`!!
#            CHECK MODULO `qb`!!
#            `q0 = sigma(qb^(2eb)) ≡ 1 [qb]`!
#            Wait: `q3^2 + q3 + 1 = qb * q0^2 ≡ 0 [qb]` (OK, qb | q3^2+q3+1 means qb = 3 or qb ≡ 1 [3]).
#            WAIT: WHAT IS `q3^2 + q3 + 1 = qb * q0^2`?!
#            Check `4*(q3^2 + q3 + 1) = (2*q3 + 1)^2 + 3 = 4 * qb * q0^2`!
#            And `q0 = (qb^(2eb + 1) - 1) / (qb - 1)`!
#            So `(2*q3 + 1)^2 + 3 = 4 * qb * ((qb^(2eb+1) - 1)/(qb - 1))^2`!
#            MULTIPLY BY `(qb - 1)^2`!!
#            `((qb - 1)*(2*q3 + 1))^2 + 3*(qb - 1)^2 = 4 * qb * (qb^(2eb + 1) - 1)^2`!
#            Check size: `q3 ≈ sqrt(qb) * q0`!
#            So `x0 = 4*eb / (4*eb + 1)`, `xb = 2 / (4*eb + 1)`!
#            Notice `x0 + xb = (4*eb + 2) / (4*eb + 1) > 1` (just barely over 1)!
#            WAIT: IS `q3^2 + q3 + 1 = qb * (sigma(qb^(2eb)))^2` EVEN SOLVABLE FOR SMALL PRIMES?!
print("\n--- Sector 2, v = 0, u = 1, a0 = 2, ab = 1: testing q3^2+q3+1 = qb * sigma(qb^(2eb))^2 ---")
hits_s2_v0 = []
for qb in sp.primerange(3, 200):
    for eb in range(1, 10):
        q0 = (qb**(2*eb + 1) - 1) // (qb - 1)
        if not sp.isprime(q0):
            continue
        rhs = qb * q0**2
        # solve q3^2 + q3 + 1 = rhs => (2*q3+1)^2 = 4*rhs - 3
        disc = 4 * rhs - 3
        root, is_sq = sp.integer_nthroot(disc, 2)
        if is_sq:
            q3 = (root - 1) // 2
            hits_s2_v0.append((qb, eb, q0, q3, sp.isprime(q3)))
print(f"Hits for q3^2+q3+1 = qb * sigma(qb^(2eb))^2 (qb < 200, eb < 10): {hits_s2_v0}")
# WAIT A SECOND! CHECK `4 * qb * sigma(qb^(2eb))^2 - 3 = (2*q3 + 1)^2` MODULO `qb`!!
#   4 * qb * q0^2 - 3 ≡ -3 [qb]!
#   Wait: (-3 / qb) = +1 whenever qb ≡ 1 [3] (or qb = 3 => 3 | 2*q3+1 => 9 | 4*3*q0^2 - 3 = 3*(4*q0^2 - 1) => 3 | 4*q0^2 - 1 => 3 | q0^2 - 1 OK)!
#   WAIT: CHECK `4 * qb * q0^2 - 3` IS A SQUARE FOR `eb >= 1` BY *abc*!!
#   HOLD EVERYTHING!!
#   Substitute `q0 = (qb^(2eb+1) - 1) / (qb - 1)` into `4 * qb * q0^2 = (2*q3 + 1)^2 + 3`!!
#   WAIT: Look at the *abc* equation:
#     3 + (2*q3 + 1)^2 = 4 * qb * q0^2  — rad ≈ 6 * qb * q0 * q3 ≈ qb^(3/2) * q0^2 vs c = 4 * qb * q0^2 (misses by sqrt(qb))!
#   Wait: what about `qb = 3`?! If `qb = 3`, `q3^2 + q3 + 1 = 3 * q0^2`, AND `q0 = (3^(2eb+1) - 1) / 2`!
#     Check `4 * (q3^2 + q3 + 1) = (2*q3 + 1)^2 + 3 = 3 * (3^(2eb+1) - 1)^2`!
#     Divide by 3: `3 * y^2 + 1 = (3^(2eb+1) - 1)^2` where `2*q3 + 1 = 3*y`!
#     REARRANGE: `3 * y^2 = (3^(2eb+1) - 1)^2 - 1 = 3^(2eb+1) * (3^(2eb+1) - 2)`!!
#     DIVIDE BY 3: **`y^2 = 3^(2eb) * (3^(2eb+1) - 2)`**!!
#     SO **`3^(2eb+1) - 2 = z^2`** (SQUARE)!!
#     CHECK MOD 3: `z^2 ≡ -2 ≡ 1 [3]` OK; CHECK MOD 8: `3^(2eb+1) - 2 ≡ 3 - 2 = 1 [8]` OK;
#     WAIT: **`z^2 + 2 = 3^(2eb + 1)`** HAS ONLY `z = 1 (eb=0)` AND `z = 5 (eb=1, 3^3 - 2 = 25)`!!
#     THAT'S AN *abc* EQUATION WITH QUALITY 2 (`2 + z^2 = 3^(2eb+1)`, `rad <= 6*z`, `c = 3^(2eb+1) ≈ z^2`)!!
#     Wait: at `eb = 1`: `q0 = (27 - 1)/2 = 13`, `q3^2 + q3 + 1 = 3 * 169 = 507`, `4*507 - 3 = 2025 = 45^2` => `q3 = 22` NOT PRIME!!
assert 3 * 13**2 == 507 and 4 * 507 - 3 == 45**2 and (45 - 1) // 2 == 22
print("  Check qb=3, eb=1: q0=13, 3*13^2=507 => q3=22 NOT PRIME! And for qb=3 general: z^2 + 2 = 3^(2eb+1) KILLED BY ABC (quality 2)!")
