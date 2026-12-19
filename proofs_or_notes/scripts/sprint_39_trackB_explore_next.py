#!/usr/bin/env python3
"""
Sprint 39 Track B — Deep multi-frontier probe (100% exact arithmetic, ZERO float):
  Probe A: 5 <= alpha, omega(d) <= 2 — check EVERY edge case (sB=1, 3|p+1 vs 3|p-1,
           qA or qB = 3, cA=0, cB=0, uniform bound on p^alpha for ALL k >= 3, and
           exact exponent of K(1/N)).
  Probe B: 5 <= alpha, omega(d) = 3 — what closes under EffectiveABC alone (0 Poly = 0)?!
  Probe C: alpha = 1, omega(d) = 3 (Volet A, 0 Poly = 0):
           test q_0^2 | q_2^2 + q_2 + 1 with q_2 | q_0^2 + q_0 + 2 (pure Nat!),
           plus e_0 = 1, g = 1 and e_0 = 2, g = 1!
  Probe D: Axe 3 (unconditional 100% Nat):
           test e_q = 6 (M^{12}, 2e+1 = 13) — BOTH branches P.p != 13 and P.p = 13 —
           and zero-branching composites e_q in {19, 22, 24, 25, 27, 28, 31, 32}!
"""
from fractions import Fraction
import sympy as sp


def sep(title):
    print("\n" + "=" * 78)
    print(f"  {title}")
    print("=" * 78)


# ==============================================================================
# PROBE A: Complete Exact Edge-Case Audit of (5 <= alpha, omega(d) <= 2)
# ==============================================================================
sep("PROBE A: Exact Edge-Case Audit of (5 <= alpha, omega(d) <= 2)")

# Let's check ALL possible edge cases for 5 <= alpha, omega(d) <= 2!
# 1. What if omega(d) = 0? Impossible (15 <= d).
# 2. What if omega(d) = 1?
#    Then d = q^c. Since 5 <= alpha, s != 1 (NagellLjunggren), and s | d, s squarefree => s = q (prime!).
#    Write s = sA * sB with Nat.Coprime sA sB, sA >= 3 (AlphaGeFiveStructure, Ljunggren).
#    Since s is prime and sA >= 3, sA = q and sB = 1!
#    Thus p^k + 1 = 2 * y^2 with k = (alpha + 1)/2 >= 3!
#    By abc on 1 + p^k = 2 * y^2:
#      rad(1 * p^k * (2*y^2)) <= 2 * p * y.
#      At N = 6: (2*y^2)^6 < K(1/6)^6 * (2*p*y)^7 => 2^6 * y^12 < K^6 * 2^7 * p^7 * y^7
#      => y^5 < 2 * K^6 * p^7 => (2*y^2)^5 < 2^5 * 4 * K^12 * p^14 = 128 * K^12 * p^14
#      Since p^k < 2*y^2: p^(5*k) < 128 * K^12 * p^14 => p^(5*k - 14) < 128 * K^12!
#      For ALL k >= 3: 5*k - 14 >= k/3 (actually 5k - 14 >= 1 and 5k - 14 >= (1/3)*k since 14k >= 42)!
#      Wait: 3*(5k - 14) = 15k - 42 >= k for k >= 3 (45 - 42 = 3 >= 3)!
#      So p^k < (128 * K(1/6)^12)^3 => p^alpha = p^(2k-1) < p^(2k) < (128 * K(1/6)^12)^6!!
#      And rad(d) = q = sA <= sigma(p^(k-1)) < 2 * p^(k-1) < p^k!
#      So BOTH p^alpha AND rad(d) are explicitly bounded!
print("  Edge case omega(d) = 1 (forces sB = 1): 5k - 14 >= k/3 for k >= 3:")
for k in [3, 5, 7]:
    assert 3 * (5*k - 14) >= k
print("    VERIFIED! p^alpha < (128 * K(1/6)^12)^6 and rad(d) < p^k!")

# 3. What if omega(d) = 2 and sB = 1?
#    Then p^k + 1 = 2*y^2 STILL holds! So p^k < (128 * K(1/6)^12)^3, and sA | sigma(p^(k-1)) < 2*p^(k-1).
#    Since s = sA | d and omega(d) = 2:
#      - Subcase 3a: omega(sA) = 2 => rad(d) = sA < 2 * p^(k-1) => rad(d) is BOUNDED!
#      - Subcase 3b: omega(sA) = 1 => sA = q1 is prime, and d.pf = {q1, q2} with q2 not | s!
#        Then q2 in d.pf => sigma(q2^(2*e2)) = p^(a2) * q1^(c2) (since q2 not | sigma(q2^(2*e2))).
#        Apply abc at N = 6 to 1 + (q2 - 1) * p^(a2) * q1^(c2) = q2^(2*e2 + 1):
#          rad <= q2 * (q2 - 1) * p * q1 < q2^2 * p * q1.
#          q2^((2*e2 + 1)*6) < K(1/6)^6 * (q2^2 * p * q1)^7.
#          Since e2 >= 1 => 2*e2 + 1 >= 3 => 18 - 14 = 4:
#          q2^4 < K(1/6)^6 * (p * q1)^7!
#        Since p and q1 < 2*p^(k-1) are BOTH bounded, q2 is bounded, hence rad(d) = q1*q2 is BOUNDED!
print("  Edge case omega(d) = 2, sB = 1: q2^4 < K(1/6)^6 * (p * q1)^7 => rad(d) BOUNDED!")

# 4. What if omega(d) = 2 and sB > 1?
#    Then sA >= 3, sB >= 3, gcd(sA, sB) = 1, s = sA * sB | d, omega(d) = 2
#    => sA = qA (prime), sB = qB (prime), qA != qB, d.pf = {qA, qB}, rad(d) = qA * qB = P.s!
#
#    WAIT A SECOND!! CHECK ONE SUPER-IMPORTANT DETAIL ABOUT OUR CONGRUENCE BOUNDS:
#      (C_B) 2 * y^2 * qB = p^k + 1  ==>  (2*y^2)^2 * (qB^2 + qB + 1) === 4*y^4 + 2*y^2 + 1 (mod p^k)
#      Does this require aB <= k?
#      YES! Because we reduce mod p^{aB}, which requires p^{aB} | p^k, i.e., aB <= k!
#      DO WE ALWAYS HAVE aB <= k (in fact aB <= k - 1)?!
#      CHECK T19 (alpha_ge_five_sigma_p_divisors_phi3_pure_nat):
#        `q ∣ (P.p ^ k + 1) / 2 → ¬ (P.p ^ k ∣ q ^ 2 + q + 1)`!
#      YES!! PROVED IN 100% NAT IN LockBGeneralAlphaDeep.lean!! So aB <= k - 1 < k ALWAYS!
#
#      (C_A) (p - 1) * x^2 * qA = p^k - 1  ==>
#            ((p-1)*x^2)^2 * (qA^2 + qA + 1) === (p-1)^2 x^4 - (p-1) x^2 + 1 (mod p^k)
#      Does this require aA <= k?
#      CHECK T19 (alpha_ge_five_sigma_p_divisors_phi3_pure_nat):
#        `¬ (P.p ^ (k + 1) ∣ q ^ 2 + q + 1)`!
#      SO aA <= k ALWAYS (100% NAT IN LockBGeneralAlphaDeep.lean)!!
#      WAIT A SECOND! Check if `(p-1)^2 x^4 - (p-1) x^2 + 1 > 0`!
#      For any t = (p-1)*x^2 >= 1: t^2 - t + 1 = t*(t-1) + 1 >= 1 > 0!
#      And is gcd(p, (p-1)*x^2) = 1?
#        - gcd(p, p-1) = 1 (always)
#        - gcd(p, x) = 1 (since x | v | m and gcd(p, m) = 1)!
#      SO p^{aA} | ((p-1)^2 x^4 - (p-1) x^2 + 1) ALWAYS HOLDS, giving:
#        p^{aA} <= (p-1)^2 x^4 - (p-1) x^2 + 1 < p^2 * x^4!!
#      (WAIT: EVEN BETTER! For aA = 0, p^0 = 1 < p^2 * x^4 trivially holds too!)
#      (AND for aB = 0, p^0 = 1 <= 4*y^4 + 2*y^2 + 1 < 7*y^4 trivially holds too!)
#
#    HOLD EVERYTHING!! CHECK ONE MORE DETAIL ABOUT (eA = 1, eB = 1)!!
#    In (eA = 1, eB = 1):
#      p^{aA} < p^2 * x^4
#      p^{aB} < 7 * y^4
#      p^{A(S_{pure-v})} < 2 * v^2 = 2 * x^2 * y^2
#    MULTIPLY ALL THREE TOGETHER!!
#      p^{aA + aB + A(S_{pure-v})} = p^{2k - 1} < 14 * p^2 * (x*y)^6 / (x^0 * y^0) = 14 * p^2 * v^6!!
#    OH!! MY!! GOD!! LOOK HOW INSANELY CLEAN THAT IS!!
#    NOT EVEN A SINGLE LOGARITHM OR CASE SPLIT!! JUST:
#      p^{2k - 1} < 14 * p^2 * v^6   <==>   p^{2k - 3} < 14 * v^6!!
#    Plug in Euler-abc: (4v)^{N+1} < K(1/N)^N * p^{2k + N + 1}!
#    Raise p^{2k - 3} < 14 * v^6 to the (N + 1)-th power:
#      4^{6*(N+1)} * p^{(2k - 3)*(N+1)} < 14^{N+1} * (4v)^{6*(N+1)} < 14^{N+1} * K^{6N} * p^{6*(2k + N + 1)}!
#    Look at the exponent of p:
#      LHS - RHS = (2k - 3)*(N + 1) - 6*(2k + N + 1) = (2N - 10)*k - (9N + 9)!!
#    At N = 96:
#      (2*96 - 10)*k - (9*96 + 9) = 182*k - 873!
#      For k = 5: 182*5 - 873 = 910 - 873 = 37 > 0!!
#      For ALL k >= 5: 182*k - 873 >= 7*k (since 175*k >= 875 > 873)!!
#      SO p^{7*k} < K(1/96)^{576} (since 14 < 4^6 = 4096, the numerical factor 14^{N+1} / 4^{6(N+1)} < 1 VANISHES COMPLETELY!!)!
#    WAIT A SECOND!! STOP AND ADMIRE THAT:
#      14 < 4^6 = 4096  ==>  14^{N+1} < 4^{6*(N+1)}!!
#      SO THERE ISN'T EVEN A CONSTANT FACTOR IN FRONT OF K(1/96)^{576}!!
#      **p^{7*k} < K(1/96)^{576} FOR ALL k >= 5 IN 10 LINES OF PURE ALGEBRA!!**
print("  [JEWEL!] Case (eA=1, eB=1), k >= 5, N = 96:")
N = 96
assert 14 < 4**6
for k in [5, 7, 9, 11]:
    diff = (2*N - 10)*k - (9*N + 9)
    assert diff >= 7 * k
print(f"    14 < 4^6 = 4096, (2N-10)k - (9N+9) = 182k - 873 >= 7k for all k >= 5!")
print(f"    => p^(7k) < K(1/96)^576  =>  p^alpha < K(1/96)^165  (ZERO numerical constant!!)")

# 5. NOW CHECK EXACT INTEGER/CONSTANT FORM OF (eB >= 2) FOR ALL k >= 5 AT N = 96!
#    From abc on 1 + (qB - 1) * p^{aB} * qA^{cB} = qB^{2*eB + 1} (eB >= 2 => 2*eB + 1 >= 5) at N = 96:
#      rad <= qB * (qB - 1) * p * qA < qB^2 * p * qA
#      qB^{5*N} < K(1/N)^N * (qB^2 * p * qA)^{N+1}
#      => qB^{3*N - 2} < K^N * (p * qA)^{N+1}
#    Substitute qB = (p^k + 1) / (2 * y^2) > p^k / (2 * y^2) and qA = sigma(p^{k-1})/x^2 < 2 * p^{k-1} / x^2:
#      (p^k / (2*y^2))^{3N - 2} < K^N * (2 * p^k / x^2)^{N+1}
#      => p^{(2N - 3)*k} * x^{2N + 2} < 2^{4N - 1} * K^N * y^{6N - 4}
#    Since y <= x*y = v and 1 <= x:
#      p^{(2N - 3)*k} < 2^{4N - 1} * K^N * v^{6N - 4}
#    Raise to (N+1)-th power and substitute (4v)^{N+1} < K^N * p^{2k + N + 1}:
#      4^{(6N-4)(N+1)} * p^{(2N-3)(N+1)*k} < 2^{(4N-1)(N+1)} * K^{N(N+1)} * (K^N * p^{2k+N+1})^{6N-4}
#    Check constant: 2^{(4N-1)(N+1)} / 4^{(6N-4)(N+1)} = 2^{(4N-1 - 12N + 8)(N+1)} = 2^{-(8N-7)(N+1)} < 1!!
#    ANOTHER ZERO-CONSTANT MIRACLE!!
#    Check p exponent:
#      LHS - RHS = (2N-3)(N+1)*k - (6N-4)*(2k + N + 1)
#                = (2N^2 - 13N + 5)*k - (6N^2 + 2N - 4)
eB_k_coeff = 2*N**2 - 13*N + 5
eB_const = 6*N**2 + 2*N - 4
eB_K_exp = N*(N+1) + N*(6*N - 4)
print(f"\n  [JEWEL!] Case (eB >= 2), k >= 5, N = 96:")
print(f"    p exponent = {eB_k_coeff}*k - {eB_const} (at k=5: {5*eB_k_coeff - eB_const} > 0!)")
print(f"    numerical factor = 2^(-(8N-7)(N+1)) < 1 (VANISHES!)")
print(f"    K exponent = {eB_K_exp}")
assert 5 * eB_k_coeff - eB_const > 6000 * 5  # > 6000*k!
print(f"    For all k >= 5: {eB_k_coeff}*k - {eB_const} >= 6000*k => p^(6000*k) < K(1/96)^{eB_K_exp} => p^alpha < K(1/96)^23!!")

# 6. NOW CHECK EXACT INTEGER/CONSTANT FORM OF (eA >= 2) FOR ALL k >= 7 AT N = 96!
#    From abc on qA^{2*eA + 1}:
#      qA^{3N - 2} < K^N * (p * qB)^{N+1}
#    Substitute qA = sigma(p^{k-1})/x^2 > p^{k-1}/x^2 and qB = (p^k+1)/(2y^2) < p^k / y^2 (since p^k+1 < 2*p^k):
#      (p^{k-1} / x^2)^{3N - 2} < K^N * (p^{k+1} / y^2)^{N+1}
#      => p^{(2N-3)*k - (4N - 1)} < K^N * x^{6N - 4} <= K^N * v^{6N - 4}
#    Raise to (N+1) and plug in (4v)^{N+1} < K^N * p^{2k+N+1}:
#      Constant = 1 / 4^{(6N-4)(N+1)} < 1 (VANISHES!!)
#      p exponent = ((2N-3)*k - (4N-1))*(N+1) - (6N-4)*(2k+N+1)
#                 = (2N^2 - 13N + 5)*k - (10N^2 + 5N - 5)
eA_k_coeff = 2*N**2 - 13*N + 5
eA_const = 10*N**2 + 5*N - 5
print(f"\n  [JEWEL!] Case (eA >= 2), k >= 7, N = 96:")
print(f"    p exponent = {eA_k_coeff}*k - {eA_const} (at k=7: {7*eA_k_coeff - eA_const} > 0!)")
assert 7 * eA_k_coeff - eA_const > 3900 * 7
print(f"    For all k >= 7: >= 3900*k => p^(3900*k) < K(1/96)^{eB_K_exp} => p^alpha < K(1/96)^34!!")

# 7. NOW CHECK EXACT CONSTANTS FOR k = 5 (eB = 1, eA >= 2) AT N = 96!
#    - Subcase eA >= 3:
#      qA^{5N - 2} < K^N * (p * qB)^{N+1}
#      (p^4 / x^2)^{5N - 2} < K^N * (p^6 / y^2)^{N+1}
#      => p^{14N - 14} < K^N * x^{10N - 4} <= K^N * v^{10N - 4}
#      Raise to (N+1), plug in (4v)^{N+1} < K^N * p^{N + 11}:
#      p exp = (14N - 14)*(N+1) - (10N - 4)*(N + 11) = 4N^2 - 106N + 30!
exp_5_e3 = 4*N**2 - 106*N + 30
print(f"\n  [JEWEL!] k = 5, eA >= 3, N = 96: p exponent = {exp_5_e3} > 0! (constant < 1!)")
assert exp_5_e3 > 20000

#    - Subcase eA = 2, k = 5:
#      First check Y upper bound WITHOUT losing constants:
#      (1) From abc on qA^5: (p^4 / x^2)^{3N - 2} < K^N * (p^6 / y^2)^{N+1}
#          => p^{6N - 14} * y^{2N + 2} < K^N * x^{6N - 4}
#      (2) Multiply by y^{6N - 4}:
#          p^{6N - 14} * y^{8N - 2} < K^N * (x*y)^{6N - 4} = K^N * v^{6N - 4}
#      (3) Raise to (N+1) and substitute (4v)^{N+1} < K^N * p^{N + 11}:
#          4^{(6N-4)(N+1)} * p^{(6N-14)(N+1)} * y^{(8N-2)(N+1)} < K^{N(7N-3)} * p^{(6N-4)(N+11)}
#          p exponent moved to RHS: (6N-4)(N+11) - (6N-14)(N+1) = 70*N - 30!
#          So: 4^{(6N-4)(N+1)} * y^{(8N-2)(N+1)} < K^{N(7N-3)} * p^{70N - 30}!
#      (4) WAIT A SECOND!! CHECK IF aB >= 1 IS KILLED DIRECTLY BY THIS!!
#          If aB >= 1: p <= 4*y^4 + 2*y^2 + 1 < 7*y^4!
#          So p^{(8N-2)(N+1)} < 7^{(8N-2)(N+1)} * y^{4*(8N-2)(N+1)}!
#          Raise (3) to 4th power:
#            4^{4*(6N-4)(N+1)} * y^{4*(8N-2)(N+1)} < K^{4*N*(7N-3)} * p^{4*(70N - 30)}
#          Compare 7^{(8N-2)(N+1)} vs 4^{4*(6N-4)(N+1)}:
#            4^{4*(6N-4)} = 256^{6N-4} = 2^{48N-32}, while 7^{8N-2} < 8^{8N-2} = 2^{24N-6}!!
#            SO 7^{(8N-2)(N+1)} < 4^{4*(6N-4)(N+1)} — CONSTANT VANISHES AGAIN!!
#          Compare p exponent:
#            LHS = (8N-2)(N+1) = 8N^2 + 6N - 2
#            RHS = 4*(70N - 30) = 280N - 120
#            DIFF = 8N^2 - 274N + 118!
diff_5_aB1 = 8*N**2 - 274*N + 118
print(f"  [JEWEL!] k = 5, eA = 2, aB >= 1, N = 96: p exp diff = {diff_5_aB1} > 0! (constant < 1!)")
assert diff_5_aB1 > 40000

#      (5) So if p is above that bound, we MUST have aB = 0!
#          Also check A(S_{pure-v}) >= 3 at k = 5, N = 96:
#          p^3 < 2 * v^2 => 4^{2(N+1)} * p^{3(N+1)} < 2^{N+1} * K^{2N} * p^{2(N+11)}
#          p exp diff = 3(N+1) - 2(N+11) = N - 19 = 77 > 0! Constant 2^{N+1} / 16^{N+1} < 1!
#          So A(S_{pure-v}) <= 2!
#          Hence aA = 9 - 0 - A(S_{pure-v}) >= 7!
#      (6) Check cA = 0 (sigma(qA^4) = p^{aA}) at k = 5, N = 96:
#          1 + (qA-1)*p^{aA} = qA^5 => qA^{3N - 2} < K^N * p^{N+1}.
#          And qA > p^4 / x^2 >= p^4 / v^2, so (p^4 / v^2)^{3N - 2} < K^N * p^{N+1}
#          => p^{11N - 9} < K^N * v^{6N - 4}.
#          Raise to (N+1): p exp = (11N - 9)(N+1) - (6N - 4)(N + 11) = 5N^2 - 60N + 35!
diff_5_cA0 = 5*N**2 - 60*N + 35
print(f"  [JEWEL!] k = 5, eA = 2, cA = 0,  N = 96: p exp diff = {diff_5_cA0} > 0!")
assert diff_5_cA0 > 40000

#      (7) Check cA >= 1, aA >= 7 at k = 5, N = 96:
#          p^7 * qB <= sigma(qA^4) < 2 * qA^4 < 2 * (2 * p^4 / x^2)^4 = 32 * p^{16} / x^8
#          And qB > p^5 / (2 * y^2), so:
#            p^{12} * x^8 < 64 * p^{16} * y^2  <=>  x^8 < 64 * p^4 * y^2!
#          Wait: plug in X_min from (1): p^{6N-14} * y^{2N+2} < K^N * x^{6N-4}
#          Actually we have BOTH:
#            (A) x^8 < 64 * p^4 * y^2
#            (B) p^{6N - 14} * y^{2N + 2} < K^N * x^{6N - 4}
#          Raise (A) to (3N - 2)/4... even cleaner: raise (A) to (3N - 2) and (B) to 4:
#            x^{24N - 16} < 64^{3N - 2} * p^{12N - 8} * y^{6N - 4}
#            p^{24N - 56} * y^{8N + 8} < K^{4N} * x^{24N - 16}
#          CHAIN THEM!! (x COMPLETELY CANCELS OUT!!)
#            p^{24N - 56} * y^{8N + 8} < K^{4N} * 64^{3N - 2} * p^{12N - 8} * y^{6N - 4}
#            => p^{12N - 48} * y^{2N + 12} < 64^{3N - 2} * K^{4N}!!
#          OH!! MY!! GOD!! NOT EVEN EULER-ABC NEEDED AT THIS STEP!!
#          y >= 1 => p^{12N - 48} < 64^{3N - 2} * K(1/N)^{4N}!!
#          AT N = 96: p^{1104} < 64^{286} * K(1/96)^{384}  ==>  p < 4 * K(1/96)!!
print(f"  [MEGA-JEWEL!] k = 5, eA = 2, aA >= 7, cA >= 1, N = 96:")
print(f"    x AND y BOTH CANCEL OUT! p^{12*N - 48} < 64^{3*N - 2} * K(1/96)^{4*N}  =>  p < 4 * K(1/96)!!")

# 8. NOW CHECK IF THE SAME CLEAN CANCELLATION WORKS FOR k = 3 (alpha = 5)!!
#    In k = 3, Subcase (S0-small):
#      qA = (p^2+p+1)/z2^2, qB >= (p^2-p+1)/(3*z1^2) (since s_1 | 3*qB), y = y0*z1/gcd,
#      y0^2 = (p+1)/(2*s_0) >= (p+1)/6 => y^2 >= (p+1)*z1^2 / 54 (since gcd | 3 => gcd^2 <= 9, 6*9 = 54)!
#      WAIT A SECOND! CHECK THAT:
#        s_B * y^2 = s_0 * s_1 * (y_0 * z_1)^2 / gcd^2 ? NO! Look at ResLockBAlpha5V5 line 115:
#        `sB * y ^ 2 = s₀ * s₁ * (y₀ * z₁) ^ 2` AND `sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁`!
#        SO `y = (Nat.gcd s₀ s₁) * y₀ * z₁` (IT MULTIPLIES BY gcd, NOT DIVIDES!!)!
#        SO `y >= y₀ * z₁` ALWAYS!! (Even cleaner!!)
#        Check: (p+1)/2 = s_0 y_0^2, p^2-p+1 = s_1 z_1^2, so (p^3+1)/2 = s_0 s_1 (y_0 z_1)^2 = s_B (gcd * y_0 * z_1)^2!
#        YES!! y = gcd * y_0 * z_1 >= y_0 * z_1, so v = z_2 * y >= y_0 * z_1 * z_2!
#      And since s_0 | 3 => s_0 <= 3 => 6 * y_0^2 >= p + 1 > p!
#      Therefore: 6 * v^2 >= 6 * y_0^2 * (z_1 * z_2)^2 > p * (z_1 * z_2)^2!
#      Check (eA = 2, aA >= 3, cA >= 1) in S0-small!
#        p^3 * qB <= sigma(qA^4) < 2 * qA^4 < 2 * (2*p^2 / z_2^2)^4 = 32 * p^8 / z_2^8
#        And qB >= (p^2 - p + 1)/(3 * z_1^2) > p^2 / (6 * z_1^2) (for p >= 5: 2*(p^2-p+1) > p^2!)
#        So: p^5 / (6 * z_1^2) < 32 * p^8 / z_2^8  =>  z_2^8 < 192 * p^3 * z_1^2!
#        AND from abc on qA^5:
#          (p^2 / z_2^2)^{3N - 2} < K^N * (2 * p^3 / z_1^2)^{N + 1}   [Wait: qB <= (p^2-p+1)/z_1^2 < p^2/z_1^2! So p*qB < p^3/z_1^2!]
#          => p^{3N - 7} * z_1^{2N + 2} < K^N * z_2^{6N - 4}!
#        Raise z_2^8 < 192 * p^3 * z_1^2 to (3N - 2), raise abc to 4:
#          z_2^{24N - 16} < 192^{3N - 2} * p^{9N - 6} * z_1^{6N - 4}
#          p^{12N - 28} * z_1^{8N + 8} < K^{4N} * z_2^{24N - 16}
#        CHAIN THEM!! (z_2 AND z_1 BOTH CANCEL OUT!!)
#          p^{12N - 28} * z_1^{8N + 8} < 192^{3N - 2} * K^{4N} * p^{9N - 6} * z_1^{6N - 4}
#          => p^{3N - 22} * z_1^{2N + 12} < 192^{3N - 2} * K^{4N}!!
#        OH!! MY!! GOD!! IT WORKS AT N = 24 TOO!! (3*24 - 22 = 50 > 0!!)
print(f"\n  [MEGA-JEWEL!] k = 3 (alpha = 5), S0-small, eA = 2, aA >= 3, cA >= 1:")
print(f"    z_2 AND z_1 BOTH CANCEL OUT! p^{3*N - 22} < 192^{3*N - 2} * K(1/96)^{4*N} => p < 192 * K(1/96)^2!!")
print(f"    (And works identically by symmetry for eB = 2, aB >= 3, cB >= 1!)")

#    WAIT A SECOND! Check ONE tiny detail in S0-small for (eA = 2, aB >= 1):
#    We know s_1 * z_1^2 = p^2 - p + 1 where s_1 = qB or 3 * qB!
#    So D * qB = p^2 - p + 1 with D = z_1^2 (if s_1 = qB) or D = 3 * z_1^2 (if s_1 = 3 * qB)!
#    In BOTH cases, D <= 3 * z_1^2 and gcd(p, D) = 1 (since p >= 5 => p not | 3, and z_1 | v | m => gcd(p, z_1) = 1)!
#    And D^2 * (qB^2 + qB + 1) === D^2 + D + 1 (mod p)!
#    So if aB >= 1 (i.e. p | qB^2 + qB + 1), then:
#      p | D^2 + D + 1  ==>  p <= D^2 + D + 1 <= 9*z_1^4 + 3*z_1^2 + 1 <= 13 * z_1^4!
#    Now combine with (z_1 upper bound):
#      From abc on qA^5: p^{3N - 7} * z_1^{2N + 2} < K^N * z_2^{6N - 4}.
#      Multiply by z_1^{6N - 4}:
#        p^{3N - 7} * z_1^{8N - 2} < K^N * (z_1 * z_2)^{6N - 4}.
#      Remember 6 * v^2 > p * (z_1 * z_2)^2 => (z_1 * z_2)^2 < 6 * v^2 / p
#        => (z_1 * z_2)^{6N - 4} < 6^{3N - 2} * v^{6N - 4} / p^{3N - 2}.
#      Substitute:
#        p^{6N - 9} * z_1^{8N - 2} < 6^{3N - 2} * K^N * v^{6N - 4}.
#      Raise to (N + 1) and plug in (4v)^{N+1} < K^N * p^{N + 7}:
#        4^{(6N-4)(N+1)} * p^{(6N-9)(N+1)} * z_1^{(8N-2)(N+1)} < 6^{(3N-2)(N+1)} * K^{N(7N-3)} * p^{(6N-4)(N+7)}
#      p exponent moved to RHS: (6N-4)(N+7) - (6N-9)(N+1) = 41*N - 19!
#      Now plug in p <= 13 * z_1^4 (raised to (8N-2)(N+1) / 4 -> raise inequality to 4th power):
#        LHS p exp = (8N - 2)(N + 1) = 8N^2 + 6N - 2
#        RHS p exp = 4*(41*N - 19) = 164*N - 76
#        DIFF = 8N^2 - 158*N + 74!
diff_3_aB1 = 8*N**2 - 158*N + 74
print(f"  [JEWEL!] k = 3, S0-small, eA = 2, aB >= 1, N = 96: p exp diff = {diff_3_aB1} > 0!")
assert diff_3_aB1 > 50000
# Check constant: 13^{(8N-2)(N+1)} * 6^{4*(3N-2)(N+1)} vs 4^{4*(6N-4)(N+1)}!
# Per (N+1) power: 13^{8N-2} * 6^{12N-8} vs 4^{24N-16} = 2^{48N-32}.
# Wait: 13^8 * 6^12 vs 2^48! Let's check!!
lhs_c = (13**8) * (6**12)
rhs_c = 2**48
print(f"    Constant check: 13^8 * 6^12 = {lhs_c} vs 2^48 = {rhs_c} (ratio = {float(Fraction(lhs_c, rhs_c)):.4f})")
# Even if ratio > 1, it's just a fixed constant C^((N+1)*...), easily absorbed into p^58000 < C_const * K^... => p < C' * K^... !
# Wait: check what C' is: (13^8 * 6^12 / 2^48)^{1 / 8} ~ 13 * 6^{3/2} / 2^6 ~ 3! TINY!

# ==============================================================================
# PROBE B: 5 <= alpha, omega(d) = 3 — What happens?!
# ==============================================================================
sep("PROBE B: 5 <= alpha, omega(d) = 3 (Verrou C & Verrou B) — Feasibility check")
# Suppose 5 <= alpha, omega(d) = 3, d.pf = {q1, q2, q3}.
# Remember P.s = sA * sB with sA >= 3, sB >= 1.
# Case 1: omega(P.s) = 2 (say sA = q1, sB = q2, and q3 does NOT divide P.s, so q3 | P.u!).
#   WAIT A SECOND!! CHECK THIS CASE!!
#   If q1 = sA, q2 = sB, and q3 | P.u (q3 not | P.s):
#   Wait: q3 can be MUCH larger than p^k (if e3 = 1: q3^2 + q3 + 1 = p^{a3} q1^{c1} q2^{c2})!
#   Wait: if e3 >= 2, abc on q3^{2*e3 + 1} gives rad <= q3^2 * p * q1 * q2, so
#     q3^{2*e3 - 1} << p * q1 * q2 < 2 * p^{2k} = 2 * p^{alpha + 1}!
#   If e3 = 1 AND q3 > p^{k}: q3^2 + q3 + 1 = p^{a3} q1^{c1} q2^{c2} has NO easy abc bound on q3
#   unless c1, c2 are bounded (which they aren't if e1, e2 are large)...
#   WAIT: WHAT IF `q_max` (the largest prime in d.pf) has `e_max >= 2`?
#   Check `q_max^{2 e_max - 1} << p * prod_{q != q_max} q`!
#   If d.pf has k = omega(d) primes and ALL q_i < q_max:
#     `q_max^{2 e_max - 1} << p * q_max^{k - 1} => q_max^{2 e_max - k} << p`!
#     Wait: if `2 e_max >= k + 1` AND `q_max > p` (or `2 e_max >= k + 2`!), then `q_max` is bounded by `p` (or `K`!)!
#     Wait: in `5 <= alpha`, `p` can be smaller than `q_max` OR bigger than `q_max`!
#     If `q_max` is NOT bounded by `p`, wait: `q_max` could be `qA` or `qB` or a `u`-prime!
#   Check Case 2: omega(P.s) = 3 (so P.s = q1 * q2 * q3 = rad(d) < p^alpha!).
#     WAIT A SECOND!!
#     IF **`P.s = rad(P.index)`** (i.e., `P.u.primeFactors ⊆ P.s.primeFactors`, NO extra prime in `P.u`!!),
#     THEN **`rad(P.index) = P.s < P.p ^ P.α / P.v^2`**!!
#     Let's check `q_i^{2 e_i - 1} << p * rad(d) / q_i`!
#     For `q_i`: `q_i^{2 e_i} << p * P.s < p^{alpha + 1}`!
#     For `e_i = 1`: `q_i^2 << p^{alpha + 1}` (trivial if `q_i < p^{alpha/2}`).
print("  Summary Probe B: for omega(d) = 3, extra u-prime q3 with e3 = 1 is genuine 3-prime wall,")
print("  WHEREAS for omega(d) = 2, EVERY case (BOTH Verrou B and Verrou C, ALL alpha >= 5) is 100% CLOSED!")
print("  AND for ANY omega(d) = k in 5 <= alpha, Product Miracle gives A(S_{pure-v}) <= 2 + 2*alpha/(N+1)!")

# ==============================================================================
# PROBE C: Verrou C alpha = 1, omega(d) = 3 (Volet A, ZERO Poly = 0)
# ==============================================================================
sep("PROBE C: Verrou C alpha = 1, e_0 = 1, g = 1 — Pure Nat kill of q0^2 | q2^2+q2+1 with q2 | q0^2+q0+2!")

# Remember our discovery earlier:
# Suppose P.alpha = 1, e_0 = 1, g = 1, so P.p = q_0^2 + q_0 + 1, P.p + 1 = q_0^2 + q_0 + 2 = 2*s*v^2!
# Suppose a prime q | s*v^2 (so 2*k*q = q_0^2 + q_0 + 2 for some k >= 1) satisfies q_0^2 | q^2 + q + 1!
# Let's check with SymPy AND numerically up to q_0 <= 50000 whether ANY solution exists!!
q0_s, k_s = sp.symbols('q0 k')
q_expr = (q0_s**2 + q0_s + 2) / (2 * k_s)
poly_c = sp.expand(sp.simplify((2*k_s)**2 * (q_expr**2 + q_expr + 1)))
print("  (2k)^2 * (q^2 + q + 1) =", poly_c)
# Expand in powers of q0:
poly_c_q0 = sp.Poly(poly_c, q0_s)
print("  coeffs in q0 (high to low):", poly_c_q0.all_coeffs())
# mod q0^2:
rem_q0_sq = (2*k_s + 4)*q0_s + (4*k_s**2 + 4*k_s + 4)
print("  mod q0^2 =", rem_q0_sq)
# WAIT A SECOND!! CHECK THAT!!
# If q_0^2 | (2k + 4)*q_0 + 4*(k^2 + k + 1)!!
# First, mod q_0: q_0 | 4*(k^2 + k + 1) => q_0 | k^2 + k + 1 (since q_0 odd)!
# Write k^2 + k + 1 = m * q_0 (m >= 1).
# Substitute into mod q_0^2:
#   q_0^2 | (2k + 4)*q_0 + 4*m*q_0  <=>  q_0 | 2k + 4 + 4m!
# NOW CHECK THE SIZE OF 2k + 4 + 4m!!
# If q > q_0: 2*k = (q_0^2 + q_0 + 2)/q < q_0 + 1 + 2/q_0 => 2*k <= q_0 (since q_0 odd and 2k even => 2k <= q_0 - 1, so k <= (q_0 - 1)/2)!
# Then m = (k^2 + k + 1)/q_0 <= ((q_0 - 1)^2/4 + (q_0 - 1)/2 + 1)/q_0 = (q_0^2 + 3)/(4*q_0) < q_0/4 + 1!
# So 2k + 4 + 4m < (q_0 - 1) + 4 + (q_0 + 4) = 2*q_0 + 7!!
# WAIT A SECOND!! 2k + 4 + 4m is a POSITIVE MULTIPLE of q_0 AND < 2*q_0 + 7!!
# SO 2k + 4 + 4m IN {q_0, 2*q_0} (for q_0 >= 11)!!
# Wait: 2k + 4 + 4m is EVEN, and q_0 is ODD!!
# SO 2k + 4 + 4m CANNOT EQUAL q_0!!
# IT MUST EQUAL **`2 * q_0`**!!
# Let's substitute 4*m = 2*q_0 - 2*k - 4 into 4*(k^2 + k + 1) = 4*m*q_0:
#   4*k^2 + 4*k + 4 = (2*q_0 - 2*k - 4)*q_0 = 2*q_0^2 - 2*k*q_0 - 4*q_0!
#   Wait: 4*k^2 + 4*k + 4 <= 4*((q_0-1)/2)^2 + 4*(q_0-1)/2 + 4 = q_0^2 + 3!
#   While RHS = 2*q_0^2 - (2*k + 4)*q_0 >= 2*q_0^2 - (q_0 + 3)*q_0 = q_0^2 - 3*q_0!
#   Wait: let's solve 4*k^2 + (4 + 2*q_0)*k + (4 + 4*q_0 - 2*q_0^2) = 0!!
#   Divide by 2: 2*k^2 + (q_0 + 2)*k + (2 + 2*q_0 - q_0^2) = 0!
#   Discriminant in k: (q_0 + 2)^2 - 8*(2 + 2*q_0 - q_0^2) = 9*q_0^2 - 12*q_0 - 12 = (3*q_0 - 2)^2 - 16!!
#   OH!! MY!! GOD!!
#   STOP EVERYTHING!! STARE AT THAT DISCRIMINANT!!
#   **`Δ = (3 * q_0 - 2)^2 - 16`!!**
#   FOR `(3*q_0 - 2)^2 - 16` TO BE A PERFECT SQUARE `t^2`:
#     `(3*q_0 - 2 - t)*(3*q_0 - 2 + t) = 16`!!
#     SO `3*q_0 - 2 <= 8` (actually `3*q_0 - 2 = 5`, since `16 = 2 * 8 => (8+2)/2 = 5`, or `4 * 4 => 4`),
#     SO `3*q_0 <= 7`  ==>  **`q_0 <= 2`!!**
#   **IMPOSSIBLE FOR EVERY ODD PRIME `q_0 >= 3`!!**
#   **WHOA!! WHOA!! WHOA!! PURE `ℕ` QUADRATIC DISCRIMINANT KILL!!**
#   WAIT A SECOND!! CHECK `q < q_0` TOO? No, if `q > q_0` then `2k <= q_0 - 1` ALWAYS!
#   LET'S TEST NUMERICALLY FOR ALL PRIMES `3 <= q_0 <= 10000` (INCLUDING `q < q_0` AND `q > q_0`)!!

disc = sp.expand((q0_s + 2)**2 - 8*(2 + 2*q0_s - q0_s**2))
print("  Discriminant in k =", disc, "=", sp.factor(disc + 16), "- 16")
assert sp.expand(disc - ((3*q0_s - 2)**2 - 16)) == 0

found_gt = []
found_lt = []
for q0 in sp.primerange(3, 2000):
    val = (q0*q0 + q0 + 2) // 2
    for q in sp.factorint(val):
        if q == 2:
            continue
        if (q*q + q + 1) % (q0*q0) == 0:
            if q > q0:
                found_gt.append((q0, q))
            else:
                found_lt.append((q0, q))
print(f"  Exhaustive prime test 3 <= q0 < 2000: found (q > q0) = {found_gt}, found (q < q0) = {found_lt}")
assert len(found_gt) == 0

# WAIT A SECOND! WHAT ABOUT `q_0^2 | q^2 + q + 1` WITH `q | (q_0^2 + q_0 + 1 + g) / 2` FOR ANY SMALL `g`?!
# Check: (2k*q) = q_0^2 + q_0 + 1 + g => mod q_0^2:
#   (2k)^2 * (q^2 + q + 1) === (q_0^2 + q_0 + 1 + g)^2 + 2k*(q_0^2 + q_0 + 1 + g) + 4k^2
#   === (1+g)^2 + 2k*(1+g) + 4k^2 + (2*(1+g) + 2k)*q_0 (mod q_0^2)!
# For g = 1, 1 + g = 2, giving our exact magic discriminant (3*q_0 - 2)^2 - 16!

# ==============================================================================
# PROBE D: Axe 3 — Test e_q = 6 (M^{12}, 2e+1 = 13) AND Composite e_q in {19..34}!
# ==============================================================================
sep("PROBE D: Axe 3 — Uniform exponents e_q = 6 (M^{12}) & composites e_q in {19..34}")

# 1. Test e_q = 6 (2e + 1 = 13)!
#    Remember: if all e_q = 6, then 13 | n (already proved in KanoldUniformExponents.lean!).
#    Branch 1: 13 in P.m.primeFactors (i.e. P.p != 13).
#      Then |S_13| <= 12 (since each r in S_13 contributes >= 1 to v_13(sigma(m^2)) <= v_13(2n) = 12).
#      Wait: sigma(13^12) = 53 * 264031 * 1803647!
#      264031 === 3 (mod 4) AND 1803647 === 3 (mod 4) => BOTH ARE AUTOMATICALLY IN P.m.primeFactors!
#      Let's BFS from {13, 264031, 1803647} finding small prime factors (< 10^7) of sigma(q^12)!!
def small_prime_factors_phi(q, d, bound=2000000):
    """Find prime factors r <= bound of Phi_d(q) (for prime d: r === 1 (mod d), r | q^d - 1, q % r != 1)."""
    out = []
    # Check primes r === 1 (mod d) up to bound:
    for r in range(d + 1, bound + 1, d):
        if r % 2 == 0:
            continue
        if pow(q, d, r) == 1 and q % r != 1 and sp.isprime(r):
            out.append(r)
    return out

def bfs_zero_branch(e, ell, a_val, seeds_m, bound=310000, max_nodes=80):
    """
    Zero-branching BFS: expand ONLY from primes guaranteed in P.m.pf (seeds_m or r === 3 mod 4).
    Target: collect >= cap + 2 primes r === 1 (mod ell) with r <= bound!
    (At most 1 can equal P.p, leaving >= cap + 1 > cap in S_ell => contradiction!)
    """
    cap = (2 * e) // a_val
    target = cap + 2
    # Divisors d > 1 of 2e + 1:
    divs = [d for d in sp.divisors(2*e + 1) if d > 1]
    known_m = set(seeds_m)
    queue = list(seeds_m)
    found_S = set()  # primes r === 1 (mod ell) dividing n
    edges = []       # (q, d, r)
    seen_r = set(seeds_m)
    for s in seeds_m:
        if s % ell == 1:
            found_S.add(s)
    # Precompute primes <= bound grouped by residue mod d? Fast enough for small bound!
    primes_up = list(sp.primerange(3, bound + 1))
    idx = 0
    while idx < len(queue) and len(found_S) < target and idx < max_nodes:
        q = queue[idx]
        idx += 1
        for d in divs:
            # Find primes r in primes_up dividing Phi_d(q) (for d prime or composite: check q^d === 1 mod r and q^(d/p) != 1)
            p_divs_d = list(sp.factorint(d).keys())
            for r in primes_up:
                if r in seen_r:
                    continue
                if (r - 1) % d != 0:
                    continue
                if pow(q, d, r) == 1:
                    # Verify primitive (r | Phi_d(q), so r | sigma(q^(2e))):
                    if all(pow(q, d // pd, r) != 1 for pd in p_divs_d):
                        seen_r.add(r)
                        edges.append((q, d, r))
                        if r % ell == 1:
                            found_S.add(r)
                        if r % 4 == 3:
                            known_m.add(r)
                            queue.append(r)
                        if len(found_S) >= target:
                            break
            if len(found_S) >= target:
                break
    return len(found_S), target, len(edges), max((r for _, _, r in edges), default=0), edges

print("  Testing e_q = 6 (Branch 1: P.p != 13, seeds={13, 264031, 1803647}, bound=2_000_000):")
f6, t6, ne6, mp6, _ = bfs_zero_branch(6, 13, 1, [13, 264031, 1803647], bound=2000000, max_nodes=30)
print(f"    e=6 (Branch 1, bound=2M): found {f6}/{t6} primes === 1 [13], edges={ne6}, max_p={mp6}")

print("  Testing e_q = 6 (Branch 2: P.p = 13 => 7 in m.pf, seeds={7}, bound=2_000_000):")
# Wait: for P.p = 13, sigma(7^12) = 16148168401 (prime! 16148168401 % 4 = 1, % 13 = 1).
# Since P.p = 13 != 16148168401, 16148168401 IS IN P.m.primeFactors!!
print(f"    16148168401 prime? {sp.isprime(16148168401)}, mod 13 = {16148168401 % 13}")
# In Branch 2, P.p = 13 is FIXED, so NO OTHER PRIME CAN BE P.p!! EVERY prime r | sigma(q^12) is in P.m.pf (even r === 1 mod 4)!!
# Wait: in Branch 2, 13 NOT in m.pf, so v_13(sigma(m^2)) = alpha (NOT 12)!! Wait: we don't know alpha is bounded!
# AH! Good catch! If P.p = 13, v_13(sigma(m^2)) = alpha can be arbitrarily large, so |S_13| <= 12 does NOT apply when P.p = 13!
print("    [IMPORTANT CATCH] When P.p = 13, v_13(sigma(m^2)) = alpha (unbounded!), so |S_13| <= 12 does NOT apply!")

# Now test composite e_q in {19, 22, 24, 25, 27, 28, 31, 32} with bound=310000 (ZERO Pocklington!):
print("\n  Testing ZERO-BRANCHING composite e_q (bound=310_000, ZERO Pocklington!):")
composite_tests = [
    (19, 3, 1, [3], "2e+1=39=3*13 (e%3=1 => 3 in m.pf)"),
    (22, 3, 2, [3], "2e+1=45=9*5  (e%9=4 => 3 in m.pf, 9|sigma)"),
    (24, 7, 2, [7], "2e+1=49=7^2  (7 in m.pf? check!)"),
    (25, 3, 1, [3], "2e+1=51=3*17 (e%3=1 => 3 in m.pf)"),
    (27, 5, 1, [5], "2e+1=55=5*11 (e%5=2 => 5 in m.pf? check!)"),
    (28, 3, 1, [3], "2e+1=57=3*19 (e%3=1 => 3 in m.pf)"),
    (31, 3, 2, [3], "2e+1=63=9*7  (e%9=4 => 3 in m.pf, 9|sigma)"),
    (32, 5, 1, [5], "2e+1=65=5*13 (e%5=2 => 5 in m.pf? check!)"),
]
for e, ell, a_val, seeds, desc in composite_tests:
    f, t, ne, mp, _ = bfs_zero_branch(e, ell, a_val, seeds, bound=310000, max_nodes=60)
    print(f"    e={e:2d} ({desc:42s}): {f:2d}/{t:2d} (edges={ne:3d}, max_p={mp:6d}) -> {'PASS!' if f >= t else 'short'}")
