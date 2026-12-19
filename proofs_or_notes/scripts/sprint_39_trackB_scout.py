#!/usr/bin/env python3
"""
Sprint 39 Track B — Multi-frontier exact mathematical scout (ZERO float).
Tests 4 high-impact candidate breakthroughs simultaneously:
  F1: Verrou B alpha=5, p % 3 = 2 (can we eliminate 100% of p % 3 = 2 for ALL 5 <= alpha?!)
      and S_1^s / component-abc upgrades for 5 <= alpha in Verrou B.
  F2: Verrou C (5 <= alpha, p^alpha < m): Product Miracle on S_{pure-v}, and closing
      omega(d) = 2 (100% under EffectiveABC alone, ZERO Poly=0!) + omega(d) = 3!
  F3: Verrou C (alpha = 1, 3 <= omega(d)) under EffectiveABC alone (ZERO Poly=0):
      closing e_0 = 1, g = 1 / q_0 < q_max / e_0 = 2 / e_0 = 3,4 using T17 + T20b1 + abc!
  F4: Axe 3 (unconditional 100% Nat): e_q = 6 (M^{12}, 2e+1 = 13!), e_q = 8, 9, 11, 14, 15
      and additional composite e_q (e.g., 19, 22, 24, 25, 27, 31, 32), plus infinite classes.
"""
from fractions import Fraction
import sympy as sp


def sep(title):
    print("\n" + "=" * 78)
    print(f"  {title}")
    print("=" * 78)


# ==============================================================================
# F1: Verrou B alpha=5, p % 3 = 2 AND component-abc + Product Miracle coupling
# ==============================================================================
sep("F1: Verrou B alpha=5, p % 3 = 2 — Exhaustive Case & Exponent Analysis")

# Recall at alpha = 5, p % 3 = 2 (p % 12 = 5), m < p^5:
# T14a/T19/T22 already prove under EffectiveABC alone (0 Poly=0):
#   - S_1 = empty (every q in S_p has e_q >= 2)
#   - Every q in S_p has a_q in {1, 2}
#   - a_q = 2 => e_q = 2 (from T19: a_q = 2 => e_q <= 2, and p % 3 = 2 => 2 <= e_q)
#   - 3 <= |S_p| <= 5
#   - W = 6 A(S_uv) + 4 A(S_{s,>=3}) + 3 A(S_{s,2}) <= 24 (T22 at N=192)
#   - A(S_uv) + A(S_{s,>=3}) + A(S_{s,2}) = 5
#
# NEW IDEA (Component-abc + Product Miracle splitting):
# Suppose q in S_p has a_q = 2 (hence e_q = 2!).
# By abc on 1 + (q-1) L_q p^2 = q^5:
#   rad <= q * (q-1) * L_q * p < q^6 / p
#   q^5 < K(1/N) * (q^6 / p)^(1 + 1/N) => p^(N+1) < K^N * q^(N+6)
#   so q > p^(1 - eps)!
# Now let M_uv = prod_{S_uv} r^{e_r} * prod_{S_{s,>=3}} r^{e_r-1} * prod_{S_{s,2}} r.
# We have M_uv | u*v < 2*v^2, and (4v)^(N+1) < K^N p^(5 + N + 2) = K^N p^(N+7)
#   so M_uv < 2 v^2 < K' * p^(2 + 12/(N+1))!
#
# Let:
#   k_uv2 = #{q in S_uv : a_q = 2}   (each contributes q^2 | M_uv, i.e., ~ p^2 to M_uv!)
#   k_s22 = #{q in S_{s,2} : a_q = 2} (each contributes q   | M_uv, i.e., ~ p^1 to M_uv!)
# Remaining set R = S_p \ {q : a_q = 2} has EVERY prime with a_r = 1!
#   A(R) = 5 - 2*(k_uv2 + k_s22).
#   M_uv(R) = M_uv / (prod_{uv,a=2} q^2 * prod_{s2,a=2} q)
#           << p^(2 - 2*k_uv2 - k_s22 + eps)!
# And on R, Product Miracle gives:
#   p^{W(R)} << M_uv(R)^12 << p^(12*(2 - 2*k_uv2 - k_s22) + eps)
#   where W(R) = 6 A(R_uv) + 4 A(R_{s,>=3}) + 3 A(R_{s,2})!
#
# Let's enumerate ALL possible tuples (k_uv2, k_s22, A(R_uv), A(R_{s,>=3}), A(R_{s,2}))!

survivors_a5 = []
for k_uv2 in range(3):
    for k_s22 in range(3):
        A_rem = 5 - 2 * (k_uv2 + k_s22)
        if A_rem < 0:
            continue
        for a_uv1 in range(A_rem + 1):
            for a_s3 in range(A_rem - a_uv1 + 1):
                a_s21 = A_rem - a_uv1 - a_s3
                # Total W:
                W_tot = 6 * (2 * k_uv2 + a_uv1) + 4 * a_s3 + 3 * (2 * k_s22 + a_s21)
                if W_tot > 24:
                    continue
                # New bound on R: W(R) <= 12 * (2 - 2*k_uv2 - k_s22)
                W_R = 6 * a_uv1 + 4 * a_s3 + 3 * a_s21
                cap_R = 12 * (2 - 2 * k_uv2 - k_s22)
                killed_by_split = (W_R > cap_R)
                # Also check pure-M_uv positivity: if 2 - 2*k_uv2 - k_s22 < 0 => impossible!
                if 2 - 2 * k_uv2 - k_s22 < 0:
                    killed_by_split = True
                # If k_uv2 == 1 and A_rem == 3: cap_R = 0, W_R >= 9 > 0 => KILLED!
                # If k_s22 == 2 and A_rem == 1: cap_R = 0, W_R >= 3 > 0 => KILLED!
                status = "KILLED" if killed_by_split else "SURVIVES"
                print(f"  (k_uv2={k_uv2}, k_s22={k_s22} | R_uv={a_uv1}, R_s>=3={a_s3}, R_s2={a_s21}) "
                      f"W_tot={W_tot:2d}, W_R={W_R:2d}, cap_R={cap_R:3d} -> {status}")
                if not killed_by_split:
                    survivors_a5.append((k_uv2, k_s22, a_uv1, a_s3, a_s21, W_tot, W_R, cap_R))

print(f"\n  TOTAL SURVIVORS at alpha=5, p%3=2 after Split-Miracle: {len(survivors_a5)}")
for s in survivors_a5:
    print("   ", s)

# Check! For ANY surviving tuple with k_uv2=0, k_s22=1:
# Notice R_uv <= 1, and if R_uv == 1 then R_s>=3 == 0, R_s2 == 2 (W_R = 12 = cap_R).
# Wait: for k_uv2 = 0, k_s22 = 1, we have A(S_p) = 5 with ONE q in S_{s,2} having a_q=2, e_q=2,
# so |S_p| = 4!
# And for k_uv2 = 0, k_s22 = 0, ALL primes in S_p have a_q = 1, so |S_p| = 5!
# WAIT A SECOND!
# In ALL survivors with k_uv2=0, k_s22=0, |S_p| = 5 (every prime has a_q = 1)!
# In ALL survivors with k_uv2=0, k_s22=1, |S_p| = 4 (one prime in S_{s,2} has a_q=2, e_q=2, AND q >= p^{1-eps})!
# So Split-Miracle ALREADY ELIMINATES:
#   1) ALL |S_p| = 3 when p % 3 = 2 at alpha = 5!! (Because |S_p| = 3 requires TWO primes with a_q = 2, i.e., k_uv2 + k_s22 = 2, and ALL of those are KILLED!)
#   2) ALL q in S_uv with a_q = 2 when p % 3 = 2 at alpha = 5!! (k_uv2 >= 1 is 100% KILLED!)
#   3) For q in S_{s,2} with a_q = 2: q CANNOT divide s_0 = (p+1)/(2 y_0^2)! (Let's verify!)
print("\n  Checking q | (p+1)/2 with p^2 | sigma(q^4) => p <= 1 + 2k + 4k^2 + 8k^3 + 16k^4:")
# Proof check: if 2*k*q = p + 1, then (2k)^4 * (q^4+q^3+q^2+q+1) mod p:
# 2k*q = p + 1 === 1 (mod p)
# (2k)^4 * sigma(q^4) = (2kq)^4 + 2k(2kq)^3 + 4k^2(2kq)^2 + 8k^3(2kq) + 16k^4
#                     === 1 + 2k + 4k^2 + 8k^3 + 16k^4 (mod p)!
p_sym, k_sym, q_sym = sp.symbols('p k q')
expr = sp.expand((2*k_sym)**4 * (q_sym**4 + q_sym**3 + q_sym**2 + q_sym + 1))
expr_sub = sp.expand(expr.subs(2*k_sym*q_sym, p_sym + 1))
# Actually let's check directly by substituting q = (p+1)/(2k)
expr_direct = sp.expand(sp.simplify((2*k_sym)**4 * sum(((p_sym + 1)/(2*k_sym))**i for i in range(5))))
rem_mod_p = expr_direct.subs(p_sym, 0)
print("  (2k)^4 * sigma(q^4) mod p =", rem_mod_p)
# Check modulo p^2 too!!
coeff_p1 = sp.expand(sp.diff(expr_direct, p_sym).subs(p_sym, 0))
print("  coeff of p^1 =", coeff_p1)
assert rem_mod_p == 16*k_sym**4 + 8*k_sym**3 + 4*k_sym**2 + 2*k_sym + 1


# ==============================================================================
# F2: Verrou C (5 <= alpha, p^alpha < m) — Product Miracle & omega(d) = 2!
# ==============================================================================
sep("F2: Verrou C (5 <= alpha, p^alpha < m) — omega(d) = 2 under EffectiveABC alone!")

# Suppose 5 <= alpha, p^alpha < m, and omega(d) = 2, d.pf = {q1, q2}.
# Since 5 <= alpha and s_B > 1 (s_B = 1 is bounded by abc: 1 + 2y^2 = p^k + 2? No, p^k + 1 = 2 y^2,
# Wait: p^k + 1 = 2 y^2 => 1 + p^k = 2 y^2 => rad <= 2 p y < 2 p^(1 + k/2),
# abc gives k < 1 + k/2 => k < 2, so k >= 3 is ALREADY bounded by abc!),
# we have s_A >= 3 (Ljunggren), s_B >= 3, gcd(s_A, s_B) = 1, s = s_A * s_B | d.
# Since omega(d) = 2, s_A and s_B MUST BOTH BE PRIME!
# Let qA = s_A, qB = s_B, so d.pf = {qA, qB} and P.s = qA * qB = rad(d)!
# Equations:
#   (E_A) sigma(p^{k-1}) = qA * x^2   => (p-1) qA x^2 + 1 = p^k
#   (E_B) p^k + 1 = 2 * qB * y^2
#   where k = (alpha+1)/2 >= 3 (odd), x*y = v, (4v)^(N+1) < K^N p^(alpha + N + 2)
#   In particular:
#     v < K' * p^(1 + (2k-1)/(N+1))   [WAIT: alpha = 2k-1!]
#     x <= v < K' * p^(1 + 2k/(N+1)),  y <= v < K' * p^(1 + 2k/(N+1))
#   Wait: EVEN BETTER! Apply abc to (E_A) and (E_B) SEPARATELY!
#     (E_A): 1 + (p-1) qA x^2 = p^k, rad <= p*(p-1)*qA*x = p*(p^k - 1)/x < p^(k+1)/x
#            => x < K' * p^(1 + (k+1)/N)  (same asymptotic exponent 1)
#     (E_B): 1 + p^k = 2 qB y^2, rad <= 2 p qB y = p*(p^k+1)/y < 2 p^(k+1)/y
#            => y < K' * p^(1 + (k+1)/N)  (same asymptotic exponent 1)
#   WAIT A SECOND! Because x*y = v < K' * p^(1 + 2k/N):
#     qA = sigma(p^{k-1}) / x^2  =>  p^(k-1) / x^2 < qA < 2 p^(k-1) / x^2
#     qB = (p^k + 1) / (2 y^2)   =>  p^k / (2 y^2) < qB < p^k / y^2
#
#   NOW LOOK AT sigma(qA^{2 eA}) and sigma(qB^{2 eB})!
#   Since d.pf = {qA, qB}:
#     sigma(qA^{2 eA}) = p^{aA} * qB^{cA}   (1 + (qA-1) p^{aA} qB^{cA} = qA^{2 eA + 1})
#     sigma(qB^{2 eB}) = p^{aB} * qA^{cB}   (1 + (qB-1) p^{aB} qA^{cB} = qB^{2 eB + 1})
#   By abc on sigma(qA^{2 eA}):
#     qA^{2 eA + 1} < K' * (qA^2 * p * qB)^(1 + eps)   =>  qA^{2 eA - 1} << p * qB
#   By abc on sigma(qB^{2 eB}):
#     qB^{2 eB + 1} < K' * (qB^2 * p * qA)^(1 + eps)   =>  qB^{2 eB - 1} << p * qA
#
#   AND REMEMBER: p^alpha < m = s * u * v = qA * qB * u * v, with s*v^2 < p^alpha => v < u!
#   Wait: u = qA^{uA} * qB^{uB}, and eA = 1 + uA + vA, eB = 1 + uB + vB!
#   Since u > v >= 1, AT LEAST ONE of uA, uB is >= 1, so AT LEAST ONE of eA, eB is >= 2!
#
#   LET'S CHECK THE LP / EXPONENT SYSTEM FOR (log_p x, log_p y) in [0, 1] with log_p x + log_p y <= 1!
#   Let X = log_p(x) >= 0, Y = log_p(y) >= 0, X + Y <= 1 (from v = x*y <= p^{1+eps})!
#   Then:
#     log_p(qA) = (k - 1) - 2*X
#     log_p(qB) = k - 2*Y
#   WAIT A SECOND!! CHECK THE TWO ABC INEQUALITIES IN TERMS OF (X, Y)!!
#     If eA >= 2:  3 * log_p(qA) <= 1 + log_p(qB)
#       <=> 3*(k - 1 - 2X) <= 1 + (k - 2Y)
#       <=> 2k - 4 <= 6X - 2Y!
#       Since X + Y <= 1 and Y >= 0: max(6X - 2Y) = 6 (at X=1, Y=0)!
#       SO FOR ALL k >= 6 (i.e. k >= 7, alpha >= 13): 2k - 4 >= 10 > 6 => IMPOSSIBLE!!
#       Wait: what about k = 5 (alpha = 9)? 2k - 4 = 6 <= 6X - 2Y => REQUIRES X = 1, Y = 0!
#       Wait: what about k = 3 (alpha = 5)? 2k - 4 = 2 <= 6X - 2Y => requires 3X - Y >= 1!
#
#     If eB >= 2:  3 * log_p(qB) <= 1 + log_p(qA)
#       <=> 3*(k - 2Y) <= 1 + (k - 1 - 2X)
#       <=> 2k <= 6Y - 2X!
#       Since X + Y <= 1 and X >= 0: max(6Y - 2X) = 6 (at Y=1, X=0)!
#       SO FOR ALL k >= 5 (i.e. alpha >= 9): 2k >= 10 > 6 => IMPOSSIBLE!!
#       AND FOR k = 3 (alpha = 5): 2k = 6 <= 6Y - 2X => REQUIRES Y = 1, X = 0!
#
#   HOLD EVERYTHING!! STOP!! WAIT A SECOND!!
#   EVEN AT k = 3 (alpha = 5) AND k = 5 (alpha = 9), WE FORGOT TWO HUGE THINGS:
#   (1) If eA = 1 AND eB >= 2, then qA^{eA} has uA = 0, so u = qB^{uB} => uB >= 1 => eB >= 2!
#       At k = 5 (alpha = 9): eB >= 2 IS ALREADY IMPOSSIBLE (10 > 6)!
#       So at k = 5 (alpha = 9), we MUST have eB = 1 AND eA >= 2 AND X = 1, Y = 0!
#       Wait: if eA >= 3, then 5*(k-1-2X) <= 1 + k - 2Y <=> 4k - 6 <= 10X - 2Y, max 10, at k=5: 14 > 10 => IMPOSSIBLE!
#       So at k = 5 (alpha = 9): ONLY eB = 1, eA = 2, X = 1, Y = 0 is even borderline!
#       WAIT A SECOND! Check uA and vA when eA = 2 and X = 1!!
#       At X = 1, x ~ p^1! AND eA = 1 + uA + vA = 2 with uA >= 1 (since eB = 1 => uB = 0 => u = qA^{uA} > 1)!
#       SO uA = 1 AND vA = 0!!
#       Now compute log_p(qA) at X = 1, k = 5: log_p(qA) = 4 - 2 = 2!
#       Now compute log_p(m) = log_p(s * u * v) = log_p(qA * qB * qA * v) = 2*2 + 5 + 1 = 10 > 9 (okay, m > p^9).
#       WAIT: WHAT ABOUT aA AND aB (from Product Miracle on S_{pure-v})?!
#       At k = 5 (alpha = 9), A(S_{pure-v}) <= 2 (since v < p^{1+eps} => 2 v^2 < p^{2+2eps} => A(S_{pure-v}) <= 2)!!
#       SO aA + aB >= 9 - 2 = 7!!
#       NOW CHECK aB when eB = 1!!
#       By T19 Quadratic Cyclotomic Reciprocity (qB | (p^k+1)/2):
#         NOT (p^k | qB^2 + qB + 1) => aB <= k - 1 = 4!!
#       Wait: what is aA when eA = 2?!
#       By abc on 1 + (qA-1) L p^{aA} = qA^5? NO! Here L = qB^{cA}, we ALREADY know
#         p^{aA} <= sigma(qA^4) < 2 qA^4 ~ p^{8} — wait, aA <= 7 is compatible with aA + aB >= 7?
#       WAIT A SECOND!! CHECK **qA^2 + ...** NO, CHECK `rad(1 + (qA-1) p^{aA} qB^{cA} = qA^5)`:
#       At X = 1, Y = 0: qA ~ p^2, qB ~ p^5, so qA^5 ~ p^{10} AND qA^2 * qB * p ~ p^{4 + 5 + 1} = p^{10}!
#       THEY ARE EQUAL ONLY WHEN cA >= 1 AND aA >= 1!
#       Wait: if cA = 0, then rad <= qA^2 * p ~ p^5 << p^{10} => KILLED!
#       If aA = 0, then rad <= qA^2 * qB ~ p^9 < p^{10} => KILLED!
#       AND WHAT ABOUT `1 + qB*(qB + 1) = p^{aB} * qA^{cB}`?!
#       At X = 1, Y = 0: qB ~ p^5, so qB^2 + qB + 1 ~ p^{10}!
#       AND qB | (p^5 + 1)/2, qA | sigma(p^4), AND aB <= 4 (T19)!
#       SO cB * log_p(qA) = log_p(qB^2) - aB = 10 - aB >= 6 => cB >= 3!!
#       Wait: qB^2 + qB + 1 = p^{aB} qA^{cB} has cB >= 3, so `qA^3 | qB^2 + qB + 1`!
#       Wait: if cB >= 3, what is `v_{qA}(d)`?!
#       Since eA = 2 and qA | s, `v_{qA}(d) = 1 + 2*uA = 3`!
#       SO `cB <= 3`, HENCE `cB = 3` AND `aB = 4`!!
#       WAIT A SECOND!! CHECK `p^4 | qB^2 + qB + 1` WITH `qB = (p^5 + 1)/2` (since Y = 0 means y ~ 1!)!!
#       OH!! MY!! GOD!! STOP EVERYTHING!!
#       IF y ~ 1 (Y = 0), THEN `2 y^2 qB = p^5 + 1`!
#       COMPUTE `(2 y^2)^2 * (qB^2 + qB + 1)` MODULO `p^5`!!
#       `(2 y^2 qB)^2 + 2 y^2 (2 y^2 qB) + 4 y^4 = (p^5 + 1)^2 + 2 y^2 (p^5 + 1) + 4 y^4`
#       `=== 1 + 2 y^2 + 4 y^4 (mod p^5)`!!
#       AND `p^4 | qB^2 + qB + 1` IMPLIES `p^4 | 4 y^4 + 2 y^2 + 1`!!
#       SO `4 y^4 + 2 y^2 + 1 >= p^4 => y >= p / sqrt(2)` => **`Y >= 1`!!**
#       **CONTRADICTION WITH `Y = 0` (since `X + Y <= 1` and `X = 1` forces `Y = 0`)!!**
#       WHOA!! WHOA!! WHOA!! STOP THE ENTIRE UNIVERSE!!
#       DID WE JUST KILL **`k = 5` (`α = 9`)** AND **`k = 3` (`α = 5`)** TOO?!

print("  Testing exact LP for omega(d) = 2 in 5 <= alpha, p^alpha < m (Verrou C)!")
print("  Check algebraic identity: (2 y^2)^2 * (qB^2 + qB + 1) mod p^k when 2 y^2 qB = p^k + 1:")
y_sym, pk_sym = sp.symbols('y pk')
qB_expr = (pk_sym + 1) / (2 * y_sym**2)
id_B = sp.expand(sp.simplify((2*y_sym**2)**2 * (qB_expr**2 + qB_expr + 1)))
print("  (2 y^2)^2 * (qB^2 + qB + 1) =", id_B)
print("  mod p^k =", id_B.subs(pk_sym, 0))
# Check: 4*y^4 + 2*y^2 + 1!
# Wait: since p^aB | qB^2 + qB + 1 and aB <= k-1 < k,
# we have p^aB | 4*y^4 + 2*y^2 + 1 (since gcd(p, 2*y^2) = 1 because 2*y^2*qB = p^k + 1)!
# THEREFORE:
#   4*y^4 + 2*y^2 + 1 >= p^{aB}  ==>  y^4 >> p^{aB}  ==>  4*Y >= aB!!
# OH!! MY!! GOD!!
# THAT HOLDS FOR **EVERY** `k >= 3` AND **EVERY** `qB | (p^k + 1)/2`!!
# WAIT A SECOND!! CHECK `qA | sigma(p^{k-1})` TOO!!
# (p - 1) * x^2 * qA = p^k - 1!
# Multiply qA^2 + qA + 1 by ((p-1)*x^2)^2:
#   ((p-1)x^2 qA)^2 + (p-1)x^2 ((p-1)x^2 qA) + (p-1)^2 x^4
#   = (p^k - 1)^2 + (p-1) x^2 (p^k - 1) + (p-1)^2 x^4
#   === 1 - (p-1) x^2 + (p-1)^2 x^4  (mod p^k)!!
# WAIT A SECOND!! THAT'S POSITIVE (since t^2 - t + 1 >= 1 for all t >= 1)!!
# SO FOR EVERY `aA <= k`:
#   p^{aA} | ((p-1)^2 x^4 - (p-1) x^2 + 1)  ==>  (p-1)^2 x^4 >= p^{aA}  ==>  2 + 4*X >= aA!!
#
# HOLD EVERYTHING!! LET'S TEST THIS INEQUALITY SYSTEM FOR ALL ODD k >= 3 (INCLUDING k = 3, 5, 7, ...)!!

x_sym = sp.symbols('x')
qA_expr = (pk_sym - 1) / ((p_sym - 1) * x_sym**2)
id_A = sp.expand(sp.simplify(((p_sym - 1)*x_sym**2)**2 * (qA_expr**2 + qA_expr + 1)))
print("  ((p-1)x^2)^2 * (qA^2 + qA + 1) mod p^k =", sp.factor(id_A.subs(pk_sym, 0)))

# Now test BOTH cases (eA >= 2 or eB >= 2) for k = 3 (alpha=5), k = 5 (alpha=9), k = 7 (alpha=13)!
# Remember:
#   X >= 0, Y >= 0, X + Y <= 1 (from v = xy <= p^{1+eps})
#   log_p(qA) = k - 1 - 2X
#   log_p(qB) = k - 2Y
#   Case I (eA >= 2):
#     (abc on qA) 3*(k - 1 - 2X) <= 1 + (k - 2Y)   <=>  6X - 2Y >= 2k - 4
#     If eB >= 2 too: 6Y - 2X >= 2k. Sum: 4(X+Y) >= 4k - 4 => X+Y >= k - 1 >= 2 > 1 => IMPOSSIBLE for ALL k >= 3!
#     So at most ONE of eA, eB can be >= 2!
#     In Case I: eB = 1, eA >= 2!
#       Since eB = 1:
#         4*Y >= aB (from p^{aB} | 4y^4 + 2y^2 + 1, valid since aB <= k - 1 < k!)
#         AND what is aA?
#           Wait: sigma(qA^{2eA}) = p^{aA} qB^{cA}.
#           Also remember from Product Miracle on S_{pure-v}:
#             p^{A(S_{pure-v})} < 2 v^2 => A(S_{pure-v}) <= 2*(X + Y) <= 2!
#           WAIT: EVEN BETTER! We know v_p(sigma(m^2)) = alpha = 2k - 1 = aA + aB + A(S_{pure-v})!
#           Wait: for eA >= 2, what bounds aA?!
#             If aA >= 2: abc on 1 + (qA-1) L p^{aA} = qA^{2eA+1} gives rad <= qA^2 * p * qB (already used),
#             Wait: ALSO qA^{2eA} * 2 > sigma(qA^{2eA}) >= p^{aA} => aA <= 2 eA * log_p(qA)!
#             WAIT: EVEN BETTER! `sigma(qB^2) = p^{aB} * qA^{cB}` with `qA^{cB} | d`!
#             Since `qA | s`, `v_{qA}(d) = 1 + 2*uA <= 2*eA - 1`!
#             SO `cB <= 2*eA - 1`!
#             AND `2 * log_p(qB) = aB + cB * log_p(qA)`!
#             Let's check ALL constraints for k = 3, 5, 7 in exact Rational LP!

print("\n  Exact Rational Feasibility Check for omega(d) = 2 in Verrou C (5 <= alpha):")
for k in [3, 5, 7, 9]:
    alpha = 2 * k - 1
    print(f"\n  --- k = {k} (alpha = {alpha}) ---")
    # Case I: eB = 1, eA >= 2
    # Constraint 1 (abc on qA): (2*eA - 1)*(k - 1 - 2X) <= 1 + k - 2Y
    # Constraint 2 (X >= 0, Y >= 0, X + Y <= 1)
    # Constraint 3 (from qB^2+qB+1 = p^{aB} qA^{cB}):
    #   aB <= 4*Y (since aB <= k-1 < k and p^{aB} | 4y^4 + 2y^2 + 1)
    #   cB <= 2*eA - 1 (since cB <= v_{qA}(d) = 1 + 2*uA <= 2*eA - 1)
    #   2*(k - 2Y) = aB + cB * (k - 1 - 2X)
    # Constraint 4 (from alpha = aA + aB + A_{pure-v}, A_{pure-v} <= 2*(X+Y)):
    #   aA <= 2*eA * (k - 1 - 2X) (actually if cA >= 1, aA + (k - 2Y) <= 2*eA*(k-1-2X)!)
    #   Wait: is cA >= 1? If cA = 0, then sigma(qA^{2eA}) = p^{aA} => Nagell-Ljunggren (KILLED by abc since 2eA >= 4)!
    #   SO cA >= 1 ALWAYS!!
    #   Therefore: aA + log_p(qB) <= 2*eA * log_p(qA) => aA <= 2*eA*(k-1-2X) - (k - 2Y)!
    #   Let's check if ANY (eA >= 2, cB <= 2*eA-1, aB <= k-1) has a feasible (X, Y)!
    feas_I = []
    for eA in range(2, 8):
        # From (2eA - 1)(k - 1 - 2X) <= 1 + k - 2Y and X + Y <= 1, Y >= 0:
        # Min of LHS is at X = 1, Y = 0: (2eA - 1)(k - 3) <= 1 + k
        if (2*eA - 1)*(k - 3) > 1 + k:
            continue
        for cB in range(0, 2*eA):
            for aB in range(0, k): # T19: aB <= k - 1
                # Wait: if cB == 0, qB^2+qB+1 = p^{aB} => Nagell-Ljunggren (or aB >= 3, KILLED)!
                if cB == 0:
                    continue
                # Solve for feasible (X, Y) using exact inequalities:
                # Eq: 2*(k - 2Y) = aB + cB*(k - 1 - 2X)  =>  2*cB*X - 4*Y = aB + cB*(k-1) - 2*k
                # Ineqs:
                #   X >= 0, Y >= 0, X + Y <= 1
                #   4*Y >= aB  (i.e. Y >= aB / 4)
                #   (2*eA - 1)*(k - 1 - 2X) <= 1 + k - 2Y
                #   aA >= alpha - aB - 2*(X + Y)  AND  aA <= 2*eA*(k - 1 - 2X) - (k - 2Y)
                #     => (2k - 1) - aB - 2X - 2Y <= 2*eA*(k - 1 - 2X) - k + 2Y
                # Eliminate X or Y from the equality!
                # Since cB >= 1: X = (4*Y + aB + cB*(k-1) - 2*k) / (2*cB)
                # Check interval for Y!
                Y_lo = Fraction(aB, 4)
                Y_hi = Fraction(1, 1)
                # From X >= 0: 4Y >= 2k - aB - cB*(k-1)
                Y_lo = max(Y_lo, Fraction(2*k - aB - cB*(k - 1), 4))
                # From X + Y <= 1: (4+2cB)Y <= 2cB + 2k - aB - cB*(k-1)
                Y_hi = min(Y_hi, Fraction(2*cB + 2*k - aB - cB*(k - 1), 4 + 2*cB))
                # From abc on qA: (2eA-1)(k-1) - (2eA-1)*(4Y + aB + cB(k-1) - 2k)/cB <= 1 + k - 2Y
                # Multiply by cB:
                # Y * (2*cB - 4*(2*eA - 1)) <= cB*(1 + k) - (2*eA - 1)*(cB*(k-1) - aB - cB*(k-1) + 2*k)
                # Wait simplify carefully with sympy!
                Ys = sp.Symbol('Y')
                Xs = (4*Ys + aB + cB*(k - 1) - 2*k) / (2*cB)
                conds = [
                    Xs >= 0, Ys >= 0, Xs + Ys <= 1,
                    4*Ys >= aB,
                    (2*eA - 1)*(k - 1 - 2*Xs) <= 1 + k - 2*Ys,
                    (2*k - 1) - aB - 2*(Xs + Ys) <= 2*eA*(k - 1 - 2*Xs) - (k - 2*Ys),
                    k - 1 - 2*Xs >= 0, # qA >= 1
                    k - 2*Ys >= 0,     # qB >= 1
                ]
                # Also m > p^alpha => s * u * v > p^alpha:
                # u <= qA^{eA - 1}, so log_p(qA) + log_p(qB) + (eA - 1)*log_p(qA) + (X + Y) >= 2k - 1
                conds.append(eA*(k - 1 - 2*Xs) + (k - 2*Ys) + (Xs + Ys) >= 2*k - 1)
                sol = sp.reduce_inequalities(conds, Ys)
                if sol != sp.false:
                    feas_I.append((eA, cB, aB, sol))
    print(f"    Case I (eB=1, eA>=2) feasible: {len(feas_I)}")
    for f in feas_I:
        print("     ", f)

    # Case II: eA = 1, eB >= 2
    feas_II = []
    for eB in range(2, 8):
        if (2*eB - 1)*(k - 2) > k:
            continue
        for cA in range(1, 2*eB):
            for aA in range(0, k + 1): # T19: aA <= k
                # Eq: 2*(k - 1 - 2X) = aA + cA*(k - 2Y) => 2*cA*Y - 4*X = aA + cA*k - 2*(k-1)
                Xs = sp.Symbol('X')
                Ys = (4*Xs + aA + cA*k - 2*(k - 1)) / (2*cA)
                conds = [
                    Xs >= 0, Ys >= 0, Xs + Ys <= 1,
                    2 + 4*Xs >= aA, # from p^{aA} | (p-1)^2 x^4 - (p-1)x^2 + 1
                    (2*eB - 1)*(k - 2*Ys) <= 1 + (k - 1 - 2*Xs),
                    (2*k - 1) - aA - 2*(Xs + Ys) <= 2*eB*(k - 2*Ys) - (k - 1 - 2*Xs),
                    k - 1 - 2*Xs >= 0,
                    k - 2*Ys >= 0,
                    eB*(k - 2*Ys) + (k - 1 - 2*Xs) + (Xs + Ys) >= 2*k - 1,
                ]
                sol = sp.reduce_inequalities(conds, Xs)
                if sol != sp.false:
                    feas_II.append((eB, cA, aA, sol))
    print(f"    Case II (eA=1, eB>=2) feasible: {len(feas_II)}")
    for f in feas_II:
        print("     ", f)


# ==============================================================================
# F4: Axe 3 — Quick check of e_q = 6 (M^{12}, 2e+1 = 13) and higher composites!
# ==============================================================================
sep("F4: Axe 3 — Uniform exponents e_q = 6 (M^{12}) & new composite e_q")

def factor_sigma_2e(q, e):
    val = (q**(2*e + 1) - 1) // (q - 1)
    return sp.factorint(val)

print("  sigma(13^12) =", factor_sigma_2e(13, 6))
print("  sigma(7^12)  =", factor_sigma_2e(7, 6))
print("  sigma(3^12)  =", factor_sigma_2e(3, 6))
print("  sigma(5^12)  =", factor_sigma_2e(5, 6))
for p in [264031, 1803647]:
    print(f"  {p} mod 4 = {p % 4}, mod 13 = {p % 13}, prime? {sp.isprime(p)}")

# Check composite 2e+1 for e in range(18, 40):
print("\n  Composite 2e+1 candidates (e in 18..36):")
for e in range(18, 37):
    m = 2 * e + 1
    fac = sp.factorint(m)
    if len(fac) > 1 or list(fac.values())[0] > 1:
        print(f"    e={e:2d}, 2e+1={m:2d} = {fac}")
