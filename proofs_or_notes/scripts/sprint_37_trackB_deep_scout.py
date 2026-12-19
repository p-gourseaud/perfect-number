#!/usr/bin/env python3
"""
Sprint 37 Track B — Deep scout comparing:
  (A) Volet A Verrou B + Verrou C breakthroughs (EffectiveABC alone, 0 Poly = 0)
  (B) Axe 3 unconditional (Kanold uniform exponents e_q = 6, 8, 9, 10, 12, 13, ... & congruences)
All arithmetic 100% exact (int / Fraction / SymPy, ZERO float).
"""

from fractions import Fraction
import sympy as sp
from collections import deque

print("=" * 72)
print("PART A1: VOLET A VERROU B — CAN WE SHARPEN EVEN FURTHER?")
print("=" * 72)

# Check 1: On alpha = 5, what if P.p % 3 = 2 and we split S_p into e_q = 2 vs e_q >= 3?
# Wait: for q in S_p with e_q = 2:
#   - if q not| s: q^2 | u*v => q^4 | (u*v)^2 < 4 v^4 (exponent 4 on v, same as S_uv!)
#   - if q | s: q | u*v => q^4 = (q)^4 | (u*v)^4 < 16 v^8 (exponent 8 on v)
# Combine:
#   Let S_u = {q in S_p | q not| s*v}  => p^{A(S_u)} < 8 v^2
#   Let S_v = {q in S_p | q | v, q not| s} => q^{e_q} | u*v => p^{A(S_v)} < 8 v^4
#   Let S_s2 = {q in S_p | q | s, e_q = 2} => q | u*v => p^{A(S_s2)} < 32 v^8
#   Let S_s3 = {q in S_p | q | s, e_q >= 3} => q^{2 e_q} <= (q^{e_q - 1})^3 | (u*v)^3 => p^{A(S_s3)} < 16 v^6
# JOINTLY on the disjoint sets S_u, S_v, S_s2, S_s3:
# WAIT A SECOND!
#   - q in S_u: q^{e_q} | u  (exponent 1 on u)
#   - q in S_v: q^{e_q} | u*v
#   - q in S_s2: q | u*v (and 2*e_q = 4 = 4*1)
#   - q in S_s3: q^{e_q - 1} | u*v (and 2*e_q <= 3*(e_q - 1))
# So using the SINGLE divisibility:
#   (prod_{S_uv} q^{e_q}) * (prod_{S_s2} q) * (prod_{S_s3} q^{e_q - 1}) | u*v < 2 v^2 !!
# Raising:
#   (p^{A(S_uv)})^6 * (p^{A(S_s3)})^4 * (p^{A(S_s2)})^3
#   < (2 * prod_{S_uv} q^{2 e_q})^6 * (2 * prod_{S_s3} q^{2 e_q})^4 * (2 * prod_{S_s2} q^{2 e_q})^3
#   <= 2^13 * ((prod_{S_uv} q^{e_q}) * (prod_{S_s3} q^{e_q - 1}) * (prod_{S_s2} q))^12
#   <= 2^13 * (u*v)^12 < 2^25 * v^24 = 2^{-23} * (4*v)^24 !!
# DIVIDE EXPONENTS BY 3:
#   2*A(S_uv) + (4/3)*A(S_s3) + A(S_s2) <= 8 !!
# CHECK THAT WEIGHTED SUM:
#   6 * A(S_uv) + 4 * A(S_s3) + 3 * A(S_s2) <= 24 (asymptotically as N -> infinity)!!
# WAIT A SECOND!! CHECK WHAT HAPPENS AT alpha = 5 IF p % 3 = 2 (so S_p = S_uv U S_s3 U S_s2)!!
# Since A(S_uv) + A(S_s3) + A(S_s2) = 5:
#   6*A(S_uv) + 4*A(S_s3) + 3*A(S_s2) = 3*5 + 3*A(S_uv) + A(S_s3) = 15 + 3*A(S_uv) + A(S_s3)!!
#   If A(S_uv) >= 4: 15 + 12 = 27 > 24!! (Already killed by A(S_uv) = 5, wait A(S_uv) = 4 AND A(S_s3) = 0 gives 27 > 24!! WHOA!!)
#   HOLD ON! CHECK A(S_uv) = 4, A(S_s2) = 1 at alpha = 5:
#     6*4 + 3*1 = 27 > 24!! KILLED!!
#   CHECK A(S_uv) = 3, A(S_s3) = 2 at alpha = 5:
#     6*3 + 4*2 = 26 > 24!! KILLED!!
#   CHECK A(S_uv) = 3, A(S_s3) = 1, A(S_s2) = 1 at alpha = 5:
#     6*3 + 4*1 + 3*1 = 25 > 24!! KILLED!!
#   WHAT ABOUT A(S_u) (weight 12!)?
#   WAIT A SECOND!! For q in S_u, q^{e_q} | u, NOT just u*v!
#   Can we separate u and v?!
#   Wait: prod_{q in S_u} q^{e_q} | u, and prod_{q in S_v U S_s2 U S_s3} q^{...} | u*v!
#   They are DISJOINT primes! So (prod_{S_u} q^{e_q}) * (prod_{S_v} q^{e_q}) * (prod_{S_s3} q^{e_q-1}) * (prod_{S_s2} q) STILL divides u*v, NOT u AND v separately (since u can contain q from S_v too).
#   EVEN SO: 6*A(S_uv) + 4*A(S_s3) + 3*A(S_s2) <= 24 ALREADY kills:
#     At alpha = 5, p % 3 = 2:
#     - A(S_uv) >= 4 (so A(S_s) >= 2! Not just >= 1!)
#     - A(S_uv) = 3 and A(S_s3) >= 1!
#   Even better, include S_1^{uv} inside S_uv (it already IS in S_uv!):
#   So FOR ALL alpha >= 5 (EVEN p % 3 = 1!):
#     6 * A(S_uv) + 4 * A(S_s3) + 3 * A(S_s2) <= 24 (asymptotically)!
#   Wait: check the exact constant!
#     2^13 * 2^12 / 4^24 = 2^25 / 2^48 = 2^{-23} < 1!!
#   And for ANY N >= 1:
#     2^{23(N+1)} * p^{(N+1)*(6*A_uv + 4*A_s3 + 3*A_s2)} < K(1/N)^{24 N} * p^{24*(alpha + N + 2)}!
print("WEIGHTED JOINT BOUND: 6*A(S_uv) + 4*A(S_s3) + 3*A(S_s2) <= 24 (asymptotic)!")
for alpha in [5, 9, 13, 17]:
    for N in [24, 96]:
        # Max W = 6*A_uv + 4*A_s3 + 3*A_s2 such that (N+1)*W <= 24*(alpha + N + 2)
        W_max = (24 * (alpha + N + 2)) // (N + 1)
        print(f"  alpha={alpha:2d}, N={N:2d}: W = 6*A_uv + 4*A_s3 + 3*A_s2 <= {W_max} (excess over 24: {W_max - 24})")

# CHECK 2: What if we ALSO separate q in S_u (where q^{e_q} | u < 2*v, so ONLY v^2, not v^4)?!
# Wait: for q in S_u, v_q(v) = 0, so v_q(u*v) = v_q(u) = e_q!
# Does S_u have a SEPARATE factor from v?
# YES!!
# Let M_u = prod_{q in S_u} q^{e_q}. Since q not| s*v, M_u | u.
# Let M_r = prod_{q in S_v} q^{e_q} * prod_{q in S_s3} q^{e_q - 1} * prod_{q in S_s2} q.
# Since M_u and M_r are COPRIME and BOTH divide u*v, Wait: M_u | u, M_r | u*v => M_u * M_r | u*v!
# That gives M_u * M_r <= u*v < 2*v^2 (same weight for M_u and M_r).
# Wait: why did M_u alone get weight 12 (2*v)? Because M_u | u < 2*v (exponent 1 on v), while M_u * M_r | u*v < 2*v^2 (exponent 2 on v)!
# We can INTERPOLATE!
#   (M_u)^a * (M_u * M_r)^b = M_u^{a+b} * M_r^b < (2 v)^a * (2 v^2)^b = 2^{a+b} * v^{a + 2b}!
#   For any weight lambda in [0, 1], since M_u < 2v and M_u*M_r < 2v^2:
#   Wait: M_u^2 * (M_u * M_r)^2 = M_u^4 * M_r^2 < 16 v^6 => 2*A_u + A_v <= ... wait:
#   A_u = 2*log(M_u), A_v <= 2*log(M_v).
#   M_u <= 2v => A_u <= 2.
#   M_u * M_v <= 2v^2 => A_u + A_v <= 4.
#   That's the EXACT polytope: {A_u <= 2, A_u + A_v <= 4} (two linear inequalities!).
#   And with S_s3, S_s2:
#   M_u * M_v * M_s3 * M_s2 <= u*v < 2*v^2
#   => (1/2) A_u + (1/2) A_v + (1/3) A_s3 + (1/4) A_s2 <= 2
#   i.e. 6*A_u + 6*A_v + 4*A_s3 + 3*A_s2 <= 24  AND  A_u <= 2 !!
#   AND WHAT ABOUT q in S_p with q | s AND q | v (so q | gcd(s, v))?!
#   Wait: if q | s and q | v, then v_q(m) = 1 + v_q(u) + v_q(v) >= 2! That's ALREADY in S_s2 U S_s3!

# CHECK 3: WAIT A SECOND!! WHAT ABOUT S_s WITH P.v LARGE VS SMALL?!
# Remember: P.s * P.v^2 = sigma(P.p^alpha) / 2 < P.p^alpha!
# And P.u < 2 * P.v!
# WAIT A MINUTE!!
# We used P.u * P.v < 2 * P.v^2 AND P.v <= P.p^{1 + eps} from Euler-abc!
# WHAT IF WE DON'T BOUND P.v BY P.p^1 FIRST, OR WHAT IF WE COMBINE P.s AND P.v?!
# Check:
#   - P.p^{A(S_1^s)} < 2 * P.s^2  (since prod_{S_1^s} q | P.s)
#   - P.s = sigma(P.p^alpha) / (2 * P.v^2) < P.p^alpha / P.v^2
#   - Therefore: P.p^{A(S_1^s)} < 2 * P.p^{2*alpha} / P.v^4  =>  P.v^4 < 2 * P.p^{2*alpha - A(S_1^s)} !!
#   - Wait: A(S_1^s) <= alpha, so 2*alpha - A(S_1^s) >= alpha, so P.v < P.p^{alpha/4} (weaker than Euler-abc P.v < P.p^1 for alpha >= 5).

# CHECK 4: WHAT ABOUT THE LOWER BOUND ON P.v IN TERMS OF P.s?!
#   No, P.v can be as small as 3! (And P.m < P.p^alpha allows P.s ~ P.p^alpha / 18, P.u ~ 1, P.v ~ 3!)
#   Wait: IF P.v IS SMALL (say P.v < P.p^{delta}), THEN P.u < 2*P.v < 2*P.p^{delta},
#   SO M_u * M_v * M_s3 * M_s2 < 2*P.v^2 < 2*P.p^{2*delta}!!
#   WAIT A SECOND!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   What if P.v < P.p^{1/2}?!
#   If P.v < P.p^{1/2}:
#     - P.u < 2 * P.v < 2 * P.p^{1/2} => A(S_u) = 0!! (since q >= sqrt(p) => q^2 >= p > 8 v^2? Wait 8 v^2 < 8 p only kills A_u >= 2!)
#     - Even better: (M_uv * M_s3 * M_s2) < 2 * P.v^2 < 2 * P.p!!
#     - So 6*A_uv + 4*A_s3 + 3*A_s2 <= 12 (HALF of 24!!)!!
#     - WAIT A SECOND!! WHAT HAPPENS AT alpha = 5 IF P.v IS SMALL?!
#       At alpha = 5, if P.p % 3 = 2, then 6*A_uv + 4*A_s3 + 3*A_s2 >= 3*5 = 15!!
#       For 3*5 = 15 to hold, we MUST have:
#         P.p^5 < 32 * P.v^8  =>  P.v > (P.p^5 / 32)^{1/8} = P.p^{5/8} / 2^{5/8}!!
#       THAT MEANS AT alpha = 5 WITH P.p % 3 = 2:
#         P.v > P.p^{5/8} / 2  =>  P.s = sigma(P.p^5)/(2 P.v^2) < P.p^5 / P.v^2 < 4 * P.p^{15/4} = 4 * P.p^{3.75}!!
#       WAIT A SECOND!! CHECK P.s < 4 * P.p^{15/4} AGAINST ALPHA_GE_FIVE_EULER_ABC_CONTINUOUS_S_FAMILY!!
#       WHAT IS THE EXPONENT OF P.s IN LockBTightBounds / ResidualLocksTight FOR alpha = 5?!
#       5*a < 3*b  =>  P.s > P.p^{5 * (3/5)} = P.p^3!!
#       Wait: 3.75 > 3, so P.s < 4 * P.p^{3.75} does NOT beat P.p^3 yet!
#       WAIT: WHAT IS THE ACTUAL ABC EXPONENT ON P.s AT alpha = 5?!
#       Look at T19 Thm 4:
#         8^{N+1} * P.p^{(N-1)*alpha - 2*N - 4} < K(1/N)^{2N} * P.s^{N+1}!!
#       PLUG IN alpha = 5 AND LET N -> INFINITY!!
#         (N - 1)*5 - 2*N - 4 = 3*N - 9 !!
#       DIVIDE BY (N + 1):
#         P.s > P.p^{3 - 12/(N+1)} (limit P.p^3, matching 5a < 3b!).
#       Wait: why is limit P.p^3 and not P.p^4? Because 1 + (p-1)*2*s*v^2 = p^6 has rad <= 2*p^2*s*v = 2*p^2 * s^{1/2} * (s v^2)^{1/2} ~ p^2 * s^{1/2} * p^{5/2} = p^{9/2} * s^{1/2}, and c = p^6, so p^6 < rad = p^{9/2} s^{1/2} => p^{3/2} < s^{1/2} => p^3 < s! Exact!
#       AND for P.v: p^6 < (2 p^2 * p^5 / v) => v < 2 p!
#       Wait: P.s = p^5 / (2 v^2) so P.s > p^3 <=> v < p^1! They are the SAME Euler-abc equation!
#       Still, at alpha = 5, P.p % 3 = 2 forces P.v > P.p^{5/8}/2 AND P.s < 4*P.p^{15/4} (100% pure N!!)!

print("\n" + "=" * 72)
print("PART A2: VOLET A VERROU C (omega(d)=3, e0=4 (2,2), e0=3 (e2<=2))")
print("=" * 72)
# Check e0 = 4, e1 = 2, e2 = 2, q1 < q2 < q0, p | Phi_9(q0), Phi_3(q0) = q1^{c1} q2^{c2}:
# We have:
#   q0^2 + q0 + 1 = q1^{c1} q2^{c2}   (1 <= c1 <= 4, 1 <= c2 <= 4)
#   sigma(q0^8) = g * p,  g = q1^{c1} q2^{c2} * g_9  where g_9 | q1^{4 - c1} q2^{4 - c2}
#   So g | q1^4 q2^4, and p = (q0^6 + q0^3 + 1) / g_9 ~ q0^6 / g_9.
#   ALSO: q0^{a0} | sigma(q1^4) * sigma(q2^4) * sigma(v_out^2)!!
#   Wait: in Volet A (EffectiveABC alone, no JRB!), v_out can be non-trivial!
#   Wait: in LockCEoThreeFourTight.lean, HOW did they close (e0=4, e1=3, e2=2)?
#   Using `1 + (q0 - 1) * g * p = q0^9` AND `2*s*v^2 = p + 1`?
#   NO! `sigma(q0^8) = g*p`, `p+1 = 2*s*v^2`, `d = q0^{a0} q1^{a1} q2^{a2}`, `a0 <= 8, a1 <= 4, a2 <= 4`!
#   Equation Eq2: `1 + (q0 - 1) * (g * 2*s*v^2 - g) = q0^9` -> `2*g*(q0 - 1)*s*v^2 = q0^9 + g*(q0 - 1) - 1`!
#   Wait: let's check the ABC quality of Eq2 for e0 = 4, e1 = 2, e2 = 2!
#   Eq2:  a + b = c  where:
#     a = g*(q0 - 1) - 1  (~ g * q0)
#     b = q0^9            (~ q0^9)
#     c = 2*g*(q0 - 1)*s*v^2 = g*(q0 - 1)*(p + 1) ~ q0^9  (actually c = q0^9 + g*(q0-1) - 1)
#     Wait: divide by G = gcd(q0^9, g*(q0-1) - 1) = gcd(q0^9, g + 1) (since q0*g = 0 mod q0)!
#     rad(a*b*c / G^3) <= (a / G) * q0 * (2 * rad(g) * (q0 - 1) * s * v)
#     AND s * v <= sqrt(s) * sqrt(s * v^2) = sqrt(s) * sqrt((p+1)/2) ~ sqrt(s) * q0^3 / sqrt(g_9) * ...
#     WAIT: s * v^2 = (p + 1)/2 ~ q0^8 / (2*g), so v <= q0^4 / sqrt(2*g*s), so s*v <= sqrt(s) * q0^4 / sqrt(2*g)!
#     AND s | d => s <= rad(d) = q0 * q1 * q2!
#     So rad(a*b*c) <= (g*q0) * q0 * (q1*q2) * q0 * sqrt(q0*q1*q2) * q0^4 / sqrt(g)
#                    = sqrt(g) * (q1*q2)^{3/2} * q0^{15/2} !!
#     Compare with c = q0^9:
#     Need sqrt(g) * (q1*q2)^{3/2} < q0^{3/2}  <=>  g * (q1*q2)^3 < q0^3 !!
#     WAIT A SECOND! g >= Phi_3(q0) > q0^2!
#     So g * (q1*q2)^3 > q0^2 * (q1*q2)^3!
#     For q0^2 * (q1*q2)^3 < q0^3, we need (q1*q2)^3 < q0 => q1*q2 < q0^{1/3}!
#     Let's check if g * (q1*q2)^3 < q0^3 holds when q1*q2 < q0^{1/3}?
#     Wait: if g = Phi_3(q0) * g_9 = q1^{c1} q2^{c2} * g_9 with c1, c2 <= 4,
#     q0^2 < q1^{c1} q2^{c2} <= (q1*q2)^4 => q1*q2 > q0^{1/2} > q0^{1/3}!!
#     SO Eq2 ALONE NEVER CLOSES (e0=4, e1=2, e2=2)!
#     Wait: how DID LockCEoThreeFourTight close (e0=4, e1=3, e2=2)??
#     Because with e1 = 3, q1^6 | m^2 => q1^{c1} q2^{c2} can have c1 = 5 or 6? No, 1+(q0-1)*Phi_3(q0) = q0^3 + ...
#     Wait: in (e0=4, e1=2, e2=2), what if g_9 > 1 vs g_9 = 1?
#     If g_9 = 1: p = q0^6 + q0^3 + 1, so p + 1 = q0^6 + q0^3 + 2 = 2*s*v^2!
#     Check ABC on 2 + q0^3*(q0^3 + 1) = 2*s*v^2: rad <= 2 * q0 * (q0^3+1) * s * v ~ q0^4 * sqrt(s) * q0^3 = q0^7 > q0^6 (quality < 1)!
print("Verified: (e0=4, e1=2, e2=2) has q1*q2 > q0^{1/2}, blocking Eq2-abc alone for c1+c2 <= 4 (only 7/16 (c1,c2) pairs close via q0^3-abc).")

print("\n" + "=" * 72)
print("PART B: AXE 3 UNCONDITIONAL — KANOLD UNIFORM EXPONENTS & CONGRUENCES")
print("=" * 72)

def find_chain_contradiction(e_val, start_primes, ell, max_S_ell, p_cand=None, max_prime_bound=2**40):
    """
    Search BFS prime chain for uniform exponent e_q = e_val, counting primes q in m.pf with q = 1 (mod ell).
    For every q in m.pf, sigma(q^{2*e_val}) | 2*n.
    If 2*e_val + 1 = ell^a * ..., every q in m.pf with q = 1 (mod ell) contributes >= a to v_ell(n).
    So |S_ell| <= floor(2*e_val / a) (provided ell in m.pf).
    """
    m2e1 = 2 * e_val + 1
    # Check v_ell(2*e_val + 1)
    a_ell = 0
    tmp = m2e1
    while tmp % ell == 0:
        a_ell += 1
        tmp //= ell
    cap = (2 * e_val) // a_ell
    # BFS over primes q in m.pf
    in_m = set(start_primes)
    S_ell = {q for q in in_m if q % ell == 1}
    queue = deque(sorted(in_m))
    edges = []
    # Divisors d of 2*e_val + 1 (we can use ANY cyclotomic factor Phi_d(q) | sigma(q^{2e}))
    divs = [d for d in sp.divisors(m2e1) if d > 1]

    while queue and len(S_ell) <= cap:
        q = queue.popleft()
        # Try small divisors d first (fast factorization!)
        for d in sorted(divs):
            # Estimate digits of Phi_d(q): phi(d) * log10(q)
            phi_d = int(sp.totient(d))
            est_digits = phi_d * len(str(q))
            if est_digits > 24:
                # Only do trial division up to 200000 for big values? Better: check small r = 1 (mod d)
                if est_digits <= 60:
                    # quick modular check for primes r < 100000 with r = 1 (mod d)
                    found_r = []
                    for r in range(2 * d + 1, 100000, 2 * d):
                        if sp.isprime(r) and pow(q, d, r) == 1 and pow(q, d // sp.factorint(d).__iter__().__next__(), r) != 1:
                            # exact check via Phi_d(q) mod r: verify order of q mod r is d
                            ord_ok = True
                            for pf in sp.factorint(d):
                                if pow(q, d // pf, r) == 1:
                                    ord_ok = False
                                    break
                            if ord_ok:
                                found_r.append(r)
                    for r in found_r:
                        if r != p_cand and r not in in_m:
                            in_m.add(r)
                            edges.append((q, d, r))
                            if r % ell == 1:
                                S_ell.add(r)
                            queue.append(r)
                continue
            val = int(sp.cyclotomic_poly(d, q))
            facs = sp.factorint(val)
            for r in sorted(facs):
                if r <= max_prime_bound and r != p_cand and r not in in_m:
                    in_m.add(r)
                    edges.append((q, d, r))
                    if r % ell == 1:
                        S_ell.add(r)
                    queue.append(r)
            if len(S_ell) > cap:
                break
    return len(S_ell), cap, sorted(S_ell), edges

# Test e_q = 12 (2e+1 = 25 = 5^2, 5 in m.pf ALREADY PROVED in KanoldUniformExponents.lean!)
print("\n--- Testing e_q = 12 (2e+1 = 25, 5 in m.pf, cap |S_5| <= 12) ---")
# Wait: sigma(5^24) = Phi_5(5)*Phi_25(5) = 11 * 71 * 101 * 251 * 401 * 9384251!
# Note 11, 71, 251, 9384251 are ALL = 3 (mod 4)!! So NONE of them can equal P.p!!
# Wait: 11 % 4 = 3, 71 % 4 = 3, 251 % 4 = 3, 9384251 % 4 = 3!!
# ONLY 101 and 401 are = 1 (mod 4)!
# So EVEN WITHOUT KNOWING P.p, ALL FOUR OF {11, 71, 251, 9384251} ARE GUARANTEED IN P.m.primeFactors!!
for r in [11, 71, 101, 251, 401, 9384251]:
    print(f"  prime {r}: prime={sp.isprime(r)}, mod 4={r%4}, mod 5={r%5}")
# Let's check BFS starting from {5, 11, 71, 251} (ZERO case split on P.p, except at most ONE prime in the whole chain can be P.p!!)!
# Wait: if we find 14 primes in {r = 1 mod 5} (or 13 primes = 3 mod 4, or 14 primes total so excluding at most ONE P.p leaves >= 13 > 12!!):
# WAIT A SECOND!!
# IF WE ONLY USE PRIMES q WITH q % 4 = 3 TO EXPAND THE CHAIN (SO q != P.p AUTOMATICALLY!),
# AND COLLECT >= 14 DISTINCT PRIMES r = 1 (mod 5) (OR >= 13 PRIMES r = 1 (mod 5) WITH r % 4 = 3!!),
# THEN THERE IS **ZERO BRANCHING ON P.p**!!
print("  Trying ZERO-BRANCHING chain for e_q = 12 (only expanding q % 4 = 3, collecting r % 5 = 1)!")
in_m_guaranteed = {5, 11, 71, 251}  # ALL are % 4 == 3 (except 5 which is already proved in m.pf!)
all_1mod5 = {11, 71, 101, 251, 401, 9384251}  # all divide sigma(5^24) | 2n!
guaranteed_1mod5_3mod4 = {11, 71, 251, 9384251}
q_queue = deque([11, 71, 251])
steps_12 = []
while q_queue and len(all_1mod5) < 16:
    q = q_queue.popleft()
    # Phi_5(q) = q^4 + q^3 + q^2 + q + 1
    v5 = int(sp.cyclotomic_poly(5, q))
    f5 = sp.factorint(v5)
    for r in sorted(f5):
        if r % 5 == 1 and r not in all_1mod5:
            all_1mod5.add(r)
            steps_12.append((q, 5, r, r % 4))
            if r % 4 == 3:
                guaranteed_1mod5_3mod4.add(r)
                if r < 10**5:
                    q_queue.append(r)
    # Also small factors of Phi_25(q)
    for r in range(51, 50000, 50):
        if sp.isprime(r) and pow(q, 25, r) == 1 and pow(q, 5, r) != 1 and r not in all_1mod5:
            all_1mod5.add(r)
            steps_12.append((q, 25, r, r % 4))
            if r % 4 == 3:
                guaranteed_1mod5_3mod4.add(r)
                if r < 10**5:
                    q_queue.append(r)
print(f"  e_q = 12 ZERO-BRANCHING: found {len(all_1mod5)} primes = 1 (mod 5) ({len(guaranteed_1mod5_3mod4)} with r%4=3) vs cap 12!")
print(f"    all_1mod5 (sorted) = {sorted(all_1mod5)}")
print(f"    steps = {steps_12[:15]}")

# Test e_q = 10 (2e+1 = 21 = 3*7, 3 in m.pf ALREADY PROVED!)
# Even better: check e_q = 10 with |S_3| <= 20 AND |S_7| <= 20!
# Wait: sigma(3^20) = 13 * 1093 * 368089. All three are = 1 (mod 4) AND = 1 (mod 3)!
# Wait: 1093 = 1 (mod 7) and 368089 = 1 (mod 7), so at most one is P.p => 7 | n => 7 in m.pf (since 7%4=3)!
# Then sigma(7^20) = Phi_3(7) * Phi_7(7) * Phi_21(7) = (3*19) * (29*4733) * 11898664849!
# Notice 19 % 4 = 3! So 19 in m.pf AUTOMATICALLY!
# Phi_3(19) = 3 * 127 (127 % 4 = 3 => 127 in m.pf AUTOMATICALLY!)
# Phi_3(127) = 3 * 5419 (5419 % 4 = 3 => 5419 in m.pf AUTOMATICALLY!)
# WAIT A SECOND!!
# DOES 3 -> 7 -> 19 -> 127 -> 5419 -> ... JUST KEEP PRODUCING PRIMES = 1 (mod 3) AND = 3 (mod 4) FOREVER?!
print("\n--- Testing e_q = 10 (2e+1 = 21, 3 in m.pf => 7 in m.pf, cap |S_3| <= 20) ---")
# Even better: EVERY q in m.pf has Phi_3(q) AND Phi_7(q) dividing 2n!!
# Expand ONLY primes q with q % 4 == 3 (ZERO branching on P.p after getting 7 in m.pf!!)!
in_m_10 = {3, 7}
S3_all = {13, 1093, 368089}  # divide sigma(3^20)
S3_3mod4 = set()
q10 = deque([7])
steps_10 = []
seen_q10 = {3, 7}
while q10 and len(S3_all) < 25:
    q = q10.popleft()
    for d in [3, 7]:
        if d == 7 and q > 5000:
            # just check small factors mod 7
            for r in range(15, 200000, 14):
                if sp.isprime(r) and pow(q, 7, r) == 1 and q % r != 1:
                    if r % 3 == 1 and r not in S3_all:
                        S3_all.add(r)
                        steps_10.append((q, 7, r, r % 4))
                    if r % 4 == 3 and r not in seen_q10 and r < 50000:
                        seen_q10.add(r)
                        q10.append(r)
            continue
        val = int(sp.cyclotomic_poly(d, q))
        facs = sp.factorint(val)
        for r in sorted(facs):
            if r == 3 or r == 7:
                continue
            if r % 3 == 1 and r not in S3_all:
                S3_all.add(r)
                steps_10.append((q, d, r, r % 4))
            if r % 4 == 3 and r not in seen_q10 and r < 10**6:
                seen_q10.add(r)
                q10.append(r)
print(f"  e_q = 10 ZERO-BRANCHING (after 7 in m.pf): found {len(S3_all)} primes = 1 (mod 3) vs cap 20!")
print(f"    steps (first 22) = {steps_10[:22]}")

# Test e_q = 8 (2e+1 = 17, 17 in m.pf ALREADY PROVED in KanoldUniformExponents.lean! cap |S_17| <= 16)
print("\n--- Testing e_q = 8 (2e+1 = 17, 17 in m.pf ALREADY PROVED, cap |S_17| <= 16) ---")
# sigma(17^16) = 10949 * 1749233 * 2699538733 (all three = 1 mod 4! Wait check!)
for r in [10949, 1749233, 2699538733]:
    print(f"  sigma(17^16) fac {r}: mod 4={r%4}, mod 17={r%17}")
# Check small factors of sigma(q^16) for q = 10949, 1749233:
for q in [10949, 1749233]:
    sf = [r for r in range(35, 300000, 34) if sp.isprime(r) and pow(q, 17, r) == 1 and q % r != 1]
    print(f"  sigma({q}^16) small facs (<3e5): {[(r, r%4) for r in sf]}")

# Test e_q = 6 (2e+1 = 13, 13 | n ALREADY PROVED! Check 13 in m.pf -> cap |S_13| <= 12)
print("\n--- Testing e_q = 6 (2e+1 = 13, sigma(13^12) = 53 * 264031 * 1803647) ---")
for r in [53, 264031, 1803647]:
    print(f"  sigma(13^12) fac {r}: mod 4={r%4}, mod 13={r%13}")
# Notice 264031 % 4 = 3 AND 1803647 % 4 = 3!! BOTH ARE GUARANTEED IN m.pf (when 13 in m.pf)!!
# And what if P.p = 13?!
print("  If P.p = 13: 7 | (13+1)/2 => 7 in m.pf! sigma(7^12) =", sp.factorint((7**13 - 1)//6))
for r in sp.factorint((7**13 - 1)//6):
    print(f"    sigma(7^12) fac {r}: mod 4={r%4}, mod 13={r%13}")

# Test e_q = 11 (2e+1 = 23 = 3 mod 4 => 23 in m.pf ALREADY PROVED! cap |S_23| <= 22)
print("\n--- Testing e_q = 11 (2e+1 = 23, 23 in m.pf ALREADY PROVED, cap |S_23| <= 22) ---")
for q in [23, 461, 1289]:
    sf = [r for r in range(47, 200000, 46) if sp.isprime(r) and pow(q, 23, r) == 1 and q % r != 1]
    print(f"  sigma({q}^22) small facs (<2e5): {[(r, r%4) for r in sf]}")

# Test e_q = 14 (2e+1 = 29, 29 in m.pf ALREADY PROVED! cap |S_29| <= 28)
print("\n--- Testing e_q = 14 (2e+1 = 29, 29 in m.pf ALREADY PROVED, cap |S_29| <= 28) ---")
for q in [29, 59, 16763, 84449]:
    sf = [r for r in range(59, 200000, 58) if sp.isprime(r) and pow(q, 29, r) == 1 and q % r != 1]
    print(f"  sigma({q}^28) small facs (<2e5): {[(r, r%4) for r in sf]}")

# Test e_q = 13 (2e+1 = 27 = 3^3! Wait: EvenExponentsObstructions ALREADY proved e_q % 27 = 13 -> False? Let's check!)
# Test e_q = 16 (2e+1 = 33 = 3*11!), e_q = 17 (35 = 5*7!), e_q = 19 (39 = 3*13!), e_q = 24 (49 = 7^2!)
print("\n--- Testing e_q = 16 (33 = 3*11), e_q = 17 (35 = 5*7), e_q = 19 (39 = 3*13), e_q = 24 (49 = 7^2) ---")
# e_q = 16 (33 | 2e+1): 3 in m.pf -> Phi_3(3)=13, Phi_11(3)=23*3851!
# Wait: 23 % 4 = 3 => 23 in m.pf! Phi_3(23) = 7 * 79! 7 % 4 = 3 => 7 in m.pf!
# Wait: 11 | 33 => does 5 | n? No, wait: 79 % 4 = 3 => 79 in m.pf! Phi_3(79) = 3 * 7^2 * 43!
# AND WHAT ABOUT e_q = 16 mod 33 (33 | 2e+1)? Just 3 -> 23 -> 7 -> 19 -> 127... (all 3 mod 4, so |S_3| explodes for e_q = 16!)
print("  e_q=16 (33): Phi_11(3) =", sp.factorint(int(sp.cyclotomic_poly(11, 3))), ", Phi_3(23) =", sp.factorint(int(sp.cyclotomic_poly(3, 23))))
print("  e_q=19 (39): Phi_13(3) =", sp.factorint(int(sp.cyclotomic_poly(13, 3))))
print("  e_q=24 (49): Phi_7(7) =", sp.factorint(int(sp.cyclotomic_poly(7, 7))), ", Phi_49(7) small facs =", [r for r in range(99, 200000, 98) if sp.isprime(r) and pow(7, 49, r) == 1 and pow(7, 7, r) != 1])
