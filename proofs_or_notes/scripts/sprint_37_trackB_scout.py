#!/usr/bin/env python3
"""
Sprint 37 Track B — Multi-front exact mathematical scout (100% int / Fraction / SymPy, ZERO float).
Probes:
  Front 1: Volet A Verrou B (EffectiveABC alone, 0 Poly = 0) — product miracle sigma(m^2)/m^2 < 2
           => A(S_u) <= 2, A(S_uv) <= 4, 2*A(S_1^{uv}) + A(S_{>=2}) <= 8,
           => 100% kill of p % 3 = 2 (p % 12 = 5) for ALL alpha >= 9 in m < p^alpha!
           => Tightening of alpha = 5, ResLockBNot3, ResLockBAlphaGe17!
  Front 2: Volet A Verrou C (EffectiveABC alone, 0 Poly = 0) — omega(d) = 3, e0 = 4 (e1=e2=2), e0 = 3 (e2 in {1,2}), e0 = 2.
  Front 3: Axe 3 unconditional (Kanold uniform exponents e_q = 6, 8, 9, 10, 11, 12, 14, 15 and congruence classes).
"""

from fractions import Fraction
import sympy as sp

print("=" * 72)
print("FRONT 1: VOLET A VERROU B — PRODUCT MIRACLE sigma(m^2)/m^2 < 2")
print("=" * 72)

# Verify exact exponents in:
# Euler-abc: (4*v)^(N+1) < K(1/N)^N * p^(alpha + N + 2)
#
# For any subset T subset S_p, let A(T) = sum_{q in T} v_p(sigma(q^{2 e_q})).
# Since prod_{q in T} sigma(q^{2e_q}) / q^{2e_q} <= sigma(m^2)/m^2 = 2 p^alpha / sigma(p^alpha) < 2,
# we have:
#   p^{A(T)} < 2 * prod_{q in T} q^{2 e_q}.
#
# Case 1 (T = S_u, q not dividing s*v => q^{e_q} | u < 2v):
#   p^{A_u} < 2 * u^2 < 8 * v^2 = (1/2) * (4*v)^2.
#   Raise to (N+1):
#   2^{N+1} * p^{(N+1) A_u} < (4*v)^{2(N+1)} < K(1/N)^{2N} * p^{2*alpha + 2*N + 4}.
#
# Case 2 (T = S_uv, q not dividing s => q^{e_q} | u*v < 2*v^2):
#   p^{A_uv} < 2 * (u*v)^2 < 8 * v^4 = (1/32) * (4*v)^4.
#   Raise to (N+1):
#   32^{N+1} * p^{(N+1) A_uv} < (4*v)^{4(N+1)} < K(1/N)^{4N} * p^{4*alpha + 4*N + 8}.
#
# Case 3 (Joint S_1^{uv} and S_{>=2}):
#   For q in S_1^{uv}: q^2 | (u*v)^2 => (q^{2*1})^2 = q^4 | (u*v)^4.
#   For q in S_{>=2}: q^{e_q - 1} | u*v and 2*e_q <= 4*(e_q - 1) => q^{2 e_q} <= (q^{e_q - 1})^4.
#   Since S_1^{uv} and S_{>=2} are disjoint:
#     (prod_{S_1^{uv}} q^4) * (prod_{S_{>=2}} q^{2 e_q})
#     <= (prod_{S_1^{uv}} q * prod_{S_{>=2}} q^{e_q - 1})^4 <= (u*v)^4 < 16 * v^8.
#   Also:
#     p^{2*A_1uv + A_ge2} = (p^{A_1uv})^2 * p^{A_ge2}
#     < (2 * prod_{S_1^{uv}} q^2)^2 * (2 * prod_{S_{>=2}} q^{2 e_q})
#     = 8 * (prod_{S_1^{uv}} q^4) * (prod_{S_{>=2}} q^{2 e_q})
#     < 128 * v^8 = (1/512) * (4*v)^8.
#   (And for S_{>=2} alone without S_1^{uv}: p^{A_ge2} < 32 * v^8 = (1/2048) * (4*v)^8!)
#   Raise to (N+1):
#   512^{N+1} * p^{(N+1)*(2*A_1uv + A_ge2)} < K(1/N)^{8N} * p^{8*alpha + 8*N + 16}.
#
# Case 4 (General S_{>=E} for E >= 2):
#   For e >= E: 2*e*(E-1) <= 2*E*(e-1)  <=>  2*e*E - 2*e <= 2*E*e - 2*E  <=>  E <= e. TRUE!
#   So (prod_{S_{>=E}} q^{2 e_q})^{E-1} <= (prod q^{e_q - 1})^{2E} <= (u*v)^{2E} < 2^{2E} * v^{4E}.
#   Thus p^{(E-1) A_{>=E}} < 2^{E-1} * 2^{2E} * v^{4E} = 2^{3E-1} * v^{4E} = 2^{-(5E+1)} * (4*v)^{4E}.
#   Raise to (N+1):
#   2^{(5E+1)(N+1)} * p^{(E-1)(N+1) A_{>=E}} < K(1/N)^{4 E N} * p^{4 E (alpha + N + 2)}.

print("--- Check Case 1 (A_u) at N = 24 (zero B increase check) ---")
for alpha in [5, 9, 13, 17, 21, 25]:
    # LHS exp: 25 * A_u, RHS exp: 2*alpha + 52
    # Need 25 * A_u - (2*alpha + 52) >= 1 (or >= alpha for uniform n bound!)
    for Au in range(1, alpha + 1):
        diff = 25 * Au - (2 * alpha + 52)
        if diff > 0:
            # p^diff < K(1/24)^48 / 2^25 => n < p^{3*alpha} < K(1/24)^{48 * 3*alpha / diff}
            exp_K = Fraction(48 * 3 * alpha, diff)
            print(f"  alpha={alpha:2d}: A_u >= {Au:2d} => p^{diff:2d} < K(1/24)^48 / 2^25 => n < K(1/24)^{float(exp_K):.2f} (<= 144? {exp_K <= 144})")
            break

print("\n--- Check Case 2 (A_uv) at N = 24 ---")
for alpha in [5, 9, 13, 17, 21]:
    for Auv in range(1, alpha + 1):
        diff = 25 * Auv - (4 * alpha + 104)
        if diff > 0:
            exp_K = Fraction(96 * 3 * alpha, diff)
            print(f"  alpha={alpha:2d}: A_uv >= {Auv:2d} => p^{diff:2d} < K(1/24)^96 / 32^25 => n < K(1/24)^{float(exp_K):.2f} (<= 144? {exp_K <= 144})")
            break

print("\n--- Check Case 3 (p % 3 = 2 => A_{>=2} = alpha) for ALL alpha >= 9 ---")
for N in [16, 24, 48, 84, 96]:
    # 2048^{N+1} * p^{(N+1)*alpha} < K(1/N)^{8N} * p^{8*alpha + 8*N + 16}
    # exponent of p: (N - 7) * alpha - (8*N + 16)
    min_alpha_pos = None
    for alpha in range(5, 100, 4):
        diff = (N - 7) * alpha - (8 * N + 16)
        if diff > 0:
            min_alpha_pos = alpha
            break
    if min_alpha_pos is not None:
        # Check worst ratio 3*alpha / diff for alpha >= min_alpha_pos:
        # diff / alpha = (N - 7) - (8*N + 16)/alpha, increasing in alpha!
        # So worst case is alpha = min_alpha_pos!
        diff_min = (N - 7) * min_alpha_pos - (8 * N + 16)
        exp_K_n = Fraction(8 * N * 3 * min_alpha_pos, diff_min)
        print(f"  N={N:2d}: kills ALL alpha >= {min_alpha_pos:2d} (p%3=2)! At alpha={min_alpha_pos}: p^{diff_min} < K(1/{N})^{8*N} / 2048^{N+1}, uniform n < K(1/{N})^{exp_K_n} (~{float(exp_K_n):.1f})")

print("\n--- Check Case 3 at N=24 for alpha >= 17 (ZERO B increase? Compare with K(1/24)^144) ---")
# Wait: at N=24, exponent of K is 8*24 = 192. Wait: for alpha >= 17:
# diff = 17*alpha - 208. At alpha=17: diff = 289 - 208 = 81.
# 3*alpha / diff = 51 / 81 = 17/27, so K^{192 * 17 / 27} = K^{120.89} <= K^{144}!!
for alpha in [13, 17, 21, 25, 29]:
    diff = 17 * alpha - 208
    exp_K = Fraction(192 * 3 * alpha, diff)
    print(f"  N=24, alpha={alpha:2d}: diff={diff:3d}, n < K(1/24)^{exp_K} (~{float(exp_K):.2f}) <= 144? {exp_K <= 144}")

print("\n--- Check Case 3 Joint (2*A_1uv + A_ge2) at N=24 and N=96 ---")
for N in [24, 96]:
    print(f"  At N={N}: (N+1)*J > 8*alpha + 8*N + 16 => J > ({8}/{N+1})*alpha + {Fraction(8*N+16, N+1)}")
    # For alpha = 9, 13, 17, 21: max allowed J = 2*A_1uv + A_ge2
    for alpha in [5, 9, 13, 17, 21, 25]:
        # find largest J with (N+1)*J <= 8*alpha + 8*N + 16
        J_max = (8 * alpha + 8 * N + 16) // (N + 1)
        print(f"    alpha={alpha:2d}: J = 2*A_1uv + A_ge2 <= {J_max}  (so A_1s >= {alpha - J_max})")

print("\n--- Check Case 4 (S_{>=E}) at alpha = 5 ---")
for E in range(2, 10):
    # Need (E-1)*5 > 4*E  <=>  5E - 5 > 4E  <=>  E > 5, i.e. E >= 6!
    # At E = 6: LHS = 5 * (N+1) * 5 = 25(N+1), RHS = 24*(5 + N + 2) = 24N + 168
    # diff = N - 143 => positive for N >= 144!
    lhs_coeff = (E - 1) * 5
    rhs_coeff = 4 * E
    if lhs_coeff > rhs_coeff:
        # (lhs_coeff - rhs_coeff) * N > rhs_coeff * 7 - lhs_coeff
        N_min = (rhs_coeff * 7 - lhs_coeff) // (lhs_coeff - rhs_coeff) + 1
        print(f"  alpha=5, E={E}: (E-1)*5={lhs_coeff} > 4*E={rhs_coeff}, kills all e_q >= {E} for N >= {N_min}")

print("\n--- Check alpha = 5: what about S_u with N=24 and S_uv with N=24? ---")
# At alpha = 5, N = 24:
# A_u >= 3: 25*3 - (10 + 52) = 13! p^13 < K(1/24)^48 / 2^25 => p^15 < K(1/24)^{720/13} = K^{55.38} << K^{144}!
# A_uv = 5: 25*5 - (20 + 104) = 1! p^1 < K(1/24)^96 / 32^25 => p^15 < K^{1440}!
# Wait: at N = 48 for A_uv = 5: 49*5 - (20 + 200) = 245 - 220 = 25 => p^25 < K(1/48)^192 => n < p^15 < K(1/48)^{115.2}!
print("  alpha=5, A_u >= 3, N=24: 25*3 - 62 = 13 => n < p^15 < K(1/24)^(720/13) < K(1/24)^56 << 3^75 K(1/24)^144!")
print("  alpha=5, A_uv = 5, N=24: 25*5 - 124 = 1 => p < K(1/24)^96 / 32^25 => n < K(1/24)^1440 (or N=48: p^25 < K(1/48)^192 => n < K(1/48)^116)")
print("  alpha=5, 2*A_1uv + A_ge2: at N=24, J <= (40+208)//25 = 9 (useless for alpha=5 since max J=10 only if all in S_1uv, already killed by A_uv=5!).")
# WAIT: What if alpha = 5 and we check J = 2*A_1uv + A_ge2 = 10? That's A_1uv = 5 => already A_uv = 5!
# What if alpha = 5 and A_1u >= 3? Covered by A_u >= 3!
# What if alpha = 5 and q in S_p has e_q = 1, q | u => q | P.u (not v, not s)!
# Wait: Can TWO primes in S_p divide P.u with (e=1, a=2)? Then A_u >= 4 >= 3 => KILLED at N=24 (0 increase in B)!
# What if ONE prime q1 in S_u has (a=2) AND ANOTHER prime q2 in S_u has (a=1)? Then A_u >= 3 => KILLED at N=24 (0 increase in B)!
# SO AT alpha = 5 (ZERO B INCREASE!):
#   Either S_u = empty, OR S_u = {q1} (a single prime with v_p <= 2), OR S_u = {q1, q2} both with v_p = 1!
#   In particular, AT MOST ONE prime in S_p has (e_q = 1 and v_p = 2)!
#   AND S_s != empty (A_uv <= 4)!

print("\n--- Check NEW lower bound on |S_p| for ResLockBNot3 (9 <= alpha, 3 not| k) ---")
# Wait: for 9 <= alpha, 3 not| k:
# Every q in S_p with e_q = 1 and q | s*v has 3*a <= alpha + ... (via Reciprocity-abc at large N!)
# Specifically, at N=96: (3*96 + 5)*a < (2*96 + 6)*k + (2*96 + 2) => 293*a < 99*alpha + 293 (since 2k = alpha + 1).
# Wait: at alpha = 9: 293*a < 891 + 293 = 1184 => a <= 4. (Wait: 4 <= (9-1)/2 = 4! Still allows a = 4 at alpha=9!)
# What about alpha = 13? 293*a < 1287 + 293 = 1580 => a <= 5. (5 + 5 + 3 = 13, still allows |S_p| = 3!)
# What about alpha = 21 (3 not| 11)? 293*a < 2079 + 293 = 2372 => a <= 8. (8 + 8 + 5 = 21, |S_p| = 3!)
# What if N -> infinity? Reciprocity-abc gives a <= (1/3)*alpha + 2/3, so 3*a <= alpha + 2!
# Wait: for alpha = 3m + 2 (like 5, 17, 29... those have 3 | k!), for 3 not| k, alpha % 6 in {1, 3} => alpha % 3 in {0, 1}!
#   If alpha = 3m + 1 (e.g. alpha = 13, 25, 37...): 3*a <= 3m + 2 => a <= m = (alpha - 1)/3!
#   WAIT A SECOND!! CHECK THAT!!
#   If alpha % 3 = 1 (i.e. alpha % 12 = 1, like alpha = 13, 25, 37, 49, ...):
#   Reciprocity-abc has asymptotic slope (2N+6)/(3N+5) * k = (2N+6)/(6N+10) * (alpha+1) = (1/3 + O(1/N)) * (alpha+1)!
#   Wait: (1/3)*(3m + 2) = m + 2/3, so if a = m + 1 = (alpha + 2)/3:
#   3*(m+1) = 3m + 3 > 3m + 2 = alpha + 1!!
#   WAIT A SECOND!! CHECK WHETHER (3N+5)*(m+1) > (2N+6)*(3m+2)/2 + (2N+2)!!
for alpha in [9, 13, 21, 25, 33, 37]:
    k = (alpha + 1) // 2
    assert k % 3 != 0
    for N in [24, 48, 96, 192]:
        # Reciprocity-abc: (3N+5)*a - ((2N+6)*k + 2N + 2)
        # Largest a with (3N+5)*a <= (2N+6)*k + 2N + 2
        a_max = ((2 * N + 6) * k + 2 * N + 2) // (3 * N + 5)
        if N in [24, 96]:
            print(f"  ResLockBNot3 alpha={alpha:2d} (mod 3 = {alpha%3}), N={N:2d}: max a for e=1, q|sv is {a_max} (3*a_max={3*a_max} vs alpha={alpha})")

print("\n" + "=" * 72)
print("FRONT 2: VOLET A VERROU C (EffectiveABC alone, 0 Poly = 0)")
print("=" * 72)
# Check omega(d) = 3, e0 = 4, Case B, (e1, e2) = (2, 2)!
# In LockCEoThreeFourTight.lean:
# q1 < q2 < q0, d.pf = {q1, q2, q0}, e0 = 4, p | Phi_9(q0) (not Phi_3(q0)).
# So Phi_3(q0) | g | d = q1^{a1} q2^{a2} q0^{a0} (with q0 not| g).
# Actually Phi_3(q0) = q0^2 + q0 + 1 = q1^{c1} * q2^{c2} with c1 >= 1, c2 >= 1, c1 <= 2*e1 = 4, c2 <= 2*e2 = 4!
# WAIT A SECOND!!
# Phi_3(q0) = q0^2 + q0 + 1 = q1^{c1} * q2^{c2} with 1 <= c1 <= 4, 1 <= c2 <= 4!!
# AND q1 < q2 < q0!!
# WAIT A MINUTE!!
# Check ABC on 1 + q0*(q0 + 1) = q1^{c1} * q2^{c2}!!
# Wait: rad(1 * q0 * (q0+1) * q1 * q2) <= q0 * (q0+1) * q1 * q2, bigger than q0^2!
# What about c1 + v_{q1}(sigma(q2^4)) <= 4 and c2 + v_{q2}(sigma(q1^4)) <= 4?
# Wait: what is the size of q0^2 + q0 + 1 = q1^{c1} q2^{c2}?
# Since e1 = e2 = 2, v_{q0}(d) <= v_{q0}(sigma(q1^4) * sigma(q2^4) * ...).
# Wait: could q0^2 | sigma(q1^4) * sigma(q2^4)?
# Actually we also have q0^8 | m^2 => q0^4 | m, and v_{q0}(d) = 2*e0 - 2*v_{q0}(v) - v_{q0}(s) <= 8.
# In Case B of e0 = 4, q0^2 + q0 + 1 = q1^{c1} q2^{c2} with c1, c2 in {1,2,3,4} and q1 < q2 < q0:
# Notice q0^2 < q1^{c1} q2^{c2} < q0^{c1 + c2}, so c1 + c2 >= 3!
# And ALSO: p = Phi_9(q0) / g_9 where g_9 | q1^{4 - c1} q2^{4 - c2}!
#Wait: check if g_9 = 1 vs g_9 > 1, and what about 3-term ABC on (q0 - 1) * Phi_3(q0) + 1 = q0^3 !!
# HOLD ON!!
#   1 + (q0 - 1) * q1^{c1} * q2^{c2} = q0^3 !!
# CHECK THE RADICAL OF 1 + (q0 - 1) * q1^{c1} * q2^{c2} = q0^3 !!
#   c = q0^3
#   rad(a*b*c) <= q0 * (q0 - 1) * q1 * q2 < q0^2 * q1 * q2!
# If q1 * q2 < q0^{1 - delta}, then rad < q0^{3 - delta}, WHICH BEATS q0^3!!
# WHEN IS q1 * q2 < q0^{1 - delta}?!
# We know q1^{c1} * q2^{c2} = q0^2 + q0 + 1 ~ q0^2!
# Case (c1, c2):
#   - If c1 >= 2 and c2 >= 2: (q1 * q2)^2 <= q1^{c1} q2^{c2} = q0^2 + q0 + 1 < 2 q0^2
#     => q1 * q2 < sqrt(2) * q0! Wait: that gives rad <= sqrt(2) q0^3 (borderline!).
#     - If c1 >= 3 and c2 >= 2 (or c1 >= 2 and c2 >= 3):
#       Wait: if c1 = 2, c2 = 3: q1^2 q2^3 ~ q0^2 => (q1 q2)^2 < q0^2 / q2 => q1 q2 < q0 / q2^{1/2}
#       Wait: q2 > q1, so q1^2 q2^3 > (q1 q2)^{5/2} (since q2 > q1 => q2^{1/2} > q1^{1/2})!
#       SO q1 * q2 < (q0^2 + q0 + 1)^{2/5} ~ q0^{4/5}!!
#       THEN rad(a*b*c) < q0^2 * q0^{4/5} = q0^{14/5} = q0^{2.8} < q0^3!!
#       **BOOM!!** 1 + (q0 - 1) q1^{c1} q2^{c2} = q0^3 KILLS c1 >= 2, c2 >= 3 IMMEDIATELY!!
#     - What about c1 = 3, c2 = 2? q1^3 q2^2 = q0^2 + q0 + 1. If q1 is tiny (e.g. q1 = 3), q2 ~ q0 / 3^{3/2}, then q1 q2 ~ q0 / sqrt(3) (borderline in q0, wait q1 <= q0^{delta}!).
#     - What about c1 = 4, c2 = 2, or c1 = 3, c2 = 3, or c1 = 4, c2 = 3, or c1 = 4, c2 = 4?
#       For (c1, c2) = (3, 3), (4, 3), (3, 4), (4, 4): (q1 q2)^3 <= q0^2 + q0 + 1 => q1 q2 < 2 q0^{2/3} => rad < 2 q0^{8/3} < q0^3!! **BOOM!!**
#     - Wait: what about the OTHER equation for e0 = 4, e1 = 2, e2 = 2:
#       Remember 1 + (q0 - 1) * sigma(q0^8) = q0^9, and sigma(q0^8) = q1^{c1} q2^{c2} * g_9 * p!
#       And g = q1^{c1} q2^{c2} * g_9 | q1^4 q2^4!
#       AND p + 1 = 2 * s * v^2, and d = q0^{a0} q1^{a1} q2^{a2} where a1 <= 4, a2 <= 4!
#       WAIT: In LockCEoThreeFourTight.lean, why wasn't (e1, e2) = (2, 2) closed? Let's check with LP!

print("Checking (e0=4, e1=2, e2=2, q1 < q2 < q0) with LP / exact inequalities:")
# Check all (c1, c2) in {1..4}^2 for 1 + (q0-1)*q1^{c1}*q2^{c2} = q0^3
# Wait: also q0^2 + q0 + 1 = q1^{c1} q2^{c2} implies q1, q2 in {3} U {1 mod 3}, and v_3(q0^2+q0+1) <= 1!
# So if q1 = 3, then c1 = 1!
for c1 in range(1, 5):
    for c2 in range(1, 5):
        # Max possible exponent of q1 * q2 in terms of q0, given c1*x1 + c2*x2 = 2 and 0 <= x1 <= x2 <= 1:
        # Maximize x1 + x2 s.t. c1*x1 + c2*x2 = 2, 0 <= x1 <= x2 <= 1.
        # Vertices:
        # 1) x1 = 0, x2 = 2/c2 (valid if c2 >= 2)
        # 2) x1 = x2 = 2/(c1 + c2) (valid if c1 + c2 >= 2)
        # 3) x2 = 1, x1 = (2 - c2)/c1 (valid if c2 <= 2 and (2 - c2)/c1 <= 1)
        pts = []
        if c2 >= 2:
            pts.append((Fraction(0), Fraction(2, c2)))
        if c1 + c2 >= 2:
            pts.append((Fraction(2, c1 + c2), Fraction(2, c1 + c2)))
        if c2 <= 2 and Fraction(2 - c2, c1) <= 1 and 2 - c2 >= 0:
            pts.append((Fraction(2 - c2, c1), Fraction(1)))
        max_sum = max(x1 + x2 for x1, x2 in pts) if pts else None
        status = "CLOSED by q0^3-abc!" if (max_sum is not None and max_sum < 1) else "OPEN"
        print(f"  (c1={c1}, c2={c2}): max(x1+x2) = {max_sum} -> {status}")

print("\n" + "=" * 72)
print("FRONT 3: AXE 3 UNCONDITIONAL — KANOLD UNIFORM EXPONENTS e_q = 6..20 & CONGRUENCES")
print("=" * 72)

def sigma_prime_pow(q, k):
    return (q**(k + 1) - 1) // (q - 1)

def factor_small_limit(val, limit=10**7):
    """Return prime factorization using sympy.factorint."""
    return sp.factorint(val)

# Test uniform e_q = c for c in [6, 8, 9, 10, 11, 12, 14, 15]:
# Recall:
# If 2c+1 = ell (prime):
#   - Every q in m.pf with q = 1 (mod ell) has ell | sigma(q^{2c}), so |S_ell| <= 2c (if ell in m.pf!).
#   - Every prime factor r != ell of sigma(q^{2c}) satisfies r = 1 (mod ell)!
# If 2c+1 = composite (e.g. 21=3*7, 25=5^2, 27=3^3, 33=3*11, 35=5*7, 39=3*13, 45=9*5, 49=7^2):
#   - Even MORE forced prime factors and smaller |S_ell|!

# Let's probe e_q = 6 (2e+1 = 13), e_q = 8 (17), e_q = 9 (19), e_q = 10 (21=3*7), e_q = 11 (23), e_q = 12 (25=5^2), e_q = 14 (29), e_q = 15 (31)!
for c in [6, 8, 9, 10, 11, 12, 14, 15]:
    m2c1 = 2 * c + 1
    fac_m = sp.factorint(m2c1)
    print(f"\n--- Uniform e_q = {c} (2e+1 = {m2c1} = {fac_m}) ---")
    if sp.isprime(m2c1):
        ell = m2c1
        val = sigma_prime_pow(ell, 2 * c)
        print(f"  ell={ell} (mod 4 = {ell%4}): sigma({ell}^{2*c}) has {len(str(val))} digits")
        if len(str(val)) <= 26:
            f = sp.factorint(val)
            print(f"  sigma({ell}^{2*c}) = {f}")
        else:
            # Find small prime factors r = 1 (mod ell) up to 10^6
            small_facs = []
            rem = val
            for r in range(2 * ell + 1, 500000, 2 * ell):
                if sp.isprime(r) and rem % r == 0:
                    while rem % r == 0:
                        rem //= r
                    small_facs.append(r)
            print(f"  small prime factors of sigma({ell}^{2*c}) up to 5e5: {small_facs}, rem prime? {sp.isprime(rem)} ({len(str(rem))} digits)")
    else:
        # Composite 2c+1: check small prime factors of Phi_d(q) for forced q!
        for d_p in fac_m:
            # Check sigma(d_p^{2c}) or Phi_{d_p}(d_p)
            phi_val = sigma_prime_pow(d_p, d_p - 1)
            print(f"  p_div={d_p}: Phi_{d_p}({d_p}) = {phi_val} = {sp.factorint(phi_val)}")
            if d_p ** 2 <= m2c1 and m2c1 % (d_p ** 2) == 0:
                phi2 = (d_p**(d_p**2) - 1) // (d_p**d_p - 1)
                if len(str(phi2)) <= 30:
                    print(f"  Phi_{d_p**2}({d_p}) = {phi2} = {sp.factorint(phi2)}")
        # Check cross cyclotomic polynomials for small primes q
        if m2c1 == 21:
            for d in [3, 7, 21]:
                val = sp.cyclotomic_poly(d, 3)
                print(f"  Phi_{d}(3) = {val} = {sp.factorint(val)}")
            for d in [3, 7, 21]:
                val = sp.cyclotomic_poly(d, 7)
                print(f"  Phi_{d}(7) = {val} = {sp.factorint(val)}")
        if m2c1 == 25:
            for d in [5, 25]:
                val = sp.cyclotomic_poly(d, 5)
                print(f"  Phi_{d}(5) = {val} = {sp.factorint(val)}")
                # For 11, 71:
            for q in [11, 71]:
                val = sp.cyclotomic_poly(5, q)
                print(f"  Phi_5({q}) = {val} = {sp.factorint(val)}")
                # Check small prime factors of Phi_25(q)
                v25 = sp.cyclotomic_poly(25, q)
                s_fac = [r for r in range(51, 200000, 50) if sp.isprime(r) and v25 % r == 0]
                print(f"  Phi_25({q}) small facs (<2e5): {s_fac}")

print("\n--- Check CONGRUENCE CLASSES e_q = r (mod M) with composite M = p1*p2 ---")
# e.g. 2e+1 divisible by:
#   3*7 = 21  (e = 10 mod 21) -> includes e = 10!
#   5*7 = 35  (e = 17 mod 35) -> includes e = 17!
#   3*11 = 33 (e = 16 mod 33) -> includes e = 16!
#   3*13 = 39 (e = 19 mod 39) -> includes e = 19!
#   5*11 = 55 (e = 27 mod 55) -> includes e = 27!
#   7*11 = 77 (e = 38 mod 77)
#   3^2*5 = 45 (already 15 | 45, killed by e = 7 mod 15!)
#   5^2 = 25 (e = 12 mod 25) -> includes e = 12!
#   7^2 = 49 (e = 24 mod 49) -> includes e = 24!
# Test if e = 10 mod 21 (i.e. 21 | 2e+1) forces 105 | n or quick contradiction!
print("Testing e = 10 mod 21 (21 | 2e+1 for all q | m):")
# From 3 | 2e+1: 3 in m.pf! (already proved in SteuerwaldExtended!)
# Then Phi_3(3)=13, Phi_7(3)=1093, Phi_21(3)=368089 divide sigma(3^{2e_3}) | 2n!
# Check mod 3, mod 5, mod 7 of 13, 1093, 368089:
for x in [13, 1093, 368089]:
    print(f"  x={x} (prime={sp.isprime(x)}): mod 3={x%3}, mod 4={x%4}, mod 5={x%5}, mod 7={x%7}")
    # If x in m.pf, then Phi_3(x), Phi_7(x) divide 2n!
    p3 = sp.cyclotomic_poly(3, x)
    p7 = sp.cyclotomic_poly(7, x)
    print(f"    Phi_3({x}) = {sp.factorint(p3)}")
    if len(str(p7)) <= 20:
        print(f"    Phi_7({x}) = {sp.factorint(p7)}")
    else:
        sf = [r for r in [3, 5, 7, 11, 13, 17, 19, 29, 43, 71] if p7 % r == 0]
        print(f"    Phi_7({x}) small div in {sf}")

print("\nTesting e = 17 mod 35 (35 | 2e+1 for all q | m):")
# From 5 | 2e+1: 5 | n (already proved in EvenExponentsTight: five_dvd_of_all_m_factorization_mod_five_eq_two)!
# Wait: could P.p = 5? If P.p = 5, 3 | (5+1)/2 => 3 in m.pf! Then Phi_5(3) = 11^2, Phi_7(3) = 1093 (1093 = 1 mod 7 -> 7 | Phi_7(1093)!!)...
# If 5 in m.pf: Phi_5(5)=11*71, Phi_7(5)=19531, Phi_35(5)=...
for q in [5, 11, 71, 19531]:
    p5 = sp.cyclotomic_poly(5, q)
    p7 = sp.cyclotomic_poly(7, q)
    print(f"  q={q} (mod 5={q%5}, mod 7={q%7}): Phi_5({q})={sp.factorint(p5) if len(str(p5))<20 else 'big'}, Phi_7({q}) mod 3={p7%3}, mod 7={p7%7}")
    if len(str(p7)) <= 16:
        print(f"    Phi_7({q}) = {sp.factorint(p7)}")
    else:
        sf = [r for r in [3, 5, 7, 11, 13, 29, 43, 71, 113, 127] if p7 % r == 0]
        print(f"    Phi_7({q}) small div: {sf}")
