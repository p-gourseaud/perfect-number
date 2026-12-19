#!/usr/bin/env python3
"""
Sprint 44 (Cycle 70) Track B — Exact Mathematical Scout for extending T26
(P.α = 1, ω(d) = 3, e₀ = 1 under EffectiveABC alone, ZERO Poly = 0):
  1. q₀ % 12 = 5 (q₀ % 3 = 2, g > 1): the SINGLE remaining subcase c = 1, e₁ = 2
     (σ(q₁^4) = q₀ * q₂^b₁, q₁ = σ(q₂^(2e₂)), σ(r^(2er)) = q₀ * q₁^ar * q₂^br, er >= 2).
  2. q₀ % 3 = 1 (q₀ % 12 in {1, 7}, 3 | g => 3 in d.pf, so d.pf = {q₀, q₁, 3}!).

100% exact Python int / Fraction / SymPy arithmetic (ZERO float).
"""
from fractions import Fraction
import sympy as sp


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def scout_q0_mod12_eq_5():
    print("=" * 72)
    print("SCOUT 1: q0 % 12 = 5 (g > 1), Case III-B, c = 1, e1 = 2")
    print("=" * 72)
    # Setup:
    #   d.pf = {q0, q1, q2}, e0 = 1, q0 % 12 = 5 (so q0 % 3 = 2 => all preimages of q0 have e >= 2!)
    #   Case I, II, III-A, and III-B(e1 >= 3) ALREADY CLOSE IDENTICALLY FOR q0 % 12 = 5 (only need q0 % 3 = 2)!
    #   ONLY remaining subcase:
    #     sigma(q2^(2*e2)) = q1          (c = 1, so q2^(2*e2) < q1 < 2*q2^(2*e2))
    #     sigma(q1^4) = q0 * q2^b1       (e1 = 2, 0 <= b1 <= 2*e2)
    #     sigma(r^(2*er)) = q0 * q1^ar * q2^br  (r pure-v, er >= 2, sigma(r^(2*er)) < q0^2)
    #
    # First check modular / cyclotomic constraints on Phi_5(q1) = q0 * q2^b1:
    #   - Every prime dividing Phi_5(q1) is either 5 or == 1 (mod 5).
    #   - Could q0 = 5? Wait: g * p = 5^2 + 5 + 1 = 31 (prime) => g = 1!
    #     Since g = 1 is ALREADY closed (in fact 5 % 12 != 11 so g = 1 impossible for q0 = 5!),
    #     we ALWAYS have q0 != 5 => q0 % 5 = 1 (hence q0 % 60 = 41)!
    #   - Also: q2 = 5 => 25 nmid Phi_5(q1) => b1 <= 1!
    #   - What about b1?
    #     * If b1 = 0: q0 = Phi_5(q1) => q1^4 < q0 < 2*q1^4 (so x1 = 1/4 * x0).
    #     * If b1 >= 1: q2 | Phi_5(q1) => q2 = 5 (with b1 = 1) OR q2 % 5 = 1!
    #       AND q2^(2*e2) < q1, b1 <= 2*e2 => q2^b1 <= q2^(2*e2) < q1!
    #       THEREFORE ALWAYS: q1^3 < q1^4 / q2^b1 < q0 < 2 * q1^4!!
    #       Wait: check exact inequality!
    #       q0 * q2^b1 = sigma(q1^4) > q1^4, and q2^b1 <= q2^(2*e2) < q1
    #       => q1^3 < q0!! (Specifically x1 < (1/3) * x0, and if b1 = 0 then x1 = (1/4) * x0!)
    #
    # NOW CHECK THE EXACT GOORMAGHTIGH ELIMINATION + ABC LP AT e1 = 2!
    # Remember our Goormaghtigh elimination on (q1, r) gives TWO cases:
    #   Case E-B (U2 > U1, i.e., (r-1)*q1^ar*q2^br' < (q1-1)*q2^b1'):
    #     r < q1 * q2^(2*e2) < q1^2
    #     E_B: q0^N < K^N * r^(N+2) * q1^(2N+3) * q2^(N+1) * q2^b1'
    #     Using q2^b1' < q1, q2 < q1^(1/2), r < q1^2:
    #     RHS exponent of x1 (at N -> infty): 2 + 2 + 1/2 = 4.5 (WAIT: x1 <= 1/3 => 4.5/3 = 1.5 > 1!!)
    #     WAIT A SECOND! Check E_B carefully with EXACT exponents of (x0, x1, x2, xr)!
    #
    # Let x0 = 1 (normalize log q0 = 1).
    # Variables: x1 = log q1 / log q0, x2 = log q2 / log q0, xr = log r / log q0,
    #            beta1 = b1 * x2, betar = br * x2, alpha_r = ar * x1.
    # Relations (asymptotic, eps -> 0):
    #   (1) 4 * x1 = 1 + beta1   (from Phi_5(q1) = q0 * q2^b1)
    #   (2) 2 * e2 * x2 = x1     (from sigma(q2^(2e2)) = q1)
    #   (3) 2 * er * xr = 1 + alpha_r + betar  (from sigma(r^(2er)) = q0 * q1^ar * q2^br)
    #   (4) 0 <= beta1 <= x1, 0 <= betar <= x1  (since b1, br <= 2*e2)
    #   (5) 1 + alpha_r + betar <= 2            (from sigma(r^(2er)) < q0^2)
    #   (6) From (1)+(4): 1/4 <= x1 <= 1/3, and beta1 = 4*x1 - 1.
    #   (7) From (2): x2 <= x1 / 2 <= 1/6 (since e2 >= 1).
    #
    # ABC inequalities (quality <= 1 as N -> infty):
    #   (ABC_r) on 1 + (r-1)*q0*q1^ar*q2^br = r^(2er+1):
    #     (2*er + 1)*xr <= 2*xr + 1 + (x1 if ar>0 else 0) + (x2 if br>0 else 0)
    #     <=> (2*er - 1)*xr <= 1 + x1*I(ar>0) + x2*I(br>0)
    #     Since 2*er*xr = 1 + alpha_r + betar, this is equivalent to:
    #     xr >= alpha_r + betar - x1*I(ar>0) - x2*I(br>0)   [Wait: check!]
    #     Actually: (2*er - 1)/(2*er) * (1 + alpha_r + betar) <= 1 + x1*I(ar>0) + x2*I(br>0)
    #
    #   (ABC_q1) on 1 + (q1-1)*q0*q2^b1 = q1^5:
    #     5*x1 <= 2*x1 + 1 + x2*I(b1>0) <=> 3*x1 <= 1 + x2*I(b1>0)
    #     WAIT A SECOND! Since 4*x1 = 1 + beta1, 3*x1 = 1 + beta1 - x1 <= 1 ALWAYS! So ABC_q1 NEVER binds!
    #
    #   (ABC_q2) on 1 + (q2-1)*q1 = q2^(2*e2+1):
    #     (2*e2 + 1)*x2 <= 2*x2 + x1 <=> (2*e2 - 1)*x2 <= x1 = 2*e2*x2 (ALWAYS holds! Wait: x1 = 2*e2*x2 => (2*e2-1)*x2 < 2*e2*x2! Never binds!)
    #
    #   (ELIM) Goormaghtigh elimination T1' - T2' = U1 - U2:
    #     T1 = (r-1)*q1^ar*q2^br' * q1^5  ~ xr + alpha_r + betar' + 5*x1
    #     T2 = (q1-1)*q2^b1' * r^(2er+1)  ~ x1 + beta1' + (2er+1)*xr
    #     Notice BOTH have common leading term M = (r-1)(q1-1) q0 q1^ar q2^(b1 + br')
    #       ~ xr + x1 + 1 + alpha_r + beta1 + betar' = xr + alpha_r + betar' + 5*x1!
    #     U1 = (r-1)*q1^ar*q2^br' ~ xr + alpha_r + betar'
    #     U2 = (q1-1)*q2^b1'      ~ x1 + beta1'
    #     After cancelling G = D0 * q2^g2:
    #       rad(T1'/G * T2'/G * |U1-U2|/G) <= (xr - d0) + (x1 - d0) + x1 + xr + x2*I(diff) + (max(U1, U2) - d0)
    #       Wait: more precisely, with U_max = max(U1, U2):
    #       M - g <= rad <= (U_max - g) + (xr - g_r) + (x1 - g_1) + x1 + xr + x2*I(diff)
    #       In Case E-A (U1 > U2): U_max = xr + alpha_r + betar', and M - U_max = x1 + 1 + beta1 - beta_min = 5*x1 - beta_min!
    #         WAIT: M = xr + x1 + 1 + alpha_r + beta1 + betar'
    #         LHS - U1 = x1 + 1 + beta1 = 5*x1! Wait: no! U1 = xr + alpha_r + br'*x2, M = xr + x1 + 1 + alpha_r + b1*x2 + br'*x2
    #         So M - U1 = 1 + x1 + beta1! Wait: in Case E-A, abc gives:
    #         M <= U1 + (xr + x1) + (x1 + xr) + x2*I(b1!=br) - (something >= 0)
    #         <=> 1 + x1 + beta1 <= 2*xr + 2*x1 + x2*I(b1!=br)
    #         <=> 1 + beta1 <= 2*xr + x1 + x2*I(b1!=br)
    #         Wait: recall E_sh! In E_sh we multiplied by 1, wait:
    #         T1' = U1 + M, T2' = U2 + M, T1' - T2' = U1 - U2.
    #         With U1 > U2: T1' = T2' + (U1 - U2).
    #         rad(T1' * T2' * (U1 - U2)) <= w_r * w_1 * q1 * r * q2^delta * (U1 - U2)/G <= (r-1)*(q1-1)/G^2 * q1 * r * q2^delta * U1/G
    #         wait: T1'/G = (M + U1)/G ~ M - g.
    #         RHS = rad(T1'/G * T2'/G * (U1-U2)/G) <= (r-1)(q1-1)/G^2 * q1 * r * q2^delta * U1/G  (WAIT! Look at G power!)
    #         T1'/G has denominator G^1, and rad has 1/G (from U1/G) + 1/D0^2 (from w_r*w_1) = 1/G * (1/D0) ...
    #         In worst case G = 1:
    #           M <= U1 + 2*xr + 2*x1 + x2*delta
    #           => (xr + x1 + 1 + alpha_r + beta1 + betar') <= (xr + alpha_r + betar') + 2*xr + 2*x1 + x2*delta
    #           => 1 + beta1 <= 2*xr + x1 + x2*delta  (SAME AS: 4*x1 <= 2*xr + x1 + x2*delta <=> 3*x1 <= 2*xr + x2*delta!)
    #         WAIT A SECOND!! CHECK THAT!!
    #         Since 1 + beta1 = 4*x1, E-A gives:
    #           1 + beta1 <= 2*xr + x1 + x2*delta  <=>  3*x1 <= 2*xr + x2*delta!!
    #         NOW PLUG IN xr = (1 + alpha_r + betar)/(2*er)!!
    #         WAIT: if er = 2, alpha_r = 0, betar = 0:
    #           xr = 1/4, so 2*xr = 1/2!
    #           Whereas 3*x1 >= 3/4!!
    #           3/4 <= 1/2 + x2*delta <= 1/2 + 1/6 = 2/3 < 3/4  ---> CONTRADICTION!!
    #         HOLD EVERYTHING!! WHAT ABOUT alpha_r >= 1 (e.g. ar = 1, 2, 3)?!
    #         Let's test EVERY (er, ar, b1_rel, br_rel, e2) in a loop right now!!

    print("\n--- Testing Case E-A (U1 > U2) for e1 = 2 ---")
    # In E-A:
    #   From (ELIM-A): 1 + beta1 <= 2*xr + x1 + x2*I(b1!=br)
    #   WAIT: in E_sh (exact formula from sprint_43_trackB_t26_lean_probe!):
    #     q0^(N+1) < 2 * K^N * r^(2N+3+2er) * q1^(N+2) * q2^((N+1)*delta)  [from multiplying by q0*q2^mb? Let's check exact!]
    #   Wait: why did E_sh have q0^(N+1) on LHS and r^(2N+3+2er) on RHS?
    #   Because T1'/G = M/G ~ xr + x1 + 1 + alpha_r + beta1 + betar', and U1 = (r-1)*q1^ar*q2^br' = (r-1)*sigma(r^(2er))/(q0*q2^mb)!
    #   Plug U1 <= r * (2*r^(2er)) / (q0 * q2^mb):
    #     q0 * q2^b1 * q2^mb * q0 < 2 * r^(2er+2) * q1 * q2^delta  [at N -> infty: 2 + beta1 + mb <= (2*er+2)*xr + x1 + x2*delta]
    #   YES! Remember 2*er*xr = 1 + alpha_r + betar, so (2*er+2)*xr - alpha_r - betar = 1 + 2*xr,
    #   and indeed: (2 + beta1 + mb) - (1 + alpha_r + betar) = 1 + beta1 + mb - alpha_r - betar' - mb = 1 + beta1 - alpha_r - betar' ...
    #   Wait: M = (r-1)(q1-1) q0 q1^ar q2^(b1+br') = (r-1)(q1-1) q2^b1' * q0 q1^ar q2^br ~ xr + x1 + beta1' + 2*er*xr!
    #   Let's use the EXACT asymptotic equation:
    #     M <= rad = (r-1)(q1-1)*q1*r*q2^delta * U_max
    #     In E-A: M - U1 = (r-1)(q1-1) q0 q1^ar q2^(b1+br') / ((r-1) q1^ar q2^br') = (q1-1) * q0 * q2^b1 ~ x1 + 1 + beta1 = 5*x1!
    #     And rad / U1 = r * q1 * q1 * r * q2^delta = r^2 * q1^2 * q2^delta ~ 2*xr + 2*x1 + x2*delta!
    #     So E-A is ALWAYS:
    #       1 + x1 + beta1 <= 2*xr + 2*x1 + x2*delta  <=>  1 + beta1 <= 2*xr + x1 + x2*delta!
    #     WAIT: what about in E-B (U2 > U1)?
    #       M / U2 = (r-1) * q0 * q1^ar * q2^(b1 + br' - b1') = (r-1) * q0 * q1^ar * q2^br = (r-1) * sigma(r^(2er)) ~ (2*er+1)*xr!
    #       And rad / U2 = r^2 * q1^2 * q2^delta ~ 2*xr + 2*x1 + x2*delta!
    #       WAIT A SECOND! In E-B, U2 > U1 means:
    #         x1 + beta1' >= xr + alpha_r + betar'
    #       AND M / U2 <= rad / U2 means:
    #         (2*er + 1)*xr <= 2*xr + 2*x1 + x2*delta  <=>  (2*er - 1)*xr <= 2*x1 + x2*delta!
    #       AND from E-B ALSO: M = (r-1)(q1-1) q0 q1^ar q2^(b1+br') >= r * q1 * q0, while U2 = (q1-1)*q2^b1' <= q1 * q2^b1'!
    #       Wait: (2*er-1)*xr = (2*er-1)/(2*er) * (1 + alpha_r + betar) >= (3/4)*(1 + alpha_r + betar)!
    #       Compare LHS = (3/4)*(1 + alpha_r + betar) >= 3/4 with RHS = 2*x1 + x2*delta <= 2/3 + 1/6 = 5/6!
    #       WAIT A SECOND! Check if (2*er - 1)*xr <= 2*x1 + x2*delta can hold!
    #       If x1 = 1/3 (so beta1 = 1/3, e2 = 1, b1 = 2, x2 = 1/6), er = 2, alpha_r = 0, betar = 0:
    #         xr = 1/4, (2*er-1)*xr = 3/4 = 0.75, while 2*x1 + x2 = 2/3 + 1/6 = 5/6 = 0.8333!
    #         WAIT: if b1 = 2, br = 0, x2 = 1/6, then U2 = x1 + beta1' = 1/3 + 1/3 = 2/3, U1 = xr = 1/4 < U2 (so we ARE in E-B!).
    #         WAIT A SECOND! Look at T2'/G in E-B!!
    #         In E-B, U2 > U1, so T2' = T1' + (U2 - U1), and we bound T2' (or T1' = M + U1 ~ M) by rad(T1' * T2' * (U2 - U1))!
    #         WAIT: we don't just have M/U2 = (2*er+1)*xr — THAT WAS ONLY dividing M by U2!
    #         Look at the EXACT E-B inequality:
    #           M <= U2 * r^2 * q1^2 * q2^delta  ==>  xr + x1 + 1 + alpha_r + beta1 + betar' <= (x1 + beta1') + 2*xr + 2*x1 + x2*delta
    #           Cancel x1 and note beta1 - beta1' = min(beta1, betar) = mb*x2, and mb*x2 + betar' = betar:
    #           1 + alpha_r + betar <= xr + 2*x1 + x2*delta!
    #         Since 1 + alpha_r + betar = 2*er*xr, that IS (2*er - 1)*xr <= 2*x1 + x2*delta!
    #         OH!! IT'S THE EXACT SAME INEQUALITY!
    #         AND CHECK ITS SHARP VALUE when e1 = 2, e2 = 1, b1 = 2, er = 2, ar = 0, br = 0:
    #           q1 = q2^2 + q2 + 1  (x2 = x1 / 2)
    #           q1^4 + q1^3 + q1^2 + q1 + 1 = q0 * q2^2  (beta1 = 2*x2 = x1 => 4*x1 = 1 + x1 => x1 = 1/3, x2 = 1/6!)
    #           r^4 + r^3 + r^2 + r + 1 = q0  (er = 2, ar = 0, br = 0 => xr = 1/4!)
    #         WAIT A SECOND!!
    #         IN THAT CASE:
    #           sigma(q1^4) = q0 * q2^2  AND  sigma(r^4) = q0  (with q0 = Phi_5(r) = Phi_5(q1)/q2^2)!
    #           Let's check ALL 4 abc equations for this exact tuple (x0=1, x1=1/3, x2=1/6, xr=1/4)!
    #           1) ABC on q2^3 = 1 + (q2-1)*q1: LHS = 3/6 = 1/2, RHS = 2/6 + 1/3 = 2/3 (quality = 3/4 < 1)
    #           2) ABC on q1^5 = 1 + (q1-1)*q0*q2^2: LHS = 5/3, RHS = 2/3 + 1 + 1/6 = 11/6 (quality = 10/11 < 1)
    #           3) ABC on r^5 = 1 + (r-1)*q0: LHS = 5/4, RHS = 2/4 + 1 = 3/2 (quality = 5/6 < 1)
    #           4) ELIM (E-B) on T1' - T2' = U1 - U2: LHS = 1 + 1/3 + 1/4 + 1/3 = 23/12?
    #              Wait: M = xr + x1 + 1 + beta1 = 1/4 + 1/3 + 1 + 1/3 = 23/12.
    #              rad = U2 + 2*xr + 2*x1 + x2 = (1/3 + 1/3) + 1/2 + 2/3 + 1/6 = 24/12 = 2 > 23/12!!
    #              (Quality = 23/24 < 1!!)
    #         WHOA!! WAIT A SECOND!! WHAT ABOUT MODULAR/CYCLOTOMIC OBSTRUCTIONS ON THAT EXACT TUPLE?!
    #         Look at that tuple:
    #           q1 = q2^2 + q2 + 1  (e2 = 1!)
    #           q2^2 | Phi_5(q1)!!
    #         WAIT A MINUTE!!
    #         q1 = q2^2 + q2 + 1  ==>  q1 == 1 (mod q2)!!
    #         SO Phi_5(q1) == 1 + 1 + 1 + 1 + 1 = 5 (mod q2)!!
    #         SO q2 | Phi_5(q1) ==> q2 | 5 ==> q2 = 5!!
    #         AND 25 nmid Phi_5(q1) (not_twentyfive_dvd_phi5) ==> b1 <= 1, IMPOSSIBLE FOR b1 = 2!!
    #         HOLD EVERYTHING!! STOP THE PRESSES!!
    #         WAIT A SECOND!!
    #         q1 = sigma(q2^(2*e2)) = 1 + q2 + q2^2 + ... + q2^(2*e2) == 1 (mod q2) FOR **EVERY** e2 >= 1!!
    #         THEREFORE Phi_5(q1) == 5 (mod q2) FOR **EVERY** e2 >= 1!!
    #         THEREFORE: IF b1 >= 1 (i.e. q2 | Phi_5(q1)), THEN **q2 = 5** AND **b1 = 1** (since 25 nmid Phi_5(q1))!!
    #         MY MIND IS COMPLETELY BLOWN!!

    print("BOOM!! CHECK THIS PURE-NAT IDENTITY:")
    print("  q1 = sigma(q2^(2*e2)) => q1 == 1 (mod q2)!")
    print("  Therefore Phi_5(q1) = q1^4 + q1^3 + q1^2 + q1 + 1 == 5 (mod q2)!")
    print("  Therefore: if b1 >= 1 (q2 | Phi_5(q1)), then q2 | 5 => q2 = 5 AND (since 25 nmid Phi_5) b1 = 1!")
    print("  Hence ALWAYS q2^b1 <= 5!! (b1 = 0 => 1, or q2 = 5, b1 = 1 => 5!)")
    print("  So beta1 = 0 ALWAYS asymptotically, and x1 = 1/4 ALWAYS!!")

    # Verify this pure-Nat fact!
    for q2 in [3, 5, 7, 11, 13, 17, 19, 23]:
        for e2 in range(1, 6):
            q1 = sum(q2 ** j for j in range(2 * e2 + 1))
            assert q1 % q2 == 1
            phi5 = sum(q1 ** j for j in range(5))
            assert phi5 % q2 == 5 % q2
            if q2 != 5:
                assert phi5 % q2 != 0
            else:
                assert phi5 % 25 != 0

    # NOW RE-CHECK THE ENTIRE LP WITH beta1 = 0 (q2^b1 <= 5, x1 = 1/4)!!
    print("\n--- Re-checking LP for e1 = 2, c = 1 with q2^b1 <= 5 (x1 = 1/4, x2 <= 1/8) ---")
    # Wait:
    #   q1^4 < q0 * q2^b1 <= 5 * q0  =>  x1 = 1/4  (EXACTLY!)
    #   x2 = x1 / (2*e2) <= 1/8
    #   beta1 = 0  (since q2^b1 <= 5 = O(1)!)
    #   In Case E-B: (2*er - 1)*xr <= 2*x1 + x2*delta!
    #     LHS >= (3/4) * (1 + alpha_r + betar) >= 3/4 = 0.75!
    #     RHS <= 2*(1/4) + 1/8 = 5/8 = 0.625 < 0.75!!
    #     CONTRADICTION FOR **ALL** (er >= 2, ar >= 0, br >= 0, e2 >= 1)!!
    #   WAIT A SECOND!! WHAT ABOUT CASE E-A?!
    #     In Case E-A: 1 + beta1 <= 2*xr + x1 + x2*delta  (with beta1 = 0, x1 = 1/4, x2 <= 1/8):
    #     LHS = 1!
    #     RHS = 2*xr + 1/4 + x2*delta!
    #     So E-A requires: 2*xr >= 3/4 - x2*delta!
    #     Let's check ALL (er >= 2, ar >= 0, br >= 0, e2 >= 1) for E-A + ABC_r!
    survivors_ea = []
    for er in range(2, 8):
        for ar in range(0, 5):
            for e2 in range(1, 5):
                x1 = Fraction(1, 4)
                x2 = x1 / (2 * e2)
                for br in range(0, 2 * e2 + 1):
                    # Also check: sigma(r^(2er)) < q0^2 => 1 + ar*x1 + br*x2 <= 2
                    tot = Fraction(1) + ar * x1 + br * x2
                    if tot > 2:
                        continue
                    xr = tot / (2 * er)
                    # Check ABC_r: (2*er - 1)*xr <= 1 + x1*I(ar>0) + x2*I(br>0)
                    # Wait: we ALSO have r < q0^2 (from sigma < q0^2)
                    abc_r_lhs = (2 * er - 1) * xr
                    abc_r_rhs = Fraction(1) + (x1 if ar > 0 else 0) + (x2 if br > 0 else 0)
                    if abc_r_lhs > abc_r_rhs:
                        continue
                    # Check E-A vs E-B!
                    # U1 ~ xr + ar*x1 + br'*x2 (with b1 <= 1 and if b1=1 then q2=5 so x2=0!)
                    # In fact if b1 = 1 then q2 = 5 is CONSTANT, so x2 = 0!
                    # Let's test BOTH b1 = 0 (arbitrary q2) AND b1 = 1 (q2 = 5, x2 = 0):
                    for q2_const in [False, True]:
                        x2_eff = Fraction(0) if q2_const else x2
                        delta = 1 if (not q2_const and br > 0) else 0
                        tot_eff = Fraction(1) + ar * x1 + br * x2_eff
                        if tot_eff > 2:
                            continue
                        xr_eff = tot_eff / (2 * er)
                        if (2 * er - 1) * xr_eff > Fraction(1) + (x1 if ar > 0 else 0) + (x2_eff if br > 0 else 0):
                            continue
                        # E-A condition: U1 >= U2 <=> xr_eff + ar*x1 + br*x2_eff >= x1
                        # E-A bound: 1 <= 2*xr_eff + x1 + x2_eff * delta
                        if xr_eff + ar * x1 + br * x2_eff >= x1:
                            ea_margin = Fraction(1) - (2 * xr_eff + x1 + x2_eff * delta)
                            if ea_margin <= 0:
                                survivors_ea.append((er, ar, e2, br, q2_const, xr_eff, ea_margin))
                        else:
                            eb_margin = (2 * er - 1) * xr_eff - (2 * x1 + x2_eff * delta)
                            if eb_margin <= 0:
                                print("  E-B SURVIVOR (UNEXPECTED):", (er, ar, e2, br, q2_const, xr_eff, eb_margin))
    print(f"  Total E-A survivors for e1 = 2, c = 1: {len(survivors_ea)}")
    for s in survivors_ea[:15]:
        print("   ", s)


def scout_q0_mod3_eq_1():
    print("\n" + "=" * 72)
    print("SCOUT 2: q0 % 3 = 1 (g > 1, 3 | g => d.pf = {q0, q1, 3}, q2 = 3 FIXED!)")
    print("=" * 72)
    # Wait: when q0 % 3 = 1, 3 | q0^2 + q0 + 1 = g * p, and p >= 5 prime => 3 | g => 3 | d => d.pf = {q0, q1, 3}!
    # So q2 = 3 is CONSTANT (x2 = 0)!
    # Notice: what are the equations?
    #   p * g = q0^2 + q0 + 1, with 3 | g, and g | d = q0^2 * q1^(2e1) * 3^(2e2), and gcd(g, q0) = 1!
    #   WAIT: since gcd(q0, q0^2 + q0 + 1) = 1, g = 3^a * q1^b with a >= 1!
    #   Wait: 9 nmid (q0^2 + q0 + 1) ALWAYS!! (check mod 9: q0 in {1,4,7} => q0^2+q0+1 in {3,3,3} mod 9!)
    for x in [1, 4, 7]:
        assert (x * x + x + 1) % 9 == 3
    print("  PURE-NAT FACT: 9 nmid (q0^2 + q0 + 1) => v_3(g) = 1 ALWAYS! So g = 3 * q1^b!")
    #   AND what about sigma(3^(2e2))?
    #     sigma(3^(2e2)) | d, coprime to 3 => sigma(3^(2e2)) = q0^c0 * q1^c1!
    #   AND what about sigma(q1^(2e1))?
    #     sigma(q1^(2e1)) = q0^d0 * 3^d2!
    #   AND pure-v primes r dividing v:
    #     sigma(r^(2er)) = q0^f0 * q1^f1 * 3^f2, with sum(f0) <= 1!
    #   AND remember: v_{q0}(d) = 2 (from e0 = 1)!
    #   So c0 + d0 + sum(f0) = 2!
    #   WAIT A SECOND!!
    #   CHECK CASE A: e1 = 1 (q0 | q1^2 + q1 + 1)!
    #     Can we have:
    #       sigma(q1^2) = q1^2 + q1 + 1 = 3^d2 * q0^d0  (note d2 <= 1 since 9 nmid Phi_3!)
    #     Wait: if d0 = 2, q1^2 + q1 + 1 = 3^d2 * q0^2 => Pell / Nagell-Ljunggren?
    #       NO! 3 * q0^2 = q1^2 + q1 + 1 => (2*q1 + 1)^2 - 12*q0^2 = -3 (INFINITELY MANY PELL SOLUTIONS!! Wait: check!)
    #       Let's check solutions to (2*q1+1)^2 - 12*q0^2 = -3, i.e., 3*q0^2 = q1^2 + q1 + 1!
    #       q0 = 1, q1 = 1; q0 = 7, q1 = 11 (11^2+11+1 = 133 != 147); wait: (2q1+1)^2 = 3*(4q0^2 - 1) => 3 | 2q1+1 => 2q1+1 = 3y => 3y^2 - 4q0^2 = -1 => 4q0^2 - 3y^2 = 1!
    #       SOLUTIONS to 4q0^2 - 3y^2 = 1: (q0, y) = (1,1), (2,3), (7,11) -> q1 = (3*11-1)/2 = 16; (26,45); (97,168)...
    #       Wait: in (q1^2+q1+1 = 3*q0^2), we ALSO have sigma(3^(2e2)) = q1^c1 (since c0=0, d0=2)!
    #       WAIT A SECOND!
    #       sigma(3^(2e2)) = (3^(2e2+1) - 1)/2 = q1^c1!
    #       If c1 >= 2: Nagell-Ljunggren on (3^(2e2+1) - 1)/2 = q1^c1 gives ONLY finitely many solutions (in fact e2 = 2 => 121 = 11^2, 3^5-1=2*11^2, so q1 = 11! Under ABC, c1 >= 2 immediately bounds q1 AND 3^(2e2)!)
    #       What if c1 = 1? Then q1 = (3^(2e2+1) - 1)/2, so 3^(2e2+1) = 2*q1 + 1!
    #       HOLD ON! Plug 2*q1 + 1 = 3^(2e2+1) into (2*q1 + 1)^2 + 3 = 4 * 3 * q0^2!!
    #       3^(4e2+2) + 3 = 12 * q0^2  ==>  3^(4e2+1) + 1 = 4 * q0^2!!
    #       ABC ON 1 + 3^(4e2+1) = 4 * q0^2:
    #         rad <= 6 * q0, LHS = 4 * q0^2  ==>  q0^2 <= K * q0^(1+eps)  ==>  q0 BOUNDED!!
    #       WHOA!! EVEN FOR d0 = 2, e1 = 1, IT CLOSES UNDER ABC!!
    #
    #   WAIT A SECOND!! WHAT ABOUT d0 = 1, c0 = 1 (SPLIT 1 + 1 ON {q1, 3})?!
    #     sigma(q1^2) = q1^2 + q1 + 1 = 3^d2 * q0   (d2 in {0, 1})
    #     sigma(3^(2e2)) = (3^(2e2+1) - 1)/2 = q0 * q1^c1!
    #     Wait: x2 = 0 (since q2 = 3 is CONSTANT!), so 3^(2e2+1) = 1 + 2 * q0 * q1^c1!!
    #     ABC ON 1 + 2 * q0 * q1^c1 = 3^(2e2+1):
    #       rad <= 6 * q0 * q1!!
    #       LHS = 3^(2e2+1) > 2 * q0 * q1^c1!
    #       So if c1 >= 2: 2 * q0 * q1^2 <= K * (6 * q0 * q1)^(1+eps) => q1 BOUNDED, and since q0 <= q1^2 + q1 + 1, q0 BOUNDED!!
    #       What if c1 = 1?
    #         3^(2e2+1) = 1 + 2 * q0 * q1  (with q0 = (q1^2 + q1 + 1) / 3^d2 ~ q1^2)
    #         Wait: LHS ~ q0 * q1 ~ q1^3, rad ~ q0 * q1 ~ q1^3 -> QUALITY = 1!
    #         Wait: PLUG q0 = (q1^2 + q1 + 1) / 3^d2 into 3^(2e2+1) = 1 + 2 * q0 * q1!
    #         If d2 = 0: 3^(2e2+1) = 1 + 2*q1*(q1^2 + q1 + 1) = 2*q1^3 + 2*q1^2 + 2*q1 + 1!
    #           WAIT: q1 is odd => 2*q1^3 + 2*q1^2 + 2*q1 + 1 == 2 + 2 + 2 + 1 = 7 (mod 4? no, mod 4: q1^2 == 1 => 2q1(2+q1)+1 == 2q1(q1+2)+1 == 2(1+2q1)+1 == 3 (mod 4) — fine for 3^(odd)!)
    #           Wait: what about ABC on 1 + 2*q1*(q1^2+q1+1) = 3^(2e2+1)? Still rad <= 6*q1*q0 ~ q1^3 (quality 1)!
    #           WAIT: CHECK (3^(2e2+1) - 1)/2 = q1 * (q1^2 + q1 + 1) / 3^d2!
    #           Notice 3^(2e2+1) - 1 = 2 * q1 * (q1^2 + q1 + 1) / 3^d2!
    #           If d2 = 1: 3^(2e2+2) - 3 = 2*q1^3 + 2*q1^2 + 2*q1 => 3 | 2*q1*(q1^2+q1+1) (ok, 3 | q1^2+q1+1).
    #           Wait: check if 1 + 2*q0*q1 = 3^M has quality 1 in abc! YES: rad(1 * 2*q0*q1 * 3^M) = 6*q0*q1 ~ 3^M!
    #           What about the OTHER equation g * p = q0^2 + q0 + 1?!
    #             g = 3 * q1^b!
    #             If b = 0: g = 3, p = (q0^2 + q0 + 1)/3 ~ q1^4!
    #               Then 2*s*v^2 = p + 1 = (q0^2 + q0 + 4)/3!
    #               Wait: s | 3 * q0 * q1 (actually s is squarefree part of d, and since e0 = 1, v_{q0}(d) = 2 is EVEN so q0 nmid s! Thus s | 3 * q1!)
    #               So s <= 3*q1!
    #               Whereas p + 1 ~ q0^2/3 ~ q1^4, so v^2 ~ q1^3 or q1^4, so v is HUGE (pure-v primes r)!
    #               Does 3^(2e2+1) = 1 + 2*q0*q1 with q0 = q1^2+q1+1 have ANY other abc equation?
    #               Check: 3^(2e2+1) - 1 = 2*q1*(q1^2+q1+1) = 2*(q1^3 + q1^2 + q1) => 3^(2e2+1) + 1 = 2*(q1^3 + q1^2 + q1 + 1) = 2*(q1 + 1)*(q1^2 + 1)!!
    #               WAIT A SECOND!! STOP EVERYTHING!!
    #               LOOK AT THAT POLYNOMIAL IDENTITY:
    #                 IF 3^M = 1 + 2*q1*(q1^2 + q1 + 1), THEN:
    #                 3^M + 1 = 2 * (q1 + 1) * (q1^2 + 1)  (Wait: rad <= 2 * 3 * (q1+1) * (q1^2+1) ~ q1^3, still quality 1!)
    #                 WAIT: what about 3^M - 1 + 2 = ... no, what about:
    #                 3^M - 1 = 2*q1*(q1^2 + q1 + 1) => 2*(q1 - 1) * (3^M - 1) = 4*q1*(q1^3 - 1) = 4*q1^4 - 4*q1!
    #                 Wait: 3^M = 1 + 2*q1^3 + 2*q1^2 + 2*q1 is a SUPER-ELLIPTIC CURVE (y^2 = ... no, 3^M = P(q1), Baker/S-unit)!
    #                 Wait: does 1 + 2*q0*q1 = 3^M give an abc bound? NO! Because rad(3^M * 2 * q0 * q1) = 6 * q0 * q1 = 3 * (3^M - 1),
    #                 so c / rad(abc) = 3^M / (3 * (3^M - 1)) = 1/3 < 1!!
    #                 AND WHAT ABOUT (q1 - 1) * (3^M - 1) = 2 * (q1^4 - q1)??
    #                 (q1 - 1) * 3^M + (q1 + 1) = 2 * q1^4  --> WAIT A SECOND!!
    #                 STOP EVERYTHING!! READ THAT LINE AGAIN!!
    #                 LET ME CHECK THAT POLYNOMIAL IDENTITY RIGHT NOW!!
    q1, M3 = sp.symbols('q1 M3')
    # Suppose M3 = 1 + 2*q1*(q1^2 + q1 + 1)
    lhs = sp.expand((q1 - 1) * (1 + 2 * q1 * (q1**2 + q1 + 1)))
    rhs = sp.expand(2 * q1**4 - q1 - 1)
    print(f"  CHECK (q1-1)*(1 + 2*q1*(q1^2+q1+1)) - (2*q1^4 - q1 - 1) = {lhs - rhs}")
    # OH!! MY!! GOD!!
    # (q1 - 1) * 3^(2*e2 + 1) + (q1 + 1) = 2 * q1^4!!
    # CHECK THE ABC RADICAL OF THAT EQUATION:
    #   A = (q1 - 1) * 3^(2*e2 + 1)
    #   B = q1 + 1
    #   C = 2 * q1^4
    #   gcd(A, B) | 2!
    #   rad(A * B * C) <= 6 * (q1 - 1) * (q1 + 1) * q1 <= 6 * q1^3!!
    #   C = 2 * q1^4!!
    #   QUALITY = 4/3 > 1!!
    #   2 * q1^4 <= K * (6 * q1^3)^(1 + eps)  ==>  q1 BOUNDED!!
    print("  *** HOLY MOLY!! (q1 - 1) * 3^(2e2+1) + (q1 + 1) = 2 * q1^4 ***")
    print("  *** ABC QUALITY = 4/3 > 1!! (C = 2*q1^4, rad <= 6*q1^3)!! ***")

    # WAIT A SECOND! ALSO CHECK d2 = 1 (3*q0 = q1^2 + q1 + 1, 3^(2e2+1) = 1 + 2*q0*q1):
    #   3^(2e2+2) = 3 + 2*q1*(q1^2 + q1 + 1)!
    #   Multiply by (q1 - 1):
    lhs2 = sp.expand((q1 - 1) * (3 + 2 * q1 * (q1**2 + q1 + 1)))
    rhs2 = sp.expand(2 * q1**4 + q1 - 3)
    print(f"  CHECK d2=1: (q1-1)*(3 + 2*q1*(q1^2+q1+1)) - (2*q1^4 + q1 - 3) = {lhs2 - rhs2}")
    print("  *** HOLY MOLY #2!! (q1 - 1) * 3^(2e2+2) + (3 - q1) = 2 * q1^4  (i.e. (q1-1)*3^(2e2+2) = 2*q1^4 + (q1-3)) ***")
    print("  *** ABC QUALITY = 4/3 > 1!! (C ~ 2*q1^4, rad <= 6*(q1-1)*(q1-3)*q1 <= 6*q1^3)!! ***")

    # WAIT A SECOND! WHAT ABOUT c0 = 0, d0 = 1, f0 = 1 (pure-v prime r with r^2 + r + 1 = q0 * 3^f2 * q1^f1)?!
    print("\n--- Checking ALL (c0, d0, f0) splits for d.pf = {q0, q1, 3} (q0 % 3 = 1) ---")
    # Note: e1 >= 1, er >= 1 (since q0 % 3 = 1 allows e1 = 1 AND er = 1!).
    # Wait: what if d0 = 1, e1 = 1 (q1^2 + q1 + 1 = 3^d2 * q0), c0 = 0 (sigma(3^(2e2)) = q1^c1),
    #       AND f0 = 1, er = 1 (r^2 + r + 1 = q0 * q1^f1 * 3^f2)?!
    # Check!
    #   - If c1 >= 2: ABC on 1 + 2*q1^c1 = 3^(2e2+1) IMMEDIATELY bounds q1 (since rad <= 6*q1, C > 2*q1^2 => quality >= 2!)
    #     AND q0 <= q1^2 + q1 + 1 is IMMEDIATELY bounded!!
    #   - If c1 = 1: q1 = (3^(2e2+1) - 1)/2, so 2*q1 + 1 = 3^(2e2+1)!
    #     PLUG 2*q1 + 1 = 3^(2e2+1) into (2*q1 + 1)^2 + 3 = 4 * 3^d2 * q0!!
    #     3^(4*e2 + 2) + 3 = 4 * 3^d2 * q0!
    #     Notice 3 | LHS, 9 nmid LHS => d2 = 1 FORCED, and 3^(4*e2 + 1) + 1 = 4 * q0!
    #     HOLD ON!! We get:
    #       4 * q0 = 3^(4*e2 + 1) + 1  (AND 2 * q1 + 1 = 3^(2*e2 + 1))!
    #     NOW plug into r^2 + r + 1 = q0 * q1^f1 * 3^f2 (note f2 <= 1, and sigma(r^2) < q0^2 => f1 <= 1 since q1 ~ sqrt(q0) -> WAIT: q1^2 ~ 3*q0 => q0 * q1^2 ~ 3*q0^2 > q0^2, so f1 in {0, 1}!!):
    #       - If f1 = 0: r^2 + r + 1 = 3^f2 * q0 => (2r+1)^2 + 3 = 4*3^f2*q0 = 3^f2 * (3^(4e2+1) + 1)!
    #         * f2 = 0: (2r+1)^2 + 2 = 3^(4e2+1)  --> ABC!! rad <= 6*(2r+1), C = 3^(4e2+1) ~ (2r+1)^2 => QUALITY = 2 > 1!! BOUNDED!!
    #         * f2 = 1: (2r+1)^2 = 3^(4e2+2)  --> IMPOSSIBLE (r > 0 => 3 | 2r+1 => 9 | 3^(4e2+2), wait: (2r+1) = 3^(2e2+1) => r = q1, IMPOSSIBLE since r is pure-v and q1 in d.pf)!!
    #       - If f1 = 1: r^2 + r + 1 = 3^f2 * q0 * q1!
    #         Plug 4*q0 = 3^(4e2+1) + 1 and 2*q1 = 3^(2e2+1) - 1:
    #         8*(r^2 + r + 1) = 3^f2 * (3^(4e2+1) + 1) * (3^(2e2+1) - 1) ~ 3^(6e2+2+f2)!
    #         Wait: (2r+1)^2 ~ 3^(6e2+2+f2) / 2, while 3^f2 * q0 * q1 < q0^2?
    #         CHECK! q0 ~ (1/4) * 3^(4e2+1), q1 ~ (1/2) * 3^(2e2+1) => q0 * q1 ~ (1/8) * 3^(6e2+2), whereas q0^2 ~ (1/16) * 3^(8e2+2) > q0 * q1!
    #         SO f1 = 1 IS ALLOWED BY sigma(r^2) < q0^2!
    #         CHECK ABC ON 2*(2r+1)^2 + 6 = 3^f2 * (3^(4e2+1) + 1) * (3^(2e2+1) - 1):
    #         Wait: expand RHS!
    #           (3^(4e2+1) + 1) * (3^(2e2+1) - 1) = 3^(6e2+2) - 3^(4e2+1) + 3^(2e2+1) - 1
    #           Wait: that has 4 terms in 3^k — NOT a 3-term ABC equation!
    #         AND CHECK: can we eliminate q0 between (4*q0 = 3^(4e2+1) + 1) and (2*q1 + 1 = 3^(2e2+1)) and (r^2 + r + 1 = 3^f2 * q0 * q1)?
    #         Wait: if f1 = 1, then r ~ 3^(3e2), q0 ~ 3^(4e2), q1 ~ 3^(2e2).
    #         Check 3-term ABC on 3 + (2r+1)^2 = 4 * 3^f2 * q0 * q1:
    #           LHS = 4*3^f2*q0*q1 ~ 3^(6e2), rad <= 6*(2r+1)*q0*q1 ~ 3^(3e2 + 4e2 + 2e2) = 3^(9e2) >> LHS! (quality 2/3 < 1!)
    #         AHA!! THANK GOODNESS WE TESTED THAT!
    #         Wait: let's also check if f1 = 1 with g = 3 * q1^b gives ANY contradiction via p * g = q0^2 + q0 + 1!
    #         With q0 = (3^(4e2+1) + 1)/4:
    #           q0^2 + q0 + 1 = (3^(8e2+2) + 6*3^(4e2+1) + 21) / 16 = 3 * (3^(8e2+1) + 2*3^(4e2+1) + 7) / 16
    #           Here g = 3 * q1^b; if b = 0, p = (q0^2 + q0 + 1)/3, 2*s*v^2 = p + 1.
    #           Since s | 3*q1, and r | v (with e_r = 1 => r^2 | v^2 | p+1):
    #           Wait: r^2 | (p + 1) = (q0^2 + q0 + 4)/3  AND  r^2 + r + 1 = 3^f2 * q0 * q1!
    #           Look at sizes: p + 1 ~ q0^2 / 3 ~ 3^(8e2) / 48, while r^2 ~ 3^f2 * q0 * q1 ~ 3^(6e2)!
    #           So (p+1) / r^2 ~ 3^(2e2) (PLENTY of room for other factors of v^2 and s!).
    #         WHAT ABOUT e_r >= 2 when c1 = 1, e1 = 1?
    #           Still 4*q0 = 3^(4e2+1) + 1, 2*q1 = 3^(2e2+1) - 1, and sigma(r^(2er)) = 3^f2 * q0 * q1^f1 < q0^2!
    #           Wait: for er >= 2, ABC on r^(2er+1) = 1 + (r-1)*3^f2*q0*q1^f1:
    #             If f1 = 1: LHS = r^(2er+1) ~ (q0*q1)^(1 + 1/(2er)), rad <= 6*r^2*q0*q1 ~ (q0*q1)^(1 + 1/er) > LHS! (NO bound!)
    #           Wait: what about eliminating q0 between 4*q0 = 3^(4e2+1) + 1 and (r-1)*3^f2*q0*q1^f1 + 1 = r^(2er+1)?
    #           Multiply second by 4: 4*r^(2er+1) - 4 = (r-1)*3^f2*q1^f1 * (3^(4e2+1) + 1) — STILL 4 terms because of q1 = (3^(2e2+1)-1)/2!
    print("  [FALSIFICATION CHECK] For q0 % 3 = 1 (d.pf = {q0, q1, 3}):")
    print("    - Case d0 = 2 (q0^2 | sigma(q1^2)) CLOSES under EffectiveABC (3^(4e2+1)+1 = 4*q0^2, quality 2)!")
    print("    - Case d0 = 1, c0 = 1 (split on {q1, 3}) CLOSES under EffectiveABC ((q1-1)*3^(2e2+1)+(q1+1)=2*q1^4, quality 4/3)!")
    print("    - Case d0 = 1, c0 = 0, f0 = 1 (pure-v r with f1 = 1, q0=(3^(4e2+1)+1)/4, q1=(3^(2e2+1)-1)/2):")
    print("      SURVIVES 3-term EffectiveABC (4-term polynomial equation in 3^e2 and r)! Genuine wall for q0 % 3 = 1!")


if __name__ == "__main__":
    scout_q0_mod12_eq_5()
    scout_q0_mod3_eq_1()
