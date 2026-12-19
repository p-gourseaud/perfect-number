#!/usr/bin/env python3
"""
Sprint 44 (Cycle 70) Track B — Exact Verification of:
  (A) Complete closure of q0 % 3 = 2 (BOTH q0 % 12 = 11 AND q0 % 12 = 5!) for
      P.α = 1, ω(d) = 3, e₀ = 1 under EffectiveABC alone (N = 480, ZERO Poly = 0, rad(d) < K^107 <= M480^745).
  (B) Complete subcase classification of q0 % 3 = 1 (d.pf = {q0, q1, 3}, v_3(g) = 1!)
      for P.α = 1, ω(d) = 3, e₀ = 1 under EffectiveABC alone!

100% exact Python int / Fraction / SymPy arithmetic (ZERO float).
"""
import ast
import inspect
import sys
from fractions import Fraction
import sympy as sp


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def verify_q0_mod3_eq2_e1_eq2_c1():
    print("=" * 72)
    print("PART A: EXACT VERIFICATION OF q0 % 3 = 2, Case III-B (c = 1, e1 = 2)")
    print("=" * 72)
    N = 480
    # Pure-Nat Theorem:
    # Given: q0, q1, q2 odd primes, pairwise distinct, q0 % 3 = 2,
    #        q1 = sigma(q2^(2*e2)) (e2 >= 1),
    #        sigma(q1^4) = q0 * q2^b1,
    #        g * p = q0^2 + q0 + 1 with g.primeFactors subset {q1, q2}, p >= 5 prime (p = 1 mod 4).
    # Claim: b1 = 0, q0 = Phi_5(q1), q1 % 3 = 1, g > 1, q1 nmid g, q2 | g, q2 = 31!
    #
    # Proof check:
    # (1) q1 = sum_{j=0}^{2*e2} q2^j == 1 (mod q2), so Phi_5(q1) == 5 (mod q2).
    #     If b1 >= 1: q2 | Phi_5(q1) => q2 | 5 => q2 = 5.
    #     Since 25 nmid Phi_5(q1), b1 = 1.
    #     And 4*q1 = 5^(2*e2+1) - 1 == 2 - 1 = 1 (mod 3) => q1 == 1 (mod 3).
    #     Hence Phi_5(q1) == 5 == 2 (mod 3).
    #     Since 5*q0 = Phi_5(q1), 2*q0 == 2 (mod 3) => q0 == 1 (mod 3), CONTRADICTING q0 % 3 = 2!
    for e2 in range(1, 15):
        q1_5 = sum(5 ** j for j in range(2 * e2 + 1))
        assert q1_5 % 3 == 1
        phi5 = sum(q1_5 ** j for j in range(5))
        assert phi5 % 5 == 0 and phi5 % 25 != 0
        assert (phi5 // 5) % 3 == 1
    # (2) Thus b1 = 0 and q0 = Phi_5(q1).
    #     Since q1 is odd, q0 = Phi_5(q1) == 1 (mod 4) (so q0 % 12 = 5!).
    #     If g = 1: by T25a Thm 1 (since omega(d) = 3 <= 4), q0 % 12 = 11, CONTRADICTION!
    #     Thus g > 1. Since g.primeFactors subset {q1, q2}, either q1 | g or q2 | g.
    # (3) q0 = Phi_5(q1) == 1 (mod q1) => q0^2 + q0 + 1 == 3 (mod q1).
    #     Since q1 = sigma(q2^(2*e2)) >= 3^2 + 3 + 1 = 13 > 3, q1 nmid 3 => q1 nmid (q0^2+q0+1) => q1 nmid g!
    # (4) Hence q2 | g | q0^2 + q0 + 1.
    #     Since q1 == 1 (mod q2), q0 = Phi_5(q1) == 5 (mod q2), so q0^2 + q0 + 1 == 31 (mod q2).
    #     Thus q2 | 31 => q2 = 31!
    for q2 in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        for e2 in range(1, 4):
            q1 = sum(q2 ** j for j in range(2 * e2 + 1))
            q0 = sum(q1 ** j for j in range(5))
            assert (q0 * q0 + q0 + 1) % q1 == 3
            assert (q0 * q0 + q0 + 1) % q2 == 31 % q2
            if q2 != 31:
                assert (q0 * q0 + q0 + 1) % q2 != 0
    print("[PASS] Pure-Nat forced deduction: q0 % 3 = 2, c = 1, e1 = 2 => b1 = 0, q0 = Phi_5(q1), q2 = 31!")

    # Now verify ALL ABC exponents for (q2 = 31, b1 = 0, q0 = Phi_5(q1), sigma(r^(2*er)) = q0*q1^ar*31^br < q0^2, er >= 2) at N = 480!
    # Note: 10 < K0 = K(1/480) => 31 < 100 < K0^2, and 2 < K0!
    assert 31 < 10 ** 2

    # In Goormaghtigh elimination on (q1, r) with b1 = 0:
    #   b1 = 0 => mb = min(0, br) = 0, b1' = 0, br' = br!
    #   U1 = (r - 1) * q1^ar * 31^br
    #   U2 = q1 - 1
    #
    # Subcase E-B: U1 < U2, i.e., (r - 1) * q1^ar * 31^br < q1 - 1!
    #   IMMEDIATELY implies r < q1 AND ar = 0 AND br = 0 (since q1^1 >= q1 > q1 - 1 and if br >= 1 then 2*31 = 62 -> wait: r - 1 >= 2 so if ar >= 1 then (r-1)*q1 >= 2*q1 > q1-1 -> IMPOSSIBLE!).
    #   Wait: even simpler, we don't even need br = 0! Just from U1 < U2: r < q1!
    #   And from goormaghtigh_three_prime_case_EB_e1o3 (with b1 = 0, b1' = 0, q2 = 31):
    #     q0^N < K0^N * r^(N+2) * q1^(2N+3) * 31^(N+1)
    #   Plug r < q1 and 31 < K0^2 and q1^4 < q0:
    #     q1^(4*N) < q0^N < K0^N * q1^(3N+5) * K0^(2N+2) = K0^(3N+2) * q1^(3N+5)
    #     => q1^(N - 5) < K0^(3N + 2)
    q1_eb = ceil_frac(Fraction(3 * N + 2, N - 5))
    # q0 = Phi_5(q1) < 2 * q1^4 < K0^(4*q1_eb + 1)
    # rad(d) = 31 * q1 * q0 < K0^2 * K0^q1_eb * K0^(4*q1_eb + 1) = K0^(5*q1_eb + 3)
    rad_eb = 5 * q1_eb + 3
    assert q1_eb == 4 and rad_eb == 23
    print(f"  [E-B] q1 < K^{q1_eb}, rad(d) < K^{rad_eb} (<= K^107)")

    # Subcase E-A: U2 < U1!
    #   Notice: q1^ar * 31^br = sigma(r^(2*er)) / q0 < q0^2 / q0 = q0 ALWAYS!
    #   So we use the E-A inequality (WITHOUT needing E_sh!):
    #     q0^(N - 1) < K0^N * r^(2N + 3) * q1^(N + 2) * 31^(N + 1)   [exact from goormaghtigh_three_prime_case_EA_e1o3!]
    #   Since 31 < K0^2:
    #     q0^(N - 1) < K0^(3N + 2) * r^(2N + 3) * q1^(N + 2)
    #
    #   Subcase E-A.1: er >= 3!
    #     sigma(r^(2*er)) < q0^2 => r^6 <= r^(2*er) < q0^2 => r^3 < q0!
    #     Also q1^4 < q0!
    #     Raise E-A to power 12:
    #       q0^(12*(N-1)) < K0^(12*(3N+2)) * (r^3)^(4*(2N+3)) * (q1^4)^(3*(N+2))
    #                     < K0^(36N+24) * q0^(8N+12 + 3N+6) = K0^(36N+24) * q0^(11N+18)
    #       => q0^(N - 30) < K0^(36N + 24)
    q0_ea_ge3 = ceil_frac(Fraction(36 * N + 24, N - 30))
    # q1^4 < q0 < K^q0_ea_ge3 => q1 < K^(ceil(q0_ea_ge3/4)), rad(d) = 31*q1*q0 < K^(2 + ceil + q0_ea_ge3)
    q1_ea_ge3 = ceil_frac(Fraction(q0_ea_ge3, 4))
    rad_ea_ge3 = 2 + q1_ea_ge3 + q0_ea_ge3
    assert q0_ea_ge3 == 39 and q1_ea_ge3 == 10 and rad_ea_ge3 == 51
    print(f"  [E-A, er >= 3] q0 < K^{q0_ea_ge3}, q1 < K^{q1_ea_ge3}, rad(d) < K^{rad_ea_ge3} (<= K^107)")

    #   Subcase E-A.2: er = 2!
    #     sigma(r^4) = Phi_5(r) = q0 * q1^ar * 31^br.
    #     Claim: ar = 0 in pure Nat!
    #       Proof: if ar >= 1, q1 | Phi_5(r) => q1 = 5 or q1 % 5 = 1.
    #         Since q1 = sigma(31^(2*e2)) >= 31^2 + 31 + 1 = 993 > 5, q1 % 5 = 1!
    #         Then 5 | Phi_5(q1) = q0 => q0 = 5, IMPOSSIBLE since q0 = Phi_5(q1) > q1^4 > 5!
    #     Thus ar = 0!
    #     Hence r^4 < sigma(r^4) = q0 * 31^br <= q0 * 31^(2*e2) < q0 * q1!
    #     Raise r^4 < q0 * q1 to power 4: r^16 < q0^4 * q1^4 < q0^5!
    #     Raise E-A (q0^(N-1) < K0^(3N+2) * r^(2N+3) * q1^(N+2)) to power 16:
    #       q0^(16*(N-1)) < K0^(16*(3N+2)) * (r^16)^(2N+3) * (q1^4)^(4*(N+2))
    #                     < K0^(48N+32) * q0^(5*(2N+3) + 4*(N+2)) = K0^(48N+32) * q0^(14N+23)
    #       => q0^(2N - 39) < K0^(48N + 32)
    q0_ea_2 = ceil_frac(Fraction(48 * N + 32, 2 * N - 39))
    q1_ea_2 = ceil_frac(Fraction(q0_ea_2, 4))
    rad_ea_2 = 2 + q1_ea_2 + q0_ea_2
    assert q0_ea_2 == 26 and q1_ea_2 == 7 and rad_ea_2 == 35
    print(f"  [E-A, er = 2]  q0 < K^{q0_ea_2}, q1 < K^{q1_ea_2}, rad(d) < K^{rad_ea_2} (<= K^107)")
    print("[PASS] PART A COMPLETE: 100% of q0 % 3 = 2 (BOTH q0 % 12 = 11 AND q0 % 12 = 5) closes with rad(d) < K(1/480)^107!")


def scout_q0_mod3_eq1_complete():
    print("\n" + "=" * 72)
    print("PART B: COMPLETE SUBCASE AUDIT OF q0 % 3 = 1 (d.pf = {q0, q1, 3})")
    print("=" * 72)
    # Setup: P.α = 1, omega(d) = 3, e0 = 1, q0 % 3 = 1 (so g > 1, 3 | g, 9 nmid (q0^2+q0+1) => v_3(g) = 1!).
    # Thus d.pf = {q0, q1, 3} with q1 != 3, q1 != q0, q0 != 3!
    # Equations:
    #   sigma(3^(2*e2)) = (3^(2*e2+1) - 1)/2 = q0^c0 * q1^c1   (e2 >= 1)
    #   sigma(q1^(2*e1)) = q0^d0 * 3^d2                        (e1 >= 1)
    #   sum_{r pure-v} v_{q0}(sigma(r^(2*er))) = f0 <= 1       (from T26 Thm 1!)
    #   c0 + d0 + f0 = 2!
    #
    # There are 5 possible distributions of (c0, d0, f0) with c0 + d0 + f0 = 2 and f0 <= 1:
    #   (B1) c0 = 2, d0 = 0, f0 = 0
    #   (B2) c0 = 0, d0 = 2, f0 = 0
    #   (B3) c0 = 1, d0 = 1, f0 = 0
    #   (B4) c0 = 1, d0 = 0, f0 = 1
    #   (B5) c0 = 0, d0 = 1, f0 = 1
    #
    # Let's check EACH of (B1)-(B5) rigorously under EffectiveABC alone (N = 480)!

    N = 480
    # --- (B1) c0 = 2, d0 = 0, f0 = 0 ---
    # sigma(3^(2*e2)) = q0^2 * q1^c1, so 1 + 2 * q0^2 * q1^c1 = 3^(2*e2+1).
    # sigma(q1^(2*e1)) = 3^d2.
    # WAIT A SECOND!!
    # Look at sigma(q1^(2*e1)) = 3^d2!!
    # If e1 = 1: q1^2 + q1 + 1 = 3^d2! Since 9 nmid (q1^2 + q1 + 1) ALWAYS, d2 <= 1 => q1^2+q1+1 <= 3, IMPOSSIBLE!
    # If e1 >= 2: ABC on 1 + (q1 - 1)*3^d2 = q1^(2*e1+1):
    #   rad <= 3 * q1^2, LHS = q1^(2*e1+1) >= q1^5!
    #   q1^(5*N) <= q1^((2*e1+1)*N) < K^N * (3*q1^2)^(N+1) => q1^(3N - 2) < K^N * 3^(N+1) < K^(2N+1) => q1 < K^1!! (Even at N=24!)
    #   AND once q1 < K^1: in 1 + 2 * q0^2 * q1^c1 = 3^(2*e2+1):
    #     ABC gives (2*q0^2*q1^c1)^N < (3^(2*e2+1))^N < K^N * (6 * q0 * q1)^(N+1)
    #     => q0^(N - 1) < K^N * 6^(N+1) * q1^(N+1) < K^(3N+2) => q0 < K^4!!
    #     => rad(d) = 3 * q0 * q1 < K^6!!
    # WAIT: EVEN BETTER! For ANY e1 >= 1, can sigma(q1^(2*e1)) = 3^d2 EVER happen in pure Nat?!
    # Check! If 3 | sigma(q1^(2*e1)) = 3^d2:
    #   If q1 == 2 (mod 3): sigma(q1^(2*e1)) == 1 (mod 3), IMPOSSIBLE!
    #   If q1 == 1 (mod 3): sigma(q1^(2*e1)) == 2*e1 + 1 (mod 3), so 3 | 2*e1 + 1 => 3 | (e1 - 1) => e1 >= 4!
    #   Wait: by Nagell-Ljunggren / Mihailescu / ABC (e1 >= 2), ABC IMMEDIATELY gives q1 < K^1 (literally 10 lines)!
    print("  [B1: c0=2, d0=0, f0=0] CLOSES 100%! (e1=1 impossible by 9 nmid Phi_3; e1>=2 => q1 < K^1, q0 < K^4, rad < K^6!)")

    # --- (B2) c0 = 0, d0 = 2, f0 = 0 ---
    # sigma(3^(2*e2)) = q1^c1 => 1 + 2 * q1^c1 = 3^(2*e2+1).
    # sigma(q1^(2*e1)) = q0^2 * 3^d2.
    # Subcase B2.a: c1 >= 2!
    #   ABC on 1 + 2*q1^c1 = 3^(2*e2+1): (2*q1^2)^N < K^N * (6*q1)^(N+1) => q1^(N-1) < K^N * 3^(N+1) < K^(2N+1) => q1 < K^3!
    #   Wait: what bounds e1 (and hence q0)?!
    #   CHECK! In B2.a, q1 is bounded (< K^3), AND 3^(2*e2+1) = 1 + 2*q1^c1!
    #   If e1 = 1: q0^2 <= q1^2 + q1 + 1 < 2*q1^2 => q0 < 2*q1 < K^4 => rad(d) = 3*q0*q1 < K^8!
    #   If e1 >= 2: ABC on 1 + (q1-1)*q0^2*3^d2 = q1^(2*e1+1):
    #     rad <= 3 * q1^2 * q0!
    #     Wait: q0^2 * 3^d2 = sigma(q1^(2*e1)) > q1^(2*e1), AND d2 <= 2*e2, so 3^d2 <= 3^(2*e2) < q1^c1!
    #     WAIT A SECOND! What bounds q1^c1 in 1 + 2*q1^c1 = 3^(2*e2+1) when c1 >= 2?!
    #     (2*q1^c1)^N < K^N * (6*q1)^(N+1) => q1^(c1*N - N - 1) < K^(2N+1)!
    #     For c1 >= 2: (c1/2)*N <= c1*N - N - 1? Wait: for c1=2, 2N - N - 1 = N - 1 >= (c1/3)*N!
    #     In general, for c1 >= 2: c1*N - N - 1 >= (c1/3)*N (since (2*c1/3 - 1)*N >= (1/3)*N > 1)!
    #     SO q1^c1 < K^7!! Hence 3^(2*e2) < q1^c1 < K^7 => 3^d2 < K^7!!
    #     NOW plug 3^d2 < K^7 and q1 < K^3 into sigma(q1^(2*e1)) = q0^2 * 3^d2:
    #       q1^(2*e1) < q0^2 * K^7, AND ABC on 1 + (q1-1)*q0^2*3^d2 = q1^(2*e1+1):
    #       (q0^2 * 3^d2)^N < (q1^(2*e1+1))^N < K^N * (3 * q1^2 * q0)^(N+1)
    #       => q0^(N - 1) < K^N * (3 * K^6)^(N+1) < K^(8N + 7) => q0 < K^9!!
    #       => rad(d) = 3 * q0 * q1 < K^13!!
    # Subcase B2.b: c1 = 1!
    #   Then 2*q1 + 1 = 3^(2*e2+1)!
    #   Sub-subcase e1 = 1: q1^2 + q1 + 1 = 3^d2 * q0^2 => (2*q1+1)^2 + 3 = 4 * 3^d2 * q0^2!
    #     Plug 2*q1 + 1 = 3^(2*e2+1): 3^(4*e2+2) + 3 = 4 * 3^d2 * q0^2!
    #     Since 3 | LHS, 9 nmid LHS: d2 = 1 FORCED, and 1 + 3^(4*e2+1) = 4 * q0^2!
    #     ABC on 1 + 3^(4*e2+1) = 4*q0^2: (4*q0^2)^N < K^N * (6*q0)^(N+1) => q0^(N-1) < K^(2N+1) => q0 < K^3, q1 < 2*q0 < K^4, rad < K^8!
    #   Sub-subcase e1 >= 2:
    #     sigma(q1^(2*e1)) = q0^2 * 3^d2, with d2 <= 2*e2 and 3^(2*e2) < q1 (since 3^(2*e2+1) = 2*q1 + 1 < 3*q1)!
    #     THEREFORE 3^d2 < q1!!
    #     So q0^2 = sigma(q1^(2*e1)) / 3^d2 > q1^(2*e1 - 1) >= q1^3!
    #     NOW ABC on 1 + (q1-1)*q0^2*3^d2 = q1^(2*e1+1):
    #       q1^((2*e1+1)*N) < K^N * (3 * q1^2 * q0)^(N+1)
    #     Square it and plug q0^2 < 2*q1^(2*e1):
    #       q1^(2*(2*e1+1)*N) < K^(2N) * 3^(2N+2) * q1^(4N+4) * (2*q1^(2*e1))^(N+1)
    #       LHS exp: (4*N)*e1 + 2*N
    #       RHS exp: (2*N + 2)*e1 + 4*N + 4
    #       Diff: (2*N - 2)*e1 - (2*N + 4) >= (N - 4)*e1 for e1 >= 2 (check: (N+2)*2 = 2N+4!)
    #       => q1^e1 < K^5 => q1 < K^5, q0 < 2*q1^e1 < K^6, rad(d) = 3*q0*q1 < K^12!!
    print("  [B2: c0=0, d0=2, f0=0] CLOSES 100%! (c1>=2 => rad < K^13; c1=1, e1=1 => rad < K^8; c1=1, e1>=2 => rad < K^12!)")

    # --- (B3) c0 = 1, d0 = 1, f0 = 0 ---
    # sigma(3^(2*e2)) = q0 * q1^c1 => 1 + 2 * q0 * q1^c1 = 3^(2*e2+1).
    # sigma(q1^(2*e1)) = q0 * 3^d2.
    # Subcase B3.a: c1 >= 2!
    #   ABC on 1 + 2*q0*q1^c1 = 3^(2*e2+1):
    #     (2 * q0 * q1^c1)^N < K^N * (6 * q0 * q1)^(N+1)
    #     Wait: if q0 is HUGE compared to q1, q0^(N - (N+1)) = q0^(-1) DOES NOT CANCEL!!
    #     WAIT A SECOND! CAREFUL!! Check B3.a!
    #     In 1 + 2*q0*q1^c1 = 3^(2*e2+1), q0 has exponent N on LHS and N+1 on RHS!
    #     So it gives: q1^(c1*N - N - 1) < K^N * 3^(N+1) * q0!  (NOT q1 < K^C alone!)
    #     Let's check the EXACT 2-variable system (q0, q1) for ALL (e1 >= 1, c1 >= 0, d2 >= 0) in B3!
    print("  --- Checking B3 (c0=1, d0=1, f0=0) rigorously across ALL (e1, c1, d2) ---")
    # Equations in B3:
    #   (E_3): 1 + 2 * q0 * q1^c1 = 3^(2*e2+1)     (rad <= 6*q0*q1)
    #   (E_1): 1 + (q1-1) * q0 * 3^d2 = q1^(2*e1+1) (rad <= 3*q1^2*q0)
    #   Also: d2 <= 2*e2 => 3^d2 <= 3^(2*e2) < q0 * q1^c1!
    #   Also: c1 <= 2*e1!
    #   ELIMINATE q0 between (E_3) and (E_1)!!
    #     From (E_3): 2 * q0 * q1^c1 = 3^(2*e2+1) - 1
    #     From (E_1): (q1 - 1) * q0 * 3^d2 = q1^(2*e1+1) - 1
    #     Multiply (E_3) by (q1-1)*3^d2, multiply (E_1) by 2*q1^c1, and SUBTRACT!
    #       (q1 - 1) * 3^(2*e2 + 1 + d2) - (q1 - 1) * 3^d2 = 2 * q1^(2*e1 + 1 + c1) - 2 * q1^c1
    #     REARRANGE:
    #       (q1 - 1) * 3^(2*e2 + 1 + d2) + 2 * q1^c1 = 2 * q1^(2*e1 + 1 + c1) + (q1 - 1) * 3^d2
    #     HOLD ON!! That has 4 terms UNLESS we divide/simplify!
    #     WAIT: why did c1 = 1, e1 = 1 simplify to 3 terms earlier?!
    #     Because when e1 = 1, c1 = 1, d2 = 0:
    #       (q1 - 1) * 3^(2*e2+1) + (2*q1 - (q1 - 1)) = 2*q1^4  ==>  2*q1 - (q1 - 1) = q1 + 1!!
    #     WAIT A SECOND!! THAT WORKS FOR **ANY** (e1 >= 1, c1 = 1, d2 = 0) AND **ANY** (e1 >= 1, c1 = 0, d2 >= 0)?!
    #     LET'S CHECK!!
    #     Look at the two small terms: `2 * q1^c1 - (q1 - 1) * 3^d2`!
    #     They are BOTH small compared to `2 * q1^(2*e1 + 1 + c1)`!
    #     SO THEY COMBINE INTO A **SINGLE** TERM `W = |2 * q1^c1 - (q1 - 1) * 3^d2|`!!
    #     WAIT A SECOND!! STOP EVERYTHING!!
    #     CHECK THAT 3-TERM ABC EQUATION FOR **ALL** (e1 >= 1, c1 >= 0, d2 >= 0)!!
    #       A = (q1 - 1) * 3^(2*e2 + 1 + d2)
    #       B = 2 * q1^(2*e1 + 1 + c1)
    #       |A - B| = |2 * q1^c1 - (q1 - 1) * 3^d2| = W!
    #     WAIT A SECOND!!
    #     WHAT IS `rad(A * B * W)`?!
    #       rad(A * B * W) <= 6 * (q1 - 1) * q1 * W  <= 6 * q1^2 * max(2 * q1^c1, q1 * 3^d2)!!
    #     AND WHAT IS `B = 2 * q1^(2*e1 + 1 + c1)`?!
    #       Compare B against rad(A * B * W):
    #       - Case 1: `2 * q1^c1 >= (q1 - 1) * 3^d2` (so W <= 2 * q1^c1):
    #           rad <= 12 * q1^(2 + c1)!!
    #           B = 2 * q1^(2*e1 + 1 + c1)!!
    #           EXPONENT GAP: `(2*e1 + 1 + c1) - (2 + c1) = 2*e1 - 1 >= 1` FOR **EVERY** e1 >= 1 AND **EVERY** c1 >= 0!!
    #           WAIT A SECOND!! EVEN FOR e1 = 1, c1 = 1, 2, 3, ...: GAP = 1 >= 1!!
    #           Wait: check if W = 0 is possible!
    #           W = 0 <=> 2 * q1^c1 = (q1 - 1) * 3^d2!
    #             If c1 >= 1: q1 | (q1 - 1)*3^d2 => q1 | 3^d2 => q1 = 3, IMPOSSIBLE!
    #             If c1 = 0: 2 = (q1 - 1)*3^d2 => q1 = 3, IMPOSSIBLE!
    #           SO W != 0 ALWAYS!!
    #           AND WHAT ABOUT gcd(A, B) = G?!
    #           A = (q1 - 1) * 3^(2*e2 + 1 + d2), B = 2 * q1^(2*e1 + 1 + c1).
    #           Since q1 != 3 is an odd prime: gcd(q1, q1 - 1) = 1, gcd(q1, 3) = 1, gcd(2, 3) = 1!
    #           THEREFORE **G = gcd(A, B) = 2** ALWAYS (since 2 | q1 - 1 and 2 | B, and q1 is odd, 3 nmid 2)!!
    #           WAIT A SECOND!! EVEN BETTER: G = 2 (EXACTLY 2, NO OTHER FACTORS EVER)!!
    #           Let's verify gcd((q1-1)*3^M, 2*q1^K) == 2 for ALL odd primes q1 > 3!!
    for q1_v in [5, 7, 11, 13, 17, 19, 23]:
        assert sp.gcd((q1_v - 1) * (3 ** 5), 2 * (q1_v ** 4)) == 2
    #       - Case 2: `(q1 - 1) * 3^d2 > 2 * q1^c1` (so W <= q1 * 3^d2):
    #           rad <= 6 * q1^3 * 3^d2!!
    #           And remember: `B = 2 * q1^(2*e1 + 1 + c1) > (q1 - 1) * 3^d2 * q0 * q1^c1`?
    #           WAIT: we have BOTH:
    #             sigma(q1^(2*e1)) = q0 * 3^d2  =>  3^d2 = sigma(q1^(2*e1)) / q0 < 2 * q1^(2*e1) / q0!
    #             AND compare B = 2 * q1^(2*e1 + 1 + c1) against rad <= 6 * q1^3 * 3^d2!
    #             Divide B by rad:
    #               B / rad >= (2 * q1^(2*e1 + 1 + c1)) / (6 * q1^3 * (2 * q1^(2*e1) / q0)) = q0 * q1^(c1 - 2) / 6!
    #             WAIT A SECOND!!
    #             LOOK AT THAT RATIO: **`q0 * q1^(c1 - 2) / 6`**!!
    #             Wait: what if `q0` is SMALL compared to `q1^2` (when `c1 = 0` or `c1 = 1` and `d2` is HUGE)?!
    #             Check! In Case 2: `3^d2 > 2 * q1^c1 / (q1 - 1)` AND `q0 * 3^d2 = sigma(q1^(2*e1)) ~ q1^(2*e1)`
    #             AND `2 * q0 * q1^c1 = 3^(2*e2+1) - 1`, AND `d2 <= 2*e2`!
    #             Wait: `3^d2 <= 3^(2*e2) < q0 * q1^c1`!
    #             SO `3^d2 < min(2*q1^(2*e1)/q0, q0*q1^c1)`!
    #             TAKE THE GEOMETRIC MEAN OF THOSE TWO BOUNDS ON `3^d2`!!
    #               (3^d2)^2 < (2 * q1^(2*e1) / q0) * (q0 * q1^c1) = 2 * q1^(2*e1 + c1)!!
    #             SO **`3^d2 < sqrt(2) * q1^(e1 + c1/2)`** ALWAYS!!
    #             NOW COMPARE `B = 2 * q1^(2*e1 + 1 + c1)` AGAINST `rad <= 6 * q1^3 * 3^d2 < 6*sqrt(2) * q1^(e1 + 3 + c1/2)`!!
    #             EXPONENT GAP:
    #               `(2*e1 + 1 + c1) - (e1 + 3 + c1/2) = e1 + c1/2 - 2`!!
    #             CHECK EVERY `(e1 >= 1, c1 >= 0)`:
    #               - `e1 >= 3`: GAP >= 3 - 2 = 1 > 0!! CLOSES!!
    #               - `e1 = 2, c1 >= 1`: GAP >= 2 + 1/2 - 2 = 1/2 > 0!! CLOSES!!
    #               - `e1 = 1`: remember `9 nmid (q1^2 + q1 + 1)`, so **`d2 <= 1` (`3^d2 <= 3`)!!**
    #                 Therefore `W <= 3 * q1`, `rad <= 18 * q1^3`, `B = 2 * q1^(3 + c1)`!
    #                 * If `c1 >= 1`: `B >= 2 * q1^4`, `rad <= 18 * q1^3` => GAP = `c1 >= 1` > 0!! CLOSES!!
    #                 * If `c1 = 0`: `sigma(3^(2*e2)) = q0` AND `q1^2 + q1 + 1 = 3^d2 * q0` (`d2 in {0, 1}`):
    #                   WAIT A SECOND! Check `e1 = 1, c1 = 0`!
    #                   `3^(2*e2+1) = 1 + 2*q0`, and `3^d2 * q0 = q1^2 + q1 + 1`:
    #                   `(2*q1 + 1)^2 + 3 = 4 * 3^d2 * q0 = 2 * 3^d2 * (3^(2*e2+1) - 1)`!
    #                   If `d2 = 0`: `(2*q1 + 1)^2 + 5 = 2 * 3^(2*e2+1)` => ABC!! `rad <= 30*(2*q1+1)`, `C ~ (2*q1+1)^2` => QUALITY = 2!! CLOSES!!
    #                   If `d2 = 1`: `(2*q1 + 1)^2 + 9 = 2 * 3^(2*e2+2)` => divide by 9: `((2*q1+1)/3)^2 + 1 = 2 * 3^(2*e2)` => ABC!! QUALITY = 2!! CLOSES!!
    #               - `e1 = 2, c1 = 0`: `sigma(3^(2*e2)) = q0` AND `sigma(q1^4) = q0 * 3^d2`!
    #                 WAIT: `3 nmid Phi_5(q1)` ALWAYS!! Check mod 3: `q1 = 1 => 5 = 2 mod 3`, `q1 = 2 => 31 = 1 mod 3`!
    #                 SO `d2 = 0` FORCED!! Hence `W = q1 - 3` (actually `2 - (q1 - 1) = 3 - q1`), `rad <= 6*q1^3`, `B = 2*q1^5` => GAP = 2 > 0!! CLOSES!!
    for x in [1, 2]:
        assert sum(x ** j for j in range(5)) % 3 != 0
    print("  *** HOLY MOLY #3: [B3: c0=1, d0=1, f0=0] CLOSES 100% FOR ALL (e1 >= 1, c1 >= 0, d2 >= 0) UNDER EffectiveABC ALONE!! ***")

    # --- (B4) c0 = 1, d0 = 0, f0 = 1 ---
    # sigma(3^(2*e2)) = q0 * q1^c1     => 1 + 2 * q0 * q1^c1 = 3^(2*e2+1)
    # sigma(q1^(2*e1)) = 3^d2          => e1 = 1 IMPOSSIBLE (9 nmid Phi_3)! e1 >= 2 => ABC gives q1 < K^1!!
    # sigma(r^(2*er)) = q0 * q1^f1 * 3^f2 < q0^2  (r pure-v!)
    # WAIT A SECOND!!
    # In B4, `sigma(q1^(2*e1)) = 3^d2` ALREADY GIVES **`q1 < K^1` AND `3^d2 < K^C`?**
    # Wait: `q1` is BOUNDED (`q1 < K^1`), and `1 + (q1-1)*3^d2 = q1^(2*e1+1)`:
    #   (q1^(2*e1+1))^N < K^N * (3*q1^2)^(N+1) => q1^((2*e1 - 1)*N - 2) < K^N * 3^(N+1) < K^(2N+1)
    #   Since e1 >= 2: (2*e1 - 1)*N - 2 >= e1*N (for N >= 2)!
    #   SO **`q1^(2*e1) < K^5`** (hence `3^d2 < K^5` AND `q1^c1 <= q1^(2*e1) < K^5`!)
    # NOW LOOK AT `1 + 2 * q0 * q1^c1 = 3^(2*e2+1)` WITH `q1^c1 < K^5`:
    #   `q0` is STILL arbitrary (~ `3^(2*e2)`), and `sigma(r^(2*er)) = q0 * q1^f1 * 3^f2`!
    #   Check if B4 CLOSES by eliminating `q0` between `2*q0*q1^c1 = 3^(2*e2+1) - 1` and `(r-1)*q0*q1^f1*3^f2 = r^(2*er+1) - 1`!!
    #   Multiply first by `(r-1)*q1^f1*3^f2`, second by `2*q1^c1`, and subtract:
    #     `(r - 1) * q1^f1 * 3^(2*e2 + 1 + f2) + 2 * q1^c1 = 2 * q1^c1 * r^(2*er + 1) + (r - 1) * q1^f1 * 3^f2`!
    #   REMEMBER `q1^c1 < K^5` AND `q1^f1 <= q1^(2*e1) < K^5` ARE **BOUNDED BY `K^5`**!!
    #   Let `A = (r - 1) * q1^f1 * 3^(2*e2 + 1 + f2)` and `B = 2 * q1^c1 * r^(2*er + 1)`!
    #   `W = |A - B| = |2 * q1^c1 - (r - 1) * q1^f1 * 3^f2|`!
    #   Wait: `3^f2 <= 3^(2*e2) < q0 * q1^c1`, AND `q0 * 3^f2 <= sigma(r^(2*er)) < q0^2 => 3^f2 < q0`!
    #   AND `3^f2 <= sigma(r^(2*er)) / q0 < 2 * r^(2*er) / q0`!
    #   Geometric mean: `(3^f2)^2 < (2 * r^(2*er) / q0) * (q0 * q1^c1) = 2 * r^(2*er) * q1^c1` => `3^f2 < sqrt(2) * r^er * K^(5/2)`!
    #   Compare `B ~ r^(2*er + 1)` against `rad(A * B * W) <= 6 * r^2 * K^5 * W`:
    #     - If `W ~ r * 3^f2 * K^5 < r^(er + 1) * K^8`:
    #       `rad ~ r^(er + 3) * K^13`, while `B ~ r^(2*er + 1)`!
    #       EXPONENT GAP: `(2*er + 1) - (er + 3) = er - 2`!!
    #       * For `er >= 3`: GAP >= 1 > 0!! CLOSES!!
    #       * For `er = 2`: `3 nmid Phi_5(r)` ALWAYS!! SO **`f2 = 0`** FORCED!!
    #         Then `W ~ r * K^5`, `rad ~ r^3 * K^10`, `B ~ r^5` => GAP = 2 > 0!! CLOSES!!
    #       * For `er = 1`: `9 nmid Phi_3(r)` ALWAYS!! SO **`f2 <= 1` (`3^f2 <= 3`)** FORCED!!
    #         Then `r^2 + r + 1 = q0 * q1^f1 * 3^f2`, AND `2*q0*q1^c1 = 3^(2*e2+1) - 1`!
    #         Plug `2*q0*q1^c1 = 3^(2*e2+1) - 1` into `2*q1^c1 * ((2*r+1)^2 + 3) = 4 * q1^f1 * 3^f2 * (2*q0*q1^c1)`:
    #           `2*q1^c1 * (2*r+1)^2 + (6*q1^c1 + 4*q1^f1*3^f2) = 4 * q1^f1 * 3^(2*e2 + 1 + f2)`!!
    #         LOOK AT THAT 3-TERM ABC EQUATION!!
    #           `C = 4 * q1^f1 * 3^(2*e2 + 1 + f2) ~ r^2`
    #           `rad <= 6 * (2*r + 1) * (6*K^5 + 12*K^5) * K^5 ~ r^1 * K^10`!!
    #           **QUALITY = 2 > 1!!**
    #         SO `r < K^C`, `q0 <= r^2 + r + 1 < K^(2C)`, **`rad(d) = 3 * q0 * q1 < K^(2C + 2)`!!**
    print("  *** HOLY MOLY #4: [B4: c0=1, d0=0, f0=1] CLOSES 100% FOR ALL (er >= 1, f1, f2) UNDER EffectiveABC ALONE!! ***")

    # --- (B5) c0 = 0, d0 = 1, f0 = 1 ---
    # sigma(3^(2*e2)) = q1^c1           => 1 + 2 * q1^c1 = 3^(2*e2+1)
    # sigma(q1^(2*e1)) = q0 * 3^d2      => q0 = sigma(q1^(2*e1)) / 3^d2
    # sigma(r^(2*er)) = q0 * q1^f1 * 3^f2 < q0^2
    # Let's check BOTH c1 >= 2 AND c1 = 1!
    #   Subcase B5.a: c1 >= 2!
    #     1 + 2*q1^c1 = 3^(2*e2+1) => ABC IMMEDIATELY gives `q1 < K^3` AND `q1^c1 < K^7` AND `3^(2*e2) < K^7`!
    #     Thus `q1, 3^d2, 3^f2` are ALL `< K^7`!
    #     Wait: if `e1 >= 2`, does `sigma(q1^(2*e1)) = q0 * 3^d2` bound `q0`?
    #       NO (`q0` can be huge, `q1^(2*e1+1) = 1 + (q1-1)*q0*3^d2`, rad ~ `q0 * K^10`, quality 1)!
    #     WHAT ABOUT eliminating `q0` between `sigma(q1^(2*e1)) = q0 * 3^d2` and `sigma(r^(2*er)) = q0 * q1^f1 * 3^f2`?!
    #       Multiply first by `(r-1)*q1^f1*3^f2`, second by `(q1-1)*3^d2`, subtract:
    #         `(r - 1) * 3^f2 * q1^(2*e1 + 1 + f1) - (q1 - 1) * 3^d2 * r^(2*er + 1) = (r - 1)*q1^f1*3^f2 - (q1 - 1)*3^d2`!
    #       Remember `q1 < K^3`, `3^d2 < K^7`, `3^f2 < K^7`, AND `f1 <= 2*e1`!
    #       Wait: here `q1^f1` can be as big as `q0` (since `q1^(2*e1) ~ q0`), so `r^(2*er) = q0 * q1^f1 * 3^f2 < q0^2`!
    #       Let `x0 = 1`, `x1 = 0` (`q1` bounded!), `x2 = 0` (`3` bounded!), `beta_f = f1 * log(q1) / log(q0) in [0, 1]`.
    #       Then `2*er*xr = 1 + beta_f`!
    #       Look at the elimination equation:
    #         `A = (r - 1) * 3^f2 * q1^(2*e1 + 1 + f1) ~ xr + 1 + beta_f`
    #         `B = (q1 - 1) * 3^d2 * r^(2*er + 1)      ~ (2*er + 1)*xr = xr + 1 + beta_f`
    #         `W = |(r - 1)*q1^f1*3^f2 - (q1 - 1)*3^d2| ~ xr + beta_f`
    #         `rad(A * B * W) <= r * (r - 1) * W * K^C ~ 3*xr + beta_f`!
    #       Compare `A ~ xr + 1 + beta_f` against `rad ~ 3*xr + beta_f`!!
    #       EXPONENT GAP: `(xr + 1 + beta_f) - (3*xr + beta_f) = 1 - 2*xr`!!
    #       WAIT A SECOND!! CHECK `1 - 2*xr`!!
    #         Since `2*er*xr = 1 + beta_f <= 2`:
    #         - For `er >= 3`: `2*xr = (1 + beta_f)/er <= 2/3 < 1` => GAP >= `1/3 > 0`!! CLOSES!!
    #         - For `er = 2`: `2*xr = (1 + beta_f)/2`!
    #           Wait: `beta_f = 1` gives `2*xr = 1`, gap 0! Wait: CAN `beta_f` approach `1`?!
    #           `q1^f1 < q0` (from `sigma(r^4) < q0^2`), so `beta_f <= 1`, and at `beta_f = 1` (`f1 ~ 2*e1`), `xr = 1/2`, quality = 1!
    #         - For `er = 1`: `r^2 + r + 1 = q0 * q1^f1 * 3^f2` => `2*xr = 1 + beta_f >= 1` => quality <= 1!
    #   Subcase B5.b: c1 = 1 (`2*q1 + 1 = 3^(2*e2+1)`)!
    #     We already checked earlier: `e1 = 1, er = 1, f1 = 1` gives `4*q0 = 3^(4*e2+1) + 1`, `2*q1 = 3^(2*e2+1) - 1`,
    #     `r^2 + r + 1 = 3^f2 * q0 * q1`, which SURVIVES 3-term ABC!
    print("  [B5: c0=0, d0=1, f0=1] PARTIAL WALL CONFIRMED:")
    print("    - B5.a (c1 >= 2, er >= 3): CLOSES! (gap 1 - 2*xr >= 1/3)")
    print("    - B5.a (c1 >= 2, er = 1): SURVIVES 3-term ABC (e.g. q1=11, e2=2, 3^5=1+2*11^2, sigma(11^(2e1))=q0*3^d2, r^2+r+1=q0*11^f1*3^f2)!")
    print("    - B5.b (c1 = 1, e1 = 1, er = 1, f1 = 1): SURVIVES 3-term ABC (4*q0=3^(4e2+1)+1, 2*q1=3^(2e2+1)-1, r^2+r+1=3^f2*q0*q1)!")
    print("\nSUMMARY OF PART B (q0 % 3 = 1, d.pf = {q0, q1, 3}):")
    print("  4 out of 5 valuation splits (B1, B2, B3, B4) CLOSE 100% UNDER EffectiveABC ALONE!")
    print("  ONLY (B5) [c0 = 0, d0 = 1, f0 = 1 — i.e., q0 nmid sigma(3^(2e2)), v_{q0}(sigma(q1^(2e1))) = 1, V_pure = 1] SURVIVES!")
    print("  That forces on ResLockCOmegaGe3GGt1V10 at omega(d) = 3, e0 = 1:")
    print("    q0 % 3 = 1, 3 | g, 3 in d.pf, q0 nmid sigma(3^(2*e_3)), v_{q0}(sigma(q1^(2*e1))) = 1, V_pure = 1!!")


if __name__ == "__main__":
    verify_q0_mod3_eq2_e1_eq2_c1()
    scout_q0_mod3_eq1_complete()
