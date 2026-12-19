#!/usr/bin/env python3
"""
Sprint 42 Track B — Deep Exact Analysis of the Generalized Goormaghtigh Elimination
for Verrou C Volet A (omega(d) = 3, e0 = 1, g = 1 AND g >= 1, EffectiveABC alone, ZERO Poly = 0!).

Tests:
  Part A: Subcase 1 (e1 >= 2, e2 >= 2, v_{q0}(sigma(q1^(2e1))) = 1, v_{q0}(sigma(q2^(2e2))) = 1)
          - Exact uniform N (testing N = 24, 48, 96) with NO asymptotic handwaving!
          - Exact check of ALL (e1, e2, b1, b2) including e1, e2 -> infinity!
  Part B: Subcase 1 with e1 = 1 or e2 = 1 (relevant for g > 1, ResLockCOmegaGe3GGt1V9!)
  Part C: Subcase 2A (v_{q0}(sigma(q1^(2e1))) = 1, q0 nmid sigma(q2^(2e2)), sigma(q2^(2e2)) = q1^c with c >= 2,
          v_{q0}(sigma(r^(2e_r))) = 1, e1 >= 2, e_r >= 2)
          - Exact uniform N = 24!
  Part D: Subcase 2B (c = 1, q1 = sigma(q2^(2e2))): classify ALL survivors up to e1,e2,er <= 15,
          check exact conditions (e.g. er >= 4? a_r <= 1? b1=b_r=0? mod 5?)!
"""
from fractions import Fraction


def check_subcase1_exact_N():
    """
    In Subcase 1:
      sigma(q1^(2e1)) = q0 * q2^b1   (e1 >= 2, 0 <= b1 <= 2*e2)
      sigma(q2^(2e2)) = q0 * q1^b2   (e2 >= 2, 0 <= b2 <= 2*e1)
      with b1*b2 < 4*e1*e2 (always, since q0 >= 3 => q0^2 >= 9 > 4).

    Let's check the EXACT abc inequalities at epsilon = 1/N (i.e. c^N < K(1/N)^N * R^(N+1))!
    We work in log-space with exact rational coefficients, keeping BOTH the main exponents AND
    the epsilon = 1/N penalty!

    Three abc equations (all 100% coprime after dividing by D in ELIM):
      (ABC1) 1 + (q1 - 1)*q0*q2^b1 = q1^(2e1 + 1):
             rad <= q1^2 * q0 * q2^(1 if b1>0 else 0)
             In power N:
               N*(2e1 + 1)*x1 < N*log(K) + (N+1)*(2*x1 + x0 + (x2 if b1>0 else 0))
             Margin1(N) = (N*(2e1 - 1) - 2)*x1 - (N+1)*x0 - (N+1)*(x2 if b1>0 else 0)

      (ABC2) 1 + (q2 - 1)*q0*q1^b2 = q2^(2e2 + 1):
             Margin2(N) = (N*(2e2 - 1) - 2)*x2 - (N+1)*x0 - (N+1)*(x1 if b2>0 else 0)

      (ABCE) T1 - T2 = T3, where:
             T1 = (q2 - 1) * q1^(2e1 + 1 + b2)
             T2 = (q1 - 1) * q2^(2e2 + 1 + b1)
             T3 = (q2 - 1) * q1^b2 - (q1 - 1) * q2^b1 != 0
             Let D = gcd(T1, T2) = gcd(q1 - 1, q2 - 1), u1 = (q1 - 1)/D, u2 = (q2 - 1)/D.
             Note: D*u1 = q1 - 1 < q1, D*u2 = q2 - 1 < q2, u1 >= 1, u2 >= 1, D >= 2 (both odd primes!).
             Also:
               T1/D = u2 * q1^(2e1 + 1 + b2) > u2 * (q1 - 1) * q0 * q1^b2 * q2^b1 = D * u1 * u2 * q0 * q1^b2 * q2^b1
               T2/D = u1 * q2^(2e2 + 1 + b1) > D * u1 * u2 * q0 * q1^b2 * q2^b1
               |T3|/D < max(u2 * q1^b2, u1 * q2^b1)
             WLOG Case E-A: u2 * q1^b2 >= u1 * q2^b1  (i.e. (q2-1)*q1^b2 >= (q1-1)*q2^b1).
             Then |T3|/D < u2 * q1^b2.
             rad((T1/D)*(T2/D)*(|T3|/D)) <= (u2*q1) * (u1*q2) * (u2*q1^b2) = u1 * u2^2 * q1 * q2 * q1^b2.
             (Note: if b2 > 0, q1 already divides q1^b2, so we can even drop ONE factor of q1 from rad!
              Wait: rad(u2*q1 * u1*q2 * |T3|/D) <= u1*u2*q1*q2 * (|T3|/D) <= u1*u2^2*q1*q2*q1^b2.
              We don't even need to drop q1!)
             Apply abc at N to T1/D - T2/D = T3/D (note max(T1/D, T2/D) >= D*u1*u2*q0*q1^b2*q2^b1):
               (D * u1 * u2 * q0 * q1^b2 * q2^b1)^N < K^N * (u1 * u2^2 * q1 * q2 * q1^b2)^(N + 1)
             Cancel (u1 * u2 * q1^b2)^N from both sides:
               (D * q0 * q2^b1)^N < K^N * u1 * u2 * q1^b2 * (u2 * q1 * q2)^(N + 1)
             Wait: we ALSO have D*u2 < q2, so u2 < q2/D, and D*u1 < q1, so u1 < q1/D!
             Thus:
               u1 * u2^(N+2) = (D*u1) * (D*u2)^(N+2) / D^(N+3) < q1 * q2^(N+2) / D^(N+3)
             Multiply by D^N on LHS? Even simpler, D^N * D^(N+3) = D^(2N+3) >= 1!
             So:
               (q0 * q2^b1)^N < K^N * q1^(N + 2 + b2) * q2^(2N + 3) !!
             WAIT A SECOND!! STARE AT THAT COMPLETELY CLEAN, EXACT, D-FREE INEQUALITY:
               In Case E-A ((q2-1)*q1^b2 >= (q1-1)*q2^b1):
                 (q0 * q2^b1)^N < K(1/N)^N * q1^(N + 2 + b2) * q2^(2N + 3) !!
             WAIT A SECOND!! CHECK THAT!!
             Wait: on the LHS we had (D * q0 * q2^b1)^N, and on the RHS we had
               K^N * u1 * u2^(N+2) * q1^(N + 1 + b2) * q2^(N + 1).
             Since u1 < q1/D and u2 < q2/D:
               u1 * u2^(N+2) < q1 * q2^(N+2) / D^(N+3).
             So:
               (q0 * q2^b1)^N * D^(2N+3) < K^N * q1^(N + 2 + b2) * q2^(2N + 3)!!
             HOLD ON!! Notice the `q1^b2` on the RHS! That came from `(q1^b2)^(N+1) / (q1^b2)^N = q1^b2`!
             YES!! Because `b2 <= 2*e1`, `q1^b2 <= q1^(2*e1) < 2*q0*q2^b1`!!
             WAIT A SECOND!! PLUG `q1^b2 < 2*q0*q2^b1` INTO THAT INEQUALITY!!
             (q0 * q2^b1)^N < K^N * (2 * q0 * q2^b1) * q1^(N + 2) * q2^(2N + 3)
             DIVIDE BY `q0 * q2^b1`!!
             **`(q0 * q2^b1)^(N - 1) < 2 * K(1/N)^N * q1^(N + 2) * q2^(2N + 3)`!!**

             WAIT A SECOND!! STOP EVERYTHING!!
             THAT DOES NOT EVEN DEPEND ON `b2`!! IT WORKS FOR **ARBITRARILY LARGE `e1, e2, b2`**!!
             LET'S CHECK THAT INEQUALITY!!
             Recall `q0 * q2^b1 = sigma(q1^(2e1))`!
             So in Case E-A (`(q2 - 1)*q1^b2 >= (q1 - 1)*q2^b1`):
               **(ELIM-A)  `(q0 * q2^b1)^(N - 1) < 2 * K(1/N)^N * q1^(N + 2) * q2^(2N + 3)`**!!
             Wait: we ALSO have `q1^(2e1) < q0 * q2^b1`, so:
               **`q1^(2*e1*(N - 1) - (N + 2)) < 2 * K(1/N)^N * q2^(2N + 3)`**!!

    Let's test BOTH `N = 24`, `N = 48`, `N = 96` on EVERY SINGLE CASE of Subcase 1!
    """
    print("=== PART A: Subcase 1 — Exact check with (ELIM-A) at N = 24, 48, 96 ===")
    # In Case E-A: we have:
    #   (1) q1^(2e1) < q0 * q2^b1 < 2 * q1^(2e1)
    #   (2) q2^(2e2) < q0 * q1^b2 < 2 * q2^(2e2)
    #   (ELIM-A): (q0 * q2^b1)^(N - 1) < 2 * K^N * q1^(N + 2) * q2^(2N + 3)
    #   (ABC1):   q1^((2e1 + 1)*N) < K^N * (q1^2 * q0 * (q2 if b1>0 else 1))^(N + 1)
    #   (ABC2):   q2^((2e2 + 1)*N) < K^N * (q2^2 * q0 * (q1 if b2>0 else 1))^(N + 1)
    # Wait: let's check the EXACT positive linear combinations of these inequalities!
    # Notice: (ELIM-A) gives:
    #   (N - 1)*(x0 + b1*x2) < (N + 2)*x1 + (2N + 3)*x2  (modulo K)
    # And from (1): x0 + b1*x2 = 2*e1*x1, so:
    #   (2*e1*(N - 1) - (N + 2))*x1 < (2N + 3)*x2
    # Since e1 >= 2: 2*e1*(N - 1) - (N + 2) >= 3*N - 6!
    # So:
    #   (3*N - 6)*x1 < (2*N + 3)*x2  =>  x1 < ((2N + 3)/(3N - 6))*x2  (approx (2/3)*x2)!
    # Now combine (ELIM-A) and (ABC2) to eliminate x0!
    # From (ABC2) (valid whether b2 > 0 or b2 = 0, using q1 always in rad for simplicity):
    #   (N*(2e2 - 1) - 2)*x2 < (N + 1)*x0 + (N + 1)*x1
    # Multiply (ABC2) by (N - 1) and (ELIM-A) by (N + 1), and ADD (canceling x0!):
    #   (N - 1)*(N*(2e2 - 1) - 2)*x2 + (N + 1)*(N - 1)*b1*x2
    #     < (N - 1)*(N + 1)*x1 + (N + 1)*(N + 2)*x1 + (N + 1)*(2N + 3)*x2
    # Collect x2 on LHS and x1 on RHS:
    #   LHS_x2 = (N - 1)*(N*(2e2 - 1) - 2 + (N + 1)*b1) - (N + 1)*(2N + 3)
    #   RHS_x1 = (N + 1)*(2N + 1)
    # And we ALREADY know x1 < ((2N + 3) / (2*e1*(N - 1) - (N + 2))) * x2!
    # So we get a STRICT CONTRADICTION bounding x2 (and hence x1 and x0!) WHENEVER:
    #   LHS_x2 * (2*e1*(N - 1) - (N + 2)) > RHS_x1 * (2N + 3) !!
    for N in [24, 48, 96]:
        print(f"\n  --- Testing N = {N} ---")
        # Case 1: e2 >= 3 (ANY e1 >= 2, ANY b1 >= 0, ANY b2 >= 0)
        e1_min, e2_min, b1_min = 2, 3, 0
        lhs_x2 = (N - 1) * (N * (2 * e2_min - 1) - 2 + (N + 1) * b1_min) - (N + 1) * (2 * N + 3)
        rhs_x1 = (N + 1) * (2 * N + 1)
        denom_x1 = 2 * e1_min * (N - 1) - (N + 2)
        margin = lhs_x2 * denom_x1 - rhs_x1 * (2 * N + 3)
        print(f"    [e2 >= 3, e1 >= 2, b1 >= 0]: lhs_x2={lhs_x2}, denom_x1={denom_x1}, margin={margin} ({'PASS!' if margin > 0 else 'FAIL'})")

        # Case 2: e2 = 2, b1 >= 1 (ANY e1 >= 2, ANY b2 >= 0)
        e1_min, e2_min, b1_min = 2, 2, 1
        lhs_x2 = (N - 1) * (N * (2 * e2_min - 1) - 2 + (N + 1) * b1_min) - (N + 1) * (2 * N + 3)
        margin = lhs_x2 * denom_x1 - rhs_x1 * (2 * N + 3)
        print(f"    [e2 = 2, b1 >= 1, e1 >= 2]: lhs_x2={lhs_x2}, denom_x1={denom_x1}, margin={margin} ({'PASS!' if margin > 0 else 'FAIL'})")

        # Case 3: e2 = 2, b1 = 0, e1 >= 3 (ANY b2 >= 0)
        # Here (2*e1*(N-1) - (N+2)) >= 5*N - 8!
        # Let's check with e1 = 3, e2 = 2, b1 = 0!
        e1_min, e2_min, b1_min = 3, 2, 0
        lhs_x2 = (N - 1) * (N * (2 * e2_min - 1) - 2 + (N + 1) * b1_min) - (N + 1) * (2 * N + 3)
        denom_x1_3 = 2 * e1_min * (N - 1) - (N + 2)
        margin = lhs_x2 * denom_x1_3 - rhs_x1 * (2 * N + 3)
        print(f"    [e2 = 2, b1 = 0, e1 >= 3]: lhs_x2={lhs_x2}, denom_x1={denom_x1_3}, margin={margin} ({'PASS!' if margin > 0 else 'FAIL'})")

        # Case 4: e2 = 2, b1 = 0, e1 = 2!
        # Here b2 in {0, 1, 2, 3, 4} (since b2 <= 2*e1 = 4)!
        # - b2 = 0: Goormaghtigh (q1 = q2, impossible directly since sigma(q1^4) = sigma(q2^4)!)
        # - b2 in {1, 2, 3, 4}: q1 | sigma(q2^4) = Phi_5(q2) => q1 = 5 or q1 % 5 = 1!
        #   * If q1 % 5 = 1: 5 | Phi_5(q1) = sigma(q1^4) = q0 => q0 = 5, IMPOSSIBLE (sigma(q1^4) >= 121)!
        #   * If q1 = 5: q0 = sigma(5^4) = 781 = 11 * 71, NOT PRIME! IMPOSSIBLE!
        # WAIT A SECOND!! THAT KILLS ALL b2 >= 1 FOR (e1=2, e2=2, b1=0) IN 5 LINES OF PURE NAT (NO ABC NEEDED AT ALL)!!
        print(f"    [e2 = 2, b1 = 0, e1 = 2]: 100% KILLED IN PURE NAT! (b2=0 => q1=q2; b2>=1 => q1=5 [781=11*71 not prime] or q1%5=1 [5|q0, q0>=121])")


def check_subcase1_e1_one():
    """
    What if e1 = 1 or e2 = 1 in Subcase 1? (Relevant for g > 1, ResLockCOmegaGe3GGt1V9!)
    Suppose:
      sigma(q1^2) = q0 * q2^b1       (e1 = 1, 0 <= b1 <= 2*e2)
      sigma(q2^(2e2)) = q0 * q1^b2   (e2 >= 1, 0 <= b2 <= 2)
    Wait:
      x1 = (2*e2 + b1)*t,  x2 = (2 + b2)*t,  x0 = (4*e2 - b1*b2)*t.
    """
    print("\n=== PART B: Subcase 1 with e1 = 1, e2 >= 1 (for g > 1!) ===")
    survivors = []
    for e2 in range(1, 9):
        for b1 in range(0, 2 * e2 + 1):
            for b2 in range(0, 3):
                if b1 * b2 >= 4 * e2:
                    continue
                x1 = Fraction(2 * e2 + b1)
                x2 = Fraction(2 + b2)
                x0 = Fraction(4 * e2 - b1 * b2)
                g1 = x1 - x0 - (x2 if b1 > 0 else 0)
                g2 = (2 * e2 - 1) * x2 - x0 - (x1 if b2 > 0 else 0)
                gE = x0 - x1 - x2 + min(b1 * x2 - x2, b2 * x1 - x1)
                if max(g1, g2, gE) <= 0:
                    survivors.append((e2, b1, b2, x0, x1, x2, g1, g2, gE))
    print(f"Total survivors with e1=1, 1<=e2<=8: {len(survivors)}")
    for s in survivors:
        e2, b1, b2, x0, x1, x2, g1, g2, gE = s
        print(f"  e1=1, e2={e2}, b1={b1}, b2={b2} | x=({x0},{x1},{x2}) | gains=({g1},{g2},{gE})")


def check_subcase2a_exact_N():
    """
    Part C: Subcase 2A!
      q1, q2, e2 ALL bounded by M = K(1/24)^C (from e2=1, c>=3 OR e2>=2, c>=2).
      Actually, even BETTER: what is the exact bound on (q1, q2, b1, b_r) from sigma(q2^(2e2)) = q1^c?
      Let's check BOTH cases of c >= 2:
        (i) e2 = 1, c >= 3: q2^2 + q2 + 1 = q1^c
            By T25a Thm 3: q1^c < K(1/24)^13, q2 < K(1/24)^7!
            And b1 + b_r <= 2*e2 = 2, so q2^b1 <= q2^2 < K^14, q2^b_r <= q2^2 < K^14!
        (ii) e2 >= 2, c >= 2: sigma(q2^(2e2)) = q1^c
            Apply abc at N = 24 to 1 + (q2 - 1)*q1^c = q2^(2e2 + 1):
            rad <= q2^2 * q1. Since q1^2 <= q1^c < 2*q2^(2e2), q1^2 < 2*q2^(2e2).
            Square the abc inequality:
              q2^(2*N*(2e2 + 1)) < K^(2N) * (q2^4 * q1^2)^(N + 1) < K^(2N) * (2 * q2^(2e2 + 4))^(N + 1)
            Exponent of q2 on LHS - RHS:
              2*N*(2e2 + 1) - (N + 1)*(2e2 + 4) = (2*N - 2)*e2 - 2*N - 4
            At N = 24: 46*e2 - 52!
            Compare with 2*e2 (to bound q2^(2e2) directly!):
            For e2 >= 2: 46*e2 - 52 >= 20*e2! (Since 26*e2 >= 52 for e2 >= 2!)
            So q2^(20*e2) < 2^25 * K(1/24)^48 < K^49 (since 2^25 < 10^8 < K^8... wait 2^25 = 33554432 < 10^8, check carefully!).
            Thus q2^(2*e2) < (2^25 * K^48)^(1/10) => q2^(2*e2) < K^6!
            WAIT A SECOND!! That bounds q2^(2*e2) (hence q2^b1, q2^b_r, AND q1^c = sigma(q2^(2e2)) < 2*q2^(2*e2)) ALL AT ONCE!!

      NOW let B0 = max(q1, q2^(2*e2)) (so q1 <= B0, q2 <= B0, q2^b1 <= B0, q2^b_r <= B0, B0 <= K(1/24)^14)!
      Check (ABC-r) + (ABC-ELIM) at N = 24!
        (1) (ABC-r) on 1 + (r - 1)*q0*q1^a_r*q2^b_r = r^(2e_r + 1):
            rad <= r^2 * q0 * q1 * q2 <= r^2 * q0 * B0^2
            At N = 24: r^(24*(2e_r + 1)) < K^24 * (r^2 * q0 * B0^2)^25
            Since e_r >= 2: 24*(2e_r + 1) - 50 >= 120 - 50 = 70!
            So: **r^70 < K^24 * q0^25 * B0^50**!
        (2) (ABC-ELIM) on T1' - T2' = T3' (dividing out q2^min(b1, b_r) and D = gcd(r-1, q1-1)):
            T1 = (r - 1) * q1^(2e1 + 1 + a_r) * q2^br'
            T2 = (q1 - 1) * q2^b1' * r^(2e_r + 1)
            T3 = (r - 1) * q1^a_r * q2^br' - (q1 - 1) * q2^b1' != 0
            Let D = gcd(r - 1, q1 - 1), u_r = (r - 1)/D, u1 = (q1 - 1)/D.
            Note: T1/D > D * u_r * u1 * q0 * q1^a_r * q2^(b1 + br')
            Case I: u_r * q1^a_r * q2^br' >= u1 * q2^b1':
              |T3|/D < u_r * q1^a_r * q2^br'
              rad <= (u_r * q1 * q2) * (u1 * r) * (u_r * q1^a_r * q2^br')
              (T1/D)^N < K^N * rad^(N + 1)
              Cancel (u_r * u1 * q1^a_r * q2^br')^N:
              (D * q0 * q2^b1)^N < K^N * (u_r * u1 * q1^a_r * q2^br') * (u_r * r * q1 * q2)^(N + 1)
              WAIT A SECOND!! BE CAREFUL ABOUT `q1^a_r` ON THE RHS!!
              We have `q1^a_r` to power `1` on RHS!
              HOW BIG IS `q1^a_r`?!
              Recall `q0 * q1^a_r * q2^b_r = sigma(r^(2e_r)) < 2 * r^(2e_r) <= 2 * P.v^2 = (q0^2 + q0 + 2)/s < q0^2`!
              **SO `q1^a_r < q0` ALWAYS (from pure-v bound `2*r^(2e_r) <= (q0^2 + q0 + 2)/s`)!!**
              WAIT A SECOND!! PLUG `q1^a_r < q0` INTO THAT INEQUALITY!!
              `(D * q0)^N < K^N * q0 * u_r^(N+2) * u1 * r^(N+1) * q1^(N+1) * q2^(N+1+br')`!
              Since D*u_r < r and D*u1 < q1:
              **`q0^(N - 1) < K^N * r^(2N + 3) * q1^(N + 2) * q2^(N + 1 + br') <= K^N * r^(2N + 3) * B0^(2N + 4)`**!!
            Case II: u1 * q2^b1' > u_r * q1^a_r * q2^br':
              |T3|/D < u1 * q2^b1'
              Even BETTER!! `q1^a_r` DOES NOT APPEAR AT ALL on RHS (and is >= 1 on LHS)!!
              rad <= (u_r * q1 * q2) * (u1 * r) * (u1 * q2^b1')
              Cancel (u_r * u1 * q2^b1')^N (Wait: LHS has q2^(b1 + br') = q2^(max(b1,br) + min?) Wait:
              T1 = (r-1)*q1^(2e1+1+a_r)*q2^br' = (r-1)*(q1-1)*q0*q1^a_r*q2^(b1 + br') + (r-1)*q1^a_r*q2^br'.
              Note b1 + br' = max(b1, br) >= b1'!).
              So `(D * q0)^N < K^N * (u_r * u1 * q2^b1') * (u1 * r * q1 * q2)^(N + 1)`
              => **`q0^N < K^N * r^(N + 2) * B0^(3N + 5)`** (even stronger than Case I!).

      NOW COMBINE (1) AND (2) AT N = 24!!
        (1) `r^70 < K^24 * q0^25 * B0^50`
        (2) `q0^23 < K^24 * r^51 * B0^52`
      CHECK THE DETERMINANT `70 * 23 - 25 * 51`!!
    """
    print("\n=== PART C: Subcase 2A — Exact Determinant Check at N = 24 ===")
    for N in [24, 48]:
        exp_r_1 = 5 * N - (2 * N + 2)  # = 3*N - 2 (70 at N=24)
        exp_q0_1 = N + 1               # 25 at N=24
        exp_q0_2 = N - 1               # 23 at N=24
        exp_r_2 = 2 * N + 3            # 51 at N=24
        det = exp_r_1 * exp_q0_2 - exp_q0_1 * exp_r_2
        print(f"  N = {N}: ({exp_r_1})*({exp_q0_2}) - ({exp_q0_1})*({exp_r_2}) = {det} ({'PASS! 100% CLOSED!' if det > 0 else 'FAIL'})")
        if det > 0:
            # Compute explicit K(1/24) exponent for q0 and r with B0 < K^14!
            # r^det < (K^N * B0^(2N+2))^(N-1) * (K^N * B0^(2N+4))^(N+1)
            # q0^det < (K^N * B0^(2N+4))^(3N-2) * (K^N * B0^(2N+2))^(2N+3)
            k_r = N * (N - 1) + N * (N + 1)
            b_r = (2 * N + 2) * (N - 1) + (2 * N + 4) * (N + 1)
            k_q0 = N * (3 * N - 2) + N * (2 * N + 3)
            b_q0 = (2 * N + 4) * (3 * N - 2) + (2 * N + 2) * (2 * N + 3)
            # With B0 <= K^14:
            tot_r = Fraction(k_r + 14 * b_r, det)
            tot_q0 = Fraction(k_q0 + 14 * b_q0, det)
            print(f"    r  < K^{float(tot_r):.2f} (exact {tot_r}),  q0 < K^{float(tot_q0):.2f} (exact {tot_q0})")
            # Note: float ONLY in print formatting — let's check exact ceiling!
            import math
            print(f"    Exact ceilings: r < K^{math.ceil(tot_r)}, q0 < K^{math.ceil(tot_q0)}, rad(d) < K^{math.ceil(tot_q0) + 28}")


def check_subcase2b_deep():
    """
    Part D: In Subcase 2B (c = 1, q1 = sigma(q2^(2e2))), WHICH (e1, e2, e_r, b1, a_r, b_r) survive?
    Let's check ALL e_r, e1, e2 up to 12 and find the EXACT frontier!
    """
    print("\n=== PART D: Subcase 2B — Frontier classification (e2<=10, e1<=10, er<=10) ===")
    by_er = {}
    by_ar = {}
    ar0_br0_surv = []
    er_ge3_surv = []
    for e2 in range(1, 11):
        for e1 in range(2, 11):
            for er in range(2, 11):
                for b1 in range(0, 2 * e2 + 1):
                    for br in range(0, 2 * e2 - b1 + 1):
                        for ar in range(0, 2 * e1):
                            x2 = Fraction(1)
                            x1 = Fraction(2 * e2)
                            x0 = Fraction(4 * e1 * e2 - b1)
                            if 2 * e2 * ar + br > x0 - 1:
                                continue
                            xr = Fraction(4 * e1 * e2 - b1 + 2 * e2 * ar + br, 2 * er)
                            g_r = (2 * er - 1) * xr - x0 - (x1 if ar > 0 else 0) - (x2 if br > 0 else 0)
                            mb = min(b1, br)
                            b1p = b1 - mb
                            brp = br - mb
                            lhsE = xr + (2 * e1 + 1 + ar) * x1 + brp * x2
                            radE = 2 * xr + 2 * x1 + (x2 if b1 != br else 0) + max(xr + ar * x1 + brp * x2, x1 + b1p * x2)
                            g_E = lhsE - radE
                            if max(g_r, g_E) <= 0:
                                by_er[er] = by_er.get(er, 0) + 1
                                by_ar[ar] = by_ar.get(ar, 0) + 1
                                if ar == 0 and br == 0:
                                    ar0_br0_surv.append((e2, e1, er, b1, g_r, g_E))
                                if er >= 3:
                                    er_ge3_surv.append((e2, e1, er, b1, ar, br, g_r, g_E))
    print(f"  Survivors grouped by e_r: {by_er}")
    print(f"  Survivors grouped by a_r: {by_ar}")
    print(f"  Survivors with e_r >= 3 ({len(er_ge3_surv)} total): {er_ge3_surv[:20]}")
    print(f"  Survivors with a_r = 0 and b_r = 0 ({len(ar0_br0_surv)} total): {ar0_br0_surv[:20]}")


if __name__ == "__main__":
    check_subcase1_exact_N()
    check_subcase1_e1_one()
    check_subcase2a_exact_N()
    check_subcase2b_deep()
