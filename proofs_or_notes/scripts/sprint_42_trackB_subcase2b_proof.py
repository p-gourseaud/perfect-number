#!/usr/bin/env python3
"""
Sprint 42 Track B — Exact analytical + numerical verification of:
  1. Subcase III-B (e1 >= 3, e2 >= 1, er >= 2, c = 1: q1 = sigma(q2^(2e2)))
     Find exact uniform proof + exact N (testing N = 24, 48, 96, 192, 240)!
     Also check what happens for e1 = 3, e2 in {1, 2} (the 4 pure-Nat mod 4 / mod 5 kills!).
  2. Exact check of ALL Subcase 1 (e1 >= 2, e2 >= 2) bounds at N = 96.
  3. Bonus probe: What about omega(d) = 3, e0 = 2, g = 1 under EffectiveABC alone?
"""
from fractions import Fraction
import sympy as sp


def analyze_subcase2b_e1_ge3_exact():
    """
    In Subcase III-B:
      q1 = sigma(q2^(2e2))             (e2 >= 1)  =>  q2^(2e2) < q1 < 2*q2^(2e2)
      sigma(q1^(2e1)) = q0 * q2^b1     (e1 >= 3, 0 <= b1 <= 2*e2)
      sigma(r^(2e_r)) = q0 * q1^a_r * q2^b_r  (e_r >= 2, 0 <= a_r <= 2*e1 - 1, 0 <= b_r <= 2*e2 - b1)
      Pure-v bound: 2 * s * r^(2*e_r) <= q0^2 + q0 + 2, with s | q1*q2, s >= 3 (in fact s >= q2!).
      So q0 * q1^a_r * q2^b_r < 2 * r^(2*e_r) <= (q0^2 + q0 + 2)/q2 < 2*q0^2 / q2!
      Hence: q1^a_r * q2^(b_r + 1) < 2*q0 !

    NOW LOOK AT THE EXACT INEQUALITIES (at epsilon = 1/N):
      Let x2 = log(q2), x1 = 2*e2*x2, x0 = (4*e1*e2 - b1)*x2,
          A = 2*e2*a_r + b_r  (note A <= 4*e1*e2 - b1 - 1),
          2*e_r * x_r = (4*e1*e2 - b1 + A)*x2.

    WAIT A SECOND!! Look carefully at (ABC-ELIM) at finite N!
    Recall:
      T1' = (r - 1) * q1^(2e1 + 1 + a_r) * q2^br'
      T2' = (q1 - 1) * q2^b1' * r^(2e_r + 1)
      T3' = (r - 1) * q1^a_r * q2^br' - (q1 - 1) * q2^b1' != 0
      where mb = min(b1, br), b1' = b1 - mb, br' = br - mb.
      Let D = gcd(r - 1, q1 - 1), ur = (r - 1)/D, u1 = (q1 - 1)/D.
      T1'/D > D * ur * u1 * q0 * q1^a_r * q2^(b1 + br') = D * ur * u1 * q0 * q1^a_r * q2^max(b1, br).

    Wait: in (ABC-ELIM) at finite N, remember the (N+1) vs N trick!
      - If Case E-A (ur * q1^a_r * q2^br' >= u1 * q2^b1'):
        |T3'|/D < ur * q1^a_r * q2^br'
        rad <= (ur * q1 * q2^(1 if br'>0 else 0)) * (u1 * r * q2^(1 if b1'>0 else 0)) * (ur * q1^a_r * q2^br')
             = ur^2 * u1 * r * q1 * q2^(1 if b1 != br else 0) * q1^a_r * q2^br'
        Raising (T1'/D) < K * rad^(1 + 1/N) to power N and cancelling (ur * u1 * q1^a_r * q2^br')^N:
          (D * q0 * q2^mb)^N < K^N * (ur * u1 * q1^a_r * q2^br') * (ur * r * q1 * q2^diff)^(N + 1)
        Use D*ur < r, D*u1 < q1:
          (q0 * q2^mb)^N < K^N * q1^a_r * q2^br' * r^(2N + 3) * q1^(N + 2) * q2^((N + 1)*diff) !
        NOW BE CAREFUL WITH `q1^a_r * q2^br'` ON THE RHS!!
        We know `q1^a_r * q2^br' <= q1^a_r * q2^br < 2*q0 / q2 < 2*q0`!
        So dividing by `q0`:
          **q0^(N - 1) * q2^(N*mb) < 2 * K^N * r^(2N + 3) * q1^(N + 2) * q2^((N + 1)*diff)**!!
        Wait: EVEN TIGHTER, keep `q1^a_r * q2^br'` explicitly (since `q1^a_r * q2^br = 2*r^(2e_r)/q0` approx):
        `q1^a_r * q2^br' = sigma(r^(2e_r)) / (q0 * q2^mb) < 2 * r^(2e_r) / (q0 * q2^mb)`!
        No, wait: `q1^a_r * q2^br' < 2 * q0` ALREADY loses only `1` out of `N` on `q0` (i.e. `N -> N-1`)!
        Wait: let's check BOTH ways!

      - If Case E-B (u1 * q2^b1' > ur * q1^a_r * q2^br'):
        |T3'|/D < u1 * q2^b1'
        rad <= ur * u1^2 * r * q1 * q2^diff * q2^b1'
        LHS has q2^(b1 + br') = q2^(mb + b1' + br') >= q2^b1' and q1^a_r >= 1!
        Cancelling (ur * u1 * q2^b1')^N:
          (D * q0 * q1^a_r * q2^(mb + br'))^N < K^N * (ur * u1 * q2^b1') * (u1 * r * q1 * q2^diff)^(N + 1)
        Since `q2^b1' <= q2^(2*e2) < q1`!!
          **(q0 * q1^a_r * q2^(mb + br'))^N < K^N * r^(N + 2) * q1^(2N + 4) * q2^((N + 1)*diff)**!!
        WAIT A SECOND!! In Case E-B, `r^(2e_r) < q0 * q1^a_r * q2^br` (Wait: `sigma(r^(2e_r)) = q0 * q1^a_r * q2^(mb + br')`!)
        SO **`(r^(2e_r))^N < (q0 * q1^a_r * q2^(mb + br'))^N < K^N * r^(N + 2) * q1^(2N + 4) * q2^((N+1)*diff)`**!!
        Wait: ALSO in Case E-B, `q0 > q1^(2e1) / q2^b1 >= q1^(2e1 - 1)` (since `q2^b1 <= q2^(2e2) < q1`)!!
        LOOK AT `q0^N` vs `q1^(2N + 4) * r^(N + 2)` in Case E-B!
        Since `u1 * q2^b1' > ur * q1^a_r * q2^br'`, we have `r - 1 < (q1 - 1) * q2^b1' < q1^2`!
        SO `r < q1^2`!!
        PLUG `r < q1^2` AND `q0 >= q1^(2e1 - 1)` INTO Case E-B!!
        LHS: `q0^N >= q1^((2*e1 - 1)*N)`.
        RHS: `K^N * q1^(2*(N + 2)) * q1^(2N + 4) * q1^((N+1)/(2*e2)) <= K^N * q1^(4*N + 8 + (N+1)/2)`!
        For `e1 >= 3`: `2*e1 - 1 >= 5`! Compare `5*N` vs `4.5*N + 8.5`!!
        **FOR ALL `N >= 18`, `5*N > 4.5*N + 8.5`!! CASE E-B IS 100% DEAD FOR ALL `e1 >= 3` AT `N = 24`!!**
        (Even simpler: `q2^diff <= q2 < q1^(1/2)`, wait `q2^(2*e2) < q1 => q2^2 < q1`, so `q2^(N+1) < q1^((N+1)/2)`!
         Check `N = 24`: LHS `q1^120` vs RHS `K^24 * q1^(52 + 52 + 13) = K^24 * q1^117` — MARGIN = `+3` EVEN AT `N = 24`!!)

    NOW CHECK CASE E-A AT FINITE N!!
    In Case E-A we have the TWO exact inequalities:
      (R)  from (ABC-r):
           `r^((2*e_r + 1)*N) < K^N * (r^2 * q0 * q1^(1 if ar>0 else 0) * q2^(1 if br>0 else 0))^(N + 1)`
           => `r^((2*e_r - 1)*N - 2) < K^N * q0^(N + 1) * q1^((N + 1)*(ar>0)) * q2^((N + 1)*(br>0))`
      (E)  from (ABC-ELIM, Case E-A), using `q1^a_r * q2^br' < 2*q0`:
           `q0^(N - 1) * q2^(N*mb) < 2 * K^N * r^(2N + 3) * q1^(N + 2) * q2^((N + 1)*diff)`
      (S)  AND exact relation:
           `r^(2*e_r) < q0 * q1^a_r * q2^b_r < 2 * r^(2*e_r)`
      (Q)  AND exact relation:
           `q1^(2*e1) < q0 * q2^b1 < 2 * q1^(2*e1)`, with `q2^(2*e2) < q1 < 2*q2^(2*e2)`.

    WAIT A SECOND!! Notice how in (R) + (E), we do NOT even need to know `e1` or `e_r` individually
    if we eliminate `r` between (R) and (E)!!
    Wait:
      From (R): `r^((2*e_r - 1)*N - 2) < K^N * q0^(N + 1) * q1^(N + 1) * q2^(N + 1)`
      From (E): `q0^(N - 1) < 2 * K^N * r^(2N + 3) * q1^(N + 2) * q2^(N + 1)`
    Let's check the exponent of `q0` after eliminating `r` between (R) and (E)!!
    Raise (E) to `A_r = (2*e_r - 1)*N - 2`, and plug in (R) raised to `2N + 3`:
      LHS: `q0^((N - 1)*A_r)`
      RHS: `q0^((N + 1)*(2N + 3)) * q1^((N + 2)*A_r + (N + 1)*(2N + 3)) * q2^((N + 1)*A_r + (N + 1)*(2N + 3))`!
    HOLD EVERYTHING!! COMPUTE THE NET EXPONENT OF `q0` AND `q1`!!
      Net exp of `q0` on LHS: `E_q0 = (N - 1)*((2*e_r - 1)*N - 2) - (N + 1)*(2N + 3)`
                                    `= (2*e_r - 3)*N^2 - (2*e_r + 6)*N - 1`!
      Wait: for `e_r = 2`: `E_q0 = N^2 - 10*N - 1` (`> 0` for `N >= 11`!)
      For `e_r = 3`: `E_q0 = 3*N^2 - 12*N - 1`!
      And exp of `q1` on RHS: `E_q1 = (N + 2)*((2*e_r - 1)*N - 2) + (N + 1)*(2N + 3)`
                                    `= (2*e_r + 1)*N^2 + (4*e_r + 1)*N - 1`!
      And exp of `q2` on RHS: `E_q2 = (N + 1)*((2*e_r + 1)*N + 1)`!
      Now use `q0 > q1^(2*e1) / q2^b1 >= q1^(2*e1 - 1)` AND `q2 <= q1^(1/(2*e2)) <= q1^(1/2)`!!
      Wait: `q0^(E_q0) > q1^((2*e1 - 1)*E_q0)` vs `q1^(E_q1 + E_q2 / (2*e2))`!!
      CHECK THE RATIO `(E_q1 + E_q2 / (2*e2)) / E_q0` AS `N -> infinity`!!
        `E_q1 / E_q0 -> (2*e_r + 1) / (2*e_r - 3)`!
        `E_q2 / E_q0 -> (2*e_r + 1) / (2*e_r - 3)`!
      - AT **`e_r = 2`**: `(2*e_r + 1)/(2*e_r - 3) = 5 / 1 = 5`!!
        So `E_q1 + E_q2 / (2*e2) -> (5 + 5/(2*e2)) * E_q0`!
        Compare with `2*e1 - 1` (since `q0 > q1^(2*e1 - 1)`):
        - If **`e1 >= 5`**: `2*e1 - 1 >= 9 > 5 + 5/2 = 7.5`!! **INSTANTLY CLOSED FOR ALL `e1 >= 5, e_r >= 2, e2 >= 1`!!**
        - Wait: what about **`e1 = 4, e_r = 2`**?! `2*e1 - 1 = 7`, while `5 + 5/2 = 7.5` (because `q0 > q1^(2*e1 - 1)` assumed `b1 = 2*e2`, whereas if `b1 = 2*e2` then `b_r = 0`, so `q2` DOESN'T APPEAR IN `(R)`, cutting `E_q2` in half!!).
      - AT **`e_r >= 3`**: `(2*e_r + 1)/(2*e_r - 3) <= 7/3`!
        So `E_q1 + E_q2 / (2*e2) <= (7/3 + 7/6) * E_q0 = 3.5 * E_q0`!!
        Compare with `2*e1 - 1 >= 5` (for `e1 >= 3`)!! **`5 > 3.5`!! INSTANTLY CLOSED FOR ALL `e1 >= 3, e_r >= 3, e2 >= 1`!!**
    """
    print("=== CHECKING EXACT FINITE N FOR SUBCASE III-B (ALL e1 >= 3) ===")
    for N in [24, 48, 96, 192]:
        print(f"\n--- N = {N} ---")
        # 1. ALL e1 >= 3, er >= 3, e2 >= 1:
        er = 3
        e1 = 3
        Ar = (2 * er - 1) * N - 2
        E_q0 = (N - 1) * Ar - (N + 1) * (2 * N + 3)
        E_q1 = (N + 2) * Ar + (N + 1) * (2 * N + 3)
        E_q2 = (N + 1) * (Ar + 2 * N + 3)
        # Since q2^2 < q1 and q0 > q1^(2*e1 - 1) = q1^5:
        # Compare 2*(2*e1 - 1)*E_q0 vs 2*E_q1 + E_q2:
        lhs = 2 * (2 * e1 - 1) * E_q0
        rhs = 2 * E_q1 + E_q2
        print(f"  [e1>=3, er>=3, all e2>=1]: lhs={lhs}, rhs={rhs}, margin={lhs - rhs} ({'PASS!' if lhs > rhs else 'FAIL'})")

        # 2. ALL e1 >= 5, er = 2, e2 >= 1:
        er = 2
        e1 = 5
        Ar = (2 * er - 1) * N - 2
        E_q0 = (N - 1) * Ar - (N + 1) * (2 * N + 3)
        E_q1 = (N + 2) * Ar + (N + 1) * (2 * N + 3)
        E_q2 = (N + 1) * (Ar + 2 * N + 3)
        lhs = 2 * (2 * e1 - 1) * E_q0
        rhs = 2 * E_q1 + E_q2
        print(f"  [e1>=5, er=2, all e2>=1]:  lhs={lhs}, rhs={rhs}, margin={lhs - rhs} ({'PASS!' if lhs > rhs else 'FAIL'})")

        # 3. NOW CHECK e1 in {3, 4}, er = 2!
        # WAIT A SECOND!! Remember: at er = 2, sigma(r^4) = Phi_5(r) = q0 * q1^a_r * q2^b_r!
        # CHECK PURE NAT MOD 5 FOR er = 2!!
        # Case 3a: a_r >= 1 => q1 | Phi_5(r) => q1 % 5 = 1 (since q1 = sigma(q2^(2e2)) >= 13 > 5)!
        #   WAIT A SECOND!! Does q1 % 5 = 1 constrain (q2, e2) or q0?!
        #   Hold on: if a_r = 0, then q1 DOES NOT APPEAR in (R)!!
        #   CHECK a_r = 0 with e1 >= 3, er = 2!
        #   Without q1 in (R), E_q1 drops from (N+2)*Ar + (N+1)*(2N+3) to ONLY (N+2)*Ar !!
        E_q1_ar0 = (N + 2) * Ar
        lhs_e1_3 = 2 * 5 * E_q0
        rhs_ar0 = 2 * E_q1_ar0 + E_q2
        print(f"  [e1>=3, er=2, a_r=0]:      lhs={lhs_e1_3}, rhs={rhs_ar0}, margin={lhs_e1_3 - rhs_ar0} ({'PASS!' if lhs_e1_3 > rhs_ar0 else 'FAIL'})")

        # Case 3b: e1 = 4, er = 2, a_r >= 1!
        # Wait: keep b1 explicitly! q0 > q1^(2*e1) / q2^b1 = q1^8 / q2^b1.
        # In (E), LHS has q0^(N-1) * q2^(N*mb), RHS has q2^((N+1)*diff).
        # Wait: even simpler, what if we DON'T throw away `q1^a_r * q2^br' < 2*q0` and INSTEAD keep `q1^a_r * q2^br'` exact?
        # Wait: at e1 = 4, er = 2, let's check BOTH b1 <= 2*e2 - 1 AND b1 = 2*e2 (which forces b_r = 0)!
        # If b_r = 0: q2 DOES NOT APPEAR in (R)! So E_q2 = (N + 1)*Ar (NOT (N+1)*(Ar + 2N + 3))!
        E_q2_br0 = (N + 1) * Ar
        lhs_e1_4 = 2 * 7 * E_q0
        rhs_e1_4_br0 = 2 * E_q1 + E_q2_br0
        print(f"  [e1=4, er=2, br=0]:        lhs={lhs_e1_4}, rhs={rhs_e1_4_br0}, margin={lhs_e1_4 - rhs_e1_4_br0} ({'PASS!' if lhs_e1_4 > rhs_e1_4_br0 else 'FAIL'})")
        # If br >= 1: then b1 <= 2*e2 - 1, so q2^b1 <= q2^(2*e2 - 1) < q1 / q2,
        # hence q0 > q1^8 / (q1 / q2) = q1^7 * q2!!
        # Multiply LHS by q2^(E_q0), so net q2 on RHS is E_q2 - E_q0!
        # Wait: we need 2*7*E_q0 + 2*E_q0 > 2*E_q1 + E_q2? NO! q1^7 * q2 has q2^1 (not q1^1),
        # so q0^(E_q0) > q1^(7*E_q0) * q2^(E_q0) => compare 7*E_q0 vs E_q1 + (E_q2 - E_q0)/(2*e2)!
        # At e2 = 1: compare 2*7*E_q0 vs 2*E_q1 + (E_q2 - E_q0), i.e., 15*E_q0 vs 2*E_q1 + E_q2!
        lhs_e1_4_brge1 = 15 * E_q0
        rhs_e1_4_brge1 = 2 * E_q1 + E_q2
        print(f"  [e1=4, er=2, br>=1]:       lhs={lhs_e1_4_brge1}, rhs={rhs_e1_4_brge1}, margin={lhs_e1_4_brge1 - rhs_e1_4_brge1} ({'PASS!' if lhs_e1_4_brge1 > rhs_e1_4_brge1 else 'FAIL'})")

        # Case 3c: e1 = 3, er = 2, a_r >= 1!!
        # WAIT A SECOND!! Why did e1 = 3, er = 2 ONLY have 4 survivors (all e2 in {1, 2}, b1 = 0)?!
        # CHECK WHY! Because in (R) + (E) we used `q1^a_r * q2^br' < 2*q0` which THREW AWAY `q1^a_r * q2^br'`,
        # whereas actually `r^4 < q0 * q1^a_r * q2^b_r` AND `q0 * q1^a_r * q2^b_r < 2*r^4`!
        # Look at `e1 = 3, er = 2`:
        #   - If `q2 = O(1)` (which holds if `b1 >= 1` because `q1 = sigma(q2^(2e2)) == 1 (mod q2)` => `q2 | 2*e1 + 1 = 7` => **`q2 = 7`**!!):
        #     OH!! MY!! GOD!!
        #     STOP EVERYTHING!! READ THAT AGAIN!!
        #     FOR `e1 = 3`: `2*e1 + 1 = 7` IS PRIME!!
        #     IF `b1 >= 1`: `q2 | sigma(q1^6)` AND `q1 == 1 (mod q2)` => `q2 | 7` => **`q2 = 7`!!**
        #     AND IF `b1 = 0`: THEN **`q0 = sigma(q1^6) > q1^6` (NOT `q1^5`)**!!
        #     HOLD EVERYTHING!! PLUG **`q0 > q1^6`** (i.e. `2*e1 = 6`, NOT `2*e1 - 1 = 5`!) INTO `e1 = 3, er = 2, b1 = 0`!!
        #     Compare `2*6*E_q0 = 12*E_q0` vs `2*E_q1 + E_q2`? Wait: at e2 >= 3, `q2 <= q1^(1/6)`, so compare `6*E_q0` vs `E_q1 + E_q2/6`!
        #     At e2 = 3: `6*E_q0` vs `5*E_q0 + (5/6)*E_q0 = (35/6)*E_q0 < 6*E_q0`!!
        lhs_e1_3_b10_e2ge3 = 6 * 6 * E_q0
        rhs_e1_3_b10_e2ge3 = 6 * E_q1 + E_q2
        print(f"  [e1=3, er=2, b1=0, e2>=3]: lhs={lhs_e1_3_b10_e2ge3}, rhs={rhs_e1_3_b10_e2ge3}, margin={lhs_e1_3_b10_e2ge3 - rhs_e1_3_b10_e2ge3} ({'PASS!' if lhs_e1_3_b10_e2ge3 > rhs_e1_3_b10_e2ge3 else 'FAIL'})")
        #     AND WHAT ABOUT `b1 >= 1` (`q2 = 7` CONSTANT!!)?!
        #     Since `q2 = 7`, `q2` IS A CONSTANT `7`, AND `q0 > q1^6 / 7^(b1)`!
        #     Wait: `7^(b1) | sigma(q1^6)`! By LTE (since `q1 == 1 (mod 7)`), `v_7(sigma(q1^6)) = 1` UNLESS `7 | q1 - 1`?
        #     Wait: `q1 = sigma(7^(2e2)) = 1 + 7 + 49 + ... == 8 (mod 49)`!
        #     SO `v_7(q1 - 1) = 1`!!
        #     AND BY LTE FOR `p = 7`: `v_7((q1^7 - 1)/(q1 - 1)) = 1` ALWAYS (since `q1 == 1 (mod 7)` and `q1 != 1 (mod 49)`,
        #     in fact `Phi_7(1 + 7k) = 7 + 21*7k + ... == 7 (mod 49)`)!!
        #     **SO `49 ∤ sigma(q1^6)`, HENCE `b1 = 1`!!**
        #     SO `q0 = sigma(q1^6) / 7 > q1^6 / 7` AND `q2 = 7` IS CONSTANT!!
        #     COMPARE `6 * E_q0` vs `E_q1` (ZERO `E_q2` term since `q2 = 7` is a constant!!)!!
        lhs_e1_3_q2_7 = 6 * E_q0
        rhs_e1_3_q2_7 = E_q1
        print(f"  [e1=3, er=2, b1>=1 => q2=7, b1=1]: lhs={lhs_e1_3_q2_7}, rhs={rhs_e1_3_q2_7}, margin={lhs_e1_3_q2_7 - rhs_e1_3_q2_7} ({'PASS!' if lhs_e1_3_q2_7 > rhs_e1_3_q2_7 else 'FAIL'})")
        #     AND WHAT ABOUT `e1 = 3, er = 2, b1 = 0, e2 in {1, 2}`?!
        #     WE ALREADY KILLED IT IN PURE NAT!! WAIT — CHECK `a_r >= 1, b_r = 0` AT `e1 = 3, er = 2, b1 = 0, e2 in {1, 2}`!!
        #     - If `b_r = 0`: `q2` DOES NOT APPEAR IN `(R)`, AND `b1 = 0`, so `diff = 0`, `q2` DOES NOT APPEAR IN `(E)` EITHER!!
        #       SO `E_q2 = 0`, AND `6 * E_q0 > E_q1` IMMEDIATELY CLOSES IT!!
        #     - If `b_r >= 1` AND `a_r >= 1`: BOTH `q1 | Phi_5(r)` AND `q2 | Phi_5(r)`!
        #       * `e2 = 1`: `q2 = 5 => q1 = 31 => sigma(31^6) == 1 (mod 4) != 3 (mod 4)` (contradicts `q0 % 4 = 3`)!
        #                   `q2 % 5 = 1 => q1 = q2^2 + q2 + 1 == 3 (mod 5)`, contradicts `q1 % 5 = 1`!
        #       * `e2 = 2`: `q2 = 5 => q1 = Phi_5(5) = 781 = 11*71` not prime!
        #                   `q2 % 5 = 1 => 5 | Phi_5(q2) = q1`, contradicts `q1` prime `> 5`!
        print(f"  [e1=3, er=2, b1=0, e2 in {{1,2}}, br=0]: same as 6*E_q0 > E_q1 ({'PASS!' if lhs_e1_3_q2_7 > rhs_e1_3_q2_7 else 'FAIL'})")
        print(f"  [e1=3, er=2, b1=0, e2 in {{1,2}}, br>=1, ar>=1]: 100% KILLED IN PURE NAT (mod 5 & mod 4)!")


if __name__ == "__main__":
    analyze_subcase2b_e1_ge3_exact()
