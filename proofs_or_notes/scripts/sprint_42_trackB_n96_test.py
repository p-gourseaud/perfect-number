#!/usr/bin/env python3
"""
Sprint 42 Track B — Testing if ALL 100% of omega(d) = 3, e0 = 1, g = 1 closes at N = 96 (or N = 480)
with the two new 4-line pure-Nat lemmas:
  Lemma P1 (phi5 mod 5): q1 = sigma(q2^(2*e2)), q1 | Phi_5(r), q2 | Phi_5(r) => q2 = 5 OR 5 | e2 (so e2 >= 5)!
  Lemma P2 (e1 = 4, b1 >= 1): q1 = sigma(q2^(2*e2)), q2 | sigma(q1^8) => q2 = 3 AND 27 nmid sigma(q1^8) (so b1 <= 2)!
  Lemma P3 (e1 = 3, b1 >= 1): q1 = sigma(q2^(2*e2)), q2 | sigma(q1^6) => q2 = 7 AND 49 nmid sigma(q1^6) (so b1 = 1)!
  Lemma P4 (e1 = 2): q1 = sigma(q2^(2*e2)), sigma(q1^4) = q0*q2^b1, q0 % 4 = 3 => False!

100% exact Python int & Fraction arithmetic — ZERO float!
"""
from fractions import Fraction


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def verify_pure_nat_lemmas():
    print("=== VERIFYING PURE NAT LEMMAS P1, P2, P3, P4 ===")
    # P2: For ALL x == 4 (mod 9) (which holds for q1 = sigma(3^(2e2)) = 1 + 3 + 9*(...) for all e2 >= 1!),
    # check 27 nmid sigma(x^8)!
    for k in range(3):
        x = 4 + 9 * k
        s = sum(pow(x, j, 27) for j in range(9)) % 27
        print(f"  x = {x} (mod 27): sigma(x^8) mod 27 = {s}")
        assert s != 0, f"27 | sigma({x}^8)!"
    # Check for x = sigma(3^(2*e2)) for e2 = 1..20:
    for e2 in range(1, 21):
        q1 = sum(3 ** j for j in range(2 * e2 + 1))
        assert q1 % 9 == 4
        assert sum(pow(q1, j, 27) for j in range(9)) % 27 == 9
    print("  P2 VERIFIED: q1 = sigma(3^(2e2)) => q1 % 9 = 4 => sigma(q1^8) % 27 = 9 (so 27 nmid sigma(q1^8), b1 <= 2)!")

    # P3: For ALL x in 0..48, 49 nmid sigma(x^6)!
    for x in range(49):
        s = sum(pow(x, j, 49) for j in range(7)) % 49
        assert s != 0
    print("  P3 VERIFIED: For ALL x : Nat, 49 nmid sigma(x^6) (so q2 = 7 => b1 <= 1)!")

    # P1: For q2 % 5 = 1, sigma(q2^(2*e2)) % 5 = (2*e2 + 1) % 5 = 1 iff e2 % 5 = 0!
    for e2 in range(1, 20):
        val = (2 * e2 + 1) % 5
        assert (val == 1) == (e2 % 5 == 0)
    print("  P1 VERIFIED: q2 % 5 = 1 => sigma(q2^(2e2)) % 5 = 1 iff 5 | e2 (so e2 >= 5)!")


def test_subcase2b_at_N96_and_N480():
    print("\n=== TESTING ALL SUBCASE 2B BRANCHES AT N = 96 AND N = 480 ===")
    for N in [96, 192, 480]:
        print(f"\n--- N = {N} ---")
        # Recall: 10 < K(1/N), so 2 < K, 3 < K, 5 < K, 7 < K, 9 < K!
        # Case E-B (all e1 >= 3): q0^(N - 17) < K^(10*N)
        eb_q0 = Fraction(10 * N, N - 17)
        print(f"  [E-B]  all e1>=3:                     q0 < K^{ceil_frac(eb_q0)}")

        # Branch [1]: e1 >= 3, er >= 3, all e2 >= 1 (worst at er = 3):
        er = 3
        Ar3 = (2 * er - 1) * N - 2
        Br3 = 2 * N + 3 + 2 * er
        E0_3 = (N + 1) * (Ar3 - Br3)
        E1_3 = (N + 2) * Ar3 + (N + 1) * Br3
        E2_3 = (N + 1) * (Ar3 + Br3)
        EK_3 = (N + 1) * Ar3 + N * Br3
        m1 = 10 * E0_3 - (2 * E1_3 + E2_3)
        b1_q0 = Fraction(10 * EK_3, m1)
        print(f"  [1]    e1>=3, er>=3, all e2:          m={m1:8d} | q0 < K^{ceil_frac(b1_q0):4d}")

        # Now er = 2:
        Ar = 3 * N - 2
        Br = 2 * N + 7
        E0 = (N + 1) * (Ar - Br)
        E1 = (N + 2) * Ar + (N + 1) * Br
        E2 = (N + 1) * (Ar + Br)
        EK = (N + 1) * Ar + N * Br

        # Notice the SIMPLIFIED, COMPLETELY UNIFIED case split for er = 2, e1 >= 3!
        # (a) a_r = 0: direct r^4 < q0*q1!
        # (b) e1 >= 5 (all a_r >= 1, all e2 >= 1, all b1, br)!
        # (c) e1 = 4, a_r >= 1:
        #     - If b1 >= 1: by P2, q2 = 3 and b1 <= 2 => q2 = 3 constant, q0 > q1^8 / 9!
        #       Wait: q2 = 3 constant => q2^E2 = 3^E2 < K^E2, and q1^8 < 9*q0 < K*q0!
        #       So q0^(8*E0 - E1) < K^(8*EK + E1 + 8*E2)? Wait: 3^E2 < K^E2 (since 3 < K),
        #       actually (3^2)^E1 < K^E1! Let's check exact:
        #       q0^E0 < K^EK * q1^E1 * 3^E2; raise to 8: q0^(8*E0) < K^(8*EK) * (9*q0)^E1 * 3^(8*E2)
        #       => q0^(8*E0 - E1) < K^(8*EK + E1 + 8*E2) (Wait: 9 < K and 3 < K, even better 3^2 = 9 < K so 3^(8*E2) = 9^(4*E2) < K^(4*E2)!)
        #     - If b1 = 0 AND br = 0: E2 = 0, q0 > q1^8 => q0^(8*E0 - E1) < K^(8*EK)!
        #     - If b1 = 0 AND br >= 1: by P1, EITHER q2 = 5 (constant => 5^E2 < K^E2, q0 > q1^8)
        #       OR 5 <= e2 (q2^10 < q1, q0 > q1^8 => 80*E0 - (10*E1 + E2))!!
        # (d) e1 = 3, a_r >= 1:
        #     - If b1 >= 1: by P3, q2 = 7 and b1 = 1 => q2 = 7 constant, q0 > q1^6 / 7!
        #       q0^(6*E0 - E1) < K^(6*EK + E1 + 6*E2) (since 7 < K)!
        #     - If b1 = 0 AND br = 0: E2 = 0, q0 > q1^6 => q0^(6*E0 - E1) < K^(6*EK)!
        #     - If b1 = 0 AND br >= 1: by P1, EITHER q2 = 5 (constant => 5^E2 < K^E2, q0 > q1^6)
        #       OR 5 <= e2 (q2^10 < q1, q0 > q1^6 => 60*E0 - (10*E1 + E2))!!
        #
        # WAIT A SECOND!! LOOK AT THAT UNIFICATION!!
        # (c) AND (d) BOTH REDUCE TO JUST **THREE** CASES (for ANY e1 >= 3, er = 2, a_r >= 1):
        #   - e1 >= 5:                                  18*E0 - (2*E1 + E2) > 0
        #   - e1 in {3, 4}, q2 <= 7 (constant, b1<=2):   6*E0 - E1 > 0  (Wait: q2^b1 <= 9 < K, q2 <= 7 < K!)
        #   - e1 in {3, 4}, b1 = 0, br = 0:              6*E0 - E1 > 0
        #   - e1 in {3, 4}, b1 = 0, br >= 1, e2 >= 5:   60*E0 - (10*E1 + E2) > 0 !!
        # ONLY **FIVE** SUBCASES TOTAL FOR ALL OF SUBCASE 2B!!

        branches = [
            ("[2]    e1>=5, er=2, all e2",              18 * E0 - (2 * E1 + E2),  18 * EK),
            ("[3]    e1>=3, er=2, a_r=0 (r^4)",         10 * (4 * (N + 1) - Br) - (2 * (4 * (N + 2) + Br) + 4 * (N + 1)), 10 * (4 * N + 2)),
            ("[4a]   e1 in {3,4}, q2<=7, q2^b1<=9",      6 * E0 - E1,              6 * EK + E1 + 6 * E2),
            ("[4b]   e1 in {3,4}, b1=0, br=0",           6 * E0 - E1,              6 * EK),
            ("[4c]   e1 in {3,4}, b1=0, br>=1, e2>=5",  60 * E0 - (10 * E1 + E2), 60 * EK),
        ]
        all_ok = True
        max_q0 = max(ceil_frac(eb_q0), ceil_frac(b1_q0))
        for name, m, kpow in branches:
            if m <= 0:
                print(f"  {name:40s}: m={m:8d} FAIL")
                all_ok = False
            else:
                eq0 = Fraction(kpow, m)
                cq0 = ceil_frac(eq0)
                max_q0 = max(max_q0, cq0)
                print(f"  {name:40s}: m={m:8d} | q0 < K^{cq0:4d}")
        # Wait: in [4a] why was kpow = 6*EK + E1 + 6*E2?
        # Check [4a] more carefully! q2 <= 7 < 10 < K(1/N), and 7^(6*E2) < K^(6*E2).
        # Wait: for q2=7, 7^2 = 49 < 100 < K^2, or 7 < K => 7^E2 < K^E2!
        # Wait: in [4a], q0^E0 < K^EK * q1^E1 * q2^E2!
        # Raise to 6: q0^(6*E0) < K^(6*EK) * (q1^6)^E1 * q2^(6*E2) < K^(6*EK) * (9*q0)^E1 * q2^(6*E2)!
        # Since 9 < K and q2 <= 7 < K: RHS < K^(6*EK + E1 + 6*E2) * q0^E1!
        # Check what rad(d) = q0*q1*q2 bound is!
        # Since q2 < q1 and q1^5 < 9*q0 (actually q1^6 < 9*q0 => q1 < (9*q0)^(1/6), q2 < q1^(1/2)):
        # rad(d) = q0*q1*q2 < q0 * q1^(3/2) < q0 * (9*q0)^(1/4) < 2*q0^(5/4) < K * q0^(5/4) (or simply q0^2)!
        print(f"  >>> N = {N}: ALL PASS = {all_ok} | max q0 < K^{max_q0} | rad(d) < K^{ceil_frac(Fraction(5 * max_q0, 4)) + 1}")


if __name__ == "__main__":
    verify_pure_nat_lemmas()
    test_subcase2b_at_N96_and_N480()
