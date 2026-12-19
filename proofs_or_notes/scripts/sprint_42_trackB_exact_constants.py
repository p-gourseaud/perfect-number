#!/usr/bin/env python3
"""
Sprint 42 Track B — Exact Explicit Constants & Factorizations for T26:
  LockCEoOneGOneOmegaThreeComplete.lean
Computes exact integer exponents of K(1/24), K(1/96), K(1/480) for EVERY branch
of Subcase 1, Subcase 2A, and Subcase 2B (100% exact int / Fraction / SymPy, ZERO float!).
"""
from fractions import Fraction
import sympy as sp


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def check_sigma_31_6():
    s = sum(31 ** k for k in range(7))
    fac = sp.factorint(s)
    print(f"sigma(31^6) = {s} = {fac} (prime? {sp.isprime(s)}, mod 4 = {s % 4})")
    print(f"  rad(d) = 5 * 31 * {s} = {5 * 31 * s} < 10^12 (CONSTANT!! Bounded for ALL g >= 1, and killed mod 4 for g = 1!)")


def exact_subcase1_constants():
    """
    Subcase 1: omega(d) = 3, d.pf = {q0, q1, q2}, e1 >= 2, e2 >= 2,
      sigma(q1^(2e1)) = q0 * q2^b1,  sigma(q2^(2e2)) = q0 * q1^b2,
      b1 <= 2*e2, b2 <= 2*e1.
    WLOG (q2 - 1)*q1^b2 >= (q1 - 1)*q2^b1.
    At N = 96 (using 10 < K(1/96) from abc_witness_seven_and_ten_lt_K):
      Note: 10 < K(1/96), so 2 < K(1/96)!
    Equations (exact, NO factor of 2 in ELIM-A because q1^b2 <= q1^(2e1) < q0*q2^b1!):
      (ELIM-A): (q0 * q2^b1)^(N - 1) < K^N * q1^(N + 2) * q2^(2N + 3)
      (1):      q1^(2e1) < q0 * q2^b1
                => q1^(2e1*(N-1) - (N+2)) < K^N * q2^(2N + 3)
      (ABC2):   q2^(N*(2e2 - 1) - 2) < K^N * q0^(N + 1) * q1^(N + 1)
    Eliminate q0 between (ABC2)^(N-1) and (ELIM-A)^(N+1):
      q2^((N-1)*(N*(2e2 - 1) - 2 + (N+1)*b1) - (N+1)*(2N+3))
        < K^(2*N^2) * q1^((N+1)*(2N+1))
    Let A2 = (N-1)*(N*(2e2 - 1) - 2 + (N+1)*b1) - (N+1)*(2N+3)
        B1 = (N+1)*(2N+1)
        D1 = 2*e1*(N-1) - (N+2)
        C2 = 2*N + 3.
    Raise q2^A2 < K^(2*N^2) * q1^B1 to D1, and plug q1^D1 < K^N * q2^C2 raised to B1:
      q2^(A2*D1 - B1*C2) < K^(2*N^2*D1 + N*B1) !
    Then from q1^D1 < K^N * q2^C2:
      q1 < K^((N + C2 * exp_q2) / D1)
    And from (ELIM-A): q0^(N-1) < K^N * q1^(N+2) * q2^(2N+3):
      q0 < K^((N + (N+2)*exp_q1 + (2N+3)*exp_q2) / (N-1)).
    """
    print("\n=== EXACT SUBCASE 1 CONSTANTS AT N = 96 (and N = 480) ===")
    for N in [96, 480]:
        print(f"\n--- Subcase 1 at N = {N} ---")
        cases = [
            ("e2 >= 3, e1 >= 2, b1 >= 0", 2, 3, 0),
            ("e2 = 2, b1 >= 1, e1 >= 2", 2, 2, 1),
            ("e2 = 2, b1 = 0, e1 >= 3", 3, 2, 0),
        ]
        max_rad_exp = 0
        for name, e1, e2, b1 in cases:
            A2 = (N - 1) * (N * (2 * e2 - 1) - 2 + (N + 1) * b1) - (N + 1) * (2 * N + 3)
            B1 = (N + 1) * (2 * N + 1)
            D1 = 2 * e1 * (N - 1) - (N + 2)
            C2 = 2 * N + 3
            det = A2 * D1 - B1 * C2
            assert det > 0, f"det <= 0 for {name} at N={N}"
            exp_q2 = Fraction(2 * N * N * D1 + N * B1, det)
            exp_q1 = (Fraction(N) + C2 * exp_q2) / D1
            exp_q0 = (Fraction(N) + (N + 2) * exp_q1 + (2 * N + 3) * exp_q2) / (N - 1)
            exp_rad = exp_q0 + exp_q1 + exp_q2
            c_q2, c_q1, c_q0, c_rad = map(ceil_frac, (exp_q2, exp_q1, exp_q0, exp_rad))
            max_rad_exp = max(max_rad_exp, c_rad)
            print(f"  {name}: det={det} | q2 < K^{c_q2}, q1 < K^{c_q1}, q0 < K^{c_q0}, rad(d) < K^{c_rad}")
        print(f"  >>> UNIFIED Subcase 1 at N={N}: rad(d) < K(1/{N})^{max_rad_exp}!")


def exact_subcase2b_constants():
    """
    Compute EXACT K(1/480) exponents for EVERY branch of Subcase 2B at N = 480!
    Remember: 10 < K(1/480), so 2 < K(1/480), 7 < K(1/480), 16 < K(1/480)^2!
    Exact equations (Case E-A):
      (R)    r^Ar < K^N * q0^(N + 1) * q1^((N + 1)*h_a) * q2^((N + 1)*h_b)
      (E_sh) q0^(N + 1) < 2 * K^N * r^Br * q1^(N + 2) * q2^((N + 1)*diff)
      where Ar = (2*er - 1)*N - 2, Br = 2*N + 3 + 2*er, and 2 < K, so 2*K^N < K^(N+1)!
    Combine (E_sh)^Ar with (R)^Br:
      q0^E0 < K^((N+1)*Ar + N*Br) * q1^E1 * q2^E2
      where E0 = (N+1)*(Ar - Br), E1 = (N+2)*Ar + (N+1)*h_a*Br, E2 = (N+1)*(diff*Ar + h_b*Br).
    Wait: once we bound q1 (and q2 < q1^(1/2)), how do we bound q0?
      Wait: in Subcase 2B, q0 < 2*q1^(2*e1), where e1 could be large in Branches [1], [2], [3]!
      HOLD EVERYTHING!! STOP AND CHECK THIS!!
      IF e1 IS ARBITRARY (e.g. e1 >= 5 in Branch [2], or e1 >= 3 in Branch [1] / [3]):
      WE MUST BOUND **q0** DIRECTLY (NOT JUST q1)!!
      CHECK HOW q0 IS BOUNDED IN BRANCHES [1], [2], [3]!!
      Look at `q0^E0 < K^EK * q1^E1 * q2^E2`:
      Since `q2 < q1^(1/2)`, RHS `< K^EK * q1^(E1 + E2/2)`.
      AND `q1^(2*e1 - 1) < q0` => `q1 < q0^(1/(2*e1 - 1))`!
      PLUG `q1 < q0^(1/(2*e1 - 1))` INTO `q0^E0 < K^EK * q1^(E1 + E2/2)`!!
      THEN `q0^(E0 - (E1 + E2/2)/(2*e1 - 1)) < K^EK`!!
      THAT BOUNDS **q0 DIRECTLY** (INDEPENDENT OF e1 AND e2 AND er!!),
      AND SINCE `q2 < q1 < q0` (because `q0 > q1^(2*e1 - 1) >= q1^5 > q1 > q2`!!),
      BOUNDING `q0 < K^C` IMMEDIATELY BOUNDS **`q1 < q0`, `q2 < q0`, AND `rad(d) = q0*q1*q2 < q0^3 < K^(3*C)`**!!
      **WHAT A CLEAN MIRACLE!!**
    """
    print("\n=== EXACT SUBCASE 2B CONSTANTS AT N = 480 (BOUNDING q0 DIRECTLY!) ===")
    N = 480
    # Also check Case E-B (for all e1 >= 3, at N = 24 or N = 480!):
    # Case E-B: q0^N < K^N * r^(N+2) * q1^(2N+4) * q2^(N+1), with r < q1^2, q2^2 < q1, q0 > q1^5:
    # q0^(2*N) < K^(2*N) * q1^(9*N + 17) < K^(2*N) * q0^((9*N + 17)/5)
    # => q0^(10*N - (9*N + 17)) = q0^(N - 17) < K^(10*N) !
    # At N = 24: q0^7 < K^240 => q0 < K^35!
    # At N = 480: q0^463 < K^4800 => q0 < K^11!
    for n_eb in [24, 96, 480]:
        exp_q0_eb = Fraction(10 * n_eb, n_eb - 17)
        print(f"  [Case E-B, all e1>=3] at N={n_eb}: q0 < K^{ceil_frac(exp_q0_eb)} (exact {exp_q0_eb})")

    # Now ALL 10 branches of Case E-A at N = 480!
    max_q0 = 0
    max_rad = 0

    def report(name, lhs_q0_pow, rhs_K_pow, e1_rel="q1<q0^(1/5)"):
        nonlocal max_q0, max_rad
        assert lhs_q0_pow > 0, f"FAIL on {name}: {lhs_q0_pow}"
        eq0 = Fraction(rhs_K_pow, lhs_q0_pow)
        cq0 = ceil_frac(eq0)
        # Since q2^2 < q1 and q1^5 < q0 (or q1^6 < 7*q0):
        # Always q1 < q0 and q2 < q0, so rad(d) = q0*q1*q2 < q0^3 (actually q0^(1 + 1/5 + 1/10) = q0^(13/10)!)
        crad = ceil_frac(eq0 * Fraction(13, 10)) + 1
        max_q0 = max(max_q0, cq0)
        max_rad = max(max_rad, crad)
        print(f"  {name:36s}: q0 < K^{cq0:4d} (exact {float(eq0):7.2f}), rad(d) < K^{crad:4d}")

    # Wait: NO float even in print! Let's compute exact Fraction!
    # Branch 1: e1 >= 3, er >= 3, all e2 >= 1 (NOTE: check monotonicity in er >= 3!)
    # WAIT A SECOND!! CHECK MONOTONICITY IN er >= 3!!
    # In Branch 1, Ar = (2*er - 1)*N - 2, Br = 2*N + 3 + 2*er.
    # EK = (N+1)*Ar + N*Br.
    # Margin = 10*(N+1)*(Ar - Br) - (2*((N+2)*Ar + (N+1)*Br) + (N+1)*(Ar + Br))
    #        = (7*N + 5)*Ar - (13*N + 13)*Br.
    # Check ratio EK / Margin as a function of er >= 3!
    # Both EK and Margin are linear in er:
    #   d(EK)/d(er) = 2*N*(N+1) + 2*N = 2*N*(N+2)
    #   d(Margin)/d(er) = 2*N*(7*N + 5) - 2*(13*N + 13) = 14*N^2 - 16*N - 26!
    # Since (EK / Margin) at er=3 vs slope ratio 2*N*(N+2) / (14*N^2 - 16*N - 26) ≈ 1/7:
    # Let's check for er = 3, 4, 5, 100!
    print("\n  --- Branch 1 monotonicity in er >= 3 ---")
    for er in [3, 4, 5, 100]:
        Ar = (2 * er - 1) * N - 2
        Br = 2 * N + 3 + 2 * er
        E0 = (N + 1) * (Ar - Br)
        E1 = (N + 2) * Ar + (N + 1) * Br
        E2 = (N + 1) * (Ar + Br)
        EK = (N + 1) * Ar + N * Br
        # q0^(10*E0 - 2*E1 - E2) < K^(10*EK)
        m = 10 * E0 - (2 * E1 + E2)
        eq0 = Fraction(10 * EK, m)
        print(f"    er={er:3d}: q0 < K^{ceil_frac(eq0)} (exact {eq0.numerator}/{eq0.denominator} ~ {eq0.numerator // eq0.denominator})")
        if er == 3:
            max_q0 = max(max_q0, ceil_frac(eq0))

    # Branch 2..5 at er = 2:
    er = 2
    Ar = 3 * N - 2
    Br = 2 * N + 7
    E0 = (N + 1) * (Ar - Br)
    E1 = (N + 2) * Ar + (N + 1) * Br
    E2 = (N + 1) * (Ar + Br)
    EK = (N + 1) * Ar + N * Br

    branches_er2 = [
        ("[2] e1>=5, er=2, all e2",            18 * E0 - (2 * E1 + E2),             18 * EK),
        ("[3] e1>=3, er=2, a_r=0 (r^4)",       10 * (4 * (N + 1) - Br) - (2 * (4 * (N + 2) + Br) + 4 * (N + 1)), 10 * (4 * N + 2)),
        ("[4a] e1=4, er=2, br=0",              14 * E0 - (2 * E1 + (N + 1) * Ar),   14 * EK),
        ("[4b] e1=4, er=2, br>=1, e2>=2",      29 * E0 - (4 * E1 + E2),             29 * EK),
        ("[4c] e1=4, er=2, br>=1, e2=1, b1=0", 16 * E0 - (2 * E1 + E2),             16 * EK),
        ("[4d] e1=4, er=2, e2=1, b1=br=1",     15 * E0 - (2 * E1 + (N + 1) * Br),   15 * EK),
        ("[5a] e1=3, er=2, b1>=1 (q2=7,b1=1)",  6 * E0 - E1,                         6 * EK + E0 + E2),  # 7 < K => 7^E0 * 7^E2 < K^(E0+E2)!
        ("[5b] e1=3, er=2, b1=0, br=0",         6 * E0 - E1,                         6 * EK),
        ("[5c] e1=3, er=2, b1=0, br>=1, e2>=3",36 * E0 - (6 * E1 + E2),             36 * EK),
    ]
    print("\n  --- Branches [2]..[5c] at er = 2, N = 480 ---")
    for name, m, kpow in branches_er2:
        assert m > 0, f"FAIL {name}: {m}"
        eq0 = Fraction(kpow, m)
        cq0 = ceil_frac(eq0)
        # Since q0 > q1^5/7 and q2^2 < q1: q1*q2 < q1^(3/2) < (7*q0)^(3/10) < q0^(1/2) => rad(d) = q0*q1*q2 < q0^2!
        crad = ceil_frac(eq0 * Fraction(3, 2)) + 1
        max_q0 = max(max_q0, cq0)
        max_rad = max(max_rad, crad)
        print(f"    {name:38s}: margin={m:7d} | q0 < K^{cq0:4d} (int part {kpow // m:4d}) | rad < K^{crad:4d}")
    print(f"\n  >>> OVERALL Subcase 2B at N = 480: q0 < K(1/480)^{max_q0}, rad(d) < K(1/480)^{max_rad}!")

    # WAIT A SECOND!! Check N = 960 or N = 1200 for [5c] just to see how small the exponent gets!
    for N_hi in [480, 720, 960]:
        Ar = 3 * N_hi - 2
        Br = 2 * N_hi + 7
        E0 = (N_hi + 1) * (Ar - Br)
        E1 = (N_hi + 2) * Ar + (N_hi + 1) * Br
        E2 = (N_hi + 1) * (Ar + Br)
        EK = (N_hi + 1) * Ar + N_hi * Br
        m5c = 36 * E0 - (6 * E1 + E2)
        eq0 = Fraction(36 * EK, m5c)
        print(f"    [5c] sensitivity at N={N_hi}: q0 < K(1/{N_hi})^{ceil_frac(eq0)}")


if __name__ == "__main__":
    check_sigma_31_6()
    exact_subcase1_constants()
    exact_subcase2b_constants()
