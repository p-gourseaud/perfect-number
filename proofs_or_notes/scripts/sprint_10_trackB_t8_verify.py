#!/usr/bin/env python3
"""
Sprint 10 — Track B (T8: LockCOmegaTwoDeep.lean)
Exact verification & active counterexample hunting (ZERO float: int / Fraction / sympy only).

Covers:
  Battery 1.1: Nagell-Ljunggren sigma(q^(2e)) = r^c and rad^9 < c_abc^8
  Battery 1.2: LTE v_{q1}(sigma(q0^(2e0))) = v_{q1}(2e0 + 1) and edge-case traps
  Battery 1.3: The 4 hyper-rigid survivors S1, S2, S3, S4 (obstructions, congruences, prime pairs)
  Battery 2.1: Exact Fraction abc exponents (eps = 1/24) for Branch 1 & Branch 2a
  Battery 2.2: Exact Fraction abc exponents (eps = 1/24) for Branch 2b (1 < g = q1^b, e0 >= 3),
               coprimality D = gcd(a, b) = 1 proof & check, s in {1, q1} proof & check,
               and explicit M0^E bounds.
"""

from fractions import Fraction
from math import gcd
import sympy as sp


def sigma_prime_pow(q: int, exp: int) -> int:
    """Exact sigma(q^exp) = (q^(exp+1) - 1) // (q - 1) for prime q."""
    return (pow(q, exp + 1) - 1) // (q - 1)


def padic_val(p: int, n: int) -> int:
    """Exact p-adic valuation v_p(n) for n > 0, prime p."""
    assert n > 0 and p >= 2
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def radical_int(n: int) -> int:
    """Exact squarefree kernel rad(n) for n > 0."""
    assert n > 0
    r = 1
    for p in sp.factorint(n):
        r *= p
    return r


def is_prime_power_ge2(n: int):
    """If n = y^c with c >= 2, returns (base, max_c, is_prime_base); else None."""
    pp = sp.perfect_power(n)
    if not pp:
        return None
    base, exp = pp
    return (int(base), int(exp), bool(sp.isprime(int(base))))


def battery_1_1():
    print("=" * 78)
    print("BATTERY 1.1 — Nagell-Ljunggren sigma(q^(2e)) = r^c & rad^9 < c_abc^8")
    print("=" * 78)
    odd_primes = [p for p in sp.primerange(3, 501)]
    sols_c2 = []
    sols_cge3 = []
    sols_composite_base = []

    for q in odd_primes:
        for e in range(1, 21):  # 2e+1 up to 41 (covers <= 31 and beyond)
            val = sigma_prime_pow(q, 2 * e)
            pp = is_prime_power_ge2(val)
            if pp is not None:
                base, exp, is_p = pp
                rec = (q, e, 2 * e + 1, base, exp, is_p)
                if is_p:
                    if exp == 2:
                        sols_c2.append(rec)
                    else:
                        sols_cge3.append(rec)
                else:
                    sols_composite_base.append(rec)

    print(f"Domain tested: odd primes q <= 500 ({len(odd_primes)} primes), 1 <= e <= 20 (2e+1 <= 41)")
    print(f"Prime-power solutions with c = 2 : {sols_c2}")
    print(f"Prime-power solutions with c >= 3: {sols_cge3}")
    print(f"Composite-base perfect-power solutions: {sols_composite_base}")

    # Sanity check: composite q = 18, e = 1 -> 18^2 + 18 + 1 = 343 = 7^3
    val18 = (18**3 - 1) // 17
    print(f"Sanity check composite base q=18, e=1: (18^3-1)/17 = {val18} = 7^3 ({val18 == 7**3})")

    # Symbolic Fraction verification of rad^9 < c_abc^8 for a = 1, b = (q-1)*r^c, c_abc = q^(2e+1)
    # Inequality chain:
    #   rad(a*b*c_abc) <= (q - 1) * r * q
    #   rad^3 <= (q - 1)^2 * ((q - 1) * r^3) * q^3
    # Since c >= 3: (q - 1) * r^3 <= (q - 1) * r^c = b < c_abc = q^(2e+1)
    # Since q >= 3: (q - 1)^2 < q^2 (strict)
    # Therefore: rad^3 < q^2 * q^(2e+1) * q^3 = q^(2e+6)
    # Hence: rad^9 < q^(3*(2e+6)) <= q^(8*(2e+1)) = c_abc^8
    e_sym = sp.Symbol("e", integer=True, positive=True)
    diff_exp = sp.expand(8 * (2 * e_sym + 1) - 3 * (2 * e_sym + 6))
    print(f"Symbolic exponent gap 8*(2e+1) - 3*(2e+6) = {diff_exp} (equals 0 at e=1, >= 0 for e>=1)")
    assert diff_exp == 10 * e_sym - 10

    # Numerical exact check of rad(a*b*c_abc)^9 < c_abc^8 on hypothetical (q, e, c, r)
    # satisfying q >= 3, e >= 1, c >= 3, r >= 2, (q-1)*r^c < q^(2e+1)
    tested_triples = 0
    max_ratio = Fraction(0)
    tightest = None
    for q in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 47, 97, 199]:
        for e in range(1, 8):
            c_abc = pow(q, 2 * e + 1)
            for c in [3, 4, 5, 7]:
                # largest r with (q-1)*r^c < c_abc
                r_max, _ = sp.integer_nthroot((c_abc - 1) // (q - 1), c)
                r_max = int(r_max)
                if r_max < 2:
                    continue
                for r in sorted(set([2, 3, r_max, max(2, r_max - 1)])):
                    if (q - 1) * pow(r, c) >= c_abc:
                        continue
                    rad_ub = (q - 1) * r * q
                    rad_exact = radical_int((q - 1) * r * q)
                    assert pow(rad_ub, 3) < pow(q, 2 * e + 6), f"rad^3 failed for {(q, e, c, r)}"
                    assert pow(rad_ub, 9) < pow(c_abc, 8), f"rad^9 failed for {(q, e, c, r)}"
                    assert pow(rad_exact, 9) < pow(c_abc, 8)
                    ratio_ub = Fraction(pow(rad_ub, 9), pow(c_abc, 8))
                    if ratio_ub > max_ratio:
                        max_ratio = ratio_ub
                        tightest = (q, e, c, r, rad_ub, c_abc)
                    tested_triples += 1
    print(f"Verified rad_ub^3 < q^(2e+6) and rad_ub^9 < c_abc^8 on {tested_triples} extreme cases (0 failures).")
    print(f"Tightest upper-bound ratio (rad_ub^9 / c_abc^8) at (q,e,c,r)={tightest[:4]}: "
          f"{max_ratio} (< 1: {max_ratio < 1})")


def battery_1_2():
    print("\n" + "=" * 78)
    print("BATTERY 1.2 — LTE v_{q1}(sigma(q0^(2e0))) = v_{q1}(2e0 + 1)")
    print("=" * 78)
    # Part A: q0 = sigma(q1^(2e1)) prime, q1 <= 50, 2e1+1 prime <= 23, 1 <= e0 <= 100
    odd_primes_50 = list(sp.primerange(3, 51))
    odd_exp_primes = list(sp.primerange(3, 24))
    prime_q0_cases = []
    lte_checks_A = 0
    lte_failures_A = []

    for q1 in odd_primes_50:
        for p_exp in odd_exp_primes:
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if sp.isprime(q0):
                prime_q0_cases.append((q1, e1, q0))
                # Use modular arithmetic for huge q0 when needed, or exact for moderate q0
                # Actually let's compute exact v_{q1}((q0^(2e0+1) - 1) // (q0 - 1)) via modular power!
                # Wait: for v_{q1}((q0^m - 1)/(q0 - 1)), let k = v_{q1}(q0 - 1) and M = v_{q1}(m).
                # To test WITHOUT assuming LTE, compute (q0^m - 1) mod q1^(k + M + 2) using pow(q0, m, mod)!
                k = padic_val(q1, q0 - 1)
                for e0 in range(1, 101):
                    m = 2 * e0 + 1
                    expected = padic_val(q1, m)
                    mod = pow(q1, k + expected + 2)
                    rem = (pow(q0, m, mod) - 1) % mod
                    # Exact v_{q1}(q0^m - 1) provided rem != 0
                    assert rem != 0, f"Unexpected higher valuation at {(q1, e1, q0, e0)}"
                    v_num = padic_val(q1, rem)
                    v_sigma = v_num - k
                    if v_sigma != expected:
                        lte_failures_A.append((q1, e1, q0, e0, v_sigma, expected))
                    lte_checks_A += 1

    print(f"Found {len(prime_q0_cases)} prime pairs (q1, e1, q0=sigma(q1^(2e1))) with q1<=50, 2e1+1<=23.")
    print(f"Tested {lte_checks_A} triples (q1, e1, e0) with 1 <= e0 <= 100: {len(lte_failures_A)} counterexamples.")

    # Part B: Direct exact sigma(q0^(2e0)) check (no modular shortcut) for all prime q1 <= 50,
    # prime q0 <= 300 with q0 % q1 == 1, 1 <= e0 <= 30
    lte_checks_B = 0
    lte_failures_B = []
    for q1 in odd_primes_50:
        for q0 in sp.primerange(3, 301):
            if q0 % q1 != 1:
                continue
            for e0 in range(1, 31):
                sig = sigma_prime_pow(q0, 2 * e0)
                v_sig = padic_val(q1, sig)
                v_exp = padic_val(q1, 2 * e0 + 1)
                if v_sig != v_exp:
                    lte_failures_B.append((q1, q0, e0, v_sig, v_exp))
                lte_checks_B += 1
    print(f"Direct exact sigma test (prime q1<=50, prime q0<=300, q0%q1=1, e0<=30): "
          f"{lte_checks_B} cases, {len(lte_failures_B)} counterexamples.")

    # Part C: Edge-case counterexample hunt (missing hypotheses!)
    # 1) Non-prime q0 = 49 = 7^2 == 1 (mod 3), e0 = 2 (2e0+1 = 5)
    sig_49_4 = int(sp.divisor_sigma(49**4, 1))
    print(f"TRAP CHECK 1 (composite q0=49, q1=3, e0=2): sigma(49^4) = {sig_49_4}, "
          f"v_3(sigma(49^4)) = {padic_val(3, sig_49_4)} != v_3(5) = {padic_val(3, 5)} -> hq0.Prime MANDATORY!")
    # 2) q0 = 1 (not prime, 1 % q1 == 1), q1 = 3, e0 = 1: v_3(sigma(1)) = 0 != v_3(3) = 1
    print(f"TRAP CHECK 2 (q0=1, q1=3, e0=1): v_3(sigma(1)) = 0 != v_3(3) = 1 -> equality needs q0 > 1 / Prime!")
    # 3) q1 = 2 (even prime), odd prime q0 <= 100, e0 <= 20
    q1_2_fail = 0
    for q0 in sp.primerange(3, 101):
        for e0 in range(1, 21):
            if padic_val(2, sigma_prime_pow(q0, 2 * e0)) != padic_val(2, 2 * e0 + 1):
                q1_2_fail += 1
    print(f"EDGE CHECK 3 (q1=2, odd prime q0<=100, e0<=20): {q1_2_fail} failures (both valuations always 0 since 2e0+1 odd).")


def battery_1_3():
    print("\n" + "=" * 78)
    print("BATTERY 1.3 — The 4 Hyper-Rigid Survivors (S1, S2, S3, S4)")
    print("=" * 78)

    # ------------------------------------------------------------------
    # UNIVERSAL THEOREM CHECK for ALL c1 = 1 (q0 = q2 = sigma(q1^(2e1))):
    # Does q0 | g + 1 EVER happen for g = q1^b?
    # Proof: q1^(2e1+1) == 1 (mod q0), so (q1^b)^(2e1+1) == 1 (mod q0).
    # If q1^b == -1 (mod q0), then 1 == (-1)^(2e1+1) == -1 (mod q0), impossible for odd q0!
    # Consequence: q0 nmid (g + 1), hence gcd(a, b) = 1 AND q0 nmid P.s, so P.s in {1, q1} ALWAYS!
    # ------------------------------------------------------------------
    universal_fail = 0
    for q1 in sp.primerange(3, 100):
        for p_exp in sp.primerange(3, 20):
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if not sp.isprime(q0):
                continue
            for b in range(0, 2 * p_exp + 2):
                if (pow(q1, b, q0) + 1) % q0 == 0:
                    universal_fail += 1
    print(f"[UNIVERSAL c1=1 CHECK] q0 | (q1^b + 1) for q0=sigma(q1^(2e1)): {universal_fail} hits "
          f"(PROVED IMPOSSIBLE since ord_{'{q0}'}(q1) | (2e1+1) is odd -> D=gcd(a,b)=1 & P.s in {{1, q1}} ALWAYS!)")

    # ------------------------------------------------------------------
    # SURVIVOR S1: g = 1, e0 = 1, q0 = sigma(q1^(2e1)) prime, p = q0^2 + q0 + 1 prime,
    #              q0 % 4 = 3, q0 % 3 != 1, 2*s*v^2 = q0^2 + q0 + 2, s in {1, q1}.
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S1 (g = 1, e0 = 1) ---")
    s1_q0_candidates = []
    s1_violations = []
    s1_both_prime = []
    for q1 in sp.primerange(3, 201):
        for p_exp in sp.primerange(3, 44):
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if not sp.isprime(q0):
                continue
            if q0 % 4 == 3 and q0 % 3 != 1:
                s1_q0_candidates.append((q1, p_exp, e1, q0))
                if not (q1 % 12 == 1 and p_exp % 12 == 11 and e1 >= 5):
                    s1_violations.append((q1, p_exp, e1, q0))
                # Check bounds 13^10 < q0, 13^20 < p
                p = q0 * q0 + q0 + 1
                assert 13**10 < q0
                assert 13**20 < p
                # Check p prime (note: isprime uses deterministic Miller-Rabin / BPSW)
                if sp.isprime(p):
                    s1_both_prime.append((q1, p_exp, e1, q0 % 16, p % 48, q0.bit_length(), p.bit_length()))
                    # Check if p + 1 = 2 * v^2 (since s = 1 forced!)
                    half = (p + 1) // 2
                    root, is_sq = sp.integer_nthroot(half, 2)
                    if is_sq:
                        print(f"  !!! S1 EXACT SQUARE HIT: (q1={q1}, 2e1+1={p_exp})")

    print(f"S1 candidates (q1<=200, 2e1+1<=43, q0 prime, q0%4=3, q0%3!=1): {len(s1_q0_candidates)}")
    print(f"S1 violations of (q1%12=1 & (2e1+1)%12=11 & e1>=5): {len(s1_violations)}")
    print(f"S1 simultaneous primes (q0 prime & p=q0^2+q0+1 prime): {len(s1_both_prime)}")
    for item in s1_both_prime:
        print(f"  (q1={item[0]}, 2e1+1={item[1]}, e1={item[2]}, q0%16={item[3]}, p%48={item[4]}, "
              f"bits(q0)={item[5]}, bits(p)={item[6]})")
    # Also check (q1=13, 2e1+1=11) explicitly!
    q0_13_11 = sigma_prime_pow(13, 10)
    p_13_11 = q0_13_11**2 + q0_13_11 + 1
    print(f"  Explicit minimal (q1=13, 2e1+1=11): q0={q0_13_11} (prime={sp.isprime(q0_13_11)}, "
          f"q0%16={q0_13_11%16}), p={p_13_11} (prime={sp.isprime(p_13_11)}, p%48={p_13_11%48}), "
          f"q0>13^10: {q0_13_11 > 13**10}, p>13^20: {p_13_11 > 13**20}")

    # Check S1 obstruction: s = q1 is IMPOSSIBLE because q0 == 1 (mod q1) => q0^2+q0+2 == 4 (mod q1)!
    # So s = 1 ALWAYS in S1, hence q0 % 16 == 15 ALWAYS!
    # Check what (q1 mod 16, (2e1+1) mod 16) pairs give q0 % 16 == 15 (given q1 % 4 == 1, 2e1+1 % 4 == 3):
    s1_mod16_allowed = []
    for r1 in [1, 5, 9, 13]:
        for re in [3, 7, 11, 15]:
            # sum_{i=0}^{re-1} r1^i mod 16
            val = sum(pow(r1, i, 16) for i in range(re)) % 16
            if val == 15:
                s1_mod16_allowed.append((r1, re))
    print(f"S1 NEW OBSTRUCTION: q0^2+q0+2 == 4 (mod q1) => q1 nmid s*v => P.s = 1 FORCED => q0 % 16 = 15 FORCED!")
    print(f"S1 allowed (q1 % 16, (2e1+1) % 16) for q0 % 16 = 15: {s1_mod16_allowed}")
    # Check quadratic residues for 2*v^2 = q0^2 + q0 + 2 mod M for M in [8, 16, 32, 3, 9, 5, 7, 12, 24]
    print("S1 local solvability of q0^2 + q0 + 2 == 2*v^2 (mod M) with gcd(q0, M)=1 (or odd q0), q0%4=3, q0%3=2:")
    for M in [8, 16, 32, 3, 9, 5, 7, 12, 24]:
        v_sq_set = set((2 * v * v) % M for v in range(M) if gcd(v, 2) == 1)
        ok_q0 = []
        for q0r in range(M):
            if M % 2 == 0 and q0r % 2 == 0:
                continue
            if M % 4 == 0 and q0r % 4 != 3:
                continue
            if M % 3 == 0 and q0r % 3 != 2:
                continue
            if (q0r * q0r + q0r + 2) % M in v_sq_set:
                ok_q0.append(q0r)
        print(f"  mod {M:2d}: allowed q0 mod {M} = {ok_q0}")

    # ------------------------------------------------------------------
    # SURVIVOR S2: g = 1, e0 = 2, q0 = sigma(q1^(2e1)) prime, p = sigma(q0^4) prime,
    #              2*s*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2, s in {1, q1}.
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S2 (g = 1, e0 = 2) ---")
    # Verify mod 8 / mod 16 identities for ALL odd residues q0 mod 16
    for q0r in range(1, 16, 2):
        pr = (q0r**4 + q0r**3 + q0r**2 + q0r + 1) % 16
        # p + 1 = 2*s*v^2 => (p+1)/2 = s*v^2 == s (mod 8) since v is odd
        s_mod8 = ((pr + 1) % 16) // 2
        if q0r % 4 == 1:
            assert pr % 8 == 5, f"Failed q0%4=1 => p%8=5 at {q0r}"
            assert s_mod8 % 4 == 3
        print(f"  q0 == {q0r:2d} (mod 16) => p == {pr:2d} (mod 16), p%8={pr%8}, s == {s_mod8} (mod 8)")

    # NEW OBSTRUCTION IN S2: q0 == 1 (mod q1) => q0^4+q0^3+q0^2+q0+2 == 6 (mod q1)!
    # Therefore: P.s = q1 => q1 | 6 => q1 = 3!
    # Subcase S2a (q0 % 4 == 1): forces s % 4 = 3 => s = q1 => q1 = 3!
    #   Let's check q0 = (3^(2e1+1)-1)/2 with 6*v^2 = q0^4+q0^3+q0^2+q0+2 mod 27, 81, 243, 16, 32!
    print("S2 NEW OBSTRUCTION: q0^4+q0^3+q0^2+q0+2 == 6 (mod q1) => (P.s = q1 => q1 = 3)!")
    print("  => S2 subcase q0 % 8 == 3 is COMPLETELY KILLED (needs s%8=5, hence s=q1, contradicting q1=3)!")
    print("  => S2 subcase q0 % 4 == 1 FORCES q1 = 3 and P.s = 3!")
    print("  => S2 subcase q0 % 8 == 7 FORCES P.s = 1 and q1 % 4 = 1 and Odd e1!")

    # Deep check of S2a (q1 = 3, P.s = 3): 6*v^2 = q0^4+q0^3+q0^2+q0+2 where q0 = (3^(2e1+1)-1)/2
    print("  Deep check of S2a (q1=3, P.s=3, q0=(3^(2e1+1)-1)/2):")
    for e1 in range(1, 20):
        q0 = sigma_prime_pow(3, 2 * e1)
        lhs = q0**4 + q0**3 + q0**2 + q0 + 2
        v3_lhs = padic_val(3, lhs)
        # 6*v^2 has v_3 = 1 + 2*v_3(v), which MUST BE ODD!
        # Also lhs / 2 = 3 * v^2, check (lhs / 6) mod 8 and mod 3
        quot = lhs // 6
        v3_quot = padic_val(3, quot)
        odd_part_quot = quot // (3**v3_quot)
        if e1 <= 10:
            print(f"    e1={e1:2d} (2e1+1={2*e1+1:2d}, q0_prime={str(sp.isprime(q0)):5s}): "
                  f"q0%16={q0%16:2d}, v3(lhs)={v3_lhs}, lhs/6 mod 8 = {quot%8}, "
                  f"v3(lhs/6)={v3_quot}, prime-to-3 part mod 3 = {odd_part_quot%3}")
    # Check v3(q0^4+q0^3+q0^2+q0+2) for e1 >= 2!
    # Wait: for e1 >= 2, q0 = 1 + 3 + 9 + 27 + 81 + ... == 1 + 3 + 9 + 27 = 40 (mod 81)!
    q0_mod81_e1_ge2 = (1 + 3 + 9 + 27) % 81
    val81 = (q0_mod81_e1_ge2**4 + q0_mod81_e1_ge2**3 + q0_mod81_e1_ge2**2 + q0_mod81_e1_ge2 + 2) % 81
    val243_e2 = ((1 + 3 + 9 + 27 + 81)**4 + (1 + 3 + 9 + 27 + 81)**3 + (1 + 3 + 9 + 27 + 81)**2 +
                 (1 + 3 + 9 + 27 + 81) + 2) % 243
    print(f"S2a mod 81 for ALL e1 >= 2: q0 == 40 (mod 81) => q0^4+q0^3+q0^2+q0+2 == {val81} (mod 81)!")
    # UNIVERSAL KILL OF S2a (q1 = 3, P.s = 3):
    # Check (6 * v^2) % 81 for ALL v in 0..80!
    vals_6v2_mod81 = sorted(set((6 * v * v) % 81 for v in range(81)))
    assert 27 not in vals_6v2_mod81
    print(f"  [S2a UNIVERSAL KILL] (6*v^2) % 81 takes values {vals_6v2_mod81} (NEVER 27!)")
    print(f"    -> e1 >= 2 KILLED by mod 81; e1 = 1 KILLED by 5157 not square (71^2=5041 < 5157 < 5184=72^2)!")
    print(f"    -> THEREFORE P.s = q1, q0 % 4 = 1, AND q0 % 8 = 3 ARE ALL 100% KILLED IN S2!")
    print(f"    -> S2 FORCES: P.s = 1, q0 % 8 = 7, q1 % 4 = 1, q1 != 5 (since e0=2 => q0%5!=1), q1 >= 13, Odd e1!")
    print(f"  S2a mod 243 for ALL e1 >= 2: q0 == 121 (mod 243) => val mod 243 = {val243_e2} (v3={padic_val(3, val243_e2) if val243_e2 else '>=5'})!")
    # Check e1 = 1: q0 = 13 -> p = sigma(13^4) = 30941 (prime!), p+1 = 30942 = 2 * 3 * 5157 = 2 * 3 * 27 * 191 -> v3(p+1)=4 (EVEN)!!
    q0_3_1 = 13
    p_3_1 = sigma_prime_pow(13, 4)
    print(f"  S2a e1=1: q0=13, p={p_3_1} (prime={sp.isprime(p_3_1)}), p+1={p_3_1+1} = {sp.factorint(p_3_1+1)}, "
          f"v3(p+1)={padic_val(3, p_3_1+1)} (EVEN -> NOT 6*v^2!)")
    # Check allowed (q1 % 8, (2e1+1) % 8) for S2 surviving branch (q1 % 4 = 1, q0 % 8 = 7):
    s2_mod8_ok = []
    for r1 in [1, 5]:
        for re in [1, 3, 5, 7]:
            if sum(pow(r1, i, 8) for i in range(re)) % 8 == 7:
                s2_mod8_ok.append((r1, re))
    print(f"  S2 surviving branch allowed (q1 % 8, (2e1+1) % 8) for q0 % 8 = 7: {s2_mod8_ok}")

    # Scan S2 prime pairs (q1 <= 200, 2e1+1 <= 29)
    s2_both_prime = []
    for q1 in sp.primerange(3, 201):
        for p_exp in sp.primerange(3, 30):
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if not sp.isprime(q0):
                continue
            p = q0**4 + q0**3 + q0**2 + q0 + 1
            if sp.isprime(p):
                # Check compatibility with s in {1, q1}:
                # Needs either (s=1 and q0%8==7) or (s=q1=3 and q0%4==1)
                compat_s1 = (q0 % 8 == 7)
                compat_sq1 = (q1 == 3 and q0 % 4 == 1)
                s2_both_prime.append((q1, p_exp, e1, q0 % 16, p % 16, compat_s1, compat_sq1))
    print(f"S2 simultaneous primes (q1<=200, 2e1+1<=29): {len(s2_both_prime)} found")
    for item in s2_both_prime:
        print(f"  (q1={item[0]}, 2e1+1={item[1]}, e1={item[2]}, q0%16={item[3]}, p%16={item[4]}, "
              f"compat_s1={item[5]}, compat_sq1={item[6]})")

    # ------------------------------------------------------------------
    # SURVIVOR S3: g = 3, e0 = 1, q1 = 3, q0 = (3^(2e1+1)-1)/2 prime,
    #              3*p = q0^2 + q0 + 1, 6*s*v^2 = q0^2 + q0 + 4.
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S3 (g = 3, e0 = 1, q1 = 3) ---")
    # Check e1 = 1
    q0_s3_1 = sigma_prime_pow(3, 2)  # 13
    p_s3_1 = (q0_s3_1**2 + q0_s3_1 + 1) // 3  # 61
    print(f"S3 e1=1: q0={q0_s3_1}, p={p_s3_1}, p+1={p_s3_1+1} = {sp.factorint(p_s3_1+1)} -> 31 nmid 3*13!")
    # Check v_3(q0^2 + q0 + 4) == 1 for ALL e1 >= 1:
    # Since e1 >= 1, q0 == 1 + 3 = 4 (mod 9) => q0^2 + q0 + 4 == 16 + 4 + 4 = 24 == 6 (mod 9) => v_3 = 1!
    for e1 in range(1, 30):
        q0 = sigma_prime_pow(3, 2 * e1)
        assert q0 % 9 == 4
        assert (q0 * q0 + q0 + 4) % 9 == 6
        assert padic_val(3, q0 * q0 + q0 + 4) == 1
    print("S3 verified: for ALL e1 >= 1, q0 == 4 (mod 9) => q0^2+q0+4 == 6 (mod 9) => v3 = 1 => 3 nmid s*v!")
    print("S3 verified: q0^2+q0+4 == 4 (mod q0) => q0 nmid s*v => P.s = 1 FORCED for ALL e1 >= 1!")

    # Check mod 16: 6*v^2 == 6 (mod 16) => q0^2 + q0 + 4 == 6 (mod 16) => q0 % 16 == 1!
    ok_q0_mod16 = [r for r in range(1, 16, 2) if (r * r + r + 4) % 16 == 6]
    assert ok_q0_mod16 == [1]
    # Check (3^(2e1+1)-1)/2 % 16 == 1 <=> 3^(2e1+1) % 32 == 3 <=> (2e1+1) % 8 == 1
    ok_exp_mod8 = [k for k in range(1, 16, 2) if ((pow(3, k, 32) - 1) // 2) % 16 == 1]
    assert ok_exp_mod8 == [1, 9]
    print(f"S3 mod 16: unique odd q0%16 = {ok_q0_mod16} <=> (2e1+1)%8 = 1 <=> 4 | e1 => 2e1+1 >= 17, e1 >= 8!")
    q0_min_s3 = sigma_prime_pow(3, 16)
    print(f"  Minimal candidate 2e1+1 = 17 (e1=8): q0 = {q0_min_s3} (prime={sp.isprime(q0_min_s3)})")

    # Check additional obstructions on 6*v^2 = q0^2 + q0 + 4 mod M!
    # Wait: v is odd, 3 nmid v. Check mod 27, 32, 64, 5, 7, 13, 19, 37!
    print("S3 local check on 6*v^2 = q0^2 + q0 + 4 (with q0=(3^(2e1+1)-1)/2, (2e1+1)%8=1):")
    # Mod 27: for e1 >= 2, q0 == 13 (mod 27), (13^2+13+4)/3 = 186/3 = 62 == 8 (mod 9) -> 2*v^2 == 8 (mod 9) => v^2 == 4 (mod 9) (QR!)
    # Check mod 32, 64, 128!
    for mod2 in [32, 64, 128]:
        v2_set = set((6 * v * v) % mod2 for v in range(1, mod2, 2))
        ok_k = []
        # Period of 3^k mod (2*mod2)
        per = int(sp.n_order(3, 2 * mod2))
        for k in range(1, per, 2):
            if k % 8 != 1:
                continue
            q0r = ((pow(3, k, 2 * mod2) - 1) // 2) % mod2
            if (q0r * q0r + q0r + 4) % mod2 in v2_set:
                ok_k.append(k)
        print(f"  mod {mod2:3d} (period of 3 mod {2*mod2} is {per:2d}): allowed (2e1+1) mod {per} = {ok_k}")

    # Check odd prime moduli ell in [5, 7, 13, 19, 37]:
    for ell in [5, 7, 13, 19, 37]:
        v2_set = set((6 * v * v) % ell for v in range(ell))
        per = int(sp.n_order(3, ell))
        ok_k = []
        for k in range(per):
            q0r = ((pow(3, k, ell) - 1) * pow(2, -1, ell)) % ell
            if (q0r * q0r + q0r + 4) % ell in v2_set:
                ok_k.append(k)
        print(f"  mod {ell:2d} (ord(3)={per:2d}): {len(ok_k)}/{per} residues of (2e1+1) mod {per} give QR: {ok_k}")

    # Scan ALL primes 2e1+1 <= 100 with (2e1+1) % 8 == 1
    print("S3 scan of primes 2e1+1 <= 100 with (2e1+1)%8 == 1:")
    for p_exp in sp.primerange(17, 101):
        if p_exp % 8 != 1:
            continue
        e1 = (p_exp - 1) // 2
        q0 = sigma_prime_pow(3, 2 * e1)
        q0_p = sp.isprime(q0)
        p_val = (q0 * q0 + q0 + 1) // 3
        p_p = sp.isprime(p_val) if q0_p else False
        print(f"  2e1+1={p_exp:2d} (e1={e1:2d}): q0_prime={str(q0_p):5s}, p_prime={str(p_p):5s}, "
              f"q0%32={q0%32:2d}, (q0^2+q0+4)/6 mod 8 = {((q0*q0+q0+4)//6)%8}")

    # ------------------------------------------------------------------
    # SURVIVOR S4: g = 5, e0 = 2, q1 = 5, q0 = (5^(2e1+1)-1)/4 prime,
    #              5*p = q0^4 + q0^3 + q0^2 + q0 + 1,
    #              10*s*v^2 = q0^4 + q0^3 + q0^2 + q0 + 6.
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S4 (g = 5, e0 = 2, q1 = 5) — CRITICAL TEST ---")
    # 1) Check q0 mod 4, 8, 16, 25, 125 for e1 >= 1
    print("S4 residues of q0 = (5^(2e1+1)-1)/4:")
    for e1 in range(1, 10):
        k = 2 * e1 + 1
        q0 = sigma_prime_pow(5, 2 * e1)
        lhs = q0**4 + q0**3 + q0**2 + q0 + 6
        p5 = q0**4 + q0**3 + q0**2 + q0 + 1
        assert p5 % 5 == 0
        p = p5 // 5
        print(f"  e1={e1} (2e1+1={k:2d}): q0%4={q0%4}, q0%8={q0%8}, q0%16={q0%16:2d}, "
              f"q0%25={q0%25:2d}, q0%125={q0%125:3d}, p%16={p%16:2d}, "
              f"v5(lhs)={padic_val(5, lhs)}, lhs%16={lhs%16:2d}, lhs%25={lhs%25:2d}, lhs%125={lhs%125:3d}")

    # 2) Prove v_5(q0^4+q0^3+q0^2+q0+6) == 1 for ALL e1 >= 1:
    # Since e1 >= 1, q0 = 1 + 5 + 25*... == 6 (mod 25)
    # 6^4 + 6^3 + 6^2 + 6 + 6 = 1296 + 216 + 36 + 6 + 6 = 1560 == 10 (mod 25)!
    lhs_mod25 = (6**4 + 6**3 + 6**2 + 6 + 6) % 25
    assert lhs_mod25 == 10
    print(f"S4 mod 25 (ALL e1 >= 1): q0 == 6 (mod 25) => lhs == {lhs_mod25} (mod 25) => v5(10*s*v^2) = 1 => 5 nmid s*v!")
    print("S4 mod q0: lhs == 6 (mod q0) and q0 >= 31 => q0 nmid s*v!")
    print("S4 => P.s = 1 FORCED UNCONDITIONALLY (since s | 5*q0)!")

    # 3) Check mod 125! Since 5 nmid v, v^2 % 5 in {1, 4}, so (10*v^2)/5 = 2*v^2 % 5 in {2, 3}!
    # Wait: lhs == 10 (mod 25) => lhs/5 == 2 (mod 5) => 2*v^2 == 2 (mod 5) => v^2 == 1 (mod 5) (QR!)
    # Check mod 125 for e1 >= 1:
    # For e1 = 1: q0 = 31 (mod 125). For e1 >= 2: q0 = 1 + 5 + 25 + 125*... == 31 (mod 125) ALSO!!
    # Wait: 5^3 = 125, so for ALL e1 >= 1, q0 == 1 + 5 + 25 = 31 (mod 125)!!
    lhs_mod125 = (31**4 + 31**3 + 31**2 + 31 + 6) % 125
    quot_mod25 = (lhs_mod125 // 5) % 25
    # 2*v^2 == quot_mod25 (mod 25) => v^2 == quot_mod25 * 13 (mod 25)
    v2_mod25 = (quot_mod25 * 13) % 25
    qr_25 = set((v * v) % 25 for v in range(25) if v % 5 != 0)
    print(f"S4 mod 125 (ALL e1 >= 1): q0 == 31 (mod 125) => lhs == {lhs_mod125} (mod 125) => "
          f"v^2 == {v2_mod25} (mod 25), is QR mod 25: {v2_mod25 in qr_25}")

    # 4) Check mod 16, 32, 64, 128!
    # P.s = 1 => 10*v^2 == 10 (mod 16), i.e., p % 16 == 1 => 5*p % 16 == 5!
    ok_q0_s4_mod16 = [r for r in range(1, 16, 2) if (r**4 + r**3 + r**2 + r + 1) % 16 == 5]
    print(f"S4 mod 16 (P.s=1 => 5p==5 mod 16): allowed odd q0 % 16 = {ok_q0_s4_mod16} (i.e., q0 % 8 == 1!)")
    for mod2 in [16, 32, 64, 128, 256]:
        v2_set = set((10 * v * v) % mod2 for v in range(1, mod2, 2))
        per = int(sp.n_order(5, 4 * mod2))
        ok_k = []
        for k in range(1, per, 2):
            q0r = ((pow(5, k, 4 * mod2) - 1) // 4) % mod2
            if (q0r**4 + q0r**3 + q0r**2 + q0r + 6) % mod2 in v2_set:
                ok_k.append(k)
        print(f"  S4 mod {mod2:3d} (ord_5 mod {4*mod2} = {per:3d}): allowed (2e1+1) mod {per} = {ok_k}")

    # 5) Check mod 3, 9, 27, 7, 11, 13, 19, 31, 41!
    print("S4 local check on 10*v^2 = q0^4+q0^3+q0^2+q0+6 mod odd prime powers:")
    for ell in [3, 9, 27, 7, 11, 13, 17, 19, 31, 41]:
        v2_set = set((10 * v * v) % ell for v in range(ell))
        per = int(sp.n_order(5, ell))
        inv4 = pow(4, -1, ell)
        ok_k = []
        for k in range(1, 2 * per, 2):
            q0r = ((pow(5, k, ell) - 1) * inv4) % ell
            if (q0r**4 + q0r**3 + q0r**2 + q0r + 6) % ell in v2_set:
                ok_k.append(k % per)
        ok_k = sorted(set(ok_k))
        print(f"  mod {ell:2d} (ord_5={per:2d}): {len(ok_k)}/{per} residues of (2e1+1) mod {per} give QR: {ok_k}")

    # Check S4 mod 3 specifically!
    # 5^odd == 2 (mod 3) => q0 = (5^(2e1+1)-1)/4 == (2-1)/1 = 1 (mod 3) ALWAYS!
    # Then 5*p == 5 (mod 3) => p == 1 (mod 3), and 10*v^2 == 10 (mod 3) => v^2 == 1 (mod 3) => 3 nmid v => 3 nmid n!
    print("S4 mod 3: q0 == 1 (mod 3) ALWAYS => p == 1 (mod 3) => 3 nmid v => 3 nmid n (so omega(n) >= 9, 105 nmid n automatic)!")
    # WAIT: Check S4 mod 9!!
    # Look at the mod 9 result above! Let's inspect it carefully!
    for k in range(1, 12, 2):
        q0r = ((pow(5, k, 9) - 1) * pow(4, -1, 9)) % 9
        lhsr = (q0r**4 + q0r**3 + q0r**2 + q0r + 6) % 9
        # 10 * v^2 == v^2 (mod 9) in {1, 4, 7} since 3 nmid v!
        print(f"    mod 9: (2e1+1)={k:2d} (mod 6={k%6}) => q0=={q0r} (mod 9) => lhs=={lhsr} (mod 9) [v^2 mod 9 in {{1,4,7}}]")

    # Scan ALL primes 2e1+1 <= 100 with (2e1+1) % 8 == 1 for S4!
    print("S4 scan of primes 2e1+1 <= 100 with (2e1+1)%8 == 1:")
    for p_exp in sp.primerange(17, 101):
        if p_exp % 8 != 1:
            continue
        e1 = (p_exp - 1) // 2
        q0 = sigma_prime_pow(5, 2 * e1)
        q0_p = sp.isprime(q0)
        p_val = (q0**4 + q0**3 + q0**2 + q0 + 1) // 5
        p_p = sp.isprime(p_val) if q0_p else False
        print(f"  2e1+1={p_exp:2d} (e1={e1:2d}): q0_prime={str(q0_p):5s}, p_prime={str(p_p):5s}, "
              f"q0%16={q0%16:2d}, (lhs/10)%8={((q0**4+q0**3+q0**2+q0+6)//10)%8}, "
              f"(lhs/10)%9={((q0**4+q0**3+q0**2+q0+6)//10)%9}")

    # Verify S4 mod 11 + mod 17 => (2e1+1) % 80 == 1 (for prime 2e1+1 >= 17):
    # mod 8: (2e1+1) % 8 == 1
    # mod 11: (2e1+1) % 5 in {0, 1} -> prime >= 17 => (2e1+1) % 5 == 1
    # mod 17: (2e1+1) % 16 in {1, 5, 11}; combined with % 8 == 1 => (2e1+1) % 16 == 1!
    # Combined: (2e1+1) % 80 == 1 => 2e1+1 >= 241 (e1 >= 120, q0 >= (5^241-1)/4)!
    s4_mod80_ok = []
    for r in range(1, 80, 2):
        if r % 8 != 1:
            continue
        if r % 5 != 1:
            continue
        if r % 16 not in (1, 5, 11):
            continue
        s4_mod80_ok.append(r)
    assert s4_mod80_ok == [1]
    print(f"S4 COMBINED (mod 16 + mod 11 + mod 17, prime 2e1+1 >= 17): unique (2e1+1)%80 = {s4_mod80_ok} => 2e1+1 >= 241, e1 >= 120!")
    print("S3/S4 META-NOTE: k == 1 (mod M) ALWAYS yields q0 == 1 (mod ell) and lhs == 2*g*1^2 (mod ell),")
    print("  so NO pure finite congruence system can eliminate S3 or S4 completely (only push 2e1+1 higher).")

    # Also find smallest prime q0 in S1 (q1 <= 500, 2e1+1 <= 43) and S2 surviving branch (q1 <= 200, 2e1+1 <= 29)
    s1_first_q0 = []
    for q1 in sp.primerange(13, 501):
        if q1 % 12 != 1:
            continue
        for p_exp in [11, 23, 47]:
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if q0 % 16 == 15 and sp.isprime(q0):
                p = q0 * q0 + q0 + 1
                s1_first_q0.append((q1, p_exp, sp.isprime(p), q0.bit_length()))
    print(f"Extended S1 prime q0 hits (q1<=500, 2e1+1 in {{11,23,47}}, q0%16=15): {s1_first_q0}")

    s2_surv_q0 = []
    for q1 in sp.primerange(13, 201):
        if q1 % 4 != 1:
            continue
        for p_exp in sp.primerange(3, 30):
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if q0 % 8 == 7 and q0 % 5 != 1 and sp.isprime(q0):
                p = q0**4 + q0**3 + q0**2 + q0 + 1
                s2_surv_q0.append((q1, p_exp, sp.isprime(p), q0.bit_length()))
    print(f"S2 surviving branch prime q0 hits (q1<=200, 2e1+1<=29, q0%8=7, q0%5!=1): "
          f"{len(s2_surv_q0)} prime q0, {sum(1 for x in s2_surv_q0 if x[2])} also p prime. First 5: {s2_surv_q0[:5]}")


def battery_2():
    print("\n" + "=" * 78)
    print("BATTERY 2 — Exact Fraction verification of 3-term abc exponents (eps = 1/24)")
    print("=" * 78)

    eps = Fraction(1, 24)
    one_plus_eps = 1 + eps
    assert one_plus_eps == Fraction(25, 24)

    # ------------------------------------------------------------------
    # 2.1: Branch 1 (q0 != q2) & Branch 2a (3 <= c1)
    # ------------------------------------------------------------------
    print("\n--- 2.1: Branch 1 & Branch 2a (sigma(q^(2e)) = r^c, c >= 3) ---")
    rad_exp = Fraction(8, 9)
    rhs_exp = rad_exp * one_plus_eps
    gap = 1 - rhs_exp
    assert rhs_exp == Fraction(25, 27)
    assert gap == Fraction(2, 27)
    # c_abc^(2/27) < K(1/24)  <=>  c_abc^2 < K(1/24)^27
    # Check (q * r)^3 < c_abc^2 for ALL q >= 3, e >= 1, c >= 3!
    # Proof: (q-1)*r^3 <= (q-1)*r^c = q^(2e+1) - 1 < q^(2e+1)
    # Multiply by q^3: (q-1) * (q*r)^3 < q^(2e+4) <= q^(4e+2) = c_abc^2 (since 2e+4 <= 4e+2 <=> e >= 1)
    # Since q-1 >= 2: 2 * (q*r)^3 < c_abc^2 < K(1/24)^27 => (q*r)^3 < K(1/24)^27 => q*r < K(1/24)^9!
    print(f"eps = {eps}, 1+eps = {one_plus_eps}, (8/9)*(1+eps) = {rhs_exp}, 1 - rhs = {gap}")
    print(f"c_abc^2 < K(1/24)^27, and 2*(q*r)^3 < c_abc^2 (since 2e+4 <= 4e+2 for e>=1, q-1>=2)")
    print(f"=> (q*r)^3 < K(1/24)^27 => q*r < K(1/24)^9 (STRICTLY VALID for ALL q>=3, r>=3, e>=1, c>=3!)")

    # ------------------------------------------------------------------
    # 2.2: Branch 2b (1 < g = q1^b, e0 >= 3) at eps = 1/24
    # ------------------------------------------------------------------
    print("\n--- 2.2: Branch 2b (1 < g = q1^b, 3 <= e0, q0 = sigma(q1^(2e1)) >= 13) ---")
    # Equation: a + b = c where:
    #   a = g*(q0 - 1) - 1
    #   b = q0^(2*e0 + 1)
    #   c = 2*(q0 - 1)*g*s*v^2
    #
    # KEY FINDING 1 (from Battery 1.3):
    #   D = gcd(a, b) = 1 ALWAYS (since q0 | a <=> q0 | g+1 <=> q1^b == -1 mod q0, impossible as q1^(2e1+1) == 1 mod q0)!
    #   AND P.s in {1, q1} ALWAYS (never q0 or q1*q0)!
    #
    # KEY FINDING 2 (even IF one keeps general D = gcd(a, b) without using ord odd):
    #   For a' = a/D, b' = b/D, c' = c/D:
    #   rad(a'*b'*c') <= a' * rad(b'*c') = (a/D) * rad(b'*c') <= (1/D) * (a * rad(b*c)).
    #   So c/D < K(eps) * ((1/D) * R_naive)^(1+eps)
    #   Multiply by D: c < K(eps) * D^(-eps) * R_naive^(1+eps) <= K(eps) * R_naive^(1+eps) since D >= 1, eps > 0!
    print("D = gcd(a, b) check:")
    print("  (i)  Algebraically, D disappears via D * (1/D)^(1+eps) = D^(-eps) <= 1 (valid for ANY D >= 1).")
    print("  (ii) Even better: in Branch 2b, D = 1 AND P.s in {1, q1} ALWAYS (because q1^(2e1+1) == 1 mod q0)!")

    # Check v bound:
    #   2*g*s*v^2 = g*(p + 1) = sigma(q0^(2e0)) + g.
    #   Since g*p = sigma(q0^(2e0)) and p >= 5: g <= sigma(q0^(2e0)) / 5.
    #   And sigma(q0^(2e0)) = (q0^(2e0+1) - 1)/(q0 - 1) < (q0/(q0-1)) * q0^(2e0) <= (13/12)*q0^(2e0).
    #   So 2*g*s*v^2 <= (6/5) * (13/12) * q0^(2e0) = (13/10) * q0^(2e0) < 2 * q0^(2e0).
    #   Hence g*s*v^2 < q0^(2e0), so v < q0^e0 (and even sqrt(g)*v < q0^e0)!
    #   Check also what happens IF s = q0 or q1*q0 (hypothetical): STILL g*s*v^2 < q0^(2e0) => v < q0^e0!
    #   AND rad(b*c) = rad(q0^(2e0+1) * 2*(q0-1)*g*s*v^2):
    #   Since 2 | (q0-1), q1 | (q0-1), rad(g) = q1 | (q0-1), rad(s) | q1*q0 | (q0-1)*q0:
    #   rad(b*c) = rad(q0 * (q0-1) * v) <= q0 * (q0-1) * v < q0^2 * v!
    #   (Even WITHOUT using P.s in {1, q1}, s | q1*q0 STILL gives rad(s) | (q0-1)*q0!)
    print("Radical bound check (works BOTH with s in {1, q1} AND even if s | q1*q0!):")
    print("  2 | (q0-1), q1 | (q0-1), rad(g) | q1, rad(s) | q1*q0 => rad(b*c) | q0*(q0-1)*v < q0^2 * v!")
    print("  And g*s*v^2 < q0^(2e0) => v < q0^e0 (tighter than 2*q0^e0; even g*v < sqrt(g)*q0^e0)!")

    # Verify the two helper inequalities for 2*e0 + 1 for ALL e0 in 3..200 and q0 >= 13:
    # Ineq A (prompt): (2*e0 + 1)^3 <= 7^3 * q0^(e0 - 3)   <=>   2*e0 + 1 <= 7 * q0^((e0-3)/3)
    # Ineq B (simpler): 2*e0 + 1 <= 7 * 2^(e0 - 3) and 2^3 = 8 < 13 <= q0  =>  (2*e0+1)^3 <= 7^3 * 8^(e0-3) <= 7^3 * q0^(e0-3)!
    # Ineq C (even simpler for Lean): check 2*e0 + 1 <= 7 * 2^((e0-3)) vs (2*e0+1)^2 <= 49 * q0^(e0-3) vs 2*e0+1 <= 7 * q0^((e0-3)/3)
    for e0 in range(3, 201):
        lhs3 = (2 * e0 + 1) ** 3
        rhsA = (7 ** 3) * (13 ** (e0 - 3))
        rhsB = 7 * (2 ** (e0 - 3))
        assert lhs3 <= rhsA, f"Ineq A failed at e0={e0}"
        assert 2 * e0 + 1 <= rhsB, f"Ineq B failed at e0={e0}"
        # Even tighter: (2*e0 + 1) <= 7 * q0^((e0 - 3)/4)? Let's check!
        # Wait: (2*e0+1)^4 <= 7^4 * 13^(e0-3) at e0=4: 9^4=6561 <= 2401*13=31213 (TRUE!)
        assert (2 * e0 + 1) ** 4 <= (7 ** 4) * (13 ** (e0 - 3)), f"1/4 power failed at e0={e0}"
    print("Verified for ALL 3 <= e0 <= 200 and q0 >= 13:")
    print("  - (2*e0 + 1) <= 7 * 2^(e0 - 3)  [equality at e0=3: 7 = 7; since 2^3 = 8 < 13, implies (2*e0+1)^3 <= 7^3 * q0^(e0-3)!]")
    print("  - (2*e0 + 1)^4 <= 7^4 * 13^(e0 - 3)  [even 1/4-power holds!]")

    # Now compute EXACT Fraction exponents for BOTH:
    # Model 1 (cleanest / tightest, using rad(a*b*c) < g * q0^(e0+3), with g <= 2e0+1):
    #   rad(a*b*c)^3 < (2e0+1)^3 * q0^(3*e0+9) <= 7^3 * q0^(4*e0+6)
    #   Wait: compare with c > q0^(2e0+1):
    #   q0^(2e0+1) < c < K(1/24) * rad^(25/24)
    #   Raise to 72 = 3 * 24 (100% integer exponents in Lean!):
    #   q0^(72*(2e0+1)) < K(1/24)^72 * (rad^3)^25 < K(1/24)^72 * 7^75 * q0^(25*(4*e0+6))
    #   Exponent of q0 on LHS: 144*e0 + 72
    #   Exponent of q0 on RHS: 100*e0 + 150
    #   Wait! Look at e0 = 3:
    #     LHS exp = 144*3 + 72 = 504
    #     RHS exp = 100*3 + 150 = 450
    #     Difference = 44*e0 - 78 >= 44*3 - 78 = 54!!
    #   WAIT A SECOND! Check if we DON'T even raise to 72 — raise to 72 gives:
    #   q0^(44*e0 - 78) < K(1/24)^72 * 7^75!
    #   At e0 = 3: q0^54 < K(1/24)^72 * 7^75!
    #   Wait: 7^75 vs q0^54 -> divide exponents by 18? 54/18 = 3, 72/18 = 4, 75/18 = 25/6!
    #   Let's also check Model 1b (using sqrt(g)*q0^(e0+3) via g*v^2 < q0^(2e0)!)
    #   AND Model 2 (looser: rad(a*b*c) < 2 * g * q0^(e0+3) if 2 is NOT absorbed)
    #   AND Model 3 (looser: rad(a*b*c) < 4 * g * q0^(e0+3) if v < 2*q0^e0 and 2 not absorbed)
    #   AND Model 4 (without absorbing q1 into q0-1, so rad(a*b*c) < 2 * g^2 * q0^(e0+3) since rad(g*s) | q1*q0 and q1 <= g)
    models = [
        ("Model 1 (tight: rad < g*q0^(e0+3), g<=2e0+1)", 1, 1, 3),
        ("Model 1b (ultra-tight: rad < sqrt(g)*q0^(e0+3), via g*v^2<q0^(2e0))", 1, Fraction(1, 2), 3),
        ("Model 2 (2 not absorbed: rad < 2*g*q0^(e0+3))", 2, 1, 3),
        ("Model 3 (v<2*q0^e0 & 2 not absorbed: rad < 4*g*q0^(e0+3))", 4, 1, 3),
        ("Model 4 (q1 not absorbed into q0-1: rad < 2*g^2*q0^(e0+3))", 2, 2, 3),
        ("Model 5 (v<2*q0^e0, 2 & q1 not absorbed: rad < 4*g^2*q0^(e0+3))", 4, 2, 3),
    ]
    print("\nExact Fraction exponent analysis across models at eps = 1/24 (1+eps = 25/24):")
    print("  Using g <= 2e0+1 <= 7 * q0^((e0-3)/3)  [so g^alpha <= 7^alpha * q0^(alpha*(e0-3)/3)]")
    for name, c_fac, g_pow, q0_shift in models:
        # rad < c_fac * g^g_pow * q0^(e0 + q0_shift)
        #     <= (c_fac * 7^g_pow) * q0^(e0 + q0_shift + g_pow*(e0 - 3)/3)
        #     = C_rad * q0^((1 + g_pow/3)*e0 + (q0_shift - g_pow))
        slope_rad = 1 + Fraction(g_pow, 3)
        const_rad = q0_shift - g_pow
        slope_rhs = one_plus_eps * slope_rad
        const_rhs = one_plus_eps * const_rad
        # LHS exponent of q0 is 2*e0 + 1
        net_slope = 2 - slope_rhs
        net_const = 1 - const_rhs
        exp_at_3 = net_slope * 3 + net_const
        print(f"  {name}:")
        print(f"    net q0 exp = ({net_slope})*e0 + ({net_const}); at e0=3: {exp_at_3}")
        # Verify strictly positive and non-decreasing for e0 = 3..100!
        ok_all = (net_slope > 0) and (exp_at_3 > 0)
        if ok_all:
            # q0^exp_at_3 < K(1/24) * (c_fac * 7^g_pow)^(25/24)
            # With K(1/24) < M0 (where M0 >= 2, or M0 >= max(K(1/24), C_const)):
            # Compute exact C_const = (c_fac * 7^g_pow)^(25/24) raised to 1/exp_at_3!
            # And K_exp = 1 / exp_at_3 (so q0 < (K * C_rad^(25/24))^(1/exp_at_3))
            k_exp = Fraction(1, exp_at_3)
            c_rad_exact = Fraction(c_fac) * (7 ** g_pow if g_pow == int(g_pow) else 7)
            print(f"    VALID for ALL e0 >= 3! q0 < K(1/24)^({k_exp}) * C_rad^({one_plus_eps * k_exp})")
            # Check integer ceiling for M0^E when K(1/24) < M0 and C_const absorbed into M0 (e.g. if M0 >= C_rad):
            # Or explicitly: q0^num < K(1/24)^den * C_int!
            # Specifically, check q0 < C_final * K(1/24)^k_exp
            # Verify numerically for e0 = 3..100 that net_slope*e0 + net_const >= exp_at_3!
            for e0 in range(3, 101):
                val_e0 = net_slope * e0 + net_const
                assert val_e0 >= exp_at_3
        else:
            print(f"    !!! INVALID (net_slope={net_slope}, exp_at_3={exp_at_3}) !!!")

    # Explicit clean integer-exponent formula for Model 1 (rad < g * q0^(e0+3)):
    #   We proved: q0^54 < K(1/24)^72 * 7^75   (for ALL e0 >= 3!)
    #   Divide exponents by 3: q0^18 < K(1/24)^24 * 7^25!
    #   Wait: 7^25 / 13^18? Let's check exact size of 7^25 vs 13^18, and also check:
    #   Since q0 >= 13: 7^25 vs 13^18 -> 7^25 = 1341068619663964900807, 13^18 = 112455406951957393129!
    #   Wait: 7^25 < 13^19! Look:
    #   With K(1/24) < M0 (assuming M0 >= 2):
    #     q0^18 < M0^24 * 7^25.
    #   Since q1 < q0, rad(d) = q1 * q0 < q0^2:
    #     rad(d)^9 < q0^18 < K(1/24)^24 * 7^25!
    #   Wait: what if we use 1/4-power bound (2*e0+1)^4 <= 7^4 * q0^(e0-3) (verified above for ALL e0 >= 3!)?
    #   Let's check!
    #     rad^4 < g^4 * q0^(4*e0+12) <= 7^4 * q0^(5*e0+9)
    #     Raise c < K * rad^(25/24) to 96 = 4*24:
    #     q0^(96*(2e0+1)) < K^96 * 7^100 * q0^(25*(5e0+9))
    #     LHS exp = 192*e0 + 96, RHS exp = 125*e0 + 225
    #     Diff = 67*e0 - 129; at e0 = 3: 67*3 - 129 = 72!!
    #     DIVIDE BY 24!!
    #     q0^3 < K(1/24)^4 * 7^(25/6)  =>  q0^18 < K(1/24)^24 * 7^25 (same at e0=3, BETTER slope 67/96 vs 44/72!)
    #   WAIT A SECOND! What about Model 1b (using g*v^2 < q0^(2e0), so rad < sqrt(g) * q0^(e0+3))?!
    #     Square rad: rad^2 < g * q0^(2*e0+6) <= (2*e0+1) * q0^(2*e0+6)
    #     Using (2*e0+1) <= 7 * 2^(e0-3) and 2^3 < q0 => (2*e0+1)^3 <= 7^3 * q0^(e0-3):
    #     rad^6 < 7^3 * q0^(7*e0+15)
    #     Raise to 25, compare with c^(6*24) = c^144 > q0^(144*(2e0+1)) = q0^(288*e0+144):
    #     RHS q0 exp = 25*(7*e0+15) = 175*e0 + 375
    #     Diff = 113*e0 - 231; at e0 = 3: 339 - 231 = 108!!
    #     Divide by 36:
    #     q0^3 < K(1/24)^4 * 7^(75/36) = K(1/24)^4 * 7^(25/12)!
    #     Even nicer: q0^12 < K(1/24)^16 * 7^(25/3), or q0^36 < K(1/24)^48 * 7^75!
    #     Check 7^25 vs 2^72 etc.
    print("\nCleanest integer-exponent bounds for Branch 2b (ALL e0 >= 3, q0 >= 13, eps = 1/24):")
    print(f"  Model 1  (rad < g*q0^(e0+3))      : q0^18 < K(1/24)^24 * 7^25   [7^25 = {7**25}]")
    print(f"                                       => q0 < 15 * K(1/24)^(4/3) [check 7^25 < 15^18: {7**25 < 15**18}]")
    print(f"                                       => rad(d) = q1*q0 < q0^2 < 225 * K(1/24)^(8/3) [check 7^25 < 225^9: {7**25 < 225**9}]")
    # Wait: check exact integer C such that 7^25 < C^18!
    c_min_m1 = int(sp.integer_nthroot(7**25, 18)[0]) + 1
    assert 7**25 < c_min_m1**18 and (c_min_m1 - 1)**18 <= 7**25
    print(f"                                       Exact min integer C with 7^25 < C^18: C = {c_min_m1} (15^18 = {15**18}, 14^18 = {14**18})")
    # Check Model 1b: rad^6 < 7^3 * q0^(7*e0+15) => q0^108 < K(1/24)^144 * 7^75 => q0^36 < K(1/24)^48 * 7^25!
    assert 144 * (2 * 3 + 1) - 25 * (7 * 3 + 15) == 108
    assert 7**25 < 4**36 and 3**36 < 7**25
    print(f"  Model 1b (rad < sqrt(g)*q0^(e0+3)): q0^108 < K(1/24)^144 * 7^75  =>  q0^36 < K(1/24)^48 * 7^25")
    print(f"                                       => q0 < 4 * K(1/24)^(4/3) [7^25 < 4^36: {7**25 < 4**36}, 3^36 < 7^25: {3**36 < 7**25}]")
    print(f"                                       => rad(d) = q1*q0 < q0^2 < 16 * K(1/24)^(8/3)")
    # Check Model 1 WITHOUT needing 7^25: what if K(1/24) < M0 and we want q0 < M0^E (no multiplicative constant)?
    # Note: if K(1/24) could be tiny (e.g. K(1/24) = 1/1000, wait ABC has K >= 1 because a=1,b=2,c=3 => 3 < K*6^(1+eps),
    # actually for a=1, b=2, c=3: K > 3/6^(25/24) ~ 0.46! Wait: a=1, b=8, c=9 => 9 < K*6^(25/24) => K > 9/6^(25/24) > 1!!
    # Check 1 + 8 = 9: rad(1*8*9) = 6, 6^25 = 28430288029929701376, 9^24 = 79766443076872509863361 -> 9^24 > 6^25 => K(1/24) > 1 ALWAYS!!
    assert 9**24 > 6**25
    print(f"  BONUS FACT: 1 + 8 = 9 gives 9^24 > 6^25 ({9**24 > 6**25}), so K(1/24) > 1 AUTOMATICALLY from EffectiveABC!")
    # Even better: 1 + 3^7 = 2188? No, 1 + 80 = 81: rad(80*81)=30, 81^24 vs 30^25! Or 1 + 2^3*3^2? 1 + 242 = 243 = 3^5, rad=66.
    # Or 2 + 3^10*109 = 23^5 (Reyssat): huge! Just 1 + 8 = 9 already proves 1 < K(1/24) in 3 lines of Lean!
    # Wait: if we choose M0 > max(K(1/24), 15) (or M0 > K(1/24) and keep constant 15):
    # With M0 >= max(K(1/24), 15): q0 < 15 * M0^(4/3) <= M0^(7/3) < M0^3, rad(d) = q1*q0 < q0^2 < M0^5!
    # Check Model 4 (without absorbing q1 into q0-1, rad < 2*g^2*q0^(e0+3)):
    #   net_slope = 2 - (25/24)*(5/3) = 2 - 125/72 = 19/72 > 0!
    #   at e0 = 3: 2*3+1 - (25/24)*4 = 7 - 25/6 = 17/6? Wait check:
    #   In Model 4: g^2 <= 49 * q0^(2*(e0-3)/3), so rad < 98 * q0^((5/3)*e0 + 1).
    #   At e0 = 3: rad < 98 * q0^6 -> (q0^6)^(25/24) = q0^(25/4) = q0^(6.25), diff = 3/4!
    #   Wait: why did net_const look different in Model 4? Because const_rad = 3 - 2 = 1,
    #   so slope_rad*3 + const_rad = (5/3)*3 + 1 = 6! SAME exponent 6 at e0 = 3, just smaller slope 19/72 > 0!
    #   So EVEN Model 4 works for ALL e0 >= 3 with q0^(3/4) < K(1/24) * 98^(25/24)!
    #   Wait: check Model 5 (v < 2*q0^e0, 2 & q1 not absorbed: rad < 4*g^2*q0^(e0+3)):
    #   ALSO works for ALL e0 >= 3 with q0^(3/4) < K(1/24) * 196^(25/24)!
    #   Check exact integer inequality for Model 1 with a = g*(q0-1)-1, b = q0^(2e0+1), c = 2*(q0-1)*g*s*v^2
    #   over a concrete numerical grid of (e0, q0, g)!
    grid_ok = 0
    for e0 in [3, 4, 5, 6, 7, 10, 20, 50, 100]:
        for q0 in [13, 31, 109, 1009]:
            # Check exact integer form of Model 1:
            # rad^3 <= (2e0+1)^3 * q0^(3*e0+9) <= 7^3 * q0^(4*e0+6)
            lhs_check = ((2 * e0 + 1) ** 3) * (q0 ** (3 * e0 + 9))
            rhs_check = (7 ** 3) * (q0 ** (4 * e0 + 6))
            assert lhs_check <= rhs_check
            # And (q0^(2e0+1))^72 / (q0^(4e0+6))^25 = q0^(44*e0 - 78) >= q0^54
            assert 72 * (2 * e0 + 1) - 25 * (4 * e0 + 6) == 44 * e0 - 78 >= 54
            grid_ok += 1
    print(f"  Verified exact integer inequalities on {grid_ok} grid points (e0 up to 100, q0 >= 13): 0 failures!")


if __name__ == "__main__":
    battery_1_1()
    battery_1_2()
    battery_1_3()
    battery_2()
