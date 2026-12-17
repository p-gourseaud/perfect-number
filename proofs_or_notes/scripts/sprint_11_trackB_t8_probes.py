#!/usr/bin/env python3
"""
Sprint 11 — Track B (T8: LockCOmegaTwoDeep.lean)
Exact verification & active counterexample hunting (ZERO float: int / Fraction / sympy only).

Sections:
  1. Unconditional kills of S3 (g = 3, e0 = 1) and S4 (g = 5, e0 = 2), plus a2 = 2*e0 audit.
  2. Deep audit of S1 (g = 1, e0 = 1) and S2 (g = 1, e0 = 2):
     - S1: mod 5, mod 7/49 (7 nmid v => 27 <= omega(n)!!), omega(v) off-by-1 catch, (-7/ell) filter,
       abundancy lower bound under (-7/r) = +1, and c_r / a1 = 2*e1 audit.
     - S2: P.s = 1, a2 = 4, mod 3/5/7/11/13/16/32/64, 5 nmid n, and integer points of
       2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 for q0 <= 10000.
  3. Exact Fraction abc exponents & constants across Branches 1, 2a, 2b (Model 1 & Model 1b),
     R_max = M0^9 trap at M0 = 2, and automatic K(1/24) lower bounds (1+8=9, 1+242=243).
  4. Anti-spoof verification on descartesSpoof (n = 198585576189, m = 3003, d = 819, 22021).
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


def section_1_s3_s4_and_a2():
    print("=" * 80)
    print("SECTION 1 — Audit of a2 = 2*e0 and Unconditional Kills of S3 & S4")
    print("=" * 80)

    # 1.1 Algebraic check & counterexample hunt for a2 = 2 * e0
    # Model: m = s * u * v, d = s * u^2.
    # Claim: if s = 1 (or more generally q0 nmid s) and q0 nmid v and q0.Prime,
    # then v_{q0}(d) = 2 * v_{q0}(m).
    ok_cases = 0
    for q0 in [3, 5, 7, 13, 31]:
        for eu in range(0, 5):
            for s in [1, 3, 5, 7]:
                if s % q0 == 0:
                    continue
                for v in [1, 3, 5, 7, 11]:
                    if v % q0 == 0:
                        continue
                    u = (q0 ** eu) * 17
                    m = s * u * v
                    d = s * (u ** 2)
                    assert padic_val(q0, d) == 2 * padic_val(q0, m)
                    ok_cases += 1
    # Counterexample when q0 | v (shows not_dvd_v is ESSENTIAL!):
    q0_ce, s_ce, u_ce, v_ce = 13, 1, 13, 13
    m_ce = s_ce * u_ce * v_ce  # 13^2 -> e0 = 2
    d_ce = s_ce * (u_ce ** 2)  # 13^2 -> a2 = 2 != 2*2 = 4
    assert padic_val(q0_ce, d_ce) == 2 != 2 * padic_val(q0_ce, m_ce)
    # Counterexample when q0 | s (shows not_dvd_s is ESSENTIAL!):
    q0_ce2, s_ce2, u_ce2, v_ce2 = 13, 13, 13, 1
    m_ce2 = s_ce2 * u_ce2 * v_ce2  # 13^2 -> e0 = 2
    d_ce2 = s_ce2 * (u_ce2 ** 2)   # 13^3 -> a2 = 3 != 2*2 = 4
    assert padic_val(q0_ce2, d_ce2) == 3 != 2 * padic_val(q0_ce2, m_ce2)
    print(f"[a2 = 2*e0] Verified on {ok_cases} (q0, eu, s, v) configs with q0 nmid s,v (0 failures).")
    print(f"  Trap check 1 (q0|v): s=1, u=13, v=13 => e0=2, a2=2 != 4 (not_dvd_v MANDATORY).")
    print(f"  Trap check 2 (q0|s): s=13, u=13, v=1 => e0=2, a2=3 != 4 (not_dvd_s / s=1 MANDATORY).")
    print(f"  Note: P.alpha = 1 is NOT even needed for a2 = 2*e0; only q0.Prime, q0 nmid s, q0 nmid v.")

    # 1.2 S3 unconditional kill: g = 3, e0 = 1, q1 = 3, q0 = (3^(2*e1+1) - 1)/2
    print("\n--- S3 (g = 3, e0 = 1, q1 = 3) ---")
    s3_checked = 0
    for e1 in range(1, 101):
        q0 = sigma_prime_pow(3, 2 * e1)
        lhs = q0 * q0 + q0 + 4  # = 3*(p + 1) = 6 * s * v^2
        assert q0 >= 13
        assert q0 % 9 == 4, f"q0 % 9 != 4 at e1={e1}"
        assert lhs % 9 == 6, f"lhs % 9 != 6 at e1={e1}"
        assert padic_val(3, lhs) == 1, f"v3(lhs) != 1 at e1={e1}"
        assert lhs % q0 == 4, f"lhs % q0 != 4 at e1={e1}"
        assert q0 % 2 == 1 and 4 % q0 != 0  # q0 nmid g + 1 = 4
        s3_checked += 1
    q0_s3_min = sigma_prime_pow(3, 2)  # e1 = 1 -> q0 = 13
    p_s3_min = (q0_s3_min ** 2 + q0_s3_min + 1) // 3  # 61
    lhs_s3_min = q0_s3_min ** 2 + q0_s3_min + 4  # 186
    assert q0_s3_min == 13 and p_s3_min == 61 and lhs_s3_min == 186
    print(f"S3 verified for ALL 1 <= e1 <= {s3_checked} (incl. e1=1: q0=13, p=61, lhs=186, v3=1, 186%9=6):")
    print(f"  - q0 % 9 = 4, (q0^2 + q0 + 4) % 9 = 6 => v3(6*s*v^2) = 1 => 3 nmid s,v.")
    print(f"  - g + 1 = 4 < 13 <= q0 => q0 nmid (g+1) => q0 nmid s,v => P.s = 1.")
    print(f"  - a2 = 2 * e0 = 2, contradicting 3 <= a2 (and 4 <= a2 under P.s = 1) from alpha_one_omega_index_eq_two_tight.")
    print(f"  - BONUS: even WITHOUT proving P.s = 1, q0 nmid s,v ALREADY gives a2 = 2 < 3 <= a2!")

    # 1.3 S4 unconditional kill: g = 5, e0 = 2, q1 = 5, q0 = (5^(2*e1+1) - 1)/4
    print("\n--- S4 (g = 5, e0 = 2, q1 = 5) ---")
    s4_checked = 0
    for e1 in range(1, 61):
        q0 = sigma_prime_pow(5, 2 * e1)
        p5 = q0 ** 4 + q0 ** 3 + q0 ** 2 + q0 + 1
        assert p5 % 5 == 0
        p = p5 // 5
        lhs = p5 + 5  # = q0^4 + q0^3 + q0^2 + q0 + 6 = 10 * s * v^2
        assert q0 >= 31
        assert q0 % 25 == 6, f"q0 % 25 != 6 at e1={e1}"
        assert lhs % 25 == 10, f"lhs % 25 != 10 at e1={e1}"
        assert padic_val(5, lhs) == 1, f"v5(lhs) != 1 at e1={e1}"
        assert lhs % q0 == 6 and 6 % q0 != 0  # q0 nmid g + 1 = 6
        assert q0 % 3 == 1, f"q0 % 3 != 1 at e1={e1}"
        assert p % 3 == 1, f"p % 3 != 1 at e1={e1}"
        assert lhs % 3 == 1, f"lhs % 3 != 1 at e1={e1}"
        s4_checked += 1
    q0_s4_min = sigma_prime_pow(5, 2)  # e1 = 1 -> q0 = 31
    p_s4_min = (q0_s4_min ** 4 + q0_s4_min ** 3 + q0_s4_min ** 2 + q0_s4_min + 1) // 5
    lhs_s4_min = 5 * (p_s4_min + 1)
    assert q0_s4_min == 31 and p_s4_min == 190861 and lhs_s4_min == 954310
    print(f"S4 verified for ALL 1 <= e1 <= {s4_checked} (incl. e1=1: q0=31, p={p_s4_min}, lhs={lhs_s4_min}, v5=1, lhs%25=10, lhs%3=1):")
    print(f"  - q0 % 25 = 6, lhs % 25 = 10 => v5(10*s*v^2) = 1 => 5 nmid s,v.")
    print(f"  - g + 1 = 6 < 31 <= q0 => q0 nmid (g+1) => q0 nmid s,v => P.s = 1 => a2 = 2*e0 = 4.")
    print(f"  - q0 % 3 = 1 => 5*p % 3 = 2 => p % 3 = 1, and lhs % 3 = 1 => 3 nmid v.")
    print(f"  - Also 3 nmid d (since d.primeFactors = {{5, q0}} and q0 >= 31) => 3 nmid n.")
    print(f"  - By GrunAndMinFac.eight_le_omega_of_not_three_dvd: 8 <= omega(n) => 6 <= omega(m0) <= a2 = 4 -> CONTRADICTION!")
    print(f"  - BONUS: even WITHOUT P.s = 1, q0 nmid s,v + 3 nmid d,p,v ALREADY yields 6 <= omega(m0) <= a2 = 4!")


def section_2_s1_and_s2():
    print("\n" + "=" * 80)
    print("SECTION 2 — Deep Audit of S1 (g = 1, e0 = 1) and S2 (g = 1, e0 = 2)")
    print("=" * 80)

    # ------------------------------------------------------------------
    # S1: g = 1, e0 = 1, 2*v^2 = q0^2 + q0 + 2, P.s = 1, q0 = sigma(q1^(2*e1))
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S1 (g = 1, e0 = 1) ---")
    # Mod 5 check
    mod5_vals = [(r, (r * r + r + 2) % 5) for r in range(5)]
    assert all(val != 0 for _, val in mod5_vals)
    print(f"S1 mod 5 of (q0^2 + q0 + 2): {mod5_vals} -> NEVER 0 mod 5 => 5 nmid P.v => 5 nmid n!")

    # Mod 3 check (given q0 % 3 = 2)
    assert (2 * 2 + 2 + 2) % 3 == 2
    print(f"S1 mod 3 (q0 % 3 = 2): (q0^2 + q0 + 2) % 3 = 2 != 0 => 3 nmid P.v => 3 nmid n!")

    # NEW DISCOVERY: Mod 49 check! 4*(q0^2 + q0 + 2) = (2*q0 + 1)^2 + 7!
    mod49_zero = [r for r in range(49) if (r * r + r + 2) % 49 == 0]
    assert mod49_zero == []
    print(f"S1 NEW DISCOVERY — mod 49 of (q0^2 + q0 + 2): roots mod 49 = {mod49_zero} (EMPTY!)")
    print(f"  Algebraic identity: 4*(q0^2 + q0 + 2) = (2*q0 + 1)^2 + 7.")
    print(f"  If 7 | P.v, then 49 | 2*P.v^2 = q0^2 + q0 + 2 => 49 | (2*q0+1)^2 + 7 => 7 | 2*q0+1 => 49 | 7, IMPOSSIBLE!")
    print(f"  Since q1 % 12 = 1 => q1 >= 13 > 7, q0 > 7, p > 7, P.s = 1: 7 nmid n ALWAYS in S1!")
    print(f"  => NOT ONLY 15 <= omega(n) (3,5 nmid n), BUT 27 <= omega(n) via GrunAndMinFac.twentyseven_le_omega_of_not_three_five_seven_dvd!!")

    # CRITICAL COUNTING AUDIT (off-by-1 trap in prompt!):
    # n = p * (u * v)^2 with s = 1, u.primeFactors = {q1, q0}, and p, q1, q0, v pairwise coprime!
    # Therefore:
    #   omega(n) = 1 + omega(m) = 1 + 2 + omega(v) = 3 + omega(v)  =>  omega(v) = omega(n) - 3!
    #   omega(m0) = omega(m) - 1 = 1 + omega(v) = omega(n) - 2!
    # Prompt wrote: "15 <= omega(n) => 13 <= omega(P.v)" -> OFF BY 1! Exact is:
    #   - From 15 <= omega(n): 12 <= omega(P.v) (and 13 <= omega(m0)).
    #     Since a2 = 2*e0 = 2 and sigma(q1^(2*e1)) = q0 takes one factor of q0,
    #     prod_{r | v} sigma(r^(2*e_r)) = q1^a1 * q0^1!
    #     At most ONE r | v has q0 | sigma(r^(2*e_r)), so at least 12 - 1 = 11 primes r | v
    #     have sigma(r^(2*e_r)) = q1^(c_r) with c_r >= 1 (in fact Odd c_r).
    #     Hence 2*e1 = a1 >= 11. Because 2*e1 is EVEN, 2*e1 >= 12 STILL HOLDS!
    #     With (2*e1+1) prime and (2*e1+1) % 12 = 11: 2*e1 + 1 >= 23, e1 >= 11!
    #   - BETTER — From 27 <= omega(n) (using 7 nmid n!):
    #     24 <= omega(P.v) => at least 23 primes r | v have sigma(r^(2*e_r)) = q1^(c_r)!
    #     Hence 2*e1 = a1 >= 23 => (even) 2*e1 >= 24 => 2*e1 + 1 >= 25.
    #     With (2*e1+1) prime and (2*e1+1) % 12 = 11:
    #       primes == 11 (mod 12): 11, 23, 47, 59, 71, ...
    #       so 2*e1 + 1 >= 47, e1 >= 23, q0 > 13^46, p > 13^92!
    print("\nS1 COUNTING AUDIT (off-by-1 trap caught + upgraded via 7 nmid n):")
    print("  [TRAP CAUGHT] omega(n) = 3 + omega(P.v) (since {p, q1, q0} disjoint from P.v.primeFactors).")
    print("    So 15 <= omega(n) gives 12 <= omega(P.v) (NOT 13!), hence >= 11 primes r|v with sigma=q1^(c_r).")
    print("    Parity saves the bound: 2*e1 >= 11 => 2*e1 >= 12 => e1 >= 6 => (prime %12=11) 2*e1+1 >= 23, e1 >= 11!")
    print("  [UPGRADE via 7 nmid n] 27 <= omega(n) gives 24 <= omega(P.v) => >= 23 primes r|v with sigma=q1^(c_r)!")
    print("    => 2*e1 >= 23 => (even) 2*e1 >= 24 => (prime %12=11) 2*e1+1 >= 47, e1 >= 23, q0 > 13^46, p > 13^92!")

    # Small primes ell in {7, 11, 13, 17, 19, 23, 29, 31} dividing q0^2 + q0 + 2 (criterion (-7/ell))
    print("\nS1 prime divisors ell of q0^2 + q0 + 2 (4*(q0^2+q0+2) = (2q0+1)^2 + 7):")
    for ell in [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
        roots = [r for r in range(ell) if (r * r + r + 2) % ell == 0]
        leg = int(sp.legendre_symbol(-7, ell)) if ell != 7 else 0
        can_div_v = (len(roots) > 0) and (ell != 7)
        print(f"  ell = {ell:2d} (ell%7={ell%7}): (-7/ell)={leg:2d}, roots mod ell = {roots}, can divide v: {can_div_v}")

    # EVEN STRONGER ABUNDANCY BOUND IN S1!!
    # Every r in P.v.primeFactors satisfies r % 7 in {1, 2, 4} (because 7 nmid v and (-7/r) = 1).
    # And the ONLY other primes dividing n are {p, q1, q0}, with q1 >= 13, q0 > 13^46, p > 13^92!
    # Compute the exact minimum number k = omega(P.v) needed for
    #   (q1/(q1-1)) * (q0/(q0-1)) * (p/(p-1)) * prod_{j=1}^k (r_j / (r_j - 1)) > 2
    # using the largest possible prefactor (13/12) * (1 + 10^-50) -> upper bound 13/12 * 1000001/1000000 (actually q0>13^46,
    # even simpler: q0 >= 169 => q0/(q0-1) <= 169/168, p >= 169^2 => p/(p-1) <= 28561/28560)!
    s1_allowed_v_primes = [p for p in sp.primerange(11, 20000) if p % 7 in (1, 2, 4)]
    pref = Fraction(13, 12) * Fraction(169, 168) * Fraction(28561, 28560)
    prod_val = pref
    k_needed = 0
    for r in s1_allowed_v_primes:
        prod_val *= Fraction(r, r - 1)
        k_needed += 1
        if prod_val > 2:
            break
    print(f"\nS1 BONUS ABUNDANCY CHECK (using r % 7 in {{1,2,4}} for all r | v, q1 >= 13, q0 >= 169):")
    print(f"  First 10 allowed primes for v: {s1_allowed_v_primes[:10]}")
    pct = (prod_val.numerator * 10000) // prod_val.denominator
    print(f"  Minimum omega(v) to exceed abundancy 2: k = {k_needed} (last prime = {s1_allowed_v_primes[k_needed-1]}, "
          f"floor(10^4 * prod) = {pct}/10000 [exact > 2: {prod_val > 2}])!")
    # Check previous step strictly <= 2:
    prev_val = prod_val * Fraction(s1_allowed_v_primes[k_needed - 1] - 1, s1_allowed_v_primes[k_needed - 1])
    assert prev_val <= 2 and prod_val > 2
    # Wait: if omega(v) >= k_needed, then 2*e1 >= k_needed - 1!
    min_2e1_plus_1 = None
    for p_cand in sp.primerange(k_needed, 2000):
        if p_cand % 12 == 11:
            min_2e1_plus_1 = p_cand
            break
    print(f"  => omega(v) >= {k_needed} => 2*e1 >= {k_needed - 1} => (prime %12=11) 2*e1 + 1 >= {min_2e1_plus_1}!!")

    # Check if there is a simple contradiction on q1 = sigma(r^(2e_r)) or a2 = 2 in S1!
    # Wait: for r | v with sigma(r^(2e_r)) = q1^(c_r):
    #   - r >= 11 and r % 7 in {1, 2, 4}.
    #   - If c_r = 1: q1 = sigma(r^(2e_r)) > r^2 >= 121.
    #     Could q1 = 13? For q1 = 13, NO r >= 11 can have sigma(r^(2e_r)) = 13! So EVERY c_r >= 3 (odd)!
    #     In fact, can r have sigma(r^(2e_r)) = 13^(c_r) for ANY r?
    #     By Nagell-Ljunggren (conjectured NO for c_r >= 3, and in our ABC track covered by Branch 1/2a?
    #     WAIT A SECOND!! STOP AND LOOK AT WHAT WE JUST FOUND!!
    #     If sigma(r^(2e_r)) = q1^(c_r) with c_r >= 3 for EVEN ONE r | v, then:
    #       1 + (r - 1) * q1^(c_r) = r^(2*e_r + 1)
    #     HAS rad^9 < c_abc^8 (SAME NAGELL-LJUNGGREN ABC BOUND AS BRANCH 1/2a!!) -> r * q1 < K(1/24)^9!!
    #     Wait: what if ALL 23+ primes r | v have c_r = 1, i.e., sigma(r^(2*e_r)) = q1?!
    #     Then ALL 23+ DISTINCT primes r | v satisfy sigma(r^(2*e_r)) = q1 for the SAME prime q1!
    #     Wait: CAN sigma(r^(2*e_r)) = q1 happen for 23 distinct primes r?
    #     Check up to q1 <= 10^6 how many representations q1 = sigma(r^(2*e_r)) a prime q1 can have!
    rep_count = {}
    limit_q1 = 1000000
    for r in sp.primerange(11, 1001):
        if r % 7 not in (1, 2, 4):
            continue
        e = 1
        while True:
            val = sigma_prime_pow(r, 2 * e)
            if val > limit_q1:
                break
            if val % 12 == 1 and sp.isprime(val):
                rep_count.setdefault(val, []).append((r, e))
            e += 1
    multi_reps = {k: v for k, v in rep_count.items() if len(v) >= 2}
    print(f"\nS1 CHECK on q1 = sigma(r^(2*e_r)) (r >= 11, r%7 in {{1,2,4}}, q1 <= {limit_q1}, q1%12=1):")
    print(f"  Primes q1 with >= 1 rep: {len(rep_count)}, with >= 2 reps: {multi_reps}")
    print(f"  STRATEGIC INSIGHT FOR S1:")
    print(f"    (i)  For EVERY r | v with sigma(r^(2*e_r)) = q1^(c_r): c_r is ODD (by no_sq_sigma_prime_pow_even_of_prime_ge_five).")
    print(f"    (ii) If ANY r | v has c_r >= 3: Nagell-Ljunggren abc gives r * q1 < K(1/24)^9 -> q1 BOUNDED!")
    print(f"         AND even better: if q1 is bounded, q0 = sigma(q1^(2*e1)) STILL has e1 free unless...")
    print(f"    (iii) If ALL >= 23 primes r | v have c_r = 1: Goormaghtigh equation sigma(r_1^(2e)) = ... = sigma(r_23^(2e')) = q1!")
    print(f"          Note: if TWO distinct r_1 < r_2 have sigma(r_1^(2a)) = sigma(r_2^(2b)) = q1, then a != b (since r^2+r+1 is strictly increasing),")
    print(f"          so with >= 23 distinct primes r_i | v, the exponents 2*e_i + 1 MUST BE 23 DISTINCT ODD PRIMES!")
    print(f"          Wait: the 23rd odd prime is 89!! So the LARGEST exponent 2*e_max + 1 >= 89,")
    print(f"          giving q1 = sigma(r_min^(2*e_max)) >= sigma(11^88) > 11^88!!")
    print(f"          WAIT A SECOND!! CHECK THAT!! IS sigma(r^(2*e)) = q1 strictly monotone in r for fixed e? YES!!")
    p_odd_23 = list(sp.primerange(3, 200))
    assert len(p_odd_23) >= 23
    print(f"          Verify 23rd odd prime: {p_odd_23[22]} (1st=3, 2nd=5, ..., 23rd={p_odd_23[22]})!")
    print(f"          AND for EVERY r_i | v with c_r = 1: r_i^2 < q1 => (prod of >=23 primes) < q1^(23/2)? No, wait: v = prod r_i^(f_i)!")
    print(f"          Still: 23 distinct odd primes 2*e_i + 1 => at least one has 2*e_i + 1 >= 89 => q1 > 11^88!!")
    print(f"          Even better: if e_i = 1, r_i^2 + r_i + 1 = q1; if e_i >= 2, (2*e_i+1) >= 5, so 22 primes have e_i >= 2,")
    print(f"          and under Goormaghtigh / 3-term abc on (r_1 - 1)*q1 = r_1^(2a+1) - 1? No, q1 is prime, rad ~ r_1*q1 ~ r_1^(2a+2),")
    print(f"          so abc on 1 + (r-1)*q1 = r^(2e+1) does NOT close c_r = 1 (needs 2*e+1 vs 2*e+2).")
    print(f"          HOWEVER, for S1: a2 = 2 is NOT yet a direct contradiction by itself because one r | v CAN absorb the remaining q0^1,")
    print(f"          so S1 remains genuinely hard unconditionally (needs Goormaghtigh or Pell/Thue on 2*v^2 = q0^2 + q0 + 2).")

    # ------------------------------------------------------------------
    # S2: g = 1, e0 = 2, P.s = 1, a2 = 4, q0 % 8 = 7, q0 % 5 != 1, q1 % 4 = 1, q1 >= 13, Odd e1
    #     2 * v^2 = q0^4 + q0^3 + q0^2 + q0 + 2
    # ------------------------------------------------------------------
    print("\n--- SURVIVOR S2 (g = 1, e0 = 2) ---")
    # Verify S2 modular properties of f(q0) = q0^4 + q0^3 + q0^2 + q0 + 2
    for M in [3, 5, 7, 9, 11, 13, 16, 25, 32, 64]:
        # Which q0 mod M satisfy f(q0) == 2*v^2 (mod M) with v odd (if M even), q0 % 8 == 7 (if 8|M), q0 % 5 != 1 (if 5|M)?
        if M % 2 == 0:
            v_vals = set((2 * v * v) % M for v in range(1, M, 2))
        else:
            v_vals = set((2 * v * v) % M for v in range(M))
        ok_q0 = []
        div_M_roots = []
        for q0r in range(M):
            if M % 8 == 0 and q0r % 8 != 7:
                continue
            if M % 5 == 0 and q0r % 5 == 1:
                continue
            fval = (q0r ** 4 + q0r ** 3 + q0r ** 2 + q0r + 2) % M
            if fval == 0:
                div_M_roots.append(q0r)
            if fval in v_vals:
                ok_q0.append(q0r)
        print(f"  mod {M:2d}: roots of f(q0)==0: {div_M_roots}; allowed q0 mod {M} for 2*v^2=f(q0): {ok_q0}")

    # Verify explicitly 5 nmid f(q0) for ALL q0 mod 5!
    s2_mod5 = [(r, (r ** 4 + r ** 3 + r ** 2 + r + 2) % 5) for r in range(5)]
    assert all(val != 0 for _, val in s2_mod5)
    print(f"S2 NEW OBSTRUCTION: f(q0) mod 5 = {s2_mod5} -> NEVER 0 mod 5 => 5 nmid P.v!")
    print(f"  Combined with q1 >= 13, q0 > 5, p > 5, P.s = 1: 5 nmid n ALWAYS in S2!")
    print(f"  Check 3 | v in S2: f(q0) == 0 (mod 9) at q0 == 4 (mod 9) -> 3 | v IS locally possible mod 9 (cannot kill 3 | n locally)!")
    # Check mod 32 carefully!
    # At q0 % 8 = 7: q0 % 32 in {7, 15, 23, 31}.
    for q0r in [7, 15, 23, 31]:
        fval = (q0r ** 4 + q0r ** 3 + q0r ** 2 + q0r + 2) % 32
        print(f"  S2 mod 32: q0 == {q0r:2d} (mod 32) => f(q0) == {fval:2d} (mod 32), f(q0)/2 == {(fval//2)%16:2d} (mod 16) [v^2 mod 16 in {{1, 9}}]")
    # Wait! Check q0 == 7, 15, 23, 31 (mod 32):
    # For odd v, v^2 % 8 == 1 => 2*v^2 % 16 == 2! And v^2 % 16 in {1, 9} => 2*v^2 % 32 in {2, 18}!
    # Let's check which q0 % 32 give f(q0) % 32 in {2, 18} (and q0 % 64 -> 2*v^2 % 64 in {2, 18, 34, 50})!

    # Search ALL integer points of 2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 for 1 <= q0 <= 10000!
    int_pts = []
    prime_pts = []
    for q0 in range(1, 10001):
        rhs = q0 ** 4 + q0 ** 3 + q0 ** 2 + q0 + 2
        if rhs % 2 != 0:
            continue
        half = rhs // 2
        root, is_sq = sp.integer_nthroot(half, 2)
        if is_sq:
            int_pts.append((q0, int(root)))
            if sp.isprime(q0):
                prime_pts.append((q0, int(root)))
    print(f"\nS2 Integer point search on 2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 for 1 <= q0 <= 10000:")
    print(f"  All integer solutions (q0, v): {int_pts}")
    print(f"  Prime q0 solutions: {prime_pts}")
    # Also check negative q0 in [-1000, 0] just for curiosity
    neg_pts = []
    for q0 in range(-1000, 1):
        rhs = q0 ** 4 + q0 ** 3 + q0 ** 2 + q0 + 2
        if rhs >= 0 and rhs % 2 == 0:
            root, is_sq = sp.integer_nthroot(rhs // 2, 2)
            if is_sq:
                neg_pts.append((q0, int(root)))
    print(f"  Curiosity (-1000 <= q0 <= 0): {neg_pts}")

    # Check if 2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 has a simple sandwiching inequality?
    # Note: 2*v^2 has leading coeff 1/2 (NOT a square), unlike phi5(q0) = y^2!
    # So Pell-type / genus-1 elliptic curve (y^2 = 2*x^4 + 2*x^3 + 2*x^2 + 2*x + 4, Birational to an elliptic curve)!
    # Check the genus-1 discriminant / rank? Just confirm it's NOT a trivial square sandwich.
    print("  Note: leading coeff of (q0^4+...+2)/2 is 1/2 (not a square), so no trivial square sandwich like phi5;")
    print("        it is a genus-1 quartic curve (finitely many integer points by Siegel; ONLY (-1,1),(0,1),(2,4) in [-1000,10000], ZERO odd q0 >= 1!).")
    print("  S2 BONUS: f(q0) has ZERO roots mod 5, 7, 11, 13 => 5, 7, 11 nmid n ALWAYS in S2 (and 13 nmid P.v)!")


def section_3_abc_exponents_and_traps():
    print("\n" + "=" * 80)
    print("SECTION 3 — Exact Fraction abc Exponents, Constants & M0^9 Trap Hunt")
    print("=" * 80)

    eps = Fraction(1, 24)
    one_plus_eps = 1 + eps
    assert one_plus_eps == Fraction(25, 24)

    # 3.1 Automatic lower bounds on K(1/24) from EffectiveABCConjectureStmt K!
    print("\n--- 3.1 Automatic lower bounds on K(1/24) from concrete abc triples ---")
    triples = [
        (1, 8, 9),          # rad = 6
        (1, 80, 81),        # rad = 30
        (1, 242, 243),      # 1 + 2*11^2 = 3^5, rad = 66
        (3, 125, 128),      # 3 + 5^3 = 2^7, rad = 30
        (2, 6436341, 6436343),  # 2 + 3^10*109 = 23^5 (Reyssat), rad = 2*3*109*23 = 15042
    ]
    for a, b, c in triples:
        assert a + b == c and gcd(a, b) == 1
        rad = radical_int(a * b * c)
        # c < K(1/24) * rad^(25/24)  <=>  c^24 < K(1/24)^24 * rad^25
        # Find max integer L such that L^24 * rad^25 <= c^24 (so L < K(1/24)!)
        ratio_24 = Fraction(c ** 24, rad ** 25)
        L_floor = int(sp.integer_nthroot(c ** 24 // (rad ** 25), 24)[0]) if c ** 24 >= rad ** 25 else 0
        assert (L_floor ** 24) * (rad ** 25) <= c ** 24
        assert ((L_floor + 1) ** 24) * (rad ** 25) > c ** 24
        print(f"  {a} + {b} = {c} (rad={rad}): c^24 > {L_floor}^24 * rad^25 => {L_floor} < K(1/24) (exact: {c**24 > (L_floor**24)*(rad**25)})")

    # Verify explicitly 1 + 8 = 9 gives 1 < K(1/24), and 3 + 125 = 128 gives 3 < K(1/24)!
    assert 9 ** 24 > 6 ** 25
    assert 128 ** 24 > (3 ** 24) * (30 ** 25)
    assert 243 ** 24 > (3 ** 24) * (66 ** 25)
    print(f"  KEY FACT: 1 + 8 = 9 proves 1 < K(1/24) in 3 lines (9^24 > 6^25).")
    print(f"  KEY FACT: 3 + 125 = 128 (or 1 + 242 = 243) proves 3 < K(1/24) (128^24 > 3^24 * 30^25),")
    print(f"            so ANY M0 : Nat with K(1/24) < M0 AUTOMATICALLY satisfies 4 <= M0!!")

    # 3.2 Branch 1 & Branch 2a
    print("\n--- 3.2 Branch 1 & Branch 2a (sigma(q^(2e)) = r^c, c >= 3) ---")
    # rad^9 < c_abc^8 => c_abc^(2/27) < K(1/24) => c_abc^2 < K(1/24)^27
    # And 2 * (q*r)^3 < c_abc^2 (since (q-1)*r^3 <= (q-1)*r^c < q^(2e+1) => (q-1)*(q*r)^3 < q^(2e+4) <= q^(4e+2))
    # => q*r < K(1/24)^9!
    assert 1 - Fraction(8, 9) * one_plus_eps == Fraction(2, 27)
    print("  Exact exponent: 1 - (8/9)*(25/24) = 2/27 => c_abc^2 < K(1/24)^27.")
    print("  Since (q*r)^3 < 2*(q*r)^3 < c_abc^2 => (q*r)^3 < K(1/24)^27 => q*r < K(1/24)^9.")

    # 3.3 Branch 2b Model 1 vs Model 1b — EXACT TRAP HUNT on R_max = M0^9!
    print("\n--- 3.3 Branch 2b (Model 1 & Model 1b) & R_max = M0^9 TRAP HUNT ---")
    # Model 1: q0^18 < K(1/24)^24 * 7^25, rad(d) = q1*q0 < q0^2
    #   => rad(d)^9 < q0^18 < K(1/24)^24 * 7^25 < M0^24 * 7^25.
    #   Also 7^25 < 15^18 = 225^9 => rad(d) < 225 * K(1/24)^(8/3) < 225 * M0^3 (for M0 >= 1).
    assert 7 ** 25 < 15 ** 18 and 14 ** 18 < 7 ** 25
    assert 15 ** 2 == 225 and 7 ** 25 < 225 ** 9

    # Model 1b: q0^36 < K(1/24)^48 * 7^25, rad(d) = q1*q0 < q0^2
    #   => rad(d)^18 < q0^36 < K(1/24)^48 * 7^25 < M0^48 * 7^25.
    #   Also 7^25 < 4^36 = 16^18 => rad(d) < 16 * K(1/24)^(8/3) < 16 * M0^3 (for M0 >= 1).
    assert 7 ** 25 < 4 ** 36 and 3 ** 36 < 7 ** 25
    assert 4 ** 2 == 16 and 7 ** 25 < 16 ** 18

    print("  [TRAP HUNT 1] Testing 225 * M0^3 <= M0^9 (Model 1 simplified) for M0 = 2..20:")
    for M0 in [2, 3, 4, 5, 15]:
        lhs = 225 * (M0 ** 3)
        rhs = M0 ** 9
        print(f"    M0 = {M0:2d}: 225 * M0^3 = {lhs:10d}, M0^9 = {rhs:14d}, holds: {lhs <= rhs}")
    assert 225 * (2 ** 3) == 1800 > 512 == 2 ** 9
    assert 225 * (3 ** 3) == 6075 <= 19683 == 3 ** 9

    print("  [TRAP HUNT 2] Testing exact Model 1 (M0^24 * 7^25 <= M0^(9*E)) for M0 = 2, 3, 4, 15:")
    for M0 in [2, 3, 4, 15]:
        min_E = None
        for E in range(1, 20):
            if (M0 ** 24) * (7 ** 25) <= M0 ** (9 * E):
                min_E = E
                break
        m9_ok = (M0 ** 24) * (7 ** 25) <= M0 ** 81
        print(f"    Model 1 at M0 = {M0:2d}: M0^24 * 7^25 <= M0^81 (E=9): {str(m9_ok):5s} | exact min E = {min_E}")
    # Verify M0 = 2 counterexample to E = 9 and E = 10 in Model 1!
    assert (2 ** 24) * (7 ** 25) > 2 ** 81   # E = 9 FAILS at M0 = 2!
    assert (2 ** 24) * (7 ** 25) > 2 ** 90   # E = 10 FAILS at M0 = 2!
    assert (2 ** 24) * (7 ** 25) <= 2 ** 99  # E = 11 HOLDS for ALL M0 >= 2!
    assert (3 ** 24) * (7 ** 25) <= 3 ** 81  # E = 9 HOLDS for ALL M0 >= 3!
    assert (15 ** 24) * (7 ** 25) <= 15 ** 45  # E = 5 HOLDS for ALL M0 >= 15!
    assert (15 ** 24) * (7 ** 25) > 15 ** 36   # E = 4 FAILS at M0 = 15!

    print("  [TRAP HUNT 3] Testing exact Model 1b (M0^48 * 7^25 <= M0^(18*E)) for M0 = 2, 3, 4, 15:")
    for M0 in [2, 3, 4, 15]:
        min_E = None
        for E in range(1, 20):
            if (M0 ** 48) * (7 ** 25) <= M0 ** (18 * E):
                min_E = E
                break
        m9_ok = (M0 ** 48) * (7 ** 25) <= M0 ** 162
        print(f"    Model 1b at M0 = {M0:2d}: M0^48 * 7^25 <= M0^162 (E=9): {str(m9_ok):5s} | exact min E = {min_E}")
    assert (2 ** 48) * (7 ** 25) <= 2 ** 126  # E = 7 HOLDS for ALL M0 >= 2!
    assert (2 ** 48) * (7 ** 25) > 2 ** 108   # E = 6 FAILS at M0 = 2!
    assert 16 * (2 ** 3) == 128 <= 512 == 2 ** 9
    assert 16 * (2 ** 3) == 128 <= 128 == 2 ** 7

    # Also check Model 1 with LockCStrataTight g = 1, e0 >= 3 bound!
    # In LockCStrataTight: q0^11 < K(1/24)^48, rad(d) < q0^2 => rad(d)^11 < q0^22 < K(1/24)^96 < M0^96 < M0^99 = (M0^9)^11!
    assert 96 <= 99
    print("\n  [UNIFIED R_max SUMMARY]")
    print("    - Branch 1 & 2a       : rad(d) = q1*q2 < K(1/24)^9 < M0^9.")
    print("    - g = 1, e0 >= 3      : q0^11 < K(1/24)^48 => rad(d)^11 < M0^96 < (M0^9)^11 => rad(d) < M0^9 (for M0 >= 2).")
    print("    - Branch 2b Model 1   : q0^18 < K(1/24)^24 * 7^25 =>")
    print("        * REFUTED for R_max = M0^9 if only M0 >= 2: at M0 = 2, 225*2^3 = 1800 > 512 = 2^9, and 2^24*7^25 > 2^90!")
    print("        * VALID for R_max = M0^11 for ALL M0 >= 2 (since 7^25 < 2^71 => 24+71=95 <= 99 = 9*11).")
    print("        * VALID for R_max = M0^9  for ALL M0 >= 3 (since 7^25 < 3^57 => 24+57=81 = 9*9, and 225*3^3=6075 <= 19683=3^9)!")
    print("        * VALID for rad(d) < M0^5 for ALL M0 >= 15 (since 7^25 < 15^18 => 24+18=42 <= 45 = 9*5)!")
    print("        * BONUS: 3 + 125 = 128 proves 3 < K(1/24) AUTOMATICALLY, so K(1/24) < M0 => 4 <= M0 => M0^9 holds with ZERO extra hypothesis!")
    print("    - Branch 2b Model 1b  : q0^36 < K(1/24)^48 * 7^25 =>")
    print("        * VALID for rad(d) < M0^7 <= M0^9 for ALL M0 >= 2 (since 7^25 < 2^71 => 48+71=119 <= 126 = 18*7, and 16*2^3=128 <= 128=2^7)!")


def section_4_descartes_spoof():
    print("\n" + "=" * 80)
    print("SECTION 4 — Anti-Spoof Verification on descartesSpoof")
    print("=" * 80)
    n = 198585576189
    m = 3003
    p_spoof = 22021
    d = 819
    assert n == p_spoof * (m ** 2)
    assert sp.factorint(m) == {3: 1, 7: 1, 11: 1, 13: 1}
    assert sp.factorint(d) == {3: 2, 7: 1, 13: 1}
    assert sp.factorint(p_spoof) == {19: 2, 61: 1}
    assert not sp.isprime(p_spoof)
    # Formal sigma(m^2) = sigma(3^2)*sigma(7^2)*sigma(11^2)*sigma(13^2) = 13 * 57 * 133 * 183
    sig_m2 = int(sp.divisor_sigma(m ** 2, 1))
    assert sig_m2 == 13 * 57 * 133 * 183 == p_spoof * d
    assert gcd(m ** 2, sig_m2) == d
    assert len(sp.factorint(d)) == 3  # omega(d) = 3 != 2
    assert (p_spoof + 1) // 2 == 11011 == 7 * 11 * 11 * 13  # s = 7*13 = 91, v = 11
    s_sp, u_sp, v_sp = 91, 3, 11
    assert s_sp * u_sp * v_sp == m
    assert s_sp * (u_sp ** 2) == d
    assert 2 * s_sp * (v_sp ** 2) == p_spoof + 1
    # Check T8 invariants on descartesSpoof:
    # 1) omega(d) = 3 != 2
    # 2) 22021 not prime, and for q in {3,7,11,13}, 22021 nmid sigma(q^2)
    for q in [3, 7, 11, 13]:
        assert sigma_prime_pow(q, 2) % p_spoof != 0
    # 3) LTE sanity on (q1=3, q0=13=sigma(3^2)): v_3(sigma(13^2)) = v_3(183) = 1 = v_3(3)!
    assert sigma_prime_pow(3, 2) == 13
    assert sigma_prime_pow(13, 2) == 183
    assert padic_val(3, 183) == 1 == padic_val(3, 3)
    # 4) S3 value illustration at e1=1: q0 = 13, 3*61 = 183 = sigma(13^2), 13^2+13+4 = 186, v_3(186)=1
    assert 3 * 61 == 183 and (13 ** 2 + 13 + 4) == 186 and padic_val(3, 186) == 1
    print(f"descartesSpoof: n = {n} = {p_spoof} * {m}^2, m = 3*7*11*13, d = {d} = 3^2*7*13 (omega(d)=3 != 2).")
    print(f"  s = {s_sp} = 7*13, u = {u_sp}, v = {v_sp}; 22021 = 19^2 * 61 (composite).")
    print(f"  sigma(m^2) = 13 * 57 * 133 * 183 = 22021 * 819; none of sigma(q^2) divisible by 22021.")
    print(f"  T8 illustration: sigma(3^2)=13, sigma(13^2)=183=3*61 (v_3(183)=1=v_3(3)), 13^2+13+4=186 (v_3=1).")
    print("  ALL anti-spoof checks PASSED (exact integer arithmetic, 0 floats).")


if __name__ == "__main__":
    section_1_s3_s4_and_a2()
    section_2_s1_and_s2()
    section_3_abc_exponents_and_traps()
    section_4_descartes_spoof()
