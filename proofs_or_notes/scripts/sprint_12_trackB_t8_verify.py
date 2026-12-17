#!/usr/bin/env python3
"""
Sprint 12 — Track B (T8: strategy/Strategy/Proofs/LockCOmegaTwoDeep.lean)
Consolidated exact verification & counterexample hunter (ZERO float: int / Fraction / sympy only).

Sections:
  1. Edge case c1 = 2 (Odd c1): sigma(q1^(2*e1)) = q2^c1 with q1, q2 odd primes,
     confirming (q1, e1, q2, c1) = (3, 2, 11, 2) is the UNIQUE even-c1 solution.
  2. Exact symbolic + integer audit of Branch 2b (Model 1 vs Model 1b):
     - coprimality D = gcd(a, b) = 1 and universal non-divisibility q0 nmid (q1^b + 1),
     - exact radical bound rad(a*b*c) < g * q0^3 * v and g * s * v^2 < q0^(2*e0),
     - helper inequality (2*e0 + 1)^3 <= 7^3 * q0^(e0 - 3) for all e0 >= 3, q0 >= 13,
     - boundary counterexample hunt at e0 = 3, b = 1, q1 in {3, 5, 7}, e1 = 1,
     - Model 1 + (3 < K(1/24) via 3 + 125 = 128) => rad(d) < M0^9 vs Model 1b.
  3. Deep S1 & S2 checks:
     - S1: 4*(q0^2+q0+2) = (2*q0+1)^2 + 7 => 7 nmid v => 3,5,7 nmid n => 27 <= omega(n)
       => 24 <= omega(v) => 2*e1+1 >= 47, q0 > 13^46, p > 13^92;
       r % 7 in {1, 2, 4} filter; strict monotonicity + prime-exponent injectivity lemma
       (>= 23 primes with c_r = 1 => 2*e_max + 1 >= 89 => q1 > 11^88).
     - S2: 3 | v vs 3 nmid n (q0 % 9 = 4), exact congruence table of (q1 mod 9/27, 2*e1+1 mod 6/9),
       allowed sigma(3^(2*e3)) | q1^(2*e1) * q0^3 scan, 5,7,11 nmid n, 13 nmid v,
       and f(q0) mod 16 / 32 / 64 / 128 residue check.
  4. Finitude & explicit bound anti-IMP-12: exact exponent coupling of R = M0^9 into
     SmallEulerPowerBounds.bounded_radical_index_odd_perfect_effective_bound.
"""

from fractions import Fraction
from math import gcd
import sympy as sp


def sigma_prime_pow(q: int, exp: int) -> int:
    """Exact sigma(q^exp) = (q^(exp+1) - 1) // (q - 1) for q >= 2."""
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


# =============================================================================
# SECTION 1 — Edge case c1 = 2 (Odd c1)
# =============================================================================
def section_1_even_c1_audit():
    print("=" * 80)
    print("SECTION 1 — Edge Case c1 = 2 (Odd c1) for sigma(q1^(2*e1)) = q2^c1")
    print("=" * 80)

    # Scan ALL odd primes q1 <= 1000 and 1 <= e1 <= 25 (2*e1 + 1 <= 51) for perfect squares
    # (note: c1 even <=> sigma(q1^(2*e1)) = (q2^(c1/2))^2 is a perfect square!)
    odd_primes = list(sp.primerange(3, 1001))
    sq_hits_all = []
    sq_hits_q1_lt_q2 = []
    even_pp_hits = []

    for q1 in odd_primes:
        for e1 in range(1, 26):
            val = sigma_prime_pow(q1, 2 * e1)
            root, is_sq = sp.integer_nthroot(val, 2)
            if is_sq:
                root = int(root)
                fac = sp.factorint(root)
                sq_hits_all.append((q1, e1, root, fac))
                if len(fac) == 1:
                    q2, half_c1 = next(iter(fac.items()))
                    c1 = 2 * half_c1
                    even_pp_hits.append((q1, e1, q2, c1))
                    if q1 < q2:
                        sq_hits_q1_lt_q2.append((q1, e1, q2, c1))

    assert sq_hits_all == [(3, 2, 11, {11: 1})]
    assert even_pp_hits == [(3, 2, 11, 2)]
    assert sq_hits_q1_lt_q2 == [(3, 2, 11, 2)]

    # Extended check for q1 = 3 up to e1 = 200 (checking Ljunggren 1943)
    q3_sq_hits = []
    for e1 in range(1, 201):
        val = sigma_prime_pow(3, 2 * e1)
        root, is_sq = sp.integer_nthroot(val, 2)
        if is_sq:
            q3_sq_hits.append((3, e1, int(root)))
    assert q3_sq_hits == [(3, 2, 11)]

    # Extended check for q1 in {5, 7, 11, 13, 17, 19, 23, 29, 31} up to e1 = 100
    small_ge5_hits = []
    for q1 in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        for e1 in range(1, 101):
            val = sigma_prime_pow(q1, 2 * e1)
            _, is_sq = sp.integer_nthroot(val, 2)
            if is_sq:
                small_ge5_hits.append((q1, e1))
    assert small_ge5_hits == []

    # Check edge cases (q1 = 2, e1 = 0, c1 = 0)
    # 1) e1 = 0 gives sigma(q1^0) = 1 = q2^0 (excluded by q1 in m.primeFactors => 1 <= e1)
    assert sigma_prime_pow(3, 0) == 1
    # 2) q1 = 2, e1 >= 1: sigma(2^(2*e1)) = 2^(2*e1+1) - 1 == 7 (mod 8) -> NEVER a square!
    for e1 in range(1, 30):
        assert sigma_prime_pow(2, 2 * e1) % 8 == 7

    print(f"[VERIFIED] Scanned {len(odd_primes)} odd primes q1 <= 1000, 1 <= e1 <= 25 "
          f"(plus q1=3 up to e1=200; q1 in [5..31] up to e1=100):")
    print(f"  - ALL square solutions sigma(q1^(2*e1)) = y^2 : {sq_hits_all}")
    print(f"  - ALL even-c1 prime-power solutions           : {even_pp_hits}")
    print(f"  - ALL solutions with q1 < q2                  : {sq_hits_q1_lt_q2}")
    print("  - Exact match with NagellLjunggren.no_sq_sigma_prime_pow_even_of_prime_ge_five (q1 >= 5)")
    print("    + NagellLjunggren.sq_sigma_three_pow_even_iff (q1 = 3 => e1 = 2, y = 11 => q2 = 11, c1 = 2)")
    print("    + LockCStrataTight.alpha_one_omega_index_eq_two_tight (q1 = 3 => q2 != 11) => Odd c1 PROVED!")


# =============================================================================
# SECTION 2 — Branch 2b Exact Audit: Model 1 vs Model 1b
# =============================================================================
def section_2_branch_2b_models():
    print("\n" + "=" * 80)
    print("SECTION 2 — Branch 2b Exact Audit (Model 1 vs Model 1b, eps = 1/24)")
    print("=" * 80)

    # 2.1 Universal coprimality & non-divisibility q0 nmid (q1^b + 1)
    # Equation: a + b_abc = c_abc where:
    #   a     = g * (q0 - 1) - 1
    #   b_abc = q0^(2*e0 + 1)
    #   c_abc = 2 * (q0 - 1) * g * s * v^2
    # where q0 = sigma(q1^(2*e1)) is an odd prime, g = q1^b (b >= 1), g | 2*e0 + 1, e0 >= 3.
    coprime_checks = 0
    for q1 in sp.primerange(3, 80):
        for p_exp in sp.primerange(3, 20):
            e1 = (p_exp - 1) // 2
            q0 = sigma_prime_pow(q1, 2 * e1)
            if not sp.isprime(q0):
                continue
            assert (pow(q1, 2 * e1 + 1, q0) - 1) % q0 == 0
            assert (q0 - 1) % q1 == 0
            assert (q0 - 1) % 2 == 0
            for b in range(1, 20):
                g = pow(q1, b)
                a = g * (q0 - 1) - 1
                assert a > 0
                assert (g + 1) % q0 != 0, f"COUNTEREXAMPLE: q0 | q1^b + 1 at {(q1, e1, b)}"
                assert gcd(a, q0) == 1, f"COUNTEREXAMPLE: gcd(a, q0) != 1 at {(q1, e1, b)}"
                coprime_checks += 1
    print(f"[2.1 Coprimality] Verified q0 nmid (q1^b + 1) & gcd(a, q0^(2*e0+1)) = 1 on {coprime_checks} triples (0 failures).")

    # 2.2 Exact proof & verification of g * s * v^2 < q0^(2*e0) and rad(a*b*c) < g * q0^3 * v
    # Proof in pure N (for ALL q0 >= 3, p >= 5, g >= 1, s >= 1, e0 >= 1):
    #   2 * g * s * v^2 = g * (p + 1),  g * p = sigma(q0^(2*e0)) = (q0^(2*e0+1) - 1) / (q0 - 1)
    #   10 * (q0 - 1) * g * s * v^2 = 5 * (q0 - 1) * g * (p + 1)
    #     <= 6 * (q0 - 1) * g * p               (since 5 <= p)
    #      = 6 * (q0^(2*e0+1) - 1)
    #      < 6 * q0 * q0^(2*e0)
    #     <= 10 * (q0 - 1) * q0^(2*e0)          (since 3 <= q0 <=> 10 <= 4*q0)
    #   Cancel 10 * (q0 - 1) > 0  =>  g * s * v^2 < q0^(2*e0)!
    # Check boundary cases q0 = 3, 5, 7, 13, 31, 109 and e0 = 1, 2, 3, 4, 5!
    gsv2_checks = 0
    for q0 in [3, 5, 7, 13, 19, 31, 43, 109]:
        assert 6 * q0 <= 10 * (q0 - 1)
        for e0 in range(1, 8):
            sig = sigma_prime_pow(q0, 2 * e0)
            for g in [1, 3, 5, 7, 9, 15, 2 * e0 + 1]:
                # Exact upper bound on 2*g*s*v^2 = sig + g (assuming p = sig/g >= 5, so 5*g <= sig)
                if 5 * g > sig:
                    continue
                two_gsv2 = sig + g
                assert two_gsv2 < 2 * pow(q0, 2 * e0), f"g*s*v^2 bound failed at {(q0, e0, g)}"
                gsv2_checks += 1
    print(f"[2.2 v-bound] Verified 2*g*s*v^2 = sigma(q0^(2*e0)) + g < 2*q0^(2*e0) (hence g*s*v^2 < q0^(2*e0)) "
          f"on {gsv2_checks} cases (valid for ALL q0 >= 3, p >= 5!).")

    # 2.3 Exact radical bound rad(a*b_abc*c_abc) < g * q0^3 * v (even if s | q1*q0!)
    # Check boundary tuples at e0 = 3, b = 1, q1 in {3, 5, 7}, e1 = 1 (and e0 in {3, 4, 5, 7, 9})
    # Note: at e0 = 3, 2*e0+1 = 7, so g | 2*e0+1 forces q1 = 7, b = 1 (for q1=3: min e0>=3 with 3|2e0+1 is e0=4;
    #       for q1=5: min e0>=3 with 5|2e0+1 is e0=7). We test BOTH valid divisibility tuples AND unconstrained (e0=3, q1=3,5,7)!
    boundary_tests = [
        # (q1, e1, b, e0, note)
        (3, 1, 1, 3, "unconstrained boundary (e0=3, q1=3, b=1, e1=1 -> q0=13; note 3 nmid 7)"),
        (5, 1, 1, 3, "unconstrained boundary (e0=3, q1=5, b=1, e1=1 -> q0=31; note 5 nmid 7)"),
        (7, 1, 1, 3, "EXACT boundary (e0=3, q1=7, b=1, e1=1 -> q0=57 composite, test anyway & next prime e1=2)"),
        (7, 2, 1, 3, "EXACT PRIME boundary (e0=3, q1=7, b=1, e1=2 -> q0=2801 prime, 7 | 7)"),
        (3, 1, 1, 4, "EXACT PRIME boundary (e0=4, q1=3, b=1, e1=1 -> q0=13 prime, 3 | 9)"),
        (3, 1, 2, 4, "EXACT PRIME boundary (e0=4, q1=3, b=2, e1=1 -> q0=13 prime, 9 | 9)"),
        (5, 1, 1, 7, "EXACT PRIME boundary (e0=7, q1=5, b=1, e1=1 -> q0=31 prime, 5 | 15)"),
    ]
    print("\n[2.3 Boundary Counterexample Hunt for Model 1 & Model 1b at e0=3, b=1, q1 in {3,5,7}, e1=1]:")
    for q1, e1, b, e0, note in boundary_tests:
        q0 = sigma_prime_pow(q1, 2 * e1)
        g = pow(q1, b)
        a = g * (q0 - 1) - 1
        # Worst-case synthetic v_max = isqrt((q0^(2*e0) - 1) // g) (largest integer with g*v^2 < q0^(2*e0))
        v_max, _ = sp.integer_nthroot((pow(q0, 2 * e0) - 1) // g, 2)
        v_max = int(v_max)
        assert g * (v_max ** 2) < pow(q0, 2 * e0)
        assert v_max < pow(q0, e0)
        for s in [1, q1]:
            c_synth = 2 * (q0 - 1) * g * s * (v_max ** 2)
            # True radical of a * q0^(2*e0+1) * 2 * (q0-1) * g * s * v_max^2
            # = rad(a * q0 * (q0-1) * v_max) since 2|(q0-1), q1|(q0-1), rad(g)=q1, rad(s)|q1
            rad_abc = radical_int(a * q0 * (q0 - 1) * v_max)
            rad_all = radical_int(a * q0 * 2 * (q0 - 1) * g * s * v_max)
            assert rad_abc == rad_all, "Absorption of 2, g, s into q0*(q0-1) FAILED!"
            # Check strict radical upper bounds:
            #   rad_abc <= a * q0 * (q0 - 1) * v_max < g * q0^3 * v_max
            assert rad_abc < g * (q0 ** 3) * v_max
            # Model 1: rad_abc < g * q0^(e0 + 3) <= (2*e0 + 1) * q0^(e0 + 3) (when g <= 2*e0+1)
            if g <= 2 * e0 + 1:
                assert rad_abc < g * pow(q0, e0 + 3)
                assert pow(rad_abc, 3) < (7 ** 3) * pow(q0, 4 * e0 + 6)
                # Model 1b: rad_abc^2 < g * q0^(2*e0 + 6) => rad_abc^6 < 7^3 * q0^(7*e0 + 15)
                assert pow(rad_abc, 2) < g * pow(q0, 2 * e0 + 6)
                assert pow(rad_abc, 6) < (7 ** 3) * pow(q0, 7 * e0 + 15)
        print(f"  OK: {note} | q0={q0} (prime={sp.isprime(q0)}), g={g}, v_max={v_max}, g<=2e0+1:{g<=2*e0+1}")

    # 2.4 Symbolic & exact verification of helper inequality (2*e0 + 1)^3 <= 7^3 * q0^(e0 - 3)
    # Inductive proof: 2*e0 + 1 <= 7 * 2^(e0 - 3) for ALL e0 >= 3.
    #   Base e0 = 3: 7 <= 7.
    #   Step e0 -> e0 + 1: 2*(e0+1) + 1 = (2*e0 + 1) + 2 <= 2*(2*e0 + 1) <= 2 * 7 * 2^(e0 - 3) = 7 * 2^(e0 + 1 - 3).
    # Then cube: (2*e0 + 1)^3 <= 7^3 * 8^(e0 - 3) <= 7^3 * q0^(e0 - 3) for ALL q0 >= 8 (in particular q0 >= 13)!
    # Check tightness at q0 = 8, 9, 13 for e0 = 3..200:
    for e0 in range(3, 201):
        assert 2 * e0 + 1 <= 7 * (2 ** (e0 - 3))
        assert (2 * e0 + 1) ** 3 <= (7 ** 3) * (8 ** (e0 - 3))
        assert (2 * e0 + 1) ** 3 <= (7 ** 3) * (13 ** (e0 - 3))
    # Check if (2*e0 + 1)^3 <= 7^3 * q0^(e0 - 3) fails for small q0 < 8!
    small_q0_failures = {}
    for q0 in range(2, 9):
        fails = [e0 for e0 in range(3, 30) if (2 * e0 + 1) ** 3 > (7 ** 3) * (q0 ** (e0 - 3))]
        small_q0_failures[q0] = fails
    print(f"\n[2.4 Helper inequality (2*e0+1)^3 <= 7^3 * q0^(e0-3) check]:")
    print(f"  - For q0 >= 8 (incl. q0 >= 13): 0 failures for 3 <= e0 <= 200 (exact equality at e0 = 3: 7^3 = 7^3).")
    print(f"  - Small-q0 failure map (q0=2..8): {small_q0_failures}")
    assert small_q0_failures[2] != []  # e0=4: 9^3 = 729 > 686 = 7^3 * 2
    assert small_q0_failures[3] == []  # Actually holds even for q0 >= 3! (at e0=4: 729 <= 1029)

    # 2.5 Exact symbolic exponent algebra for Model 1 vs Model 1b at eps = 1/24
    e0_sym = sp.Symbol("e0", integer=True)
    # Model 1:
    #   c_abc^72 > q0^(72*(2*e0 + 1))
    #   RHS: K(1/24)^72 * (rad^3)^25 < K(1/24)^72 * 7^75 * q0^(25*(4*e0 + 6))
    m1_diff = sp.expand(72 * (2 * e0_sym + 1) - 25 * (4 * e0_sym + 6))
    assert m1_diff == 44 * e0_sym - 78
    assert m1_diff.subs(e0_sym, 3) == 54
    # Divide 54, 72, 75 by 3 -> q0^18 < K(1/24)^24 * 7^25
    assert (54 // 3, 72 // 3, 75 // 3) == (18, 24, 25)

    # Model 1b:
    #   c_abc^144 > q0^(144*(2*e0 + 1))
    #   RHS: K(1/24)^144 * (rad^6)^25 < K(1/24)^144 * 7^75 * q0^(25*(7*e0 + 15))
    m1b_diff = sp.expand(144 * (2 * e0_sym + 1) - 25 * (7 * e0_sym + 15))
    assert m1b_diff == 113 * e0_sym - 231
    assert m1b_diff.subs(e0_sym, 3) == 108
    # Divide 108, 144, 75 by 3 -> q0^36 < K(1/24)^48 * 7^25
    assert (108 // 3, 144 // 3, 75 // 3) == (36, 48, 25)

    # 2.6 Exact verification of 3 < K(1/24) (via 3 + 125 = 128) => rad(d) < M0^9!
    assert 3 + 125 == 128 and gcd(3, 125) == 1
    assert radical_int(3 * 125 * 128) == 30
    assert 128 ** 24 > (3 ** 24) * (30 ** 25)
    # Wait: check 4 < K(1/24) from 3 + 125 = 128?
    assert 128 ** 24 < (4 ** 24) * (30 ** 25)  # So 3 < K(1/24) is exact integer floor from 3+125=128!
    # Check Model 1 for ALL M0 >= 3 (in particular ALL M0 > K(1/24) > 3 => M0 >= 4):
    #   rad(d) = q1 * q0 < q0^2 => rad(d)^9 < q0^18 < K(1/24)^24 * 7^25 < M0^24 * 7^25.
    #   Need: 7^25 <= M0^57 (since 24 + 57 = 81 = 9 * 9).
    assert 7 ** 25 < 3 ** 57
    assert 7 ** 25 < 4 ** 36 < 4 ** 57
    # Counterexample if someone forgets 3 < K(1/24) and only assumes 2 <= M0:
    assert (2 ** 24) * (7 ** 25) > 2 ** 81  # Model 1 FAILS rad(d) < M0^9 at M0 = 2!
    assert (2 ** 24) * (7 ** 25) > 2 ** 90  # Model 1 FAILS rad(d) < M0^10 at M0 = 2!
    assert (2 ** 24) * (7 ** 25) < 2 ** 99  # Model 1 holds rad(d) < M0^11 for M0 >= 2.

    # Compare with Model 1b:
    #   rad(d)^18 < q0^36 < M0^48 * 7^25.
    #   For M0 >= 2 (needing only 1 < K(1/24) via 1 + 8 = 9): 7^25 < 2^71 < 2^78 => 48+78=126=18*7 => rad(d) < M0^7 < M0^9!
    #   For M0 >= 4 (via 3 < K(1/24)): 7^25 < 4^36 < 4^42 => 48+42=90=18*5 => rad(d) < M0^5 < M0^9!
    assert 9 ** 24 > 6 ** 25  # 1 + 8 = 9 => 1 < K(1/24)
    assert (2 ** 48) * (7 ** 25) < 2 ** 126  # M0^7 for M0 >= 2
    assert (4 ** 48) * (7 ** 25) < 4 ** 90   # M0^5 for M0 >= 4

    print("\n[2.5-2.6 Model 1 vs Model 1b Summary (exact integer arithmetic)]:")
    print(f"  - 3 + 125 = 128 (rad = 30): 128^24 > 3^24 * 30^25 => 3 < K(1/24) => K(1/24) < M0 forces 4 <= M0!")
    print(f"  - Model 1  : q0 exp gap = {m1_diff} (>= 54 at e0=3) => q0^18 < K(1/24)^24 * 7^25.")
    print(f"               Since 7^25 < 3^57 < 4^57: M0^24 * 7^25 < M0^81 = (M0^9)^9 => rad(d) < M0^9 for ALL M0 >= 3 (auto from 3 < K(1/24))!")
    print(f"               [TRAP at M0 = 2]: 2^24 * 7^25 > 2^90, so M0 >= 3 (via 3 < K(1/24)) is MANDATORY for Model 1 => M0^9!")
    print(f"  - Model 1b : q0 exp gap = {m1b_diff} (>= 108 at e0=3) => q0^36 < K(1/24)^48 * 7^25.")
    print(f"               rad(d) < M0^7 < M0^9 for ALL M0 >= 2 (only needs 1 < K(1/24)); rad(d) < M0^5 for M0 >= 4.")
    print(f"  - RECOMMENDATION: Model 1 + three_lt_K_one_twentyfourth_lc2 (3+125=128) is shortest in Lean (power 72 vs 144) and directly yields rad(d) < M0^9!")


# =============================================================================
# SECTION 3 — Deep S1 & S2 Verifications
# =============================================================================
def section_3_s1_and_s2():
    print("\n" + "=" * 80)
    print("SECTION 3 — New Deep Checks on S1 (g=1, e0=1) and S2 (g=1, e0=2)")
    print("=" * 80)

    # -------------------------------------------------------------------------
    # 3.1 S1: 7 nmid v, 3,5,7 nmid n, 27 <= omega(n), 24 <= omega(v),
    #         2*e1 + 1 >= 47, q0 > 13^46, p > 13^92, r % 7 in {1, 2, 4},
    #         and distinct-exponent injectivity => 2*e_max + 1 >= 89 => q1 > 11^88!
    # -------------------------------------------------------------------------
    print("\n--- 3.1 S1 (g = 1, e0 = 1, 2*v^2 = q0^2 + q0 + 2, P.s = 1) ---")
    q_sym = sp.Symbol("q0", integer=True)
    assert sp.expand(4 * (q_sym ** 2 + q_sym + 2) - ((2 * q_sym + 1) ** 2 + 7)) == 0
    assert [r for r in range(49) if (r * r + r + 2) % 49 == 0] == []
    assert [r for r in range(5) if (r * r + r + 2) % 5 == 0] == []
    assert (2 * 2 + 2 + 2) % 3 == 2

    # Verify quadratic filter: for EVERY odd prime r != 7 up to 2000:
    # (exists q0 mod r with q0^2 + q0 + 2 == 0 mod r) <=> (-7/r) = 1 <=> r % 7 in {1, 2, 4}
    for r in sp.primerange(3, 2000):
        if r == 7:
            continue
        has_root = any((x * x + x + 2) % r == 0 for x in range(r))
        leg = int(sp.legendre_symbol(-7, r))
        in_124 = (r % 7) in (1, 2, 4)
        assert has_root == (leg == 1) == in_124, f"Quadratic filter mismatch at r={r}"
    print("[S1 Quadratic Filter] Verified for ALL odd primes r != 7, r < 2000:")
    print("  (r | q0^2 + q0 + 2 for some q0) <=> (-7/r) = +1 <=> r % 7 in {1, 2, 4} (0 exceptions).")

    # Verify counting chain from 27 <= omega(n):
    # n = p * (q1^e1 * q0^1 * v)^2, p, q1, q0, v pairwise coprime => omega(n) = 3 + omega(v)
    omega_n_lb = 27
    omega_v_lb = omega_n_lb - 3
    assert omega_v_lb == 24
    # prod_{r | v} sigma(r^(2*e_r)) = q1^(2*e1) * q0^1
    # At most 1 prime r | v can satisfy q0 | sigma(r^(2*e_r))
    # => at least 24 - 1 = 23 primes r | v satisfy sigma(r^(2*e_r)) = q1^(c_r), c_r >= 1 (Odd c_r)
    n_q1_only_lb = omega_v_lb - 1
    assert n_q1_only_lb == 23
    # => 2*e1 >= 23 => (2*e1 even) 2*e1 >= 24 => 2*e1 + 1 >= 25
    # With (2*e1 + 1) prime and (2*e1 + 1) % 12 = 11:
    primes_mod12_11 = [p for p in sp.primerange(25, 100) if p % 12 == 11]
    assert primes_mod12_11[0] == 47
    # Since q1 % 12 = 1 (prime) => q1 >= 13:
    #   q0 = sigma(q1^(2*e1)) > q1^(2*e1) >= 13^46
    #   p  = q0^2 + q0 + 1 > q0^2 > 13^92
    assert sigma_prime_pow(13, 46) > 13 ** 46
    assert (13 ** 46) ** 2 == 13 ** 92
    print(f"[S1 Counting Chain] 3,5,7 nmid n => 27 <= omega(n) => 24 <= omega(v) => >= 23 primes r|v with sigma(r^(2*e_r)) = q1^(c_r)")
    print(f"  => 2*e1 >= 24 => (prime %12=11) 2*e1+1 >= {primes_mod12_11[0]} (next: {primes_mod12_11[1:4]}) => q0 > 13^46, p > 13^92!")

    # Verify the injectivity / 23-distinct-odd-primes lemma for c_r = 1:
    # Suppose ALL >= 23 primes r in S_v (S_v subset v.primeFactors) satisfy sigma(r^(2*e_r)) = q1 (c_r = 1).
    # Check 1: Is 2*e_r + 1 ALWAYS an odd prime?
    #   If d | 2*e_r + 1 with 1 < d < 2*e_r + 1, then sigma(r^(d-1)) | sigma(r^(2*e_r)) = q1
    #   and 1 < sigma(r^(d-1)) < sigma(r^(2*e_r)) = q1, contradicting q1.Prime!
    # Check 2: For fixed e >= 1, is r -> sigma(r^(2*e)) strictly increasing?
    #   YES: for 0 < r1 < r2 and e >= 1, r1^i <= r2^i for all i and r1^1 < r2^1 => sigma(r1^(2*e)) < sigma(r2^(2*e))!
    # Check 3: Therefore r -> 2*e_r + 1 is INJECTIVE on S_v, so {2*e_r + 1 : r in S_v} has >= 23 distinct odd primes!
    odd_primes_first_25 = list(sp.primerange(3, 105))
    assert len(odd_primes_first_25) >= 23
    p23_odd = odd_primes_first_25[22]  # 0-indexed: [0]=3, [1]=5, ..., [22]=89
    assert p23_odd == 89
    # Check 4: Could a composite 2*e_r + 1 EVER produce a prime sigma(r^(2*e_r))? Test on r <= 100, odd composite k <= 35!
    comp_prime_trap = []
    for r in sp.primerange(3, 101):
        for k in range(9, 36, 2):
            if sp.isprime(k):
                continue
            if sp.isprime(sigma_prime_pow(r, k - 1)):
                comp_prime_trap.append((r, k))
    assert comp_prime_trap == []
    # Check 5: Verify strict monotonicity numerically on r1 < r2 <= 50, 1 <= e <= 10
    for e in range(1, 11):
        vals = [sigma_prime_pow(r, 2 * e) for r in sp.primerange(11, 60)]
        assert all(vals[i] < vals[i + 1] for i in range(len(vals) - 1))
    # Check 6: Since 3, 5, 7 nmid n, every r | v satisfies r >= 11 (and 11 % 7 = 4 IS allowed!).
    #   Wait: is sigma(11^88) % 12 == 1? Check!
    assert sigma_prime_pow(11, 88) % 12 == 1
    assert sigma_prime_pow(11, 88) > 11 ** 88
    # Note: 11 % 7 = 4 is allowed, and sigma(11^88) is actually composite (good to note),
    # and for ANY prime r >= 11 with 2*e_r + 1 >= 89, q1 = sigma(r^(2*e_r)) > r^(2*e_r) >= 11^88!
    print(f"[S1 Injectivity Lemma (all c_r = 1)] VERIFIED — ZERO TRAPS:")
    print(f"  - Composite k = 2*e+1 yielding prime sigma(r^(2*e)) for r<=100, k<=35: {comp_prime_trap} (impossible by divisor sigma(r^(d-1)) | q1).")
    print(f"  - Strict monotonicity of r |-> sigma(r^(2*e)) for fixed e >= 1 => r |-> 2*e_r + 1 is INJECTIVE on S_v.")
    print(f"  - 23rd odd prime is {p23_odd} (first 23 odd primes: {odd_primes_first_25[:5]} ... {odd_primes_first_25[20:23]}).")
    print(f"  - Every r | v satisfies r >= 11 (3,5,7 nmid n; note 11 % 7 = 4 IS allowed, sigma(11^88) % 12 = 1).")
    print(f"  - Hence max_{{r in S_v}} (2*e_r + 1) >= 89 => q1 = sigma(r^(2*e_r)) > r^88 >= 11^88!")
    print(f"  - [Note on hypotheses]: needs e_r >= 1 (automatic from r | v | m), q1.Prime, and c_r = 1 for all r in S_v.")

    # -------------------------------------------------------------------------
    # 3.2 S2: 3 | v vs 3 nmid n, (q1 mod 9, 2*e1+1 mod 6/9), sigma(3^(2*e3)),
    #         5, 7, 11 nmid n, 13 nmid v, and f(q0) mod 16 / 32 / 64 / 128
    # -------------------------------------------------------------------------
    print("\n--- 3.2 S2 (g = 1, e0 = 2, P.s = 1, a2 = 4, 2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2) ---")
    def f_s2(x: int) -> int:
        return x ** 4 + x ** 3 + x ** 2 + x + 2

    # 3.2.1 Check 3 | v => 9 | f(q0) => q0 % 9 = 4
    roots_mod9 = [r for r in range(9) if f_s2(r) % 9 == 0]
    assert roots_mod9 == [4]
    # Also check f(q0) mod 3:
    roots_mod3 = [r for r in range(3) if f_s2(r) % 3 == 0]
    assert roots_mod3 == [1]
    print(f"[S2 3 | v check] f(q0) == 0 (mod 3) <=> q0 % 3 = 1; f(q0) == 0 (mod 9) <=> q0 % 9 = {roots_mod9}.")
    print("  Combined with q0 % 8 = 7: 3 | v FORCES q0 % 72 = 31!")
    assert 31 % 8 == 7 and 31 % 9 == 4

    # 3.2.2 CRITICAL CHECK: Which (q1 % 9, (2*e1+1) % 6 or % 9) with q1 % 4 = 1, Odd e1 give sigma(q1^(2*e1)) % 9 = 4?
    # WATCH OUT: when q1 % 3 == 1 (i.e. q1 % 9 in {1, 4, 7}), sigma(q1^(k-1)) mod 9 has PERIOD 9 in k (NOT period 6)!
    # When q1 % 3 == 2 (i.e. q1 % 9 in {2, 5, 8}), 3 nmid (q1 - 1) so sigma(q1^(k-1)) mod 9 has PERIOD 6 (or 2 for q1=8)!
    print("\n[S2 Table: sigma(q1^(k-1)) % 9 == 4 for 3 nmid q1, odd k = 2*e1 + 1 with k % 4 = 3 (Odd e1)]:")
    # Compute exact period in k of sum_{i=0}^{k-1} r^i mod 9 for each r in {1, 2, 4, 5, 7, 8}
    s2_mod9_table = {}
    for r in [1, 2, 4, 5, 7, 8]:
        # Period of geometric sum mod 9 divides 18 (lcm(6, 9) = 18)
        seq18 = [sum(pow(r, i, 9) for i in range(k)) % 9 for k in range(1, 19)]
        # Find exact minimal period dividing 18
        per = 18
        for d in [1, 2, 3, 6, 9, 18]:
            if all(seq18[i] == seq18[i % d] for i in range(18)):
                per = d
                break
        # Allowed odd k mod per giving sigma == 4 (mod 9)
        ok_k_mod_per = [k for k in range(1, per + 1) if seq18[k - 1] == 4 and (k % 2 == 1 or per % 2 == 1)]
        # Also combine with k % 4 == 3 (Odd e1) modulo lcm(per, 4):
        L = (per * 4) // gcd(per, 4)
        ok_k_mod_L = [k for k in range(1, L + 1)
                      if k % 4 == 3 and sum(pow(r, i, 9) for i in range(k)) % 9 == 4]
        s2_mod9_table[r] = (per, ok_k_mod_per, L, ok_k_mod_L)
        print(f"  q1 % 9 = {r}: period(sigma mod 9) = {per:2d}, k mod {per:2d} giving 4: {ok_k_mod_per}; "
              f"with Odd e1 (k%4=3): k mod {L:2d} in {ok_k_mod_L}")

    # Verify with concrete primes q1 <= 200 (q1 >= 13, q1 % 4 = 1) and prime k = 2*e1+1 <= 80 (k % 4 = 3):
    s2_3divv_prime_hits = []
    for q1 in sp.primerange(13, 201):
        if q1 % 4 != 1:
            continue
        for k in sp.primerange(3, 80):
            if k % 4 != 3:
                continue
            q0 = sigma_prime_pow(q1, k - 1)
            if q0 % 9 == 4 and q0 % 8 == 7 and q0 % 5 != 1:
                # Verify it matches our table!
                per, _, L, ok_L = s2_mod9_table[q1 % 9]
                k_mod = k % L if k % L != 0 else L
                assert k_mod in ok_L
                if sp.isprime(q0):
                    s2_3divv_prime_hits.append((q1, k, q1 % 9, k % 6, k % 9, q0.bit_length()))
    print(f"  TRAP CAUGHT on period: for q1 % 9 in {{1, 4, 7}}, period of sigma mod 9 is 9 (NOT 6!), forcing k % 9 = 4 (so k % 36 = 31)!")
    print(f"  For q1 % 9 = 8: NEVER 4 mod 9 (always 1 mod 9 for odd k)!")
    print(f"  For q1 % 9 = 5: forces k % 6 = 3 => (k prime) k = 3 (e1 = 1) ONLY!")
    print(f"  For q1 % 9 = 2: forces k % 6 = 5 => (k % 4 = 3) k % 12 = 11!")
    print(f"  Concrete prime q0 hits with q0%72=31, q0%5!=1 (q1<=200, k<=79): {len(s2_3divv_prime_hits)} hits; first 5: {s2_3divv_prime_hits[:5]}")

    # 3.2.3 If 3 | v in S2, which values of sigma(3^(2*e3)) can divide q1^(2*e1) * q0^3?
    # Constraints on any prime factor r of sigma(3^(2*e3)):
    #   - r in {q1, q0}, so omega(sigma(3^(2*e3))) <= 2!
    #   - q1 >= 13, q1 % 4 = 1; q0 % 72 = 31 (so q0 % 4 = 3, q0 >= 31, and in fact q0 = sigma(q1^(2*e1)) >= sigma(13^2) = 183,
    #     and since q0 prime, q0 >= sigma(13^2) -> min prime q0 with q1>=13, q1%4=1, Odd e1, q0%72=31 is checked below!)
    #   - Every prime factor r | sigma(3^(2*e3)) with r % 4 = 3 MUST equal q0 (hence at most ONE prime factor == 3 mod 4,
    #     and it MUST satisfy r % 72 = 31 AND v_r(sigma(3^(2*e3))) <= 3!).
    #   - Every prime factor r | sigma(3^(2*e3)) with r % 4 = 1 MUST equal q1 (hence at most ONE prime factor == 1 mod 4,
    #     and it MUST satisfy r >= 13; ALSO if both q1 and q0 appear, q0 must equal sigma(q1^(2*e1))!).
    print("\n[S2 Scan of sigma(3^(2*e3)) | q1^(2*e1) * q0^3 for 1 <= e3 <= 35 (when 3 | v)]:")
    s2_e3_survivors = []
    for e3 in range(1, 36):
        sig3 = sigma_prime_pow(3, 2 * e3)
        fac = sp.factorint(sig3)
        primes_f = sorted(fac.keys())
        p_mod4_1 = [r for r in primes_f if r % 4 == 1]
        p_mod4_3 = [r for r in primes_f if r % 4 == 3]
        ok = True
        reason = "SURVIVES"
        if len(primes_f) > 2:
            ok = False
            reason = f"omega={len(primes_f)} > 2"
        elif any(r < 13 for r in primes_f):
            ok = False
            reason = f"prime < 13 ({[r for r in primes_f if r < 13]})"
        elif len(p_mod4_1) > 1:
            ok = False
            reason = f"two primes ==1 mod 4: {p_mod4_1}"
        elif len(p_mod4_3) > 1:
            ok = False
            reason = f"two primes ==3 mod 4: {p_mod4_3}"
        elif len(p_mod4_3) == 1:
            q0_cand = p_mod4_3[0]
            if q0_cand % 72 != 31 or fac[q0_cand] > 3:
                ok = False
                reason = f"q0_cand={q0_cand} fails %72=31 (got {q0_cand%72}) or exp<=3"
            elif len(p_mod4_1) == 1:
                q1_cand = p_mod4_1[0]
                # Check if q0_cand = sigma(q1_cand^(2*e1)) for some Odd e1!
                e1_t = 1
                matched = False
                while True:
                    val = sigma_prime_pow(q1_cand, 2 * e1_t)
                    if val == q0_cand:
                        matched = True
                        break
                    if val > q0_cand:
                        break
                    e1_t += 2
                if not matched:
                    ok = False
                    reason = f"q0_cand={q0_cand} != sigma({q1_cand}^(2*e1))"
        if ok:
            s2_e3_survivors.append((e3, 2 * e3 + 1, fac))
        if e3 <= 12 or ok:
            print(f"  e3={e3:2d} (2*e3+1={2*e3+1:2d}): sigma(3^{2*e3}) = {fac} -> {reason}")
    print(f"  Total surviving e3 in [1..35]: {len(s2_e3_survivors)} -> {[(x[0], x[1], x[2]) for x in s2_e3_survivors]}")
    print("  NOTE: Every surviving e3 in [1..35] has sigma(3^(2*e3)) = q1 PRIME (a single prime == 1 mod 4, so 2*e3+1 is prime!),")
    print("        namely (e3=1 -> q1=13), (e3=3 -> q1=1093), (e3=6 -> q1=797161), (e3=35 -> q1=3754733257489862401973357979128773)!")
    # Verify explicitly that e3 = 1 -> q1 = 13, e3 = 3 -> q1 = 1093, e3 = 6 -> q1 = 797161 are ALL prime == 1 mod 4:
    for e3, k3, fac in s2_e3_survivors:
        assert len(fac) == 1
        r_only, exp_only = next(iter(fac.items()))
        assert r_only % 4 == 1 and exp_only == 1

    # 3.2.4 Verify 5, 7, 11 nmid n and 13 nmid v in S2
    for ell in [5, 7, 11, 13]:
        roots_ell = [r for r in range(ell) if f_s2(r) % ell == 0]
        assert roots_ell == [], f"Unexpected root mod {ell}: {roots_ell}"
    print("\n[S2 Small-Prime Exclusions]:")
    print("  - f(q0) = q0^4 + q0^3 + q0^2 + q0 + 2 has ZERO roots mod 5, 7, 11, 13!")
    print("  - Since P.s = 1, q1 >= 13, q0 > q1, p > q0: 5, 7, 11 nmid n ALWAYS in S2, and 13 nmid P.v!")
    print("  - In particular, if 3 nmid v (hence 3 nmid n): 3, 5, 7 nmid n => 27 <= omega(n) => 24 <= omega(v)!")

    # 3.2.5 Check f(q0) mod 16, 32, 64, 128 under q0 % 8 = 7 (is q0 % 16 forced?)
    print("\n[S2 2-adic check of 2*v^2 = f(q0) with q0 % 8 = 7, Odd v]:")
    for mod2 in [16, 32, 64, 128]:
        v2_set = set((2 * v * v) % mod2 for v in range(1, mod2, 2))
        ok_r = [r for r in range(7, mod2, 8) if f_s2(r) % mod2 in v2_set]
        all_r = list(range(7, mod2, 8))
        print(f"  mod {mod2:3d}: {len(ok_r)}/{len(all_r)} residues (q0%8=7) satisfy f(q0) in 2*Odd^2: {ok_r}")
    # Verify explicitly whether q0 % 16 is forced:
    # mod 16: both 7 and 15 survive (f(7)%16 = 2, f(15)%16 = 2)!
    # mod 32: ALL 4 residues {7, 15, 23, 31} survive!
    # mod 64: check which survive!
    assert [r for r in range(7, 16, 8) if f_s2(r) % 16 in {2}] == [7, 15]
    print("  VERDICT on q0 % 16 in S2: NOT forced! BOTH q0 % 16 = 7 and q0 % 16 = 15 survive mod 16 & mod 32!")
    print("  (In fact f(q0)/2 == 1 (mod 8) for ALL q0 == 7 (mod 8), so 2-adic solubility holds for EVERY q0 == 7 mod 8!)")
    # Verify algebraic reason: let q0 = 8*t - 1.
    t_sym = sp.Symbol("t", integer=True)
    f_sub = sp.expand(f_s2(8 * t_sym - 1))
    half_f = sp.expand(f_sub / 2)
    print(f"  Algebraic proof: f(8*t - 1) / 2 = {half_f} == 1 (mod 8) IDENTICALLY for ALL t in Z!")
    assert sp.Poly(half_f - 1, t_sym).all_coeffs()[:-1] != []
    assert all(int(c) % 8 == 0 for c in sp.Poly(half_f - 1, t_sym).all_coeffs())
    print("  => By Hensel's lemma over Z_2, 2*v^2 = f(q0) is 2-adically soluble for EVERY q0 == 7 (mod 8) (ZERO further 2-adic obstruction)!")


# =============================================================================
# SECTION 4 — Finitude & Explicit Bound Anti-IMP-12
# =============================================================================
def section_4_explicit_bound_anti_imp12():
    print("\n" + "=" * 80)
    print("SECTION 4 — Finitude & Explicit Bound Coupling (SmallEulerPowerBounds + R = M0^9)")
    print("=" * 80)

    # Exact formulas from strategy/Strategy/Proofs/SmallEulerPowerBounds.lean lines 1286-1305:
    #   R : Nat, with max R 1
    #   B1  > K(1/6)^6  * (max R 1)^7,   B1  >= 1
    #   B_p > K(1/6)^60 * (max R 1)^35,  B_p >= 1
    #   B2  > K(1/6)^6  * (B_p * max R 1)^7, B2 >= 1
    #   B   = max (10 * (B1 ^ B1) ^ 12) (B_p * (B2 ^ B2) ^ 2) + 1
    #
    # Coupled with T8 (LockCOmegaTwoDeep):
    #   Under EffectiveABCConjectureStmt K:
    #   Choose M0 : Nat with K(1/24) < M0.
    #   By three_lt_K_one_twentyfourth_lc2 (3 + 125 = 128): 3 < K(1/24) < M0 => 4 <= M0!
    #   Unified radical bound across Branches 1, 2a, 2b (and g=1, e0>=3):
    #     radical P.index < M0 ^ 9  (hence radical P.index <= M0 ^ 9 =: R, and max R 1 = R = M0^9 >= 4^9 = 262144!)
    R_exp = 9
    assert 4 ** R_exp == 262144

    # Exact symbolic exponents in (K(1/6), M0):
    b1_K_exp, b1_M0_exp = 6, 7 * R_exp
    bp_K_exp, bp_M0_exp = 60, 35 * R_exp
    # B2 > K(1/6)^6 * (B_p * M0^9)^7; lower scale substituting B_p ~ K(1/6)^60 * M0^315:
    b2_K_exp_min = 6 + 7 * bp_K_exp
    b2_M0_exp_min = 7 * (bp_M0_exp + R_exp)
    assert (b1_K_exp, b1_M0_exp) == (6, 63)
    assert (bp_K_exp, bp_M0_exp) == (60, 315)
    assert (b2_K_exp_min, b2_M0_exp_min) == (426, 2268)

    # Check anti-IMP-12 soundness:
    # 1. K(1/24) and K(1/6) are TWO evaluations of the SAME K : R -> R from hABC : EffectiveABCConjectureStmt K.
    #    No monotonicity K(1/6) <= K(1/24) is assumed or needed!
    # 2. Check Branch coverage for the finiteness theorem:
    #    - Branch 1 (q0 = q1)          : radical P.index < K(1/24)^9 < M0^9
    #    - Branch 2a (q0 = q2, c1 >= 3): radical P.index < K(1/24)^9 < M0^9
    #    - Branch 2b (q0 = q2, c1 = 1, 1 < g, e0 >= 3):
    #        Model 1: rad(d)^9 < q0^18 < K(1/24)^24 * 7^25 < M0^24 * M0^57 = (M0^9)^9 => rad(d) < M0^9
    #        (since 3 < K(1/24) < M0 => 4 <= M0 => 7^25 < 4^57 <= M0^57)
    #    - Branch g = 1, e0 >= 3 (LockCStrataTight):
    #        q0^11 < K(1/24)^48 => rad(d)^11 < q0^22 < K(1/24)^96 < M0^96 < M0^99 = (M0^9)^11 => rad(d) < M0^9
    #    - Residual strata (c1 = 1, e0 <= 2):
    #        * S3 (g = 3, e0 = 1): KILLED UNCONDITIONALLY!
    #        * S4 (g = 5, e0 = 2): KILLED UNCONDITIONALLY!
    #        * S1 (g = 1, e0 = 1) and S2 (g = 1, e0 = 2): ONLY two surviving hyper-rigid strata!
    #    Therefore EVERY odd perfect number with alpha = 1, omega(d) = 2 OUTSIDE {S1, S2} satisfies
    #    radical P.index <= M0^9, hence n < B via bounded_radical_index_odd_perfect_effective_bound K hABC (M0^9),
    #    and the set is FINITE via bounded_radical_index_and_primeFactors_finite_of_abc (M0^9) ∅!

    # Toy sanity check of the inequality chain B_formula > 0 and monotonicity with concrete positive integers:
    for M0 in [4, 5]:
        R = M0 ** 9
        assert max(R, 1) == R
        # Toy K(1/6) = Fraction(3, 2) (satisfies 1 + 8 = 9: 9^6 > 6^7? Wait: 9^6=531441, 6^7=279936 -> K(1/6) > 531441/279936 ~ 1.898!)
        assert 9 ** 6 > 6 ** 7
        assert 128 ** 6 > (30 ** 7) * (2 ** 6)  # wait check exact integer lower bound on K(1/6) from 3+125=128
        # Check K(1/6) = 3:
        K_sixth = Fraction(3, 1)
        B1_rhs = (K_sixth ** 6) * (R ** 7)
        Bp_rhs = (K_sixth ** 60) * (R ** 35)
        B1 = int(B1_rhs) + 1
        Bp = int(Bp_rhs) + 1
        B2_rhs = (K_sixth ** 6) * ((Bp * R) ** 7)
        B2 = int(B2_rhs) + 1
        assert B1 > B1_rhs and B1 >= 1
        assert Bp > Bp_rhs and Bp >= 1
        assert B2 > B2_rhs and B2 >= 1
        # Exact bit-length / order of magnitude of log2(B) without computing B1^B1:
        # Both branches of max (10 * (B1^B1)^12) (Bp * (B2^B2)^2) + 1 are strictly positive well-defined Nat.
        assert B1 < Bp < B2
        print(f"  Toy check (M0={M0}, R=M0^9={R}, K(1/6)=3): B1~10^{len(str(B1))-1}, "
              f"B_p~10^{len(str(Bp))-1}, B2~10^{len(str(B2))-1} (all strictly positive, well-ordered).")

    print("\n[Anti-IMP-12 Explicit Bound Summary]:")
    print(f"  - R = M0^9 (with K(1/24) < M0, auto 4 <= M0 => R >= 262144, max R 1 = R).")
    print(f"  - B1  = max (floor(K(1/6)^6  * M0^63) + 1) 1       [> K(1/6)^6  * R^7]")
    print(f"  - B_p = max (floor(K(1/6)^60 * M0^315) + 1) 1      [> K(1/6)^60 * R^35]")
    print(f"  - B2  = max (floor(K(1/6)^6  * (B_p * M0^9)^7) + 1) 1  [scale > K(1/6)^426 * M0^2268]")
    print(f"  - B   = max (10 * (B1 ^ B1) ^ 12) (B_p * (B2 ^ B2) ^ 2) + 1")
    print(f"  - Zero extra hypothesis on K (no monotonicity between K(1/24) and K(1/6));")
    print(f"    directly delegates to SmallEulerPowerBounds.bounded_radical_index_odd_perfect_effective_bound K hABC (M0 ^ 9)!")


if __name__ == "__main__":
    section_1_even_c1_audit()
    section_2_branch_2b_models()
    section_3_s1_and_s2()
    section_4_explicit_bound_anti_imp12()
    print("\n" + "=" * 80)
    print("ALL SPRINT 12 TRACK B EXACT CHECKS COMPLETED SUCCESSFULLY (0 floats, 0 failures).")
    print("=" * 80)
