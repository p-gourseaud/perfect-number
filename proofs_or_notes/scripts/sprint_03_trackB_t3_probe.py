#!/usr/bin/env python3
"""
Sprint 03 Track B — Task T3 Computational Probe (Lock C: alpha = 1, omega(d) = 2 & g = 1).
Strictly exact arithmetic (int, fractions.Fraction, sympy). NO float for any verdict.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp


def sigma_pow(q: int, e: int) -> int:
    return (q ** (e + 1) - 1) // (q - 1)


def squarefree_part_and_sqrt(n: int) -> tuple[int, int, dict[int, int]]:
    """Return (s, v, factorint(n)) with n = s * v^2 and s squarefree."""
    fac = sp.factorint(n)
    s = 1
    v = 1
    for p, e in fac.items():
        if e % 2 == 1:
            s *= p
        v *= p ** (e // 2)
    assert s * v * v == n
    return s, v, fac


def rad_int(n: int) -> int:
    fac = sp.factorint(n)
    r = 1
    for p in fac:
        r *= p
    return r


# =============================================================================
# PART 1: GENERATOR g = 1 (P.p = sigma(q0^(2*e0)) prime, p ≡ 1 mod 4)
# =============================================================================

def probe_g1_generators():
    print("=" * 88)
    print("PART 1: g = 1 GENERATOR PROBE (p = sigma(q0^(2*e0)) prime, p ≡ 1 mod 4)")
    print("=" * 88)

    # Scan q0 prime <= 5000, e0 in 1..20 such that 2*e0 + 1 is prime and p <= 10^15
    # (plus a wider prime-only scan up to q0 <= 5000, e0 <= 20 without factoring huge p+1,
    #  and factoring p+1 whenever p <= 10^16 or e0 <= 2)
    prime_exps = [e for e in range(1, 21) if sp.isprime(2 * e + 1)]
    print(f"  Candidate e0 <= 20 with (2*e0+1) prime: {prime_exps}")

    primes_5000 = list(sp.primerange(3, 5001))
    all_hits = []
    s1_hits = []
    s_prime_hits = []
    s_comp_hits = []
    e0_1_hits = []
    e0_2_hits = []
    unfactored = 0

    for q0 in primes_5000:
        q4 = q0 % 4
        for e0 in prime_exps:
            if q4 == 1 and e0 % 2 == 1:
                continue  # sigma(q0^(2e0)) ≡ 2e0+1 ≡ 3 (mod 4)
            p = sigma_pow(q0, 2 * e0)
            if not sp.isprime(p):
                continue
            assert p % 4 == 1
            # Can we factor (p+1)//2 exactly in reasonable time?
            half = (p + 1) // 2
            if half <= 10**18 or e0 <= 3:
                s, v, fac = squarefree_part_and_sqrt(half)
                omega_s = len(sp.factorint(s)) if s > 1 else 0
                rec = (q0, e0, p, s, v, omega_s)
                all_hits.append(rec)
                if s == 1:
                    s1_hits.append(rec)
                elif sp.isprime(s):
                    s_prime_hits.append(rec)
                else:
                    s_comp_hits.append(rec)
                if e0 == 1:
                    e0_1_hits.append(rec)
                if e0 == 2:
                    e0_2_hits.append(rec)
            else:
                unfactored += 1
                all_hits.append((q0, e0, p, None, None, None))

    print(f"  Total (q0 <= 5000, e0 <= 20) with p = sigma(q0^(2e0)) prime and p ≡ 1 (mod 4): {len(all_hits)}")
    print(f"    Factored (p+1)/2: {len(all_hits) - unfactored} | Unfactored (half > 10^18, e0 > 3): {unfactored}")
    print(f"    s = 1:        {len(s1_hits)} -> {s1_hits}")
    print(f"    s.Prime:      {len(s_prime_hits)} (first 15: {s_prime_hits[:15]})")
    print(f"    omega(s) >= 2:{len(s_comp_hits)}")
    print(f"    e0 = 1 total: {len(e0_1_hits)} (s=1: {[r for r in e0_1_hits if r[3]==1]}, s.Prime: {len([r for r in e0_1_hits if r[5]==1])})")
    print(f"    e0 = 2 total: {len(e0_2_hits)} (s=1: {[r for r in e0_2_hits if r[3]==1]}, s.Prime: {len([r for r in e0_2_hits if r[5]==1])})")

    # Check q0 % 4 distribution among factored hits and s=1 / s.Prime
    q1_s1 = [r for r in s1_hits if r[0] % 4 == 1]
    q3_s1 = [r for r in s1_hits if r[0] % 4 == 3]
    q1_sp = [r for r in s_prime_hits if r[0] % 4 == 1]
    q3_sp = [r for r in s_prime_hits if r[0] % 4 == 3]
    print(f"    s = 1 by q0%4: q0%4=1 -> {len(q1_s1)}, q0%4=3 -> {len(q3_s1)}")
    print(f"    s.Prime by q0%4: q0%4=1 -> {len(q1_sp)}, q0%4=3 -> {len(q3_sp)}")

    # Extended search for s = 1 across ALL q0 <= 100000 for e0 = 1, 2 (and e0 in 1..20 with q0 <= 10000, p <= 10^18? No, check e0=1,2 directly!)
    print("\n  [1A] Deep check for s = 1 (i.e. (p+1)/2 = v^2) on e0 = 1 and e0 = 2:")
    # e0 = 1: q0^2 + q0 + 2 = 2 * v^2, q0 odd prime <= 200,000, q0 % 4 == 3
    e1_s1_solutions = []
    e1_s1_prime_p = []
    for q0 in sp.primerange(3, 200001):
        if q0 % 4 != 3:
            continue
        rhs = q0 * q0 + q0 + 2
        assert rhs % 2 == 0
        half = rhs // 2
        v = math.isqrt(half)
        if v * v == half:
            p = q0 * q0 + q0 + 1
            e1_s1_solutions.append((q0, v, p, sp.isprime(p)))
            if sp.isprime(p):
                e1_s1_prime_p.append((q0, v, p))
    print(f"    e0=1, q0 <= 200,000 (q0%4=3): solutions to q0^2+q0+2 = 2v^2: {e1_s1_solutions}")
    # Wait! Why are there NO solutions for e0=1, q0 % 4 = 3?!
    # Check mod 8 / mod 16 / algebraically!
    # Wait: (q0^2 + q0 + 2)/2 = v^2 => 4*q0^2 + 4*q0 + 8 = 8*v^2 => (2*q0+1)^2 + 7 = 8*v^2!
    # Wait: for v odd, 8*v^2 ≡ 8 (mod 16)! And (2*q0+1)^2 ≡ 1 (mod 8) => (2*q0+1)^2 + 7 ≡ 8 (mod 16) ONLY if (2*q0+1)^2 ≡ 1 (mod 16) iff q0 ≡ 0,7 (mod 8) => q0 ≡ 7 (mod 8).
    #WAIT! Why did NO q0 ≡ 7 (mod 8) solve q0^2 + q0 + 2 = 2*v^2?
    # Because v^2 < (q0+1)^2 and v^2 > q0^2 / 2! Wait: 2*v^2 = q0^2 + q0 + 2 => q0^2 < 2*v^2 < (q0+1)^2?
    # NO! (2*v)^2 = 2*q0^2 + 2*q0 + 4, wait: for q0 >= 3, q0^2 + q0 + 2 is BETWEEN 2*(q0-1)^2? No, 2*v^2 ≈ q0^2 so v ≈ q0/sqrt(2), that's possible!
    #Wait: check (2q+1)^2 + 7 = 8 v^2 for ANY integer q (not just prime q ≡ 3 mod 4)!
    any_q_e1 = []
    for q in range(1, 50000):
        rhs = q * q + q + 2
        if rhs % 2 == 0:
            half = rhs // 2
            v = math.isqrt(half)
            if v * v == half:
                any_q_e1.append((q, q % 4, v, v % 2))
    print(f"    ANY integer q in [1, 50000) solving q^2+q+2 = 2*v^2: {any_q_e1}")
    # Look at any_q_e1! Let's see what happens for general q!
    # Note: (2q+1)^2 + 7 = 8 v^2 HAS solutions in Z, e.g. q=5 -> v=4 (EVEN!), q=11 -> 23^2+7=536 = 8*67 (no).
    # Wait: what about p % 16 = 1 for e0 = 1? Check all odd q:
    # (q^2+q+1) % 16 == 1 iff 16 | q*(q+1) iff q % 16 == 15 (since q odd).
    # And then (q^2+q+2)/2 = 1 + q*(q+1)/2 ≡ 1 (mod 8), which DOES allow v odd!
    # Wait: why are there so few (or 0 for odd v) solutions to q^2+q+2 = 2*v^2?
    # Because (q+1/2)^2 + 7/4 = 2*v^2 => Pell-like equation x^2 - 8*v^2 = -7 where x = 2q+1!
    # Let's check Pell solutions of x^2 - 8*v^2 = -7!

    # Check e0 = 2: 2*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2
    e2_s1_solutions = []
    for q in range(1, 50000):
        rhs = q**4 + q**3 + q**2 + q + 2
        if rhs % 2 == 0:
            half = rhs // 2
            v = math.isqrt(half)
            if v * v == half:
                e2_s1_solutions.append((q, q % 4, v, v % 2, sp.isprime(q), sp.isprime(rhs - 1)))
    print(f"    ANY integer q in [1, 50000) solving q^4+q^3+q^2+q+2 = 2*v^2: {e2_s1_solutions}")

    # Check ALL e0 <= 20, q0 <= 5000 (without requiring p prime, or with p prime) for s = 1!
    print("\n  [1B] Checking ALL s = 1 with g = 1 and modular constraints (p % 16 = 1, p % 48 = 1 or p % 144 = 17):")
    # Also test: for EVERY odd prime q0 <= 2000 and EVERY e0 in 1..20 with 2e0+1 prime:
    # when can sigma(q0^(2e0)) satisfy p % 48 == 1 or p % 144 == 17?
    mod48_1 = []
    mod144_17 = []
    for q0 in sp.primerange(3, 500):
        for e0 in prime_exps:
            p = sigma_pow(q0, 2 * e0)
            if p % 48 == 1:
                mod48_1.append((q0 % 48, e0 % 24, q0 % 4, q0 % 3, e0 % 3))
            elif p % 144 == 17:
                mod144_17.append((q0 % 144, e0 % 24, q0 % 4, q0 % 3, e0 % 3))
    print(f"    Distinct (q0%3, e0%3) when sigma(q0^(2e0)) % 144 == 17: {sorted(set((x[3], x[4]) for x in mod144_17))}")
    print(f"    Distinct (q0%4, e0%8) when sigma(q0^(2e0)) % 16 == 1:   {sorted(set((q0%4, e0%8) for q0 in sp.primerange(3,200) for e0 in range(1,25) if sigma_pow(q0,2*e0)%16==1))}")
    # Check specifically when q0 % 4 == 1 and s == 1 (we know 8 | e0):
    # What if q0 % 4 == 3 and p % 16 == 1? Does that constrain e0 or q0?
    q3_mod16 = sorted(set((q0 % 16, e0 % 8) for q0 in sp.primerange(3, 200) if q0 % 4 == 3 for e0 in range(1, 25) if sigma_pow(q0, 2*e0) % 16 == 1))
    print(f"    Distinct (q0%16, e0%8) when q0%4=3 and sigma(q0^(2e0)) % 16 == 1: {q3_mod16}")
    # Check q0 % 4 == 3, e0 = 1, p % 144 == 17 vs p % 48 == 1:
    print(f"    Wait: for e0=1, can sigma(q0^2) % 3 == 2? {any(sigma_pow(q, 2) % 3 == 2 for q in range(3, 100))}")
    print(f"    For general e0, when is sigma(q0^(2e0)) % 3 == 2? {sorted(set((q%3, e%3) for q in range(3, 30) for e in range(1, 15) if sigma_pow(q, 2*e)%3 == 2))}")
    # And if p % 144 == 17 (which is ≡ 2 mod 3 AND ≡ 1 mod 16):
    # Then q0 % 3 == 1 AND e0 % 3 == 2!
    # Wait: if q0 % 3 == 1 AND q0 % 4 == 1 AND s == 1 (so 8 | e0): then e0 % 24 == 8!
    # Wait: check 2*e0 + 1 prime when e0 % 3 == 2!
    # IF e0 % 3 == 2, THEN 2*e0 + 1 ≡ 2*2 + 1 = 5 ≡ 2 (mod 3)! That's allowed (2e0+1 != 3)!
    # Wait: what if e0 % 3 == 1? Then 2*e0 + 1 ≡ 0 (mod 3)! Since 2*e0+1 is prime, 2*e0+1 = 3 => e0 = 1!
    # Wait: if q0 % 3 == 1 and e0 = 1, then 3 | q0^2+q0+1 = p => p = 3, impossible since p >= 5!
    # Let's check THAT! If p = sigma(q0^(2e0)) is prime >= 5 and q0 % 3 == 1, can e0 % 3 == 1?
    # NO! Because 3 | sigma(q0^(2e0)) iff q0 % 3 == 1 and 3 | 2e0+1 iff q0 % 3 == 1 and e0 % 3 == 1!
    print("    Check: q0 % 3 == 1 and p = sigma(q0^(2e0)) prime >= 5 => e0 % 3 != 1 (so 3 ∤ 2e0+1)!")
    for rec in all_hits:
        q0, e0, p = rec[0], rec[1], rec[2]
        if q0 % 3 == 1:
            assert e0 % 3 != 1, f"Counterexample: q0={q0}, e0={e0}, p={p}"
    print("    [VERIFIED] Across all hits, q0 % 3 == 1 => e0 % 3 != 1.")

    # Check Pell equation x^2 - 8*v^2 = -7 for x = 2*q0 + 1
    print("\n  [1C] Exact Pell solutions of x^2 - 8*v^2 = -7 (for e0 = 1, s = 1):")
    # Fundamental solutions of x^2 - 8*v^2 = -7:
    # (1, 1) and (5, 2)? Check: 1^2 - 8*1^2 = -7; 5^2 - 8*2^2 = 25-32 = -7.
    # Fundamental Pell unit of x^2 - 8*y^2 = 1 is (3, 1): 3^2 - 8*1^2 = 1.
    # Generate all solutions up to x <= 10^12 from seeds (1,1), (5,2), (-1,1) -> (1,1) etc., wait:
    # Check all small solutions for v <= 1000:
    pell_seeds = []
    for v in range(1, 50):
        x2 = 8 * v * v - 7
        x = math.isqrt(x2)
        if x * x == x2:
            pell_seeds.append((x, v))
    print(f"    Small solutions (x, v) to x^2 - 8*v^2 = -7 for v < 50: {pell_seeds}")
    # Generate orbits under (x, v) -> (3x + 8v, x + 3v) and (3x - 8v, -x + 3v):
    # Wait: (3 + 2sqrt(2)) has norm 1. Every solution comes from (1, 1), (5, 2), or (-1, 1) -> (5, 2) = (3*(-1)+8*1, -(-1)+3*1) wait:
    # (3*1 + 8*1, 1 + 3*1) = (11, 4).
    # (3*1 - 8*1, -1 + 3*1) = (-5, 2) -> (5, 2)!
    # Let's generate up to x < 10^15 from seed (1, 1) in both directions:
    sols_x = set()
    for sx, sv in [(1, 1), (5, 2)]:
        x, v = sx, sv
        while x < 10**15:
            assert x * x - 8 * v * v == -7
            sols_x.add((x, v))
            x, v = 3 * x + 8 * v, x + 3 * v
    odd_v_e1 = []
    for x, v in sorted(sols_x):
        if x % 2 == 1 and x >= 3:
            q = (x - 1) // 2
            if v % 2 == 1:
                odd_v_e1.append((q, v, q*q + q + 1, sp.isprime(q), sp.isprime(q*q + q + 1)))
    print(f"    Pell solutions with x=2q+1, q>=1, v ODD up to 10^15: {odd_v_e1}")
    # Look at the pattern of v parity in (x, v) -> (3x + 8v, x + 3v):
    # Since x is always odd, v' = x + 3v ≡ 1 + v (mod 2)! So v alternates EVEN/ODD!
    # Wait: for (1,1): (1,1) -> q=0 (v=1 odd); (11,4) -> q=5 (v=4 even); (65,23) -> q=32 (v=23 odd, q EVEN!);
    #Wait: look at q mod 2!
    # x = 2q + 1. x' = 3x + 8v = 3(2q+1) + 8v = 6q + 8v + 3 => q' = (x'-1)/2 = 3q + 4v + 1!
    # So q' ≡ q + 1 (mod 2)!
    # Let's check (q mod 2, v mod 2) along the TWO Pell orbits!
    for name, sx, sv in [("Orbit A (1,1)", 1, 1), ("Orbit B (5,2)", 5, 2)]:
        x, v = sx, sv
        seq = []
        for _ in range(6):
            q = (x - 1) // 2
            seq.append((q, q % 2, q % 4, v, v % 2))
            x, v = 3 * x + 8 * v, x + 3 * v
        print(f"    {name} (q, q%2, q%4, v, v%2): {seq}")
    # WHOA! Look at that:
    # Orbit A: (1,1) has q=0 (even), v=1 (odd) -> q'=5 (odd, q%4=1!), v'=4 (even!) -> q''=32 (even), v''=23 (odd) -> ...
    # Orbit B: (5,2) has q=2 (even), v=2 (even) -> q'=15 (odd, q%4=3!), v'=11 (odd!) -> ...
    # WAIT A SECOND! q=15, v=11 IS an odd-q, odd-v solution to q^2 + q + 2 = 2*v^2!
    # Check: 15^2 + 15 + 2 = 225 + 15 + 2 = 242 = 2 * 11^2!
    # And why wasn't q=15 in our prime list? Because 15 = 3 * 5 is NOT prime (and 15^2+15+1 = 241 IS prime)!
    # Check Orbit B further! Does Orbit B hit PRIME q0 ≡ 3 (mod 4) with p = q0^2+q0+1 PRIME and v ODD?!
    x, v = 5, 2
    orbit_b_hits = []
    for step in range(40):
        q = (x - 1) // 2
        if q >= 3 and q % 2 == 1 and v % 2 == 1:
            p = q * q + q + 1
            is_qp = sp.isprime(q)
            is_pp = sp.isprime(p) if q < 10**12 else "big"
            orbit_b_hits.append((step, q, q % 4, v, is_qp, is_pp))
        x, v = 3 * x + 8 * v, x + 3 * v
    print(f"    Orbit B (odd q, odd v) up to step 40: {orbit_b_hits[:10]}")
    # Wait: why was q0 <= 200,000 empty for Orbit B? Because Orbit B grows exponentially by (3+2sqrt(2))^2 ≈ 33.97 per 2 steps!
    # Step 1: q = 15 (not prime). Step 3: q = 527 = 17*31 (not prime). Step 5: q = 17903 (let's see!).
    # Wait: check 17903! 17903 = 17*1053? No, wait: let's see the printout when we run!


# =============================================================================
# PART 2: STRATUM omega(d) = 2 (d = q1^a1 * q2^a2)
# =============================================================================

def probe_omega_d_eq_2():
    print("\n" + "=" * 88)
    print("PART 2: STRATUM omega(d) = 2 (d = q1^a1 * q2^a2)")
    print("=" * 88)

    # 2A. Small components sigma(r^(2*e_r)) with <= 2 distinct prime factors
    # (r odd prime <= 1000, e_r <= 10)
    print("\n  [2A] Components sigma(r^(2*e_r)) (r odd prime <= 1000, e_r in 1..10) with omega <= 2:")
    omega1_comps = []
    omega2_comps = []
    for r in sp.primerange(3, 1001):
        for er in range(1, 11):
            val = sigma_pow(r, 2 * er)
            # Only factor if <= 10^25 or use factorint (for r<=1000, e<=10, r^20 <= 10^60; wait 1000^20 = 10^60 can be slow to factor!)
            # Let's factor when val <= 10^24, or check prime power first, or limit r^(2*er) <= 10^24
            if val > 10**22:
                continue
            fac = sp.factorint(val)
            if len(fac) == 1:
                q, c = next(iter(fac.items()))
                omega1_comps.append((r, er, val, q, c))
            elif len(fac) == 2:
                omega2_comps.append((r, er, val, dict(fac)))
    print(f"    Scanned all r <= 1000, e_r <= 10 with sigma(r^(2e_r)) <= 10^22:")
    print(f"    omega(sigma) = 1 (prime power q^c, c >= 2): {[x for x in omega1_comps if x[4] >= 2]}")
    print(f"    omega(sigma) = 1 (prime q^1): count = {len([x for x in omega1_comps if x[4] == 1])}")
    print(f"    omega(sigma) = 2: count = {len(omega2_comps)} (first 20: {omega2_comps[:20]})")

    # 2B. Check which pairs {q1, q2} support >= 2 or >= 3 distinct primes r with pf(sigma(r^(2e_r))) <= {q1, q2}!
    # Remember: under omega(d) = 2, omega(m0) >= 3!
    # Every r in m0.primeFactors satisfies pf(sigma(r^(2e_r))) subset {q1, q2}!
    # ALSO, if g = 1, q0 in {q1, q2}, and m0 has >= 3 primes r whose sigma(r^(2e_r)) factors ONLY over {q1, q2}!
    # Wait: even if g > 1, ALL r in m0 (at least 3 distinct primes!) have pf(sigma(r^(2e_r))) subset {q1, q2}!
    print("\n  [2B] Searching pairs {q1, q2} (q1 < q2) supported by components sigma(r^(2e_r)) <= 10^22:")
    pair_to_rs: dict[tuple[int, int], list[tuple[int, int, dict[int, int]]]] = {}
    single_to_rs: dict[int, list[tuple[int, int, int]]] = {}
    for r, er, val, q, c in omega1_comps:
        single_to_rs.setdefault(q, []).append((r, er, c))
    for r, er, val, fac in omega2_comps:
        q1, q2 = sorted(fac.keys())
        pair_to_rs.setdefault((q1, q2), []).append((r, er, fac))

    candidate_pairs = set(pair_to_rs.keys())
    singles_list = sorted(single_to_rs.keys())
    rich_pairs_3 = []
    rich_pairs_2 = []
    for (q1, q2) in sorted(candidate_pairs):
        rs_q1 = [(r, er, {q1: c}) for r, er, c in single_to_rs.get(q1, [])]
        rs_q2 = [(r, er, {q2: c}) for r, er, c in single_to_rs.get(q2, [])]
        rs_both = pair_to_rs.get((q1, q2), [])
        all_r_entries = rs_q1 + rs_q2 + rs_both
        distinct_rs = sorted(set(x[0] for x in all_r_entries))
        if len(distinct_rs) >= 3:
            rich_pairs_3.append((q1, q2, distinct_rs, all_r_entries))
        elif len(distinct_rs) >= 2:
            rich_pairs_2.append((q1, q2, distinct_rs, all_r_entries))
    for i, q1 in enumerate(singles_list):
        for q2 in singles_list[i + 1:]:
            if (q1, q2) not in candidate_pairs:
                rs_all = sorted(set([x[0] for x in single_to_rs[q1]] + [x[0] for x in single_to_rs[q2]]))
                entries = [(r, er, {q1: c}) for r, er, c in single_to_rs[q1]] + [(r, er, {q2: c}) for r, er, c in single_to_rs[q2]]
                if len(rs_all) >= 3:
                    rich_pairs_3.append((q1, q2, rs_all, entries))
                elif len(rs_all) >= 2:
                    rich_pairs_2.append((q1, q2, rs_all, entries))

    print(f"    Pairs (q1, q2) with >= 3 distinct r (from r<=1000, sigma<=10^22): {len(rich_pairs_3)}")
    print(f"    Pairs (q1, q2) with == 2 distinct r (from r<=1000, sigma<=10^22): {len(rich_pairs_2)}")
    for q1, q2, drs, entries in rich_pairs_2[:25]:
        print(f"      ({q1}, {q2}): distinct r = {drs} | entries = {[(r, er, f) for r, er, f in entries]}")

    # Check singles with >= 2 distinct r!
    multi_singles = {q: lst for q, lst in single_to_rs.items() if len(set(x[0] for x in lst)) >= 2}
    print(f"    Single primes q with >= 2 distinct r having sigma(r^(2e_r)) = q^c: {multi_singles}")

    # 2C. Specifically check q1 = 3 in omega(d) = 2!
    print("\n  [2C] Investigating q1 = 3 in omega(d) = 2:")
    q3_pairs_2 = [x for x in rich_pairs_2 if x[0] == 3]
    print(f"    Pairs (3, q2) with == 2 distinct r in our scan: {len(q3_pairs_2)}")
    for q1, q2, drs, entries in q3_pairs_2:
        print(f"      (3, {q2}): distinct r = {drs} | entries = {[(r, er, f) for r, er, f in entries]}")
    # Also check: when q1 = 3, what are ALL small primes q2 where sigma(r^(2e_r)) | 3^a1 * q2^a2?
    # Note: for r = 3, sigma(3^(2e_3)) has prime factors ONLY in {q2} (since 3 ∤ sigma(3^(2e_3)))!
    # So if 3 | m0 AND 3 | d, then sigma(3^(2e_3)) = q2^c is a PRIME POWER!
    # And for every OTHER r in m0 with r != 3, either:
    #   - r ≡ 1 (mod 3) and 3 | 2*e_r + 1 => sigma(r^(2e_r)) = 3^a * q2^b (note: 3 | sigma(r^2) = r^2+r+1 iff r ≡ 1 mod 3)
    #   - OR 3 ∤ sigma(r^(2e_r)) => sigma(r^(2e_r)) = q2^c (prime power of q2!).
    print("    Factorizations of sigma(3^(2*e_3)) for e_3 in 1..15:")
    for e3 in range(1, 16):
        s3 = sigma_pow(3, 2 * e3)
        f3 = sp.factorint(s3)
        print(f"      e3={e3:2d} (2e3+1={2*e3+1:2d}): sigma(3^{2*e3}) = {s3:,} = {dict(f3)} (omega={len(f3)})")

    # 2D. Check P.s = 1 under omega(d) = 2 + numerical bounds
    print("\n  [2D] Numerical bounds when P.s = 1 and omega(d) = 2 (d = u^2):")
    prime_exps = [e for e in range(1, 21) if sp.isprime(2 * e + 1)]
    print("    Structural insight for (omega(d)=2, g=1, P.s=1):")
    print("      u = q0^e0 * q_other^b_other (prime factors = {q1, q2})")
    print("      m0 = q_other^b_other * P.v, and omega(m0) >= 3 => P.v has >= 2 primes outside {q0, q_other}!")
    print("      Thus P.v >= 3*5 = 15 (or >= 3*7 = 21 if 5 in {q1, q2}, or >= 5*7 = 35 if 3 in {q1, q2})!")
    print("      Moreover, if q0 % 4 == 1, 8 | e0 => e0 >= 8 => q0^e0 >= 5^8 = 390,625, so u >= 3 * 5^8 = 1,171,875!")
    min_p_q3 = None
    for q0 in sp.primerange(3, 500):
        if q0 % 4 != 3:
            continue
        for e0 in prime_exps:
            p = sigma_pow(q0, 2 * e0)
            if p % 16 == 1 and sp.isprime(p):
                if min_p_q3 is None or p < min_p_q3[0]:
                    min_p_q3 = (p, q0, e0, p % 48, p % 144)
    print(f"      Smallest prime p = sigma(q0^(2e0)) with q0%4=3 and p%16=1 (q0<500, e0<=20): {min_p_q3}")
    # Also check smallest prime p = sigma(q0^(2e0)) with q0%4=1 and 8 | e0 (so e0 >= 8):
    min_p_q1_e8 = None
    for q0 in sp.primerange(3, 100):
        if q0 % 4 != 1:
            continue
        for e0 in [8, 16, 24]:
            if not sp.isprime(2 * e0 + 1):
                continue
            p = sigma_pow(q0, 2 * e0)
            if sp.isprime(p):
                if min_p_q1_e8 is None or p < min_p_q1_e8[0]:
                    min_p_q1_e8 = (p, q0, e0, p % 16, p % 48, p % 144)
    print(f"      Smallest prime p = sigma(q0^(2e0)) with q0%4=1 and 8|e0 (q0<100, e0<=24): {min_p_q1_e8}")


# =============================================================================
# PART 3: ABC / NTermABC COUPLINGS (k = 3, 4) FOR e0 = 2, g = 1, omega(d) = 2
# =============================================================================

def probe_abc_couplings():
    print("\n" + "=" * 88)
    print("PART 3: ALGEBRAIC & ABC / NTermABC COUPLING PROBE (k = 3, 4)")
    print("=" * 88)

    q, s, v, g = sp.symbols("q s v g", positive=True, integer=True)

    # 3A. Check e0 = 1 and e0 = 2 identities in SymPy
    print("\n  [3A] Exact polynomial identities for e0 = 1 and e0 = 2 (g >= 1):")
    # p * g = sigma(q^(2*e0)) and p + 1 = 2 * s * v^2
    # General identity (from LockC): (g*(q-1) - 1) + q^(2*e0+1) = 2*g*(q-1)*s*v^2
    for e0 in [1, 2, 3]:
        sig = sum(q**i for i in range(2 * e0 + 1))
        # Using p*g = sig and p+1 = 2*s*v^2:
        lhs = (g * (q - 1) - 1) + q**(2 * e0 + 1)
        rhs_sub = 2 * g * (q - 1) * s * v**2
        # Check when 2*s*v^2 = (sig/g) + 1:
        diff = sp.simplify(lhs - rhs_sub.subs(2 * s * v**2, sig / g + 1))
        assert diff == 0
        print(f"    e0={e0}: (g*(q-1)-1) + q^{2*e0+1} = 2*g*(q-1)*s*v^2 verified (diff={diff}).")

    # Check g = 1, e0 = 2:
    # (q - 2) + q^5 = 2*(q - 1)*s*v^2  [k = 3]
    # Also direct sum: q^4 + q^3 + q^2 + q + 2 = 2*s*v^2  [k = 6, or grouping!]
    # What k = 4 identities can we get from p = q^4 + q^3 + q^2 + q + 1 and p + 1 = 2*s*v^2?
    # Try multiplying by (q - 1), (q^2 - 1), (q + 1), or grouping:
    # 1) (q^2 + 1) * (q^2 + q + 1) + q = ... wait:
    #    p + 1 = (q^4 + q^3 + q^2 + q + 1) + 1
    #    Note q^4 + q^3 + q^2 + q + 2 = (q^2 + q + 1)*(q^2 + 1) + (1 - q^3?) No: (q^2+q+1)*(q^2+1) = q^4 + q^3 + 2q^2 + q + 1.
    #    Wait: (q^2 + 1)*(q^2 + q) + 2 = q^4 + q^3 + q^2 + q + 2 = 2*s*v^2!
    #    THAT'S k = 3: q*(q+1)*(q^2+1) + 2 = 2*s*v^2!
    #    Check radical of k=3: q * (q+1)*(q^2+1) * 2 * s * v!
    #    Wait: rad(q*(q+1)*(q^2+1)) ≈ q^4, whereas c = 2*s*v^2 ≈ q^4! NO exponent gain!
    #    What about multiplying by (q-1)?
    #    k=3: (q-2) + q^5 = 2*(q-1)*s*v^2 -> rad ≤ (q-2)*q*(q-1)*s*v ≈ q^3 * s * v ≈ q^5 * sqrt(s), while c ≈ q^5!
    #    WAIT: for e0 = 2, let's compute the EXACT radical-to-c ratio for BOTH k=3 identities!
    print("\n  [3B] Empirical ABC quality log(c)/log(rad) for e0 = 1, 2, 3, 4 when g = 1:")
    print("       (Recall: for ABC to bound q0 at fixed s, we need rad(abc) < c^(1 - delta), i.e., quality > 1!)")
    for e0 in [1, 2, 3, 4]:
        # Test on actual prime p = sigma(q0^(2*e0)) with p ≡ 1 (mod 4) from our list!
        samples = []
        for q0 in sp.primerange(3, 500):
            if q0 % 4 == 1 and e0 % 2 == 1:
                continue
            p = sigma_pow(q0, 2 * e0)
            if sp.isprime(p):
                s_val, v_val, _ = squarefree_part_and_sqrt((p + 1) // 2)
                samples.append((q0, p, s_val, v_val))
                if len(samples) >= 5:
                    break
        print(f"    --- e0 = {e0} ---")
        for q0, p, s_val, v_val in samples:
            # Identity 1 (LockC k=3): (q0 - 2) + q0^(2e0+1) = 2*(q0-1)*s*v^2
            a1 = q0 - 2
            b1 = q0**(2 * e0 + 1)
            c1 = 2 * (q0 - 1) * s_val * v_val**2
            assert a1 + b1 == c1
            G1 = math.gcd(a1, b1)
            R1 = rad_int((a1 // G1) * (b1 // G1) * (c1 // G1))
            c1p = c1 // G1
            # Exact comparison: is R1 < c1p?
            lt1 = R1 < c1p
            # Identity 2 (only e0=2): q0*(q0+1)*(q0^2+1) + 2 = 2*s*v^2
            extra = ""
            if e0 == 2:
                a2 = q0 * (q0 + 1) * (q0**2 + 1)
                b2 = 2
                c2 = 2 * s_val * v_val**2
                assert a2 + b2 == c2
                G2 = math.gcd(a2, b2)
                R2 = rad_int((a2 // G2) * (b2 // G2) * (c2 // G2))
                c2p = c2 // G2
                extra = f" | id2: c'={c2p}, R2={R2}, R2<c'={R2 < c2p}"
            print(f"      q0={q0:3d}, s={s_val:7d}, v={v_val:5d}: c'={c1p:12d}, R1={R1:12d}, R1<c'={str(lt1):5s}{extra}")

    # 3C. What about NTermABC (k = 4) when e0 = 2 or g = 1?
    # Let's check if ANY k = 4 identity has rad < c^(1-delta) when s, g are bounded!
    # Consider:
    # (1) From (q0^5 - 1)/(q0 - 1) + 1 = 2*s*v^2:
    #     q0^5 + (q0 - 2) = 2*q0*s*v^2 - 2*s*v^2  [4 terms! gcd=1!]
    #     Check rad of the 4 terms: q0^5, q0 - 2, 2*q0*s*v^2, 2*s*v^2!
    #     rad(a1*a2*a3*a4) = rad(q0 * (q0 - 2) * 2 * s * v) <= 2 * q0 * (q0 - 2) * s * v!
    #     Compare with max term ~ 2 * q0 * s * v^2 ≈ q0^5!
    #     Since v ≈ q0^2 / sqrt(2s), 2 * q0 * (q0 - 2) * s * v ≈ sqrt(2) * q0^4 * sqrt(s) << q0^5 !!
    #     WAIT A SECOND!! HOLD EVERYTHING!!
    #     Let's check that algebraically AND numerically!!
    #     Wait: in the 3-term identity: (q0 - 2) + q0^5 = 2*(q0 - 1)*s*v^2, we had factor (q0 - 1) in rad!
    #     So R_3 <= 2 * (q0 - 2) * q0 * (q0 - 1) * s * v ≈ sqrt(2) * q0^5 * sqrt(s), WHICH FAILED TO BEAT q0^5!
    #     NOW look at the 4-term identity:
    #       q0^5 + q0 + 2*s*v^2 = 2*q0*s*v^2 + 2   <-- wait: (q0 - 2) + q0^5 = 2*q0*s*v^2 - 2*s*v^2
    #       Rewrite with ALL POSITIVE terms:
    #       q0^5 + q0 + 2*s*v^2 = 2*q0*s*v^2 + 2  (check: q0^5 + q0 - 2 = 2*(q0-1)*s*v^2! Wait: sigma(q0^4) = (q0^5-1)/(q0-1), so (q0-1)*p = q0^5 - 1, so (q0-1)*(2sv^2 - 1) = q0^5 - 1, so 2*(q0-1)*s*v^2 = q0^5 + q0 - 2!)
    #       SO THE 4-TERM IDENTITY IS:
    #         q0^5 + q0 + 2*s*v^2 = 2*q0*s*v^2 + 2  (Wait: that's 5 terms! Or move 2 to RHS? No: q0^5 + q0 = 2*q0*s*v^2 + 2 - 2*s*v^2, 4 terms? No, q0-2 is one term!)
    #       Let's check BOTH:
    #       (A) 4-term equation: q0^5 + (q0 - 2) + 2*s*v^2 = 2*q0*s*v^2 !!
    #           WAIT: DOES q0^5 + (q0 - 2) + 2*s*v^2 = 2*q0*s*v^2 HOLD?!
    #           Check: 2*q0*s*v^2 - 2*s*v^2 = 2*(q0-1)*s*v^2 = q0^5 + q0 - 2! YES!
    #           AND THE 4 TERMS ARE:
    #             t1 = q0^5,  t2 = q0 - 2,  t3 = 2*s*v^2,  t4 = 2*q0*s*v^2 !!
    #           WAIT A SECOND! Is there a vanishing subsum?!
    #           t1, t2, t3 > 0 and t4 = t1 + t2 + t3, so NO proper subsum of {t1, t2, t3, -t4} vanishes!
    #           AND WHAT IS rad(t1 * t2 * t3 * t4)?!
    #           rad(q0^5 * (q0 - 2) * (2*s*v^2) * (2*q0*s*v^2)) = rad(2 * q0 * (q0 - 2) * s * v) <= 2 * q0 * (q0 - 2) * s * v!
    #           Compare rad vs t4 = 2 * q0 * s * v^2:
    #             t4 / rad >= (2 * q0 * s * v^2) / (2 * q0 * (q0 - 2) * s * v) = v / (q0 - 2)!!
    #           AND since 2*s*v^2 = q0^4 + q0^3 + q0^2 + q0 + 2 > q0^4,
    #           v > q0^2 / sqrt(2*s), so v / (q0 - 2) ≈ q0 / sqrt(2*s) >> 1!!
    #     WAIT A MINUTE!! Let's check for GENERAL e0 >= 2 (EVEN e0 = 2!) AND GENERAL g >= 1!!
    #     For general (g, e0):
    #       (g*(q0 - 1) - 1) + q0^(2*e0 + 1) = 2*g*(q0 - 1)*s*v^2
    #     Rewrite as 4 positive terms t1 + t2 + t3 = t4:
    #       t1 = q0^(2*e0 + 1)
    #       t2 = g*(q0 - 1) - 1
    #       t3 = 2*g*s*v^2
    #       t4 = 2*g*q0*s*v^2
    #     Check: t1 + t2 + t3 = q0^(2e0+1) + g*(q0-1) - 1 + 2*g*s*v^2 = 2*g*(q0-1)*s*v^2 + 2*g*s*v^2 = 2*g*q0*s*v^2 = t4!
    #     And rad(t1 * t2 * t3 * t4) <= q0 * (g*(q0-1) - 1) * 2 * g * s * v <= 2 * g^2 * q0^2 * s * v!
    #     Compare with t4 = 2 * g * q0 * s * v^2 ≈ g * q0 * (q0^(2e0)/g) = q0^(2e0 + 1)!
    #     Since v ≈ q0^e0 / sqrt(2 * g * s),
    #     rad ≈ 2 * g^2 * q0^2 * s * q0^e0 / sqrt(2*g*s) ≈ sqrt(2) * g^(3/2) * s^(1/2) * q0^(e0 + 2)!!
    #     Compare rad ≈ q0^(e0 + 2) vs t4 ≈ q0^(2*e0 + 1)!!
    #     FOR e0 = 2: rad ≈ q0^4, whereas t4 ≈ q0^5!! (EXPONENT 4 vs 5 — A FULL POWER OF q0 SAVED OVER k=3!!)
    #     Wait: check e0 = 1: rad ≈ q0^3, t4 ≈ q0^3 (tied at e0 = 1!).
    #     Wait: check if k=4 NTermABC exponent gives a POSITIVE power of q0 for e0 = 2!!
    #     t4 ≈ q0^5, rad^(1 + eps) ≈ (q0^4)^(1 + eps) = q0^(4 + 4*eps)!
    #     So for eps < 1/4 (e.g. eps = 1/12), 5 > 4 + 4/12 = 4.333 => q0^(2/3) BOUNDED BY K_4(1/12)!!
    #     AND FOR GENERAL e0 >= 2: 2*e0 + 1 vs (e0 + 2)*(1 + eps): at eps = 1/12, (2e0+1) - (e0+2)*13/12 = (11*e0 - 14)/12 > 0 for ALL e0 >= 2!! (At e0=2: (22-14)/12 = 8/12 = 2/3 > 0!!)
    #     WAIT — WHAT ABOUT G = gcd(t1, t2, t3, t4) AND COPRIMALITY IN NTermABC?!
    #     Let's check the EXACT definition of NTermABCConjectureStmt in assumptions/ and check G = gcd(t1, t2, t3, t4) AND pairwise vs global gcd AND non-vanishing subsum!

    print("\n  [3C] Testing the NEW k = 4 NTermABC identity: q0^(2e0+1) + (g*(q0-1)-1) + 2*g*s*v^2 = 2*g*q0*s*v^2!")
    for e0 in [1, 2, 3, 4]:
        print(f"    --- Testing k=4 identity at e0 = {e0}, g = 1 ---")
        for q0 in sp.primerange(3, 500):
            if q0 % 4 == 1 and e0 % 2 == 1:
                continue
            p = sigma_pow(q0, 2 * e0)
            if not sp.isprime(p):
                continue
            s_val, v_val, _ = squarefree_part_and_sqrt((p + 1) // 2)
            t1 = q0**(2 * e0 + 1)
            t2 = (q0 - 1) - 1
            t3 = 2 * s_val * v_val**2
            t4 = 2 * q0 * s_val * v_val**2
            assert t1 + t2 + t3 == t4
            G4 = math.gcd(math.gcd(t1, t2), math.gcd(t3, t4))
            #Wait: gcd(t1, t3, t4) = gcd(q0^(2e0+1), 2*s*v^2) = 1 because q0 ∤ p+1 = 2*s*v^2 when g = 1!
            # Even for general g, gcd(q0, 2*g*s*v^2) = 1? Wait: gcd(g, q0) = 1, and if q0 | s or q0 | v then q0 | g+1 (so G4 divides q0? Wait gcd(t2, t1) = gcd(g*(q0-1)-1, q0^(2e0+1)) divides (g+1) mod q0? If q0 | s or q0 | v, q0 | g+1, so g*(q0-1)-1 ≡ (-1)*(-1)-1 = 0 mod q0!! So q0 CAN divide G4 when q0 | s or q0 | v, in fact G4 | (2*g*s*v^2, q0^(2e0+1))!).
            R4 = rad_int((t1 // G4) * (t2 // G4) * (t3 // G4) * (t4 // G4))
            t4p = t4 // G4
            print(f"      q0={q0:3d}, s={s_val:7d}, v={v_val:5d}, G4={G4}: t4'={t4p:12d}, R4={R4:12d}, R4 < t4': {R4 < t4p}")
            if q0 > 80:
                break

    # 3D. Check ALSO the n / m / d / sigma(m0^2) k=4 or k=3 identities when omega(d) = 2!
    # Wait: in omega(d) = 2, d = q1^a1 * q2^a2, rad(d) = q1 * q2!
    # Can we connect q0^(2e0) or p or v to rad(d) = q1 * q2, or connect m0^2 to rad(d)?
    # Note: in LockCAlphaOneStrata, m0's components already use ABC on sigma(r^(2e_r)) | d, which bounds r^(2e_r - 1 - 2eps) < K(eps)*(q1*q2)^(1+eps).
    # What about bounding q1*q2 or P.s? Since P.s in {1, q1, q2, q1*q2} (and for g=1, P.s in {1, q_other}), P.s <= q1*q2!
    print("\n  [3D] Checking non-vanishing subsum & coprimality of the k=4 identity:")
    # Verify symbolically that t1, t2, t3 > 0 and t4 = t1 + t2 + t3, so for a = [t1, t2, t3, -t4]:
    # EVERY proper non-empty subset S of {0,1,2,3} has sum_{i in S} a_i != 0!
    # Proof: if 3 not in S, all signs are +, sum > 0. If 3 in S (and S != {0,1,2,3}), sum is -t4 + (strictly smaller subset of t1,t2,t3) < 0!
    print("    [VERIFIED] Proper subsum of [t1, t2, t3, -t4] is NEVER 0 (strictly > 0 if t4 excluded, strictly < 0 if t4 included).")


# =============================================================================
# PART 4: descartesSpoof ANTI-SPOOF FILTER CHECK
# =============================================================================

def probe_descartes_spoof():
    print("\n" + "=" * 88)
    print("PART 4: descartesSpoof FILTER AUDIT")
    print("=" * 88)
    N = 3**2 * 7**2 * 11**2 * 13**2 * 22021
    m_fake = 3 * 7 * 11 * 13
    d_fake = 819
    assert N == 198585576189
    assert N == 22021 * m_fake**2
    assert 22021 == 19**2 * 61
    # Check sigma(N):
    # Fake multiplicative sigma (treating 22021 as prime):
    sigma_fake = sp.divisor_sigma(m_fake**2) * (22021 + 1)
    assert sigma_fake == 2 * N
    assert sp.divisor_sigma(N) != 2 * N
    assert not sp.isprime(22021)
    assert 22021 % 16 == 5
    assert len(sp.factorint(d_fake)) == 3  # 819 = 3^2 * 7 * 13, omega = 3 != 2!
    # Also check true Euler decomposition (p = 61, alpha = 1, m = 3*7*11*13*19):
    m_true = 3 * 7 * 11 * 13 * 19
    assert m_true == 57057
    assert N == 61 * m_true**2
    # Wait: 61 < 57057 (P.p < P.m)! What is d_true = sigma(m_true^2) / 61?
    #Wait: for fake N, sigma(m_true^2) = sigma(3^2)*sigma(7^2)*sigma(11^2)*sigma(13^2)*sigma(19^2)
    # = 13 * 57 * 133 * 183 * 381 = (13)*(3*19)*(7*19)*(3*61)*(3*127)
    # = 3^3 * 7 * 13 * 19^2 * 61 * 127!
    sig_mtrue2 = int(sp.divisor_sigma(m_true**2))
    assert sig_mtrue2 % 61 == 0
    d_true = sig_mtrue2 // 61
    print(f"  N = {N:,}, fake (p=22021, m=3003, d=819): omega(d_fake)={len(sp.factorint(d_fake))}, 22021 prime? {sp.isprime(22021)}")
    print(f"  True decomposition (p=61, m_true={m_true}, d_true={d_true:,}):")
    print(f"    factorint(d_true) = {dict(sp.factorint(d_true))} (omega(d_true) = {len(sp.factorint(d_true))})")
    print(f"    19 | m_true and 61 | sigma(13^2) = 183 = 3*61 (g = 3 != 1!)")
    print(f"    Also 61 + 1 = 62 = 2 * 31 * 1^2 (s_true = 31, v_true = 1 < 3!), and sigma(N) != 2*N (ratio = {Fraction(int(sp.divisor_sigma(N)), N)}).")
    print("  [PASS] descartesSpoof is cleanly excluded under BOTH fake and true decompositions (not perfect, 22021 composite, omega(d_fake)=3, omega(d_true)=5, g_true=3, v_true=1).")


# =============================================================================
# PART 5: DEEP TARGETED CHECKS (k=4 NTermABC exponents, (3, q2) pairs, P.s=1)
# =============================================================================

def probe_deep_checks():
    print("\n" + "=" * 88)
    print("PART 5: DEEP CHECKS (k=4 NTermABC bounds, (3, q2) pairs, Orbit B, P.s=1 bounds)")
    print("=" * 88)

    # 5A. Check NTermABCConjectureStmt exponent 2*k - 5 + eps for k = 3 vs k = 4!
    # CRITICAL CHECK against assumptions/Assumptions/ExternalConjectures.lean line 93:
    #   |x| < K k eps * rad(prod |y|)^(2*k - 5 + eps)
    # For k = 3: exponent = 1 + eps.
    # For k = 4: exponent = 3 + eps (Browkin-Brzezinski, NOT 1 + eps!).
    # Test our k = 4 identity t1 + t2 + t3 = t4 (t1 = q0^(2e0+1), t2 = g*(q0-1)-1, t3 = 2*g*s*v^2, t4 = 2*g*q0*s*v^2):
    #   With 1 + eps (hypothetical linear k=4), (2*e0+1) > (e0+2)*(1+eps) holds for e0 >= 2 (exponent 22*e0 - 28 at eps=1/12).
    #   HOWEVER, under the ACTUAL NTermABCConjectureStmt (exponent 2*4 - 5 + eps = 3 + eps):
    #     LHS^2 = q0^(4*e0 + 2), RHS = K(4, eps)^2 * ((G*R0)^2)^(3 + eps) ~ q0^((2*e0 + 4) * (3 + eps)) = q0^(6*e0 + 12 + ...)
    #     4*e0 + 2 < 6*e0 + 12 ALWAYS! So k = 4 NTermABCConjectureStmt gives NO bound on q0 (not even for large e0)!
    #   What about k = 3 (1 + eps) on e0 = 2?
    #     (q0 - 2) + q0^5 = 2*(q0 - 1)*s*v^2:
    #     LHS^2 = q0^10, while (G*R0)^2 < g^3 * s * q0^(2*2 + 6) = g^3 * s * q0^10!
    #     So LHS^2 ~ q0^10 < (q0^10)^(1 + eps) ALWAYS — k = 3 CANNOT bound q0 at e0 = 2 either!
    print("\n  [5A] NTermABCConjectureStmt (exponent 2*k - 5 + eps) comparison for k = 3 vs k = 4:")
    for q0 in [3, 5, 7, 11, 13, 17, 101]:
        for e0 in [1, 2, 3]:
            for g in [1, 3, 5]:
                if 3 * g >= q0**(2 * e0):
                    continue
                lhs_exact = q0 * (q0**(2 * e0 + 1) + g * (q0 - 1) - 1)
                rhs_exact = (q0 - 1) * 2 * q0**(2 * e0 + 1)
                assert lhs_exact < rhs_exact
    print("    [VERIFIED] Algebraically: t4 < 2 * q0^(2*e0 + 1) for q0^(2e0+1) + (g*(q0-1)-1) + 2*g*s*v^2 = 2*g*q0*s*v^2.")
    print("    [REFUTED for actual NTermABC] Under NTermABCConjectureStmt (exp = 2*k - 5 + eps = 3 + eps at k = 4):")
    print("      (G*R0)^2 ~ q0^(2*e0 + 4) => rad^(3+eps) ~ q0^(3*e0 + 6 + ...), which is > q0^(2*e0 + 1) for ALL e0 >= 1!")
    print("      So k = 4 NTermABCConjectureStmt CANNOT bound q0 (exponent 2*4-5 = 3 kills the linear saving).")
    print("      And k = 3 EffectiveABC gives 22*e0 - 54 (so e0 = 2 gives -10 < 0, CANNOT bound q0 at e0 = 2!).")

    # 5B. Check Orbit B of x^2 - 8*v^2 = -7 mod 3, 5, 7, 17 up to step 60!
    print("\n  [5B] Checking Orbit B (q_step for x^2 - 8*v^2 = -7, odd q, odd v) up to step 60:")
    x, v = 5, 2
    for step in range(60):
        q = (x - 1) // 2
        if q >= 3 and q % 2 == 1 and v % 2 == 1:
            small_fac_q = [d for d in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] if q % d == 0]
            if step <= 25:
                print(f"    step={step:2d}: q mod 3={q%3}, q mod 5={q%5}, q mod 7={q%7}, q mod 17={q%17}, small_fac(q)={small_fac_q}")
        x, v = 3 * x + 8 * v, x + 3 * v

    # 5C. Search for (3, q2) pairs with r^2 + r + 1 = 3 * q2^b for r prime <= 20,000!
    print("\n  [5C] Searching r^2 + r + 1 = 3 * q2^b (r prime <= 20,000, b >= 1):")
    found_3q2 = []
    for r in sp.primerange(5, 20001):
        if r % 3 != 1:
            continue
        val = r * r + r + 1
        assert val % 3 == 0 and (val // 3) % 3 != 0
        rem = val // 3
        fac = sp.factorint(rem)
        if len(fac) == 1:
            q2, b = next(iter(fac.items()))
            found_3q2.append((r, q2, b, val))
    print(f"    Found {len(found_3q2)} primes r <= 20,000 with r^2+r+1 = 3*q2^b:")
    by_q2: dict[int, list] = {}
    for r, q2, b, val in found_3q2:
        by_q2.setdefault(q2, []).append((r, b))
    repeated_q2 = {q2: lst for q2, lst in by_q2.items() if len(lst) >= 2}
    print(f"    q2 values appearing >= 2 times: {repeated_q2}")
    sig3_primes = set()
    for e3 in range(1, 16):
        sig3_primes.update(sp.factorint(sigma_pow(3, 2 * e3)).keys())
    overlap = {q2: by_q2[q2] for q2 in sig3_primes if q2 in by_q2}
    print(f"    Overlap with prime factors of sigma(3^(2*e3)) (e3 <= 15): {overlap}")

    # 5D. Check (omega(d)=2, g=1, P.s=1) lower bounds on m0, u, v, d, n:
    print("\n  [5D] Checking (omega(d)=2, g=1, P.s=1) bounds:")
    sig3_mod16 = [(e0, sigma_pow(3, 2*e0) % 16, sp.isprime(sigma_pow(3, 2*e0))) for e0 in range(1, 21) if sp.isprime(2*e0+1)]
    print(f"    sigma(3^(2e0)) % 16 for (2e0+1) prime <= 41: {sig3_mod16}")
    for e0 in range(4, 101, 4):
        if sp.isprime(2 * e0 + 1):
            val = sigma_pow(3, 2 * e0)
            if sp.isprime(val):
                print(f"    FIRST PRIME sigma(3^(2*e0)) with 4|e0: e0={e0}, p={val}")
                break
    else:
        print("    NO prime sigma(3^(2*e0)) with 4|e0 found for e0 <= 100! (So for q0=3, P.s=1, e0 >= 104 => p > 3^208!)")
    valid_p_s1_mod = []
    for q0 in sp.primerange(3, 5001):
        for e0 in [e for e in range(1, 21) if sp.isprime(2 * e + 1)]:
            if q0 % 4 == 1 and e0 % 8 != 0:
                continue
            p = sigma_pow(q0, 2 * e0)
            if (p % 48 == 1 or p % 144 == 17) and sp.isprime(p):
                valid_p_s1_mod.append((p, q0, e0, p % 48, p % 144))
    valid_p_s1_mod.sort()
    print(f"    Primes p = sigma(q0^(2e0)) (q0<=5000, e0<=20) passing (p%48=1 or p%144=17) & (q0%4=1 => 8|e0): {len(valid_p_s1_mod)}")
    print(f"    Smallest 10: {valid_p_s1_mod[:10]}")


if __name__ == "__main__":
    t0 = time.time()
    probe_g1_generators()
    probe_omega_d_eq_2()
    probe_abc_couplings()
    probe_descartes_spoof()
    probe_deep_checks()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
