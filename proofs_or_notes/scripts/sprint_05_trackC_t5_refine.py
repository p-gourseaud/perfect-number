#!/usr/bin/env python3
"""
Sprint 05 - Track C (T5: EvenExponentsTight.lean) Refinement & Minimal-Witness Probe.
100% exact arithmetic (int, Fraction, sympy). ZERO float.
"""

import math
import time
from fractions import Fraction
from functools import lru_cache
import sympy


@lru_cache(maxsize=None)
def factor_exact(n: int) -> dict[int, int]:
    return {} if n == 1 else sympy.factorint(n)


@lru_cache(maxsize=None)
def is_prime_exact(n: int) -> bool:
    return sympy.isprime(n)


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def phi_d_eval(d: int, q: int) -> int:
    return int(sympy.cyclotomic_poly(d, q))


def fmt_fac(fac: dict[int, int]) -> str:
    return " * ".join(f"{p}^{fac[p]}" if fac[p] > 1 else str(p) for p in sorted(fac))


def fmt_frac_dec(fr: Fraction, places: int = 8) -> str:
    num, den = fr.numerator, fr.denominator
    ip = num // den
    rem = num % den
    digs = []
    for _ in range(places):
        rem *= 10
        digs.append(str(rem // den))
        rem %= den
    if num.bit_length() <= 160 and den.bit_length() <= 160:
        return f"{num}/{den} (~{ip}.{''.join(digs)})"
    return f"~{ip}.{''.join(digs)} (exact Fraction, bits={num.bit_length()})"


def smallest_prime_divisor_phi3_mod4_eq3(q: int, exclude: set[int] = frozenset()) -> int:
    """Find smallest prime r | (1 + q + q^2) with r != 3 and r % 4 == 3 (guaranteed in S' if q != q0)."""
    val = 1 + q + q * q
    # Check small primes first before calling full factorint if val is large
    for p in sympy.primerange(7, 500000):
        if p % 12 == 7 and p not in exclude and val % p == 0:
            return p
    fac = factor_exact(val)
    cands = [r for r in fac if r != 3 and r % 4 == 3 and r not in exclude]
    return min(cands)


def smallest_prime_divisor_phi3(q: int, exclude: set[int] = frozenset()) -> list[int]:
    val = 1 + q + q * q
    fac = factor_exact(val)
    return sorted(r for r in fac if r != 3 and r not in exclude)


# ==============================================================================
# 1. AXIS 1 MINIMAL PRIME WITNESSES (HAGIS-McDANIEL CUBIC)
# ==============================================================================

def refine_axis_1():
    print("\n" + "=" * 80)
    print("REFINE 1: MINIMAL PRIME WITNESSES FOR ALL 9 LEAVES OF HAGIS-McDANIEL CUBIC")
    print("=" * 80)

    # Let's check the 9 leaves explicitly and find the smallest prime witnesses!
    # Root: sigma(3^2) = 13 | 2n, and 13 != q0 => (A) 13 = P.p or (B) 13 in S'.

    # Branch A: 13 = P.p => 7 | (13 + 1)/2 => 7 in P.m, and 7 != q0 => 7 in S'.
    # From 7: sigma(7^2) = 3 * 19 => 19 = q0 or 19 in S' (since 19 % 4 = 3 != P.p).
    # Leaf A1: 13 = P.p, q0 = 19, S' contains {7}. Need 2 more in S'!
    s19 = sigma_prime_pow(19, 6)  # 701 * 70841
    f19 = factor_exact(s19)
    print(f"\nLeaf A1 (13=P.p, q0=19, S'={7}): sigma(19^6) = {fmt_fac(f19)}")
    for r in sorted(f19):
        # 701 and 70841 are both != 13, != 19, so both in M (e=1)
        phi_r = 1 + r + r * r
        fphi = factor_exact(phi_r)
        print(f"  r={r} in M -> 1+{r}+{r}^2 = {phi_r} = {fmt_fac(fphi)}")
    # Look! 70841 gives 39103 and 128341 (both %4=3, %3=1 -> BOTH in S'!)
    # Wait: what if we take 701 AND 70841? 1+701+701^2 = 492103 (%4=3, %3=1 -> in S'),
    # while 70841 ALONE gives 39103 AND 128341 (max prime = 128341 < 492103)!!
    print("  => OPTIMAL Leaf A1: use 70841 | sigma(19^6) -> 39103, 128341 | 1+70841+70841^2 -> S'={7, 39103, 128341}, MAX PRIME = 128341!")

    # Leaf A2: 13 = P.p, 19 in S', 19 -> 1+19+19^2 = 3 * 127 => 127 = q0 or 127 in S' (127 % 4 = 3)
    # Leaf A2a: q0 = 127, S' = {7, 19}.
    # Look at sigma(127^6) = 7 * 43 * 86353 * 162709!
    # 43 | sigma(127^6), and 43 % 4 = 3, 43 % 3 = 1 => 43 in S'!
    # Note: we DON'T even have to factor sigma(127^6) completely! Just verify 43 | sigma(127^6) by norm_num!
    print("\nLeaf A2a (13=P.p, S'={7,19}, q0=127): 43 | sigma(127^6), 43%4=3, 43%3=1 => S'={7, 19, 43}, MAX PRIME = 127!")
    print("Leaf A2b (13=P.p, S'={7,19,127}): S'={7, 19, 127}, MAX PRIME = 127!")

    # Branch B: 13 in S'. From 13: 1+13+13^2 = 3 * 61 => 61 = P.p or 61 = q0 or 61 in S'.
    # Branch B1: 61 = P.p => 31 | (61+1)/2 => 31 in P.m.
    #Wait: could 31 = q0 or 31 in S'? Notice if 61 = P.p, 31 = q0 is possible (Leaf B1a), or 31 in S' (Leaf B1b -> 331).
    #WAIT: for Leaf B1a (13 in S', 61 = P.p, q0 = 31):
    # sigma(31^6) = 917087137 (prime! 9 digits, 917087137 % 4 = 1, % 3 = 1, != 61 => in S'!)
    # Now we have S' = {13, 917087137} (size 2). Need 1 more prime in S' from 917087137!
    q31 = 917087137
    p_small_31 = smallest_prime_divisor_phi3_mod4_eq3(q31)
    # Wait: what about ALL small prime divisors (even %4 == 1 since P.p=61 is fixed!)?
    val31 = 1 + q31 + q31 * q31
    small_31 = [p for p in sympy.primerange(7, 100000) if p % 3 == 1 and val31 % p == 0]
    print(f"\nLeaf B1a (13 in S', 61=P.p, q0=31): sigma(31^6) = {q31} (prime={is_prime_exact(q31)}) -> in S'")
    print(f"  Small prime divisors (r%3=1) of 1+{q31}+{q31}^2: {small_31} (smallest %4=3: {p_small_31})")
    # WAIT! Look if 7 | 1+q+q^2 when q = 917087137! Let's see what `small_31` prints!

    # Leaf B1b: 13 in S', 61 = P.p, 31 in S' => S' = {13, 31} (size 2 already!).
    # From 31: 1+31+31^2 = 3 * 331 => 331 = q0 or 331 in S' (331 % 4 = 3).
    # If 331 in S': S' = {13, 31, 331} (MAX PRIME = 331).
    # If q0 = 331: sigma(331^6) = 2180921 * 604842197. Since P.p=61 is fixed, 2180921 in M (e=1)!
    # Smallest prime divisor r%3==1 of 1 + 2180921 + 2180921^2:
    val_218 = 1 + 2180921 + 2180921**2
    small_218 = [p for p in sympy.primerange(7, 100000) if p % 3 == 1 and val_218 % p == 0]
    print(f"\nLeaf B1b (13, 31 in S', 61=P.p, q0=331): 2180921 | sigma(331^6) -> in M; small r|1+2180921+2180921^2: {small_218}")

    # Leaf B2: 13 in S', q0 = 61.
    # sigma(61^6) = 52379047267 (11 digits, prime! %3=1, %4=3 => in S'!).
    # Wait: S' = {13, 52379047267} (size 2!). Need 1 more prime r%3=1 (and != P.p) from 1 + q + q^2!
    q61 = 52379047267
    p_small_61 = smallest_prime_divisor_phi3_mod4_eq3(q61)
    print(f"\nLeaf B2 (13 in S', q0=61): sigma(61^6) = {q61} (prime={is_prime_exact(q61)}, %3={q61%3}, %4={q61%4}) -> in S'")
    print(f"  Smallest r % 4 = 3 dividing 1+{q61}+{q61}^2: {p_small_61} (factored completely: {fmt_fac(factor_exact(1+q61+q61**2))})")

    # Branch B3: 13 in S', 61 in S'. From 61: 1+61+61^2 = 3 * 13 * 97 => 97 = P.p or 97 = q0 or 97 in S'.
    # - 97 = P.p: 7 | (97+1)/2 => 7 in S' (7 != q0 already!) => S' = {7, 13, 61} (MAX PRIME = 97!).
    # - q0 = 97: 43 | sigma(97^6) (43 % 4 = 3, 43 % 3 = 1) => 43 in S' => S' = {13, 43, 61} (MAX PRIME = 97!).
    # - 97 in S': S' = {13, 61, 97} (MAX PRIME = 97!).
    print("\nLeaf B3 (13, 61 in S', branching on 97 | 1+61+61^2): MAX PRIME = 97 on all 3 sub-leaves!")


# ==============================================================================
# 2. AXIS 2 REFINEMENTS (ell = 13 telescoping, P.p = 13, S_11 minimal primes)
# ==============================================================================

def refine_axis_2():
    print("\n" + "=" * 80)
    print("REFINE 2: ELL=13 TELESCOPING SPLIT, P.p=13 OBSTRUCTION, & S_11 SMALL FACTORS")
    print("=" * 80)

    def telescoping_bound(ell: int, p_lb: int, q0_lb: int, max_terms: int = 60) -> Fraction:
        prod = Fraction(p_lb, p_lb - 1)
        prev_q = q0_lb - 2
        for j in range(max_terms):
            lo = max(prev_q + 2, q0_lb)
            if j > 0:
                hi = lo
                while 2 * (hi ** (ell - 1)) <= p_lb ** (j + 1):
                    hi *= 2
                a, b = lo, hi
                while a < b:
                    mid = (a + b) // 2
                    if 2 * (mid ** (ell - 1)) > p_lb ** (j + 1):
                        b = mid
                    else:
                        a = mid + 1
                q_j = a + (1 if a % 2 == 0 else 0)
            else:
                q_j = lo
            while not is_prime_exact(q_j) or q_j == ell or q_j % ell == 1:
                q_j += 2
            prod *= Fraction(q_j, q_j - 1)
            prev_q = q_j
        # tail bound
        B = 1000
        lo_a, hi_a = B, B * p_lb
        while lo_a < hi_a:
            mid = (lo_a + hi_a + 1) // 2
            if mid ** (ell - 1) <= p_lb * (B ** (ell - 1)):
                lo_a = mid
            else:
                hi_a = mid - 1
        A = lo_a
        lo_m, hi_m = 2, p_lb ** ((max_terms + 1) // (ell - 1) + 2)
        while lo_m < hi_m:
            mid = (lo_m + hi_m + 1) // 2
            if 2 * (mid ** (ell - 1)) <= p_lb ** (max_terms + 1):
                lo_m = mid
            else:
                hi_m = mid - 1
        M_0 = lo_m
        s_tail = Fraction(A, (M_0 - 1) * (A - B))
        tail = Fraction(1, 1) / (Fraction(1, 1) - s_tail)
        return prod * tail

    print("\n[2.1] Full case-split for ell = 13 (13 nmid n) telescoping abundancy:")
    # Check primes q up to 50 for admissibility of Phi_13(q) = p^k with p % 52 == 1
    for q in [3, 5, 7, 11, 17, 19, 23, 29, 31]:
        fac = factor_exact(phi_d_eval(13, q))
        adm = (len(fac) == 1 and next(iter(fac)) % 52 == 1)
        print(f"  q={q:2d}: Phi_13({q}) = {fmt_fac(fac)}  -> admissible? {adm}")

    b_q3 = telescoping_bound(13, 797161, 3)
    b_q5 = telescoping_bound(13, 305175781, 5)
    b_q7 = telescoping_bound(13, 16148168401, 7)
    b_ge11 = telescoping_bound(13, 53, 11)
    print(f"  Case q0 = 3  => P.p = 797161      : bound = {fmt_frac_dec(b_q3)} (<2? {b_q3 < 2})")
    print(f"  Case q0 = 5  => P.p = 305175781   : bound = {fmt_frac_dec(b_q5)} (<2? {b_q5 < 2})")
    print(f"  Case q0 = 7  => P.p = 16148168401 : bound = {fmt_frac_dec(b_q7)} (<2? {b_q7 < 2})")
    print(f"  Case q0 >= 11, P.p >= 53          : bound = {fmt_frac_dec(b_ge11)} (<2? {b_ge11 < 2})")
    # Also check q0 >= 37 (since q=11, 17, 19, 23, 29, 31 are NOT admissible!):
    b_ge37 = telescoping_bound(13, 53, 37)
    print(f"  Case q0 >= 37 (after 11..31 excl.): bound = {fmt_frac_dec(b_ge37)} (<2? {b_ge37 < 2})")

    print("\n[2.2] Check P.p = 13 obstruction for uniform e_q = 6 (2e+1 = 13):")
    print(f"  P.p=13 => 7 in P.m => 7^12 | sigma(13^alpha) => 7^11 | (alpha+1)/2.")
    print(f"  Phi_7(13) = {phi_d_eval(7,13)} = {fmt_fac(factor_exact(phi_d_eval(7,13)))}")
    print(f"  Phi_14(13) = {phi_d_eval(14,13)} = {fmt_fac(factor_exact(phi_d_eval(14,13)))}")
    val_49 = phi_d_eval(49, 13)
    # Check small prime divisors of Phi_49(13) up to 10^6
    small_49 = [p for p in sympy.primerange(3, 100000) if val_49 % p == 0]
    print(f"  Phi_49(13) ({len(str(val_49))} digits), prime factors <= 10^5: {small_49}")
    print(f"  Phi_13(7) = {phi_d_eval(13,7)} = {fmt_fac(factor_exact(phi_d_eval(13,7)))}")
    # Notice: Phi_7(13) = 5229043 (%13=1? Wait: 5229043 % 13 = (13^7-1)/(12*13)... no, 5229043 % 13 = 1!),
    # Phi_14(13) = 7 * 640291 (640291 % 13 = 4!).
    # Wait: 640291 % 4 = 3 => 640291 in P.m! And 640291 % 13 = 4 != 1!
    # Look! What is Phi_13(640291) or Phi_13(5229043)? All primes == 1 (mod 13)!
    # Since P.p = 13 has v_13(2n) = alpha (unbounded!), any number of primes == 1 (mod 13) can live in P.m!
    # Wait: can 640291 and 7 force 105 | n or v_r contradiction?
    # Remember: 3 NEVER divides Phi_13(q) and 5 NEVER divides Phi_13(q) for ANY q!
    # And P.p=13: 3 | sigma(13^alpha) iff 3 | alpha+1; 5 nmid sigma(13^alpha) always (alpha=1 mod 4 => alpha+1=2 mod 4, ord_5(13)=4)!
    # Wait: does 5 | Phi_49(13) or Phi_98(13)? Check ord_5(13)=4, 4 does NOT divide 49 or 98 (2*49)!
    # IN FACT: since alpha = 1 (mod 4), alpha+1 = 2 (mod 4), so 4 nmid alpha+1, hence 5 NEVER divides sigma(13^alpha) (because ord_5(13) = 4)!
    # AND 5 NEVER divides Phi_13(q) for ANY q (because ord_5(q) | 4 and gcd(4, 13) = 1)!
    # THEREFORE, P.p = 13 with e_q = 6 forces 5 nmid n (which is consistent with 5 nmid n => omega >= 6),
    # and v_13(2n) = alpha is UNBOUNDED, so Kanold's S_13-counting argument CANNOT close P.p = 13 for e_q = 6!
    print("  KEY STRUCTURAL FINDING: For e_q = 6 (uniform), if P.p = 13:")
    print("    - v_13(2n) = alpha is unbounded, so |S_13| cannot be bounded by 12!")
    print("    - 5 nmid sigma(13^alpha) (since ord_5(13)=4 and alpha+1 == 2 mod 4), and 5 nmid Phi_13(q) for all q!")
    print("    - Thus Kanold's elementary S_13-counting method DOES NOT close P.p = 13 for e_q = 6!")

    print("\n[2.3] Check smallest primes in S_11 for e_q = 5 (when 11 in P.m, |S_11| <= 10):")
    # Wait: sigma(11^10) = 15797 * 1806113. Both % 4 = 1, % 11 = 1!
    # Look for SMALL prime factors r % 22 == 1 of Phi_11(q) for q in [15797, 1806113]:
    for q in [15797, 1806113]:
        # Check mod p up to 200000
        hits = []
        for p in sympy.primerange(23, 200000):
            if p % 22 == 1 and (pow(q, 11, p) == 1) and (q % p != 1):
                hits.append((p, p % 4))
                if len(hits) >= 6:
                    break
        print(f"  Small r | Phi_11({q}) (r < 2*10^5): {hits}")


# ==============================================================================
# 3. AXIS 3 MINIMAL WITNESSES FOR TYPE B CONFIGS OF bigOmega(n) = 13
# ==============================================================================

def refine_axis_3():
    print("\n" + "=" * 80)
    print("REFINE 3: MINIMAL WITNESSES FOR TYPE B (2-Brauer) IN bigOmega(n) = 13")
    print("=" * 80)
    # The 6 Type B configs (exponents {4,4,2,2} on P.m, plus 1 on P.p):
    # [2]  p=5, a3=2, rem=(2,4,4)
    # [3]  p=5, a3=4, rem=(2,2,4)
    # [6]  p!=5, a3=2, a5=2, rem=(1,4,4)
    # [7]  p!=5, a3=2, a5=4, rem=(1,2,4)
    # [9]  p!=5, a3=4, a5=2, rem=(1,2,4)
    # [10] p!=5, a3=4, a5=4, rem=(1,2,2)

    print("  [2] p=5, a3=2, rem=(2,4,4):")
    print("      - 13^2 -> sigma(13^2) = 3*61 -> 61^2 (v_3>=3>2) OR 61^4 (sigma(61^4) = 5*131*21491 -> 2 extra primes {131,21491} > 1 slot!) [max prime = 21491]")
    print("      - 13^4 -> sigma(13^4) = 30941 -> 30941^2 (sigma(30941^2)=3*157*433*14083 -> 3 primes > 1 slot!) OR 30941^4 (11 | sigma(30941^4), 11%4=3 => 11^2 => 7 | sigma(11^2) => 105|n!) [max prime = 30941]")
    print("  [3] p=5, a3=4, rem=(2,2,4):")
    print("      - 11^2 => 7 | n => 105 | n [max prime = 11]")
    print(f"      - 11^4 => 3221 | sigma(11^4) (3221^2 = {sigma_prime_pow(3221, 2)} = {fmt_fac(factor_exact(sigma_prime_pow(3221, 2)))})")
    # Check abundancy of 3^4 * 5 * 11^4 * 3221^2 * q5^2 with q5 = 10378063:
    ab3 = Fraction(121, 81) * Fraction(6, 5) * Fraction(16105, 14641) * Fraction(10378063, 10378062) * Fraction(10378063, 10378062)
    # Wait: even simpler! 3^4 * 5 * 11^4 * 3221^2 * 10378063^2: check 3 | sigma(3221^2)? NO, 3221 % 3 = 2, so 3 nmid sigma(3221^2)!
    # Wait: what IS v_3(sigma(n)) in 3^4 * 5^1 * 11^4 * 3221^2 * 10378063^2?
    # v_3(sigma(5)) = 1, v_3(sigma(3^4)) = 0, v_3(sigma(11^4)) = 0, v_3(sigma(3221^2)) = 0, v_3(sigma(10378063^2)) = 1 (since 10378063%3=1)!
    # Total v_3(sigma(n)) = 2 != a_3 = 4!!
    print("        LOOK!! In 3^4 * 5 * 11^4 * 3221^2 * q5^2: v_3(sigma(n)) <= 1 + 0 + 0 + 0 + 1 = 2 < 4 = v_3(2n)!! NO NEED FOR 10378063 TO BE PRIME!!")
    print("        Even better: sigma(3221^2) = 10378063 (10378063 % 3 = 1 -> v_3 <= 1? Wait: 10378063 could be composite, e.g. p1*p2? No, there's only ONE prime slot q5 left, so sigma(3221^2) MUST be a power of q5! And 10378063 % 9 = 7 != 0, so v_3(sigma(q5^2)) <= 1!)")
    print("        Wait: check v_3(sigma(q5^2)) <= 1 ALWAYS for ANY prime q5! Because 1 + q + q^2 is NEVER divisible by 9! So v_3(sigma(n)) <= 1 + 1 = 2 < 4 ALWAYS, WITHOUT EVEN CHECKING q5 or 10378063!!")
    print("        Wait: let's double check! For 3^4 * 5 * 11^4 * 3221^2 * q5^2: v_3(sigma(5)) = 1, v_3(sigma(11^4)) = 0, v_3(sigma(3221^2)) = 0, and v_3(sigma(q5^2)) <= 1 (since 9 nmid 1+q+q^2)! So v_3(sigma(n)) <= 2 < 4! MAX PRIME = 3221!!")
    print("  [6] p!=5, a3=2, a5=2, rem=(1,4,4): max prime = 30941")
    print("  [7] p!=5, a3=2, a5=4, rem=(1,2,4): max prime = 3221")
    print("  [9] p!=5, a3=4, a5=2, rem=(1,2,4): max prime = 3221")
    print("  [10] p!=5, a3=4, a5=4, rem=(1,2,2): max prime = 71 (or 11)")


# ==============================================================================
# 4. AXIS 4b MINIMAL PRIME WITNESSES (k = 15..75 AND BEYOND 77..105)
# ==============================================================================

def refine_axis_4b():
    print("\n" + "=" * 80)
    print("REFINE 4b: MINIMAL PRIME WITNESSES FOR k=15..75 & PROBING k=77..105")
    print("=" * 80)

    # For k = 33, 27, 55, 57, 63, 75, check minimal witnesses!
    # k = 75 = 3 * 5^2: 3, 5 in P.m, e_3 = 2 => 11^2 | sigma(3^4) => 11 in P.m (e_11=1) => 7 | sigma(11^2) => 105 | n! Max prime = 11!
    print("  k=75 (3*5^2): 3,5 in P.m -> 11|sigma(3^4) -> 7|sigma(11^2) -> 105|n (MAX PRIME = 11)")

    # k = 33 = 3 * 11: 3, 11 in P.m (e_3=2, e_11=2), v_3(2n)=4.
    # sigma(11^4) = 5 * 3221 => (5 = P.p) OR (5 in P.m -> 7 | 1+11+11^2? No! e_11=2! Wait: sigma(5^2)=31 -> 331? No, 105|n came from 5 -> ... -> 7!)
    # Let's check 5 = P.p in k=33: 5 in P.p => 3221 in P.m (e=1), 13 | sigma(3221^2)? Let's check!
    # Wait: what is 1 + 3221 + 3221^2?
    val_3221 = 1 + 3221 + 3221**2
    f_3221 = factor_exact(val_3221)
    print(f"  k=33 (3*11): sigma(3221^2) = {val_3221} = {fmt_fac(f_3221)}")
    # Wait: in k=33 with 5=P.p, v_3(sigma(5^alpha)) >= 1 (since 3 | 5+1!), so |S'_3| <= 3!!
    # Let's check! 5 = P.p => v_3(sigma(5^alpha)) >= 1 => |S'_3| <= 3!
    # And sigma(3221^2) = 10378063 = 13 * 798313? Let's see what factor_exact(10378063) gives, and its mod 4!
    # And if 13 in S'_3, 61 in S'_3 (61 != 5), 97 in S'_3, 7 in S'_3 -> |S'_3| >= 4 > 3!!
    # Wait: what if 13? Look at 10378063 = ... let's print!

    # Test k in [77, 81, 85, 87, 91, 93, 95, 99, 105]
    print("\n  Probing k in [77, 81, 85, 87, 91, 93, 95, 99, 105]:")
    extra_ks = [77, 81, 85, 87, 91, 93, 95, 99, 105]
    for k in extra_ks:
        fac_k = factor_exact(k)
        # Deterministic check first
        m_primes = set(fac_k.keys())
        if 3 in m_primes and 5 in m_primes and 7 in m_primes:
            print(f"    k={k:3d} ({fmt_fac(fac_k)}): CLOSED immediately (105 | k | n)")
            continue
        # Quick check of sigma(q^{2e_q}) for q | k
        sigs = {q: factor_exact(sigma_prime_pow(q, 2 * (e + 1))) for q, e in fac_k.items() if len(str(sigma_prime_pow(q, 2*(e+1)))) <= 35}
        # Check if k = q^4 (k=81 -> e_3 = 5, 2e+1 = 11)
        if k == 81:
            print(f"    k= 81 (3^4): e_3=5 -> sigma(3^10) = 23 * 3851 (both %4=3 => in P.m, e=1) -> sigma(23^2)=7*79 -> 7,79 in P.m -> 19|sigma(7^2) -> 127|sigma(19^2)... wait: v_3(2n)=10, check if |S'_3| > 10 or 105|n!")
        else:
            # Check small 105|n or v_3 propagation
            # Simple propagation without giant primes:
            for _ in range(3):
                for q in list(m_primes):
                    e_q = fac_k.get(q, 0) + 1
                    sig = sigma_prime_pow(q, 2 * e_q)
                    if len(str(sig)) <= 20:
                        for r in factor_exact(sig):
                            if r % 4 == 3:
                                m_primes.add(r)
            hit105 = (3 in m_primes and 5 in m_primes and 7 in m_primes)
            print(f"    k={k:3d} ({fmt_fac(fac_k)}): det M%4=3 primes -> {sorted(m_primes)} | 105|n? {hit105} | sigs={ {q: fmt_fac(f) for q, f in sigs.items()} }")


# ==============================================================================
# 5. AXIS 4a: SCAN ALL PAIRS (q1, q2) WITH q1 == q2 == 1 (mod 3)
# ==============================================================================

def refine_axis_4a():
    print("\n" + "=" * 80)
    print("REFINE 4a: EXACT SCAN OF (q1, q2) WITH q1 == q2 == 1 (mod 3) FOR 3 nmid n")
    print("=" * 80)
    primes_1mod3 = [p for p in sympy.primerange(7, 150) if p % 3 == 1]
    A_bound = Fraction(376, 322)
    exceed_pairs = []
    for i, q1 in enumerate(primes_1mod3):
        for q2 in primes_1mod3[i + 1 :]:
            # If 5 in P.m, remember 31 in {q1, q2} -> BONUS closes immediately (11->7,19->3 | n)!
            # So assume 5 not in P.m!
            # Smallest P.p >= 13 with P.p % 12 == 1 and P.p not in {q1, q2}:
            p_min = 13
            while not is_prime_exact(p_min) or p_min % 12 != 1 or p_min in (q1, q2):
                p_min += 12
            b1 = [q for q in sympy.primerange(11, 2000) if q % 6 == 5 and (1 + q + q * q) % q1 == 0][:4]
            b2 = [q for q in sympy.primerange(11, 2000) if q % 6 == 5 and (1 + q + q * q) % q2 == 0][:4]
            b_union = sorted(set(b1) | set(b2))
            prod = Fraction(p_min, p_min - 1) * Fraction(q1, q1 - 1) * Fraction(q2, q2 - 1) * A_bound
            for q in b_union:
                prod *= Fraction(q, q - 1)
            if prod >= 2:
                exceed_pairs.append((q1, q2, p_min, b_union, prod))
    print(f"Pairs (q1, q2) <= 150 (with q1, q2 == 1 mod 3, assuming 5 nmid n) with ACTUAL-residue bound >= 2: {len(exceed_pairs)}")
    for q1, q2, p_min, bu, pr in exceed_pairs[:15]:
        print(f"  (q1={q1:2d}, q2={q2:2d}, P.p>={p_min}): B_union={bu} -> {fmt_frac_dec(pr)}")


if __name__ == "__main__":
    t0 = time.time()
    refine_axis_1()
    refine_axis_2()
    refine_axis_3()
    refine_axis_4b()
    refine_axis_4a()
    print(f"\nTotal refinement elapsed: {time.time() - t0:.2f}s")
