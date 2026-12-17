#!/usr/bin/env python3
"""
Sprint 03 Track B — Task T3 Verification Script (for math-strategist's STRATEGIST_T3.md plan).
Strictly exact arithmetic (int, fractions.Fraction, sympy). NO float for any verdict.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp


def sigma_pow(q: int, e: int) -> int:
    return (q ** (e + 1) - 1) // (q - 1)


def phi5(r: int) -> int:
    return r**4 + r**3 + r**2 + r + 1


# =============================================================================
# PART 1: PAIRS (q1, q2) IN alpha = 1 AND omega(d) = 2
# =============================================================================

def verify_pairs_omega2():
    print("=" * 88)
    print("PART 1: PAIRS (q1, q2) IN alpha = 1 AND omega(d) = 2")
    print("=" * 88)

    # 1A. 3^(2k+1) % q != 1 for q in {7, 17, 19, 29, 31} and 5^(2k+1) % q != 1 for q in {7, 13, 17, 23, 29}
    for q in [7, 17, 19, 29, 31]:
        hits = [k for k in range(501) if pow(3, 2 * k + 1, q) == 1]
        assert not hits, f"Counterexample 3^(2k+1) ≡ 1 mod {q}: k={hits[0]}"
        # Also verify multiplicative order of 3 mod q is even!
        ord3 = sp.n_order(3, q)
        assert ord3 % 2 == 0
        print(f"  [PASS] 3^(2k+1) % {q:2d} != 1 for 0<=k<=500 (ord_{q}(3) = {ord3}, even -> holds for ALL k >= 0)")

    for q in [7, 13, 17, 23, 29]:
        hits = [k for k in range(501) if pow(5, 2 * k + 1, q) == 1]
        assert not hits, f"Counterexample 5^(2k+1) ≡ 1 mod {q}: k={hits[0]}"
        ord5 = sp.n_order(5, q)
        assert ord5 % 2 == 0
        print(f"  [PASS] 5^(2k+1) % {q:2d} != 1 for 0<=k<=500 (ord_{q}(5) = {ord5}, even -> holds for ALL k >= 0)")

    # 1B. Check equivalence: (exists k >= 0, 3^(2k+1) % q = 1) <-> q % 12 in {1, 11} for 5 <= q <= 5000 prime!
    print("\n  [1B] Testing (exists k >= 0, 3^(2k+1) % q = 1) <-> q % 12 in {1, 11} on 5 <= q <= 5000 prime:")
    imp_left_to_right_failures = []
    imp_right_to_left_failures = []
    for q in sp.primerange(5, 5001):
        ord3 = sp.n_order(3, q)
        exists_odd_k = (ord3 % 2 == 1)  # 3^(2k+1) ≡ 1 mod q <=> ord_q(3) | 2k+1 <=> ord_q(3) is odd!
        mod12_ok = (q % 12 in (1, 11))
        if exists_odd_k and not mod12_ok:
            imp_left_to_right_failures.append((q, q % 12, ord3))
        if mod12_ok and not exists_odd_k:
            imp_right_to_left_failures.append((q, q % 12, ord3))
    print(f"    (->) failures: {imp_left_to_right_failures}")
    print(f"    (<-) failures count: {len(imp_right_to_left_failures)} | first 15: {imp_right_to_left_failures[:15]}")
    # Notice! For q % 12 == 11, (<-) ALWAYS holds? Let's check!
    mod11_failures = [x for x in imp_right_to_left_failures if x[1] == 11]
    mod1_failures = [x for x in imp_right_to_left_failures if x[1] == 1]
    print(f"    Specifically: failures with q % 12 == 11: {mod11_failures} | with q % 12 == 1: {len(mod1_failures)} (smallest: {mod1_failures[:5]})")

    # 1C. Check (3, 11): for all prime 5 <= r <= 5000, r != 11:
    # 3 ∤ Phi_5(r), Phi_5(r) != 11^k, and (2*r^2+r)^2 < 4*Phi_5(r) < (2*r^2+r+1)^2
    print("\n  [1C] Checking (3, 11) obstruction on prime 5 <= r <= 5000 (r != 11):")
    for r in sp.primerange(5, 5001):
        if r == 11:
            assert phi5(r) % 3 != 0
            continue
        p5 = phi5(r)
        assert p5 % 3 != 0, f"3 | Phi_5({r})"
        # Check Phi_5(r) != 11^k
        rem = p5
        while rem % 11 == 0:
            rem //= 11
        assert rem > 1, f"Phi_5({r}) = 11^k!"
        # Check 4*Phi_5(r) strictly between squares
        lo = (2 * r * r + r) ** 2
        hi = (2 * r * r + r + 1) ** 2
        assert lo < 4 * p5 < hi
    print("  [PASS] For all prime 5 <= r <= 5000 (r != 11): 3 ∤ Phi_5(r), Phi_5(r) != 11^k, and (2r^2+r)^2 < 4*Phi_5(r) < (2r^2+r+1)^2.")
    # Also check exact algebraic proof that 3 ∤ Phi_5(r) for ALL r in Z:
    for mod3 in [0, 1, 2]:
        assert (mod3**4 + mod3**3 + mod3**2 + mod3 + 1) % 3 != 0
    print("  [PASS] For ALL n in Z, Phi_5(n) % 3 in {1, 2} (never 0).")

    # 1D. Check 11 | sigma(5^(2k)) => 71 | sigma(5^(2k)) and 19 | sigma(5^(2k)) => 31 * 829 | sigma(5^(2k)) for 1 <= k <= 500
    print("\n  [1D] Checking divisibility implications in sigma(5^(2k)) for 1 <= k <= 500:")
    cnt11, cnt19 = 0, 0
    for k in range(1, 501):
        # Use modular arithmetic for speed & exactness (5^1000 is small enough for int too!)
        s5 = sigma_pow(5, 2 * k)
        if s5 % 11 == 0:
            cnt11 += 1
            assert s5 % 71 == 0, f"11 | sigma(5^{2*k}) but 71 ∤"
        if s5 % 19 == 0:
            cnt19 += 1
            assert s5 % (31 * 829) == 0, f"19 | sigma(5^{2*k}) but 31*829 ∤"
    print(f"  [PASS] 11 | sigma(5^(2k)) => 71 | sigma(5^(2k)) ({cnt11} hits); 19 | sigma(5^(2k)) => 31*829 | sigma(5^(2k)) ({cnt19} hits) for 1<=k<=500.")

    # 1E. Check P.p % 8 and P.p % 24 under P.s = q1 (and P.s = q2, P.s = q1*q2):
    # Recall: P.p ≡ 1 (mod 4), P.p + 1 = 2 * P.s * P.v^2, P.v odd => P.v^2 ≡ 1 (mod 8)
    print("\n  [1E] Checking P.p % 8 and P.p % 24 congruences for P.s in {1, q1, q2, q1*q2}:")
    for s_mod8 in [1, 3, 5, 7]:
        for v_mod8 in [1, 3, 5, 7]:
            p_mod8 = (2 * s_mod8 * v_mod8 * v_mod8 - 1) % 8
            if s_mod8 % 4 == 1:
                assert p_mod8 == 1, f"s={s_mod8}, v={v_mod8} -> p%8={p_mod8}"
            else:
                assert p_mod8 == 5, f"s={s_mod8}, v={v_mod8} -> p%8={p_mod8}"
    # If s = 3 (and P.p > 3 prime): P.p + 1 = 6 * v^2 => P.p % 3 == 2 AND P.p % 8 == 5 => P.p % 24 == 5!
    for v_mod24 in range(1, 24, 2):
        p_mod24 = (6 * v_mod24 * v_mod24 - 1) % 24
        assert p_mod24 == 5
    print("  [PASS] (P.p % 8 = 1 <-> P.s % 4 = 1) and (P.s = 3 => P.p % 24 = 5) verified exhaustively mod 8 / mod 24.")


# =============================================================================
# PART 2: REGIME g = 1 (e0 = 1, 2 and general q0 <= 5000) & NUMERICAL IDENTITIES
# =============================================================================

def verify_g1_and_constants():
    print("\n" + "=" * 88)
    print("PART 2: g = 1 (e0 = 1, 2, q0 <= 5000) & NUMERICAL CONSTANTS")
    print("=" * 88)

    # 2A. q0 % (2*e0 + 1) = 1 => ¬ Prime(sigma(q0^(2*e0))) for 3 <= q0 <= 500, 1 <= e0 <= 15
    for q0 in range(3, 501):
        for e0 in range(1, 16):
            if q0 % (2 * e0 + 1) == 1:
                s = sigma_pow(q0, 2 * e0)
                assert not sp.isprime(s), f"Counterexample q0={q0}, e0={e0}, sigma={s}"
    print("  [PASS] q0 % (2*e0+1) = 1 => ¬ Prime(sigma(q0^(2*e0))) for 3 <= q0 <= 500, 1 <= e0 <= 15.")

    # 2B. e0 = 1 (q0 <= 5000 prime): q0 % 3 = 1 => ¬ Prime(sigma(q0^2)); s=1 => q0 % 16 = 15
    for q0 in sp.primerange(3, 5001):
        s2 = sigma_pow(q0, 2)
        if q0 % 3 == 1:
            assert not sp.isprime(s2)
        if s2 % 16 == 1:
            assert q0 % 16 == 15
    print("  [PASS] e0 = 1 (q0 <= 5000 prime): q0%3=1 => ¬Prime(sigma(q0^2)), and sigma(q0^2)%16=1 => q0%16=15.")

    # 2C. e0 = 2 (q0 <= 5000 prime):
    # q0 % 5 = 1 => ¬ Prime(sigma(q0^4))
    # q0 % 8 = 3 => sigma(q0^4) % 16 = 9
    # q0 % 4 = 1 => sigma(q0^4) % 8 = 5
    # sigma(q0^4) % 16 = 1 => q0 % 8 = 7 (in fact q0 % 16 = 7 or 15? Check!)
    q0_e2_mod8_7_primes = []
    q0_e2_mod16_1_set = set()
    for q0 in sp.primerange(3, 5001):
        s4 = sigma_pow(q0, 4)
        if q0 % 5 == 1:
            assert not sp.isprime(s4)
        if q0 % 8 == 3:
            assert s4 % 16 == 9
        if q0 % 4 == 1:
            assert s4 % 8 == 5
        if s4 % 16 == 1:
            assert q0 % 8 == 7
            q0_e2_mod16_1_set.add(q0 % 16)
        if q0 % 8 == 7 and sp.isprime(s4):
            q0_e2_mod8_7_primes.append((q0, s4, s4 % 16, s4 % 48, s4 % 144))
    print(f"  [PASS] e0 = 2 (q0 <= 5000 prime): q0%5=1 => ¬Prime, q0%8=3 => mod 16=9, q0%4=1 => mod 8=5, mod 16=1 => q0%8=7 (q0%16 in {sorted(q0_e2_mod16_1_set)}).")
    print(f"    Primes q0 <= 5000 with q0%8=7 and sigma(q0^4) prime: {len(q0_e2_mod8_7_primes)} (first 10: {q0_e2_mod8_7_primes[:10]})")
    # Note! Check if ANY of those pass (p % 48 == 1 or p % 144 == 17)!
    s1_mod_ok = [x for x in q0_e2_mod8_7_primes if x[3] == 1 or x[4] == 17]
    print(f"    Among those, passing (p%48=1 or p%144=17): {len(s1_mod_ok)} (first 5: {s1_mod_ok[:5]})")

    # 2D. Exact numerical identities
    assert 2475 == 15 * 3 * 5 * 11
    assert 3003 == 3 * 7 * 11 * 13
    assert 1616615 == 5 * 7 * 11 * 13 * 17 * 19
    assert 339**2 < 115831 <= 341**2
    assert 2 * 239**2 < 115831 < 2 * 241**2
    print("  [PASS] 2475=15*3*5*11, 3003=3*7*11*13, 1616615=5*7*11*13*17*19, 339^2 < 115831 <= 341^2, 2*239^2 < 115831 < 2*241^2.")


# =============================================================================
# PART 3: EXACT RATIONAL ABC & BAKER EXPONENT VERIFICATION
# =============================================================================

def verify_abc_exponents():
    print("\n" + "=" * 88)
    print("PART 3: EXACT RATIONAL CHECK OF ABC & BAKER EXPONENTS")
    print("=" * 88)

    # Let's check EVERY exponent symbolically in SymPy Rational!
    e0 = sp.Symbol("e0", integer=True, positive=True)

    # 3A. From LockCAlphaOneStrata:
    # q0^(4*e0 + 2) < K(eps)^2 * (g^3 * s)^(1 + eps) * q0^((2*e0 + 6)*(1 + eps))
    # Test various eps values:
    # (1) eps = 1/4:
    #   LHS*4 = 16*e0 + 8, RHS*4 = (2*e0 + 6)*5 = 10*e0 + 30 => diff = 6*e0 - 22!
    #   Check at e0 = 8: 6*8 - 22 = 26! Wait: for q0 >= 5, s=1, g=1, q0^26 >= 5^26 < K(1/4)^8!
    lhs_4 = 4 * (4 * e0 + 2)
    rhs_4 = 5 * (2 * e0 + 6)
    diff_4 = sp.simplify(lhs_4 - rhs_4)
    assert diff_4 == 6 * e0 - 22
    assert diff_4.subs(e0, 8) == 26
    # Wait: (q0^(4e0+2))^4 = K(1/4)^8 * (g^3*s)^5 * q0^(10e0+30) => q0^(6e0-22) < K(1/4)^8 * (g^3*s)^5!
    print(f"  [PASS] eps = 1/4: (4e0+2)*4 - (2e0+6)*5 = {diff_4} (at e0=8: 26, so 5^26 < K(1/4)^8 when g=s=1, q0>=5)")

    # (2) eps = 1/2? Wait: what gives 10*e0 - 30 and 46*e0 - 127 and 4*e0 - 18?
    # Let's solve!
    # (4*e0 + 2) - (2*e0 + 6)*(1 + eps) = (2 - 2*eps)*e0 - (4 + 6*eps):
    # - Multiply by D:
    #   eps = 1/6 (D = 6): (4e0+2)*6 - (2e0+6)*7 = 24e0+12 - 14e0-42 = 10*e0 - 30! (4 <= e0 => 10*4-30 = 10 > 0!)
    diff_6 = sp.simplify(6 * (4 * e0 + 2) - 7 * (2 * e0 + 6))
    assert diff_6 == 10 * e0 - 30
    assert diff_6.subs(e0, 4) == 10 > 0
    print(f"  [PASS] eps = 1/6: (4e0+2)*6 - (2e0+6)*7 = {diff_6} (at e0=4: 10 > 0, K(1/6)^12)")

    #   eps = 1/24 (D = 24): (4e0+2)*24 - (2e0+6)*25 = 96e0+48 - 50e0-150 = 46*e0 - 102?
    #   Wait: where does 46*e0 - 127 come from?!
    #   96e0 + 48 - (50e0 + 150) = 46*e0 - 102!
    #   Wait: why 46*e0 - 127? Look at 127 - 102 = 25 = 1 * 25!
    #   Aha! If R0 has q0^3 instead of q0^2, or (2*e0 + 7) instead of (2*e0 + 6), then (2*e0 + 7)*25 = 50*e0 + 175 => 48 - 175 = -127!!
    #   CHECK THAT! Why (2*e0 + 7)? Probably from (G*R0)^2 <= ... * q0^(2*e0 + 7) OR Baker 24^24 using omega(M) <= rad(M) + ...!
    #   Wait: in LockCAlphaOneStrata lines 1040-1056 (Baker at eps=1/24), look at:
    #   hb'24 < C2 * R0^26 (NOT R0^25!! Because 24^omega(M) <= B^B * radical(M) added +1 to the power of R0: 25 + 1 = 26!!).
    #   Wait: at eps = 1/24 with R0^26: (4e0+2)*24 - (2e0+6)*26 = 96e0+48 - 52e0-156 = 44*e0 - 108!
    #   Wait: what gives 46*e0 - 127 AND 22*(46*e0 - 102) - 625 = 1012*e0 - 2869?!
    #   Aha!! Look at BOTH:
    #   1) 46*e0 - 102 IS (4e0+2)*24 - (2e0+6)*25 = 46*e0 - 102 (at eps = 1/24 without Baker's extra +1)!
    #   2) Where does 46*e0 - 127 come from? (46*e0 - 102) - 25 = 46*e0 - 127, i.e., dividing out q0^1 (or q0^(2*e0+7)) or (q0^(4e0+2))^24 / (q0^(2e0+7))^25, OR q0^(2*e0) inside! Let's verify BOTH:
    diff_24 = sp.simplify(24 * (4 * e0 + 2) - 25 * (2 * e0 + 6))
    assert diff_24 == 46 * e0 - 102
    diff_24_7 = sp.simplify(24 * (4 * e0 + 2) - 25 * (2 * e0 + 7))
    assert diff_24_7 == 46 * e0 - 127
    assert diff_24.subs(e0, 3) == 36 > 0
    assert diff_24_7.subs(e0, 3) == 11 > 0
    print(f"  [PASS] eps = 1/24: 24*(4e0+2) - 25*(2e0+6) = {diff_24} (>=36 for e0>=3); with 2e0+7: {diff_24_7} (>=11 for e0>=3)")

    #   Baker 12^12 (eps = 1/12, D = 12):
    #   b'^12 < C_1 * R_0^14 with b' = q0^(2*e0 + 1) and R_0^2 < P.s * q0^(2*e0 + 6):
    #   12*(2*e0 + 1) - 7*(2*e0 + 6) = 10*e0 - 30!
    #   Here 4*e0 <= 10*e0 - 30 holds for ALL e0 >= 5 (at e0=5: 20 <= 20).
    #
    #   Baker 6^6 = 46656 (eps = 1/6, D = 6):
    #   b'^6 < C_0 * R_0^8 with b' = q0^(2*e0 + 1) and R_0^2 < P.s * q0^(2*e0 + 6):
    #   6*(2*e0 + 1) - 4*(2*e0 + 6) = 4*e0 - 18!
    #   CRITICAL BOUNDARY CHECK:
    #   - 2*e0 <= 4*e0 - 18 is FALSE for e0 in {5, 6, 7, 8} (counterexample e0=5: 2*5 = 10 > 2 = 4*5 - 18)!
    #   - 2*e0 <= 4*e0 - 18 holds only for e0 >= 9 (at e0=9: 18 <= 18).
    #   - HOWEVER, for ALL e0 >= 5, 5*(4*e0 - 18) = 20*e0 - 90 >= 2*e0 (at e0=5: 10 >= 10),
    #     so q0^(2*e0) < C_0^5 * P.s^20 holds for all e0 >= 5!
    diff_baker_12 = sp.simplify(12 * (2 * e0 + 1) - 7 * (2 * e0 + 6))
    diff_baker_6 = sp.simplify(6 * (2 * e0 + 1) - 4 * (2 * e0 + 6))
    assert diff_baker_12 == 10 * e0 - 30
    assert diff_baker_6 == 4 * e0 - 18
    assert 6**6 == 46656
    assert diff_baker_12.subs(e0, 4) == 10 > 0
    assert diff_baker_6.subs(e0, 5) == 2 > 0
    # Explicit Gate 2 assertions on integer ranges:
    for ev in range(5, 30):
        assert 4 * ev <= 10 * ev - 30, f"Baker 12^12 failed 4*e0 <= 10*e0 - 30 at e0={ev}"
        assert 2 * ev <= 5 * (4 * ev - 18), f"Baker 46656 failed 2*e0 <= 5*(4*e0 - 18) at e0={ev}"
    for ev in [5, 6, 7, 8]:
        assert 2 * ev > 4 * ev - 18, f"Expected 2*e0 > 4*e0 - 18 for e0={ev}"
    for ev in range(9, 30):
        assert 2 * ev <= 4 * ev - 18, f"Expected 2*e0 <= 4*e0 - 18 for e0={ev}"
    print(f"  [PASS] Baker 12^12 (eps=1/12): 12*(2e0+1) - 7*(2e0+6) = {diff_baker_12} (4*e0 <= 10*e0-30 for all e0 >= 5)")
    print(f"  [PASS] Baker 6^6=46656 (eps=1/6): 6*(2e0+1) - 4*(2e0+6) = {diff_baker_6}:")
    print("         - 2*e0 > 4*e0-18 for e0 in {5,6,7,8} (e0=5: 10 > 2);")
    print("         - 2*e0 <= 5*(4*e0-18) for all e0 >= 5; 2*e0 <= 4*e0-18 for all e0 >= 9.")

    # 3B. Thm 5 exponents:
    expr_thm5 = sp.simplify(22 * (46 * e0 - 102) - 625)
    assert expr_thm5 == 1012 * e0 - 2869
    assert expr_thm5.subs(e0, 3) == 167
    assert 48 * 22 + 24 * 25 == 1656 < 1670 == 167 * 10
    assert 24 + 10 * 25 == 274 < 286 == 22 * 13
    assert 10 + 13 == 23
    assert 48 < 55 == 5 * 11
    assert 24 + 5 * 25 == 149 < 154 == 22 * 7
    print("  [PASS] Thm 5 rational/integer identities:")
    print(f"         22*(46*e0-102)-625 = {expr_thm5} (at e0=3: 167)")
    print("         48*22+24*25 = 1656 < 1670 = 167*10; 24+10*25 = 274 < 286 = 22*13; 10+13 = 23;")
    print("         48 < 55 = 5*11; 24+5*25 = 149 < 154 = 22*7.")

    # 3C. Check per_component_abc_bound at eps = 1/6 for q2^4 < K(1/6)^6 * q1^7:
    # From LockCAlphaOneStrata line 834 / 863:
    # For r in m0.primeFactors, sigma(r^(2*e_r)) | d = q1^a1 * q2^a2:
    # (r : R)^(12 * e_r - 8) < K(1/6)^6 * (q1 * q2)^7!
    # Wait: if r = q2? Wait: if r = q2, e_r >= 1 => 12*1 - 8 = 4!
    # Then q2^4 < K(1/6)^6 * (q1 * q2)^7 => Wait: q2^4 < K(1/6)^6 * q1^7 * q2^7 gives q2^(-3) < ...?!
    # HOLD ON!! CHECK THAT RIGHT NOW!!
    # Why did the prompt say: `q2^4 < K(1/6)^6 * q1^7` for `q1 <= Q1` (`per_component_abc_bound` at `eps = 1/6`)?!
    # Let's check what `per_component_abc_bound` in `Strategy` ACTUALLY proves!!
    # If r in m0.primeFactors has sigma(r^(2*e_r)) = q1^c1 (i.e. q2 ∤ sigma(r^(2*e_r))), then rad(sigma(r^(2*e_r))) = q1!
    # What if r = q2? Wait: q2 ∤ sigma(q2^(2*e)), so if r = q2 then sigma(q2^(2*e)) | q1^a1, hence rad(sigma(q2^(2*e))) = q1!
    # Then per_component_abc_bound gives q2^(12*e - 8) < K(1/6)^6 * q1^7! Since e >= 1, 12*e - 8 >= 4, so q2^4 <= q2^(12*e-8) < K(1/6)^6 * q1^7!!
    # WAIT: What if r != q2 and sigma(r^(2*e_r)) has rad <= q1*q2? Then r^(12e-8) < K(1/6)^6 * (q1*q2)^7 (doesn't bound q2 via q1 alone!).
    # So `q2^4 < K(1/6)^6 * q1^7` holds specifically when q2 ∈ m₀.primeFactors (so `q2 ∤ σ(q2^(2e))`, forcing `rad(σ(q2^(2e))) = q1`)!
    # Let's verify the arithmetic of (12*e - 8) at e = 1 and eps = 1/6:
    e_r = sp.Symbol("e_r", integer=True, positive=True)
    # In per_component_abc_bound: r^(2*e_r - 1 - 2*eps) < K(eps) * rad^(1+eps)
    # Multiply exponent by 6 at eps = 1/6: 6*(2*e_r - 1 - 1/3) = 12*e_r - 8!
    # And 6*(1 + 1/6) = 7!
    exp_r = sp.simplify(6 * (2 * e_r - 1 - sp.Rational(1, 3)))
    exp_rad = sp.simplify(6 * (1 + sp.Rational(1, 6)))
    assert exp_r == 12 * e_r - 8 and exp_rad == 7
    assert exp_r.subs(e_r, 1) == 4
    print(f"  [PASS] per_component_abc_bound at eps=1/6: 6*(2*e_r - 1 - 2/6) = {exp_r} (at e_r=1: 4), rad exp = {exp_rad}.")
    print("         NOTE: q2^4 < K(1/6)^6 * q1^7 applies when rad(sigma(q2^(2e))) = q1 (i.e. q2 in m0 and d = q1^a1 * q2^a2)!")


if __name__ == "__main__":
    t0 = time.time()
    verify_pairs_omega2()
    verify_g1_and_constants()
    verify_abc_exponents()
    print(f"\nTotal elapsed: {time.time() - t0:.2f}s")
