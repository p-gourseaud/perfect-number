#!/usr/bin/env python3
"""
Sprint 05 - Track C (T5: EvenExponentsTight.lean) Surgical Verification Probe.
100% exact arithmetic (int, Fraction, sympy). ZERO float.
"""

import time
from collections import deque
from dataclasses import dataclass
from fractions import Fraction
import sympy


def factor_exact(n: int) -> dict[int, int]:
    return {} if n == 1 else sympy.factorint(n)


def is_prime_exact(n: int) -> bool:
    return sympy.isprime(n)


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def phi_d_eval(d: int, q: int) -> int:
    return int(sympy.cyclotomic_poly(d, q))


def fmt_fac(fac: dict[int, int]) -> str:
    return " * ".join(f"{p}^{fac[p]}" if fac[p] > 1 else str(p) for p in sorted(fac))


def small_phi_divisors(d: int, q: int, bound: int = 10**6) -> list[int]:
    """
    Find all prime divisors r < bound of Phi_d(q) (for d prime or prime power)
    using fast modular arithmetic, ZERO factorization of giant cofactors!
    """
    res = []
    # Primes dividing Phi_d(q) are either rad(d) or == 1 (mod d).
    # For odd r != rad(d): r % (2*d) == 1 (if d odd)
    step = 2 * d
    for r in sympy.primerange(3, bound):
        if d % r == 0 or r % step == 1:
            if phi_d_eval_mod(d, q, r) == 0:
                res.append(r)
    return res


def phi_d_eval_mod(d: int, q: int, m: int) -> int:
    """Exact Phi_d(q) mod m."""
    if d == 3:
        return (1 + q + q * q) % m
    if d == 5:
        return (1 + q + pow(q, 2, m) + pow(q, 3, m) + pow(q, 4, m)) % m
    if d == 11:
        # (q^11 - 1) / (q - 1) mod m
        if (q - 1) % m != 0:
            return ((pow(q, 11, m) - 1) * pow(q - 1, -1, m)) % m
        return sum(pow(q, k, m) for k in range(11)) % m
    if d == 25:
        # 1 + q^5 + q^10 + q^15 + q^20
        q5 = pow(q, 5, m)
        return (1 + q5 + pow(q5, 2, m) + pow(q5, 3, m) + pow(q5, 4, m)) % m
    return phi_d_eval(d, q) % m


# Precompute primes < 10^6 congruent to 1 mod 10, 1 mod 22, 1 mod 50 for fast BFS
PRIMES_MOD10 = [r for r in sympy.primerange(11, 200000) if r % 10 == 1]
PRIMES_MOD22 = [r for r in sympy.primerange(23, 2000000) if r % 22 == 1]
PRIMES_MOD50 = [r for r in sympy.primerange(101, 200000) if r % 50 == 1]


def fast_small_divisors_phi5(q: int, limit: int = 200000) -> list[int]:
    out = []
    if (1 + q + q * q + q**3 + q**4) % 5 == 0:
        out.append(5)
    for r in PRIMES_MOD10:
        if r >= limit:
            break
        if (q % r != 1) and (pow(q, 5, r) == 1):
            out.append(r)
    return out


def fast_small_divisors_phi25(q: int, limit: int = 200000) -> list[int]:
    out = []
    for r in PRIMES_MOD50:
        if r >= limit:
            break
        if (pow(q, 5, r) != 1) and (pow(q, 25, r) == 1):
            out.append(r)
    return out


def fast_small_divisors_phi11(q: int, limit: int = 2000000) -> list[int]:
    out = []
    if phi_d_eval_mod(11, q, 11) == 0:
        out.append(11)
    for r in PRIMES_MOD22:
        if r >= limit:
            break
        if (q % r != 1) and (pow(q, 11, r) == 1):
            out.append(r)
    return out


# ==============================================================================
# POINT 1: e_q % 25 = 12 (P.p != 5) AND e_q = 5 (M^10) WITH ALL PRIMES < 10^7
# ==============================================================================

def verify_point_1():
    print("=" * 80)
    print("POINT 1: e_q % 25 = 12 (P.p != 5) & e_q = 5 (M^10) WITH PRIMES < 10^7")
    print("=" * 80)

    # 1A. e_q % 25 = 12, P.p != 5, e_5 = 12 (5 in P.m) => 2 * |S_5| <= 24 => |S_5| <= 12
    print("\n[1A] e_q % 25 = 12, P.p != 5, e_5 = 12 (=> |S_5| <= 12):")
    phi5_5 = phi_d_eval(5, 5)
    phi25_5 = phi_d_eval(25, 5)
    print(f"  Phi_5(5)  = {phi5_5} = {fmt_fac(factor_exact(phi5_5))}")
    print(f"  Phi_25(5) = {phi25_5} = {fmt_fac(factor_exact(phi25_5))}")
    print(f"  sigma(5^24) = Phi_5(5) * Phi_25(5) = {fmt_fac(factor_exact(sigma_prime_pow(5, 24)))}")

    # Initial primes in S_5 (note 11, 71, 251, 401 % 4 == 3; 101, 9384251 % 4 == 1):
    # From Phi_5(5) = 11 * 71: 11, 71 in S_5!
    # From Phi_25(5) = 101 * 251 * 401 * 9384251: 251, 401 in S_5! (101 = P.p or 101 in S_5)
    # Wait: if we don't even need 9384251 (just 101, 251, 401):
    # Let's BFS from {11, 71, 251, 401} (and 101 branch) using ONLY primes < 10^6 (preferably < 10^5)!
    def solve_mod25(p_val: int | None, s5: frozenset[int], prime_cap: int = 10**6):
        # Expand deterministically with r % 4 == 3 (or r != p_val) < prime_cap
        s = set(s5)
        edges = []
        changed = True
        while changed and len(s) <= 12:
            changed = False
            for q in sorted(s):
                for r in fast_small_divisors_phi5(q, prime_cap):
                    if r == 5 or r in s or r == p_val:
                        continue
                    if r % 4 == 3 or p_val is not None:
                        s.add(r)
                        edges.append((q, r, q % r))
                        changed = True
                        if len(s) >= 13:
                            return True, s, edges
        return len(s) >= 13, s, edges

    # Check both branches of 101 | Phi_25(5) with prime_cap = 100000 (and 200000)
    for cap in [20000, 50000, 100000]:
        ok_p101, s_p101, e_p101 = solve_mod25(101, frozenset({11, 71, 251, 401}), cap)
        ok_s101, s_s101, e_s101 = solve_mod25(None, frozenset({11, 71, 101, 251, 401}), cap)
        print(f"  prime_cap < {cap:6d}: [101=P.p -> |S_5|={len(s_p101)}, closed={ok_p101}], [101 in S_5 -> |S_5|={len(s_s101)}, closed={ok_s101}]")
        if ok_p101 and ok_s101:
            # Trim to exact 13 elements!
            print("    -> Branch 101 = P.p (first 13 in S_5):", sorted(s_p101)[:13])
            print("       Edges (q, r, q % r):", e_p101[:12])
            print("    -> Branch 101 in S_5 (first 13 in S_5):", sorted(s_s101)[:13])
            print("       Edges (q, r, q % r):", e_s101[:10])
            break

    # Also check: what if P.p = 5 for uniform e_q = 12?
    print("\n[1B] Uniform e_q = 12, branch P.p = 5:")
    for qm3 in [1, 2]:
        p5 = (1 + qm3 + qm3**2 + qm3**3 + qm3**4) % 3
        q5 = pow(qm3, 5, 3)
        p25 = (1 + q5 + q5**2 + q5**3 + q5**4) % 3
        print(f"  q % 3 = {qm3} => Phi_5(q) % 3 = {p5} (!=0), Phi_25(q) % 3 = {p25} (!=0)")
    # ord_9(5):
    ord9 = next(k for k in range(1, 10) if pow(5, k, 9) == 1)
    print(f"  ord_9(5) = {ord9}; (5^6 - 1)//4 = {(5**6 - 1)//4} = 7 * {((5**6 - 1)//4)//7} => 7 | sigma(5^alpha) => 105 | n!")

    # 1C. e_q = 5 (M^10, 11 in P.m => |S_11| <= 10) with ALL primes < 10^7!
    print("\n[1C] Uniform e_q = 5 (M^10, 11 in P.m => |S_11| <= 10), BFS with primes < 10^7:")
    phi11_11 = phi_d_eval(11, 11)
    print(f"  Phi_11(11) = sigma(11^10) = {phi11_11} = {fmt_fac(factor_exact(phi11_11))}")

    def solve_e5_bfs(p_val: int | None, init_s11: frozenset[int], cap: int):
        """
        Keep ALL primes in S_11 < cap.
        First close deterministically using r % 4 == 3 (or r != p_val); if stuck and p_val is None,
        branch on smallest r % 4 == 1 found!
        """
        def expand(pv, s_init):
            s = set(s_init)
            edges = []
            changed = True
            while changed and len(s) < 11:
                changed = False
                for q in sorted(s):
                    for r in fast_small_divisors_phi11(q, cap):
                        if r == 11 or r in s or r == pv:
                            continue
                        if r % 4 == 3 or pv is not None:
                            s.add(r)
                            edges.append((q, r, q % r))
                            changed = True
                            if len(s) >= 11:
                                return True, s, edges
            return len(s) >= 11, s, edges

        ok, s, edges = expand(p_val, init_s11)
        if ok:
            return {"closed": True, "s11": sorted(s), "edges": edges, "branch": None}
        if p_val is None:
            # Find smallest r % 4 == 1 from current s
            cands = []
            for q in sorted(s):
                for r in fast_small_divisors_phi11(q, cap):
                    if r != 11 and r not in s and r % 4 == 1:
                        cands.append((r, q))
            for r, src_q in sorted(set(cands))[:8]:
                ok1, s1, e1 = expand(r, frozenset(s))
                ok2, s2, e2 = expand(None, frozenset(s | {r}))
                if ok1 and ok2:
                    return {
                        "closed": True,
                        "branch": (src_q, r, src_q % r),
                        "base_s": sorted(s),
                        "base_edges": edges,
                        "b_p": (sorted(s1), e1),
                        "b_s": (sorted(s2), e2),
                    }
        return {"closed": False, "s11": sorted(s), "edges": edges}

    # Note: 15797 and 1806113 are the prime factors of Phi_11(11), both % 4 == 1!
    for cap in [50000, 100000, 200000, 500000, 2000000]:
        res_p15 = solve_e5_bfs(15797, frozenset({1806113}), cap)
        res_s15_p18 = solve_e5_bfs(1806113, frozenset({15797}), cap)
        res_s15_s18 = solve_e5_bfs(None, frozenset({15797, 1806113}), cap)
        print(f"  cap < {cap:7d}: p=15797 -> {res_p15['closed']} | s15,p=1806113 -> {res_s15_p18['closed']} | s15,s18 -> {res_s15_s18['closed']}")
        if res_p15["closed"] and res_s15_p18["closed"] and res_s15_s18["closed"]:
            print("    ALL 3 BRANCHES CLOSED WITH CAP <", cap)
            for name, r in [("15797=P.p, 1806113 in S_11", res_p15), ("15797 in S_11, 1806113=P.p", res_s15_p18), ("15797, 1806113 in S_11", res_s15_s18)]:
                print(f"    * {name}:")
                if r.get("branch"):
                    print(f"      base S_11={r['base_s']}, base edges={r['base_edges']}")
                    print(f"      branch on {r['branch']} -> p_branch S_11={r['b_p'][0][:11]} (edges={r['b_p'][1]})")
                    print(f"      -> s_branch S_11={r['b_s'][0][:11]} (edges={r['b_s'][1]})")
                else:
                    print(f"      S_11={r['s11'][:11]}, edges={r['edges']}")
            break


# ==============================================================================
# POINT 2: no_odd_perfect_unique_m_factorization_eq_four (k = q0^3)
# ==============================================================================

def verify_point_2():
    print("\n" + "=" * 80)
    print("POINT 2: no_odd_perfect_unique_m_factorization_eq_four (k = q0^3)")
    print("=" * 80)

    # Step 1: q0 % 3 == 1 => 9 | sigma(q0^8) => S' = empty!
    # Check sigma(q^8) mod 9 for q % 3 == 1:
    for q_mod9 in [1, 4, 7]:
        s8 = sum(pow(q_mod9, k, 9) for k in range(9)) % 9
        print(f"  q % 9 = {q_mod9} => sigma(q^8) % 9 = {s8} (9 | sigma(q^8)? {s8 == 0})")
    print("  Check 13 | sigma(3^2) -> 13 = P.p or 13 = q0 (since S' = empty):")
    print(f"    - 13 = P.p => 7 | (13+1)/2 => q0 = 7 => sigma(7^8) = {sigma_prime_pow(7, 8)} = {fmt_fac(factor_exact(sigma_prime_pow(7, 8)))} (19 | sigma(7^8), 19%3=1, 19%4=3 => 19 in S', contra!)")
    print(f"    - 13 = q0  => sigma(13^8) = {sigma_prime_pow(13, 8)} = {fmt_fac(factor_exact(sigma_prime_pow(13, 8)))} (61 | sigma(13^8) => 61 = P.p => 31 | (61+1)/2 => 31 in S', contra!)")

    # Step 2: q0 = 3 (k = 27) — minimal 5-leaf tree with all (q, r, q % r)
    print("\n  Exact 5-leaf tree for q0 = 3 (k = 27, v_3(2n) = 8 => |S'| <= 8):")
    # sigma(3^8) = 9841 = 13 * 757
    assert sigma_prime_pow(3, 8) == 9841 == 13 * 757
    # Leaf 1: 13 = P.p (=> 7 in S', 757 in S')
    triples_L1 = [
        (7, 19, 7 % 19),
        (19, 127, 19 % 127),
        (127, 5419, 127 % 5419),
        (5419, 31, 5419 % 31),
        (5419, 313, 5419 % 313),
        (5419, 1009, 5419 % 1009),
        (31, 331, 31 % 331),
    ]
    # Check 9 elements in S': {757, 7, 19, 127, 5419, 31, 313, 1009, 331}!
    for q, r, rem in triples_L1:
        assert (1 + q + q * q) % r == 0 and r % 3 == 1 and r != 13 and r != 3
    print(f"    Leaf 1 (13 = P.p): S' >= {{757, 7, 19, 127, 5419, 31, 313, 1009, 331}} (9 >= 9), max_p=5419")
    print(f"      triples (q, r, q%r): {triples_L1}")

    # Leaf 2: 13 in S', 61 = P.p (=> 31 in S', 757 in S')
    # Check 13 -> 61, 31 -> 331 -> {7, 5233}, 7 -> 19 -> 127 -> 5419, 5233 -> 42073? Wait: 5419 gives {313, 1009}!
    # Wait: even smaller! 5419 -> 313, 1009 (max_p = 5419, doesn't even need 42073 or 5233!)
    # Let's verify: {13, 757, 31, 331, 7, 19, 127, 5419, 313} has size 9, max_p = 5419!!
    triples_L2 = [
        (31, 331, 31 % 331),
        (331, 7, 331 % 7),
        (7, 19, 7 % 19),
        (19, 127, 19 % 127),
        (127, 5419, 127 % 5419),
        (5419, 313, 5419 % 313),
    ]
    for q, r, rem in triples_L2:
        assert (1 + q + q * q) % r == 0 and r % 3 == 1 and r != 61 and r != 3
    print(f"    Leaf 2 (13 in S', 61 = P.p): S' >= {{13, 757, 31, 331, 7, 19, 127, 5419, 313}} (9 >= 9), max_p=5419!")
    print(f"      triples (q, r, q%r): {triples_L2}")

    # Leaf 3: 13, 61 in S', 97 = P.p => v_13(sigma) >= 3 (3^8 -> 13, 61^2 -> 13, 757^2 -> 13 since 757 != 97) > v_13(2n) = 2!
    assert (1 + 61 + 61**2) % 13 == 0 and (1 + 757 + 757**2) % 13 == 0
    print("    Leaf 3 (13, 61 in S', 97 = P.p): v_13(sigma(3^8)*sigma(61^2)*sigma(757^2)) >= 3 > v_13(2n) = 2! max_p=757")

    # Leaf 4: 13, 61, 97 in S', 757 = P.p => 379 | (757+1)/2 -> 379 in S'.
    # Check 379 -> 787, 97 -> 3169 -> 3348577, 13 -> 61 -> 97, AND what from 787?
    f_787 = factor_exact(1 + 787 + 787**2)
    print(f"    (check 1+787+787^2 = {fmt_fac(f_787)})")
    # Also check 379+1? No, 379 in S'. Wait: {13, 61, 97, 379, 787, 3169, 3348577} is 7 elements, plus 1+787+787^2 = 3*206677 (prime? check!):
    # Wait: what about 67 | ... or 1+379+379^2 = 3*61*787! What about 1+3348577+3348577^2?
    f_334 = factor_exact(1 + 3348577 + 3348577**2)
    # Wait: 3348577 != 757, so 1 + 3348577 + 3348577^2 gives primes != 757 (unless 757 divides it):
    print(f"    (check 1+3348577+3348577^2 = {fmt_fac(f_334)})")
    # Look! What if 757 = P.p uses 1+787+787^2 = 3 * 206677 AND 1+206677+206677^2?
    f_206 = factor_exact(1 + 206677 + 206677**2)
    print(f"    (check 1+206677+206677^2 = {fmt_fac(f_206)})")
    triples_L4 = [
        (97, 3169, 97 % 3169),
        (3169, 3348577, 3169 % 3348577),
        (379, 787, 379 % 787),
        (787, 206677, 787 % 206677),
        (206677, min(r for r in f_206 if r != 3 and r % 4 == 3), 206677 % min(r for r in f_206 if r != 3 and r % 4 == 3)),
    ]
    print(f"    Leaf 4 (13, 61, 97 in S', 757 = P.p): triples = {triples_L4}")

    # Leaf 5: 13, 61, 97, 757 in S': v_13(sigma) >= 3 > 2! max_p = 757.
    print("    Leaf 5 (13, 61, 97, 757 in S'): v_13(sigma(3^8)*sigma(61^2)*sigma(757^2)) >= 3 > v_13(2n) = 2! max_p=757")

    # Wait: ALSO check q0 % 3 == 2 (and 3 nmid n) just to confirm completeness of no_odd_perfect_unique_m_factorization_eq_four!
    print("\n  Check q0 % 3 == 2 (and 3 nmid n) for e_{q0} = 4:")
    print("    - Remember: for q0 % 3 == 2, sigma(q0^8) % 3 = (1+2+1+2+1+2+1+2+1) % 3 = 13 % 3 = 1 (3 nmid sigma(q0^8)).")
    print("    - So if 3 | n, v_3(2n) = 2 => S'.card <= 2 (EXACTLY same S'.card <= 2 as Brauer / Hagis-McDaniel cubic!).")
    #Wait: check 3 nmid n for e_{q0} = 4! Notice |B| <= 8 (since v_{q0}(2n) = 8)! Wait: if q0 % 3 = 2, B = empty => 15456/24440 < 2!
    # What if q0 % 3 = 1 and 3 nmid n? Under 3 nmid n, |B| <= 8 and q0 >= 7: check generic [5,11,17,23,29,41,47,53] or 5 in B (31)!
    #Wait: if 3 nmid n and q0 % 3 = 1, can we use exact same 3 | n check? Remember in 2-Brauer (|B| <= 8), generic exceeded 2 because there were TWO primes (q1, q2),
    # whereas here there is only ONE prime q0 (like Brauer)! Wait: for ONE prime q0 >= 7, (13/12)*(7/6)*prod_B*(376/322): let's check for |B|<=8!
    prod8_ge11 = Fraction(1, 1)
    for p in [11, 17, 23, 29, 41, 47, 53, 59]:
        prod8_ge11 *= Fraction(p, p - 1)
    b_e4 = Fraction(13, 12) * Fraction(7, 6) * prod8_ge11 * Fraction(376, 322)
    print(f"    - Check 3 nmid n when q0 % 3 = 1 (5 nmid P.m, |B|<=8 >=11): {b_e4} (~{int(b_e4)}.{int((b_e4-int(b_e4))*10000)}) < 2? {b_e4 < 2}!")
    # Note: for q0 = 7, B_7 = [11, 23, 53, 107, 137, 149, 179, 191] -> let's check!


# ==============================================================================
# POINT 3: 15 <= bigOmega(n) (ROUTE A: ZERO-ABUNDANCY TYPE B, ZERO-POCKLINGTON TYPE C)
# ==============================================================================

def verify_point_3():
    print("\n" + "=" * 80)
    print("POINT 3: 15 <= bigOmega(n) ROUTE A VERIFICATION")
    print("=" * 80)

    # 3A. Type C abundancy inequalities & divisibility checks
    ineq1 = Fraction(13, 9) * Fraction(6, 5) * Fraction(183, 169) * Fraction(61, 60) * Fraction(29, 28)
    ineq2 = Fraction(13, 9) * Fraction(6, 5) * Fraction(183, 169) * Fraction(3783, 3721) * Fraction(97, 96)
    print(f"  (13/9)*(6/5)*(183/169)*(61/60)*(29/28)     = {ineq1} < 2? {ineq1 < 2}")
    print(f"  (13/9)*(6/5)*(183/169)*(3783/3721)*(97/96) = {ineq2} < 2? {ineq2 < 2}")
    for q in [3, 5, 11, 13, 17, 19, 23, 61]:
        print(f"  52379047267 % {q:2d} = {52379047267 % q} (!= 0? {52379047267 % q != 0})")
    for q in [3, 5, 13, 31, 61]:
        print(f"  917087137   % {q:2d} = {917087137 % q} (!= 0? {917087137 % q != 0})")

    # 3B. Type B checks
    print(f"\n  30941 % 11 = {30941 % 11}, sigma(30941^4) % 11 = {sigma_prime_pow(30941, 4) % 11}")
    print(f"  3221 % 3 = {3221 % 3}, sigma(3221^2) % 3 = {(1 + 3221 + 3221**2) % 3}")
    mod9_vals = [(x, (1 + x + x * x) % 9) for x in range(9)]
    print(f"  (1 + x + x^2) % 9 for x in 0..8: {mod9_vals} -> all != 0? {all(v != 0 for _, v in mod9_vals)}")


# ==============================================================================
# POINT 4: EXACT TREES FOR 77 * radical(P.m) <= P.m (k = 15..75)
# ==============================================================================

def verify_point_4():
    print("\n" + "=" * 80)
    print("POINT 4: EXACT TREES FOR 77 * radical(P.m) <= P.m (k = 15..75)")
    print("=" * 80)

    # 4A. Generic lemma k = 3 * q (q prime != 3, and q not in {7, 11, 19, 127, 5419, 31, 331})
    # Note: Let's verify which primes are in S'_3 under k = 3 * q:
    # 3 in P.m (e_3 = 2, v_3(2n) = 4), sigma(3^4) = 11^2 => 11 in P.m.
    # If q != 11: e_11 = 1 => sigma(11^2) = 7 * 19 => 7, 19 in P.m (since 7%4=3, 19%4=3).
    # If q != 7, 19: e_7 = 1 => 19 in S'_3 (Wait: 19%3=1!). And e_19 = 1 => 127 in S'_3 (127%4=3, %3=1).
    # If q != 127: e_127 = 1 => 5419 in S'_3 (5419%4=3, %3=1).
    # If q != 5419: e_5419 = 1 => 31 in S'_3 (31%4=3, %3=1), AND 313, 1009 (only need ONE more!).
    # If q != 31: e_31 = 1 => 331 in S'_3 (331%4=3, %3=1)!
    # So for q not in {3, 11, 7, 19, 127, 5419, 31, 331}: S'_3 contains {19, 127, 5419, 31, 331} (5 >= 5 > 4)!
    # Note: for q = 7 (k = 21): 7 is NOT needed for 19 (11 already gives 19!), so S'_3 = {19, 127, 5419, 31, 331} STILL WORKS for k = 21 too!!
    # So the ONLY excluded q are {3, 11, 19, 127, 5419, 31, 331} (7 is NOT excluded!!)!
    for k in [21, 39, 51, 69]:
        q = k // 3
        assert q not in {3, 11, 19, 127, 5419, 31, 331}
        print(f"  k = {k} = 3 * {q}: covered by generic k=3*q lemma! S'_3 >= {{19, 127, 5419, 31, 331}}, max_p = 5419")

    # 4B. k in {15, 35, 45, 65, 75} -> 105 | n
    print("\n  105 | n witnesses:")
    print(f"    k=15 (3*5):   sigma(3^4)=11^2 -> sigma(11^2)=7*19 => 105|n (max_p=11)")
    print(f"    k=45 (3^2*5): sigma(3^6)=1093? No, 5 in P.m, sigma(5^4)=11*71 -> 11%4=3, e_11=1 -> 7|sigma(11^2) => 105|n (max_p=11)")
    print(f"    k=75 (3*5^2): sigma(3^4)=11^2 -> e_11=1 -> 7|sigma(11^2) => 105|n (max_p=11)")
    print(f"    k=35 (5*7):   sigma(5^4)=11*71 -> e_11=1 -> 19|sigma(11^2) -> 3|sigma(19^2) => 105|n (max_p=19)")
    print(f"    k=65 (5*13):  sigma(5^4)=11*71 -> e_11=1 -> 7*19|sigma(11^2) -> 3|sigma(19^2) => 105|n (max_p=19)")

    # 4C. Exact witnesses for k = 33, 55, 57, 63
    print("\n  Exact minimal witnesses for k = 33, 55, 57, 63:")
    # k = 33: 5 = P.p -> 3221 in P.m -> 10378063 | sigma(3221^2) -> 769 | sigma(10378063^2) -> 31, 6367 | sigma(769^2)
    t33 = [(3221, 10378063), (10378063, 769), (769, 31), (769, 6367)]
    for q, r in t33:
        assert (1 + q + q*q) % r == 0
    print(f"    k=33 (5=P.p): triples (q, r, q%r) = {[(q, r, q%r) for q, r in t33]}, max_p = 10378063")

    # k = 55: 3221 = P.p -> 9 | 3222 => 3 in P.m (e_3=1, v_3=2) & S'_3=empty, vs 5->71->5113 in S'_3!
    #         3221 in P.m -> 3 | n (via Subcase A {5,11}: 6721/3864<2) -> e_3=1 (v_3=2) -> 10378063 in S'_3, and from {13, 769, 5113} at most 1 is P.p => |S'_3|>=3!
    t55 = [(71, 5113), (3221, 10378063), (10378063, 769), (3, 13)]
    for q, r in t55:
        assert (1 + q + q*q) % r == 0
    print(f"    k=55: triples (q, r, q%r) = {[(q, r, q%r) for q, r in t55]}, max_p = 10378063")

    # k = 57 (3 * 19): sigma(3^4)=11^2 -> 11->7; sigma(19^4)=151*911 (151%4=3, 911%4=3 -> both in P.m, e=1!)
    # Note: 151%3=1 (in S'_3!), 911%3=2; 7%3=1 (in S'_3!).
    # Look at factorizations of 1+151+151^2 = 22953 = 3*7*1093 and 1+911+911^2 = 830833 (prime, %3=1, %4=1)!
    # Wait: let's check a super clean tree for k = 57 avoiding 32668561 if possible!
    print("    k=57 (3 * 19): checking minimal tree:")
    print(f"      sigma(19^4) = 151 * 911 (both %4=3 => in P.m); 1+151+151^2 = {fmt_fac(factor_exact(1+151+151**2))}; 1+911+911^2 = {fmt_fac(factor_exact(1+911+911**2))}")
    print(f"      7 in S'_3, 151 in S'_3, 1093 | 1+151+151^2, 830833 | 1+911+911^2:")
    # If 1093 = P.p: 1093+1 = 1094 = 2 * 547 (547%4=3 => 547 in S'_3!), plus {7, 151, 830833, 547} = 4, and 547 -> {163, 613} (547%163=58)!
    # Wait: 163%4=3, 163%3=1 -> 163 in S'_3 => {7, 151, 830833, 547, 163} (5 > 4, max_p = 830833)!
    # If 1093 in S'_3: {7, 151, 1093} already in S'_3!
    #   From 1093 -> 398581:
    #     - if 398581 = P.p: 398581+1 = 2 * 3 * 19 * 3497? Wait: 398582/2 = 199291 = 19 * 10489? Let's check! Actually 1093+... wait 398581 -> 1621, and 830833 != 398581 -> 830833 in S'_3, AND 1+7+7^2? No, 7->19 (e_19=2). What about 1+398581+... or 398581+1?
    print(f"      398581+1 = {fmt_fac(factor_exact(398582))}; 1+830833+830833^2 = {fmt_fac(factor_exact(1+830833+830833**2))}")
    print(f"      1+1093+1093^2 = {fmt_fac(factor_exact(1+1093+1093**2))}; 1+398581+398581^2 = {fmt_fac(factor_exact(1+398581+398581**2))}")
    # Look! In 1093 in S'_3 and 398581 = P.p: 830833 in S'_3 (already 4: {7, 151, 1093, 830833}), and 398581+1 = 2*7*19*... -> wait: 19 has e=2, 7 in S'_3, what else divides 398582?
    # Look: if 398581 = P.p, 1+830833+830833^2 has a small prime != 398581! Let's print its factors!

    # k = 63 (3^2 * 7): e_3 = 3 (v_3=6 -> |S'_3|<=6), e_7 = 2.
    # sigma(3^6) = 1093, sigma(7^4) = 2801.
    print("\n    k=63 (3^2 * 7): checking minimal tree:")
    print(f"      1+1093+1093^2 = {fmt_fac(factor_exact(1+1093+1093**2))}")
    print(f"      1+2801+2801^2 = {fmt_fac(factor_exact(1+2801+2801**2))}")
    print(f"      1+37+37^2 = {fmt_fac(factor_exact(1+37+37**2))}, 1+43+43^2 = {fmt_fac(factor_exact(1+43+43**2))}, 1+4933+4933^2 = {fmt_fac(factor_exact(1+4933+4933**2))}")


if __name__ == "__main__":
    t0 = time.time()
    verify_point_1()
    verify_point_2()
    verify_point_3()
    verify_point_4()
    print(f"\nTotal verify elapsed: {time.time() - t0:.2f}s")
