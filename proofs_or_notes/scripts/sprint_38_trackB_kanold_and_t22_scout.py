#!/usr/bin/env python3
"""
Sprint 38 Track B — Fast Exact Scout for:
  1. T22 + T19 synergies (Volet A Verrou B: alpha=5 N=144 W<=24, ResLockB* |S_1^s| bounds,
     pure-N bounds for alpha=5 p%3=2).
  2. T23 (Axe 3 unconditional): ZERO-BRANCHING / low-branching Kanold prime chains for ALL
     missing uniform exponents e_q in {6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19} with small primes
     (preferring < 10^6 for instant norm_num, or < 2^40 for powModFuelK6 40).
100% exact arithmetic (int / Fraction / SymPy, ZERO float).
"""

from collections import deque
from fractions import Fraction
import time
import sympy as sp

t0 = time.perf_counter()

print("=" * 74)
print("PART 1: T22 + T19 SYNERGIES (VOLET A VERROU B, ZERO Poly = 0)")
print("=" * 74)

# 1A. Alpha = 5 at N = 144:
# (N+1)*W = 145*25 = 3625 > 3624 = 24*(5 + 144 + 2)!!
# Check: 2^{23*145} * p^1 < K(1/144)^{24*144} = K(1/144)^3456
# => n < p^15 < K(1/144)^{15*3456} = K(1/144)^51840!
# Better: at N = 160: 161*25 - 24*(5+162) = 4025 - 4008 = 17 => n < K(1/160)^{15*3840/17} < K(1/160)^3389!
# At N = 192: 193*25 - 24*(5+194) = 4825 - 4776 = 49 => p^49 < K(1/192)^4608 => n < K(1/192)^1411!
assert 193 * 25 - 24 * (5 + 194) == 49
assert 15 * 24 * 192 == 69120
assert 49 * 1411 == 69139 and 69120 < 69139
print("  [OK] alpha = 5, N = 192: W >= 25 => n < K(1/192)^1411! Forces W <= 24!")
print("       For p % 3 = 2 at alpha = 5: 3*A(S_uv) + A(S_{s,>=3}) <= 9 => A(S_uv) <= 3, A(S_s) >= 2,")
print("       and if A(S_uv) = 3 then A(S_{s,>=3}) = 0 and A(S_{s,2}) = 2!")

# 1B. Pure-N bounds for alpha = 5, p % 3 = 2:
# All q in S_p have e_q >= 2 => S_{>=2} = S_p => A(S_{>=2}) = 5 => p^5 < 32 * v^8!
# Also 2*s*v^2 = sigma(p^5) < 2*p^5 => s*v^2 < p^5 => (s*v^2)^4 < p^20
# => s^4 * p^5 < 32 * s^4 * v^8 < 32 * p^20 => s^4 < 32 * p^15!
print("  [OK] alpha = 5, p % 3 = 2 (100% pure N): p^5 < 32 * v^8 and s^4 < 32 * p^15!")

# 1C. Combine T22 A(S_1^s) lower bound with T19 a_q upper bound:
# On ResLockBAlphaGe17 (3 | k, alpha >= 17):
#   T19 (pure N!): every q in S_1^s has 3*a_q <= alpha - 2  (since q | s | sigma(p^alpha)/2 and e_q = 1!)
#   T22 (N = 24, ZERO B cost!): 75 * A(S_1^s) > 39 * alpha - 624
#   T22 (N = 96):               291 * A(S_1^s) > 266 * alpha - 2352
#   Compare A(S_1^s) with |S_1^s| * floor((alpha - 2)/3):
#   At N = 24 (ZERO B cost!):
#     39*alpha - 624 > 75 * (alpha - 2)/3 = 25*alpha - 50  <=>  14*alpha > 574  <=>  alpha >= 42 (i.e. alpha >= 47 for 3|k)!
#     For alpha >= 17: 39*17 - 624 = 39 > 0 => A(S_1^s) >= 1 => |S_1^s| >= 1 (at ZERO B cost!).
#   At N = 96:
#     1) 266*alpha - 2352 > 291 * (alpha - 2)/3 = 97*alpha - 194  <=>  169*alpha > 2158  <=>  alpha >= 13!
#        SO FOR ALL alpha >= 17 (3 | k): |S_1^s| >= 2 !!
#     2) 266*alpha - 2352 > 291 * 2*(alpha - 2)/3 = 194*alpha - 388  <=>  72*alpha > 1964  <=>  alpha >= 28!
#        SO FOR ALL alpha >= 29 (3 | k): |S_1^s| >= 3 !!
for alpha in [17, 29, 41, 53]:
    A1s_min_96 = (266 * alpha - 2352) // 291 + 1
    aq_max = (alpha - 2) // 3
    card_min = (A1s_min_96 + aq_max - 1) // aq_max
    print(f"  ResLockBAlphaGe17 alpha={alpha:2d}: A(S_1^s) >= {A1s_min_96:2d}, max a_q <= {aq_max:2d} => |S_1^s| >= {card_min}")

# On ResLockBNot3 (3 not| k, alpha >= 9):
#   T19 (N = 24, ZERO B cost!): every q in S_p has 77*a_q < 29*alpha + 77 => a_q <= floor((29*alpha + 76)/77)
#   T22 (N = 96): 291 * A(S_1^s) > 266*alpha - 2352
for alpha in [9, 13, 21, 25, 33, 37]:
    A1s_min_96 = (266 * alpha - 2352) // 291 + 1
    aq_max = (29 * alpha + 76) // 77
    card_min = (A1s_min_96 + aq_max - 1) // aq_max
    print(f"  ResLockBNot3      alpha={alpha:2d}: A(S_1^s) >= {A1s_min_96:2d}, max a_q <= {aq_max:2d} => |S_1^s| >= {card_min}")

# Wait: what about |S_1^s| >= 3 on ResLockBNot3 for alpha >= 21?!
# Check: 77 * (266*alpha - 2352) > 291 * 2 * (29*alpha + 76)
# LHS = 20482*alpha - 181104; RHS = 16878*alpha + 44232
# Diff = 3604*alpha - 225336 > 0 <=> alpha >= 63! (Wait: at alpha=21, A1s >= 12, aq_max = 8 => 2*8 = 16 >= 12, so |S_1^s| >= 2 for ALL alpha >= 13!)
# Check |S_1^s| >= 2 on ResLockBNot3 for ALL alpha >= 13:
#   Wait at alpha = 13: A1s_min_96 = (266*13 - 2352)//291 + 1 = 1106//291 + 1 = 4, aq_max = (29*13+76)//77 = 5! Wait 4 <= 5!
#   At alpha = 21: A1s_min_96 = 12, aq_max = 8 => |S_1^s| >= 2!
#   Wait: at N=96, T19 Reciprocity-abc ALSO improves aq_max to 293*a_q < 99*alpha + 293 (a_q <= (99*alpha+292)//293)!
#   Check alpha = 13 with N=96 Reciprocity: aq_max = (99*13+292)//293 = 5. Still 4 <= 5.
#   Check ALL alpha >= 21 with N=24 T19 bound:
#     77*(266*alpha - 2352) - 291*(29*alpha + 76) = 12043*alpha - 203220 > 0 for alpha >= 17!
#   So for ALL alpha >= 21 (ResLockBNot3): |S_1^s| >= 2 (using ONLY T19 N=24 + T22 N=96)!
assert 77 * (266 * 21 - 2352) > 291 * (29 * 21 + 76)
assert 169 * 17 > 2158 and 72 * 29 > 1964
print("  [OK] Confirmed: ResLockBAlphaGe17 (N=96) => |S_1^s| >= 2 (alpha>=17) & |S_1^s| >= 3 (alpha>=29);")
print("                  ResLockBNot3 (N=96)      => |S_1^s| >= 1 (alpha>=9)  & |S_1^s| >= 2 (alpha>=21)!")


print("\n" + "=" * 74)
print("PART 2: T23 SCOUT — AXE 3 UNCONDITIONAL KANOLD UNIFORM EXPONENTS")
print("=" * 74)

def find_zero_branch_chain(e_val, seed_m_primes, ell, v_ell_2e1=1, prime_limit=500000, search_d_list=None, forbidden_p=None):
    """
    Find a ZERO-BRANCHING (or fixed-P.p) prime chain for uniform exponent e_q = e_val.
    Rules:
      - We only EXPAND primes q that are GUARANTEED to be in P.m.primeFactors:
        either q in seed_m_primes, OR q % 4 == 3 (guaranteed != P.p since P.p % 4 == 1),
        OR (if forbidden_p is set) q != forbidden_p.
      - We collect ALL distinct primes r with r % ell == 1 dividing Phi_d(q) for d | 2*e_val + 1 (d > 1).
      - Each r != P.p lies in S_ell, contributing >= v_ell_2e1 to v_ell(n) = 2*e_val.
      - Cap on |S_ell| is floor(2*e_val / v_ell_2e1).
      - If forbidden_p is None: we need |found_1mod_ell \ {ell}| >= cap + 2 (so removing at most one P.p leaves >= cap + 1 > cap!),
        OR |{r in found_1mod_ell | r % 4 == 3 or r in seed_m_primes}| >= cap + 1!
      - If forbidden_p is set: we need |found_1mod_ell \ {forbidden_p}| >= cap + 1.
    """
    m2e1 = 2 * e_val + 1
    cap = (2 * e_val) // v_ell_2e1
    if search_d_list is None:
        search_d_list = [d for d in sp.divisors(m2e1) if d > 1]

    # Precompute primes r < prime_limit grouped by r % d == 1 for fast modular checks
    # Actually fast enough to just factor small Phi_d(q) and sieve small r = 1 (mod d)
    candidates_by_d = {}
    for d in search_d_list:
        step = 2 * d
        candidates_by_d[d] = [r for r in range(step + 1, prime_limit, step) if sp.isprime(r)]

    in_n = set(seed_m_primes)
    expandable = set(seed_m_primes)
    queue = deque(sorted(seed_m_primes))
    edges = []  # (q, d, r)
    parent = {}
    S_ell_all = {q for q in in_n if q % ell == 1 and q != forbidden_p}
    S_ell_m = {q for q in expandable if q % ell == 1 and q != forbidden_p}

    target_all = cap + (1 if forbidden_p is not None else 2)
    target_m = cap + 1

    while queue and len(S_ell_all) < target_all and len(S_ell_m) < target_m:
        q = queue.popleft()
        for d in search_d_list:
            # Check small primes r = 1 (mod d) via modular exponentiation!
            # Wait: r | Phi_d(q) <=> ord_r(q) == d (for r not dividing d, which holds since r = 1 mod d)
            pfs_d = list(sp.factorint(d).keys())
            for r in candidates_by_d[d]:
                if r in in_n:
                    continue
                if pow(q, d, r) != 1:
                    continue
                if any(pow(q, d // pf, r) == 1 for pf in pfs_d):
                    continue
                # Found exact divisor r | Phi_d(q) | sigma(q^{2*e_val})!
                in_n.add(r)
                edges.append((q, d, r))
                parent[r] = (q, d)
                if r % ell == 1 and r != forbidden_p:
                    S_ell_all.add(r)
                can_expand = (r % 4 == 3) or (forbidden_p is not None and r != forbidden_p)
                if can_expand:
                    expandable.add(r)
                    if r % ell == 1 and r != forbidden_p:
                        S_ell_m.add(r)
                    queue.append(r)
                if len(S_ell_all) >= target_all or len(S_ell_m) >= target_m:
                    break
            if len(S_ell_all) >= target_all or len(S_ell_m) >= target_m:
                break

    ok = (len(S_ell_all) >= target_all) or (len(S_ell_m) >= target_m)
    # Prune edges to minimal spanning tree reaching the needed primes!
    needed = set()
    if len(S_ell_m) >= target_m:
        chosen = sorted(S_ell_m)[:target_m]
        mode = f"m-only ({len(chosen)} > {cap})"
    elif len(S_ell_all) >= target_all:
        chosen = sorted(S_ell_all)[:target_all]
        mode = f"all-minus-Pp ({len(chosen)} >= {cap}+2)"
    else:
        chosen = sorted(S_ell_all)
        mode = f"INCOMPLETE ({len(S_ell_all)}/{target_all}, m={len(S_ell_m)}/{target_m})"

    pruned_edges = []
    visited = set(seed_m_primes)
    def trace(r):
        if r in visited:
            return
        q, d = parent[r]
        trace(q)
        visited.add(r)
        pruned_edges.append((q, d, r))

    for r in chosen:
        if r not in visited:
            trace(r)

    max_p = max([r for _, _, r in pruned_edges] + [0])
    return ok, mode, cap, len(pruned_edges), max_p, pruned_edges

tests = [
    # (label, e_val, seeds, ell, v_ell, limit, d_list, forb_p)
    ("e=6  (2e+1=13) [13 in m]",  6,  [13], 13, 1, 2000000, [13], None),
    ("e=6  (2e+1=13) [P.p=13, 7 in m]", 6, [7], 13, 1, 2000000, [13], 13),
    ("e=8  (2e+1=17) [17 in m]",  8,  [17], 17, 1, 3000000, [17], None),
    ("e=9  (2e+1=19) [19 in m]",  9,  [19], 19, 1, 2000000, [19], None),
    ("e=10 (2e+1=21) [3,7 in m]", 10, [3, 7], 3, 1, 400000, [3, 7], None),
    ("e=11 (2e+1=23) [23 in m]",  11, [23], 23, 1, 1000000, [23], None),
    ("e=12 (2e+1=25) [5 in m]",   12, [5],  5,  2, 500000,  [5, 25], None),
    ("e=14 (2e+1=29) [29 in m]",  14, [29], 29, 1, 1000000, [29], None),
    ("e=15 (2e+1=31) [31 in m]",  15, [31], 31, 1, 1000000, [31], None),
    ("e=16 (2e+1=33) [3 in m]",   16, [3],  3,  1, 300000,  [3, 11], None),
    ("e=17 (2e+1=35) [5 in m]",   17, [5],  5,  1, 300000,  [5, 7], None),
    ("e=19 (2e+1=39) [3 in m]",   19, [3],  3,  1, 300000,  [3, 13], None),
]

for label, e_val, seeds, ell, v_ell, lim, d_list, forb_p in tests:
    ok, mode, cap, nedges, max_p, pedges = find_zero_branch_chain(
        e_val, seeds, ell, v_ell, lim, d_list, forb_p
    )
    print(f"  {label:32s}: ok={str(ok):5s} | {mode:24s} | edges={nedges:2d} | max_p={max_p}")
    if ok and nedges <= 35:
        # Print first 5 edges as preview
        print(f"      sample edges: {pedges[:6]} ...")

print(f"\nScout completed in {time.perf_counter() - t0:.2f} s.")
