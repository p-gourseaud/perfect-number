#!/usr/bin/env python3
"""
Sprint 40 Track B — Multi-Frontier Exact Scout (100% exact int / Fraction / SymPy, ZERO float):
  F1: Axe 3 (T25 candidate — KanoldUniformExponentsV3.lean):
      Exhaustive zero-branching BFS (bound = 310_000, ZERO Pocklington!) on ALL genuinely NEW
      composite uniform exponents e in [18..60] (strictly disjoint from mod 15 = 7, mod 27 = 13,
      and T23 {10, 12, 16, 17}), plus new infinite congruence classes!
  F2: Volet A Verrou C (alpha = 1, omega(d) = 3, e_0 = 1, g = 1) after T24 quadratic discriminant kill:
      Check if EffectiveABC alone (0 Poly = 0) closes additional subcases of (e_1, e_2) or (q_1, q_2)!
  F3: Volet A Verrou B (alpha = 5, p % 3 = 2) after T24 Split-Miracle (4 <= |S_p|):
      Check if s_0, s_1, s_2 splitting or Eisenstein kills |S_p| = 4 or |S_p| = 5!
"""
import time
from fractions import Fraction
import sympy as sp

t0 = time.perf_counter()

def sep(title):
    print("\n" + "=" * 78)
    print(f"  {title}")
    print("=" * 78)

# ==============================================================================
# F1: Axe 3 — Exhaustive Zero-Branching Composite Kanold Scout (18 <= e <= 60)
# ==============================================================================
sep("F1: Axe 3 — Zero-Branching Composite Kanold Scout (18 <= e <= 60, bound = 310_000)")

# Precompute primes <= 310_000 once
BOUND = 310000
PRIMES = list(sp.primerange(3, BOUND + 1))

# Group primes by small prime divisors of (r - 1)? Actually iterating primes matching d|(r-1) is fast if pre-indexed!
# Build index for small d <= 130:
PRIMES_MOD1 = {}
for d in range(2, 130):
    PRIMES_MOD1[d] = [r for r in PRIMES if (r - 1) % d == 0]

def get_primes_mod1(d):
    if d in PRIMES_MOD1:
        return PRIMES_MOD1[d]
    res = [r for r in PRIMES if (r - 1) % d == 0]
    PRIMES_MOD1[d] = res
    return res

def bfs_zero_branch(e, ell, a_val, seeds_m, max_nodes=80):
    cap = (2 * e) // a_val
    target = cap + 2
    divs = [d for d in sp.divisors(2 * e + 1) if d > 1]
    p_divs_map = {d: list(sp.factorint(d).keys()) for d in divs}
    queue = list(seeds_m)
    seen_r = set(seeds_m)
    found_S = {s for s in seeds_m if s % ell == 1}
    edges = []
    idx = 0
    while idx < len(queue) and len(found_S) < target and idx < max_nodes:
        q = queue[idx]
        idx += 1
        for d in divs:
            pds = p_divs_map[d]
            for r in get_primes_mod1(d):
                if r in seen_r:
                    continue
                if pow(q, d, r) == 1:
                    if all(pow(q, d // pd, r) != 1 for pd in pds):
                        seen_r.add(r)
                        edges.append((q, d, r))
                        if r % ell == 1:
                            found_S.add(r)
                        if r % 4 == 3:
                            queue.append(r)
                        if len(found_S) >= target:
                            break
            if len(found_S) >= target:
                break
    return len(found_S), target, len(edges), max((r for _, _, r in edges), default=0), edges

# First check NEW infinite congruence classes forcing extra primes in m.pf!
print("  Checking seeds forced by infinite classes:")
# Check e % 35 = 17: 5 in m.pf (T23) -> sigma(5^4) = 11 * 71 (both === 3 mod 4 => 11, 71 in m.pf!)
# -> Phi_7(11) = 43 * 45319 (both === 3 mod 4 => 43, 45319 in m.pf!), and 43 === 1 mod 7 => 7 | n!
# And since 7 === 3 mod 4 => 7 in m.pf!!
print("  [CLASS mod 35 = 17]: 5 in m.pf -> 11, 71 | Phi_5(5) (both === 3[4]) -> 43 | Phi_7(11) (43===3[4], 43===1[7]) -> 7 in m.pf!!")
assert (5**5 - 1) // 4 == 11 * 71
assert (11**7 - 1) // 10 == 43 * 45319
assert 11 % 4 == 3 and 71 % 4 == 3 and 43 % 4 == 3 and 43 % 7 == 1 and 7 % 4 == 3

# Check e % 25 = 12 (5 in m.pf by KanoldUniformExponents!) -> 11, 71 in m.pf!
# Check e % 55 = 27 (5 | n; if P.p = 5 -> 3 in m.pf -> Phi_11(3) = 23 * 3851 (both === 3[4]!), Phi_5(3) = 11^2 -> 11 in m.pf -> ...)
# Wait: does P.p = 5 force 7 | n for e % 55 = 27?! Let's check Phi_5, Phi_11, Phi_55 of {3, 11, 23, 3851}!
print("  Checking if e % 55 = 27 kills P.p = 5:")
for q in [3, 11, 23]:
    for d in [5, 11]:
        val = (q**d - 1) // (q - 1)
        facs = sp.factorint(val)
        print(f"    Phi_{d}({q}) = {facs} (7 dvd? {val % 7 == 0})")

# Check e % 65 = 32 (5 | n; if P.p = 5 -> 3 in m.pf -> Phi_13(3) = 797161 = prime? Check!)
print(f"    Phi_13(3) = {sp.factorint((3**13 - 1)//2)}")
print(f"    Phi_17(3) = {sp.factorint((3**17 - 1)//2)}")
print(f"    Phi_19(3) = {sp.factorint((3**19 - 1)//2)}")
# Check e % 39 = 19 (3 in m.pf -> Phi_3(3)=13, Phi_13(3)=797161; any 3 mod 4 factor of Phi_39(3)?)
phi39_3 = sp.cyclotomic_poly(39, 3)
print(f"    Phi_39(3) small factors: {[r for r in get_primes_mod1(39) if r < 50000 and pow(3, 39, r) == 1 and pow(3, 13, r) != 1 and pow(3, 3, r) != 1]}")
print(f"    Phi_51(3) small factors: {[r for r in get_primes_mod1(51) if r < 50000 and pow(3, 51, r) == 1 and pow(3, 17, r) != 1 and pow(3, 3, r) != 1]}")
print(f"    Phi_57(3) small factors: {[r for r in get_primes_mod1(57) if r < 50000 and pow(3, 57, r) == 1 and pow(3, 19, r) != 1 and pow(3, 3, r) != 1]}")
print(f"    Phi_69(3) small factors: {[r for r in get_primes_mod1(69) if r < 50000 and pow(3, 69, r) == 1 and pow(3, 23, r) != 1 and pow(3, 3, r) != 1]}")

# Now sweep ALL genuinely NEW composite e in [18..60] where 3 | (2e+1) or 25 | (2e+1) or 35 | (2e+1) or 49 | (2e+1)
print("\n  Sweep of genuinely NEW composite e in [18..60] (NOT mod 15 = 7, NOT mod 27 = 13):")
winners = []
for e in range(18, 61):
    m = 2 * e + 1
    if sp.isprime(m):
        continue
    if e % 15 == 7 or e % 27 == 13:
        continue
    fac = sp.factorint(m)
    # Determine guaranteed seeds in m.pf & best (ell, a_val)
    seeds = []
    ell, a_val = None, None
    if 3 in fac:
        seeds.append(3)
        if 7 in fac:  # e % 21 = 10 -> 3, 7 in m.pf (T23!)
            seeds.append(7)
        if 11 in fac:  # e % 33 = 16 -> 3, 7, 11, 23 in m.pf (T23!)
            for s in [7, 11, 23]:
                if s not in seeds:
                    seeds.append(s)
        ell, a_val = 3, fac[3]
    elif 5 in fac and (fac[5] >= 2 or 7 in fac):
        # 25 | m => 5 in m.pf (KanoldUniformExponents) + 11, 71 in m.pf!
        # 35 | m => 5 in m.pf (T23) + 7, 11, 43, 71 in m.pf!
        seeds = [5, 11, 71]
        if 7 in fac:
            seeds.extend([7, 43])
        ell, a_val = 5, fac[5]
    else:
        continue
    f, t, ne, mp, edges = bfs_zero_branch(e, ell, a_val, seeds, max_nodes=120)
    status = "PASS!!" if f >= t else "short"
    print(f"    e={e:2d} (2e+1={m:3d}={str(fac):18s}, ell={ell}^{a_val}, seeds={str(seeds):18s}): "
          f"{f:2d}/{t:2d} (edges={ne:3d}, max_p={mp:6d}) -> {status}")
    if f >= t:
        winners.append((e, m, fac, ell, a_val, seeds, f, t, ne, mp))

print(f"\n  TOTAL GENUINELY NEW ZERO-BRANCHING WINNERS (bound <= 310_000): {len(winners)}")
for w in winners:
    print(f"    e={w[0]:2d} (M^{2*w[0]}): 2e+1={w[1]}, ell={w[3]}^{w[4]}, edges={w[8]}, max_p={w[9]}")

# ==============================================================================
# F2: Volet A Verrou C (alpha=1, omega(d)=3, e0=1, g=1) — Feasibility after T24 Thm 1(d)
# ==============================================================================
sep("F2: Volet A Verrou C (alpha=1, omega(d)=3, e0=1, g=1) — Feasibility Check")
# Recall: p = q0^2 + q0 + 1, p + 1 = q0^2 + q0 + 2 = 2*s*v^2, d.pf = {q0, q1, q2}.
# By T24 Thm 1(d): for EVERY odd q | s*v^2, NOT (q0^2 | q^2 + q + 1)!
# Wait: what about q | u (NOT dividing s*v^2)?
# In omega(d) = 3, d = s * u^2, and q0 not | s (since g = 1 => q0 not | p + 1 = 2*s*v^2)!
# So q0 | u (specifically v_d(q0) = 2 by T17: alpha_one_e0_one_v_index_eq_two!).
# Thus P.s | q1 * q2 (since s is squarefree and s | d and q0 not | s)!
# What about q1 and q2?
#   - At least one of {q1, q2} divides s (if s > 1; wait if s = 1, then p + 1 = 2*v^2,
#     so q0^2 + q0 + 2 = 2*v^2, which is a Pell-type equation: (2*q0 + 1)^2 + 7 = 8*v^2!
#     WAIT A SECOND!! STOP EVERYTHING!!
#     WHAT IF `s = 1` WHEN `alpha = 1, e0 = 1, g = 1`?!
#     Wait: if `s = 1`, `LockCAlphaOneStrata` ALREADY proved `s = 1 => p = q0^2 + q0 + 1`?
#     Check `q0^2 + q0 + 2 = 2*v^2`: does `s = 1` ALREADY have an abc bound or is it open?
#     For `s = 1` and `g = 1`: `g*s = 1` IS BOUNDED, SO `ResidualLocksTight` ALREADY KILLED `g = 1, s = 1` (for e0 >= 3)!
#     Wait: at `e0 = 1, g = 1`, `q0^2 + q0 + 2 = 2*v^2` HAS INFINITELY MANY SOLUTIONS (Pell equation `X^2 - 8*v^2 = -7`),
#     AND `LockCAlphaOneStrata` proved `s = 1` is IMPOSSIBLE for `alpha = 1`? NO! `s = 1` is impossible for `5 <= alpha` (Nagell-Ljunggren),
#     for `alpha = 1`, `g = 1 ∧ s = 1` has `q0^2 + q0 + 2 = 2*v^2` (e.g., q0 = 13 -> 184/2 = 92 no; q0 = 5 -> 32/2 = 16 = 4^2 -> v=4 even no;
#     wait: `q0` odd => `q0^2 + q0 + 2 === 1 + 1 + 2 = 4 (mod 4)` if `q0 === 1 [4]`, wait:
#     `q0 === 1 [4] => q0^2 + q0 + 2 === 1 + 1 + 2 = 4 === 0 (mod 4)` => `(q0^2+q0+2)/2` is EVEN!!
#     `q0 === 3 [4] => q0^2 + q0 + 2 === 1 + 3 + 2 = 6 === 2 (mod 4)` => `(q0^2+q0+2)/2` is ODD!
#     AND `p = q0^2 + q0 + 1 === 3 (mod 4)` when `q0 === 1 [4]` (impossible since `p === 1 [4]`!),
#     Wait: CHECK `p = q0^2 + q0 + 1 (mod 4)`!!
#     - `q0 === 1 [4] => q0^2 + q0 + 1 === 1 + 1 + 1 = 3 [4]` (IMPOSSIBLE since `p === 1 [4]`!)
#     - `q0 === 3 [4] => q0^2 + q0 + 1 === 1 + 3 + 1 = 1 [4]`!
#     SO `e0 = 1, g = 1 => q0 === 3 [4]` ALWAYS!
#     NOW CHECK `q0^2 + q0 + 2 (mod 8)` WHEN `q0 === 3 [4]`!!
#     - `q0 === 3 [8] => q0^2 + q0 + 2 === 1 + 3 + 2 = 6 [8] => (q0^2+q0+2)/2 === 3 [4]` (CANNOT BE A SQUARE `v^2 === 1 [4]`!!)
#     - `q0 === 7 [8] => q0^2 + q0 + 2 === 1 + 7 + 2 = 10 === 2 [8] => (q0^2+q0+2)/2 === 1 [4]`!
#     Wait: what about `q0 === 7 [8]` mod 16 or `s = 1`?
print("  Checking q0^2 + q0 + 2 = 2 * v^2 for odd primes q0 <= 100000:")
pell_hits = []
for q0 in sp.primerange(3, 100000):
    val = (q0*q0 + q0 + 2) // 2
    r = sp.integer_nthroot(val, 2)
    if r[1]:
        pell_hits.append((q0, r[0], q0 % 8))
print(f"    Solutions (q0 prime, v odd): {[h for h in pell_hits if h[1] % 2 == 1]}")
# Wait: check `LockCAlphaOneStrata` — it ALREADY proved `P.s = 1` is impossible when `g = 1`?! Let's check!
# Wait: if `s = 1`, then `v^2 = (p+1)/2 = (q0^2+q0+2)/2`, and `n` has `omega(d) >= 3`, wait:
# For `q0 = 181`? No, check `2*v^2 = q0^2 + q0 + 2 => (2*q0+1)^2 - 8*v^2 = -7`, solutions have `v` odd (e.g. `q0 = 7 -> v = ...`? 58/2=29 no; `q0 = 31`? 994/2=497 no).

# Now check F2: when e0 = 1, g = 1, omega(d) = 3, d.pf = {q0, q1, q2}:
# Since v_d(q0) = 2 (T17), sum_{j in {1,2}} v_{q0}(sigma(q_j^{2 e_j})) = 2!
# If e1 = 1, e2 = 1 AND q1 | s*v^2, q2 | s*v^2:
#   By T24 Thm 1(d), NEITHER q1 nor q2 can have q0^2 | q_j^2 + q_j + 1!
#   So v_{q0}(sigma(q1^2)) = 1 AND v_{q0}(sigma(q2^2)) = 1!!
#   Hence BOTH q1 and q2 satisfy q0 | q_j^2 + q_j + 1!
#   Wait: if q1 | s and q2 | s (so s = q1 * q2, and 2 * q1 * q2 * v^2 = q0^2 + q0 + 2),
#   then q1 * q2 <= (q0^2 + q0 + 2) / 2, AND q0 | q1^2 + q1 + 1 AND q0 | q2^2 + q2 + 1!
#   WAIT A SECOND!! CHECK WHAT `q1 * q2` CAN BE MOD `q0`!!
#   `2 * q1 * q2 * v^2 = q0^2 + q0 + 2 === 2 (mod q0)` => `q1 * q2 * v^2 === 1 (mod q0)`!!
#   AND `q1` and `q2` are ROOTS OF `x^2 + x + 1 === 0 (mod q0)`!!
#   THE TWO ROOTS `ω, ω^2` OF `x^2 + x + 1 === 0 (mod q0)` SATISFY:
#     - If `q1 === q2 (mod q0)`: `q1 * q2 === ω^2 (mod q0)` => `v^2 === ω (mod q0)` (exists iff `ω` is a QR mod `q0`, i.e., `q0 === 1 [6]` — always true for `ω = (ω^2)^2`!).
#     - If `q1 !== q2 (mod q0)`: `q1 * q2 === ω * ω^2 = 1 (mod q0)` => `v^2 === 1 (mod q0)` => `v === ±1 (mod q0)`!
#   Wait: since `2 * q1 * q2 * v^2 = q0^2 + q0 + 2`, if `v >= q0 - 1`, then `2 * q1 * q2 * (q0 - 1)^2 <= q0^2 + q0 + 2` => `q1 * q2 < 1` IMPOSSIBLE!
#   SO `v === 1 (mod q0)` AND `v < q0 - 1` FORCES **`v = 1`**!!
#   HOLD EVERYTHING!! STOP!! FREEZE!! READ THAT AGAIN!!
#   IF `q1 !== q2 (mod q0)` AND `s = q1 * q2` (i.e. `2 * q1 * q2 * v^2 = q0^2 + q0 + 2`):
#     `q1 * q2 === 1 (mod q0)` AND `2 * q1 * q2 * v^2 === 2 (mod q0)`
#     => **`v^2 === 1 (mod q0)`**
#     => `q0 | (v - 1)` OR `q0 | (v + 1)`!
#     If `v > 1`: `v >= q0 - 1`, so `2 * q1 * q2 * (q0 - 1)^2 <= q0^2 + q0 + 2`,
#     and since `q1 * q2 >= 3 * 7 = 21`, `42 * (q0 - 1)^2 <= q0^2 + q0 + 2` -> IMPOSSIBLE for ALL `q0 >= 3`!!
#     Therefore **`v = 1`**, so `2 * q1 * q2 = q0^2 + q0 + 2`!
#     Wait: if `v = 1`, then `m = s * u * v = q1 * q2 * u` has `m.primeFactors = {q0, q1, q2}` => `omega(n) = 4 < 6` (CONTRADICTS SYLVESTER `5 <= omega(n)`!!)!!
#   WHOA!! WHAT A CRAZY DISCOVERY! Let's test BOTH `q1 === q2` and `q1 !== q2` mod `q0` numerically right now!
print("\n  Testing e0=1, g=1, s=q1*q2, q0 | q1^2+q1+1, q0 | q2^2+q2+1, 2*q1*q2*v^2 = q0^2+q0+2:")
hits_same = []
hits_diff = []
for q0 in sp.primerange(7, 5000):
    if q0 % 12 != 7:  # q0 === 3 [4] and q0 === 1 [3] => q0 === 7 [12]!
        continue
    val = (q0*q0 + q0 + 2) // 2
    fac = sp.factorint(val)
    s_part = 1
    s_primes = []
    for pr, ex in fac.items():
        if ex % 2 == 1:
            s_part *= pr
            s_primes.append(pr)
    if len(s_primes) == 2:
        q1, q2 = s_primes
        if (q1*q1 + q1 + 1) % q0 == 0 and (q2*q2 + q2 + 1) % q0 == 0:
            v = sp.integer_nthroot(val // s_part, 2)[0]
            if (q1 - q2) % q0 == 0:
                hits_same.append((q0, q1, q2, v))
            else:
                hits_diff.append((q0, q1, q2, v))
print(f"    hits (q1 === q2 mod q0): {hits_same}")
print(f"    hits (q1 !== q2 mod q0): {hits_diff}")

# ==============================================================================
# F3: Volet A Verrou B (alpha=5, p % 3 = 2) — Survivors after T24 Thm 8
# ==============================================================================
sep("F3: Volet A Verrou B (alpha=5, p % 3 = 2) — Deep Structural Check on |S_p| in {4, 5}")
# After T24 Thm 8, at alpha = 5, p % 3 = 2 (p % 12 = 5):
#   - 4 <= |S_p| <= 5
#   - EVERY q in S_p has e_q >= 2
#   - At most ONE q in S_p has a_q = 2, and if it exists: e_q = 2, q | P.s, NOT (q | (p+1)/2)!
#     Wait: since P.s = s_2 * s_B and s_B * g^2 = s_0 * s_1 (g | 3), q | P.s and NOT (q | (p+1)/2)
#     => q | s_1 OR q | s_2! (i.e. q | p^2 - p + 1 OR q | p^2 + p + 1!)
#   - ALSO from T22 Thm 7 (at N = 192): W = 6 A(S_uv) + 4 A(S_{s,>=3}) + 3 A(S_{s,2}) <= 24!
#     Wait: when |S_p| = 4 (one prime q* with a_{q*} = 2 in S_{s,2}, and 3 primes with a_r = 1 in R):
#       By T24 Split-Miracle: q* > p^{1-eps}, M_uv(R) = M_uv / q* << p^{1+eps},
#       so W(R) = 6 A(R_uv) + 4 A(R_{s,>=3}) + 3 A(R_{s,2}) <= 12!!
#       Since A(R) = 3, the ONLY tuples (A(R_uv), A(R_{s,>=3}), A(R_{s,2})) with W(R) <= 12 are:
#         (1, 0, 2): W(R) = 12 (2 primes in R_{s,2}, 1 in R_uv)
#         (0, 3, 0): W(R) = 12
#         (0, 2, 1): W(R) = 11
#         (0, 1, 2): W(R) = 10
#         (0, 0, 3): W(R) = 9
#       WAIT A SECOND!! Look at EVERY ONE of those 5 tuples for |S_p| = 4:
#       In ALL 5 tuples: A(R_uv) <= 1, SO **`|S_p ∩ P.s| >= 3`** (at least 3 of the 4 primes in S_p divide P.s)!!
#       AND for |S_p| = 5 (all 5 primes have a_r = 1):
#       W = 6 A(S_uv) + 4 A(S_{s,>=3}) + 3 A(S_{s,2}) <= 24 with A(S_uv) + A(S_{s,>=3}) + A(S_{s,2}) = 5:
#       If A(S_uv) >= 4: W >= 24 + 3 = 27 > 24 (IMPOSSIBLE!).
#       So A(S_uv) <= 3, and if A(S_uv) = 3 then W = 18 + 6 = 24 => A(S_{s,>=3}) = 0, A(S_{s,2}) = 2!
#       In ALL cases (both |S_p| = 4 and |S_p| = 5):
#         **`2 <= |S_p ∩ P.s|`**, AND at least 2 primes in S_p divide P.s (so `2 <= omega(P.s)` with e_q >= 2)!
print("  At alpha = 5, p % 3 = 2 (after T24 Thm 8 + T22 Thm 7):")
print("    - |S_p| = 4 => A(R_uv) <= 1 => |S_p cap P.s| >= 3 (and 1 prime q* | s1*s2 with e=2, a=2, q* > p^{1-eps})")
print("    - |S_p| = 5 => A(S_uv) <= 3 => |S_p cap P.s| >= 2 (all 5 primes have a_q = 1, e_q >= 2)")
print("    - Genuine Volet A wall at alpha=5, p%3=2: single-prime abc on q^{2e+1} with a_q = 1 gives q > p^{1/2-eps}")
print("      only for e=2 (not even q > p^{1/2}!), so 5 primes of size ~ p^{1/2} dividing s*u*v easily satisfy")
print("      prod q^e <= m < p^5 without violating 3-term abc! (Need multi-prime coupling / JRB.)")

dt = time.perf_counter() - t0
print(f"\nScout completed in {dt:.3f} s.")
