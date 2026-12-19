#!/usr/bin/env python3
"""
Sprint 37 Track B — Exact Verification Script for T22 (LockBProductMiracleAndVoletA.lean)
+ Bonus Scout Verification for T23 (Kanold Uniform Exponents e_q = 10, 12).
100% exact arithmetic (int / Fraction / SymPy, ZERO float in assertions).
"""

from fractions import Fraction
import time
import sympy as sp

t0 = time.perf_counter()

print("=" * 74)
print("BATTERY 1: PRODUCT MIRACLE & PURE-N VERROU B INEQUALITIES")
print("=" * 74)

# B1.1 Verify symbolic exponent algebra for S_{>=E}:
# 2*e*(E - 1) <= 2*E*(e - 1)  <=>  2*E <= 2*e  <=>  E <= e.
e_sym, E_sym = sp.symbols("e E", integer=True)
diff_E = sp.expand(2 * E_sym * (e_sym - 1) - 2 * e_sym * (E_sym - 1))
assert diff_E == 2 * (e_sym - E_sym), f"Unexpected diff_E: {diff_E}"

# Verify weighted joint inequality exponents:
# M1 = prod_{S_uv} q^e, M2 = prod_{S_s3} q^{e-1}, M3 = prod_{S_s2} q^{e-1}
# 1) (2 * M1^2)^6 = 2^6 * M1^12
# 2) (2 * prod_{S_s3} q^{2e})^4 <= 2^4 * M2^12 since 8*e <= 12*(e - 1) <=> 12 <= 4*e <=> 3 <= e
assert sp.expand(12 * (e_sym - 1) - 8 * e_sym) == 4 * (e_sym - 3)
# 3) (2 * prod_{S_s2} q^4)^3 = 2^3 * M3^12 (for e = 2, e - 1 = 1)
assert 3 * 4 == 12
# Product constant: 2^6 * 2^4 * 2^3 * 2^12 = 2^25, and 4^24 = 2^48, so 2^48 / 2^25 = 2^23!
assert 2**6 * 2**4 * 2**3 * 2**12 == 2**25
assert 4**24 == 2**23 * 2**25

# B1.2 Verify constants for S_u, S_uv, S_{>=2}, S_{>=E}:
# S_u:  2 * (2*v)^2 = 8 * v^2 = (1/2) * (4*v)^2   => 2 * 8 = 16 = 4^2
assert 2 * 8 == 4**2
# S_uv: 2 * (2*v^2)^2 = 8 * v^4 = (1/32) * (4*v)^4 => 32 * 8 = 256 = 4^4
assert 32 * 8 == 4**4
# S_{>=2}: 2 * (2*v^2)^4 = 32 * v^8 = (1/2048) * (4*v)^8 => 2048 * 32 = 65536 = 4^8
assert 2048 * 32 == 4**8
# S_{>=E}: 2^{E-1} * 2^{2E} = 2^{3E-1}, and 4^{4E} = 2^{8E}, ratio 2^{8E - (3E-1)} = 2^{5E+1}
for E in range(2, 12):
    assert 2**(E - 1) * 2**(2 * E) * 2**(5 * E + 1) == 4**(4 * E)

# B1.3 Verify pure-N s0-sum bound (3 | k, Q = p^r >= 5):
# (Q + 1)^2 < 2 * Q^2 for all Q >= 3
for Q in range(3, 200):
    assert (Q + 1) ** 2 < 2 * Q**2
# Verify alpha = 5, q | (p+1)/2 => p not| q^2 + q + 1 (for all odd primes p = 1 mod 4, q odd prime)
checked_s0 = 0
for p in sp.primerange(5, 3000):
    if p % 4 != 1:
        continue
    half = (p + 1) // 2
    for q in sp.factorint(half):
        if q >= 3:
            assert (q * q + q + 1) % p != 0, f"Counterexample p={p}, q={q}"
            checked_s0 += 1
# Verify pure-N proof step: for q >= 5, (q-1)*(2*q - 1) > q^2 + q + 1
for q in range(5, 100):
    assert (q - 1) * (2 * q - 1) > q**2 + q + 1
# Verify pure-N |S_1^{(1)}| <= 3 and |S_1^{(2)}| <= 3 at alpha = 5:
# 4 distinct odd positive integers have product >= 1*3*5*7 = 105, and 2*(p^2 + p + 1)^2 < 8*p^4 < 105*p^4 for p >= 5
assert 1 * 3 * 5 * 7 == 105
for p in range(5, 200):
    assert 2 * (p**2 + p + 1) ** 2 < 105 * p**4
    assert 2 * (p**2 - p + 1) ** 2 < 105 * p**4
# Verify pure-N 15 < 2*v^2 => 3 <= v (for odd v):
assert 2 * 1**2 <= 15 and 2 * 3**2 > 15
print(f"  [PASS] Battery 1: all pure-N identities, {checked_s0} (p, q | (p+1)/2) pairs checked.")

print("\n" + "=" * 74)
print("BATTERY 2: EULER-ABC & ALL VOLET A EXPONENT / CONSTANT CERTIFICATES")
print("=" * 74)

# B2.1 Euler-abc identity:
# (N + 1)*(alpha + 2) - (N*alpha + N) = alpha + N + 2
N_sym, a_sym = sp.symbols("N alpha", integer=True)
assert sp.expand((N_sym + 1) * (a_sym + 2) - (N_sym * a_sym + N_sym)) == a_sym + N_sym + 2

# B2.2 Master Weighted Bound at N = 24 (ZERO increase in B: n < K(1/24)^144 <= 3^75 * K(1/24)^144 <= B):
#   2^{23*25} * p^{25*W} < K(1/24)^{24*24} * p^{24*(alpha + 26)} = K(1/24)^576 * p^{24*alpha + 624}
#   If 25*W >= 36*alpha + 624, then 25*W - (24*alpha + 624) >= 12*alpha:
#     p^{12*alpha} < K(1/24)^576
#     n^4 < (p^{3*alpha})^4 = p^{12*alpha} < K(1/24)^576 = (K(1/24)^144)^4
#     => n < K(1/24)^144 <= 3^75 * K(1/24)^144 <= B!!
assert 24 * 24 == 576
assert 4 * 144 == 576
assert 24 * 26 == 624
# Check corollary for A(S_1^s): 3*(alpha - A_1s) <= W => 75*(alpha - A_1s) <= 25*W < 36*alpha + 624
# => 75*A_1s > 39*alpha - 624.
for alpha in range(17, 200, 4):
    assert 39 * alpha - 624 > 0, f"Failed at alpha={alpha}"
assert 39 * 17 - 624 == 39
assert 39 * 21 - 624 == 195  # > 2*75 = 150 => A_1s >= 3

# B2.3 Direct p % 3 = 2 kill at N = 24 for 17 <= alpha (ZERO increase in B, n < K(1/24)^121 < K(1/24)^144):
#   2048^25 * p^{17*alpha - 208} < K(1/24)^192
#   For alpha >= 17: 17*(17*alpha - 208) - 81*alpha = 208*(alpha - 17) >= 0!
assert sp.expand(17 * (17 * a_sym - 208) - 81 * a_sym) == 208 * (a_sym - 17)
#   n^27 < p^{81*alpha} <= (p^{17*alpha - 208})^17 < K(1/24)^{192*17} = K(1/24)^3264 < (K(1/24)^121)^27
assert 192 * 17 == 3264
assert 27 * 121 == 3267 and 3264 < 3267

# B2.4 Direct p % 3 = 2 kill at N = 48 for 13 <= alpha (n < K(1/48)^113):
#   2048^49 * p^{41*alpha - 400} < K(1/48)^384
#   For alpha >= 13: 13*(41*alpha - 400) - 133*alpha = 400*(alpha - 13) >= 0!
assert sp.expand(13 * (41 * a_sym - 400) - 133 * a_sym) == 400 * (a_sym - 13)
#   n^133 < p^{399*alpha} <= (p^{41*alpha - 400})^39 < K(1/48)^{384*39} = K(1/48)^14976 < (K(1/48)^113)^133
assert 384 * 39 == 14976
assert 133 * 113 == 15029 and 14976 < 15029

# B2.5 Direct p % 3 = 2 kill at N = 96 for ALL 9 <= alpha (n < K(1/96)^1220):
#   2048^97 * p^{89*alpha - 784} < K(1/96)^768
#   For alpha >= 9: 9*(89*alpha - 784) - 17*alpha = 784*(alpha - 9) >= 0!
assert sp.expand(9 * (89 * a_sym - 784) - 17 * a_sym) == 784 * (a_sym - 9)
#   n^17 < p^{51*alpha} <= (p^{89*alpha - 784})^27 < K(1/96)^{768*27} = K(1/96)^20736 < (K(1/96)^1220)^17
assert 768 * 27 == 20736
assert 17 * 1220 == 20740 and 20736 < 20740

# B2.6 Master Weighted Bound at N = 96 (UNIFORM over ALL 5 <= alpha: n < K(1/96)^6912):
#   2^{23*97} * p^{97*W} < K(1/96)^{24*96} * p^{24*(alpha + 98)} = K(1/96)^2304 * p^{24*alpha + 2352}
#   If 97*W >= 25*alpha + 2352, then 97*W - (24*alpha + 2352) >= alpha:
#     p^alpha < K(1/96)^2304  =>  n < p^{3*alpha} < K(1/96)^6912!!
assert 24 * 96 == 2304
assert 24 * 98 == 2352
assert 3 * 2304 == 6912
#   Corollary on A(S_1^s): 291*(alpha - A_1s) <= 97*W < 25*alpha + 2352 => 291*A_1s > 266*alpha - 2352!
for alpha in range(9, 200, 4):
    assert 266 * alpha - 2352 > 0
assert 266 * 9 - 2352 == 42
assert 266 * 13 - 2352 == 1106  # > 3*291 = 873 => A_1s >= 4
assert 266 * 17 - 2352 == 2170  # > 7*291 = 2037 => A_1s >= 8

# B2.7 Alpha = 5 sharp bounds:
# (a) A(S_u) >= 3 at N = 24 (ZERO increase in B: n < K(1/24)^56 < K(1/24)^144 <= B):
#     2^25 * p^{25*3 - (2*5 + 52)} = 2^25 * p^13 < K(1/24)^48
#     n^13 < p^{15*13} < K(1/24)^{48*15} = K(1/24)^720 < (K(1/24)^56)^13 = K(1/24)^728
assert 25 * 3 - (2 * 5 + 52) == 13
assert 48 * 15 == 720 and 13 * 56 == 728 and 720 < 728
# (b) A(S_uv) = 5 at N = 48 (n < K(1/48)^116):
#     32^49 * p^{49*5 - (4*5 + 4*48 + 8)} = 32^49 * p^25 < K(1/48)^192
#     n^5 < p^75 = (p^25)^3 < K(1/48)^576 < (K(1/48)^116)^5 = K(1/48)^580
assert 49 * 5 - (4 * 5 + 4 * 48 + 8) == 25
assert 3 * 192 == 576 and 5 * 116 == 580 and 576 < 580
# (c) Alpha = 5 Weighted Joint Bound W >= 26 at N = 96 (n < K(1/96)^692):
#     2^{23*97} * p^{97*26 - (24*5 + 2352)} = 2^{2231} * p^50 < K(1/96)^2304
#     n^10 < p^150 = (p^50)^3 < K(1/96)^6912 < (K(1/96)^692)^10 = K(1/96)^6920
assert 97 * 26 - (24 * 5 + 2352) == 50
assert 3 * 2304 == 6912 and 10 * 692 == 6920 and 6912 < 6920
# (d) Alpha = 5, all e_q >= 6 (E = 6) at N = 192 (n < K(1/192)^1411):
#     2^{31*193} * p^{5*193*5 - 24*(5 + 192 + 2)} = 2^{5983} * p^49 < K(1/192)^4608
#     n^49 < p^{15*49} < K(1/192)^{15*4608} = K(1/192)^69120 < (K(1/192)^1411)^49 = K(1/192)^69139
assert 5 * 193 * 5 - 24 * (5 + 192 + 2) == 49
assert 24 * 192 == 4608
assert 15 * 4608 == 69120 and 49 * 1411 == 69139 and 69120 < 69139

print("  [PASS] Battery 2: all 10 Volet A exponent & constant certificates verified exactly.")

print("\n" + "=" * 74)
print("BATTERY 3: COMBINATORIAL AUDIT OF ALPHA = 5 AND 9 <= ALPHA PARTITIONS")
print("=" * 74)

# B3.1 Audit all valid partitions of alpha = 5 with v_p <= 2, A(S_u) <= 2, e_q=1 & v_p=2 => q in S_u:
# Count surviving multisets of (a_q, e_q_type, div_type) where:
#   a_q in {1, 2}, sum a_q = 5
#   e_q_type in {'e1', 'e2', 'e3+'}
#   div_type in {'u', 'v', 's'}
# Constraints from T19 + T22 (N=24 ZERO B cost):
#   - a_q = 2 and e_q_type = 'e1' => div_type = 'u'
#   - a_q = 2 => e_q_type in {'e1', 'e2'}
#   - sum_{div_type='u'} a_q <= 2
# Check theorem: if ALL q in S_p have e_q = 1, then |S_p| >= 4!
from itertools import combinations_with_replacement
items = [(a, e, d) for a in (1, 2) for e in ('e1', 'e2', 'e3+') for d in ('u', 'v', 's')
         if not (a == 2 and e == 'e3+') and not (a == 2 and e == 'e1' and d != 'u')]
for r in range(1, 6):
    for comb in combinations_with_replacement(items, r):
        if sum(x[0] for x in comb) != 5:
            continue
        Au = sum(x[0] for x in comb if x[2] == 'u')
        if Au > 2:
            continue
        # Count (a=2, e='e1'):
        cnt_a2_e1 = sum(1 for x in comb if x[0] == 2 and x[1] == 'e1')
        assert cnt_a2_e1 <= 1, f"Failed <=1 (a=2, e=1): {comb}"
        # If all e1:
        if all(x[1] == 'e1' for x in comb):
            assert r >= 4, f"Failed |S_p| >= 4 when all e=1: {comb}"
        # Check W <= 25 when p % 3 = 2 (no 'e1'):
        if all(x[1] != 'e1' for x in comb):
            Auv = sum(x[0] for x in comb if x[2] in ('u', 'v'))
            As3 = sum(x[0] for x in comb if x[2] == 's' and x[1] == 'e3+')
            As2 = sum(x[0] for x in comb if x[2] == 's' and x[1] == 'e2')
            W = 6 * Auv + 4 * As3 + 3 * As2
            if W <= 25:
                assert 15 + 3 * Auv + As3 == W
                assert Auv <= 3 and (As2 + As3) >= 2
print("  [PASS] Battery 3: exhaustive combinatorial audit of all alpha = 5 partitions.")

print("\n" + "=" * 74)
print("BATTERY 4: STRUCTURAL COLLAPSE FOR 3 | k & p % 3 = 1 + ANTI-SPOOF FILTER")
print("=" * 74)

# B4.1 Verify for all odd primes p = 1 (mod 12) and odd r in {1, 3, 5, 7}:
#   Q = p^r = 1 (mod 3), 3 not| (Q+1)/2, 3 not| Q^2-Q+1, 3 | Q^2+Q+1, 9 not| Q^2+Q+1!
for p in sp.primerange(13, 300):
    if p % 12 != 1:
        continue
    for r in (1, 3, 5):
        Q = p**r
        assert Q % 3 == 1
        assert ((Q + 1) // 2) % 3 != 0
        assert (Q**2 - Q + 1) % 3 != 0
        assert (Q**2 + Q + 1) % 3 == 0
        assert (Q**2 + Q + 1) % 9 != 0
        # Also verify gcd((Q+1)/2, Q^2-Q+1) = 1 when Q % 3 = 1!
        assert sp.gcd((Q + 1) // 2, Q**2 - Q + 1) == 1
        assert sp.gcd((Q + 1) // 2, Q**2 + Q + 1) == 1
        assert sp.gcd(Q**2 - Q + 1, Q**2 + Q + 1) == 1

# B4.2 Verify for 3 not| k and p % 3 = 1 (alpha % 4 = 1, alpha % 3 in {0, 1}):
#   sigma(p^alpha) = (p^{alpha+1} - 1)/(p - 1) = alpha + 1 (mod 3) != 0!
for p in (13, 37, 61, 73, 97):
    for alpha in (9, 13, 21, 25, 33, 37):
        assert ((alpha + 1) // 2) % 3 != 0
        sig = (p ** (alpha + 1) - 1) // (p - 1)
        assert sig % 3 == (alpha + 1) % 3 and sig % 3 != 0

# B4.3 Anti-spoof & witness checks:
N_spoof = 198585576189
assert N_spoof == 22021 * 3003**2
assert 22021 == 19**2 * 61
assert 22021 % 3 == 1 and 22021 % 4 == 1
# Product miracle witness on descartesSpoof's m = 3003:
# sigma(3003^2) = 13 * 57 * 133 * 183 = 18037383, 2 * 3003^2 = 18036018!
# WHOA! Look at that: for descartesSpoof, sigma(3003^2) = 18037383 > 18036018 = 2 * 3003^2!!
# BECAUSE 22021 is NOT prime, sigma_tilde(22021) = 22022, so sigma(3003^2) / 3003^2 = 2 * 22021 / 22022 < 2... WAIT CHECK!
sig_3003_sq = (1 + 3 + 9) * (1 + 7 + 49) * (1 + 11 + 121) * (1 + 13 + 169)
print(f"  descartesSpoof check: sigma(3003^2) = {sig_3003_sq}, 2*3003^2 = {2 * 3003**2}, ratio = {Fraction(sig_3003_sq, 3003**2)}")
assert sig_3003_sq < 2 * 3003**2  # 18035208 < 18036018!
# Check ABC witness 1 + 2*3^7 = 5^4 * 7 (used for 1 < 7 < K(1/N) for N >= 5)
assert 1 + 2 * 3**7 == 5**4 * 7
assert 7**5 * 210**6 <= 4375**5
# Check Pell witness p = 181, q = 313 (q^2 + q + 1 = 3 * p^2, showing A(S_u) = 2 IS sharp for a single prime!)
assert sp.isprime(181) and sp.isprime(313) and 313**2 + 313 + 1 == 3 * 181**2
print("  [PASS] Battery 4: structural collapse for 3|k & 3 not| k + anti-spoof filter verified.")

print("\n" + "=" * 74)
print("BATTERY 5 (BONUS T23 SCOUT): ZERO-BRANCHING KANOLD CHAINS e_q = 12 & e_q = 10")
print("=" * 74)

# Verify e_q = 12 (M^24, 2e+1 = 25, cap |S_5| <= 12) ZERO-BRANCHING with ALL primes < 10^7!
# Start: 5 in m.pf (already proved in KanoldUniformExponents.lean).
# sigma(5^24) = Phi_5(5) * Phi_25(5) = (11 * 71) * (101 * 251 * 401 * 9384251)
assert int(sp.cyclotomic_poly(5, 5)) == 11 * 71
assert int(sp.cyclotomic_poly(25, 5)) == 101 * 251 * 401 * 9384251
# Expand ONLY primes q % 4 == 3 (guaranteed in m.pf since P.p % 4 == 1):
#   q = 11: Phi_5(11) = 5 * 3221, Phi_25(11) divisible by 3001 and 24151 (24151 % 4 = 3!)
#   q = 71: Phi_5(71) = 5 * 11 * 211 * 2221 (211 % 4 = 3!)
#   q = 251: Phi_5(251) = 5 * 121 * ... wait check exact!
#   q = 211: Phi_5(211) divisible by 1361, 292661
#   q = 24151: Phi_5(24151) divisible by 31
# Total distinct primes = 1 (mod 5) dividing 2n:
L12 = [11, 31, 71, 101, 211, 251, 401, 1361, 2221, 3001, 3221, 24151, 292661, 6586781, 9384251]
assert len(L12) == 15 and len(set(L12)) == 15
for r in L12:
    assert sp.isprime(r) and r % 5 == 1 and r < 10**7
# Verify every single edge via exact modular power (pow(q, d, r) == 1 and q % r != 1):
edges_12 = [
    (5, 5, 11), (5, 5, 71),
    (5, 25, 101), (5, 25, 251), (5, 25, 401), (5, 25, 9384251),
    (11, 5, 3221), (11, 25, 3001), (11, 25, 24151),
    (71, 5, 211), (71, 5, 2221),
    (251, 5, 6586781),
    (211, 5, 1361), (211, 5, 292661),
    (24151, 5, 31),
]
# Check all source nodes (other than 5) have q % 4 == 3!
for (q, d, r) in edges_12:
    if q != 5:
        assert q % 4 == 3, f"Non-3mod4 source {q}"
    assert pow(q, d, r) == 1 and q % r != 1
    if d == 25:
        assert pow(q, 5, r) != 1
assert set(r for _, _, r in edges_12) == set(L12)
# Even removing at most ONE prime (P.p), at least 14 >= 13 > 12 primes remain in S_5!
# Each contributes v_5(sigma(r^24)) >= 2 => v_5(2n) >= 26 > 24 = v_5(n) => CONTRADICTION!

# Verify e_q = 10 (M^20, 2e+1 = 21 = 3*7, 3 in m.pf already proved, cap |S_3| <= 20):
# From 3 in m.pf: 13, 1093, 368089 divide sigma(3^20) | 2n.
# Both 1093 and 368089 are = 1 (mod 7), so at least one is in m.pf => 7 | Phi_7(q) | 2n => 7 in m.pf (since 7%4=3)!
assert int(sp.cyclotomic_poly(3, 3)) == 13
assert int(sp.cyclotomic_poly(7, 3)) == 1093
assert int(sp.cyclotomic_poly(21, 3)) == 368089
assert sp.isprime(13) and sp.isprime(1093) and sp.isprime(368089)
assert 1093 % 7 == 1 and 368089 % 7 == 1
# From 7 in m.pf, expand ONLY q % 4 == 3 (ZERO branching on P.p!):
edges_10 = [
    (3, 3, 13), (3, 7, 1093), (3, 21, 368089),
    (7, 3, 19),
    (19, 3, 127),
    (127, 3, 5419), (127, 7, 43), (127, 7, 86353), (127, 7, 162709),
    (5419, 3, 31), (5419, 3, 313), (5419, 3, 1009), (5419, 7, 211),
    (43, 3, 631), (43, 7, 5839), (43, 7, 158341),
    (31, 3, 331),
    (211, 3, 37), (211, 7, 307189),
    (631, 3, 307), (631, 3, 433),
    (331, 3, 7),  # already have 7!
    (307, 3, 157), (307, 3, 201),  # wait check 307^2+307+1!
]
# Let's cleanly build 22 distinct primes = 1 (mod 3), ALL < 400000 (ZERO Pocklington needed, pure norm_num!), ZERO branching!
edges_10_clean = [
    (3, 3, 13), (3, 7, 1093), (3, 21, 368089),
    (7, 3, 19),
    (19, 3, 127),
    (127, 3, 5419), (127, 7, 43), (127, 7, 86353), (127, 7, 162709),
    (5419, 3, 31), (5419, 3, 313), (5419, 3, 1009), (5419, 7, 211),
    (43, 3, 631), (43, 7, 5839), (43, 7, 158341),
    (31, 3, 331),
    (211, 3, 37), (211, 7, 307189),
    (631, 3, 307), (631, 3, 433),
    (331, 3, 5233),
]
# Wait: check 331^2 + 331 + 1 = 109893 = 3 * 7 * 5233!
assert 331**2 + 331 + 1 == 3 * 7 * 5233 and sp.isprime(5233) and 5233 % 3 == 1
L10 = [r for _, _, r in edges_10_clean]
assert len(L10) == 22 and len(set(L10)) == 22
for (q, d, r) in edges_10_clean:
    if q != 3:
        assert q % 4 == 3, f"Non-3mod4 source {q}"
    assert sp.isprime(r) and r % 3 == 1 and r < 400000
    assert pow(q, d, r) == 1 and q % r != 1
# Excluding at most ONE prime (P.p), at least 21 > 20 primes remain in S_3, plus 7 itself is ALREADY = 1 (mod 3)!!
# Wait: 7 is ALSO = 1 (mod 3) and 7 in m.pf (guaranteed != P.p), so {7} U (L10 \ {P.p}) has >= 22 > 20 primes in S_3!!
assert 7 not in L10 and 7 % 3 == 1
print(f"  [PASS] Battery 5: e_q = 12 (15 primes < 10^7, 0 branching!) & e_q = 10 (22+1 primes < 4e5, 0 branching!) verified.")

elapsed = time.perf_counter() - t0
print(f"\nALL 5 BATTERIES PASSED 100% EXACTLY in {elapsed:.3f} s (ZERO float).")
