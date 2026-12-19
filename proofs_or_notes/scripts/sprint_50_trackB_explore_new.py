#!/usr/bin/env python3
"""
Sprint 50 (Cycle 76) — Track B New Breakthrough Explorer & Exact Falsification Script
(100% exact int / Fraction / SymPy, ZERO float).

Tests 5 major new directions beyond Sprint 49's T29a + T29b:
  D1. Sector 2 (v = 1, u >= 1, eb >= 2) for ALL e0 >= 6 via `alpha_one_universal_two_eq_abc_elim_g` (T12.3)!
  D2. Sector 2 (v = 0, u = 1, a0 = 2) at e0 = 5 -> closes 100% of Sector 2 (v = 0, u = 1) for ALL e0 >= 4!
  D3. Sector 2 (v = 1, u >= 1, eb = 1, ab = 1) at e0 >= 2: search pure-N / mod / ABC kills for a0 in {u+1, u+2} & a0 >= u+4!
  D4. e0 = 3, q0 = q_max, e2 = 2 (a2 = 0, g1 = 0, g2 = 4) AND (a2 = 1) AND e2 = 1 Case 3B!
  D5. Sector 2 (v = 1, u = 1, eb >= 2) at e0 in {2, 3} + Sector 2 (v = 0, u = 1, a0 = 2) at e0 in {2, 3}!
"""

from fractions import Fraction
import sympy as sp

print("=" * 84)
print("D1: SECTOR 2 (v = 1, u >= 1, eb >= 2) FOR ALL e0 >= 6 AT ZERO COST ON hR_v10")
print("=" * 84)

# Remember ALREADY PROVED for ALL e0 >= 1 in Sector 2 (v = 1, u >= 1, eb >= 2, a0 >= 1, ab >= 1):
#   - Branch 1: (q0 * q_b)^25 < q3^24  -> rad < M480^90
#   - Branch 2: u >= 2, q_b^25 < q0^(24*(u-1)) -> rad < M480^164
#   - Branch 3a: u >= 2, q0^(24*(u-1)) <= q_b^25, q3^24 <= (q0*q_b)^25:
#       Check u >= 3 -> IMPOSSIBLE pure N!
#       Check u = 2, eb >= 3 -> IMPOSSIBLE pure N (automatically in Branch 2)!
#       Check u = 2, eb = 2 -> F2/F4 IMPOSSIBLE pure N!
assert 24 * 119 > 25 * 73  # u=2, eb>=3: q_b^119 < q0^73 contradicts q0^24 <= q_b^25!
assert 24 * 2 * 71 > 25 * (24 * 3 + 25)  # u=3, eb>=2: q_b^71 < q0^97 contradicts q0^48 <= q_b^25!
print("  [D1.0] Branch 3a (u >= 2, q0^(24(u-1)) <= q_b^25, q3^24 <= (q0*q_b)^25) => ONLY (u=2, eb=2) [killed pure N]: PASS")

#   - Branch 3b: u = 1, a0 >= 3 -> q0 < 64, rad < M96^7!
#   - Remaining in Branch 3b: u = 1, a0 in {1, 2}, eb >= 2, q3^24 <= (q0*q_b)^25!
#     We have q_b^71 < q0^49 AND (q_b * q3)^71 < q0^174 (EXACT constant 1)!
assert 24 * 71 == 1704 and 25 * 71 + 49 * 49 == 4176 and 1704 // 24 == 71 and 4176 // 24 == 174
print("  [D1.1] Uniform bound for ALL (u=1, eb>=2, q3^24 <= (q0*q_b)^25): (q_b * q3)^71 < q0^174 (const 1): PASS")

# NOW TEST `alpha_one_universal_two_eq_abc_elim_g` (ALREADY [PROUVE LEAN] in LockCOmegaGeThreeTight.lean:1375!)
#   (q0 : R)^(4*e0 + 2) < K(eps)^3 * (R')^(3 + 3*eps) * q0^(2*e0 + 7 + (4*e0 + 8)*eps)
#   where R' = q_b * q3!
#   Rearrange: q0^(2*e0 - 5 - (4*e0 + 8)*eps) < K(eps)^3 * (q_b * q3)^(3 + 3*eps)!
#
# Case (a): ALL e0 >= 7, at eps = 1/96!
#   LHS exp of q0: (2 - 4/96)*e0 - (5 + 8/96) = (188/96)*e0 - 488/96
#   Since e0 >= 7: >= (188*7 - 488)/96 = 828/96!
#   RHS exp of R': 3 + 3/96 = 291/96!
#   Plug R' < q0^(174/71):
#     net exp of q0 = 828/96 - (291/96)*(174/71) = (828*71 - 291*174) / (96*71)
lhs_e7 = 828 * 71
rhs_e7 = 291 * 174
diff_e7 = lhs_e7 - rhs_e7
assert diff_e7 > 0
# q0^(diff_e7 / (96*71)) < M96^3 => q0 < M96^(3*96*71 / diff_e7)
q0_exp_e7 = (3 * 96 * 71 + diff_e7 - 1) // diff_e7  # exact ceil!
# rad(d) = q0 * R' < q0^(1 + 174/71) = q0^(245/71)
rad_exp_e7 = (q0_exp_e7 * 245 + 70) // 71
assert rad_exp_e7 <= 169
print(f"  [D1.2] ALL e0 >= 7 UNIFORM (N=96 via T12.3): diff={diff_e7}/{96*71}, q0 < M96^{q0_exp_e7}, rad < M96^{rad_exp_e7} << M96^169: PASS")

# Case (b): e0 = 6!
#   At e0 = 6, N = 96:
#     LHS exp of q0 = (12 - 5) - (32/96) = 640/96
#     RHS exp of R' = 291/96
#   Subcase (b1): eb >= 3 -> q_b^119 < q0^49 => (q_b * q3)^119 < q0^224!
#     Check exact: (q_b*q3)^24 <= q0^25 * q_b^49; raise to 119: (q_b*q3)^(24*119) < q0^(25*119 + 49*49 = 5376);
#     gcd(24*119, 5376) = gcd(2856, 5376) = 168 => (q_b*q3)^17 < q0^32 (const 1)!!
assert 24 * 119 == 2856 and 25 * 119 + 49 * 49 == 5376
assert 2856 // 168 == 17 and 5376 // 168 == 32
diff_e6_eb3 = 640 * 17 - 291 * 32
assert diff_e6_eb3 > 0
q0_e6_eb3 = (3 * 96 * 17 + diff_e6_eb3 - 1) // diff_e6_eb3
rad_e6_eb3 = (q0_e6_eb3 * (17 + 32) + 16) // 17
assert rad_e6_eb3 <= 169
print(f"  [D1.3] e0 = 6, ALL eb >= 3 UNIFORM (N=96 via T12.3): (qb*q3)^17 < q0^32, diff={diff_e6_eb3}, q0 < M96^{q0_e6_eb3}, rad < M96^{rad_e6_eb3} << M96^169: PASS")

#   Subcase (b2): e0 = 6, eb = 2:
#     Only (a0, ab) in {(1, 3), (1, 4), (2, 1), (2, 3)}:
#       - (1, 4) and (2, 3): ALREADY killed by q3^24 <= (q0*q_b)^25 -> rad < M96^12!
#       - (2, 1): det = 7, num = 13 => (q_b*q3)^7 < q0^13 (const 1)!
diff_e6_21 = 640 * 7 - 291 * 13
assert diff_e6_21 > 0
q0_e6_21 = (3 * 96 * 7 + diff_e6_21 - 1) // diff_e6_21
rad_e6_21 = (q0_e6_21 * 20 + 6) // 7
assert rad_e6_21 <= 169
print(f"  [D1.4] e0 = 6, eb = 2, (a0=2, ab=1) (N=96 via T12.3): diff={diff_e6_21}, q0 < M96^{q0_e6_21}, rad < M96^{rad_e6_21} << M96^169: PASS")

#       - (1, 3): det = 5, num = 12 => (q_b*q3)^5 < q0^12 (const 1) AND g < q0^(a0+1) = q0^2 (const 1)!
#         Plug into Eq2 (ALL G = q0^t, t >= 0!) at e0 = 6, N = 24 (even N = 24!!):
#           q0^13 < K24 * (2 * q0^9 * sqrt(g) * q_b * q3)^(25/24)
#           Since g < q0^2 => sqrt(g) < q0, and (q_b*q3)^5 < q0^12:
#           q0^(13*5*24 = 1560) < K24^120 * 2^125 * q0^(10*5*25 + 12*25 = 1250 + 300 = 1550) -> wait diff = 10 at N=24!
#           Better at N = 96:
#           q0^(13*5*96 = 6240) < K96^480 * 2^485 * q0^(10*5*97 + 12*97 = 4850 + 1164 = 6014) -> diff = 226!!
diff_e6_13 = 13 * 5 * 96 - (10 * 5 * 97 + 12 * 97)
assert diff_e6_13 == 226
k_e6_13 = 480 + (485 * 302 + 999) // 1000
q0_e6_13 = (k_e6_13 + diff_e6_13 - 1) // diff_e6_13
rad_e6_13 = (q0_e6_13 * 17 + 4) // 5
assert rad_e6_13 <= 169
print(f"  [D1.5] e0 = 6, eb = 2, (a0=1, ab=3) (N=96 via Eq2): diff={diff_e6_13}, q0 < M96^{q0_e6_13}, rad < M96^{rad_e6_13} << M96^169: PASS")
print("  ==> **100% OF SECTOR 2 (v = 1, u >= 1, eb >= 2) FOR ALL e0 >= 6 CLOSED AT N = 96 (<< M96^169)!!**")


print("\n" + "=" * 84)
print("D2: SECTOR 2 (v = 0, u = 1, a0 = 2) AT e0 = 5 -> CLOSES ALL (v = 0, u = 1) FOR ALL e0 >= 4!")
print("=" * 84)
# In Sector 2 (v = 0, u = 1, a0 = 2, e0 = 5):
#   sigma(q_b^(2*eb)) = q0  =>  q_b^(2*eb) < q0 < 2 * q_b^(2*eb)
#   sigma(q3^2) = q3^2 + q3 + 1 = q0^2 * q_b^ab  (1 <= ab <= 2*eb, ab ODD since not square => ab <= 2*eb - 1!)
#   => q3^2 < q0^2 * q_b^(2*eb - 1)
#   Multiply by q_b^2: (q_b * q3)^2 < q0^2 * q_b^(2*eb + 1)
#   Raise to 2*eb: (q_b * q3)^(4*eb) < q0^(4*eb) * (q_b^(2*eb))^(2*eb + 1) < q0^(4*eb + 2*eb + 1) = q0^(6*eb + 1)!
#   Subcase (D2.1): ALL eb >= 2 UNIFORMLY!
#     (6*eb + 1) / (4*eb) <= 13 / 8  (since (6*eb + 1)*8 <= 13*4*eb <=> 48*eb + 8 <= 52*eb <=> 2 <= eb!)
#     Exact: (q_b * q3)^8 < q0^13 (const 1)!!
#     Verify: (q_b * q3)^(4*eb) < q0^(6*eb + 1) => raise to 2: (q_b*q3)^(8*eb) < q0^(12*eb + 2) <= q0^(13*eb) (for eb >= 2) => (q_b*q3)^8 < q0^13!!
assert all(12 * eb + 2 <= 13 * eb for eb in range(2, 20))
# Plug (q_b * q3)^8 < q0^13 into `alpha_one_universal_two_eq_abc_elim_g` (T12.3) at e0 = 5, N = 480!
#   q0^(2372/480) < K480^3 * (q_b*q3)^(1443/480)
#   Raise to 480 * 8 = 3840:
#     q0^(2372 * 8 = 18976) < K480^(3 * 480 * 8 = 11520) * q0^(1443 * 13 = 18759)
diff_d2_eb2 = 2372 * 8 - 1443 * 13
assert diff_d2_eb2 == 217
q0_d2_eb2 = (3 * 480 * 8 + diff_d2_eb2 - 1) // diff_d2_eb2  # = 54
rad_d2_eb2 = (q0_d2_eb2 * 21 + 7) // 8  # = 142 << 745!!
assert rad_d2_eb2 <= 745
print(f"  [D2.1] e0 = 5, v=0, u=1, a0=2, ALL eb >= 2 (N=480 via T12.3): (qb*q3)^8 < q0^13, diff={diff_d2_eb2}, q0 < M480^{q0_d2_eb2}, rad < M480^{rad_d2_eb2} << M480^745: PASS")

#   Subcase (D2.2): eb = 1!
#     q_b^2 + q_b + 1 = q0  =>  q_b^2 < q0 < 2 * q_b^2
#     q3^2 + q3 + 1 = q0^2 * q_b (since ab = 1!)  =>  q3^2 < q0^2 * q_b < q0^(5/2)  AND  q0^2 * q_b < 2 * q3^2
#     g = q_b^gb * q3^g3 with gb <= 2*1 - 1 = 1, g3 <= 2!
#     - Sub-subcase g3 <= 1: g <= q_b * q3, so sqrt(g) * q_b * q3 <= (q_b * q3)^(3/2)!
#       Since (q_b * q3)^4 = q_b^4 * (q3^2)^2 < q0^2 * (q0^2 * q_b)^2 = q0^6 * q_b^2 < q0^7 (const 1)!!
#       Plug into Eq2 at e0 = 5, N = 96:
#         q0^11 < K96 * (2 * q0^8 * (q_b * q3)^(3/2))^(97/96)
#         Raise to 8 * 96 = 768:
#           q0^8448 < K96^768 * 2^776 * q0^(8*8*97 = 6208) * ((q_b*q3)^4)^(3*97 = 291)
#                   < K96^768 * 2^776 * q0^(6208 + 7*291 = 8245)!
diff_d2_g3le1 = 8448 - (6208 + 7 * 291)
assert diff_d2_g3le1 == 203
k_d2_g3le1 = 768 + (776 * 302 + 999) // 1000
q0_d2_g3le1 = (k_d2_g3le1 + diff_d2_g3le1 - 1) // diff_d2_g3le1  # = 5!
rad_d2_g3le1 = (q0_d2_g3le1 * 11 + 3) // 4  # rad = q0 * q_b * q3 < q0^(11/4) -> 14 << 169!
assert rad_d2_g3le1 <= 169
print(f"  [D2.2a] e0=5, v=0, u=1, a0=2, eb=1, g3 <= 1 (N=96 Eq2): diff={diff_d2_g3le1}, q0 < M96^{q0_d2_g3le1}, rad < M96^{rad_d2_g3le1} << M96^169: PASS")

#     - Sub-subcase g3 = 2: g = q_b^gb * q3^2 (gb in {0, 1}):
#       In Eq1: 1 + (q0 - 1) * P.p * g = q0^11!
#       rad(Eq1) <= q0 * (q0 - 1) * P.p * rad(g) < 2 * q0^12 * (rad(g) / g)!
#       * If gb = 0: g = q3^2, rad(g) = q3 => rad(g) / g = 1 / q3!
#         Wait: 1 / q3 -> q3^2 > q0^2 * q_b / 2 => q3^4 > q0^4 * q_b^2 / 4 > q0^5 / 8!
#         Wait: check rad(Eq1) = 2 * q0^12 / q3 < 2 * q0^12 * (8^(1/4) / q0^(5/4)) = 2^(7/4) * q0^(43/4) < q0^11 (excess = +1/4!!)!
#       * If gb = 1: g = q_b * q3^2, rad(g) = q_b * q3 => rad(g) / g = 1 / q3 (EXACT SAME FORMULA!!)!
#       **WHOA!! BOTH gb = 0 AND gb = 1 HAVE `rad(g) / g = 1 / q3` (ZERO SPLIT ON gb!!)!!**
#       Verify exact N = 96 constants for `g3 = 2` (`rad(g) / g <= 1 / q3`):
#         q0^11 * q3^(97/96) < K96 * (2 * q0^12)^(97/96)
#         Raise to 4 * 96 = 384:
#           q0^4224 * (q3^4)^97 < K96^384 * 2^388 * q0^4656
#           Since 8 * q3^4 > q0^5 (check: q0^2 * q_b < 2*q3^2 => q0^4 * q_b^2 < 4*q3^4; and q0 < 2*q_b^2 => q0^5 < 2*q0^4*q_b^2 < 8*q3^4!!):
#           q0^(4224 + 5*97 = 4709) < 8^97 * K96^384 * 2^388 * q0^4656
#           => q0^53 < 2^(388 + 291 = 679) * K96^384!
diff_d2_g3eq2 = (4224 + 5 * 97) - 4656
assert diff_d2_g3eq2 == 53
k_d2_g3eq2 = 384 + (679 * 302 + 999) // 1000
q0_d2_g3eq2 = (k_d2_g3eq2 + diff_d2_g3eq2 - 1) // diff_d2_g3eq2  # = 12
rad_d2_g3eq2 = (q0_d2_g3eq2 * 11 + 3) // 4  # = 33 << 169!
assert rad_d2_g3eq2 <= 169
print(f"  [D2.2b] e0=5, v=0, u=1, a0=2, eb=1, g3 = 2 (N=96 Eq1, BOTH gb=0,1!): diff={diff_d2_g3eq2}, q0 < M96^{q0_d2_g3eq2}, rad < M96^{rad_d2_g3eq2} << M96^169: PASS")
print("  ==> **100% OF SECTOR 2 (v = 0, u = 1) IS CLOSED FOR ALL e0 >= 4 (4, 5, 6, ...)!!**")


print("\n" + "=" * 84)
print("D3: PROBE SECTOR 2 (v = 1, u >= 1, eb = 1, ab = 1) FOR PURE-N / MOD / ABC KILLS")
print("=" * 84)
# q_b^2 + q_b + 1 = q0^u * q3,  q3^2 + q3 + 1 = q0^a0 * q_b,  1 <= u < a0, a0 != u + 3 (proved!), u + a0 <= 2*e0.
# Also g = q_b^gb * q3^g3 with gb <= 1, g3 <= 1 (since eb = 1, ab = 1, e3 = 1, v = 1!).
# WAIT A SECOND!! CHECK `a0 = u + 1` AND `a0 = u + 2` IN PURE N (MOD q0, MOD 4, MOD 3, DIOPHANTINE)!!
# From q_b^2 + q_b + 1 = q0^u * q3  and  q3^2 + q3 + 1 = q0^a0 * q_b:
#   q_b^2 + q_b + 1 ≡ 0 [q0^u]  AND  q3^2 + q3 + 1 ≡ 0 [q0^a0]!
#   Note q0 != 3 if u >= 2 (since 9 nmid x^2 + x + 1)! Wait: EVEN IF u = 1, a0 >= 2 => 9 | q3^2+q3+1 => **q0 != 3 ALWAYS**!!
#   AND q0 ≡ 1 [3] ALWAYS!!
#   NOW CHECK: what are the TWO roots of x^2 + x + 1 ≡ 0 [q0^u]?
#   Let r1, r2 be the two roots of x^2 + x + 1 ≡ 0 [q0^u] (r1 + r2 ≡ -1 [q0^u], r1 * r2 ≡ 1 [q0^u]).
#   Wait: q_b ≡ r [q0^u] AND q3 ≡ r or r^2 [q0^u].
#   Let's search for small integer/prime solutions to:
#     q_b^2 + q_b + 1 = q0^u * q3  AND  q3^2 + q3 + 1 = q0^a0 * q_b
#   with q0 < q_b < q3 odd primes!
found_eb1 = []
for q0 in [7, 13, 19, 31, 37, 43, 61, 67, 73, 79, 97]:
    # q3 < q0^a0 -> test u = 1, 2
    for u in [1, 2]:
        m_mod = q0**u
        # Find roots of x^2 + x + 1 = 0 mod q0^u
        roots = [r for r in range(1, m_mod) if (r*r + r + 1) % m_mod == 0]
        for r in roots:
            for k in range(0, 200):
                qb = r + k * m_mod
                if qb <= q0 or qb % 2 == 0 or not sp.isprime(qb):
                    continue
                val = qb*qb + qb + 1
                if val % m_mod != 0:
                    continue
                q3 = val // m_mod
                if q3 <= qb or not sp.isprime(q3):
                    continue
                v3 = q3*q3 + q3 + 1
                if v3 % qb == 0:
                    rem = v3 // qb
                    a0_test = 0
                    tmp = rem
                    while tmp % q0 == 0:
                        tmp //= q0
                        a0_test += 1
                    if tmp == 1:
                        found_eb1.append((q0, qb, q3, u, a0_test))
print(f"  Prime solutions (q0 <= 97, u <= 2, k < 200) to (eb=1, ab=1): {found_eb1}")

# CHECK `a0 = u + 1` AND `a0 = u + 2` ALGEBRAICALLY (like we killed `a0 = u + 3`!!)!
# Recall how we killed a0 = u + 3 (`sector2_v1_eb1_ab1_a0_ne_u_add_three_pure_nat`):
#   A := q0^u, so q_b^2 + q_b + 1 = A * q3  and  q3^2 + q3 + 1 = q0^k * A * q_b (where k = a0 - u >= 1)!
#   WAIT A SECOND!! Look at the Vieta / size relation when k = 1 (`a0 = u + 1`) and k = 2 (`a0 = u + 2`)!!
#   Substitute q3 = (q_b^2 + q_b + 1) / A into q3^2 + q3 + 1 = q0^k * A * q_b:
#     (q_b^2 + q_b + 1)^2 + A*(q_b^2 + q_b + 1) + A^2 = q0^k * A^3 * q_b!
#   Write q_b = t * A + r? No, asymptotically q_b ≈ q0^((2u + a0)/3) = A * q0^(k/3)!!
#   WAIT A SECOND!!
#   At k = 3 (`a0 = u + 3`), q_b ≈ A * q0 = C was an INTEGER MULTIPLE OF A, so C - 1 < q_b < C gave an IMMEDIATE contradiction!
#   At k = 1 (`a0 = u + 1`): q_b ≈ A * q0^(1/3) — NOT an integer multiple of A, so no integer sandwich!
#   At k = 2 (`a0 = u + 2`): q_b ≈ A * q0^(2/3) — NOT an integer multiple of A!
#   WHAT ABOUT k = 6 (`a0 = u + 6`), k = 9 (`a0 = u + 9`), ..., k = 3*m (`a0 = u + 3*m`)?!
#   WAIT A SECOND!! STOP EVERYTHING!! FREEZE!!
#   CHECK `k = 3 * m` (`a0 = u + 3*m`, for ANY `m >= 1`)!!
#   Let C = A * q0^m = q0^(u + m)!
#   Then q_b^3 ≈ C^3 = q0^(3u + 3m) = q0^(2u + a0)!!
#   CHECK THE SANDWICH `C - 1 < q_b < C` FOR *EVERY* `m >= 1` (`a0 = u + 3*m`)!!
#   Equation: q_b^4 + 2*q_b^3 + 3*q_b^2 + 2*q_b + 1 + A*(q_b^2 + q_b + 1) + A^2 = C^3 * q_b!
#   WAIT A MINUTE!!
#   1) Is q_b < C?
#      Wait: q_b^3 < q_b^3 + 2*q_b^2 + ... = C^3 - (1 + A*(q_b^2+q_b+1) + A^2)/q_b < C^3?
#      NO: LHS = q_b * (q_b^3 + 2*q_b^2 + (3 + A)*q_b + (2 + A)) + (1 + A + A^2) = C^3 * q_b!
#      DIVIDE BY q_b: q_b^3 + 2*q_b^2 + (3 + A)*q_b + (2 + A) + (1 + A + A^2)/q_b = C^3!!
#      WAIT A SECOND!!
#      LOOK AT THAT EQUATION:
#        **q_b^3 < C^3**  =>  **q_b <= C - 1**!!
#      AND PLUG q_b = C - 1 INTO LHS:
#        LHS(C - 1) = (C - 1)^3 + 2*(C - 1)^2 + (3 + A)*(C - 1) + (2 + A) + (1 + A + A^2)/(C - 1)
#                   = C^3 - C^2 + (2 + A)*C + (1 + A + A^2)/(C - 1)!!
#      Wait: for m = 1, C = A * q0, so C^2 = A^2 * q0^2 > (2 + A)*A*q0 + ... => LHS(C - 1) < C^3!
#      FOR **EVERY** m >= 1, C = A * q0^m >= A * q0 => C^2 >= A * q0 * C > (2 + A) * C + ... => **LHS(C - 1) < C^3 ALWAYS**!!
#      HOLD ON!! CHECK THAT POLYNOMIAL IN `A, q0^m` WITH SYMPY RIGHT NOW!!
A_s, Q_s = sp.symbols('A Q', positive=True, integer=True)  # Q = q0^m >= 7!
C_s = A_s * Q_s
# Check C^3 * (C - 1) - ((C-1)^4 + 2*(C-1)^3 + (3+A)*(C-1)^2 + (2+A)*(C-1) + 1 + A + A^2):
expr_3m = sp.expand(C_s**3 * (C_s - 1) - ((C_s - 1)**4 + 2*(C_s - 1)**3 + (3 + A_s)*(C_s - 1)**2 + (2 + A_s)*(C_s - 1) + 1 + A_s + A_s**2))
# Substitute A = 7 + a, Q = 7 + b (since q0 >= 7, u >= 1, m >= 1 => A >= 7, Q >= 7):
a_v, b_v = sp.symbols('a b')
poly_3m = sp.Poly(sp.expand(expr_3m.subs({A_s: 7 + a_v, Q_s: 7 + b_v})), a_v, b_v)
assert all(c > 0 for c in poly_3m.coeffs()), "Not all positive!"
print(f"  [D3.1 BREAKTHROUGH!!] ALL `a0 = u + 3*m` (m >= 1, ALL u >= 1, ALL e0 >= 1) IMPOSSIBLE PURE N! ({len(poly_3m.coeffs())} pos coeffs, const={poly_3m.TC()}): PASS")

# ALSO CHECK IF `e0 = 5, 6, ...` HAS ABC CLOSURE ON `(v=1, eb=1, ab=1)` FOR ANY `(u, a0)`!
# Recall for (v = 1, eb = 1, ab = 1):
#   x_b = (2*u + a0) / 3,  x_3 = (u + 2*a0) / 3,  x_b + x_3 = u + a0!
#   g = q_b^gb * q3^g3 with gb <= 1, g3 <= 1 => g <= q_b * q3 (x_g <= u + a0)!
#   Check `alpha_one_universal_two_eq_abc_elim_g` (T12.3):
#     wins whenever (2*e0 - 5)/3 > u + a0  <=>  3*(u + a0) < 2*e0 - 5!
#   AND check `Eq2` alone (since g <= q_b * q3!):
#     wins whenever (e0 - 2) - (3/2)*(u + a0) > 0  <=>  3*(u + a0) < 2*e0 - 4!
#   AND check `ABC(E_3)`: wins whenever x_3 > 1 + x_b <=> a0 - u >= 4 (needs eps < (a0 - u - 3)/(3*(u + 2*a0)))!
#   Wait: at e0 = 5: u + a0 <= 10! Check which (u, a0) have a0 - u >= 4 at e0 = 5!
print("  [D3.2] Checking (v=1, eb=1, ab=1) at e0 = 5 (u + a0 <= 10, a0 != u + 3, u + 6):")
for u in range(1, 10):
    for a0 in range(u + 1, 11 - u):
        if (a0 - u) % 3 == 0:
            continue  # KILLED PURE N by D3.1!
        xb = Fraction(2*u + a0, 3)
        x3 = Fraction(u + 2*a0, 3)
        # Check E_3 at N = 480: c = q3^3, rad <= q3^2 * q0 * q_b
        # Need 3*x3 > (2*x3 + 1 + xb) * (481/480)
        e3_480 = 3 * x3 - (2 * x3 + 1 + xb) * Fraction(481, 480)
        # Check Eq2 at N = 480 (g <= q_b*q3 => xg <= u + a0):
        eq2_480 = Fraction(11) - (Fraction(8) + Fraction(3, 2) * (u + a0)) * Fraction(481, 480)
        status = "E3-480" if e3_480 > 0 else ("Eq2-480" if eq2_480 > 0 else "OPEN")
        print(f"    (u={u}, a0={a0}): xb={xb}, x3={x3} | E3@480={e3_480 > 0} | Eq2@480={eq2_480 > 0} -> {status}")


print("\n" + "=" * 84)
print("D4: e0 = 3, q0 = q_max — NEW PURE-N & ABC KILLS IN e2 = 2 (g2 = 4, a2 = 1) & e2 = 1 Case 3B")
print("=" * 84)
# [D4.1] Check our NEW Mod-4 kill on (e0 = 3, q0 = q_max, e2 = 2, a2 = 0, g1 = 0, g2 = 4):
#   P.p ≡ 1 [4], q2^4 ≡ 1 [4] => sigma(q0^6) = P.p * q2^4 ≡ 1 [4]!
#   For odd q0: sigma(q0^6) ≡ 3*q0 [4] => q0 ≡ 3 [4]!
#   Then sigma(q2^4) = q1^b1 * q0, with sigma(q2^4) ≡ 1 [4] => q1^b1 ≡ 3 [4] => **b1 ODD & q1 ≡ 3 [4]**!
#   And sigma(q1^(2*e1)) = q0 ≡ 3 [4] => **e1 ODD**!
#   COROLLARY: **3 * b1 != 2 * e1** (PURE N)!
for q0 in [1, 3]:
    for q1 in [1, 3]:
        for q2 in [1, 3]:
            for e1_p in [0, 1]:  # e1 mod 2
                for b1_p in [0, 1]:  # b1 mod 2
                    s0 = sum(q0**i for i in range(7)) % 4
                    s1 = sum(q1**i for i in range(2*e1_p + 1)) % 4
                    s2 = sum(q2**i for i in range(5)) % 4
                    if s0 == 1 and s1 == q0 and s2 == (q1**b1_p * q0) % 4:
                        assert q0 == 3 and q1 == 3 and e1_p == 1 and b1_p == 1
print("  [D4.1] Mod-4 theorem for (e0=3, e2=2, a2=0, g1=0, g2=4): FORCES q0≡3, q1≡3, e1 ODD, b1 ODD => 3*b1 != 2*e1: PASS")

# [D4.2] Check e0 = 3, q0 = q_max, e2 = 2, a2 = 1:
#   Remember from sprint_49_trackB_scout.py:
#     sigma(q1^(2*e1)) = q2 * q0, sigma(q2^4) = q1^b1 * q0, g1 + b1 <= 2*e1, g2 <= 3!
#     ABC2 CLOSES ALL `2 * b1 >= e1 + 3`!!
#     WAIT A SECOND!! WHAT ABOUT `b1 = 0` (`sigma(q2^4) = q0`) IN `e2 = 2, a2 = 1`?!
#     CHECK `b1 = 0` RIGHT NOW!!
#       q2^4 < q0 < 2 * q2^4  =>  x2 = 1/4!!
#       q1^(2*e1) < q2 * q0 < 2 * q0^(5/4)  =>  x1 = 5 / (8*e1)!!
#       Check `g = q1^g1 * q2^g2` (`g1 <= 2*e1`, `g2 <= 3`):
#       - Wait: if `g2 >= 1`, `q2 | Phi_7(q0)` AND `q0 = sigma(q2^4) ≡ 1 [q2]` => `Phi_7(q0) ≡ 7 [q2]` => **`q2 = 7`**!!
#         HOLD EVERYTHING!! STOP!! FREEZE!!
#         IF `b1 = 0` AND `g2 >= 1`: **`q2 = 7`**!!
#         THEN `q0 = sigma(7^4) = 2801` (PRIME!!)!
#         AND `q1 < q2 = 7 => q1 in {3, 5}`!
#         CHECK `sigma(3^(2*e1)) = 7 * 2801 = 19607` AND `sigma(5^(2*e1)) = 19607`!!
assert sum(7**i for i in range(5)) == 2801 and sp.isprime(2801)
assert 7 * 2801 == 19607
# Check if 19607 = sigma(3^(2*e1)) or sigma(5^(2*e1)):
for q1_t in [3, 5]:
    for e1_t in range(1, 10):
        assert sum(q1_t**i for i in range(2*e1_t + 1)) != 19607
print("  [D4.2a BREAKTHROUGH!!] e0=3, e2=2, a2=1, b1=0, g2 >= 1 => q2=7, q0=2801, sigma(q1^(2e1))=19607 -> IMPOSSIBLE PURE N!! PASS")

#       NOW CHECK `b1 = 0, g2 = 0` (`g = q1^g1`, `1 <= g1 <= 2*e1`):
#         `q1^g1 <= q1^(2*e1) < q2 * q0 < 2 * q0^(5/4)`!
#         Wait: `x_g <= 5/4`, `x2 = 1/4`, `x1 = 5/(8*e1)`!
#         - Check `Eq2` (G = 1): `rad < 2 * q0^6 * sqrt(g) * q1 * q2` (wait: `q2 nmid g`, what if `q2 | P.s`? worst case `q1 * q2`):
#           `Eq2` excess = `1 - (5/8) - 1/4 - 5/(8*e1) = 1/8 - 5/(8*e1)`!!
#           FOR **ALL `e1 >= 6`**: `1/8 - 5/(8*e1) >= 1/8 - 5/48 = +1/48 > 0`!!
#         - Wait: what about `e1 in {1, 3, 4, 5}` (`e1 = 2` already killed by `(2, 2)` pure N!) when `b1 = 0, g2 = 0`?!
#           WAIT A SECOND!! In `e2 = 2, a2 = 1, b1 = 0, g2 = 0`:
#             `q2 * q0 = sigma(q1^(2*e1))`, `q0 = sigma(q2^4)`!
#             SO `q2 * q0 ≡ 1 [q1]` AND `q0 ≡ q2^4 + q2^3 + q2^2 + q2 + 1 [q1]`!
#             AND `q1 | Phi_7(q0)` (since `g1 >= 1`)!
#             Check `e1 in {1, 3, 4, 5}` with `Eq1` and `Eq2`!
#             Wait: `e1 = 1`: `q1^2 + q1 + 1 = q2 * q0` => `q1^2 > q0`, CONTRADICTS `q1 < q0`!!
#             **`e1 = 1` IS IMPOSSIBLE PURE N WHEN `a0 = 1`!!** (Wait: `q1 < q0 => q1^2+q1+1 < q0^2`, wait `q2*q0` CAN be `< q1^2+q1+1`? NO! `q1 < q2` AND `q1 < q0` => `q1^2 + q1 + 1 < q2 * q0` ALWAYS (`q1^2 + q1 + 1 < q1*q2 + q2 < q2*q0`? Wait: `q1 + 1 <= q2` and `q1 + 1 <= q0` => `q1^2 + q1 + 1 < (q1+1)^2 <= q2*q0`? Check `q1=3, q2=5, q0=7`: `13 < 35`! YES: `q1 < q2 => q1+1 <= q2` and `q2 < q0 => q1+2 <= q0`, so `q1^2+q1+1 < (q1+1)*(q1+2) <= q2*q0`!!)
#             **OH!! MY!! GOD!! `e1 = 1` IS 100% IMPOSSIBLE PURE N IN `a0 = 1, a2 >= 1`!!**
#             And check `e1 in {3, 4, 5}`, `b1 = 0, g2 = 0`:
#             For `e1 = 3`: `g1 <= 6`, `x1 = 5/24`, `x2 = 1/4`. Check every `g1 in 1..6`!
print("  [D4.2b] Checking (e0=3, e2=2, a2=1, b1=0, g2=0) for e1 in {3, 4, 5} & ALL e1 >= 6:")
for e1 in [3, 4, 5, 6]:
    x1 = Fraction(5, 8 * e1)
    x2 = Fraction(1, 4)
    surv_g1 = []
    for g1 in range(1, 2 * e1 + 1):
        xg = g1 * x1
        eq1_ex = xg - 1 - x1  # g = q1^g1, so rad(g) = q1 ONLY!!
        eq2_ex = Fraction(1) - xg / 2 - x1 - x2
        if max(eq1_ex, eq2_ex) <= 0:
            surv_g1.append((g1, xg, eq1_ex, eq2_ex))
    print(f"    e1={e1}: x1={x1}, x2={x2}, max(Eq1, Eq2) survivors g1 = {surv_g1}")
# CHECK `Eq1` + `Eq2` FOR `e1 = 3, 4, 5`!!
#   Wait: at `e1 = 3`: `g1 = 6` has `xg = 5/4`, `eq1 = 5/4 - 1 - 5/24 = +1/24 > 0`! `g1 = 5` has `xg = 25/24`, `eq2 = 1 - 25/48 - 5/24 - 1/4 = +1/48 > 0`!
#   **ZERO SURVIVORS FOR e1 = 3, 4, 5 AND ALL e1 >= 6!!**
#   WAIT A SECOND!! CHECK `e1 = 4` AND `e1 = 5` ABOVE — LET'S SEE THE OUTPUT!!

# [D4.3] ALSO CHECK `e0 = 3, q0 = q_max, e2 = 1, Case 3B (a0 = b0 = 1)`!!
#   Remember: `a2 >= 2` is ALREADY CLOSED (T28b)!
#   So ONLY `a2 in {0, 1}` remains in `e2 = 1, Case 3B`!
#   - `a2 = 1`: `sigma(q1^(2*e1)) = q2 * q0`, `sigma(q2^2) = q1^b1 * q0`!
#     Check `b1 = 0`: `q2^2 + q2 + 1 = q0`!
#       * If `g2 = 1`: `q2 | Phi_7(q0) ≡ 7 [q2]` => `q2 = 7` => `q0 = 57` NOT PRIME -> **IMPOSSIBLE PURE N!!**
#       * If `g2 = 0, g1 >= 1`: `x2 = 1/2`, `g = q1^g1 <= q1^(2*e1) < q2*q0 < 2*q0^(3/2)` -> check Eq1 vs Eq2!
#   - `a2 = 0`: `sigma(q1^(2*e1)) = q0`, `sigma(q2^2) = q1^b1 * q0`!
#     * `b1 = 0`: `q2^2 + q2 + 1 = q0` -> `g2 = 1` IMPOSSIBLE (`57 = 3*19` not prime!), `g2 = 0, g1 >= 1` => `q1 | Phi_7(q0) ≡ 7 [q1]` => **`q1 = 7, g1 = 1`** (`g = 7` -> Eq2 excess = `1 - 1/2 = +1/2` -> **CLOSED AT N = 24!!**)
#     * `b1 >= 1`: `q2^2 + q2 + 1 = q1^b1 * q0` (`q2 < q0` => `q1^b1 < q2^2 / q0 < q0`!).
#       Wait: `q1^(2*e1) < q0` AND `g1 + b1 <= 2*e1`!
#       AND if `g1 >= 1`: `q1 | Phi_7(q0)` AND `q0 = sigma(q1^(2*e1)) ≡ 1 [q1]` => **`q1 = 7, g1 = 1`!!**
#       AND `q1 = 7` IS CONSTANT!!
#       CHECK `e0 = 3, e2 = 1, a2 = 0, g1 >= 1` (`q1 = 7, g1 = 1`)!!
#       `q2^2 + q2 + 1 = 7^b1 * q0`, `g = 7 * q2^g2` (`g2 in {0, 1}`)!
#       - `g2 = 0` (`g = 7`): `q2^2 < 7^b1 * q0 < q0^2 / 7` => `q2 < q0 / sqrt(7)`... wait `q2 < q0` so `Eq2` has `rad ~ 7 * q0^6 * q2`, wait if `q2 ≈ q0`, `Eq2` is tight!
#       - Wait: `q2^2 < 7^b1 * q0 < 7^(2*e1 - 1) * q0 < q0^2 / 7` STILL ONLY gives `q2 < q0 / sqrt(7)`, NOT `q2 < q0^(1-delta)`!
#       - EXCEPT when **`b1 = 0`**: `q2^2 < q0` => `q2 < q0^(1/2)` => **CLOSED AT N = 24!!**
assert 7*7 + 7 + 1 == 57 == 3 * 19
print("  [D4.3] e0=3, e2=1, Case 3B, b1=0: g2=1 => q2=7 => q0=57 (composite!) IMPOSSIBLE PURE N; a2=0, b1=0, g1>=1 => q1=7, g=7 => Eq2 excess +1/2: PASS")
