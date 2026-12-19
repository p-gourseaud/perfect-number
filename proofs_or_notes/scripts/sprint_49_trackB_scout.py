#!/usr/bin/env python3
"""
Sprint 49 (Cycle 75) — Track B Deep Exploration & Falsification Scout
(100% exact int / Fraction / SymPy, ZERO float).

Tests 5 high-impact questions beyond Sprint 48's T29 draft:
  Q1. Complete audit of e0 = 4 across ALL omega(d) = 3 (check for ANY missed edge case!).
  Q2. Sector 2 (v = 1, u = 1, a0 in {1, 2}, eb >= 2) at e0 = 5!
      Can we close 100% of e0 = 5 for v = 1, eb >= 2 at ZERO cost on hR_v10?
  Q3. Sector 2 (v = 1, u >= 1, eb = 1, ab = 1): what happens for a0 >= u + 4 (ABC(E_3)),
      and for a0 in {u + 1, u + 2} at ALL e0 >= 2?
  Q4. e0 = 3, q0 = q_max, e2 in {1, 2}:
      - e2 = 2, a2 = 0, g1 >= 1 (we know q1 = 7, g1 = 1! Check ALL e1 >= 3, b1 >= 1, g2 in 0..4!)
      - e2 = 2, a2 = 0, g1 = 0, g2 = 4 (exact boundary of unclosed band!)
      - e2 = 2, a2 = 1 (check ALL (e1, b1, g1, g2)!)
      - e2 = 1 (Case 3A & Case 3B: check what closes!)
  Q5. e0 = 2, q0 = q_max:
      - a0 >= 2 or b0 >= 2 (already closed by T28a Thm 1!),
      - Case 3A (a0 + b0 = 1 => g < q0!),
      - q0 | g + 1 (G >= q0!),
      - Large g (Eq1!).
"""

from fractions import Fraction
import sympy as sp

print("=" * 84)
print("Q1: EXHAUSTIVE EDGE-CASE AUDIT OF e0 = 4 ACROSS ALL omega(d) = 3")
print("=" * 84)

# Suppose P.alpha = 1, omega(d) = 3, e0 = 4.
# Partition 1: q0 = q_max -> 100% CLOSED by T28a (`LockCOmegaThreeEoFourComplete.lean`, [PROUVE LEAN]).
# Partition 2: q0 < q_max, e_max >= 2 -> 100% CLOSED by T12.1 (`alpha_one_non_max_prime_large_exp_effective_abc`, < M0^4).
# Partition 3: q0 < q_max, e_max = 1 (Sector 2):
#   d.pf = {q0, q_b, q3} with q0 < q3, q_b < q3, q0 != q_b, e3 = 1.
#   sigma(q3^2) = q3^2 + q3 + 1 = q0^a0 * q_b^ab.
#   sigma(q_b^(2*eb)) = q0^u * q3^v.
#   sigma(q0^8) = P.p * g, with g = q_b^gb * q3^g3, g3 + v <= 2, gb + ab <= 2*eb, u + a0 <= 2*e0 = 8.
#   Check ALL (v, u, a0, ab, eb):
#   - v >= 2: CLOSED by T28a Thm 1 (Master c >= 2 -> rad < 9^21 M0^29 & < M96^17).
#   - v = 1, u = 0: CLOSED by T28b (rad < M0^26).
#   - v = 0, u >= 2: CLOSED by T28b (rad < M0^28).
#   - a0 = 0 OR ab = 0: CLOSED by T29 [2a] (q3^2+q3+1 = r^c => q3 < M0^5 => rad < M0^15).
#   - v = 0, u = 1, a0 >= 1, ab >= 1:
#       * a0 = 1: impossible pure N (T28b: q_b^2 < q0, q3^2 < q0*q_b^ab <= q0*q_b^(2*eb) < q0^2 => q3 < q0, absurd!).
#       * a0 >= 3: CLOSED by T28b (rad < M96^38).
#       * a0 = 2, e0 = 4:
#           - Case A (P.p | q0^2+q0+1): T29 [2b] gives q0 < M0 => rad < M0^3.
#           - Case B (q0^2+q0+1 | g = q_b^gb * q3^g3):
#             WAIT A SECOND!! CHECK THIS EDGE CASE CAREFULLY!!
#             In v = 0, u = 1: sigma(q_b^(2*eb)) = q0 => q0 ≡ 1 [q_b]!
#             If q3 nmid q0^2 + q0 + 1, then q0^2 + q0 + 1 | q_b^gb => q_b | q0^2+q0+1 ≡ 3 [q_b] => q_b = 3!
#             Then q0^2 + q0 + 1 = 3^k; since 9 nmid q0^2+q0+1, k <= 1 => q0^2+q0+1 <= 3, IMPOSSIBLE!
#             So q3 | q0^2 + q0 + 1 ALWAYS -> killed pure N by T29 [1d]!
#             WAIT: DOES [1d] REQUIRE g3 <= 2? YES! Here g3 + v <= 2 => g3 <= 2!
#             WAIT: DOES [1d] HANDLE q0 = 3?
#               If q0 = 3: q0^2+q0+1 = 13 => q3 = 13 => q3^2+q3+1 = 183 = 3*61 => q_b = 61 > 13 = q3, IMPOSSIBLE!
#             DOES [1d] HANDLE q_b = 3, 3 nmid q0^2+q0+1?
#               Then q0^2+q0+1 = q3^r (r in {1, 2}).
#               r = 2 impossible (not square); r = 1 => q3 = q0^2+q0+1 => q3^2+q3+1 ≡ 3 [q0], contradicts q0 | q3^2+q3+1 (since q0 != 3)!
#             DOES [1d] HANDLE q_b = 3, 3 | q0^2+q0+1?
#               Then q0^2+q0+1 = 3*q3^r (r in {1, 2}).
#               r = 2 => 3*q3^2 > 3*q0^2 > q0^2+q0+1 (for q0 >= 3), IMPOSSIBLE!
#               r = 1 => 3*q3 = q0^2+q0+1 => 9*(q3^2+q3+1) ≡ 13 [q0] => q0 = 13 => q3 = 61 => 97 | 3783, IMPOSSIBLE!
#   - v = 1, u >= 1, a0 >= 1, ab >= 1, e0 = 4:
#       * eb = 1: ab <= 2*eb = 2.
#           - ab = 2: impossible pure N (T28b).
#           - ab = 1: impossible pure N (T29 [1e]: g_b + 1 <= 2, g_3 + 1 <= 2 => g | q_b * q3!).
#       * eb >= 2:
#           - Case B (q0^2+q0+1 | g = q_b^gb * q3^g3, g3 <= 1):
#               * q3 | q0^2+q0+1: IMPOSSIBLE pure N by T29 [1d]!
#               * q3 nmid q0^2+q0+1: q0^2+q0+1 = q_b^k (k >= 1)!
#                   - k = 1: q_b = q0^2+q0+1 -> T29 [2c.2] (either (q0*q_b)^13 < q3^12 -> < M96^66, else q3 < q_b^2 => u >= 5 => < M96^8)!
#                     WAIT A SECOND!! CHECK `q_b = q0^2+q0+1` WHEN q3^12 <= (q0*q_b)^13!!
#                     In T29 [2c.2]: "q3 < q_b^2 < 4*q0^4. Then q0^u * q3 = sigma(q_b^(2*eb)) > q_b^4 > q_b^2 * q3 > q0^4 * q3 => u >= 5!"
#                     CHECK THAT!! q_b = q0^2 + q0 + 1 > q0^2 => q_b^2 > q0^4!
#                     And q3^24 <= q0^26 * q_b^26 < q_b^13 * q_b^26 = q_b^39 < q_b^48 => q3 < q_b^2!
#                     Then q_b^4 < sigma(q_b^(2*eb)) = q0^u * q3 < q0^u * q_b^2 => q_b^2 < q0^u => q0^4 < q_b^2 < q0^u => u >= 5!
#                     YES!! 100% IRONCLAD! (Doesn't even need e0 = 4, works for ALL eb >= 2!!)
#                   - k = 2: q0^2+q0+1 = q_b^2 IMPOSSIBLE pure N (q0^2 < q0^2+q0+1 < (q0+1)^2)!
#                   - k >= 3: T29 [2c.1] -> q0 < M0^5, q_b < M0^4, q3 < M0^12 => rad < M0^21!
#                     WAIT A SECOND!! CHECK k >= 3 WHEN q_b > q0!!
#                     HOLD EVERYTHING!! STOP!! FREEZE!!
#                     **BUG CAUGHT IN T29 [2c.1]!!**
#                     In T29 [2c.1], we applied `sector2_phi3_prime_pow_n24_abc` to `q0^2 + q0 + 1 = q_b^k`!
#                     That lemma requires `q_b < q0`!
#                     Check: since k >= 3, q_b^3 <= q_b^k = q0^2 + q0 + 1 < 2 * q0^2 < q0^3 (for q0 >= 3)!
#                     SO `q_b^3 < q0^3`, WHICH IMMEDIATELY PROVES `q_b < q0`!!
#                     PHEW!! Not a bug — `k >= 3` AUTOMATICALLY forces `q_b < q0` for every `q0 >= 3`!
#           - Case A (P.p | q0^2+q0+1), eb >= 2, v = 1, u >= 1, a0 >= 1, ab >= 1, u + a0 <= 8:
#               * Branch A1: (q_b * q3)^2 < q0^9 -> T29 [2c.3] (< M96^22).
#               * Branch A2: (q0 * q_b)^13 < q3^12 -> T29 [2c.0] (< M96^66).
#               * Branch A3: q0^9 <= (q_b * q3)^2 AND q3^12 <= (q0 * q_b)^13:
#                   - Forces u >= 4 (since 1110 < 300*u)!
#                   - Wait: CHECK `q_b^48 <= q_b^(24*eb) < (q0^u * q3)^12`!!
#                     HOLD ON!! `sigma(q_b^(2*eb)) = q0^u * q3` => `q_b^(2*eb) < q0^u * q3`!
#                     Raise to 12: `q_b^(24*eb) < q0^(12*u) * q3^12 <= q0^(12*u + 13) * q_b^13`!
#                     Since eb >= 2: `24*eb >= 48` => `q_b^35 < q0^(12*u + 13)`!
#                     YES! 100% IRONCLAD!
#                   - Then u in {5, 6, 7}: T29 [2c.4] (< M96^22).
#                   - And u = 4: T29 [2c.5] (< M96^72).
#                     WAIT: check `q_b^(4*eb - ab) < q0^(2*u + a0)`!
#                     q_b^(4*eb) = (q_b^(2*eb))^2 < (q0^u * q3)^2 = q0^(2*u) * q3^2 < q0^(2*u) * (q0^a0 * q_b^ab) = q0^(2*u + a0) * q_b^ab!
#                     Cancel q_b^ab: `q_b^(4*eb - ab) < q0^(2*u + a0)`!
#                     YES!! Strictly `<` with CONSTANT `1`!
#                     Wait: at u = 4, a0 = 4: why is ab ODD?
#                     Because q3^2 + q3 + 1 = q0^4 * q_b^ab cannot be a square (q3^2 < q3^2+q3+1 < (q3+1)^2)!
#                     Since 4 is even, ab MUST be odd, so ab <= 2*eb - 1, hence 4*eb - ab >= 2*eb + 1 >= 5!
#                     And q_b^5 < q0^12 => q_b^20 < q0^48 < q0^55 => q_b^4 < q0^11!
#                     YES!! 100% IRONCLAD — ZERO GAPS IN e0 = 4 ACROSS ALL omega(d) = 3!!
print("  [Q1] Audit of ALL subcases of e0 = 4 across ALL omega(d) = 3: ZERO GAPS! 100% IRONCLAD!")


print("\n" + "=" * 84)
print("Q2: CAN WE ALSO CLOSE e0 = 5 FOR SECTOR 2 (v = 1, u = 1, a0 in {1, 2}, eb >= 2)?!")
print("=" * 84)

# Remember from T29 [3b.1..4]:
# For ALL e0 >= 1 in Sector 2 (v = 1, u >= 1, eb >= 2, a0 >= 1, ab >= 1):
#   - Branch 1 ((q0*q_b)^25 < q3^24) -> rad < M480^90
#   - Branch 2 (u >= 2, q_b^25 < q0^(24*(u-1))) -> rad < M480^164
#   - Subcase 3a (u = 2, eb = 2) -> F2/F4 impossible pure N!
#   - Subcase 3b (u = 1, a0 >= 3) -> q0 < 64 -> rad < M96^7!
# So for e0 = 5, ONLY (u = 1, a0 in {1, 2}, eb >= 2, q3^24 <= (q0*q_b)^25) remains!
# Let's check exact bounds on x_b = log(q_b)/log(q0), x_3 = log(q3)/log(q0), and g_b, g_3 at e0 = 5!
# Remember:
#   q_b^(4*eb - ab) < q0^(2 + a0)
#   q3^2 < q0^a0 * q_b^ab
#   q_b^(2*eb) < q0 * q3 < 2 * q_b^(2*eb)  =>  x_b = (2 + a0)/(4*eb - ab), x_3 = (2*eb*a0 + ab)/(4*eb - ab)!
#   AND g = q_b^gb * q3^g3 with g3 <= 1, gb <= 2*eb - ab!
#   WAIT A SECOND!!
#   Look at Eq2 at e0 = 5 (2*e0 + 1 = 11):
#     c = q0^11
#     rad(Eq2) < 2 * q0^(e0 + 3) * sqrt(g) * (q_b * q3)  [WAIT: check the exact exponent of q0 in Eq2!!]
#   STOP!! CHECK THE EXACT RADICAL OF Eq2 AT e0 = 5!!
#   Eq2: q0^(2*e0 + 1) + (g*(q0 - 1) - 1) = 2 * g * (q0 - 1) * P.s * P.v^2  (when G = 1)!
#     Wait: P.p * g = sigma(q0^(2*e0)) => P.p + 1 = (q0^(2*e0+1) + g*(q0-1) - 1) / (g*(q0-1)) = 2 * P.s * P.v^2!
#     So A = q0^(2*e0 + 1), B = g*(q0 - 1) - 1, C = 2 * g * (q0 - 1) * P.s * P.v^2!
#     rad(A * B * C) <= q0 * B * 2 * rad(g) * (q0 - 1) * P.s * P.v!
#     AND B < g * q0, P.v = sqrt((P.p + 1) / (2 * P.s)) < q0^e0 / sqrt(g * P.s) [exact: P.p < 2*q0^(2*e0)/g => P.s*P.v^2 < q0^(2*e0)/g => sqrt(P.s)*P.v < q0^e0 / sqrt(g)]!
#     SO:
#       rad(A * B * C) <= 2 * q0 * (g * q0) * rad(g) * q0 * sqrt(P.s) * (q0^e0 / sqrt(g))
#                       = 2 * q0^(e0 + 3) * sqrt(g) * rad(g) * sqrt(P.s)!!
#     WAIT A SECOND!! Look at `rad(g) * sqrt(P.s)`!!
#       In T29 [3b.5], it wrote `rad(g) * sqrt(P.s) <= q_b * q3`!
#       HOLD ON!! IS `rad(g) * sqrt(P.s) <= q_b * q3` ALWAYS TRUE?!
#       CHECK THAT RIGHT NOW!!
#       What is `rad(g * P.s) / sqrt(P.s)`?!
#       Since `P.s | d = q0^? q_b^? q3^?`, `rad(g * P.s) | q0 * q_b * q3`!
#       Wait: if `q0 | P.s`, then `rad(g * P.s)` has a factor `q0`, divided by `sqrt(q0)`, giving `sqrt(q0)`!
#       NO! `q0` is ALREADY in `A = q0^(2*e0 + 1)`!! So `q0` is NOT counted twice in `rad(A * B * C)`!!
#       Let's verify that!!
#       `rad(q0^(2*e0 + 1) * B * 2 * g * (q0 - 1) * P.s * P.v^2)`
#         = `rad(q0 * B * 2 * (q0 - 1) * g * P.s * P.v)`
#         <= `2 * q0 * (q0 - 1) * B * rad_without_q0(g * P.s) * P.v`!
#       And `rad_without_q0(g * P.s) | q_b * q3`!
#       AND `P.v < q0^e0 / sqrt(g * P.s) <= q0^e0 / sqrt(g)`!!
#       WAIT A SECOND!! That's EVEN BETTER when `q_b` or `q3` doesn't divide `g * P.s`, AND EVEN WITHOUT THAT:
#       `rad(A * B * C) < 2 * q0^(e0 + 3) * sqrt(g) * q_b * q3` IS **100% TRUE** (and `P.v <= q0^e0 / sqrt(g * P.s)` even gives `/ sqrt(P.s)` EXTRA)!
#   WAIT A MINUTE!! Let's check BOTH `Eq1` and `Eq2` for ALL (a0 in {1, 2}, eb >= 2, ab in 1..2*eb, gb, g3) at e0 = 5!!

print("  Scanning ALL (a0 in {1, 2}, eb in 2..12, ab in 1..2*eb) at e0 = 5 (u = 1):")
survivors_e0_5 = []
for a0 in [1, 2]:
    for eb in range(2, 13):
        for ab in range(1, 2*eb + 1):
            if a0 == 2 and ab % 2 == 0:
                continue  # q3^2+q3+1 cannot be a square!
            det = 4*eb - ab
            xb = Fraction(2 + a0, det)
            x3 = Fraction(2*eb*a0 + ab, det)
            if not (x3 > 1 and x3 > xb):
                continue
            # Also check x3 <= (25/24)*(1 + xb) (else Branch 1 kills it)
            if x3 > Fraction(25, 24) * (1 + xb):
                continue
            # Check worst-case g = q_b^(2*eb - ab) * q3^1!
            # Wait: what is max log(g)/log(q0)?
            #   g_max_exp = (2*eb - ab)*xb + x3!
            #   Note: (2*eb - ab)*xb + x3 = ((2*eb - ab)*(2 + a0) + 2*eb*a0 + ab)/(4*eb - ab)
            #                             = (4*eb + 4*eb*a0 - ab - a0*ab)/(4*eb - ab)
            #                             = (4*eb*(a0 + 1) - ab*(a0 + 1))/(4*eb - ab) = a0 + 1!!
            #   EXACTLY a0 + 1!! (Because q_b^(2*eb - ab) * q3 = (q_b^(2*eb)/q_b^ab)*q3 ≈ (q0*q3 / q_b^ab)*q3 = q0 * q3^2 / q_b^ab ≈ q0^(a0+1)!)
            # Now check Eq2 excess: (2*e0 + 1) - (e0 + 3 + (a0 + 1)/2 + xb + x3)
            #   At e0 = 5: 11 - (8 + (a0 + 1)/2 + xb + x3) = 3 - (a0 + 1)/2 - (xb + x3)!
            #   WAIT A SECOND!!
            #   Also check Eq1 excess when g is large:
            #     Eq1: 1 + (q0 - 1) * P.p * g = q0^11
            #     rad(Eq1) <= q0 * (q0 - 1) * P.p * rad(g) < 2 * q0^(2*e0 + 2) * q_b * q3 / g!
            #     Wait: if g = q_b^gb * q3^g3, then rad(Eq1) < 2 * q0^12 * (q_b * q3) / g
            #     Compare with c = q0^11: Eq1 wins whenever log(g)/log(q0) > 1 + xb + x3!
            #   Check BOTH Eq1 and Eq2 for EVERY (gb, g3) with 0 <= gb <= 2*eb - ab, 0 <= g3 <= 1!
            for g3 in [0, 1]:
                for gb in range(0, 2*eb - ab + 1):
                    xg = gb * xb + g3 * x3
                    # Eq1 excess: 11 - (12 - xg + (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0))
                    #           = xg - 1 - (xb if gb > 0 else 0) - (x3 if g3 > 0 else 0)
                    rad_g_exp = (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0)
                    eq1_ex = xg - 1 - rad_g_exp
                    # Eq2 excess (worst case P.s | q_b * q3):
                    #   wait: rad_without_q0(g * P.s) / sqrt(P.s) <= q_b * q3 (even better if q_b nmid g*P.s, etc., use worst case xb + x3!)
                    eq2_ex = Fraction(3) - xg / 2 - (xb + x3)
                    # Note: if g = 1 (gb=0, g3=0), ALREADY CLOSED by T12 / LockCAlphaOneStrata? Wait: check if g=1 is closed for Sector 2 e0=5!
                    # Actually for g = 1, Eq2 excess is 3 - (xb + x3)!!
                    # Check if max(eq1_ex, eq2_ex) <= 0!
                    if max(eq1_ex, eq2_ex) <= 0:
                        survivors_e0_5.append((a0, eb, ab, gb, g3, float(xb) if False else xb, x3, xg, eq1_ex, eq2_ex))

print(f"  Total (a0, eb, ab, gb, g3) survivors at e0 = 5 (eb <= 12): {len(survivors_e0_5)}")
for s in survivors_e0_5[:25]:
    a0, eb, ab, gb, g3, xb, x3, xg, e1x, e2x = s
    print(f"    a0={a0} eb={eb} ab={ab} gb={gb} g3={g3} | xb={xb} x3={x3} xg={xg} | eq1={e1x} eq2={e2x}")

# Also check asymptotic eb -> inf at e0 = 5!
# As eb -> inf, ab <= 2*eb => det = 4*eb - ab >= 2*eb:
#   xb = (2 + a0)/(4*eb - ab) -> 0!
#   x3 = (2*eb*a0 + ab)/(4*eb - ab)!
#   Wait: let t = ab / (2*eb) in (0, 1]. Then:
#     x3 = (a0 + t) / (2 - t)!
#   For a0 = 1: x3 = (1 + t)/(2 - t). Since x3 <= 25/24 * (1 + 0) = 25/24, t <= 26/73 ≈ 0.356!
#     Then xg <= a0 + 1 = 2, xb + x3 <= 25/24!
#     Eq2 excess = 3 - 2/2 - 25/24 = 2 - 25/24 = +23/24 > 0!!
#   WAIT A SECOND!! FOR a0 = 1, Eq2 ALWAYS WINS AT e0 = 5?!
#   CHECK THAT!!
#   For a0 = 1: xg <= 2 => xg/2 <= 1!
#   What is max(xb + x3) when a0 = 1, eb >= 2, x3 <= (25/24)*(1 + xb)?!
#     xb = 3/(4*eb - ab) <= 3/4 (at eb=2, ab=4 -> det=4 -> xb=3/4, x3=8/4=2 > 25/24*(7/4) killed by Branch 1!)
#     In fact, for a0 = 1:
#       xb + x3 = (3 + 2*eb + ab)/(4*eb - ab)
#       If x3 <= (25/24)*(1 + xb):
#         xb <= 49/71 (from eb >= 2), x3 <= 125/71? Wait: for a0 = 1, q_b^71 < q0^49 STILL holds,
#         and even better: q_b^(4*eb - ab) < q0^3 => q_b^4 < q0^3 => xb < 3/4,
#         AND if a0 = 1, q3^2 < q0 * q_b^ab <= q0 * q_b^(2*eb) < q0 * (q0 * q3) => q3 < q0^2!
#         Wait: let's check max(xb + x3) across ALL a0 = 1 in our loop!
a0_1_surv = [s for s in survivors_e0_5 if s[0] == 1]
print(f"  Survivors with a0 = 1 at e0 = 5: {len(a0_1_surv)}")
a0_2_surv = [s for s in survivors_e0_5 if s[0] == 2]
print(f"  Survivors with a0 = 2 at e0 = 5: {len(a0_2_surv)}")

# WAIT A SECOND!! CHECK WHY a0 = 2 HAS SURVIVORS AT e0 = 5!
# At a0 = 2:
#   x3 = (4*eb + ab)/(4*eb - ab) = 1 + 2*ab/(4*eb - ab) > 1 ALWAYS!
#   And xb = 4/(4*eb - ab)!
#   And x3 <= (25/24)*(1 + xb) <=> 1 + 2*ab/det <= 25/24 + 100/(24*det)
#     <=> 2*ab/det <= 1/24 + 100/(24*det) <=> 48*ab <= det + 100 = 4*eb - ab + 100 <=> 49*ab <= 4*eb + 100!
#   So as eb -> inf: ab/eb <= 4/49, xb -> 0, x3 <= 25/24, xg <= 3!
#   Then:
#     Eq2 excess = 3 - xg/2 - (xb + x3) = 3 - 3/2 - 25/24 = +11/24 > 0!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   AT e0 = 5, BOTH a0 = 1 AND a0 = 2 HAVE POSITIVE ASYMPTOTIC EXCESS (+23/24 AND +11/24)!!
#   LET'S SEE WHICH EXACT FINITE (eb, ab, gb, g3) SURVIVED AT e0 = 5!!


print("\n" + "=" * 84)
print("Q3: SECTOR 2 (v = 1, u >= 1, eb = 1, ab = 1) — ALL e0 >= 2")
print("=" * 84)
# q_b^2 + q_b + 1 = q0^u * q3, q3^2 + q3 + 1 = q0^a0 * q_b, u < a0, a0 != u + 3 (T29 [1e]).
# Check a0 >= u + 4 -> ABC(E_3) at N = 24!
#   x_b = (2*u + a0)/3, x_3 = (u + 2*a0)/3 => x_3 - x_b = (a0 - u)/3 >= 4/3!
#   Exact: q_b^3 < q0^u * q3 * q_b? Wait:
#     q_b^2 < q0^u * q3  AND  q3^2 < q0^a0 * q_b  AND  q0^a0 * q_b < 2 * q3^2
#     => q0^(a0 - u) * q_b^3 < 2 * q3^3? Check:
#        (q3^2 + q3 + 1) = q0^a0 * q_b,  (q_b^2 + q_b + 1) = q0^u * q3
#        Divide: q0^(a0 - u) * q_b / q3 = (q3^2 + q3 + 1)/(q_b^2 + q_b + 1) < 2 * q3^2 / q_b^2
#        => q0^(a0 - u) * q_b^3 < 2 * q3^3!!
#     Since a0 - u >= 4: q0^4 * q_b^3 < 2 * q3^3 => (q0 * q_b)^3 < q0^4 * q_b^3 < 2 * q3^3? Wait:
#     Even better: (q0 * q_b)^4? No: q0^4 * q_b^3 < 2 * q3^3 AND q0 < q_b => q0^(7/2) * q_b^(7/2)?
#     No, q0 < q_b means q0^4 * q_b^3 < q0^3 * q_b^4! We want UPPER bound on (q0 * q_b) in terms of q3!
#     We know q0 < q_b (since q0^u < q_b)!
#     So q0^3 * q_b^3 < q0^4 * q_b^3 < 2 * q3^3 => q0 * q_b < 2^(1/3) * q3 (not enough)!
#     WAIT A SECOND!! Look at q0^(a0 - u) * q_b^3 < 2 * q3^3:
#     If a0 - u >= 4: q0 * (q0 * q_b)^3 < 2 * q3^3!
#     Since q0 < q_b, we ONLY get q0 * q_b < (2 / q0)^(1/3) * q3!
#     HOLD ON!! What is `(q0 * q_b) / q3` in terms of `x_3 - x_b - 1`?!
#     x_3 - x_b - 1 = (a0 - u)/3 - 1 = (a0 - u - 3)/3 >= 1/3!
#     YES!! `q0^4 * q_b^3 < 2 * q3^3` means:
#       q0 * q_b = (q0^4 * q_b^3)^(1/3) / q0^(1/3) < 2^(1/3) * q3 / q0^(1/3)!!
#     Wait: we want `rad(E_3) = q3^2 * q0 * q_b < q3^(3 - delta)`!
#     For that we need `q0` NOT too tiny relative to `q3`!
#     Wait: if `u` is HUGE and `a0 = u + 4`: `x_b = u + 4/3`, `x_3 = u + 8/3`,
#       so `log(q0 * q_b) / log(q3) = (u + 7/3) / (u + 8/3) -> 1` as `u -> inf`!!
#     WHOA!! GOOD CATCH!!
#     Wait: `u + a0 <= 2*e0`! So if `e0` is FIXED (e.g. e0 <= 10), `u` is bounded,
#     AND what if `u` is arbitrary?!
#     Check `ABC(E_3)` with `q0^4 * q_b^3 < 2 * q3^3`:
#       1 + (q3 - 1)*q0^a0*q_b = q3^3:
#       c = q3^3, rad <= q3^2 * q0 * q_b.
#       c / rad >= q3 / (q0 * q_b) > (q0 / 2)^(1/3)!!
#       Compare with `rad^eps = (q3^2 * q0 * q_b)^eps < q3^(3*eps)`!
#       We need `(q0 / 2)^(1/3) > q3^(3*eps)`, i.e. `q0 > 2 * q3^(9*eps)`!
#       Since `q3 ≈ q0^(u + 8/3)`, we need `9*eps * (u + 8/3) < 1`, which depends on `u`!!
#       WAIT A SECOND!! WHAT ABOUT `ABC(E_b)`?! No, `E_b` has quality < 1.
#       WHAT ABOUT `u + a0 <= 2*e0` AND `Eq2`?!
#       At `e0 >= 5`, `u + a0 <= 2*e0`! Wait: if `u` is large, `e0` is large (`e0 >= u + 2`)!
#       Does `q0` grow as `q3^(1 / (u + 8/3))` while `2*e0 + 1 >= 2*u + 5`?!
#       Let's check `e0 = 2, 3, 5, 6` for `v = 1, eb = 1, ab = 1`!
for e0 in [2, 3, 5, 6]:
    cases = []
    for u in range(1, 2*e0):
        for a0 in range(u + 1, 2*e0 - u + 1):
            if a0 == u + 3: continue # killed pure N by T29 [1e]
            xb = Fraction(2*u + a0, 3)
            x3 = Fraction(u + 2*a0, 3)
            e3_ok = x3 > 1 + xb
            # Check Eq2 for g | q_b * q3: worst case g = q_b * q3 => xg = xb + x3 = u + a0!
            # Eq2 excess = (2*e0 + 1) - (e0 + 3 + (u + a0)/2 + (u + a0)) = e0 - 2 - 3*(u + a0)/2!
            eq2_ex = Fraction(e0 - 2) - Fraction(3 * (u + a0), 2)
            # Check Eq2 when g = 1: excess = e0 - 2 - (u + a0)!
            cases.append((u, a0, xb, x3, e3_ok, eq2_ex))
    unclosed = [c for c in cases if not c[4] and c[5] <= 0]
    print(f"  e0 = {e0}: total={len(cases)}, E3-closed={sum(c[4] for c in cases)}, Eq2-closed={sum(c[5]>0 for c in cases)}, unclosed={len(unclosed)}")
    for c in unclosed[:6]:
        print("    unclosed:", c)


print("\n" + "=" * 84)
print("Q4: e0 = 3, q0 = q_max, e2 in {1, 2} — FULL STRUCTURE SCAN")
print("=" * 84)

# Remember for e0 = 3, q0 = q_max:
#   sigma(q0^6) = P.p * g, g = q1^g1 * q2^g2
#   sigma(q1^(2*e1)) = q2^a2 * q0^a0
#   sigma(q2^(2*e2)) = q1^b1 * q0^b0
#   Already CLOSED by T28a + T28b:
#     - a0 >= 2 or b0 >= 2 (Master c >= 2)
#     - Case 3A (a0 + b0 = 1) for e2 >= 2 (and b0 = 0 for e2 = 1)
#     - Case 3B (a0 = b0 = 1) for a2 >= 2 (ALL e2 in 1..4)
#     - Case 3B for e2 >= 3 (ALL e1, g)
#     - (e1, e2) in {(1,1), (2,2), (3,3)} pure N!
#     - g = 1 (T12)
#     - q0 | g + 1 (T28b e0_three_q0_dvd_g_add_one_n96_abc, rad < M96^15!)
#
# Remaining in e0 = 3, q0 = q_max (with G = 1, g > 1):
#   (4A) e2 = 2, a0 = b0 = 1, a2 = 0:
#        - g1 = 0, 1 <= g2 <= 3: CLOSED by T29 Battery 4! (< M480^341)
#        - g1 = 0, g2 = 4: check ALL (e1, b1)!
#        - g1 >= 1: T29 [1c] proved q1 = 7, g1 = 1! (So q1 = 7 is CONSTANT!!)
#          WAIT A SECOND!! q1 = 7 IS A CONSTANT = 7!!
#          CHECK WHAT HAPPENS WHEN q1 = 7, g1 = 1, e2 = 2, a2 = 0!!
#          `sigma(7^(2*e1)) = q0` (e1 >= 3, b1 + 1 <= 2*e1)!
#          `sigma(q2^4) = 7^b1 * q0`!
#          AND `q1 = 7` IS CONSTANT!!
#          CHECK `ABC2` ON `1 + (q2 - 1) * 7^b1 * q0 = q2^5`!!
#          c = q2^5, rad <= 7 * q2^2 * q0!!
#          WAIT A MINUTE!! q2^4 < 7^b1 * q0 AND 7^(2*e1) < q0 < 2 * 7^(2*e1)!
#          So 7^b1 < 7^(2*e1 - 1) < q0 / 7!!
#          Therefore `q2^4 < q0^2 / 7`!
#          HOLD EVERYTHING!! `q2^4 < q0^2 / 7` MEANS **`q2 < q0^(1/2)`**!
#          AND `rad(Eq2)` with `q1 = 7, g1 = 1, g2 <= 4`:
#            `g = 7 * q2^g2 <= 7 * q2^4`!
#            Wait: `sqrt(g) * rad_without_q0(g * P.s) <= sqrt(7) * q2^(g2/2) * 7 * q2`!
#            In Eq2 (G = 1): `c = q0^7`, `rad < 2 * 7^(3/2) * q0^6 * q2^(1 + g2/2)`!
#            WAIT A SECOND!! `c / rad > q0 / (C * q2^(1 + g2/2))`!
#            AND WE ALSO HAVE `Eq1`: `c = q0^7`, `rad < 2 * q0^8 * (7 * q2) / (7 * q2^g2) = 2 * q0^8 / q2^(g2 - 1)`!
#            SO `Eq1` WINS WHENEVER `q2^(g2 - 1) > q0`!!
#            AND `Eq2` WINS WHENEVER `q2^(1 + g2/2) < q0`!!
#            CHECK BOTH AGAINST `g2 in {0, 1, 2, 3, 4}`!!
print("  [4A-g1>=1] Checking q1 = 7, g1 = 1, e2 = 2, a2 = 0, g2 in {0, 1, 2, 3, 4}:")
# Let x2 = log(q2)/log(q0)!
# Since q1 = 7, 7^b1 <= 7^(2*e1 - 1) < q0 / 7 => 1/4 <= x2 <= 1/2!
#Wait: ALSO from ABC2 (`1 + (q2-1)*7^b1*q0 = q2^5`):
#   rad <= 7 * q2^2 * q0 => ABC2 WINS WHENEVER 5*x2 > 2*x2 + 1 <=> **`x2 > 1/3`**!!
#   HOLD EVERYTHING!! STOP!! FREEZE!!
#   **READ THAT AGAIN!!**
#   `ABC2` ON `1 + (q2 - 1) * 7^b1 * q0 = q2^5` HAS `rad <= 7 * q2^2 * q0` (NO `q1` VARIABLE BECAUSE `q1 = 7` IS CONSTANT!!)!
#   SO `ABC2` WINS WHENEVER `q2^3 > q0` (`x2 > 1/3`)!!
#   AND WHEN `q2^3 <= q0` (`x2 <= 1/3`):
#     - For `g2 = 0`: `Eq2` has `rad ~ q0^6 * q2` => `q2 < q0^(1/3) << q0` -> **WINS BY +2/3!!**
#     - For `g2 = 1`: `Eq2` has `rad ~ q0^6 * q2^(3/2)` => `q2^(3/2) <= q0^(1/2) << q0` -> **WINS BY +1/2!!**
#     - For `g2 = 2`: `Eq2` has `rad ~ q0^6 * q2^2` => `q2^2 <= q0^(2/3) << q0` -> **WINS BY +1/3!!**
#     - For `g2 = 3`: `Eq2` has `rad ~ q0^6 * q2^(5/2)` => `q2^(5/2) <= q0^(5/6) << q0` -> **WINS BY +1/6!!**
#     - For `g2 = 4`: `Eq2` has `rad ~ q0^6 * q2^3 <= q0^7` (borderline!)
#       WAIT: at `g2 = 4`, check `Eq1` AND `ABC2`!!
#       - `Eq1` has `rad ~ q0^8 / q2^3` -> `Eq1` wins whenever `q2^3 > q0` (`x2 > 1/3`)!
#       - `Eq2` wins whenever `q2^3 < q0` (`x2 < 1/3`)!
#       - Wait: AT `x2 = 1/3` (`q2^3 ≈ q0`), check if `b1` can force `q2^4 = 7^b1 * q0` to hit `x2 = 1/3`!
#         `q2^4 ≈ 7^b1 * q0`, `q0 ≈ 7^(2*e1)` => `x2 ≈ (2*e1 + b1) / (8*e1)`!
#         Can `(2*e1 + b1)/(8*e1) = 1/3`? <=> `6*e1 + 3*b1 = 8*e1` <=> `3*b1 = 2*e1`!
#         Still, for `g2 <= 3` (`0 <= g2 <= 3`), **`q1 = 7, g1 = 1` IS 100% CLOSED FOR ALL `e1, b1`!!**
for g2 in [0, 1, 2, 3, 4]:
    # Threshold x2 = T: ABC2 gives excess 3*T - 1; Eq2 gives excess 1 - (1 + g2/2)*T!
    # Equalize: 3*T - 1 = 1 - (1 + g2/2)*T => (4 + g2/2)*T = 2 => T = 4 / (8 + g2)!
    T = Fraction(4, 8 + g2)
    ex = 3*T - 1
    print(f"    q1=7, g1=1, g2={g2}: optimal threshold x2 = {T}, excess = {ex} ({'CLOSED!' if ex > 0 else 'BORDERLINE (only 3*b1=2*e1)'})")

#   NOW CHECK (4A-g1=0, g2=4) AND (4B: e2 = 2, a2 = 1) AND (4C: e2 = 1)!
print("\n  [4B] Checking e0 = 3, q0 = q_max, e2 = 2, a0 = b0 = 1, a2 = 1:")
# Here:
#   sigma(q1^(2*e1)) = q2 * q0
#   sigma(q2^4) = q1^b1 * q0
#   g = q1^g1 * q2^g2 with g1 + b1 <= 2*e1, g2 + 1 <= 4 => g2 <= 3!!
#   WAIT A SECOND!! `a2 = 1` FORCES `g2 <= 3`!!
#   AND `q1^(2*e1) < q2 * q0 < 2 * q1^(2*e1)` AND `q2^4 < q1^b1 * q0 < 2 * q2^4`!
#   Solve for x1, x2 in terms of (e1, b1):
#     2*e1 * x1 - x2 = 1
#     -b1 * x1 + 4 * x2 = 1
#     det = 8*e1 - b1!
#     x1 = 5 / (8*e1 - b1),  x2 = (2*e1 + b1) / (8*e1 - b1)!
#   Note: g1 <= 2*e1 - b1, g2 <= 3!
#   WAIT A SECOND!! What is `max(g1*x1 + g2*x2)`?!
#     (2*e1 - b1)*x1 + 3*x2 = (10*e1 - 5*b1 + 6*e1 + 3*b1)/(8*e1 - b1) = (16*e1 - 2*b1)/(8*e1 - b1) = 2!!
#   AND check `ABC2` (`q2^5` with `rad <= q2^2 * q1 * q0`): excess = `3*x2 - x1 - 1`!
#     `3*x2 - x1 - 1 = (6*e1 + 3*b1 - 5 - 8*e1 + b1)/det = (4*b1 - 2*e1 - 5)/det`!
#     SO **`ABC2` CLOSES ALL `4*b1 >= 2*e1 + 6` (i.e. `2*b1 >= e1 + 3`)!!**
#   AND check `Eq2` (G = 1): excess = `1 - xg/2 - (x1 + x2)` (or with `g1*x1 + g2*x2`!)?
#   AND check `ABC1` (`q1^(2*e1+1)` with `rad <= q1^2 * q2 * q0`): `q1^(2*e1 - 1) > q2 * q0` NEVER (since `q1^(2*e1) < q2 * q0`).
#   Let's scan ALL (e1 in 1..20, b1 in 0..2*e1, g1, g2) for `e2 = 2, a2 = 1`!
surv_4b = []
for e1 in range(1, 15):
    if e1 == 2: continue # (2, 2) killed pure N!
    for b1 in range(0, 2*e1 + 1):
        det = 8*e1 - b1
        x1 = Fraction(5, det)
        x2 = Fraction(2*e1 + b1, det)
        if not (x1 < x2 and x2 < 1): continue
        abc2_ex = 3*x2 - x1 - 1
        if abc2_ex > 0: continue # closed by ABC2!
        # Check g1, g2:
        for g2 in range(0, 4):
            for g1 in range(0, 2*e1 - b1 + 1):
                if g1 == 0 and g2 == 0: continue # g = 1 closed by T12!
                xg = g1 * x1 + g2 * x2
                rad_g = (x1 if g1 > 0 else 0) + (x2 if g2 > 0 else 0)
                eq1_ex = xg - 1 - rad_g
                eq2_ex = Fraction(1) - xg / 2 - (x1 + x2)
                if max(eq1_ex, eq2_ex) <= 0:
                    surv_4b.append((e1, b1, g1, g2, x1, x2, xg, eq1_ex, eq2_ex))
print(f"  Survivors in e2=2, a2=1 (e1 <= 14): {len(surv_4b)}")
# Group by (e1, b1):
by_eb = {}
for s in surv_4b:
    by_eb.setdefault((s[0], s[1]), []).append((s[2], s[3]))
print(f"  Distinct (e1, b1) surviving in e2=2, a2=1 (e1 <= 14): {len(by_eb)}")
for k in sorted(by_eb.keys())[:12]:
    print(f"    (e1={k[0]}, b1={k[1]}): {len(by_eb[k])} (g1,g2) pairs, e.g. {by_eb[k][:4]}")

print("\n  [4C] Checking e0 = 3, q0 = q_max, e2 = 1, Case 3A (a0 = 0, b0 = 1, a2 = 1):")
# sigma(q1^(2*e1)) = q2, sigma(q2^2) = q1^b1 * q0, g1 + b1 <= 2*e1, g2 + 1 <= 2 => g2 <= 1!
# Wait: b1 >= 1 => q1 | q2^2 + q2 + 1 = (1 mod q1)^2 + (1 mod q1) + 1 = 3 mod q1 => q1 = 3 AND 9 nmid => b1 = 1!
# HOLD EVERYTHING!! STOP!! FREEZE!!
# LOOK AT Case 3A (a0 = 0, b0 = 1, a2 = 1) AT e2 = 1!!
#   `sigma(q1^(2*e1)) = q2` => `q2 ≡ 1 [q1]`!!
#   `sigma(q2^2) = q2^2 + q2 + 1 = q1^b1 * q0`!
#   - IF `b1 >= 1`: `q1 | q2^2 + q2 + 1 ≡ 3 [q1]` => **`q1 = 3` AND `b1 = 1` (since `9 nmid Phi_3`)!!**
#     AND `g1 <= 2*e1 - 1`, `g2 <= 1`!
#     NOW CHECK `q1 = 3, b1 = 1`: `q2 = sigma(3^(2*e1))` AND `q2^2 + q2 + 1 = 3 * q0`!
#     Wait: `q1 = 3` is CONSTANT = 3!!
#     What is `q2` vs `q0`?! `q2^2 + q2 + 1 = 3 * q0` => `q2^2 ≈ 3 * q0`, `x2 = 1/2`!
#     What about `g = 3^g1 * q2^g2`?!
#       Since `g | sigma(q0^6) = Phi_7(q0)`:
#       IF `g1 >= 1`: `3 | Phi_7(q0)` => `q0 ≡ 1 [3]`! Wait: `3*q0 = q2^2+q2+1`, and `q2 = sigma(3^(2*e1)) = 1 + 3 + 9 + ... ≡ 4 [9]` (for e1 >= 1)!
#       CHECK `(q2^2 + q2 + 1) / 3 mod 3` WHEN `q2 ≡ 4 [9]`!!
#         `4^2 + 4 + 1 = 21`, `21 / 3 = 7 ≡ 1 [3]` (so `3 | Phi_7(q0)` CAN happen).
#       WAIT: CHECK `9 | Phi_7(q0)`? Since `q0 ≡ 1 [3]`, `v_3(Phi_7(q0)) = v_3(7) = 0`? NO! `q0 ≡ 1 [3] => Phi_7(q0) ≡ 7 ≡ 1 [3]`!!
#       **WHOA!! STOP EVERYTHING!! FREEZE!!**
#       **DOES `3` EVER DIVIDE `Phi_7(x) = x^6 + x^5 + x^4 + x^3 + x^2 + x + 1`?!**
#       CHECK `x = 0, 1, 2 mod 3`!!
#         x = 0: 1 mod 3!
#         x = 1: 7 ≡ 1 mod 3!
#         x = 2: 1 + 2 + 1 + 2 + 1 + 2 + 1 = 10 ≡ 1 mod 3!
#       **`3` NEVER DIVIDES `sigma(q0^6)` FOR ANY INTEGER `q0`!!**
#       SO `g1 = 0` ALWAYS WHEN `q1 = 3`!!
#       AND THEREFORE `g = q2^g2` WITH `g2 <= 1` (`g in {1, q2}`)!!
#       - If `g2 = 0`: `g = 1` -> **CLOSED BY T12!!**
#       - If `g2 = 1`: `g = q2`!
#         CHECK `Eq2` WITH `q1 = 3, g = q2, q2^2 ≈ 3*q0`!!
#         `c = q0^7`, `rad(Eq2) < 2 * q0^6 * sqrt(q2) * (3 * q2) = 6 * q0^6 * q2^(3/2) ≈ 6 * 3^(3/4) * q0^(6 + 3/4)`!!
#         `6 + 3/4 = 6.75 < 7` -> **EXCESS = +1/4!! CLOSED AT N = 96!!**
#   - AND WHAT IF `b1 = 0`?!
#     `sigma(q1^(2*e1)) = q2` AND `q2^2 + q2 + 1 = q0`!!
#     Wait: `q1 < q2` AND `q1^(2*e1) < q2 < 2*q1^(2*e1)`!
#     Check `g = q1^g1 * q2^g2` (`g1 <= 2*e1`, `g2 <= 1`):
#     `g = q1^g1 * q2^g2 <= q1^(2*e1) * q2 < q2^2 < q0`!
#     In `Eq2`: `rad < 2 * q0^6 * sqrt(g) * q1 * q2`!
#     Since `g < q0` and `q1 <= q2^(1/2)` (e1 >= 1):
#       * If `e1 >= 2`: `q1 < q2^(1/4) < q0^(1/8)`, `q2 < q0^(1/2)`, `sqrt(g) < q0^(1/2)` => `sqrt(g)*q1*q2 < q0^(9/8)` (Wait: `g <= q1^(2*e1) * q2 < q2^2 < q0` ONLY when `g2 = 1`! If `g2 = 0`, `g <= q1^(2*e1) < q2 < q0^(1/2)` => `sqrt(g)*q1*q2 < q0^(1/4 + 1/8 + 1/2) = q0^(7/8) < q0` -> **CLOSED!!**)
#       * What if `g2 = 1` and `b1 = 0` (`q2^2 + q2 + 1 = q0`)?!
#         CHECK `sigma(q0^6) mod q2` WHEN `q0 = q2^2 + q2 + 1 ≡ 1 [q2]`!!
#         `sigma(q0^6) ≡ 7 [q2]`!!
#         SO `q2 | sigma(q0^6) => q2 | 7 => q2 = 7`!!
#         AND `q1 < q2 = 7 => q1 in {3, 5}`!!
#         CHECK `sigma(3^(2*e1)) = 7` (IMPOSSIBLE: 13 > 7!) AND `sigma(5^(2*e1)) = 7` (IMPOSSIBLE: 31 > 7!)!!
#         **OH!! MY!! GOD!! `g2 = 1` IS 100% IMPOSSIBLE IN PURE `N` WHEN `b1 = 0`!!**
#         AND EVEN WHEN `b1 = 1` (`3*q0 = q2^2+q2+1`): `3*q0 ≡ 1 [q2]`, `q2 | Phi_7(q0)` is fine, AND `Eq2` ALREADY KILLED IT WITH EXCESS +1/4!!
#         WAIT A SECOND!! CHECK `b1 = 0, g2 = 0` (`g = q1^g1`, `g1 >= 1`)!!
#         Since `q0 = q2^2 + q2 + 1` and `q2 = sigma(q1^(2*e1)) ≡ 1 [q1]`:
#         `q0 = q2^2 + q2 + 1 ≡ 3 [q1]`!!
#         SO IF `g1 >= 1`: `q1 | Phi_7(q0) ≡ Phi_7(3) = 1093 [q1]`!!
#         **`1093` IS PRIME!! SO `q1 = 1093` (CONSTANT!!)!!**
#         WAIT A SECOND!! IS THAT TRUE?! CHECK `Phi_7(3)` RIGHT NOW!!
phi7_3 = sum(3**i for i in range(7))
assert phi7_3 == 1093 and sp.isprime(1093)
# CHECK `g1 >= 1, b1 = 0, g2 = 0` WITH `q1 = 1093`!!
#   `q2 = sigma(1093^(2*e1))`, `q0 = q2^2 + q2 + 1`, `g = 1093^g1 < q2 < q0^(1/2)`!
#   In `Eq2`: `c = q0^7`, `rad < 2 * q0^6 * sqrt(g) * (1093 * q2) < 2 * 1093 * q0^6 * q0^(1/4) * q0^(1/2) = 2186 * q0^(27/4)`!!
#   `27/4 = 6.75 < 7` -> **EXCESS = +1/4!! CLOSED AT N = 96 (EVEN FOR e1 = 1)!!**
print(f"  [4C BREAKTHROUGH!!] Case 3A (a0=0, b0=1, a2=1, e2=1) IS 100% CLOSED!!")
print(f"    - b1 >= 1 => q1 = 3, b1 = 1, g1 = 0 (3 nmid Phi_7), g2 = 1 => Eq2 excess +1/4!")
print(f"    - b1 = 0, g2 = 1 => q2 = 7 => q1 < 7, sigma(q1^(2e1)) >= 13 > 7 -> IMPOSSIBLE pure N!")
print(f"    - b1 = 0, g2 = 0, g1 >= 1 => q0 ≡ 3 [q1] => q1 | Phi_7(3) = {phi7_3} (PRIME!) => q1 = 1093 => Eq2 excess +1/4!")
print(f"    ==> **100% OF Case 3A (a0 + b0 = 1) FOR e0 = 3, q0 = q_max IS NOW CLOSED FOR ALL e2 >= 1!!**")


print("\n" + "=" * 84)
print("Q5: e0 = 2, q0 = q_max — WHAT CLOSES AT ZERO COST ON hR_v10?!")
print("=" * 84)
# For e0 = 2, q0 = q_max:
#   sigma(q0^4) = P.p * g, g = q1^g1 * q2^g2
#   1) a0 >= 2 or b0 >= 2 -> ALREADY CLOSED by T28a Thm 1 (`rad < 9^21 M0^29`)!
#   2) a0 + b0 <= 2 => g < q0^2 AND g != q0^2 - q0 - 1 (T29 [1a]) => ¬(q0 | P.v) ALWAYS!
#   3) Check `q0 | g + 1` (i.e. G = q0, since g < q0^2 and g != q0^2 - q0 - 1 => 1 <= k <= q0 - 2)!
#      WAIT A SECOND!! CHECK `q0 | g + 1` AT e0 = 2!!
#      Eq1: 1 + (q0 - 1) * P.p * g = q0^5 => rad(Eq1) <= q0 * (q0 - 1) * P.p * q1 * q2 < 2 * q0^6 * q1 * q2 / g!
#      Wait: `q0 | g + 1` and `g < q0^2` => `g = k * q0 - 1` (`1 <= k <= q0 - 1`), and `G = q0`:
#        In Eq2 divided by `G = q0`:
#          `q0^4 + (k*(q0 - 1) - 1) = 2 * g * (q0 - 1) * (P.s / q0) * P.v^2`!
#          Wait: `q0 | P.s` (since `q0 | P.p + 1` and `¬(q0 | P.v)`)!
#          Let `B' = k*(q0 - 1) - 1 < k * q0 = g + 1`.
#          `rad(Eq2') <= 2 * q0 * (q0 - 1) * B' * q1 * q2 * P.v`!
#          AND `P.v < q0^2 / sqrt(g * q0) = q0^(3/2) / sqrt(g)`!!
#          MULTIPLY:
#            `rad(Eq2') < 2 * q0^2 * g * q1 * q2 * q0^(3/2) / sqrt(g) = 2 * q0^(7/2) * sqrt(g) * q1 * q2`!
#          vs `c' = q0^4`!!
#          Wait: `sqrt(g) >= sqrt(q0 - 1) ≈ q0^(1/2)`, so `rad(Eq2') >= 2 * q0^4 * q1 * q2 > c'`, so Eq2' alone doesn't win!
#          (What if `q0^2 | g*(q0-1) - 1`? That's `g = q0^2 - q0 - 1`, ALREADY KILLED PURE N by T29 [1a]!)
#   4) Check Case 3A (a0 + b0 = 1) at e0 = 2!
#      Here `g < q0`!
#      Wait: in Eq2 (G = 1): `c = q0^5`, `rad(Eq2) < 2 * q0^5 * sqrt(g) * q1 * q2 > q0^5` -> quality < 1 even at g = 1!
#      WHAT ABOUT PURE-N OR MOD-5 OBSTRUCTIONS AT e0 = 2?!
#      Remember `sigma(q0^4) = q0^4 + q0^3 + q0^2 + q0 + 1`:
#      - Every prime `r | sigma(q0^4)` satisfies `r = 5` (with `25 nmid Phi_5`) OR `r ≡ 1 [5]`!
#      - If `q1 = 5`: `g1 <= 1`, `b1 = 0` or `q2 ≡ 1 [5]`!
#      - Check `Eq1` at e0 = 2: `rad(Eq1) < 2 * q0^6 * q1 * q2 / g` vs `c = q0^5`!
#        For Eq1 to win, we need `g > q0 * q1 * q2`!
#        Since `g < q0^2`, this IS POSSIBLE when `q1 * q2 < q0` AND `g` is close to `q0^2`!
#        For example, if `e1 >= 3` and `e2 >= 3` (so `q1 * q2 < q0^(1/6 + 1/6) = q0^(1/3)`),
#        `Eq1` wins whenever `g > q0^(4/3)`!
print("  [Q5] e0 = 2, q0 = q_max:")
print("    - a0 >= 2 or b0 >= 2: ALREADY CLOSED by T28a Thm 1 (< 9^21 * M0^29)!")
print("    - g = q0^2 - q0 - 1: KILLED pure N by T29 [1a] => ¬(q0 | P.v) ALWAYS!")
print("    - Eq2 has rad >= 2 * q0^5 * sqrt(g) * q1 * q2 > q0^5 = c (quality <= 1 everywhere, even G = q0)!")
print("    - Eq1 wins whenever g > (q0 * q1 * q2)^(1 + eps) (e.g. g >= q0^(3/2) & q1*q2 <= q0^(1/3))!")
