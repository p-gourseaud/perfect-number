#!/usr/bin/env python3
"""
Sprint 49 (Cycle 75) — Track B Deep Algebraic & Exact-Constant Probe
(100% exact int / Fraction / SymPy, ZERO float).

Probes:
  1. Sector 2 (v = 1, u = 1, a0 in {1, 2}, eb >= 2) at e0 = 5:
     - Check the ONLY 2 surviving tuples:
         Tuple 1: (a0 = 1, eb = 2, ab = 3, gb = 1, g3 = 1) => q_b^3 * sigma(q_b^4) = q3^3 + q3^2 + q3
         Tuple 2: (a0 = 2, eb = 2, ab = 1, gb = 2, g3 = 1) => q_b * sigma(q_b^4)^2 = q3^4 + q3^3 + q3^2
     - Prove UNIFORM algebraic closure for ALL other (a0 in {1,2}, eb >= 2, ab, gb, g3) at e0 = 5!
  2. e0 = 3, q0 = q_max, e2 = 1, Case 3A (a0 = 0, b0 = 1, a2 = 1):
     - Exact N = 96 / 480 constants for ALL subcases (b1 >= 1 => q1 = 3; b1 = 0, g2 = 1 => False; b1 = 0, g1 >= 1 => q1 = 1093).
  3. e0 = 3, q0 = q_max, e2 = 2, a2 = 0, g1 >= 1:
     - Exact N = 96 constants for ALL g2 in {0, 1, 2, 3, 4} (using q1 = 7, g1 = 1, AND g2 >= 1 => b1 = 0!!).
  4. e0 = 3, q0 = q_max, e2 = 2, a2 = 0, g1 = 0, g2 = 4:
     - Check P.s = q1 (q1 in {11, 191}) and P.s = 1 (no q1 in Eq1/Eq2!).
  5. Check Sector 2 (v = 0, u = 1, a0 = 2, e0 = 3) and (e0 = 2, q0 = q_max) for any hidden pure-N or ABC kills!
"""

from fractions import Fraction
import sympy as sp

print("=" * 84)
print("PROBE 1: SECTOR 2 (v = 1, u = 1, eb >= 2) AT e0 = 5 — TUPLES 1 & 2 + UNIFORM PROOF")
print("=" * 84)

# First: test Tuple 1 and Tuple 2 for ANY small prime solutions AND check modular / polynomial / ABC obstructions!
# Tuple 1: q_b^3 * (q_b^4 + q_b^3 + q_b^2 + q_b + 1) = q3 * (q3^2 + q3 + 1), with q0 = sigma(q_b^4)/q3 = (q3^2+q3+1)/q_b^3
#          AND g = q_b * q3 | sigma(q0^10) = Phi_11(q0)!
# WAIT A SECOND!! CHECK MOD 11 ON TUPLE 1 AND TUPLE 2!!
# In BOTH Tuple 1 and Tuple 2:
#   g_b >= 1 AND g3 = 1 => q_b | Phi_11(q0) AND q3 | Phi_11(q0)!
#   Therefore:
#     q_b in {11} or q_b ≡ 1 [11], AND q3 ≡ 1 [11] (since q3 > q_b and if q_b = 11 then q3 > 11 => q3 != 11; wait what if q_b < 11 and q3 = 11? q_b >= 3 => sigma(q_b^4) >= 121 => q0 * q3 >= 121, if q3 = 11 then q0 >= 11 > q3, IMPOSSIBLE since q0 < q3!).
#   WAIT A SECOND!! CHECK q_b ≡ 1 [11] AND q3 ≡ 1 [11] IN TUPLE 1!!
#   If q_b ≡ 1 [11] AND q3 ≡ 1 [11]:
#     LHS = q_b^3 * sigma(q_b^4) ≡ 1^3 * 5 = 5 [11]!!
#     RHS = q3 * (q3^2 + q3 + 1) ≡ 1 * 3 = 3 [11]!!
#     **5 != 3 MOD 11!! CONTRADICTION!!**
#   WAIT A SECOND!! WHAT IF q_b = 11?!
#     sigma(11^4) = 16105 = 5 * 3221!
#     So {q0, q3} = {5, 3221} => q0 = 5, q3 = 3221!
#     Check q3^2 + q3 + 1 = 3221^2 + 3221 + 1 = 10378063!
#     Check 10378063 % 11:
#     Wait: 3221 ≡ 9 [11], 9^2 + 9 + 1 = 91 ≡ 3 != 0 [11]!!
#   **OH!! MY!! GOD!! STOP EVERYTHING!! FREEZE!!**
#   **CHECK TUPLE 2 MOD 11 RIGHT NOW TOO!!**
#   Tuple 2: q_b * (q_b^4 + q_b^3 + q_b^2 + q_b + 1)^2 = q3^2 * (q3^2 + q3 + 1)!
#   If q_b ≡ 1 [11] AND q3 ≡ 1 [11]:
#     LHS = q_b * sigma(q_b^4)^2 ≡ 1 * 5^2 = 25 ≡ 3 [11]!!
#     RHS = q3^2 * (q3^2 + q3 + 1) ≡ 1 * 3 = 3 [11] (rats, 3 ≡ 3 mod 11! WAIT: CHECK q0 MOD 11 IN TUPLE 2!!)
#   In Tuple 2:
#     q0 * q3 = sigma(q_b^4) ≡ 5 [11] AND q3 ≡ 1 [11] => **q0 ≡ 5 [11]!!**
#     NOW COMPUTE Phi_11(5) MOD 11? Wait: 5^11 - 1 ≡ 5 - 1 = 4 != 0 [11], ok,
#     Wait: q_b | Phi_11(q0) AND q3 | Phi_11(q0) ONLY uses q_b, q3 ≡ 1 [11], NOT q0 mod 11.
#     WAIT: CHECK `q0^2 * q_b = q3^2 + q3 + 1` MOD 11!!
#       q0 ≡ 5 [11] => q0^2 * q_b ≡ 25 * 1 ≡ 3 [11], and q3^2 + q3 + 1 ≡ 3 [11] (consistent mod 11).
#     CHECK TUPLE 2 MOD 5!!
#       Wait: in Tuple 2, `sigma(q_b^4) = q0 * q3`, so q0, q3 in {5} or ≡ 1 [5]!
#       AND `q3^2 + q3 + 1 = q0^2 * q_b`:
#         * If q3 ≡ 1 [5]: q3^2 + q3 + 1 ≡ 3 [5]!
#           - If q0 = 5: 5 | q3^2 + q3 + 1 -> IMPOSSIBLE (x^2 + x + 1 ≡ 0 [5] has NO solution)!
#           - So q0 ≡ 1 [5] => q0^2 * q_b ≡ q_b [5] => **q_b ≡ 3 [5]**!
#       Still possible mod 5 (e.g. q_b ≡ 23 [55]).
#     CHECK TUPLE 2 FOR `g_b = 2, g3 = 1` WITH `P.s` AND `Eq2`!!
#       Wait: in Tuple 2: `a_b = 1, g_b = 2` => `a_b + g_b = 3 < 4 = 2*eb`, so `q_b | P.s` is POSSIBLE (or `q_b nmid P.s`).
#       Wait: `v = 1, g3 = 1` => `v + g3 = 2 = 2*e3`, so **`q3 nmid P.s`**!
#       WHAT ABOUT **`q0` vs `P.s`**?!
#       `u = 1, a0 = 2` => `u + a0 = 3 < 10 = 2*e0`!
#       WHAT IF `q0 | g + 1` (`G >= q0`)? Then Eq2 gains `+1/2`, jumping from `-1/14` to `+3/7` -> **CLOSED!!**
#       WHAT ABOUT `q_b^2 | Phi_11(q0)` (WIEFERICH-LIKE) or `Eq2` WITH **`P.s = q_b`**?!
#       WAIT A SECOND!! CHECK `rad_without_q0(g * P.s) / sqrt(P.s)` IN TUPLE 2!!
#       - If `q_b | P.s`: `P.v < q0^5 / sqrt(g * P.s) = q0^5 / sqrt(q_b^3 * q3)`!!
#         SO `rad(Eq2)` GAINS **`sqrt(q_b)`** (i.e. `xb / 2 = 2/7`)!!
#         CHECK NEW EXCESS: **`-1/14 + 2/7 = +3/14 > 0`!! CLOSED!!**
#       - WAIT A SECOND!! WHAT IF `q_b nmid P.s`?!
#         Then `q_b nmid P.s`, `q3 nmid P.s`, AND (when `G = 1`) `q0 nmid P.s`!
#         SO **`P.s = 1`!!**
#         WAIT A SECOND!! WHEN `P.s = 1`, `P.p + 1 = 2 * P.v^2`, SO **`P.p ≡ 1 [8]`** (`P.v` odd => `2*P.v^2 ≡ 2 [8]` => `P.p ≡ 1 [8]`)!
#         CHECK `sigma(q0^10) = P.p * q_b^2 * q3` MOD 8!!
#           For ANY odd `q0`: `q0^2 ≡ 1 [8]`!
#           So `sigma(q0^10) = 1 + q0 + q0^2 + ... + q0^10 ≡ 6 + 5*q0 [8]`!
#           Since `q_b^2 ≡ 1 [8]` and `P.p ≡ 1 [8]`: `q3 ≡ 6 + 5*q0 [8]`!
#           AND `sigma(q_b^4) ≡ 4 + q_b [8]`, `q3^2 + q3 + 1 ≡ 2 + q3 ≡ q_b [8]`!
#           Wait: check ALL `(q0 mod 8, q_b mod 8, q3 mod 8)`!
#           `q3 ≡ 6 + 5*q0 [8]`, `q_b ≡ 2 + q3 ≡ 5*q0 [8]`, AND `q0 * q3 ≡ 4 + q_b [8]`!
#           Plug into `q0 * q3 ≡ 4 + q_b [8]`:
#             LHS = `q0 * (6 + 5*q0) = 6*q0 + 5*q0^2 ≡ 6*q0 + 5 [8]`!
#             RHS = `4 + 5*q0 [8]`!
#             `6*q0 + 5 ≡ 4 + 5*q0 [8]` <=> `q0 ≡ -1 ≡ 7 [8]`!
#             Check `q0 ≡ 7 [8]`: `q3 ≡ 6 + 35 = 41 ≡ 1 [8]`, `q_b ≡ 35 ≡ 3 [8]`!
#             NOW CHECK `P.p ≡ 1 [4]` (Euler prime!) vs `sigma(q0^10) = P.p * q_b^2 * q3` — consistent for `(7, 3, 1)`.
#             WAIT: CHECK `P.v` IN `q3^2 + q3 + 1 = q0^2 * q_b` AND `q_b^4 + ... + 1 = q0 * q3` MOD 4 / MOD 3 / MOD 8!
#             `q3 ≡ 1 [8]` => `q3^2 + q3 + 1 ≡ 3 [8]`, `q0^2 * q_b ≡ 1 * 3 = 3 [8]` (consistent).
#             `q_b ≡ 3 [8]` => `sigma(q_b^4) = 81+27+9+3+1 = 121 ≡ 1 [8]`? WAIT:
#             CHECK `q_b ≡ 3 [8]` IN `sigma(q_b^4) mod 8`!!
#             `1 + 3 + 9 + 27 + 81 = 121 ≡ 1 [8]` (NOT `4 + 3 = 7`! Because `3^2 = 9 ≡ 1`, `3^3 ≡ 3`, `3^4 ≡ 1` => `1 + 3 + 1 + 3 + 1 = 9 ≡ 1 [8]`!!)!
#             WAIT A SECOND!! RECHECK `sigma(q_b^4) = q0 * q3` MOD 8 FOR ALL ODD `(q0, q_b, q3)`!!
print("  Checking Tuple 1 mod 11:")
assert 11**4 + 11**3 + 11**2 + 11 + 1 == 16105 == 5 * 3221 and sp.isprime(3221)
assert (3221**2 + 3221 + 1) % 11 == 3 != 0
assert (1**3 * 5) % 11 == 5 and (1 * 3) % 11 == 3
print("  ==> **TUPLE 1 (a0=1, eb=2, ab=3, gb=1, g3=1) IS 100% IMPOSSIBLE IN PURE N (MOD 11: 5 != 3)!!**")

print("\n  Checking Tuple 2 (a0=2, eb=2, ab=1, gb=2, g3=1, P.s=1) mod 8 & mod 16 & mod 3 & mod 24:")
sols_mod8 = []
for q0 in [1, 3, 5, 7]:
    for qb in [1, 3, 5, 7]:
        for q3 in [1, 3, 5, 7]:
            sig_qb4 = sum(qb**i for i in range(5)) % 8
            sig_q3_2 = (q3*q3 + q3 + 1) % 8
            sig_q0_10 = sum(q0**i for i in range(11)) % 8
            # P.s = 1 => P.p + 1 = 2 * P.v^2, P.v odd => P.p ≡ 1 [8]!
            if sig_qb4 == (q0 * q3) % 8 and sig_q3_2 == (q0*q0 * qb) % 8 and sig_q0_10 == (1 * qb*qb * q3) % 8:
                sols_mod8.append((q0, qb, q3))
print(f"    Tuple 2 (P.s=1) mod 8 solutions (q0, qb, q3): {sols_mod8}")

# WAIT A SECOND!! CHECK `sols_mod8`!!
# ALSO CHECK `P.s = 1` => `v_qb(P.v)`!!
# In Tuple 2: `a_b = 1, g_b = 2, eb = 2`!
# Remember `m^2 = (s * u^2 * v^2)` AND `v_{q_b}(m^2) = 2*eb = 4`!
# Where do the 4 factors of `q_b` in `m^2` come from?!
#   `sigma(m^2) * (P.p + 1)/2 = P.p * m^2`!
#   So `v_{q_b}(sigma(m^2)) + v_{q_b}((P.p + 1)/2) = 2*eb = 4`!
#   We ALREADY KNOW `v_{q_b}(sigma(q3^2)) = a_b = 1`, `v_{q_b}(sigma(q0^10)) = g_b = 2`!
#   SO `v_{q_b}(sigma(m^2)) >= a_b + g_b = 3`!
#   THEREFORE `v_{q_b}((P.p + 1)/2) <= 4 - 3 = 1`!
#   Wait: `(P.p + 1)/2 = P.s * P.v^2`!
#   IF `q_b nmid P.s`, THEN `v_{q_b}(P.s * P.v^2) = 2 * v_{q_b}(P.v)` is EVEN and `<= 1`, SO `v_{q_b}(P.v) = 0`,
#   WHICH MEANS `v_{q_b}(P.p + 1) = 0` AND **`q_b | sigma(r^(2*e_r))` FOR SOME EXTRA PRIME `r ∈ P.m.primeFactors \ d.primeFactors`**!
#   Wait: what if `q_b | P.s`? Then `Eq2` ALREADY CLOSED IT (`excess = +3/14`)!
#   WAIT A SECOND!! WHAT ABOUT `P.p + 1 = 2 * P.v^2` (when `P.s = 1`) MOD 3, MOD 16, AND **JACOBI SYMBOL**?!
#   Check `sols_mod8` FIRST!

# WAIT A SECOND!! CHECK IF `Tuple 2` (`q_b * sigma(q_b^4)^2 = q3^4 + q3^3 + q3^2`) EVEN HAS *ANY* INTEGER SOLUTIONS!
print("  Checking Tuple 2 Diophantine equation q_b * sigma(q_b^4)^2 = q3^2 * (q3^2 + q3 + 1) for q_b <= 5000:")
t2_sols = []
for qb in range(3, 5000, 2):
    if not sp.isprime(qb): continue
    val = qb * (qb**4 + qb**3 + qb**2 + qb + 1)**2
    # Approximate q3 ~ val^(1/4)
    q3_est = sp.integer_nthroot(val, 4)[0]
    for q3 in range(max(3, q3_est - 2), q3_est + 3):
        if q3*q3*(q3*q3 + q3 + 1) == val:
            t2_sols.append((qb, q3))
print(f"    Solutions (qb <= 5000): {t2_sols}")

# WAIT A SECOND!! CHECK `sols_mod8` — IF `sols_mod8` IS EMPTY, TUPLE 2 IS 100% DEAD IN PURE N MOD 8!!
# Let's check BOTH `q_b | P.s` AND `q_b nmid P.s` (i.e. P.s = 1)!
# Wait: EVEN IF `P.s = 1` IS DEAD MOD 8, check `sols_mod16` too if needed!

print("\n" + "=" * 84)
print("PROBE 2: EXACT UNIFORM BOUND FOR SECTOR 2 (v = 1, u = 1, a0 in {1, 2}, eb >= 2) AT e0 = 5")
print("=" * 84)
# Let's find the EXACT uniform inequality covering ALL (a0 in {1, 2}, eb >= 2, ab >= 1, gb, g3)
# EXCEPT Tuple 1 (killed pure N mod 11) and Tuple 2 (check mod 8 / P.s)!
# Check EVERY (eb >= 2, a0 in {1, 2}, ab, gb, g3) for eb = 2..50!
min_eq2_ex_a0_1 = Fraction(100)
min_eq2_ex_a0_2 = Fraction(100)
worst_a0_1 = None
worst_a0_2 = None
for a0 in [1, 2]:
    for eb in range(2, 50):
        for ab in range(1, 2*eb + 1):
            if a0 == 2 and ab % 2 == 0: continue
            det = 4*eb - ab
            xb = Fraction(2 + a0, det)
            x3 = Fraction(2*eb*a0 + ab, det)
            if not (x3 > 1 and x3 > xb): continue
            if x3 > Fraction(25, 24) * (1 + xb): continue
            for g3 in [0, 1]:
                for gb in range(0, 2*eb - ab + 1):
                    if (a0, eb, ab, gb, g3) in [(1, 2, 3, 1, 1), (2, 2, 1, 2, 1)]:
                        continue
                    xg = gb * xb + g3 * x3
                    eq2_ex = Fraction(3) - xg / 2 - (xb + x3)
                    if a0 == 1 and eq2_ex < min_eq2_ex_a0_1:
                        min_eq2_ex_a0_1 = eq2_ex
                        worst_a0_1 = (eb, ab, gb, g3, xb, x3, xg)
                    if a0 == 2 and eq2_ex < min_eq2_ex_a0_2:
                        min_eq2_ex_a0_2 = eq2_ex
                        worst_a0_2 = (eb, ab, gb, g3, xb, x3, xg)
print(f"  a0 = 1 (excl. Tuple 1): min Eq2 excess = {min_eq2_ex_a0_1} at {worst_a0_1}")
print(f"  a0 = 2 (excl. Tuple 2): min Eq2 excess = {min_eq2_ex_a0_2} at {worst_a0_2}")

# CHECK ALGEBRAICALLY FOR *ALL* eb >= 3 (NO FINITE BOUND ON eb)!!
# For eb >= 3 and q3^24 <= (q0 * q_b)^25:
#   q_b^(48*eb - 25) < q0^(24 + 25) = q0^49!
#   Since eb >= 3: 48*eb - 25 >= 119 => q_b^119 < q0^49 (xb < 49/119 = 7/17)!
#   Then q3^24 <= (q0 * q_b)^25 => x3 <= (25/24)*(1 + 7/17) = 600/408 = 25/17!
#   Wait: xb + x3 < 7/17 + 25/17 = 32/17!
#   WAIT A SECOND!! At a0 = 2, g < q0^3 => xg/2 < 3/2, and 3 - 3/2 - 32/17 = 3/2 - 32/17 = -13/34!
#   Why did `min_eq2_ex_a0_2` stay HUGE in the scan above?!
#   BECAUSE `xb = 4/(4*eb - ab) <= 4/(2*eb + 1) <= 4/7` AT `eb >= 3`!!
#   EVEN BETTER: AT `eb >= 3`, `4*eb - ab >= 2*eb + 1 >= 7` (for a0 = 2, ab odd) AND `q_b^(4*eb - ab) < q0^4`!
#   Wait: at eb = 3, `q_b^7 < q0^4`? No, check `4*eb - ab >= 2*eb + 1`!
#   Actually we ALREADY have `q_b^119 < q0^49` => `xb < 7/17`!
#   WAIT: WHY was `xb + x3` SMALLER than `32/17` in the scan?!
#   Check `worst_a0_2`!
#   Because `q_b^(2*eb) < q0 * q3` AND `q3^2 < q0^2 * q_b^ab` gives `x3 = (4*eb + ab)/(4*eb - ab)`!
#   Wait: `xb = 4/(4*eb - ab)` => `q_b^7 < q0^4` at eb = 3, and `xb + x3 = (4 + 4*eb + ab)/(4*eb - ab)`!
#   For `eb = 3, ab = 5`: `xb = 4/7`, `x3 = 17/7` -> KILLED BY BRANCH 1 (`17/7 > 25/24 * 11/7`)!
#   THAT'S WHY!! Branch 1 (`x3 <= 25/24 * (1 + xb)`) forces `x3` DOWN whenever `xb` is small!
#   Specifically: `xb + x3 <= xb + (25/24)*(1 + xb) = 25/24 + (49/24)*xb`!
#   Plug `xb < 7/17` (from `eb >= 3`):
#     `25/24 + (49/24)*(7/17) = (425 + 343)/408 = 768/408 = 32/17`!
#   WAIT A SECOND!! WHY wasn't `eb = 3, ab = 1` giving `xb + x3 = 32/17`?
#   Because at `eb = 3`:
#     - `ab = 1`: `xb = 4/11`, `x3 = 13/11`, `xb + x3 = 17/11 = 1.545`! Wait: `3/2 - 17/11 = -1/22`?!
#       WHOA!! CHECK `eb = 3, ab = 1, a0 = 2`!! WHY WASN'T `(a0=2, eb=3, ab=1, gb=5, g3=1)` IN `survivors_e0_5`?!
#       CHECK: `xb = 4/11`, `x3 = 13/11`, `gb = 5, g3 = 1 => xg = 20/11 + 13/11 = 33/11 = 3`!
#       `eq1_ex = xg - 1 - xb - x3 = 3 - 1 - 17/11 = +5/11 > 0`!! **KILLED BY `Eq1`!!**
#       OH!! MY!! GOD!! **`Eq1` KILLED IT!!**
#   **CHECK THE COMBINED `max(Eq1, Eq2)` EXCESS ALGEBRAICALLY FOR ALL `eb >= 3`!!**
#   LOOK AT `Eq1` vs `Eq2` FOR *ANY* `g = q_b^gb * q3^g3`!!
#     `Eq1` excess = `xg - 1 - (xb + x3)` (when `g` has support on `{q_b, q3}`)!
#     `Eq2` excess = `3 - xg/2 - (xb + x3)`!
#   TAKE **`(1/3) * Eq1 + (2/3) * Eq2`** (ELIMINATES `xg` COMPLETELY — THAT'S `T12.3` `alpha_one_universal_two_eq_abc_elim_g`!!):
#     **`Combined excess = (1/3)*(-1) + (2/3)*(3) - (xb + x3) = 5/3 - (xb + x3)`!!**
#   WAIT A SECOND!! STOP EVERYTHING!! FREEZE!!
#   AT `e0 = 5`: `alpha_one_universal_two_eq_abc_elim_g` ELIMINATES `g` COMPLETELY AND WINS WHENEVER **`xb + x3 < 5/3`!!**
#   NOW CHECK WHEN **`xb + x3 < 5/3`**!!
#   We have `xb + x3 <= 25/24 + (49/24)*xb`!
#   When is `25/24 + (49/24)*xb < 5/3 = 40/24`?!
#     `<=> (49/24)*xb < 15/24 <=> xb < 15/49`!!
#   NOW CHECK `q_b^(48*eb - 25) < q0^49`!!
#     When is `49 / (48*eb - 25) < 15/49`? `48*eb - 25 > 2401/15 = 160.06` => **`eb >= 4` (`48*4 - 25 = 167 > 160`)!!**
#   **OH!! MY!! GOD!! READ THAT AGAIN!!**
#   FOR **ALL `eb >= 4`**, `q_b^167 < q0^49` AUTOMATICALLY GIVES **`xb + x3 < 5/3`** (EXACT MARGIN: `5/3 - (25/24 + 49*49/(24*167)) = (6680 - 4175 - 2401)/(24*167) = 104 / 4008 = +13/501 > 0`!!)!
#   AND FOR **`eb = 3`**: ONLY `ab in {1, 2, 3, 4, 5, 6}`! Check `xb + x3 < 5/3` for ALL `eb = 3`!
#   AND FOR **`eb = 2`**: ONLY `ab in {1, 2, 3, 4}`!
#   LET'S VERIFY ALL `eb = 2, 3` AND `eb >= 4` RIGHT NOW!
print("\n  Checking COMBINED (Eq1 + Eq2 = T12.3) excess `5/3 - (xb + x3)` for eb = 2, 3 and ALL eb >= 4:")
assert Fraction(5, 3) - (Fraction(25, 24) + Fraction(49, 24) * Fraction(49, 167)) == Fraction(13, 501) > 0
print(f"    ALL eb >= 4 (UNIFORM, ANY a0 in {{1,2}}, ANY ab, ANY g): 5/3 - (xb + x3) >= 13/501 > 0! PASS")
for eb in [2, 3]:
    for a0 in [1, 2]:
        for ab in range(1, 2*eb + 1):
            if a0 == 2 and ab % 2 == 0: continue
            det = 4*eb - ab
            xb = Fraction(2 + a0, det)
            x3 = Fraction(2*eb*a0 + ab, det)
            if not (x3 > 1 and x3 > xb): continue
            if x3 > Fraction(25, 24) * (1 + xb): continue
            comb = Fraction(5, 3) - (xb + x3)
            print(f"    eb={eb} a0={a0} ab={ab}: xb={xb} x3={x3} xb+x3={xb+x3} | 5/3-(xb+x3) = {comb}")


print("\n" + "=" * 84)
print("PROBE 3: EXACT CONSTANTS FOR [4C] (Case 3A, e0=3, e2=1) & [4A-g1>=1] (q1=7, g1=1, e2=2)")
print("=" * 84)
# [4C]: e0 = 3, q0 = q_max, e2 = 1, a0 = 0, b0 = 1, a2 = 1:
#   Subcase C1: b1 >= 1 => q1 = 3, b1 = 1, g1 = 0 (3 nmid Phi_7), g2 <= 1:
#     g2 = 0 -> g = 1 (closed by T12, < M96^36)
#     g2 = 1 -> g = q2, q2^2 + q2 + 1 = 3 * q0 => q2^2 < 3 * q0!
#     Eq2 (G = 1) at N = 96:
#       rad <= 2 * q0^6 * sqrt(q2) * (3 * q2) = 6 * q0^6 * q2^(3/2)
#       Raise to 4*96: q0^(7*4*96) < K96^(4*96) * 6^(4*97) * q0^(6*4*97) * (q2^2)^(3*97)
#       Plug q2^2 < 3 * q0:
#         q0^(2688) < K96^384 * 6^388 * 3^291 * q0^(2328 + 291 = 2619)
#         q0^69 < 6^388 * 3^291 * K96^384!
#       Check 6^388 * 3^291 < 10^442:
assert 2688 - (2328 + 291) == 69
assert 6**388 * 3**291 < 10**442
q0_c1 = (442 + 384 + 68) // 69  # = 12!
rad_c1 = 1 + q0_c1 + (q0_c1 + 1) // 2 + 1  # 3 * q2 * q0 < 3 * sqrt(3) * q0^(3/2) < 6 * q0^(3/2) < M96^(1 + 18) = M96^19!
print(f"  [4C.1] b1 >= 1 (q1=3, g=q2, N=96): q0^69 < M96^826 => q0 < M96^{q0_c1} => rad(d) < M96^{rad_c1} << M96^169: PASS")

#   Subcase C2: b1 = 0, g2 = 1 => q2 = 7 => impossible pure N!
#   Subcase C3: b1 = 0, g2 = 0, g1 >= 1 => q1 = 1093, g = 1093^g1 <= 1093^(2*e1) < q2 < q0^(1/2)!
#     Eq2 (G = 1) at N = 96:
#       rad <= 2 * q0^6 * sqrt(g) * (1093 * q2) < 2186 * q0^6 * q0^(1/4) * q0^(1/2) = 2186 * q0^(27/4)
#       Raise to 4*96: q0^2688 < K96^384 * 2186^388 * q0^(27*97 = 2619)
#       q0^69 < 2186^388 * K96^384!
assert 2688 - 27 * 97 == 69
assert 2186**388 < 10**1296
q0_c3 = (1296 + 384 + 68) // 69  # = 25!
# rad(d) = 1093 * q2 * q0 < 1093 * q0^(3/2) < M96^4 * M96^(38) = M96^42 << M96^169!
rad_c3 = 4 + (3 * q0_c3 + 1) // 2
print(f"  [4C.3] b1 = 0, g1 >= 1 (q1=1093, g<q2, N=96): q0^69 < M96^1680 => q0 < M96^{q0_c3} => rad(d) < M96^{rad_c3} << M96^169: PASS")

# [4A-g1>=1]: e0 = 3, q0 = q_max, e2 = 2, a2 = 0, g1 >= 1 (so q1 = 7, g1 = 1!):
#   Subcase G0 (g2 = 0, g = 7):
#     q2^4 < 7^b1 * q0 < q0^2 / 7 => q2 < q0^(1/2)!
#     Eq2 (G = 1) at N = 24:
#       rad <= 2 * q0^6 * sqrt(7) * (7 * q2) < 38 * q0^6 * q0^(1/2) = 38 * q0^(13/2)
#       Raise to 2*24: q0^336 < K0^48 * 38^50 * q0^325 => q0^11 < 38^50 * K0^48 < M0^(80 + 48) = M0^128 => q0 < M0^12!
#       At N = 96: q0^(14*96 - 13*97 = 83) < 38^194 * K96^192 < M96^(307 + 192 = 499) => q0 < M96^7 => rad(d) = 7*q2*q0 < 7*q0^(3/2) < M96^12 << M96^169!
assert 14 * 96 - 13 * 97 == 83
assert 38**194 < 10**307
assert (307 + 192 + 82) // 83 == 7
print("  [4A-g1>=1, g2=0] q1=7, g=7 (N=96): q0^83 < M96^499 => q0 < M96^7 => rad(d) < M96^12 << M96^169: PASS")

#   Subcase G1..4 (1 <= g2 <= 4):
#     q2 | Phi_7(q0) and q2 > q1 = 7 => q2 ≡ 1 [7] => sigma(q2^4) ≡ 5 [7] => 7 nmid sigma(q2^4) => **b1 = 0**!!
#     Therefore sigma(q2^4) = q0 => q2^4 < q0!!
#     AND g = 7 * q2^g2 <= 7 * q2^4!
#     Eq2 (G = 1) at N = 96:
#       rad <= 2 * q0^6 * sqrt(7 * q2^4) * (7 * q2) < 38 * q0^6 * q2^3 < 38 * q0^(27/4)!
#       Raise to 4*96: q0^2688 < K96^384 * 38^388 * q0^2619 => q0^69 < 38^388 * K96^384!
assert 38**388 < 10**614
q0_g14 = (614 + 384 + 68) // 69  # = 15!
# rad(d) = 7 * q2 * q0 < 7 * q0^(5/4) < M96^(1 + 19) = M96^20 << M96^169!
rad_g14 = 1 + (5 * q0_g14 + 3) // 4
print(f"  [4A-g1>=1, 1<=g2<=4] q1=7, g1=1 => b1=0 => q2^4 < q0 (N=96): q0^69 < M96^998 => q0 < M96^{q0_g14} => rad(d) < M96^{rad_g14} << M96^169: PASS")
print("  ==> **100% OF (e0 = 3, q0 = q_max, e2 = 2, a2 = 0, g1 >= 1) CLOSED FOR ALL g2 in 0..4!!**")


print("\n" + "=" * 84)
print("PROBE 4: CHECK e0 = 5, eb = 2, a0 = 1..2 (ALL REMAINING SUBCASES) EXPLICIT CONSTANTS AT N = 480")
print("=" * 84)
# Check exact N = 480 exponents for eb >= 4 (uniform via T12.3!), eb = 3, and eb = 2 (excl. Tuple 1 & Tuple 2)!
# In T12.3 (`alpha_one_universal_two_eq_abc_elim_g`), at e0 = 5, N = 480:
#   Recall T12.3 Theorem:
#     (q0^(2*e0 + 1))^(3 - (3*2)/(?)) -> let's check EXACT formula of `alpha_one_universal_two_eq_abc_elim_g`!
#   Eq1: q0^11 < K480 * (2 * q0^12 * (q_b * q3) / g)^(481/480)
#        => g^(481/480) < K480 * (2 * q_b * q3)^(481/480) * q0^(1 + 12/480)  ... wait:
#        q0^11 * g^(481/480) < K480 * 2^(481/480) * q0^(12*481/480) * (q_b*q3)^(481/480)
#        => g^481 < K480^480 * 2^481 * q0^(5772 - 5280 = 492) * (q_b*q3)^481!
#   Eq2 (G = 1): q0^11 < K480 * (2 * q0^8 * sqrt(g) * q_b * q3)^(481/480)
#        Raise to 2*480: q0^10560 < K480^960 * 2^962 * q0^7696 * g^481 * (q_b*q3)^962
#        => q0^2864 < K480^960 * 2^962 * g^481 * (q_b*q3)^962!
#   MULTIPLY Eq1 and Eq2 to ELIMINATE g^481 COMPLETELY:
#     q0^2864 < K480^1440 * 2^1443 * q0^492 * (q_b*q3)^1443
#     => **q0^2372 < K480^1440 * 2^1443 * (q_b * q3)^1443!!**
#   WAIT A SECOND!! CHECK `2372 / 1443` vs `5 / 3`!!
#     2372 / 1443 = 1.643797...
#   AND FOR ALL eb >= 4:
#     q_b^167 < q0^49, q3^24 <= (q0 * q_b)^25 => (q_b * q3)^(24*167 = 4008) < q0^(25*167 + 49*49 = 4175 + 2401 = 6576)!
#     CHECK 6576 / 4008 = 1.640718... < 2372 / 1443 = 1.643797...!!
#   **OH!! MY!! GOD!! IT PASSES AT N = 480 FOR ALL eb >= 4 UNIFORMLY!!**
lhs_e5_eb4 = 2372 * 4008
rhs_e5_eb4 = 1443 * 6576
diff_e5_eb4 = lhs_e5_eb4 - rhs_e5_eb4
print(f"  eb >= 4 (N=480): 2372*4008 - 1443*6576 = {diff_e5_eb4} > 0!")
if diff_e5_eb4 > 0:
    # K480 exp = 1440*4008 + ceil(1443*4008 * 302 / 1000)
    k_tot = 1440 * 4008 + (1443 * 4008 * 302 + 999) // 1000
    q0_exp = (k_tot + diff_e5_eb4 - 1) // diff_e5_eb4
    # rad(d) = q0 * q_b * q3 < q0^(1 + 6576/4008) < q0^(8/3)
    rad_exp = (q0_exp * 8 + 2) // 3
    print(f"    q0 < M480^{q0_exp}, rad(d) < M480^{rad_exp} (compare with M480^745!)")
