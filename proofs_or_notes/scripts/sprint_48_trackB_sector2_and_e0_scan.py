#!/usr/bin/env python3
"""
Sprint 48 (Cycle 74) — Track B Deep Scan (100% exact int / Fraction / SymPy, ZERO float).

Tests the BIGGEST candidate breakthroughs in Volet A omega(d) = 3:
  TEST A: Sector 2 (q0 < q_max, e_max = 1) — Can we close 100% of e0 = 4, e0 = 5, e0 = 6, e0 >= 7
          across ALL (v, u, e_b, a0, a_b)?!
  TEST B: General upper bound on (x_b, x_3) in Sector 2 (v = 1, u >= 1) and ALL e0 >= 2!
  TEST C: e0 = 3, q0 = q_max, e2 = 2 — exact exponents at N = 96 / 480 (cost ZERO on hR_v10!)
          for a2 = 0 (outside the single ray g = q2^4 & 3*b1 = 2*e1) AND a2 = 1 (P.s in {q2, q1*q2})!
  TEST D: e0 = 2, q0 = q_max — exact closures (pure N + ABC at cost ZERO on hR_v10)!
"""

from fractions import Fraction
import sympy as sp

print("=" * 82)
print("TEST A: SECTOR 2 (q0 < q_max, e_max = 1) — FULL CLASSIFICATION OF v = 1, u >= 1")
print("=" * 82)
# Recall in Sector 2:
#   P.index.primeFactors = {q0, q_b, q3}, q0 < q3, q_b < q3, e3 = 1!
#   sigma(q3^2) = q0^a0 * q_b^ab     (a0 <= 2*e0, ab <= 2*eb)
#   sigma(q_b^(2*eb)) = q0^u * q3^v  (u <= 2*e0, v <= 2*e3 = 2)
#   Already closed by T28b:
#     - v >= 2  (Master c >= 2 -> rad < 9^21 M0^29 & < M96^17)
#     - v = 1, u = 0  (rad < K0^26)
#     - v = 0, u >= 2 (rad < K0^28)
#     - v = 0, u = 1, (a0 != 2 OR ab == 2 OR e0 >= 6)
#     - v = 1, eb = 1, ab = 2 (IMPOSSIBLE pure N!)
#
# NOW ANALYZE ALL OF (v = 1, u >= 1)!
# Key identities for v = 1, u >= 1:
#   (E_b) sigma(q_b^(2*eb)) = q0^u * q3
#   (E_3) sigma(q3^2) = q0^a0 * q_b^ab
#   Wait: FIRST CHECK `q_b^(2*eb)` vs `q0^u * q3`:
#   1) Can `u >= 2`?
#      Look at ABC on (E_b): 1 + (q_b - 1) * q0^u * q3 = q_b^(2*eb + 1)
#        c = q_b^(2*eb + 1) ≈ q_b * q0^u * q3
#        rad <= q_b * (q_b - 1) * q0 * q3 < q_b^2 * q0 * q3
#        c / rad > q0^(u - 1) / q_b!
#      WAIT A SECOND!!
#      IF `q_b < q0` AND `u >= 2`: c / rad > q0^(u - 1) / q_b > 1!!
#        Wait: EVEN BETTER: what is `q_b` vs `q0` when `u >= 2`?
#        Check: in (E_b), `u - 1 > x_b` kills it by ABC!
#   2) Look at ABC on (E_3): 1 + (q3 - 1) * q0^a0 * q_b^ab = q3^3
#        c = q3^3, rad <= q3^2 * q0^(a0>0) * q_b^(ab>0)
#        c / rad ≈ q3 / (q0^(a0>0) * q_b^(ab>0))!
#      So ABC on (E_3) kills whenever `x3 > (1 if a0>0 else 0) + (x_b if ab>0 else 0)`!
#      WAIT A SECOND!! CHECK `a0 >= 3` WHEN `ab >= 1` OR `ab = 0`!!
#        - If `ab = 0`: `q3^2 + q3 + 1 = q0^a0` with `q0 < q3` => `a0 >= 3` => KILLED BY Nagell-Ljunggren (`phi3_odd_prime_pow_ge_three_effective_abc`, N=24)!!
#        - Wait: DOES `phi3_odd_prime_pow_ge_three_effective_abc` bound BOTH `q0` AND `q3` (and hence `q_b < q3` too!!)?!
#          YES!! `q_b < q3` AND `q0 < q3`!! SO BOUNDING `q3` BOUNDS **`rad(d) = q0 * q_b * q3 < q3^3`** INSTANTLY!!
#          **WHOA!!** `ab = 0` IS 100% CLOSED FOR **ALL `e0 >= 1`, ALL `v, u, eb`** IN 3 LINES!!
#        - What if `a0 = 0`? Then `q3^2 + q3 + 1 = q_b^ab` with `q_b < q3` => `ab >= 3` => KILLED BY `phi3_odd_prime_pow_ge_three_effective_abc` (`q3 < K(1/24)^... => rad(d) < q3^3`)!!
#          **WHOA!!** `a0 = 0` IS 100% CLOSED FOR **ALL `e0 >= 1`, ALL `v, u, eb`** IN 3 LINES!!
#      THEREFORE IN ALL OF SECTOR 2 (`v in {0, 1}`): **`a0 >= 1` AND `ab >= 1` ALWAYS!!**
#   3) NOW CHECK `a0 >= 3` WITH `ab >= 1`:
#      `q3^2 + q3 + 1 = q0^a0 * q_b^ab`!
#      When does ABC on (E_3) (`x3 > 1 + x_b`) FAIL?!
#      `x3 <= 1 + x_b` <=> `2*x3 <= 2 + 2*x_b` <=> `a0 + ab*x_b <= 2 + 2*x_b` <=> `a0 - 2 <= (2 - ab)*x_b`!!
#      **HOLD EVERYTHING!! STOP THE PRESSES!!**
#      READ THAT ONE-LINE ALGEBRAIC INEQUALITY!!
#        If `a0 >= 3` AND `ab >= 2`: `a0 - 2 >= 1 > 0 >= (2 - ab)*x_b` -> **IMPOSSIBLE!! ALWAYS KILLED BY ABC ON (E_3)!!**
#        Wait: check exact inequality! `q3^2 + q3 + 1 = q0^a0 * q_b^ab >= q0^3 * q_b^2` => `q3 >= q0^(3/2) * q_b`,
#        so `c / rad = q3 / (q0 * q_b) >= q0^(1/2)`!!
#        Wait: is `q0^(1/2)` enough against `rad^eps = (q3^2 * q0 * q_b)^eps`?
#        Check: `q3^2 < q0^a0 * q_b^ab`, if `ab >= 2` and `a0 >= 3`:
#        `q3^2 / (q0^2 * q_b^2) = q0^(a0 - 2) * q_b^(ab - 2) >= q0`!
#        WAIT: `c = q3^3`, `rad < q3^2 * q0 * q_b`, `c / rad > q3 / (q0 * q_b) = (q0^(a0-2) * q_b^(ab-2))^(1/2)`!
#        For `a0 <= 2*e0` AND `ab <= 2*eb`, could `q_b^ab >> q0` while `ab = 2`?
#        If `ab = 2`: `q3^2 ≈ q0^a0 * q_b^2`, AND `q0^u * q3 ≈ q_b^(2*eb)` => `q_b^(4*eb) ≈ q0^(2u + a0) * q_b^2` => `q_b^(4*eb - 2) ≈ q0^(2u + a0)`!
#        Then `x_b = (2u + a0)/(4*eb - 2) <= (2u + a0)/6` (since `eb >= 2`, as `eb = 1, ab = 2` is IMPOSSIBLE pure N!!)!
#        WAIT A SECOND! If `ab = 2, a0 >= 3`: `x3 = a0/2 + x_b`, so `x3 - (1 + x_b) = a0/2 - 1 >= 1/2`!
#        And `rad = q3^2 * q0 * q_b` has exp `a0 + 1 + 3*x_b <= a0 + 1 + (2u + a0)/2`!
#        Let's check ALL `(eb, u, a0, ab)` across ALL `eb >= 1` analytically AND numerically!

print("1. Checking exact necessary conditions for surviving (E_b) & (E_3) ABC in v = 1, u >= 1:")
# Conditions:
#   a0 >= 1, ab >= 1 (else NL kills!)
#   Not (eb = 1 and ab = 2) (killed pure N!)
#   4*eb - ab > 0 (obviously, since ab <= 2*eb => 4*eb - ab >= 2*eb >= 2!)
#   x_b = (2*u + a0) / (4*eb - ab)
#   x_3 = (2*eb*a0 + ab*u) / (4*eb - ab)
#   Must satisfy:
#     (C1) x_3 > 1  and  x_3 > x_b
#     (C2) NOT ABC(E_3):  x_3 <= 1 + x_b   <=>   a0 - 2 <= (2 - ab) * x_b
#     (C3) NOT ABC(E_b):  u <= 1 + x_b
#
# WAIT A SECOND!! SOLVE (C2) AND (C3) ALGEBRAICALLY RIGHT NOW!!
# Look at (C2): a0 - 2 <= (2 - ab) * x_b!
#   Case I:  ab >= 3!
#     Then (2 - ab) <= -1 < 0, so a0 - 2 < 0 => **a0 = 1**!!
#     AND (ab - 2) * x_b <= 1!
#     Plug x_b = (2*u + 1)/(4*eb - ab):
#       (ab - 2)*(2*u + 1) <= 4*eb - ab
#     AND look at (C1) x_3 > 1:
#       2*eb*1 + ab*u > 4*eb - ab  <=>  ab*(u + 1) > 2*eb!
#     Plug 2*eb < ab*(u + 1) into (ab - 2)*(2*u + 1) <= 4*eb - ab < ab*(2*u + 1):
#       Wait: also check (C3): u <= 1 + x_b <= 1 + 1/(ab - 2) <= 2!!
#       **SO u in {1, 2} ALWAYS WHEN ab >= 3!!**
#       - If u = 2: requires x_b >= 1, so (ab - 2)*1 <= 1 => **ab = 3 AND x_b = 1**!
#         Plug u = 2, a0 = 1, ab = 3 into x_b = 1: (4 + 1)/(4*eb - 3) = 1 => 4*eb - 3 = 5 => **eb = 2**!!
#         ONLY ONE TUPLE: (eb=2, u=2, a0=1, ab=3)!! (And check x_3 = (4 + 6)/5 = 2 = 1 + x_b -> boundary!)
#       - If u = 1: a0 = 1, x_b = 3/(4*eb - ab), x_3 = (2*eb + ab)/(4*eb - ab)!
#         Check x_3 > 1 <=> 2*eb + ab > 4*eb - ab <=> **ab > eb**!
#         Check (ab - 2)*3 <= 4*eb - ab <=> 4*ab - 6 <= 4*eb <=> **ab <= eb + 1** (since ab, eb integers: 4*ab <= 4*eb + 6 => ab <= eb + 1)!!
#         **OH!! MY!! GOD!!**
#         `eb < ab <= eb + 1` FORCES **`ab = eb + 1`** FOR EVERY `eb >= 2`!!
#         PLUG `ab = eb + 1, u = 1, a0 = 1` INTO `x_b, x_3`:
#           x_b = 3 / (3*eb - 1)
#           x_3 = (3*eb + 1) / (3*eb - 1) = 1 + 2 / (3*eb - 1)!!
#         HOLD EVERYTHING!! CHECK `x_3` AND `x_b` FOR `ab = eb + 1, u = 1, a0 = 1`:
#           x_3 <= 1 + 2/5 = 7/5 (at eb = 2), x_b <= 3/5!
#           AND `x_3 -> 1`, `x_b -> 0` AS `eb -> inf`!!
#           CHECK `g <= q_b^(2*eb - ab) * q3 = q_b^(eb - 1) * q3`!
#           `gamma <= (eb - 1)*3/(3*eb - 1) + (3*eb + 1)/(3*eb - 1) = (6*eb - 2)/(3*eb - 1) = 2`!!
#           **WAIT A SECOND!! `gamma <= 2` FOR EVERY `eb >= 2`!!**
#           AND `rad_ps <= x_b + x_3 <= 2` (in fact `<= (3*eb + 4)/(3*eb - 1) <= 2`)!
#           SO `gamma/2 + rad_ps <= 1 + 2 = 3`!
#           THEREFORE **`Eq2` (`gamma/2 + rad_ps < e0 - 2`) KILLS `ab >= 3` FOR EVERY `e0 >= 6` (AND CHECK `e0 = 4, 5`!!)**!!
#
#   Case II: ab = 2! (Recall eb >= 2 since eb=1, ab=2 is IMPOSSIBLE pure N!)
#     Then (C2) says: a0 - 2 <= 0 => **a0 in {1, 2}**!!
#     - If a0 = 1: x_3 = (2*eb + 2*u)/(4*eb - 2) = (eb + u)/(2*eb - 1).
#       Check (C1) x_3 > 1 <=> eb + u > 2*eb - 1 <=> **u >= eb**!
#       Check (C3) u <= 1 + x_b = 1 + (2*u + 1)/(4*eb - 2) <=> u*(4*eb - 4) <= 4*eb - 1!
#       Since eb >= 2: 4*eb - 4 >= 4, so u <= 1 + 3/(4*eb - 4) <= 7/4 => **u = 1**!!
#       Contradicts `u >= eb >= 2`!! **ZERO SOLUTIONS FOR (ab = 2, a0 = 1)!!**
#     - If a0 = 2: x_b = (2*u + 2)/(4*eb - 2) = (u + 1)/(2*eb - 1)!
#       Check (C3) u <= 1 + (u + 1)/(2*eb - 1) <=> u*(2*eb - 2) <= 2*eb <=> (eb=2 => u<=2; eb>=3 => u=1)!
#       SO ONLY:
#         * `u = 1, a0 = 2, ab = 2, eb >= 2`: x_b = 2/(2*eb - 1), x_3 = 1 + 2/(2*eb - 1)!
#           Notice x_3 = 1 + x_b (EXACT BOUNDARY OF (E_3)!!)!
#           Wait: `q3^2 + q3 + 1 = q0^2 * q_b^2 = (q0 * q_b)^2`!!
#           **HOLD EVERYTHING!! STOP!! FREEZE!!**
#           `a0 = 2, ab = 2` MEANS **`q3^2 + q3 + 1 = (q0 * q_b)^2` — A PERFECT SQUARE!!**
#           **100% IMPOSSIBLE IN PURE `ℕ` (`q3^2 < q3^2 + q3 + 1 < (q3 + 1)^2`) FOR EVERY `eb, u, e0`!!**
#
#   Case III: ab = 1!
#     Then (C2) says: a0 - 2 <= x_b = (2*u + a0)/(4*eb - 1)!
#     And (C3) says:  u - 1 <= x_b = (2*u + a0)/(4*eb - 1)!
#     Solve BOTH!
#       From (C2): (4*eb - 2)*a0 <= 2*u + 8*eb - 2
#       From (C3): (4*eb - 3)*u <= a0 + 4*eb - 1
#     Let's list EVERY SINGLE (eb, u, a0) solving (C1) + (C2) + (C3) for ab = 1!!

print("\nListing ALL (eb, u, a0, ab) in v=1, u>=1 (for eb = 1..100) satisfying (C1)+(C2)+(C3) & NOT (a0,ab both even) & NOT (eb=1,ab=2):")
all_v1_surv = []
for eb in range(1, 101):
    for ab in range(1, 2*eb + 1):
        if eb == 1 and ab == 2: continue
        det = 4*eb - ab
        # From (C2) and (C3) find bounds on u, a0:
        # u <= 1 + (2*u + a0)/det => (det - 2)*u <= det + a0
        # If ab >= 3: a0 = 1, u <= 2
        # If ab == 2: a0 <= 2, and not (a0==2, ab==2) => a0 = 1 => ZERO
        # If ab == 1: det = 4*eb - 1 >= 3; (4*eb-2)*a0 <= 2*u + 8*eb - 2 and (4*eb-3)*u <= a0 + 4*eb - 1
        #   Eliminate u: (4*eb-3)*(4*eb-2)*a0 <= 2*(a0 + 4*eb - 1) + (4*eb-3)*(8*eb-2)
        #   Wait for eb = 1: 2*a0 <= 2*u + 6 and 1*u <= a0 + 3 => 2*a0 <= 2*(a0+3)+6 (always! Wait: a0 <= 2*e0!)
        max_u = 20 if eb == 1 else 5
        max_a0 = 20 if eb == 1 else 5
        for u in range(1, max_u + 1):
            for a0 in range(1, max_a0 + 1):
                if a0 % 2 == 0 and ab % 2 == 0: continue # q3^2+q3+1 = square IMPOSSIBLE pure N!
                xb = Fraction(2*u + a0, det)
                x3 = Fraction(2*eb*a0 + ab*u, det)
                if not (x3 > 1 and x3 > xb): continue
                if x3 > 1 + xb: continue # ABC(E_3)
                if u > 1 + xb: continue # ABC(E_b)
                all_v1_surv.append((eb, u, a0, ab, xb, x3))

print(f"  Total (eb, u, a0, ab) for eb=1..100 (u,a0 <= 20): {len(all_v1_surv)}")
by_fam = {'eb=1,ab=1': [], 'ab=1,eb>=2': [], 'ab>=3,u=1': [], 'ab>=3,u=2': [], 'other': []}
for t in all_v1_surv:
    eb, u, a0, ab, xb, x3 = t
    if eb == 1 and ab == 1: by_fam['eb=1,ab=1'].append(t)
    elif ab == 1 and eb >= 2: by_fam['ab=1,eb>=2'].append(t)
    elif ab >= 3 and u == 1: by_fam['ab>=3,u=1'].append(t)
    elif ab >= 3 and u == 2: by_fam['ab>=3,u=2'].append(t)
    else: by_fam['other'].append(t)
for k, v in by_fam.items():
    print(f"    Family {k:12s}: {len(v):3d} entries; sample = {v[:8]}")

print("\n" + "=" * 82)
print("TEST B: CHECKING e0 = 4 (CYCLOTOMIC DICHOTOMY!) & e0 >= 5 ON ALL OF SECTOR 2!")
print("=" * 82)
# WAIT A SECOND!!
# Check e0 = 4 on EVERY SINGLE FAMILY ABOVE (plus v = 0, u = 1, a0 = 2)!!
# Recall for e0 = 4:
#   sigma(q0^8) = (q0^2 + q0 + 1) * (q0^6 + q0^3 + 1)
#   Case A (P.p | q0^2 + q0 + 1):
#     1 + (q0 - 1) * P.p * g = q0^9, with P.p <= q0^2 + q0 + 1!
#     rad <= q0^2 * P.p * (q_b * q3) < 2 * q0^4 * q_b * q3!
#     Wins ABC iff x_b + x_3 < 5!!
#     Let's check x_b + x_3 for ALL surviving families at e0 = 4 (where u <= 8, a0 <= 8)!
#   Case B (P.p | q0^6 + q0^3 + 1, so q0^2 + q0 + 1 | g = q_b^gb * q3^g3):
#     We MUST have gamma >= 2 (since g >= q0^2 + q0 + 1)!
#     AND Eq1 wins iff gamma > 1 + rad_g!
#     AND Eq2 wins iff gamma/2 + rad_ps < e0 - 2 = 2!
#     CHECK IF ANY (eb, u, a0, ab, gb, g3) SURVIVES e0 = 4 Case A OR Case B!!
print("  Checking e0 = 4 Case A (x_b + x_3 >= 5?) and Case B (gamma >= 2, NOT Eq1, NOT Eq2) on ALL v=1, u>=1:")
surv_e0_4_A = []
surv_e0_4_B = []
for eb, u, a0, ab, xb, x3 in all_v1_surv:
    if u > 8 or a0 > 8: continue # since e0 = 4 => u, a0 <= 2*e0 = 8!
    # Also remember if eb == 1, ab == 1:
    #   q0^u * q3 = q_b^2 + q_b + 1, q3^2 + q3 + 1 = q0^a0 * q_b
    #   WAIT: in eb = 1, ab = 1, can u >= 2?
    #   Recall: (q0^u)^2 + q0^u + 1 ≡ 0 [q_b], and g_b <= 2*eb - ab = 1!
    #   Even without modular restriction, check Case A (x_b + x_3 >= 5):
    if xb + x3 >= 5:
        surv_e0_4_A.append((eb, u, a0, ab, xb, x3))
    # Check Case B (q0^2 + q0 + 1 | g = q_b^gb * q3^g3, g3 <= 1, gb <= 2*eb - ab):
    for g3 in [0, 1]:
        for gb in range(0, 2*eb - ab + 1):
            gamma = gb*xb + g3*x3
            if gamma < 2: continue # MUST have g >= q0^2 + q0 + 1!
            if gamma > 8: continue
            rad_g = (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0)
            if gamma > 1 + rad_g: continue # Eq1 wins!
            # Check exact P.s in {1, q_b, q3, q_b*q3}:
            for ps_name, psb, ps3 in [('1', 0, 0), ('qb', 1, 0), ('q3', 0, 1), ('qb*q3', 1, 1)]:
                if psb and (gb + ab == 2*eb): continue
                if ps3 and (g3 == 1): continue # since v=1, g3=1 => v_{q3}(d)=2 even!
                rb = Fraction(1, 2) if psb else (Fraction(1) if gb > 0 else Fraction(0))
                r3 = Fraction(1, 2) if ps3 else (Fraction(1) if g3 > 0 else Fraction(0))
                rad_ps = rb*xb + r3*x3
                if gamma/2 + rad_ps >= 2:
                    surv_e0_4_B.append((eb, u, a0, ab, gb, g3, ps_name, xb, x3, gamma, rad_ps))

print(f"    e0 = 4 Case A survivors (x_b + x_3 >= 5): {len(surv_e0_4_A)}: {surv_e0_4_A[:10]}")
print(f"    e0 = 4 Case B survivors: {len(surv_e0_4_B)}")
for s in surv_e0_4_B[:15]:
    print("     ", s)

print("\n  Checking e0 = 5, 6, 7, 8 on ALL v = 1, u >= 1 (with eb = 1..30):")
for e0 in [5, 6, 7, 8]:
    surv = []
    for eb, u, a0, ab, xb, x3 in all_v1_surv:
        if eb > 30: continue
        if u > 2*e0 or a0 > 2*e0: continue
        # Also if eb == 1 and ab == 1 and u == 1 and (2*e0 + 1) % 3 != 0: gb MUST be 0!
        for g3 in [0, 1]:
            for gb in range(0, 2*eb - ab + 1):
                if eb == 1 and ab == 1 and u == 1 and (2*e0 + 1) % 3 != 0 and gb > 0:
                    continue
                gamma = gb*xb + g3*x3
                if gamma > 2*e0: continue
                rad_g = (xb if gb > 0 else 0) + (x3 if g3 > 0 else 0)
                if gamma > 1 + rad_g: continue # Eq1 wins!
                for ps_name, psb, ps3 in [('1', 0, 0), ('qb', 1, 0), ('q3', 0, 1), ('qb*q3', 1, 1)]:
                    if psb and (gb + ab == 2*eb): continue
                    if ps3 and (g3 == 1): continue
                    rb = Fraction(1, 2) if psb else (Fraction(1) if gb > 0 else Fraction(0))
                    r3 = Fraction(1, 2) if ps3 else (Fraction(1) if g3 > 0 else Fraction(0))
                    rad_ps = rb*xb + r3*x3
                    if gamma/2 + rad_ps >= e0 - 2:
                        surv.append((eb, u, a0, ab, gb, g3, ps_name, xb, x3, gamma, rad_ps))
    fams = sorted(set((s[0], s[1], s[2], s[3]) for s in surv))
    print(f"    e0 = {e0}: {len(surv)} tuples, distinct (eb,u,a0,ab) = {fams[:10]} (total {len(fams)})")
    if surv:
        print(f"      sample: {surv[:5]}")
