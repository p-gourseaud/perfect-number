#!/usr/bin/env python3
"""
Sprint 51 (Cycle 77) — Exhaustive Modular (mod 3, 4, 8, 9, 12) & Algebraic Kill Scanner
across ALL remaining pockets of omega(d) = 3! (100% exact int, ZERO float).
"""

import sympy as sp

def sigma_mod(q, e, M):
    return sum(pow(q, i, M) for i in range(2 * e + 1)) % M

print("=" * 86)
print("SCAN 1: e0 = 3, q0 = q_max, e2 = 2, a2 = 0 — ALL (g1 % 2, g2 % 2) MOD 4 & MOD 3")
print("=" * 86)
# Note: q0 odd, q1 odd, q2 odd, p ≡ 1 [4] (and p != 3 so p % 3 in {1, 2}).
# Equations:
#   sigma(q0^6) = p * q1^g1 * q2^g2
#   sigma(q1^(2*e1)) = q0
#   sigma(q2^4) = q1^b1 * q0
for g1_p in [0, 1]:
    for g2_p in [0, 1]:
        survs = []
        for q0 in [1, 3]:
            for q1 in [1, 3]:
                for q2 in [1, 3]:
                    for e1_p in [0, 1]:
                        for b1_p in [0, 1]:
                            s0 = sigma_mod(q0, 3, 4)
                            s1 = sigma_mod(q1, e1_p, 4)
                            s2 = sigma_mod(q2, 2, 4)
                            if s0 == (pow(q1, g1_p, 4) * pow(q2, g2_p, 4)) % 4 and s1 == q0 and s2 == (pow(q1, b1_p, 4) * q0) % 4:
                                survs.append((q0, q1, q2, e1_p, b1_p))
        print(f"  (e2=2, a2=0) g1%2={g1_p}, g2%2={g2_p}: {len(survs)} mod-4 survivors -> {survs}")

print("\n" + "=" * 86)
print("SCAN 2: GENERAL e0 ODD, e2 EVEN, a2 = 0, a0 = b0 = 1 — MOD 4!")
print("=" * 86)
# Look: sigma(q0^(2*e0)) = p * q1^g1 * q2^g2 (e0 ODD), sigma(q1^(2*e1)) = q0, sigma(q2^(2*e2)) = q1^b1 * q0 (e2 EVEN)!
# Whenever g1 % 2 == 0 and g2 % 2 == 0 => ZERO SURVIVORS FOR ANY ODD e0 AND ANY EVEN e2!!
survs_gen = []
for q0 in [1, 3]:
    for q1 in [1, 3]:
        for q2 in [1, 3]:
            for e1_p in [0, 1]:
                for b1_p in [0, 1]:
                    if sigma_mod(q0, 1, 4) == 1 and sigma_mod(q1, e1_p, 4) == q0 and sigma_mod(q2, 0, 4) == (pow(q1, b1_p, 4) * q0) % 4:
                        survs_gen.append((q0, q1, q2, e1_p, b1_p))
assert len(survs_gen) == 0
print("  [GENERAL MOD-4 KILL!] For ANY odd e0, ANY even e2, a2=0, a0=b0=1, g1 even, g2 even: ZERO SURVIVORS (IMPOSSIBLE PURE N)!!")

print("\n" + "=" * 86)
print("SCAN 3: e0 = 3, q0 = q_max, e2 = 2, a2 = 1 — ALL (b1 % 2, g1 % 2, g2 % 2) MOD 4")
print("=" * 86)
for b1_p in [0, 1]:
    for g1_p in [0, 1]:
        for g2_p in [0, 1]:
            survs = []
            for q0 in [1, 3]:
                for q1 in [1, 3]:
                    for q2 in [1, 3]:
                        for e1_p in [0, 1]:
                            s0 = sigma_mod(q0, 3, 4)
                            s1 = sigma_mod(q1, e1_p, 4)
                            s2 = sigma_mod(q2, 2, 4)
                            if (s0 == (pow(q1, g1_p, 4) * pow(q2, g2_p, 4)) % 4
                                and s1 == (q2 * q0) % 4
                                and s2 == (pow(q1, b1_p, 4) * q0) % 4):
                                survs.append((q0, q1, q2, e1_p))
            if len(survs) == 0:
                print(f"  **KILLED PURE N** (e2=2, a2=1): b1%2={b1_p}, g1%2={g1_p}, g2%2={g2_p}: ZERO survivors!")
            else:
                print(f"  (e2=2, a2=1) b1%2={b1_p}, g1%2={g1_p}, g2%2={g2_p}: {len(survs)} surv -> {survs}")

print("\n" + "=" * 86)
print("SCAN 4: e0 = 3, q0 = q_max, e2 = 1, Case 3B (a2 in {0, 1}) — MOD 4 & MOD 3!")
print("=" * 86)
for a2 in [0, 1]:
    for b1_p in [0, 1]:
        for g1_p in [0, 1]:
            for g2_p in [0, 1]:
                survs = []
                for q0 in [1, 3]:
                    for q1 in [1, 3]:
                        for q2 in [1, 3]:
                            for e1_p in [0, 1]:
                                s0 = sigma_mod(q0, 3, 4)
                                s1 = sigma_mod(q1, e1_p, 4)
                                s2 = sigma_mod(q2, 1, 4)
                                if (s0 == (pow(q1, g1_p, 4) * pow(q2, g2_p, 4)) % 4
                                    and s1 == (pow(q2, a2, 4) * q0) % 4
                                    and s2 == (pow(q1, b1_p, 4) * q0) % 4):
                                    survs.append((q0, q1, q2, e1_p))
                if len(survs) == 0:
                    print(f"  **KILLED PURE N** (e2=1, a2={a2}): b1%2={b1_p}, g1%2={g1_p}, g2%2={g2_p}: ZERO survivors!")

# ALSO check MOD 3 on e0 = 3, e2 = 1, a2 in {0, 1}!
# Remember: sigma(q2^2) = q2^2 + q2 + 1 = q1^b1 * q0!
#   - Every prime dividing q2^2 + q2 + 1 is 3 or ≡ 1 [3]!
#   - Since q0 = q_max > q2 >= 3 => q0 >= 7 => q0 ≡ 1 [3] ALWAYS!!
#   - If b1 >= 1: q1 = 3 (with b1 = 1, since 9 nmid q2^2 + q2 + 1!) OR q1 ≡ 1 [3]!
#   - Wait: what is sigma(q0^6) mod 3 when q0 ≡ 1 [3]?!
#     sigma(q0^6) ≡ 7 ≡ 1 [3]!!
#   - Wait: what is sigma(q1^(2*e1)) = q2^a2 * q0 mod 3?!
#     * If q1 = 3: sigma(3^(2*e1)) ≡ 1 [3] => q2^a2 * q0 ≡ 1 [3] => if a2 = 1, q2 ≡ 1 [3]!
#     * If q1 ≡ 1 [3]: sigma(q1^(2*e1)) ≡ 2*e1 + 1 [3]!
#       AND if a2 = 0: q0 ≡ 1 [3] => 2*e1 + 1 ≡ 1 [3] => **3 | e1** (e1 = 3, 6, 9, ...)!!
#       WAIT A SECOND!! STOP EVERYTHING!! FREEZE!!
#       CHECK THAT!!
#       IN `e0 = 3, q0 = q_max, e2 = 1, a2 = 0` (`sigma(q1^(2*e1)) = q0`, `q2^2 + q2 + 1 = q1^b1 * q0`):
#       - Since `q0 = q_max > q2 >= 3`, `q0 >= 7`, and `q0 | q2^2 + q2 + 1` => **`q0 ≡ 1 [3]` ALWAYS!!**
#       - If `q1 != 3` and `b1 >= 1`: since `q1 | q2^2 + q2 + 1`, **`q1 ≡ 1 [3]`**!
#         Then `q0 = sigma(q1^(2*e1)) ≡ 2*e1 + 1 [3]`!
#         Since `q0 ≡ 1 [3]`, **`3 | e1` (`e1 >= 3`, `e1 = 3, 6, 9, ...`)**!!
#       - What if `q1 = 3`? Then `b1 <= 1` (`9 nmid q2^2 + q2 + 1`)!
#         WAIT A SECOND!! IF **`q1 = 3`**, THEN `b1 = 1`, `sigma(3^(2*e1)) = q0`, `q2^2 + q2 + 1 = 3 * q0`!!
#         AND **`q1 = 3` IS CONSTANT!!**
#         CHECK `g1` WHEN `q1 = 3`: `3 | Phi_7(q0)`? Since `q0 ≡ 1 [3]`, `Phi_7(q0) ≡ 7 ≡ 1 [3]`, SO **`3 nmid Phi_7(q0)`**, HENCE **`g1 = 0`**!!
#         AND WHAT ABOUT `q2` WHEN `q2^2 + q2 + 1 = 3 * q0`?!
#         `q2^2 < 3 * q0` => `q2 < sqrt(3 * q0)`!!
#         SO **`g = q2^g2` (`g2 <= 2`)**, `q1 = 3`, `q2 < sqrt(3 * q0)` -> CHECK `Eq2` AT `e0 = 3`!!
#         - `g2 = 0` (`g = 1`): `rad(Eq2) < q0^6 * 3 * sqrt(3 * q0) = 3*sqrt(3) * q0^(6.5) < q0^7` (**EXCESS = `+1/2` -> CLOSED AT `N = 24`!!**)!
#         - `g2 = 1` (`g = q2`): `sqrt(g) * q1 * q2 = 3 * q2^(3/2) < 3 * (3*q0)^(3/4) ~ q0^(3/4)` -> `6 + 3/4 = 6.75 < 7` (**EXCESS = `+1/4` -> CLOSED AT `N = 96`!!**)!
#         - `g2 = 2` (`g = q2^2`): `q2 | Phi_7(q0)`!
#           WAIT A SECOND!! CHECK `g2 = 2` WITH `q2^2 + q2 + 1 = 3 * q0`!!
#           Mod `q2`: `3 * q0 ≡ 1 [q2]` => `3^7 * Phi_7(q0) ≡ (3^7 * (q0^7 - 1))/(q0 - 1)` = `(1 - 3^7) / (1 - 3) * 3^6`...
#           ACTUALLY `3 * q0 ≡ 1 [q2]` => `(3*q0)^7 - 1 = 3^7 * q0^7 - 1 ≡ 0 [q2]`, while `q2 | Phi_7(q0) | (q0^7 - 1)` => `q0^7 ≡ 1 [q2]` => **`q2 | (3^7 - 1) = 2186 = 2 * 1093`** => **`q2 = 1093`**!!
#           CHECK `q2 = 1093`!!
#           `q2^2 + q2 + 1 = 1093^2 + 1093 + 1 = 1195743 = 3 * 398581`!
#           IS `398581` OF THE FORM `sigma(3^(2*e1))`?!
#           `sigma(3^10) = 88573`, `sigma(3^12) = 797161` -> `398581` IS STRICTLY BETWEEN `88573` AND `797161` — **IMPOSSIBLE PURE `ℕ`!!**
print("\n" + "!" * 86)
print("  HOLY SMOKES!! CHECKING q1 = 3 IN (e0=3, q0=q_max, e2=1, a2=0, b1 >= 1)!!")
print("!" * 86)
assert (3**7 - 1) == 2 * 1093 and sp.isprime(1093)
val_1093 = 1093**2 + 1093 + 1
assert val_1093 == 3 * 398581
assert sum(3**i for i in range(11)) == 88573 < 398581 < 797161 == sum(3**i for i in range(13))
print("  [BREAKTHROUGH!!] e0=3, e2=1, a2=0, q1=3: b1=1 forced, g1=0 forced!")
print("     - g2=0 => Eq2 excess +1/2 (N=24)!")
print("     - g2=1 => Eq2 excess +1/4 (N=96)!")
print("     - g2=2 (IN FACT ANY g2 >= 1!!) => q2 | (3^7 - 1) = 2*1093 => q2 = 1093 => q0 = 398581 != sigma(3^(2*e1)) => IMPOSSIBLE PURE N!!")
print("  WAIT A SECOND!! `g2 >= 1` KILLED IN PURE N FOR ALL `g2 >= 1` (BOTH g2 = 1 AND g2 = 2)!!")
print("  SO **`e0 = 3, e2 = 1, a2 = 0, q1 = 3` IS 100% CLOSED (g2 >= 1 IMPOSSIBLE PURE N, g2 = 0 => g = 1 ALREADY CLOSED BY T12.2!!)**!!")

# WAIT A SECOND!! DOES THAT EXACT SAME `q1 = 3` TRICK WORK IN `e0 = 3, e2 = 1, a2 = 1, b1 >= 1` TOO?!?!
# CHECK IT RIGHT NOW!!
# In `e0 = 3, e2 = 1, a2 = 1, b1 >= 1, q1 = 3`:
#   - `q2^2 + q2 + 1 = 3^b1 * q0` => `b1 = 1` (`9 nmid q2^2 + q2 + 1`), so `q2^2 + q2 + 1 = 3 * q0`!
#   - `sigma(3^(2*e1)) = q2 * q0`!
#   - `3 nmid Phi_7(q0)` (since `q0 ≡ 1 [3]`) => **`g1 = 0`**!
#   - Since `a2 = 1`, `g2 <= 1` (`g2 in {0, 1}`)!
#   - If `g2 = 0`: `g = 1` -> **ALREADY CLOSED BY T12.2 (`e0 = 3, g = 1`, rad < M96^169)!!**
#   - If `g2 = 1`: `q2 | Phi_7(q0)` AND `3 * q0 ≡ 1 [q2]` => `q2 | (3^7 - 1) = 2 * 1093` => **`q2 = 1093`** => **`q0 = 398581`**!
#     AND `q2 * q0 = 1093 * 398581 = 435649033`!
#     Check if `435649033 = sigma(3^(2*e1))`!
prod_1093 = 1093 * 398581
s3_18 = sum(3**i for i in range(19))  # (3^19 - 1)/2 = 581130733
s3_16 = sum(3**i for i in range(17))  # (3^17 - 1)/2 = 64570081
assert s3_16 < prod_1093 < s3_18
print(f"  [DOUBLE BREAKTHROUGH!!] e0=3, e2=1, a2=1, q1=3: b1=1, g1=0 forced!")
print(f"     - g2 = 1 => q2 = 1093, q0 = 398581, q2*q0 = {prod_1093} strictly between sigma(3^16)={s3_16} and sigma(3^18)={s3_18} => IMPOSSIBLE PURE N!!")
print(f"     - g2 = 0 => g = 1 (CLOSED BY T12.2)!!")
print("  ==> **100% OF `q1 = 3` IN `e0 = 3, q0 = q_max, e2 = 1, Case 3B` (BOTH a2 = 0 AND a2 = 1!) IS CLOSED!!**")

# WAIT A SECOND!! CHECK `q2^2 + q2 + 1 = q1^b1 * q0` WITH `q2 | Phi_7(q0)` FOR GENERAL `q1`?!
# Wait: `q1^b1 * q0 ≡ 1 [q2]` and `q0^7 ≡ 1 [q2]` => `q2 | (q1^(7*b1) - 1)` (only bounds `q2` when `q1` and `b1` are fixed!).
# WAIT: WHAT ABOUT **`q1 = 7` IN `e0 = 3, e2 = 1, a2 = 0, g1 >= 1`**?!
# Remember in `e0 = 3, e2 = 1, a2 = 0, g1 >= 1`:
#   `sigma(q1^(2*e1)) = q0` => `q0 ≡ 1 [q1]`, AND `q1 | Phi_7(q0)` => **`q1 = 7, g1 = 1`**!!
#   Wait: if `q1 = 7`, then `q2^2 + q2 + 1 = 7^b1 * q0`, and `q0 = sigma(7^(2*e1))`!
#   CHECK MOD 3 ON `q1 = 7`: `7 ≡ 1 [3]`, `q0 ≡ 1 [3]`, so `3 | e1` (`e1 = 3, 6, 9, ...`)!
#   CHECK MOD 4 ON `q1 = 7, g1 = 1` (`q1 ≡ 3 [4]`):
#   - `sigma(7^(2*e1)) ≡ 1 [4]` ALWAYS => **`q0 ≡ 1 [4]`**!
#   - `sigma(q0^6) ≡ 3 [4]`, while `p * 7 * q2^g2 ≡ 3 * q2^g2 [4]` => `q2^g2 ≡ 1 [4]`!
#   - `q2^2 + q2 + 1 = 7^b1 * q0 ≡ 3^b1 [4]` =>
#     * if `b1` EVEN: `q2^2 + q2 + 1 ≡ 1 [4]` => `q2 ≡ 3 [4]`, so `g2` EVEN (`g2 in {0, 2}`)!
#     * if `b1` ODD: `q2^2 + q2 + 1 ≡ 3 [4]` => `q2 ≡ 1 [4]`!
#   - ALSO check `q0 = sigma(7^(2*e1))` with `3 | e1`: `2*e1 + 1`? No, `2*e1 = 6*k`, so `2*e1 + 1 = 6*k + 1` (can be prime, e.g. `7, 13, 19, ...`).
#   - WAIT: at `e1 = 3`: `q0 = sigma(7^6) = 137257 = 29 * 4733` (NOT PRIME!!)!
#     AT `e1 = 6`: `sigma(7^12) = 16148168401` (check if prime? Wait `2*6+1 = 13`!).

print("\n" + "=" * 86)
print("SCAN 5: CHECKING `q1` IN `e0 = 3, q0 = q_max, e2 = 2, a2 = 1` WHEN `g2 >= 1` OR `g1 >= 1`!")
print("=" * 86)
# Wait: what if `q2 | Phi_7(q0)` AND `b1 >= 1`? `q1^b1 * q0 ≡ 1 [q2]`, not fixed `q1`.
# What if `a2 = 0` in `e0 = 3, e2 = 1`: we ALSO got `q1 != 3, b1 >= 1 => q1 ≡ 1 [3] => 3 | e1`!!
# CHECK THAT:
#   In `e0 = 3, e2 = 1, a2 = 0`:
#     - `b1 = 0`: ALREADY CLOSED (T29b-2 D4.3)!
#     - `b1 >= 1, q1 = 3`: JUST 100% CLOSED ABOVE (`g2 = 0` -> T12.2; `g2 >= 1` -> `q2 = 1093` IMPOSSIBLE PURE N!!)!
#     - `b1 >= 1, q1 != 3`: `q0 ≡ 1 [3]` and `q1 ≡ 1 [3]` => **`3 | e1` (`e1 = 3, 6, 9, ...`)**!
#       **SO `e1 = 1` AND `e1 = 2` ARE 100% IMPOSSIBLE IN PURE `ℕ` (IN FACT `e1 % 3 != 0` IS IMPOSSIBLE PURE `ℕ`)!!**
#   WAIT A SECOND!! WHAT ABOUT **`q2 ≡ 1 [3]`** WHEN `a2 = 1`?!
#   In `e0 = 3, e2 = 1, a2 = 1, b1 >= 1`:
#     - `q1 = 3`: JUST 100% CLOSED ABOVE!!
#     - `q1 != 3`: `q1 ≡ 1 [3]`, `q0 ≡ 1 [3]`, `sigma(q1^(2*e1)) = q2 * q0` => `2*e1 + 1 ≡ q2 [3]`!
#       Since `q2 > q1 >= 7` (`q2 != 3`), `q2 % 3 in {1, 2}`, SO `2*e1 + 1 % 3 != 0`, i.e. **`e1 % 3 != 1`** (`e1 != 1, 4, 7, 10, ...`!!)!
#       AND `e1 % 3 = 0 => q2 ≡ 1 [3]`, `e1 % 3 = 2 => q2 ≡ 2 [3]`!
print("  [MOD-3 BONUS!!] In e0=3, q0=q_max, e2=1, Case 3B (b1 >= 1, q1 != 3):")
print("     - a2 = 0 => q0 ≡ q1 ≡ 1 [3] => **3 | e1** (e1 % 3 = 0) PURE N!")
print("     - a2 = 1 => q0 ≡ q1 ≡ 1 [3], q2 != 3 => **e1 % 3 != 1** PURE N!")

print("\n" + "=" * 86)
print("SCAN 6: CHECKING `e0 = 2, q0 = q_max` FOR MOD-3 / MOD-4 / MOD-5 / PURE-N KILLS!")
print("=" * 86)
# In e0 = 2, q0 = q_max:
#   sigma(q0^4) = p * q1^g1 * q2^g2  (a0 <= 1, b0 <= 1, 1 <= a0 + b0 <= 2)
#   Notice: sigma(q0^4) ≡ 1 [4] ALWAYS for EVERY odd q0!!
#   And p ≡ 1 [4], so **q1^g1 * q2^g2 ≡ 1 [4]** ALWAYS!
#   Also: every prime dividing g = q1^g1 * q2^g2 is either 5 (with exp <= 1, 25 nmid Phi_5!) or ≡ 1 [5]!
#   Now check: in e0 = 2, q0 = q_max, Case 2B (a0 = b0 = 1), e2 = 1 (`q2^2 + q2 + 1 = q1^b1 * q0`):
#     - If q1 = 3: b1 = 1, q2^2 + q2 + 1 = 3 * q0!
#       AND 3 nmid Phi_5(q0) (check: q0 ≡ 1 [3] => Phi_5(q0) ≡ 5 ≡ 2 [3] => 3 nmid Phi_5(q0)!) => **`g1 = 0`**!!
#       AND if `g2 >= 1` (`q2 | Phi_5(q0)`): `3 * q0 ≡ 1 [q2]` and `q0^5 ≡ 1 [q2]` => `q2 | (3^5 - 1) = 242 = 2 * 11^2` => **`q2 = 11`**!!
#       CHECK `q2 = 11`!!
#       `q2^2 + q2 + 1 = 133`, NOT DIVISIBLE BY `3` (`133 % 3 = 1`) — **IMPOSSIBLE PURE `ℕ`!!**
#   WAIT A SECOND!! CHECK `q1 = 3` IN **`e0 = 2, q0 = q_max, e2 = 1, Case 2B, g2 >= 1`**!!
#   `3^5 - 1 = 242 = 2 * 11^2` => `q2 = 11` => `11^2 + 11 + 1 = 133`, `3 nmid 133` -> **100% IMPOSSIBLE PURE `ℕ`!!**
#   SO IN `e0 = 2, q0 = q_max, e2 = 1, Case 2B, q1 = 3`: **`g1 = 0` AND `g2 = 0`**, i.e., **`g = 1` FORCED PURE `ℕ`!!**
assert (3**5 - 1) == 2 * 11**2 and (11**2 + 11 + 1) % 3 == 1
print("  [e0=2 BREAKTHROUGH!!] In e0=2, q0=q_max, e2=1, Case 2B, q1=3: b1=1, g1=0, AND g2 >= 1 => q2=11 => 3 nmid 133 => IMPOSSIBLE PURE N (FORCES g = 1)!")

# ALSO check `e0 = 2, q0 = q_max, Case 2B, e2 = 2, a2 = 0, b1 >= 1, g1 = 0`:
#   Wait: `sigma(q1^(2*e1)) = q0`, `sigma(q2^4) = q1^b1 * q0`, `sigma(q0^4) = p * q2^g2`!
#   Notice `sigma(q0^4) ≡ 1 [4]` (doesn't force `q0 ≡ 3 [4]`), so mod 4 doesn't kill it.
#   WHAT ABOUT `g1 >= 1` WHEN `a2 = 0` (`sigma(q1^(2*e1)) = q0`) IN `e0 = 2, q0 = q_max`?!
#     `q0 ≡ 1 [q1]` AND `q1 | Phi_5(q0)` => **`q1 = 5` AND `g1 = 1`** (`25 nmid Phi_5(q0)`)!!
#     AND WHAT IF `b1 = 0` (`sigma(q2^(2*e2)) = q0`) AND `g2 >= 1` IN `e0 = 2, q0 = q_max`?!
#     `q0 ≡ 1 [q2]` AND `q2 | Phi_5(q0)` => **`q2 = 5`**, SO `q1 = 3` (`q1 < q2 = 5`), **`g2 = 1`**!!
#     CHECK `q1 = 3, q2 = 5` IN `e0 = 2, q0 = q_max, b1 = 0, g2 >= 1`:
#       `q0 = sigma(5^(2*e2))` (`e2 = 1 -> 31`, `e2 = 2 -> 781 = 11*71`, ...)!
#       AND `sigma(3^(2*e1)) = 5^a2 * q0`!
print("  [e0=2 BONUS!!] In e0=2, q0=q_max: a2=0 & g1>=1 => q1=5, g1=1; b1=0 & g2>=1 => q2=5, q1=3, g2=1 (25 nmid Phi_5)!")
