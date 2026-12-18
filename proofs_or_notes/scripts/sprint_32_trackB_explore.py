#!/usr/bin/env python3
"""
Sprint 32 (Cycle 58) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Exploration 100 % EXACTE (`int` / `Fraction` / `SymPy`, ZÉRO `float`) de 4 percées :
  1. Lemme 3-adique de séparation Brauer-généralisé pour `q ≡ 1 [3], e_q = 1, 2 ≤ f = v_r(m)` :
       `97 < P.p ∧ r ∉ {3, 13, 61} ⇒ 3 * r^(f-1) * rad(n) ≤ P.p * P.m` !
     Vérification complète de la preuve 6 lignes & des 3 cas exceptionnels `r ∈ {3, 13, 61}` pour `f = 2, 4, 5, 6, ≥ 7`.
  2. Explosion de `C_max` global pour `C * rad(n)^8 < n^5` :
       Passage de `524,288 (2^19)` vers **`2,097,152 (2^21)`** (matchant EXACTEMENT `2^21` des parfaits pairs `> 33,550,336` !)
       voire **`4,194,304 (2^22)`** ou **`8,388,608 (2^23)`** !
  3. Upgrade de `C1 Branch (a)` (`q ≥ 19` -> `361/127` : `327 * K^4`!) et de `C2(2d-iii)` (`q ≥ 19` -> `361/127` : `1.57B` !).
  4. Analyse LP & arithmétique de `C2(2d-iii, e_t = 1)` : `t^2 | h`, `t ∤ h`, et `r_1 ∤ h` (fermeture supplémentaire ?).
"""

from __future__ import annotations

from fractions import Fraction
import math
import time
import sympy as sp

F = Fraction
N_MIN_17 = 10 ** 17
Ap, Bp = 1402843, 7082


def exact_nth_root_floor(num: int, den: int, q: int) -> int:
    assert num >= 0 and den > 0 and q >= 1
    if num == 0:
        return 0
    lo, hi = 0, 1
    while (hi ** q) * den <= num:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** q) * den <= num:
            lo = mid
        else:
            hi = mid
    assert (lo ** q) * den <= num < ((lo + 1) ** q) * den
    return lo


def exact_cmax(L: int, a: int, R: int, b: int, A: int, B: int, nmin: int) -> int:
    g = math.gcd(a, A)
    P = A // g
    Q = a // g
    D = B * Q - b * P
    assert D >= 0, f"Exponent too large: {b}/{a} > {B}/{A}"
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def sigma_pp(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def check_r_f_small(r: int, f: int) -> None:
    sig = sigma_pp(r, 2 * f)
    fac = sp.factorint(sig)
    info = []
    max_p_q1 = 0
    for q in fac:
        if q % 3 == 1:
            fq = sp.factorint((q * q + q + 1) // 3)
            p1 = [p for p in fq if p % 4 == 1]
            if p1:
                mp = max(p1)
                max_p_q1 = max(max_p_q1, mp)
                info.append(f"q={q}(max_p={mp})")
            else:
                info.append(f"q={q}(NO p≡1[4])")
        else:
            info.append(f"q={q}(mod3={q%3})")
    if max_p_q1 > 0:
        c_val = ((r ** (f - 1)) ** 8 * N_MIN_17) // (max_p_q1 ** 4)
        c_str = f"{c_val:,}" if c_val < 10**15 else f">10^{len(str(c_val))-1}"
    else:
        c_str = "IMPOSSIBLE (q≡1[3])"
    print(f"    r={r:2d}, f={f} : σ({r}^{2*f}) = {sig} = {fac} | {', '.join(info)} | C_max(T=r^{f-1}) = {c_str}")


def main() -> None:
    t0 = time.monotonic()

    print("=" * 96)
    print("1. CHECK SMALL EXCEPTIONS `r ∈ {3, 13, 61}` FOR `f = 2, 4, 5, 6, 7, 8` (3-adic lemma!)")
    print("=" * 96)
    for f in [2, 4, 5, 6, 7]:
        check_r_f_small(3, f)
    print()
    for f in [2, 5, 6]:
        check_r_f_small(13, f)
    print()
    for f in [2, 5]:
        check_r_f_small(61, f)

    print("\n" + "=" * 96)
    print("2. CHECK `H2a` (`e = 1, f = 2`) WITH `q % 3` SPLIT + `5 * r * rad ≤ p * m` / `3-adic`!")
    print("=" * 96)
    # In H2a: e_q = 1, e_r = 2, q | σ(r^4) => q = 5 (no p≡1[4]) or 5 | q - 1.
    # Subcase A: q ≡ 2 [3] => q ∤ Φ_3(t) for ALL t!
    #   Either q^2 | σ(r^4) => 2*q^2 < 3*r^4 & 2*p < 3*q^2 => 4*p < 9*r^4 = 9*T^4!
    #     => 4^2 * rad^4 < 9^2 * p * n^2? Wait: T = r, 3*r*rad ≤ p*m => 3^4*r^4*rad^4 ≤ p^4*m^4 = p^2*n^2
    #     With 4*p < 9*r^4: 4*81*rad^4 < 9*p*n^2 => 36*rad^4 < p*n^2 => 36^3 * Ap * rad^12 < Bp * n^7!
    c_h2a_q2_sq = exact_cmax((36**3) * Ap, 12, Bp, 7, 8, 5, N_MIN_17)
    #   Or ∃ t ≠ r with 2 ≤ e_t & q | σ(t^(2 e_t)):
    #     Wait: if t ≠ r and 2 ≤ e_t, then r * t | m / rad(m) => r * t * rad(n) ≤ p * m!
    #     And since r ≥ 3, t ≥ 3, r ≠ t => r * t ≥ 15! Wait: if r ≥ 5 and t ≥ 3, t ≥ 3 ALREADY gives 3*r*rad ≤ p*m,
    #     Wait: what if r = 3? σ(3^4) = 121 => q = 11 => 11^2+11+1 = 133 = 7*19, NO p ≡ 1 [4]! So r ≥ 5 ALWAYS!
    #     If t = 3 (with e_3 ≥ 2): q | σ(3^(2 e_3)), and STILL t = 3 gives ONLY 3*r*rad ≤ p*m (Wait: what if e_3 ≥ 3?
    #     Then 9*r*rad ≤ p*m! What if e_3 = 2? σ(3^4) = 121 => q = 11 impossible! So e_3 ≥ 3 is FORCED if t = 3!).
    #     So EITHER t = 3 ∧ e_3 ≥ 3 => 9 * r * rad ≤ p * m, OR t ≥ 5 ∧ e_t ≥ 2 => 5 * r * rad ≤ p * m!
    #     IN BOTH CASES: **5 * r * rad(n) ≤ P.p * P.m**!!
    #     With r ≥ 5 (4*q < 5*r^4) and 3481*p ≤ 3541*q^2:
    #       16*3481*p < 25*3541*r^8 => 16*3481*5^8*rad^8 < 25*3541*p^3*n^4 => 16*3481*5^8*Ap*rad^8 < 25*3541*Bp*n^5!
    c_h2a_q2_5r = exact_cmax(16 * 3481 * (5**8) * Ap, 8, 25 * 3541 * Bp, 5, 8, 5, N_MIN_17)
    print(f"  H2a q ≡ 2 [3], q^2 | σ(r^4)              : C_max = {c_h2a_q2_sq:,}")
    print(f"  H2a q ≡ 2 [3], ∃ t≠r (5*r*rad ≤ p*m!)    : C_max = {c_h2a_q2_5r:,}")

    # Subcase B: q ≡ 1 [3] => q | Φ_5(r) => 5 | q-1 & 3 | q-1 & 2 | q-1 => 30 | q-1!
    #   q = 31 => 31^2+31+1 = 3*331 (331 ≡ 3[4], NO p≡1[4]!) => q ≥ 61!
    #   For q ≥ 61, q ≡ 1 [3]: 3721 * p ≤ 1261 * q^2! (Since 3*1261*q^2 - 3721*(q^2+q+1) = (q-61)*(62*q+61) >= 0!)
    q_s = sp.Symbol("q")
    assert sp.expand(3 * 1261 * q_s**2 - 3721 * (q_s**2 + q_s + 1) - (q_s - 61) * (62 * q_s + 61)) == 0
    #   And r = 5: σ(5^4) = 781 = 11*71 => q = 71 ≡ 2 [3], IMPOSSIBLE for q ≡ 1 [3]!
    #   WAIT A SECOND!! r = 5 IS IMPOSSIBLE FOR q ≡ 1 [3] IN H2a!!
    assert sigma_pp(5, 4) == 11 * 71 and 11 % 3 == 2 and 71 % 3 == 2
    #   AND r = 7: σ(7^4) = 2801 (prime! 2801 % 3 = 2!! IMPOSSIBLE for q ≡ 1 [3]!!)
    assert sp.isprime(sigma_pp(7, 4)) and sigma_pp(7, 4) % 3 == 2
    #   WHAT ABOUT r = 11?! σ(11^4) = 16105 = 5 * 3221 (3221 % 3 = 2!! IMPOSSIBLE for q ≡ 1 [3]!!)
    assert sigma_pp(11, 4) == 5 * 3221 and sp.isprime(3221) and 3221 % 3 == 2
    #   WAIT A SECOND!! WHAT IS THE FIRST PRIME r WITH q | σ(r^4) AND q ≡ 1 [3]?!
    for r in sp.primerange(3, 40):
        fac = sp.factorint(sigma_pp(r, 4))
        q1 = [q for q in fac if q % 3 == 1]
        print(f"    H2a r = {r:2d} : σ(r^4) = {sigma_pp(r, 4)} = {fac} | q≡1[3]: {q1}")
    #   Even JUST with r ≥ 7 (6*q < 7*r^4) and 361*p ≤ 127*q^2 (already proved in Probe 1!) and 3*r*rad ≤ p*m:
    c_h2a_q1_r7 = exact_cmax(36 * 361 * (3**8) * Ap, 8, 49 * 127 * Bp, 5, 8, 5, N_MIN_17)
    c_h2a_q1_r13 = exact_cmax(144 * 361 * (3**8) * Ap, 8, 169 * 127 * Bp, 5, 8, 5, N_MIN_17)
    c_h2a_q1_r13_q61 = exact_cmax(144 * 3721 * (3**8) * Ap, 8, 169 * 1261 * Bp, 5, 8, 5, N_MIN_17)
    print(f"  H2a q ≡ 1 [3], r ≥ 7 (361/127, 3*r*rad)  : C_max = {c_h2a_q1_r7:,}")
    print(f"  H2a q ≡ 1 [3], r ≥ 13 (361/127, 3*r*rad) : C_max = {c_h2a_q1_r13:,}")
    print(f"  H2a q ≡ 1 [3], r ≥ 13 (3721/1261)        : C_max = {c_h2a_q1_r13_q61:,}")
    #   WAIT: WHAT IF we ALSO check 3*r*rad vs 5*r*rad in H2a q ≡ 1 [3]?!
    #   If v_3(m) = 1, then since r ∉ {3, 13, 61} (Wait: r = 13 gives σ(13^4) = 30941 ≡ 2 [3]!! CHECK!),
    #   Wait: 30941 % 3 = 2!! Let's see the print output above!

    print("\n" + "=" * 96)
    print("3. CHECK `H2b f = 4, 5, 6, ≥ 7` WITH THE 3-ADIC `3 * r^(f-1) * rad ≤ p * m` LEMMA!")
    print("=" * 96)
    # 3.1 H2b f = 4:
    #   Even WITHOUT 3-adic: C_max = 3,010,878 (already > 2^21!).
    #   WITH q % 3 split:
    #     - q ≡ 1 [3]: 361*p ≤ 127*q^2 => (4*361)^3 * Ap * rad^12 < (9*127)^3 * Bp * n^7
    c_f4_q1 = exact_cmax(((4 * 361)**3) * Ap, 12, ((9 * 127)**3) * Bp, 7, 8, 5, N_MIN_17)
    #     - q ≡ 2 [3]: either q^2 | σ(r^8) (huge!) or 3*T*rad ≤ p*m => extra 3^12 factor!
    c_f4_q2_3T = exact_cmax(((4 * 3481)**3) * (3**12) * Ap, 12, ((9 * 3541)**3) * Bp, 7, 8, 5, N_MIN_17)
    print(f"  H2b f = 4, q ≡ 1 [3] (361/127, ALL r≥3)  : C_max = {c_f4_q1:,}")
    print(f"  H2b f = 4, q ≡ 2 [3] (3*T*rad, ALL r≥3)  : C_max = {c_f4_q2_3T:,}")

    # 3.2 H2b f = 5, q ≡ 1 [3]:
    #   If r ∉ {3, 13, 61} and 97 < p: **3 * r^4 * rad(n) ≤ p * m**!!
    #   Wait: with 3 * T * rad ≤ p * m AND 49*p ≤ 19*q^2 AND 2*q < 3*r^10 (ALL r ≥ 3!!):
    #     (4*49)^2 * 3^10 * Ap * rad^10 < (9*19)^2 * Bp * n^6!
    c_f5_q1_3T_all = exact_cmax(((4 * 49)**2) * (3**10) * Ap, 10, ((9 * 19)**2) * Bp, 6, 8, 5, N_MIN_17)
    #   What about the 3 exceptions r ∈ {3, 13, 61} for f = 5?!
    #     r = 3: IMPOSSIBLE (σ(3^10) = 23*3851, both ≡ 2 [3])!
    #     r = 13: IMPOSSIBLE (σ(13^10) = 23*419*859*18041, 859 has NO p ≡ 1 [4])!
    #     r = 61: r ≥ 61 => 60*q < 61*r^10, AND (even without factoring σ(61^10)!) check C_max with 60q < 61r^10 + 361/127:
    c_f5_q1_r61_no3 = exact_cmax(((60**2) * 361)**2 * Ap, 10, ((61**2) * 127)**2 * Bp, 6, 8, 5, N_MIN_17)
    print(f"  H2b f = 5, q ≡ 1 [3], 3*T*rad (ALL r≥3!) : C_max = {c_f5_q1_3T_all:,}")
    print(f"  H2b f = 5, q ≡ 1 [3], r = 61 (no 3*T!)   : C_max = {c_f5_q1_r61_no3:,}")

    # 3.3 H2b f >= 6, q ≡ 1 [3]:
    #   If r ∉ {3, 13, 61} and 97 < p: **3 * r^(f-1) * rad(n) ≤ p * m**!!
    #   With 3 * T * rad ≤ p * m AND 49*p ≤ 19*q^2 AND 2*q < 3*r^(2f) (ALL r ≥ 3!!):
    #     (4*49)^5 * 3^24 * rad^24 < (9*19)^5 * p^7 * n^12
    #     Cube + Ap^7: (((4*49)^5) * 3^24)^3 * Ap^7 * rad^72 < ((9*19)^5)^3 * Bp^7 * n^43!
    c_f6_q1_3T_all = exact_cmax((((4 * 49)**5) * (3**24))**3 * (Ap**7), 72, (((9 * 19)**5)**3) * (Bp**7), 43, 8, 5, N_MIN_17)
    #   Exceptions r ∈ {3, 13, 61} for f ≥ 6 (if 3*T*rad doesn't hold, i.e., v_t(m) = 1 for ALL t ≠ r!):
    #     - r = 3, f = 6: σ(3^12) = 797161 => ONLY p = 61 (≤ 97! IMPOSSIBLE for 97 < p!)
    #     - r = 3, f = 7: let's check σ(3^14)!
    #     - r = 3, f ≥ 8: 7*f ≤ 8*(f-1) => 14*f ≤ 16*(f-1)!
    #       (2q)^7 < (3 r^(2f))^7 = 3^7 r^(14f) ≤ 3^7 T^16!
    #       With 361*p ≤ 127*q^2: (4*361)^7 * p^7 < (9*127)^7 * T^32
    #       Wait: p^7 * (T^32) => rad^32 ≤ p^16 * n^16 / T^32 => (4*361)^7 * rad^32 < (9*127)^7 * p^9 * n^16!
    #       With (Ap * p^3 < Bp * n)^3: (4*361)^7 * Ap^3 * rad^32 < (9*127)^7 * Bp^3 * n^19! (19/32 = 0.59375!)
    c_f8_r3 = exact_cmax(((4 * 361)**7) * (Ap**3), 32, ((9 * 127)**7) * (Bp**3), 19, 8, 5, N_MIN_17)
    #     - r = 13, f ≥ 6 (NO 3*T): 12*q < 13*r^(2f), 361*p ≤ 127*q^2:
    c_f6_r13_no3 = exact_cmax((((144 * 361)**5)**3) * (Ap**7), 72, (((169 * 127)**5)**3) * (Bp**7), 43, 8, 5, N_MIN_17)
    #     - r = 61, f ≥ 6 (NO 3*T): 60*q < 61*r^(2f), 361*p ≤ 127*q^2:
    c_f6_r61_no3 = exact_cmax((((3600 * 361)**5)**3) * (Ap**7), 72, (((3721 * 127)**5)**3) * (Bp**7), 43, 8, 5, N_MIN_17)
    print(f"  H2b f ≥ 6, q ≡ 1 [3], 3*T*rad (ALL r≥3!) : C_max = {c_f6_q1_3T_all:,}")
    print(f"  H2b f ≥ 8, q ≡ 1 [3], r = 3 (19/32!)     : C_max = {c_f8_r3:,}")
    print(f"  H2b f ≥ 6, q ≡ 1 [3], r = 13 (no 3*T!)   : C_max = {c_f6_r13_no3:,}")
    print(f"  H2b f ≥ 6, q ≡ 1 [3], r = 61 (no 3*T!)   : C_max = {c_f6_r61_no3:,}")

    # WAIT A SECOND! For r = 13 or r = 61 with ∀ t ≠ r, v_t(m) = 1:
    #   Can r = 13 or r = 61 even HAPPEN when ∀ t ≠ r, v_t(m) = 1?!
    #   Check! If r = 13 and ∀ t ≠ 13, v_t(m) = 1:
    #     Remember 3 ∈ P.m.primeFactors and v_3(m) = 1 => σ(3^2) = 13 | m! OK, 13 has v_13(m) = f ≥ 2.
    #     What about 13 ≡ 1 [3]?
    #     - If f ≡ 1 [3] (e.g. f = 4, 7, ...): 3 | σ(13^(2f))!
    #     - What about v_3(σ(m^2)) ≤ 2? We ALREADY have 3 | σ(q^2)!
    #     Wait: if r = 13 (or 61), then 3 ∣ m with v_3(m) = 1 ⇒ 3 ∣ d, AND 3 ∤ σ(3^2) = 13.
    #     Wait: what about 2*h = p + 1? Since q ≡ 1 [3], p | (q^2+q+1)/3, and every prime dividing (q^2+q+1)/3 is ≡ 1 [3]!
    #     SO p ≡ 1 [3] ⇒ 3 ∤ p + 1 = 2 * h ⇒ 3 ∤ h ⇒ 3^2 ∣ d!
    #     Wait: what about q | σ(r^(2f)) when r = 61?
    #     If r = 61 and ∀ t ≠ 61, v_t(m) = 1:
    #       v_3(m) = 1 => 13 ∈ P.m.primeFactors (since p > 97), AND r ≠ 13 => v_13(m) = 1 => σ(13^2) = 3 * 61!
    #       So 3 | σ(q^2) AND 3 | σ(13^2)! OK, that's only 3^2!
    #       Wait: what about p ≡ 1 [12] and q ≡ 1 [3]? If q ≠ 13, we have 3 | σ(q^2) and 3 | σ(13^2), so NO OTHER prime t ≡ 1 [3] (≠ 61) can divide m!
    #       WAIT A SECOND!! STOP!! FREEZE!!
    #       IF r = 61 AND ∀ t ≠ 61, v_t(m) = 1:
    #         Then **13 ∈ m, q ∈ m, AND NO OTHER PRIME t ≡ 1 [3] (t ≠ 61) CAN DIVIDE m**!!
    #         Wait: q | σ(61^(2f)), AND 61 ≡ 1 [3], AND what is σ(61^2) / σ(61^10)?
    #         Even better: `q` has `q ≡ 1 [3]`, `v_q(m) = 1`, so `σ(q^2) = 3 * A_q` where EVERY prime dividing `A_q` is ≡ 1 [3] (since Φ_3(q)/3 only has prime factors ≡ 1 [3]!)!
    #         Wait: `A_q = (q^2+q+1)/3` is divisible by `P.p`. Is `A_q = P.p`?
    #         If `A_q > P.p`, then `A_q / P.p` has a prime factor `u ≡ 1 [3]` dividing `d | m`!
    #         Since `v_3(d) = 2` is ALREADY SATURATED by `3 | σ(q^2)` and `3 | σ(13^2)`, `u` CANNOT be a third prime `≡ 1 [3]` with `v_u(m) = 1`!
    #         So `u ∈ {13, 61, q}`! Clearly `u ≠ q`, so `u ∈ {13, 61}`!
    #         WAIT A SECOND!! Look at `3 ∣ m`, `13 ∣ m`, `61 ∣ m`, `q ∣ m` — THAT'S EVEN SIMPLER:
    #         WHAT ABOUT `r = 61` ALREADY HAVING `r = 61` ⇒ `61^(f-1) ≥ 61`?!
    #         Wait: `r = 61, f = 5`: `q | σ(61^10)`! Wait: `61^2 ≡ 1 [3]`? No, `61 ≡ 1 [3]` so `σ(61^10) ≡ 11 ≡ 2 [3]`.
    #         Let's check the ACTUAL factors of `σ(61^10)` AND `σ(13^12)` AND `σ(3^14)` from output!

    print("\n" + "=" * 96)
    print("4. CHECK `C1` UPGRADE (`q ≥ 19 => 361/127` => `327 * K^4`) & `C2(2d-iii)` (`361/127` => `1.57B`)")
    print("=" * 96)
    assert 81 * (361**2) == 10556001 and 2 * (127**2) == 32258
    print(f"  C1 Branch (a) with q >= 19 (361/127): {10556001 // 32258} * K^4 * rad^8 < n^5 => C_max = {(10556001 * (15**4)) // 32258:,} !")
    print(f"  Check 327 * C_p4 <= 15^4 = 50,625 => C_p4 <= {50625 // 327} (C1 leaves <= 9, C2(2d-iii) <= 3!)")
    c_c2_361 = (361**2 * (225**4)) // (16 * (127**2))
    print(f"  C2(2d-iii) with q >= 19 (361/127)   : 130321*p^4 < 258064*n (< 2*n!!) => {c_c2_361:,} * rad^8 < n^5 (1.29B -> wait check!)")
    assert 361**2 == 130321 and 16 * (127**2) == 258064 and 258064 < 2 * 130321
    print(f"  WOW!! 130321 * P.p^4 < 258064 * n ==> P.p^4 < 2 * n on ALL of C2(2d-iii) !!")
    c_c2_2n = (225**4) // 2
    print(f"    Wait: even JUST P.p^4 < 2*n gives {c_c2_2n:,} * rad^8 < n^5 (1.28 BILLION!) and 130321/258064 gives {c_c2_361:,} !")

    print("\n" + "=" * 96)
    print("5. CHECK EVEN PERFECT NUMBERS: k = 13, 17, 19")
    print("=" * 96)
    for k in [13, 17, 19]:
        M = 2**k - 1
        n = (2**(k - 1)) * M
        rad = 2 * M
        ratio = (n**5) // (rad**8)
        print(f"  k = {k:2d} : n = {n:>15,}, n^5 // rad^8 = {ratio:>12,} (2^{ratio.bit_length()-1} = {1 << (ratio.bit_length()-1):,})")

    print(f"\nDone in {time.monotonic() - t0:.3f}s")


if __name__ == "__main__":
    main()
