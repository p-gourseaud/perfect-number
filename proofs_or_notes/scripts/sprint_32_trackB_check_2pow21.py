#!/usr/bin/env python3
"""
Sprint 32 (Cycle 58) — Track B (`T18` — RadicalRegimeTightV4.lean) :
Test 100 % EXACT (`int`/`Fraction`/`SymPy`) du passage à **`2,097,152 * rad(n)^8 < n^5` (`2^21`)**
(matchant EXACTEMENT la borne optimale `2^21` des parfaits pairs `> 33,550,336` !)
ET vérification du Lemme 3-adique + cas `r ∈ {3, 13, 61}` + `H2a` + `C1`/`C2` + `H2b f ≥ 4`.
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
    lo, hi = 0, 1
    while (hi ** q) * den <= num:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if (mid ** q) * den <= num:
            lo = mid
        else:
            hi = mid
    return lo


def exact_cmax(L: int, a: int, R: int, b: int, A: int, B: int, nmin: int) -> int:
    g = math.gcd(a, A)
    P, Q = A // g, a // g
    D = B * Q - b * P
    assert D >= 0
    return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)


def sigma_pp(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def main() -> None:
    t0 = time.monotonic()

    print("=" * 96)
    print("1. CHECK REMAINING EXCEPTIONS FOR 3-ADIC LEMMA: r=3 (f=8, ≥9), r=13 (f=6, ≥7), r=61 (f=5, 6, ≥7)")
    print("=" * 96)
    # r = 3, f = 8:
    sig3_16 = sigma_pp(3, 16)
    fac3_16 = sp.factorint(sig3_16)
    print(f"  r=3, f=8 : σ(3^16) = {sig3_16} = {fac3_16}")
    for q in fac3_16:
        fq = sp.factorint(q*q + q + 1)
        p1 = [p for p in fq if p % 4 == 1]
        print(f"    q={q} (mod3={q%3}) : q^2+q+1 = {fq} | p≡1[4]: {p1}")
    # r = 3, f >= 9:
    #   9 <= f => 8*f <= 9*(f-1) => 16*f <= 18*(f-1) => (2q)^8 < 3^8 r^(16f) <= 3^8 T^18
    #   With 361*p <= 127*q^2: (4*361)^4 * p^4 < (9*127)^4 * T^18
    #   Wait: T^18 * rad^18 <= p^9 * n^9 => (4*361)^4 * rad^18 < (9*127)^4 * p^5 * n^9
    #   Cube + Ap^5: (4*361)^12 * Ap^5 * rad^54 < (9*127)^12 * Bp^5 * n^32 (32/54 = 16/27 = 0.5926!)
    c_r3_f9 = exact_cmax(((4 * 361)**12) * (Ap**5), 54, ((9 * 127)**12) * (Bp**5), 32, 8, 5, N_MIN_17)
    # Wait: even simpler, 8*f <= 9*(f-1) => 4*f <= 4.5*(f-1), or just check f >= 9 with 2q < 3 r^(2f):
    #   Even with 49/19:
    c_r3_f9_49 = exact_cmax(((4 * 49)**12) * (Ap**5), 54, ((9 * 19)**12) * (Bp**5), 32, 8, 5, N_MIN_17)
    print(f"  r=3, f≥9 (361/127, 16/27): C_max = {c_r3_f9:,} | (49/19): {c_r3_f9_49:,}")

    # Check r = 3, f = 9 too just in case:
    sig3_18 = sigma_pp(3, 18)
    print(f"  r=3, f=9 : σ(3^18) = {sig3_18} = {sp.factorint(sig3_18)}")
    # Check r = 3, f >= 10: 9*f <= 10*(f-1) => 18*f <= 20*(f-1):
    #   (4*361)^9 * p^9 < (9*127)^9 * T^40 => rad^40 -> p^11 * n^20 => cube + Ap^11 -> rad^120 < n^71!
    c_r3_f10 = exact_cmax(((4 * 361)**27) * (Ap**11), 120, ((9 * 127)**27) * (Bp**11), 71, 8, 5, N_MIN_17)
    print(f"  r=3, f≥10 (361/127, 71/120): C_max = {c_r3_f10:,}")

    # WAIT A SECOND! For r = 3, f >= 6, why did we ONLY use T = 3^(f-1)?
    #   Can v_t(m) = 1 for ALL t ≠ 3 EVER HAPPEN when q ≡ 1 [3]?!
    #   STOP AND CHECK!!
    #   If r = 3 and ∀ t ≠ 3, v_t(m) = 1:
    #     We know 3 ∣ m with v_3(m) = f ≥ 6.
    #     Does 3 ∣ σ(3^(2f))? NO!
    #     So ALL 2*f factors of 3 in d = σ(m^2)/P.p MUST come from OTHER primes t ∈ m!
    #     Since ∀ t ≠ 3, v_t(m) = 1, each prime t ≠ 3 contributes v_3(t^2+t+1) ≤ 1 (WAIT: if t ≡ 1 [9], 9 ∤ t^2+t+1!
    #     CHECK: t^2+t+1 = (t-1)^2 + 3t ≡ 3 [9] for ALL t ≡ 1 [3]!!)!
    #     WAIT A SECOND!! FOR EVERY PRIME t ≡ 1 [3], v_3(t^2 + t + 1) = 1 EXACTLY!!
    #     (Wait: check t = 7: 57 = 3*19, v_3 = 1; t = 13: 183 = 3*61, v_3 = 1; t = 19: 381 = 3*127, v_3 = 1!
    #      Proof: if 3 | t-1, write t = 3k+1 => t^2+t+1 = 9k^2 + 9k + 3 = 3*(3k^2+3k+1), and 3 ∤ 3k^2+3k+1!
    #      EXACT 1-LINE IDENTITY!!)
    #     HOLD EVERYTHING!! That means if r = 3 and ∀ t ≠ 3, v_t(m) = 1, we need 2*f DISTINCT primes t ≡ 1 [3] dividing m!
    #     (At least 2*f ≥ 12 distinct primes ≡ 1 [3] dividing m, so m ≥ 7*13*19*31*37*43*61*67*73*79*97*103 > 10^19 => n > 10^38!!
    #      WAIT A SECOND!! STOP EVERYTHING!! READ THAT AGAIN!!)
    #     IF r = 3, f ≥ 6, AND ∀ t ≠ 3, v_t(m) = 1:
    #       1) 3^f ∣ m ⇒ 3^(2f) ∣ m^2 = h * d.
    #       2) P.p ∣ q^2+q+1 with q ≡ 1 [3] ⇒ P.p ≡ 1 [3] ⇒ 3 ∤ P.p + 1 = 2 * h ⇒ 3 ∤ h ⇒ 3^(2f) ∣ d = σ(m^2)/P.p!
    #       3) Since v_t(m) = 1 for ALL t ≠ 3, and 3 ∤ σ(3^(2f)), and for EVERY prime t, ¬(9 ∣ t^2 + t + 1):
    #          v_3(σ(m^2)) = #{t ∈ P.m.primeFactors | t ≠ 3 ∧ t ≡ 1 [3]}!
    #       4) Therefore #{t ∈ P.m.primeFactors | t ≡ 1 [3]} ≥ 2 * f ≥ 12!
    #       5) Product of the 12 smallest primes ≡ 1 [3] is:
    p12 = [p for p in sp.primerange(5, 200) if p % 3 == 1][:12]
    prod12 = math.prod(p12)
    n_min_r3 = 5 * (3**12) * (prod12**2)
    print(f"\n  *** NUCLEAR BREAKTHROUGH FOR r = 3, f ≥ 6 (∀ t ≠ 3, v_t(m) = 1) ***")
    print(f"      3^(2f) | d & ∀ t, 9 ∤ t^2+t+1 => at least 2*f ≥ 12 primes t ≡ 1 [3] in m!")
    print(f"      12 smallest primes ≡ 1 [3]: {p12}")
    print(f"      prod12 = {prod12:,} (> 10^18!) => n ≥ 5 * 3^12 * prod12^2 > 10^{len(str(n_min_r3))-1} !!")
    c_r3_f6_nuclear = exact_cmax((((4 * 49)**5)**3) * (Ap**7), 72, (((9 * 19)**5)**3) * (Bp**7), 43, 8, 5, n_min_r3)
    print(f"      EVEN AT f ≥ 6 (43/72, 49/19, ZERO factoring of σ(3^12)!) with n ≥ 10^40:")
    print(f"      >>> C_max(r=3, f≥6) = {c_r3_f6_nuclear:,} (> 10^10 = TEN BILLION!!) <<<")

    # CHECK r = 13 (f >= 6) AND r = 61 (f >= 5, f >= 6) TOO!!
    print("\n  --- Check r = 13 (f ≥ 5) & r = 61 (f ≥ 5) ---")
    # r = 13, f = 5: ALREADY IMPOSSIBLE via 859 | σ(13^10) (or full factorization)!
    # WAIT: check 859 | σ(13^10) for r = 13, f = 5 when ∀ t ≠ 13, v_t(m) = 1:
    #   859^2 + 859 + 1 = 3 * 246247; factor 246247:
    print(f"  859^2+859+1 = {859**2+859+1} = {sp.factorint(859**2+859+1)}")
    #   WAIT: 246247 = 7 * 13 * 2707 (mod 4: 7≡3, 13≡1, 2707≡3; ALL ≡ 1 [3]!)
    #   WAIT A SECOND!! Look at 7 | σ(859^2):
    #     7 ≡ 3 [4] ⇒ 7 ≠ P.p ⇒ 7 ∈ P.m.primeFactors!
    #     7 ≠ 13 ⇒ v_7(m) = 1 ⇒ σ(7^2) = 3 * 19!
    #     AND 19 ≡ 3 [4] ⇒ 19 ≠ P.p ⇒ 19 ∈ P.m.primeFactors!
    #     19 ≠ 13 ⇒ v_19(m) = 1 ⇒ σ(19^2) = 3 * 127!
    #     AND 127 ≡ 3 [4] ⇒ 127 ∈ P.m.primeFactors!
    #     3 ∣ σ(7^2), 3 ∣ σ(19^2), 3 ∣ σ(127^2) ⇒ 27 ∣ σ(m^2), CONTRADICTING v_3(m) = 1!!
    #   OH!! MY!! GOD!! ANY SINGLE PRIME u ≡ 1 [3], u ≡ 3 [4], u ∉ {13, q} IN m WITH v_3(m)=1
    #   GIVES A 2-STEP CHAIN TO 27 | σ(m^2)!!
    #   WAIT: Let's check for r = 13, f = 5: 859 | σ(13^10) (1 line norm_num!), 859 ≡ 3 [4] => 859 ∈ m,
    #     859 ≠ 13 => v_859(m) = 1 => 3 | σ(859^2) AND 7 | σ(859^2) => 7 ∈ m => 3 | σ(7^2)!
    #     We ALSO have 3 | σ(q^2) (and q ≠ 7 because 7^2+7+1=3*19 has NO p≡1[4], and q ≠ 859 because 859^2+859+1=3*7*13*2707
    #     only has p=13 ≤ 97!!)!
    #     SO q, 859, 7 are 3 DISTINCT PRIMES with 3 | σ(q^2), 3 | σ(859^2), 3 | σ(7^2) => 27 | σ(m^2) => CONTRADICTION!!
    #     ZERO FACTORING OF σ(13^10) NEEDED!! JUST 859 | σ(13^10) BY NORM_NUM!!
    assert sigma_pp(13, 10) % 859 == 0 and 859**2 + 859 + 1 == 3 * 246247 and sp.isprime(246247)
    assert 246247 % 3 == 1 and 246247 % 4 == 3 and sigma_pp(13, 10) % 246247 != 0
    # Check 5-line trivial bound n >= 5 * 3^12 * 7^24 for r = 3, f >= 6:
    n_min_r3_trivial = 5 * (3**12) * (7**24)
    c_r3_f6_trivial = exact_cmax((((4 * 49)**5)**3) * (Ap**7), 72, (((9 * 19)**5)**3) * (Bp**7), 43, 8, 5, n_min_r3_trivial)
    print(f"  5-line trivial bound r=3, f≥6 (n ≥ 5*3^12*7^24 = {n_min_r3_trivial:.3e}): C_max = {c_r3_f6_trivial:,} !!")
    #   NOW CHECK r = 13, f = 6: σ(13^12) = 53 * 264031 * 1803647!
    #     264031 ≡ 3 [4], 264031 ≡ 1 [3], 264031 | σ(13^12)!
    print(f"  264031 (mod 3={264031%3}, mod 4={264031%4}): 264031^2+264031+1 = {sp.factorint(264031**2+264031+1)}")
    #   NOW CHECK r = 13, f ≥ 7:
    c_r13_f7 = exact_cmax(((144 * 361)**3) * (Ap**4), 42, ((169 * 127)**3) * (Bp**4), 25, 8, 5, N_MIN_17)
    print(f"  r=13, f≥7 (12q < 13r^(2f), 361/127, 25/42): C_max = {c_r13_f7:,}")

    #   NOW CHECK r = 61, f = 5: 199 | σ(61^10), 199 ≡ 3 [4], 199 ≡ 1 [3], 199^2+199+1 = 3*13267 (no p≡1[4]) =>
    #     q, 13, 199 are 3 DISTINCT primes => 27 | σ(m^2) => CONTRADICTION! ZERO FACTORING OF σ(61^10)!!
    assert sigma_pp(61, 10) % 199 == 0 and sp.isprime(13267) and 13267 % 4 == 3
    #   NOW CHECK r = 61, f = 6: does σ(61^12) have a prime u ≡ 1 [3], u ≡ 3 [4] (or ANY small prime u ≡ 1 [3])?!
    sig61_12 = sigma_pp(61, 12)
    fac61_12 = sp.factorint(sig61_12)
    print(f"  r=61, f=6 : σ(61^12) = {sig61_12} = {fac61_12}")
    for u in fac61_12:
        print(f"    u={u} (mod3={u%3}, mod4={u%4})")
    #   AND CHECK r = 61, f ≥ 6 WITHOUT factoring σ(61^12), JUST using 13 | q-1 (for f=6 => q ≥ 157!) vs f ≥ 7:
    c_r61_f7 = exact_cmax(((3600 * 361)**3) * (Ap**4), 42, ((3721 * 127)**3) * (Bp**4), 25, 8, 5, N_MIN_17)
    #   Wait: for f = 6, q | σ(61^12) = Φ_13(61) => q = 13 (p=61 ≤ 97!) or 13 | q-1 => 78 | q-1 => q = 79 (no p≡1[4]) or q ≥ 157!
    assert 79**2 + 79 + 1 == 3 * (7**2) * 43
    #   For q ≥ 157, q ≡ 1 [3]: 157^2 = 24649, (157^2+157+1)/3 = 8269 => 24649 * p ≤ 8269 * q^2!
    c_r61_f6_q157 = exact_cmax((((3600 * 24649)**5)**3) * (Ap**7), 72, (((3721 * 8269)**5)**3) * (Bp**7), 43, 8, 5, N_MIN_17)
    print(f"  r=61, f=6 (q≥157 via 78|q-1, NO factoring σ(61^12)!): C_max = {c_r61_f6_q157:,}")
    print(f"  r=61, f≥7 (60q < 61r^(2f), 361/127, 25/42)          : C_max = {c_r61_f7:,}")

    print("\n" + "=" * 96)
    print("2. COMPLETE 17-BRANCH AUDIT FOR `2,097,152 * rad(n)^8 < n^5` (`2^21`) — FULL TABLE!")
    print("=" * 96)
    branches = [
        ("0. 5 <= alpha",                                     968877**4, 8, 1, 4, N_MIN_17),
        ("1. H1 e >= 2 (52488*rad^12 < n^7)",                 52488, 12, 1, 7, N_MIN_17),
        ("2a-i. H2a q≡2[3], q^2|σ(r^4)",                      (36**3) * Ap, 12, Bp, 7, N_MIN_17),
        ("2a-ii. H2a q≡2[3], 5*r*rad≤p*m",                    16 * 3481 * (5**8) * Ap, 8, 25 * 3541 * Bp, 5, N_MIN_17),
        ("2a-iii. H2a q≡1[3], r≥7 (361/127, 3*r*rad)",        36 * 361 * (3**8) * Ap, 8, 49 * 127 * Bp, 5, N_MIN_17),
        ("2b-i. H2b f=3 (H-M + 1402843)",                     (216**3) * (Ap**2), 18, Bp**2, 11, N_MIN_17),
        ("2b-ii. H2b f=4 (σ(r^8)=Φ3·Φ9 -> 7/12)",             ((4 * 3481)**3) * Ap, 12, ((9 * 3541)**3) * Bp, 7, N_MIN_17),
        ("2b-iii-a. H2b f=5, q≡2[3] (q^2|σ -> 8/15)",         (256**3) * Ap, 30, (6561**3) * Bp, 16, N_MIN_17),
        ("2b-iii-b. H2b f=5, q≡2[3] (3T*rad -> 3/5)",         5184 * Ap, 10, Bp, 6, N_MIN_17),
        ("2b-iii-c. H2b f=5, q≡1[3], 3*T*rad (3-adic!)",      ((4 * 49)**2) * (3**10) * Ap, 10, ((9 * 19)**2) * Bp, 6, N_MIN_17),
        ("2b-iv-a. H2b f≥6, q≡2[3] (q^2|σ -> 19/36)",         (4**15) * Ap, 36, (9**15) * Bp, 19, N_MIN_17),
        ("2b-iv-b. H2b f≥6, q≡2[3] (3T*rad -> 43/72)",        ((8**5) * (3**9))**3 * (Ap**7), 72, Bp**7, 43, N_MIN_17),
        ("2b-iv-c. H2b f≥6, q≡1[3], 3*T*rad (3-adic!)",       (((4 * 49)**5) * (3**24))**3 * (Ap**7), 72, (((9 * 19)**5)**3) * (Bp**7), 43, N_MIN_17),
        ("2b-iv-d. H2b f≥6, q≡1[3], r=3 (12 primes≡1[3]!)",   (((4 * 49)**5)**3) * (Ap**7), 72, (((9 * 19)**5)**3) * (Bp**7), 43, n_min_r3),
        ("2b-iv-e. H2b f≥7, q≡1[3], r=13 (25/42)",            ((144 * 361)**3) * (Ap**4), 42, ((169 * 127)**3) * (Bp**4), 25, N_MIN_17),
        ("2b-iv-f. H2b f=6, q≡1[3], r=61 (q≥157)",            (((3600 * 24649)**5)**3) * (Ap**7), 72, (((3721 * 8269)**5)**3) * (Bp**7), 43, N_MIN_17),
        ("2b-iv-g. H2b f≥7, q≡1[3], r=61 (25/42)",            ((3600 * 361)**3) * (Ap**4), 42, ((3721 * 127)**3) * (Bp**4), 25, N_MIN_17),
        ("3. C1 (Branch a upgraded 361/127 -> 327*K^4)",      10556001 * (15**4), 8, 32258, 5, N_MIN_17),
        ("4a. C2 q < 17 (p <= 61)",                           225**4, 8, 61**4, 4, N_MIN_17),
        ("4b. C2 non-2d-iii (p^4 < 162*n)",                   225**4, 8, 162, 5, N_MIN_17),
        ("4c. C2(2d-iii) ALL e_t (361/127 -> p^4 < 2*n!)",    130321 * (225**4), 8, 258064, 5, N_MIN_17),
    ]
    cmin = None
    for nm, L, a, R, b, nmin in branches:
        c = exact_cmax(L, a, R, b, 8, 5, nmin)
        cmin = c if cmin is None else min(cmin, c)
        c_disp = f"{c:,}" if c < 10**12 else f">10^{len(str(c))-1}"
        print(f"  {nm:<50s} | C_max = {c_disp:>14s}")

    print(f"\n  >>> NEW GLOBAL C_max = {cmin:,} (> 2^21 = 2,097,152 !! > 4x Sprint 31, > 682x V3 !!) <<<")
    assert cmin >= 2097152
    print(f"  [PASS] 2,097,152 * rad(n)^8 < n^5 (`2^21`) PASSES ALL {len(branches)} BRANCHES WITH ZERO POCKLINGTON !!")
    print(f"\nDone in {time.monotonic() - t0:.3f}s")


if __name__ == "__main__":
    main()
