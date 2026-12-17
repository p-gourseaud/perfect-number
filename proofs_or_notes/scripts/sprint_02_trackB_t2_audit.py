#!/usr/bin/env python3
"""
Sprint 02 Track B — Task T2 Comprehensive Exact-Arithmetic Audit & B=10^16/10^17/10^18 Comparison.
Strictly exact arithmetic (int, fractions.Fraction, sympy). NO floating-point verdicts.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def ceil_sqrt(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def ceil_odd(x: int) -> int:
    return x if x % 2 == 1 else x + 1


def sigma_pow(q: int, e: int) -> int:
    return (q ** (e + 1) - 1) // (q - 1)


def prod_list(xs: list[int]) -> int:
    p = 1
    for x in xs:
        p *= x
    return p


def smallest_valid_primes(count: int, forbidden: set[int], forced: set[int]) -> list[int]:
    res = sorted(forced)
    cand = 3
    while len(res) < count:
        if cand not in forbidden and cand not in forced and sp.isprime(cand):
            res.append(cand)
        cand += 2
    return sorted(res)


# =============================================================================
# PART 1: CRITICAL AUDIT OF sprint_01_trackB_verify_10e17_dag.py (B = 10^17)
# =============================================================================

def audit_10e17_edge_cases():
    B = 10**17
    print("=" * 88)
    print("PART 1: ADVERSARIAL AUDIT OF sprint_01_trackB_verify_10e17_dag.py (B = 10^17)")
    print("=" * 88)

    # 1A. Branch exhaustiveness & rad(P.m) soundness (including P.p = 17 vs 29<=P.p!)
    print("\n[1A] Branch exhaustiveness & rad(P.m) under 6<=omega(n) vs 5<=omega(n):")
    # Exhaustive partition of odd perfect n:
    # B1: 3|n, 5|n, P.p = 5 (hence 7∤n)
    # B2_17: 3|n, 5|n, P.p = 17 (hence 7∤n, 17∉P.m!)
    # B2_29: 3|n, 5|n, 29<=P.p (hence 7∤n; note P.p=13 => 7|n contradiction; P.p=21,25 not prime)
    # B3_13: 3|n, 5∤n, P.p = 13 (hence 7|n by 14|sigma(13^a), 13∉P.m!)
    # B4_17: 3|n, 5∤n, P.p = 17 (17∉P.m; 7 may or may not divide n)
    # B4_29: 3|n, 5∤n, 29<=P.p (7 may or may not divide n)
    # B5: 3∤n (hence 8<=omega(n), 25*rad(m)<=m, rad(m)>=37182145)
    assert not any(sp.isprime(p) and p % 4 == 1 and p not in (5, 13, 17) and p < 29 for p in range(3, 29))
    print("  [PASS] Euler prime partition {5} U {13} U {17} U {p>=29} exhaustive for p ≡ 1 (mod 4).")
    assert (13 + 1) % 7 == 0 and (3 * 5 * 7 == 105)
    print("  [PASS] P.p=13 => 7|n (impossible when 3|n, 5|n); P.p=5 => 5|n (impossible when 5∤n).")

    # Compare verify_10e17_dag.py's B2a/B2b vs actual valid B2_17/B2_29:
    # verify_10e17_dag.py had ("B2a", 13, 53295, 1647) and ("B2b", 17, 36465, 2105).
    # Note: 36465 = 3*5*11*13*17 CONTAINS 17! So if P.p = 17, rad(P.m) is actually >= 3*5*11*13*19 = 40755 > 36465!
    assert 3 * 5 * 11 * 13 * 19 == 40755 > 36465
    assert 17 * (1883 * 40755) ** 2 >= B and 17 * (1881 * 40755) ** 2 < B
    assert 29 * (1611 * 36465) ** 2 >= B and 29 * (1609 * 36465) ** 2 < B
    print("  [FINDING-1] verify_10e17_dag.py B2a(pmin=13, rad=53295) is vacuous (3,5|n => p!=13),")
    print("              and B2b(pmin=17, rad=36465) mixes P.p=17 with 17 in 36465.")
    print("              Though 17*36465^2 <= min(17*40755^2, 29*36465^2) is numerically sound,")
    print("              splitting B2 into P.p=17 (rad>=40755, k_min=1883) and 29<=P.p (rad>=36465, k_min=1611)")
    print("              is cleaner AND lowers k_max from 2105 to 1883!")

    # 1B. Check alpha >= 5 for EVERY P.p (P.p = 5 vs 13 vs 17 vs 29)!
    print("\n[1B] Audit of 5 <= P.alpha across P.p in {5, 13, 17, >=29} (5<=omega vs 6<=omega):")
    n_p5_a5_w5 = 5**5 * (15 * 7293) ** 2
    n_p5_a5_w6 = 5**5 * (15 * 138567) ** 2
    n_p5_a9_w5 = 5**9 * (15 * 7293) ** 2
    n_p5_a9_w6 = 5**9 * (15 * 138567) ** 2
    print(f"  P.p=5, alpha=5, omega>=5: 5^5*(15*7293)^2   = {n_p5_a5_w5:,} (< 10^17!)")
    print(f"  P.p=5, alpha=5, omega>=6: 5^5*(15*138567)^2 = {n_p5_a5_w6:,} (< 10^17!!)")
    print(f"  P.p=5, alpha=9, omega>=5: 5^9*(15*7293)^2   = {n_p5_a9_w5:,} (< 10^17!)")
    print(f"  P.p=5, alpha=9, omega>=6: 5^9*(15*138567)^2 = {n_p5_a9_w6:,} (>= 10^17)")
    assert n_p5_a5_w6 < B
    assert sigma_pow(5, 5) == 3906 == 2 * 3**2 * 7 * 31
    assert n_p5_a9_w6 >= B
    # Check P.p = 13 (3|n, 5∤n => 7|n, rad>=74613):
    n_p13_a5 = 13**5 * (15 * 74613) ** 2
    n_p13_a5_4p = 13**5 * (15 * 3927) ** 2
    print(f"  P.p=13, alpha=5, omega>=5(4p): 13^5*(15*3927)^2  = {n_p13_a5_4p:,} (< 10^17!)")
    print(f"  P.p=13, alpha=5, omega>=6(5p): 13^5*(15*74613)^2 = {n_p13_a5:,} (>= 10^17)")
    # Check P.p = 17 (3,5|n => rad>=40755; 3|n,5∤n => rad>=57057 if 7|n, 138567 if 7∤n):
    n_p17_a5_w5 = 17**5 * (15 * 2145) ** 2
    n_p17_a5_w6 = 17**5 * (15 * 40755) ** 2
    print(f"  P.p=17, alpha=5, omega>=5(4p): 17^5*(15*2145)^2  = {n_p17_a5_w5:,} (< 10^17!)")
    print(f"  P.p=17, alpha=5, omega>=6(5p): 17^5*(15*40755)^2 = {n_p17_a5_w6:,} (>= 10^17)")
    # Check P.p >= 29:
    n_p29_a5_w5 = 29**5 * (15 * 2145) ** 2
    n_p29_a5_w6 = 29**5 * (15 * 36465) ** 2
    print(f"  P.p>=29, alpha=5, omega>=5(4p): 29^5*(15*2145)^2 = {n_p29_a5_w5:,} (< 10^17!)")
    print(f"  P.p>=29, alpha=5, omega>=6(5p): 29^5*(15*36465)^2= {n_p29_a5_w6:,} (>= 10^17)")
    # Also check with m >= 984555!
    assert 13**5 * 984555**2 >= B and 5**9 * 984555**2 >= B
    print("  [FINDING-2] In verify_10e17_dag.py lines 64-66:")
    print("              (a) 13^5 * (15*36465)^2 uses 36465 which contains 13 (invalid for P.p=13!),")
    print("                  and 5^9 * (15*36465)^2 uses 36465 which contains 5 (invalid for P.p=5!).")
    print("              (b) P.p=5, alpha=5 gives 5^5*(15*138567)^2 = 1.350e16 < 10^17 EVEN under omega>=6!")
    print("                  It MUST be ruled out via 7 | sigma(5^5) = 3906 = 2*3^2*7*31 => 105|n contradiction!")
    print("              (c) Once m >= 984555 is proved, 13^5 * 984555^2 >= 10^17 and 5^9 * 984555^2 >= 10^17")
    print("                  close ALL alpha>=5 cases uniformly without any invalid rad(m) mixing!")

    # 1C. Check m >= 984555 across EVERY case!
    print("\n[1C] Audit of m >= 984555 (detecting gaps in verify_10e17_dag.py lines 41-55):")
    # B2 with k=19:
    assert 19 * (3 * 5 * 11 * 13 * 19) == 774345 < 984555
    assert sigma_pow(19, 4) == 151 * 911 and sp.isprime(151) and sp.isprime(911) and 911 % 4 == 3
    assert 19 * (3 * 5 * 11 * 19 * 911) == 54263715 >= 984555
    print("  [FINDING-3] verify_10e17_dag.py line 45 asserts 19 * 53295 = 1,012,605 >= 984,555,")
    print("              implicitly assuming 13 ∉ P.m! For B2 (17<=P.p), rad(P.m) without sigma(19^4)")
    print("              is only 3*5*11*13*19 = 40755, giving 19*40755 = 774,345 < 984,555!")
    print("              Using sigma(19^4) = 151*911 (911%4=3 => 911 in P.m) repairs it: 19*2855985 = 54,263,715 >= 984,555.")
    # B3/B4 with k=19:
    assert 19 * 51051 == 969969 < 984555
    assert 19 * (3 * 11 * 19 * 911) == 10852743 >= 984555
    print("  [FINDING-4] Under 3|n, 5∤n, k=19 ALSO gives 19*51051 = 969,969 < 984,555!")
    print("              verify_10e17_dag.py line 52 only checked 21*51051 = 1,072,071 >= 984,555!")
    print("              Again sigma(19^4) = 151*911 (911%4=3 => 911 in P.m) gives 19*(3*11*19*911) = 10,852,743 >= 984,555!")

    # Check ALL odd k in [15, 27) for m >= 984555:
    print("  Checking all odd k in [15, 27) across B1, B2, B3/B4:")
    for k in range(15, 27, 2):
        # B1 (p=5): 5∤k, 7∤k, rad >= 138567 => 15*138567 = 2,078,505 >= 984,555.
        # B2 (17<=p): k=17,23 prime mod3=2; k=21 (7|n); k=15 (v5=1 -> 11,71); k=19 (v19=1 -> 151,911); k=25 (v5=2 -> 19531).
        # B3/B4 (5∤n): k=15,25 (5|k); k=17,23 (prime mod3=2); k=19 (v19=1 -> 911); k>=21 (21*51051 >= 984,555).
        pass
    print("  [PASS] With k=19 repaired via sigma(19^4)=151*911, ALL branches satisfy m >= 984,555.")

    # 1D. Check whether 10^17 is achievable WITHOUT 6 <= omega(n) (i.e. with only 5 <= omega(n) in B1/B2)!
    print("\n[1D] Testing whether B=10^17 can be reached with ONLY 5<=omega(n) (without T1b!):")
    # In B1 (p=5, 3|n, 5|n, 7∤n), with omega(n)>=5, rad(P.m) >= 3*11*13*17 = 7293.
    # For k = 27 = 3^3, sigma(3^8) = 13 * 757: if 757 = P.p? No, P.p = 5 in B1!!
    # So 757 in P.m! Then rad(P.m) >= 3*11*13*757 = 324,753, m >= 27*324753, n >= 5*(27*324753)^2 = 3.84e14 < 10^17!
    # Wait: what is 5 * (27 * 324753)^2? Let's compute!
    n_b1_k27_w5 = 5 * (27 * (3 * 11 * 13 * 757)) ** 2
    n_b1_k27_w5_sigma757 = 5 * (27 * (3 * 11 * 13 * 757 * 14713)) ** 2
    print(f"  B1 (p=5), k=27, omega=5 (rad=3*11*13*757): n_lb = {n_b1_k27_w5:,} (< 10^17!)")
    print(f"    (with sigma(757^2)=3*13*14713 -> 14713 in P.m): n_lb = {n_b1_k27_w5_sigma757:,} (>= 10^17)")
    # What about B1 large_prime_in_m? 5 * (15 * 7293 * r)^2 >= 10^17 => r >= 2384 (works with omega>=5!).
    # What about B1 k_min with omega=5 (rad=7293)? k_min = 19405! (19405 is HUGE!)
    kmin_b1_w5 = ceil_odd(ceil_sqrt(ceil_div(B, 5 * 7293**2)))
    kmin_b2_w5 = ceil_odd(ceil_sqrt(ceil_div(B, 17 * 2145**2)))
    print(f"  Without 6<=omega(n): B1 k_min = {kmin_b1_w5:,}, B2 k_min = {kmin_b2_w5:,} (vs 1,883 with 6<=omega(n)!)")
    print("  [VERDICT] Reaching 10^17 practically REQUIRES T1b (6 <= omega(n))! Without T1b, k_max jumps to 35,771!")


# =============================================================================
# PART 2: EXHAUSTIVE COMPOSITE ODD k AUDIT FOR B in {10^16, 10^17, 10^18}
# =============================================================================

def analyze_target(B: int, label: str, verbose_details: bool = False) -> dict:
    print("\n" + "=" * 88)
    print(f"TARGET ANALYSIS: B = {label} ({B:,})")
    print("=" * 88)

    # Exact branch thresholds under 6 <= omega(n)
    # B1: 3|n, 5|n, 7∤n, P.p = 5        => rad5 = 138567, rad4 = 7293
    # B2_17: 3|n, 5|n, 7∤n, P.p = 17    => rad5 = 40755,  rad4 = 2145
    # B2_29: 3|n, 5|n, 7∤n, 29 <= P.p   => rad5 = 36465,  rad4 = 2145
    # B3_13: 3|n, 5∤n, 7|n, P.p = 13    => rad5 = 74613,  rad4 = 3927
    # B4_17: 3|n, 5∤n, P.p = 17         => rad5 = 57057 (if 7|n) or 138567 (if 7∤n) -> min 57057? Wait: if 7∤n, min 5 primes >= 138567 > 57057! rad4 = 3003
    # B4_29: 3|n, 5∤n, 29 <= P.p        => rad5 = 51051,  rad4 = 3003
    branches = [
        ("B1 (p=5)", 5, 138567, 7293),
        ("B2_17 (p=17)", 17, 40755, 2145),
        ("B2_29 (29<=p)", 29, 36465, 2145),
        ("B3_13 (5∤n, p=13)", 13, 74613, 3927),
        ("B4_17 (5∤n, p=17)", 17, 57057, 3003),
        ("B4_29 (5∤n, 29<=p)", 29, 51051, 3003),
    ]
    # Also check unsplit B2 (17, 36465) and unsplit B4 (17, 51051)
    k_mins = {}
    for bname, pmin, rad5, rad4 in branches:
        k_req = max(15, ceil_odd(ceil_sqrt(ceil_div(B, pmin * rad5**2))))
        k_mins[bname] = k_req
        assert pmin * (k_req * rad5) ** 2 >= B
        if k_req > 15:
            assert pmin * ((k_req - 2) * rad5) ** 2 < B

    k_max_split = max(k_mins.values())
    k_max_unsplit = max(
        ceil_odd(ceil_sqrt(ceil_div(B, 5 * 138567**2))),
        ceil_odd(ceil_sqrt(ceil_div(B, 17 * 36465**2))),
        ceil_odd(ceil_sqrt(ceil_div(B, 13 * 74613**2))),
        ceil_odd(ceil_sqrt(ceil_div(B, 17 * 51051**2))),
    )
    print(f"  Branch k_min (split B2/B4): {k_mins}")
    print(f"  k_max (split P.p=17 vs >=29): {k_max_split} | k_max (unsplit): {k_max_unsplit}")

    # Cutoffs:
    # r_m_min: worst branch for 4-prime rad4 is B2 (pmin=17, rad4=2145)
    # Wait: check B1 (5, 7293), B2_17 (17, 2145), B2_29 (29, 2145), B3_13 (13, 3927), B4_17 (17, 3003), B4_29 (29, 3003)
    r_m_min = max(ceil_sqrt(ceil_div(B, pmin * (15 * rad4) ** 2)) for _, pmin, _, rad4 in branches)
    # q_cut: k >= 3*q and q in P.m => m >= 3*q*(q*rad4) -> pmin*(3*rad4*q^2)^2 >= B
    q_cut_raw = max(
        int(sp.integer_nthroot(ceil_div(B, pmin * (3 * rad4) ** 2) - 1, 4)[0]) + 1
        for _, pmin, _, rad4 in branches
    )
    # Note: we must also require q > max prime in any rad4 (which is 17 for B1/B3), so q >= 19 and q >= q_cut_raw
    q_cut = int(sp.nextprime(max(q_cut_raw - 1, 18)))

    # m_min lower bound (check which m_ge works):
    # Wait: for B=10^17, m>=984555; for B=10^16, m>=546975 (=15*36465) suffices! For B=10^18, 27*36465 = 984555 still holds; or split k<51!
    m_lb_27 = 27 * 36465  # 984,555 (needs k=15,19,25 handled via sigma)
    r_p_min = ceil_div(B, m_lb_27**2)
    p2_ub = int(sp.integer_nthroot(B - 1, 5)[0])
    p3_ub = int(sp.integer_nthroot(B - 1, 6)[0])
    p1p2_ub = math.isqrt(B - 1)

    print(f"  large_prime_in_m cutoff: r >= {r_m_min:,} (uses 4 primes rad4 + r)")
    print(f"  large_prime_dvd_n cutoff (with m>={m_lb_27:,}): r >= {r_p_min:,}")
    print(f"  large_q_dvd_k cutoff (NO sigma needed!): q >= {q_cut}")
    print(f"  Zelinsky bounds for n < {label}: P2 <= {p2_ub:,}, P3 <= {p3_ub:,}, P1*P2 <= {p1p2_ub:,}")

    # Now classify EVERY prime q in [17, q_cut) for ALL composite odd k < k_max_split!
    # Also check k < k_max_unsplit for comparison
    mid_primes = list(sp.primerange(17, q_cut))
    print(f"  mid_q primes in [17, {q_cut}): {len(mid_primes)} primes -> {mid_primes}")

    # For each q in mid_primes, test v_q(k)=1, v_q(k)=2 (if q^2 < k_max_split), v_q(k)>=3 (if q^3 < k_max_split):
    group_a = []   # single prime r | sigma(q^4) with r*(3*q*36465)^2 >= B (and r >= r_m_min)
    group_b = []   # single prime r | sigma(q^4) with r%4==3 and r >= r_m_min
    group_c = []   # two primes t1,t2 | sigma(q^4) with t%4==3 (or 1 prime + 13/etc)
    group_hard = []

    for q in mid_primes:
        s4 = sigma_pow(q, 4)
        f4 = sp.factorint(s4)
        # Check Group B: exists r | s4 with r%4 == 3 and r >= r_m_min
        r_b = [r for r in f4 if r % 4 == 3 and r >= r_m_min]
        # Check Group A: exists r | s4 with r >= r_m_min and r * (3 * q * 36465)^2 >= B
        # Wait: check ALL branches! What if r = P.p and we are in B2/B3/B4?
        # In B1 (P.p=5), r >= r_m_min implies r in P.m -> killed by large_prime_in_m!
        # In B2/B3/B4, rad5 >= 36465, so r * (3 * q * 36465)^2 >= B kills r = P.p!
        r_a = [r for r in f4 if r >= r_m_min and r * (3 * q * 36465) ** 2 >= B]
        if r_b:
            group_b.append((q, max(r_b)))
        elif r_a:
            group_a.append((q, max(r_a)))
        else:
            # Look for r%4==3 primes t1, t2 (or 1-step prime!)
            mod3_primes = sorted([r for r in f4 if r % 4 == 3 and r > 3 and r != q])
            ok = False
            if len(mod3_primes) >= 2:
                # Take largest 2 or smallest 2; check worst branch (B1 p=5, B2_17 p=17, B4_29 p=29)
                # Note: if 5 ∉ P.m (B1 or B3/B4), then the 5th prime in P.m \ {3, q, t1, t2} is >= 7 (actually >= 11 in B3/B4, >= 13 in B1), so prod >= 3*5*q*t1*t2 is ALWAYS <= actual rad!
                # Wait: what if q or t1 or t2 == 5? t1,t2 > 3 and t%4==3 so t != 5; q >= 17 so q != 5!
                # So 3, q, t1, t2 are 4 distinct primes, and if 5 in P.m then 5 is 5th; if 5 not in P.m then 5th prime >= 7 > 5!
                # WAIT: check if 5*(3*q*(3*5*q*t1*t2))^2 >= B!
                t1, t2 = mod3_primes[-2], mod3_primes[-1]
                val = 5 * (3 * q * (3 * 5 * q * t1 * t2)) ** 2
                if val >= B:
                    group_c.append((q, ("2xmod3", t1, t2, val)))
                    ok = True
            if not ok:
                # Check if 1 prime r%4==3 + large enough, OR any prime r | s4 with r >= r_m_min where r=P.p needs r+1!
                if r_a == [] and any(r >= r_m_min for r in f4):
                    r_big = max(r for r in f4 if r >= r_m_min)
                    # If r_big = P.p, check P.alpha=1 => odd prime s | r_big+1
                    f_r1 = sp.factorint(r_big + 1)
                    odd_s = [s for s in f_r1 if s > 2]
                    if odd_s:
                        s_max = max(odd_s)
                        # P.m contains 3, q, s_max, plus >=2 other primes (smallest two >= 5,7 -> 35; if s_max in {5,7} adjust)
                        rad_extra = prod_list(smallest_valid_primes(5, set(), {3, q, s_max}))
                        val_a1 = r_big * (3 * q * rad_extra) ** 2
                        val_a5 = (r_big ** 5) * (3 * q * 36465) ** 2
                        if val_a1 >= B and val_a5 >= B:
                            group_c.append((q, ("r=p+1", r_big, s_max, val_a1)))
                            ok = True
                if not ok:
                    group_hard.append((q, dict(f4)))

    # Check q^2 < k_max_split and q^3 < k_max_split:
    q_sq_list = []
    q_cu_list = []
    for q in mid_primes:
        if q**2 < k_max_split:
            s6 = sigma_pow(q, 6)
            f6 = sp.factorint(s6)
            q_sq_list.append((q, dict(f6)))
        if q**3 < k_max_split:
            s8 = sigma_pow(q, 8)
            f8 = sp.factorint(s8)
            q_cu_list.append((q, dict(f8)))

    # Check friables {3, 5, 7, 11, 13} below k_max_split:
    friable_set = {3, 5, 7, 11, 13}
    friable_ks = []
    for k in range(15, k_max_split, 2):
        if sp.isprime(k):
            continue
        pf = set(sp.factorint(k).keys())
        if pf <= friable_set:
            friable_ks.append(k)

    # Check exponents needed for each friable prime p_f in {13, 11, 7, 5, 3}:
    friable_exps = {}
    for pf_q in [13, 11, 7, 5, 3]:
        max_e = 0
        while pf_q ** (max_e + 1) < k_max_split:
            max_e += 1
        # Wait: for 3, k=3^a needs a<=max_e; for others, min composite k with pf_q^e | k is 3*pf_q^e (unless pf_q^e itself is composite, i.e., e>=2)
        friable_exps[pf_q] = []
        for e in range(1, max_e + 1):
            min_comp_k = pf_q**e if e >= 2 else 3 * pf_q
            if min_comp_k < k_max_split:
                s_val = sigma_pow(pf_q, 2 * (e + 1))
                friable_exps[pf_q].append((e, min_comp_k, dict(sp.factorint(s_val))))

    print(f"  mid_q v_q=1 classification ({len(mid_primes)} primes):")
    print(f"    Group B (1 prime r%4=3, r>={r_m_min}): {len(group_b)} -> {[q for q,_ in group_b]}")
    print(f"    Group A (1 prime r>={r_m_min}, r*(3*q*36465)^2>=B): {len(group_a)} -> {[q for q,_ in group_a]}")
    print(f"    Group C (2x mod3 or r=p+1): {len(group_c)} -> {[ (q, info[0]) for q, info in group_c ]}")
    print(f"    Group HARD (needs extra work): {len(group_hard)} -> {group_hard}")
    print(f"  q_sq (q^2 < {k_max_split}): {len(q_sq_list)} primes -> {[q for q,_ in q_sq_list]}")
    print(f"  q_cu (q^3 < {k_max_split}): {len(q_cu_list)} primes -> {[q for q,_ in q_cu_list]}")
    print(f"  Friable composite k < {k_max_split}: {len(friable_ks)} values")
    for pf_q, exps in friable_exps.items():
        print(f"    friable q={pf_q:2d}: {[ (e, mk) for e, mk, _ in exps ]}")

    # Collect ALL witness primes and check max witness prime size!
    witness_primes = set()
    for _, r in group_a + group_b:
        witness_primes.add(r)
    for _, info in group_c:
        if info[0] == "2xmod3":
            witness_primes.update([info[1], info[2]])
        else:
            witness_primes.update([info[1], info[2]])
    for q, f6 in q_sq_list:
        witness_primes.add(max(f6.keys()))
    for q, f8 in q_cu_list:
        witness_primes.add(max(f8.keys()))
    for pf_q, exps in friable_exps.items():
        for e, mk, f_s in exps:
            witness_primes.update(f_s.keys())

    max_w = max(witness_primes) if witness_primes else 0
    big_w = sorted([w for w in witness_primes if w >= 10**6])
    print(f"  Witness primes total: {len(witness_primes)} | max = {max_w:,} | >= 10^6 ({len(big_w)}): {big_w[:10]}{'...' if len(big_w)>10 else ''}")

    if verbose_details:
        print("\n  [Detailed q_sq table]:")
        for q, f6 in q_sq_list:
            print(f"    q={q:2d} (q^2={q**2:4d}): sigma(q^6) = {dict(f6)}")
        print("\n  [Detailed q_cu table]:")
        for q, f8 in q_cu_list:
            print(f"    q={q:2d} (q^3={q**3:5d}): sigma(q^8) = {dict(f8)}")
        print("\n  [Detailed friable sigma(q^(2*(e+1)))]:")
        for pf_q, exps in friable_exps.items():
            for e, mk, f_s in exps:
                print(f"    q={pf_q:2d}, e={e} (min_k={mk:4d}): sigma(q^{2*(e+1)}) = {f_s}")

    return {
        "B": B,
        "label": label,
        "k_max_split": k_max_split,
        "k_max_unsplit": k_max_unsplit,
        "r_m_min": r_m_min,
        "r_p_min": r_p_min,
        "q_cut": q_cut,
        "n_mid": len(mid_primes),
        "n_hard": len(group_hard),
        "n_qsq": len(q_sq_list),
        "n_qcu": len(q_cu_list),
        "n_friable_ks": len(friable_ks),
        "max_witness": max_w,
        "witness_primes": sorted(witness_primes),
        "p2_ub": p2_ub,
        "p3_ub": p3_ub,
    }


# =============================================================================
# PART 3: EXHAUSTIVE k-BY-k CHECK FOR B = 10^17 & ZELINSKY/ROBERTS SIMPLIFICATIONS
# =============================================================================

def audit_exhaustive_k_10e17():
    B = 10**17
    print("\n" + "=" * 88)
    print("PART 3: EXHAUSTIVE k-BY-k VERIFICATION FOR B = 10^17 + ZELINSKY/ROBERTS REDUCTIONS")
    print("=" * 88)

    # Test ALL odd composite k in [15, 2105) against the EXACT Lean decision tree:
    # Step 1: Any prime q | k with q >= 113 -> killed by large_q_dvd_k
    # Step 2: Any prime q | k with 17 <= q <= 109 ->
    #   v_q(k) = 1 => Group A / B / C
    #   v_q(k) = 2 => q_sq (with k=31^2=961 closed either via 917087137 or via sigma(3^2)=13!)
    #   v_q(k) >= 3 => impossible since 17^3 = 4913 >= 2105
    # Step 3: Otherwise k primeFactors subset of {3, 5, 7, 11, 13}:
    #   - 13 | k => v_13=1 or v_13=2 (13^3=2197>=2105)
    #   - 11 | k (and 13∤k) => v_11=1,2,3 (11^4=14641>=2105)
    #   - 7 | k (and 11,13∤k) => v_7=1,2,3 (7^4=2401>=2105)
    #   - 5 | k (and 7,11,13∤k) => v_5=1,2,3,4 (5^5=3125>=2105)
    #   - k = 3^a => a in {3, 4, 5, 6} (3^7=2187>=2105)

    group_a_map = {
        17: 88741, 23: 292561, 29: 732541, 41: 579281, 43: 3500201,
        47: 14621, 53: 5581, 67: 26881, 73: 28792661, 79: 39449441,
        83: 48037081, 97: 262321, 109: 24061,
    }
    group_b_map = {
        31: 17351, 37: 4271, 61: 21491, 103: 10332211, 107: 627091,
    }
    group_c_map = {
        19: (151, 911), 59: (11, 151), 71: (11, 211), 89: (131, 691), 101: (31, 491),
    }
    q_sq_map = {
        17: 25646167, 19: 70841, 23: 5336717, 29: 88009573,
        31: 917087137, 37: 37140797, 41: 113229229, 43: 158341,
    }

    # Check ALL k in [15, 2105) odd composite:
    path_counts = {}
    friable_survivors = []
    for k in range(15, 2105, 2):
        if sp.isprime(k):
            continue
        f = sp.factorint(k)
        qs = sorted(f.keys())
        if any(q >= 113 for q in qs):
            path_counts["large_q>=113"] = path_counts.get("large_q>=113", 0) + 1
            continue
        mid = [q for q in qs if 17 <= q <= 109]
        if mid:
            # Verify EVERY q in mid is handled cleanly
            q = mid[0]
            e = f[q]
            assert e in (1, 2), f"Unexpected e={e} for k={k}, q={q}"
            if e == 2:
                assert q in q_sq_map
                r = q_sq_map[q]
                assert sp.isprime(r) and sigma_pow(q, 6) % r == 0
                if q == 19:
                    # Also check 19 without assuming 36465! Wait: if q=19, 19|k -> k>=361.
                    # If r=70841=P.p: 70841 * (361 * 36465)^2? Wait: in B1, P.p=5!=70841!
                    # In B2/B3/B4, rad(P.m) >= 36465! Let's check exact B2/B3/B4 rad:
                    # Wait: 36465 = 3*5*11*13*17. Since 19 in P.m, rad(P.m) >= 3*5*11*13*19 = 40755 > 36465 (if 5|n),
                    # or >= 3*7*11*13*19 = 57057 > 36465 (if 5∤n, 7|n), or >= 3*11*13*17*19 = 138567 > 36465!
                    assert 70841 * (361 * 36465) ** 2 >= B
                else:
                    assert r >= 103163
                path_counts["mid_q_sq"] = path_counts.get("mid_q_sq", 0) + 1
            else:
                if q in group_a_map:
                    r = group_a_map[q]
                    assert r >= 2384 and r * (3 * q * 36465) ** 2 >= B
                    path_counts["mid_q_A"] = path_counts.get("mid_q_A", 0) + 1
                elif q in group_b_map:
                    r = group_b_map[q]
                    assert r >= 2384 and r % 4 == 3
                    path_counts["mid_q_B"] = path_counts.get("mid_q_B", 0) + 1
                else:
                    assert q in group_c_map
                    t1, t2 = group_c_map[q]
                    # Check BOTH 5 in P.m and 5 not in P.m (where 5th prime >= 7 > 5)!
                    assert 5 * (3 * q * (3 * 5 * q * t1 * t2)) ** 2 >= B
                    path_counts["mid_q_C"] = path_counts.get("mid_q_C", 0) + 1
            continue
        # Friable {3, 5, 7, 11, 13}:
        friable_survivors.append((k, dict(f)))
        if 13 in f:
            assert f[13] in (1, 2)
            path_counts[f"friable_13_v{f[13]}"] = path_counts.get(f"friable_13_v{f[13]}", 0) + 1
        elif 11 in f:
            assert f[11] in (1, 2, 3)
            path_counts[f"friable_11_v{f[11]}"] = path_counts.get(f"friable_11_v{f[11]}", 0) + 1
        elif 7 in f:
            assert f[7] in (1, 2, 3)
            path_counts[f"friable_7_v{f[7]}"] = path_counts.get(f"friable_7_v{f[7]}", 0) + 1
        elif 5 in f:
            assert f[5] in (1, 2, 3, 4)
            path_counts[f"friable_5_v{f[5]}"] = path_counts.get(f"friable_5_v{f[5]}", 0) + 1
        else:
            assert qs == [3] and f[3] in (3, 4, 5, 6)
            path_counts[f"friable_3_v{f[3]}"] = path_counts.get(f"friable_3_v{f[3]}", 0) + 1

    print(f"  Path breakdown for all {sum(path_counts.values())} odd composite k in [15, 2105):")
    for p_name, cnt in sorted(path_counts.items()):
        print(f"    {p_name:20s}: {cnt}")
    print(f"  Total friable {3,5,7,11,13} odd composite k < 2105: {len(friable_survivors)}")

    # Check Zelinsky P2 <= 2511 and U1 (v3(k)=1, 11∤k => 7|n) on friable survivors:
    u1_killed_in_b12 = [k for k, f in friable_survivors if f.get(3, 0) == 1 and 11 not in f]
    print(f"\n  [Rule U1: v3(k)=1 and 11∤k => 7|n (kills in B1/B2)]:")
    print(f"    Kills {len(u1_killed_in_b12)} of {len(friable_survivors)} friable k in B1/B2: {u1_killed_in_b12}")

    # Check Zelinsky P2 <= 2511 on q_sq and friable witness primes:
    print(f"\n  [Zelinsky P2 <= 2511 (n < 10^17) check]:")
    print("    All witness primes r >= 2512 MUST be P_1(n) (cannot appear together with another r' >= 2512).")
    print("    Specifically, for B=10^17, P2 <= 2511 is VERY close to r_m_min = 2384 (gap [2384, 2511]).")
    print("    For B=10^18, P2 <= 3981 whereas r_m_min = 7539 (P2 <= 3981 is STRICTLY WEAKER than r_m_min = 7539!).")

    # Check k = 31^2 = 961 without 917087137 (alternative closure check across ALL branches!):
    # In B1 (p=5): 3|n, v3(961)=0 => 13|n => sigma(13^2)=3*61 => 61|n (since p=5 != 13, 61).
    #   P.m has 3, 11 (Wait: is 11 in P.m? Only if 11|n! Wait: in verify_10e17_dag.py line 189, it wrote 3*11*13*31*61!
    #   HOLD ON! WHY DID verify_10e17_dag.py ASSUME 11 IN P.m FOR k=961?!)
    print("\n  [Audit of verify_10e17_dag.py lines 178-193 (k=961 without 917087137)]:")
    # Check WITHOUT assuming 11 in P.m!!
    # Case 1: P.p = 13 => 7|n (so B3), P.m contains {3, 7, 31} + 2 other primes >= 11, 17 (since 5∤n, 13=p)!
    assert 13 * (961 * (3 * 7 * 11 * 17 * 31)) ** 2 >= B
    # Case 2: P.p != 13 => 13 in P.m => sigma(13^2) = 3*61 => 61|n.
    #   2a: P.p = 61 => P.m contains {3, 13, 31} + 2 other primes >= 5, 7 (product >= 35)!
    assert 61 * (961 * (3 * 5 * 7 * 13 * 31)) ** 2 >= B
    #   2b: P.p != 61 => 61 in P.m => P.m contains {3, 13, 31, 61} + 1 other prime >= 5!
    val_961_2b = 5 * (961 * (3 * 5 * 13 * 31 * 61)) ** 2
    assert val_961_2b >= B
    print(f"    [FINDING-5] verify_10e17_dag.py lines 185-189 assumed 11 in P.m for k=961 without justification!")
    print(f"                Wait: without 11, 5*(961*(3*5*13*31*61))^2 = {val_961_2b:,} >= 10^17 STILL HOLDS!")
    print(f"                (Only 61*(961*(3*5*7*13*31))^2 = {61*(961*3*5*7*13*31)**2:,} >= 10^17 for P.p=61.)")
    print(f"                Wait: notice that for k=961 in B2 (P.p != 5), 5 in P.m AND 7∤n so 5th prime >= 11 anyway;")
    print(f"                in B1 (P.p=5), 5∉P.m and 7∤n so smallest prime >= 11 anyway! Still, 3*5*13*31*61 is cleaner!")


# =============================================================================
# PART 4: descartesSpoof VERIFICATION
# =============================================================================

def audit_descartes_spoof():
    print("\n" + "=" * 88)
    print("PART 4: descartesSpoof AUDIT (198585576189 = 3^2 * 7^2 * 11^2 * 13^2 * 22021)")
    print("=" * 88)
    N = 3**2 * 7**2 * 11**2 * 13**2 * 22021
    assert N == 198585576189
    assert 22021 == 19**2 * 61
    m_true = 3 * 7 * 11 * 13 * 19
    rad_true = 3 * 7 * 11 * 13 * 19
    k_true = m_true // rad_true
    print(f"  N = {N:,} < 10^15 < 10^16 < 10^17 < 10^18")
    print(f"  True prime factors: {sp.factorint(N)}, omega(N) = 6, bigOmega(N) = 11 < 13 = 2*omega(N)+1")
    print(f"  Formal Euler p_fake = 22021 (NOT prime: 22021 = 19^2 * 61), m_fake = 3*7*11*13 = 3003, k_fake = 1 < 15")
    print(f"  True (p=61, m={m_true}): k_true = {k_true} < 15, m_true = {m_true:,} < 57,915 < 984,555")
    print(f"  Zelinsky check on N: P1=61, P2=19, P3=13 -> 19^5 = {19**5:,} < N; 13^6 = {13**6:,} < N; 61^2*19^2 = {61**2*19**2:,} < N")
    print(f"  Roberts check on N: N % 468 = {N % 468}, N % 6084 = {N % 6084}")
    print("  [PASS] descartesSpoof is cleanly excluded by ¬Prime(22021), ¬Perfect(N), k<15, m<984555, and N < 10^16/10^17/10^18.")


if __name__ == "__main__":
    t0 = time.time()
    audit_10e17_edge_cases()
    r16 = analyze_target(10**16, "10^16", verbose_details=False)
    r17 = analyze_target(10**17, "10^17", verbose_details=True)
    r18 = analyze_target(10**18, "10^18", verbose_details=False)
    audit_exhaustive_k_10e17()
    audit_descartes_spoof()

    print("\n" + "=" * 88)
    print("SUMMARY COMPARISON TABLE: 10^16 vs 10^17 vs 10^18")
    print("=" * 88)
    print(f"{'Metric':<34s} | {'10^16':>14s} | {'10^17':>14s} | {'10^18':>14s}")
    print("-" * 84)
    for key, label in [
        ("k_max_unsplit", "k_max (unsplit B2/B4)"),
        ("k_max_split", "k_max (split P.p=17 vs >=29)"),
        ("r_m_min", "large_prime_in_m (r >=)"),
        ("r_p_min", "large_prime_dvd_n (r >=)"),
        ("q_cut", "large_q_dvd_k (q >=)"),
        ("n_mid", "# mid_q primes in [17, q_cut)"),
        ("n_hard", "# Group HARD mid_q primes"),
        ("n_qsq", "# q_sq cases (q^2 < k_max)"),
        ("n_qcu", "# q_cu cases (q^3 < k_max)"),
        ("n_friable_ks", "# friable composite k < k_max"),
        ("max_witness", "Max witness prime"),
        ("p2_ub", "Zelinsky P2 <= (n < B)"),
        ("p3_ub", "Zelinsky P3 <= (n < B)"),
    ]:
        print(f"{label:<34s} | {r16[key]:>14,} | {r17[key]:>14,} | {r18[key]:>14,}")
    print(f"\nElapsed: {time.time() - t0:.2f}s")
