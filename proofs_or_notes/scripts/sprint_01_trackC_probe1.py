#!/usr/bin/env python3
"""
Sprint 01 - Track C Probe 1 (Verrou C: alpha = 1, p < m, omega(d) = 2, g = 1).

Uses exact integer / rational arithmetic (sympy, fractions.Fraction) only.
Read-only exploration for computational-prober.
"""

from __future__ import annotations

import math
import time
from collections import defaultdict
from fractions import Fraction

import sympy as sp


def sigma_prime_pow(q: int, exp: int) -> int:
    """Exact sigma_1(q^exp) = (q^(exp+1) - 1) // (q - 1)."""
    return (pow(q, exp + 1) - 1) // (q - 1)


def squarefree_decomposition(n: int) -> tuple[int, int]:
    """Return (s, v) with n = s * v^2 and s squarefree."""
    fac = sp.factorint(n)
    s = 1
    v = 1
    for p, a in fac.items():
        if a % 2 == 1:
            s *= p
        v *= pow(p, a // 2)
    assert s * v * v == n
    return s, v


def section_1_probe_g1() -> None:
    print("=" * 78)
    print("SECTION 1: Exploration g = 1 (P.p = sigma(q0^(2*e0)) prime, 2*e0+1 prime)")
    print("Domain: odd primes q0 <= 5000, 1 <= e0 <= 20, (2*e0+1) prime")
    print("=" * 78)

    primes_q0 = list(sp.primerange(3, 5001))
    valid_exps = [e0 for e0 in range(1, 21) if sp.isprime(2 * e0 + 1)]
    print(f"Odd primes q0 <= 5000: {len(primes_q0)}; valid e0 in [1,20] with 2e0+1 prime: {valid_exps}")

    all_hits = []          # all (q0, e0) with P.p prime
    euler_hits = []        # subset with P.p % 4 == 1 (required for odd perfect P.p)
    s1_all = []            # all hits with P.s == 1
    s1_euler = []          # euler hits with P.s == 1
    s1_small_box = []      # P.s == 1 inside q0 <= 500, 2*e0 <= 24 (e0 <= 12)

    div_counterexamples = 0

    for q0 in primes_q0:
        for e0 in valid_exps:
            d_exp = 2 * e0 + 1
            p_cand = sigma_prime_pow(q0, 2 * e0)
            if sp.isprime(p_cand):
                if q0 % d_exp == 1:
                    div_counterexamples += 1
                assert (p_cand + 1) % 2 == 0
                s, v = squarefree_decomposition((p_cand + 1) // 2)
                assert p_cand + 1 == 2 * s * v * v
                rec = {
                    "q0": q0,
                    "e0": e0,
                    "2e0+1": d_exp,
                    "p": p_cand,
                    "p_mod_4": p_cand % 4,
                    "q0_mod_4": q0 % 4,
                    "s": s,
                    "v": v,
                }
                all_hits.append(rec)
                if p_cand % 4 == 1:
                    euler_hits.append(rec)
                if s == 1:
                    s1_all.append(rec)
                    if p_cand % 4 == 1:
                        s1_euler.append(rec)
                    if q0 <= 500 and 2 * e0 <= 24:
                        s1_small_box.append(rec)

    print(f"Total prime P.p = sigma(q0^(2e0)) found: {len(all_hits)}")
    print(f"  With P.p % 4 == 1 (Euler-admissible): {len(euler_hits)}")
    print(f"  With P.p % 4 == 3 (non-Euler, e.g. q0%4==1, e0 odd): {len(all_hits) - len(euler_hits)}")
    print(f"Cases where (2*e0+1) | (q0 - 1) despite P.p prime: {div_counterexamples}")

    # Check q0 % 4 == 1 => 2 | e0 for P.p % 4 == 1
    q01_bad = [r for r in euler_hits if r["q0_mod_4"] == 1 and r["e0"] % 2 != 0]
    print(f"Euler hits (P.p % 4 == 1) with q0 % 4 == 1 and 2 !| e0: {len(q01_bad)}")

    def summarize_minima(name: str, recs: list[dict]) -> None:
        if not recs:
            print(f"  [{name}] EMPTY")
            return
        min_s = min(recs, key=lambda r: (r["s"], r["p"]))
        min_v = min(recs, key=lambda r: (r["v"], r["p"]))
        min_q0 = min(recs, key=lambda r: (r["q0"], r["e0"]))
        min_e0 = min(recs, key=lambda r: (r["e0"], r["q0"]))
        min_p = min(recs, key=lambda r: r["p"])
        print(f"  [{name}] count={len(recs)}")
        print(f"    min P.s : s={min_s['s']} (q0={min_s['q0']}, e0={min_s['e0']}, v={min_s['v']}, p={min_s['p']})")
        print(f"    min P.v : v={min_v['v']} (q0={min_v['q0']}, e0={min_v['e0']}, s={min_v['s']}, p={min_v['p']})")
        print(f"    min q0  : q0={min_q0['q0']} (e0={min_q0['e0']}, s={min_q0['s']}, v={min_q0['v']}, p={min_q0['p']})")
        print(f"    min e0  : e0={min_e0['e0']} (q0={min_e0['q0']}, s={min_e0['s']}, v={min_e0['v']}, p={min_e0['p']})")
        print(f"    min P.p : p={min_p['p']} (q0={min_p['q0']}, e0={min_p['e0']}, s={min_p['s']}, v={min_p['v']})")

    summarize_minima("ALL prime P.p", all_hits)
    summarize_minima("EULER-ADMISSIBLE P.p % 4 == 1", euler_hits)

    print(f"\nP.s == 1 in (q0 <= 500, 2*e0 <= 24): count={len(s1_small_box)}")
    for r in s1_small_box:
        print(f"  q0={r['q0']}, e0={r['e0']}, P.p={r['p']} (mod4={r['p_mod_4']}, mod16={r['p']%16}, mod48={r['p']%48}, mod144={r['p']%144}), v={r['v']}")

    print(f"\nP.s == 1 in full box (q0 <= 5000, e0 <= 20): all={len(s1_all)}, P.p%4==1={len(s1_euler)}")
    for r in s1_all:
        cond16 = (r["p"] % 16 == 1)
        cond48 = (r["p"] % 48 == 1 or r["p"] % 144 == 17)
        cond_q4 = (r["q0_mod_4"] != 1) or (r["e0"] % 8 == 0)
        print(
            f"  q0={r['q0']} (mod4={r['q0_mod_4']}), e0={r['e0']}, 2e0+1={r['2e0+1']}, "
            f"P.p={r['p']} (mod4={r['p_mod_4']}), v={r['v']} | "
            f"p%16==1:{cond16}, p%48==1|144==17:{cond48}, q0%4==1=>8|e0:{cond_q4}"
        )

    # Extra quick check: test Nagell-Ljunggren style solutions sigma(q0^(2e0)) = 2*v^2 - 1
    # specifically for P.p % 4 == 1 on extended small e0 <= 12, q0 <= 5000 (already included above!).
    # Also display top 10 smallest P.s among Euler-admissible hits:
    print("\nTop 10 smallest P.s among Euler-admissible hits (P.p % 4 == 1):")
    for r in sorted(euler_hits, key=lambda x: (x["s"], x["p"]))[:10]:
        print(f"  s={r['s']}, v={r['v']}, q0={r['q0']}, e0={r['e0']}, p={r['p']} (digits={len(str(r['p']))})")

    print("\nTop 10 smallest P.v among Euler-admissible hits (P.p % 4 == 1):")
    for r in sorted(euler_hits, key=lambda x: (x["v"], x["p"]))[:10]:
        print(f"  v={r['v']}, s={r['s']}, q0={r['q0']}, e0={r['e0']}, p={r['p']} (digits={len(str(r['p']))})")


def section_2_probe_omega_d_eq_2() -> None:
    print("\n" + "=" * 78)
    print("SECTION 2: Exploration omega(d) = 2, P.s = 1 (d = P.u^2), g = 1 (sigma(m0^2) = d)")
    print("Domain A: odd primes r <= 200, 1 <= e_r <= 6, 3 <= omega(m0)")
    print("=" * 78)

    primes_r = list(sp.primerange(3, 201))
    # Precompute sigma(r^(2*e_r)) and its prime factors for all r <= 200, 1 <= e <= 6
    by_pfset: dict[frozenset[int], list[tuple[int, int, int, dict[int, int]]]] = defaultdict(list)
    singletons: dict[int, list[tuple[int, int, int, dict[int, int]]]] = defaultdict(list)

    for r in primes_r:
        for e in range(1, 7):
            val = sigma_prime_pow(r, 2 * e)
            fac = sp.factorint(val)
            pf = frozenset(fac.keys())
            if len(pf) <= 2:
                entry = (r, e, val, fac)
                by_pfset[pf].append(entry)
                if len(pf) == 1:
                    q_only = next(iter(pf))
                    singletons[q_only].append(entry)

    print(f"Prime-power blocks (r<=200, 1<=e<=6) with omega(sigma(r^(2e))) == 1: {sum(len(v) for v in singletons.values())}")
    for q_only, entries in sorted(singletons.items()):
        for r, e, val, fac in entries:
            print(f"  singleton: r={r}, e={e}, sigma(r^(2e))={val}={q_only}^{fac[q_only]}")

    print(f"Distinct prime-factor sets of size 2 occurring as pf(sigma(r^(2e))): {len([k for k in by_pfset if len(k)==2])}")

    # Candidate pairs {q1, q2}:
    # Any m0 with omega(sigma(m0^2)) = 2 must have every prime factor r of m0 satisfying pf(sigma(r^(2e_r))) subset {q1, q2}.
    # Thus either {q1, q2} appears directly as pf(sigma(r^(2e_r))) for some (r,e), OR both {q1} and {q2} appear as singletons.
    candidate_pairs: set[frozenset[int]] = set()
    for pf in by_pfset:
        if len(pf) == 2:
            candidate_pairs.add(pf)
    singleton_primes = sorted(singletons.keys())
    for i in range(len(singleton_primes)):
        for j in range(i + 1, len(singleton_primes)):
            candidate_pairs.add(frozenset((singleton_primes[i], singleton_primes[j])))

    print(f"Total candidate pairs {{q1, q2}} to test: {len(candidate_pairs)}")

    valid_m0 = []
    for pair in sorted(candidate_pairs, key=lambda s: tuple(sorted(s))):
        q1, q2 = sorted(pair)
        # Collect all (r, e, val, fac) whose prime factors are subset of {q1, q2}
        blocks_by_r: dict[int, list[tuple[int, int, int, dict[int, int]]]] = defaultdict(list)
        for entry in by_pfset.get(pair, []):
            blocks_by_r[entry[0]].append(entry)
        for entry in singletons.get(q1, []):
            blocks_by_r[entry[0]].append(entry)
        for entry in singletons.get(q2, []):
            blocks_by_r[entry[0]].append(entry)

        distinct_rs = sorted(blocks_by_r.keys())
        if len(distinct_rs) < 3:
            continue

        # Enumerate combinations of >= 3 distinct r_i (choosing one e per r_i)
        # Check size of search space first
        combos = 1
        for r in distinct_rs:
            combos *= (1 + len(blocks_by_r[r]))
        # Use recursive backtracking to enumerate subsets of size >= 3
        def backtrack(idx: int, chosen: list[tuple[int, int, int, dict[int, int]]]) -> None:
            if idx == len(distinct_rs):
                if len(chosen) >= 3:
                    exp_q1 = sum(c[3].get(q1, 0) for c in chosen)
                    exp_q2 = sum(c[3].get(q2, 0) for c in chosen)
                    if exp_q1 >= 1 and exp_q2 >= 1:
                        m0 = 1
                        sig_m0_sq = 1
                        for r, e, val, _ in chosen:
                            m0 *= pow(r, e)
                            sig_m0_sq *= val
                        assert sig_m0_sq == pow(q1, exp_q1) * pow(q2, exp_q2)
                        valid_m0.append({
                            "m0": m0,
                            "factors": [(r, e) for r, e, _, _ in chosen],
                            "q1": q1,
                            "q2": q2,
                            "a1": exp_q1,
                            "a2": exp_q2,
                            "d": sig_m0_sq,
                            "is_square": (exp_q1 % 2 == 0 and exp_q2 % 2 == 0),
                            "lt_2m0_sq": sig_m0_sq < 2 * m0 * m0,
                        })
                return
            # skip r
            backtrack(idx + 1, chosen)
            # pick one e for r
            r = distinct_rs[idx]
            for entry in blocks_by_r[r]:
                chosen.append(entry)
                backtrack(idx + 1, chosen)
                chosen.pop()

        backtrack(0, [])

    print(f"Found m0 (r <= 200, e_r <= 6, omega(m0) >= 3) with omega(sigma(m0^2)) == 2: {len(valid_m0)}")
    for item in sorted(valid_m0, key=lambda x: x["m0"]):
        # Check generator divisibility q0^(2e0) | d with sigma(q0^(2e0)) prime
        gen_info = []
        for q0, a0 in [(item["q1"], item["a1"]), (item["q2"], item["a2"])]:
            for e0 in range(1, a0 // 2 + 1):
                p_cand = sigma_prime_pow(q0, 2 * e0)
                if sp.isprime(p_cand):
                    gen_info.append(f"q0={q0}, e0={e0}, P.p={p_cand} (mod4={p_cand%4})")
        print(
            f"  m0={item['m0']} {item['factors']}: sigma(m0^2)={item['q1']}^{item['a1']}*{item['q2']}^{item['a2']}={item['d']} | "
            f"square(s=1):{item['is_square']}, <2m0^2:{item['lt_2m0_sq']}, gen_prime_hits:{gen_info}"
        )

    # Also brute-force check ALL odd m0 <= 200000 with omega(m0) >= 3 (no bound on e_r!)
    print("\nDomain B: Exhaustive scan of all odd m0 <= 200000 with omega(m0) >= 3 (any e_r):")
    hits_B = []
    for m0 in range(105, 200001, 2):  # smallest odd with 3 prime factors is 3*5*7 = 105
        fac_m0 = sp.factorint(m0)
        if len(fac_m0) < 3:
            continue
        # Compute prime factors of sigma(m0^2) incrementally to short-circuit fast
        pf_set: set[int] = set()
        exps: dict[int, int] = defaultdict(int)
        ok = True
        sig_val = 1
        for r, e in fac_m0.items():
            val = sigma_prime_pow(r, 2 * e)
            sig_val *= val
            f_val = sp.factorint(val)
            for q, aq in f_val.items():
                pf_set.add(q)
                exps[q] += aq
            if len(pf_set) > 2:
                ok = False
                break
        if ok and len(pf_set) == 2:
            q1, q2 = sorted(pf_set)
            a1, a2 = exps[q1], exps[q2]
            hits_B.append({
                "m0": m0,
                "fac": fac_m0,
                "q1": q1,
                "q2": q2,
                "a1": a1,
                "a2": a2,
                "d": sig_val,
                "is_square": (a1 % 2 == 0 and a2 % 2 == 0),
                "lt_2m0_sq": sig_val < 2 * m0 * m0,
            })
    print(f"Total odd m0 <= 200000 with omega(m0) >= 3 and omega(sigma(m0^2)) == 2: {len(hits_B)}")
    for item in hits_B:
        print(
            f"  m0={item['m0']} {dict(item['fac'])}: sigma(m0^2)={item['q1']}^{item['a1']}*{item['q2']}^{item['a2']}={item['d']} | "
            f"square(s=1):{item['is_square']}, <2m0^2:{item['lt_2m0_sq']}"
        )


def ceil_root_exact(n: int, k: int) -> int:
    """Exact smallest integer x >= 0 such that x^k >= n."""
    lo, hi = 0, 1
    while pow(hi, k) < n:
        hi *= 2
    while lo < hi:
        mid = (lo + hi) // 2
        if pow(mid, k) >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def section_3_exact_m0_bounds() -> None:
    print("\n" + "=" * 78)
    print("SECTION 3: Exact rational/integer lower bounds on m0 for g = 1")
    print("=" * 78)

    # Known Lean bounds:
    D_MIN = 66875
    N_MIN = 19538715893697
    M_MIN = 57915

    # 1) P.index < 2 * m0^2 and 66875 <= P.index => 2 * m0^2 >= 66876 => m0^2 >= 33438
    rhs1 = Fraction(D_MIN + 1, 2)  # strict > D_MIN/2, P.index >= 66875 -> 2*m0^2 > 66875 -> 2*m0^2 >= 66876
    # Wait: P.index is odd, and 66875 is odd, so P.index >= 66875 -> 2*m0^2 >= 66876 => m0^2 >= 33438
    m0_from_index = ceil_root_exact(math.ceil(rhs1), 2)
    m0_odd_from_index = m0_from_index if m0_from_index % 2 == 1 else m0_from_index + 1
    print(f"1) From {D_MIN} <= P.index < 2*m0^2:")
    print(f"   m0^2 > {Fraction(D_MIN, 2)} (= {float(Fraction(D_MIN, 2)):.1f}), so m0^2 >= {math.ceil(rhs1)}")
    print(f"   Exact integer lower bound: m0 >= {m0_from_index} ({m0_from_index-1}^2={(m0_from_index-1)**2} < {math.ceil(rhs1)} <= {m0_from_index}^2={m0_from_index**2})")
    print(f"   With Odd m0: m0 >= {m0_odd_from_index}")

    # 2) 19538715893697 <= n < m0^6 => m0^6 >= 19538715893698
    m0_from_n = ceil_root_exact(N_MIN + 1, 6)
    m0_odd_from_n = m0_from_n if m0_from_n % 2 == 1 else m0_from_n + 1
    print(f"\n2) From {N_MIN} <= n < m0^6:")
    print(f"   m0^6 >= {N_MIN + 1}")
    print(f"   Exact integer lower bound: m0 >= {m0_from_n} ({m0_from_n-1}^6={(m0_from_n-1)**6} < {N_MIN+1} <= {m0_from_n}^6={m0_from_n**6})")
    print(f"   With Odd m0: m0 >= {m0_odd_from_n}")

    # 3) 57915 <= P.m, and for g=1: P.m = m0 * q0^e0 with q0^e0 < m0 (both odd => q0^e0 <= m0 - 2)
    # Without oddness of q0^e0 < m0: m0 * (m0 - 1) >= 57915
    m0_m_no_odd = 1
    while m0_m_no_odd * (m0_m_no_odd - 1) < M_MIN:
        m0_m_no_odd += 1
    # With both m0 and q0^e0 odd => q0^e0 <= m0 - 2 => m0 * (m0 - 2) >= 57915
    m0_m_odd = 3
    while m0_m_odd * (m0_m_odd - 2) < M_MIN:
        m0_m_odd += 2
    m0_from_sqrt_m = ceil_root_exact(M_MIN + 1, 2)
    print(f"\n3) From {M_MIN} <= P.m = m0 * q0^e0 and q0^e0 < m0:")
    print(f"   Strict m0^2 > {M_MIN} alone => m0 >= {m0_from_sqrt_m} ({m0_from_sqrt_m}^2 = {m0_from_sqrt_m**2})")
    print(f"   Using q0^e0 <= m0 - 1 => m0*(m0-1) >= {M_MIN} => m0 >= {m0_m_no_odd} ({m0_m_no_odd-1}*{m0_m_no_odd-2}={(m0_m_no_odd-1)*(m0_m_no_odd-2)} < {M_MIN} <= {m0_m_no_odd}*{m0_m_no_odd-1}={m0_m_no_odd*(m0_m_no_odd-1)})")
    print(f"   Using Odd m0 & Odd q0^e0 (q0^e0 <= m0 - 2) => m0*(m0-2) >= {M_MIN} => m0 >= {m0_m_odd} ({m0_m_odd-2}*{m0_m_odd-4}={(m0_m_odd-2)*(m0_m_odd-4)} < {M_MIN} <= {m0_m_odd}*{m0_m_odd-2}={m0_m_odd*(m0_m_odd-2)})")

    # 4) What about P.s = 1 in g = 1?
    # Note: for P.s = 1, P.u >= 3 * q0^e0 and P.v >= 3, and P.m = P.u * P.v = m0 * q0^e0,
    # Wait: that doesn't directly bound m0 from P.m alone, EXCEPT P.index = P.u^2 = sigma(m0^2) < 2 * m0^2
    # gives P.u < sqrt(2) * m0, and 3 * q0^e0 <= P.u gives 3 * q0^e0 < sqrt(2) * m0, i.e., q0^e0 < (sqrt(2)/3)*m0!
    # Let's check exact rational inequality: (3 * q0^e0)^2 <= P.u^2 = P.index < 2 * m0^2 => 9 * (q0^e0)^2 < 2 * m0^2!
    # Multiply by m0^2: 9 * P.m^2 = 9 * m0^2 * (q0^e0)^2 < 2 * m0^4 => 9 * 57915^2 < 2 * m0^4!
    rhs_s1 = Fraction(9 * M_MIN * M_MIN, 2)
    m0_s1 = ceil_root_exact(math.floor(rhs_s1) + 1, 4)
    m0_s1_odd = m0_s1 if m0_s1 % 2 == 1 else m0_s1 + 1
    print(f"\n4) Bonus if P.s = 1 as well (in g=1): 3*q0^e0 <= P.u and P.u^2 = P.index < 2*m0^2")
    print(f"   => 9 * P.m^2 = 9 * m0^2 * q0^(2e0) <= m0^2 * P.u^2 < 2 * m0^4")
    print(f"   => m0^4 > 9 * {M_MIN}^2 / 2 = {rhs_s1} (= {float(rhs_s1):.1f})")
    print(f"   => m0 >= {m0_s1} (with Odd m0: m0 >= {m0_s1_odd}; check {m0_s1-1}^4={(m0_s1-1)**4}, {m0_s1}^4={m0_s1**4})")

    best_uncond = max(m0_odd_from_index, m0_odd_from_n, m0_m_odd)
    print(f"\nSummary: Best immediate lower bound on m0 (g=1, unconditional from stated Lean bounds): m0 >= {best_uncond} (from 57915 <= P.m, Odd m0, q0^e0 <= m0 - 2)")
    print(f"         Even without Odd refinement on q0^e0: m0 >= {m0_m_no_odd} (and >= {m0_from_sqrt_m} from m0^2 > 57915)")
    print(f"         If P.s = 1 additionally: m0 >= {m0_s1_odd}")


def section_4_descartes_spoof() -> None:
    print("\n" + "=" * 78)
    print("SECTION 4: Probe on descartesSpoof (3^2 * 7^2 * 11^2 * 13^2 * 22021^1)")
    print("=" * 78)

    p_spoof = 22021
    m_factors = [3, 7, 11, 13]
    m_spoof = math.prod(m_factors)
    n_spoof = p_spoof * m_spoof * m_spoof
    assert m_spoof == 3003
    assert n_spoof == 198585576189

    print(f"p_spoof = {p_spoof}, factorization = {sp.factorint(p_spoof)} (prime? {sp.isprime(p_spoof)})")
    print(f"m_spoof = {m_spoof}, factorization = {sp.factorint(m_spoof)}")
    print(f"n_spoof = {n_spoof}, true prime factorization = {sp.factorint(n_spoof)}")

    sig_m2 = sp.divisor_sigma(m_spoof * m_spoof, 1)
    d_spoof = math.gcd(m_spoof * m_spoof, int(sig_m2))
    assert sig_m2 == p_spoof * d_spoof
    assert d_spoof == 819
    print(f"sigma(m^2) = {sig_m2} = {p_spoof} * {d_spoof}")
    print(f"d = gcd(m^2, sigma(m^2)) = {d_spoof}, factorization = {sp.factorint(d_spoof)}, omega(d) = {len(sp.factorint(d_spoof))}")

    # p + 1 = 2 * s * v^2
    assert (p_spoof + 1) % 2 == 0
    s_spoof, v_spoof = squarefree_decomposition((p_spoof + 1) // 2)
    u_spoof_sq, rem = divmod(d_spoof, s_spoof)
    assert rem == 0
    u_spoof = math.isqrt(u_spoof_sq)
    assert u_spoof * u_spoof == u_spoof_sq
    assert s_spoof * u_spoof * v_spoof == m_spoof

    print(f"p + 1 = {p_spoof + 1} = 2 * {s_spoof} * {v_spoof}^2  (P.s={s_spoof} = {sp.factorint(s_spoof)}, P.v={v_spoof})")
    print(f"d = {d_spoof} = {s_spoof} * {u_spoof}^2  (P.u={u_spoof})")
    print(f"m = P.s * P.u * P.v = {s_spoof} * {u_spoof} * {v_spoof} = {m_spoof}")

    # Formal spoof abundance: (p+1)*sigma(m^2) == 2*n
    formal_sigma_n = (p_spoof + 1) * int(sig_m2)
    print(f"Formal sigma_spoof(n) = (p+1)*sigma(m^2) = {formal_sigma_n} == 2*n ({2*n_spoof}): {formal_sigma_n == 2*n_spoof}")
    true_sigma_n = int(sp.divisor_sigma(n_spoof, 1))
    print(f"True sigma(n_spoof)   = {true_sigma_n}, ratio sigma(n)/n = {Fraction(true_sigma_n, n_spoof)} != 2")

    # Check violations:
    print("\nChecklist of violations for descartesSpoof:")
    print(f"  1) omega(d) == 2?  NO: omega(d) = {len(sp.factorint(d_spoof))} ({sorted(sp.factorint(d_spoof).keys())})")
    print(f"  2) p prime?        NO: p = {p_spoof} = 19^2 * 61")
    print("  3) Generator q0 in m.primeFactors with p | sigma(q0^(2*e0))?")
    for q in m_factors:
        sig_q2 = sigma_prime_pow(q, 2)
        print(f"     q={q}, e=1: sigma({q}^2) = {sig_q2} = {sp.factorint(sig_q2)}, p | sigma(q^2)? {sig_q2 % p_spoof == 0}")
    print("     => NO generator q0 exists: 19^2 splits across q=7 (19|57) and q=11 (19|133), while 61 comes from q=13 (61|183).")
    print("  4) g = 1 (i.e., sigma(m0^2) == d for some m0 = m / q^e)?")
    for q in m_factors:
        m0 = m_spoof // q
        sig_m0_sq = int(sp.divisor_sigma(m0 * m0, 1))
        print(f"     if q0={q}: m0={m0}, sigma(m0^2)={sig_m0_sq} = {sp.factorint(sig_m0_sq)} != d={d_spoof} (ratio {Fraction(sig_m0_sq, d_spoof)})")


if __name__ == "__main__":
    t0 = time.time()
    section_1_probe_g1()
    section_2_probe_omega_d_eq_2()
    section_3_exact_m0_bounds()
    section_4_descartes_spoof()
    print(f"\nDone in {time.time() - t0:.2f}s")
