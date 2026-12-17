#!/usr/bin/env python3
"""
Exploratory exact-arithmetic probe for Track B Task T2:
Raising GoalNoOddPerfectBelow beyond 10^15 assuming kuhnel_omega_ge_six (omega(n) >= 6).

Strictly exact integer / Fraction / SymPy arithmetic (no floating-point verdicts).
"""

from __future__ import annotations

import math
from fractions import Fraction
import sympy as sp

TARGETS = [
    ("10^15", 10**15),
    ("10^16", 10**16),
    ("10^17", 10**17),
    ("10^18", 10**18),
]


def ceil_sqrt(n: int) -> int:
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r >= n else r + 1


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def ceil_odd(x: int) -> int:
    return x if x % 2 == 1 else x + 1


def sigma_prime_pow(q: int, exp: int) -> int:
    return (q ** (exp + 1) - 1) // (q - 1)


def is_prime(n: int) -> bool:
    return sp.isprime(n)


def factor_int(n: int) -> dict[int, int]:
    return sp.factorint(n)


def smallest_valid_primes(
    count: int,
    forbidden: set[int],
    forced: set[int],
) -> list[int]:
    """Return sorted list of primes in P.m of size >= count containing `forced` and avoiding `forbidden`."""
    res = sorted(forced)
    if len(res) >= count:
        return res
    cand = 3
    while len(res) < count:
        if cand not in forbidden and cand not in forced and is_prime(cand):
            res.append(cand)
        cand += 2
    return sorted(res)


def smallest_valid_euler_p(p_min: int, excluded: set[int]) -> int:
    cand = p_min
    while True:
        if cand % 4 == 1 and cand not in excluded and is_prime(cand):
            return cand
        cand += 2


def prod_list(xs: list[int]) -> int:
    p = 1
    for x in xs:
        p *= x
    return p


def part1_and_2_baselines():
    print("=" * 80)
    print("PART 1 & 2: EXACT rad(P.m) BASELINES & k THRESHOLDS (omega>=5 vs omega>=6)")
    print("=" * 80)

    branches = [
        ("B1 (3|n, 5|n, p=5)", 5, {5, 7}, {3}, 15, 4, 5),
        ("B2 (3|n, 5|n, 17<=p) [unified]", 17, {7}, {3, 5}, 15, 4, 5),
        ("  B2a (3|n, 5|n, p=17)", 17, {7, 17}, {3, 5}, 15, 4, 5),
        ("  B2b (3|n, 5|n, 29<=p)", 29, {7}, {3, 5}, 15, 4, 5),
        ("B3 (3|n, 5∤n, 13<=p) [unified]", 13, {5}, {3}, 15, 5, 5),
        ("  B3a (3|n, 5∤n, 7|n, p=13)", 13, {5, 13}, {3, 7}, 15, 5, 5),
        ("  B3b (3|n, 5∤n, 7|n, 17<=p)", 17, {5}, {3, 7}, 15, 5, 5),
        ("  B3c (3|n, 5∤n, 7∤n, p=13)", 13, {5, 7, 13}, {3}, 15, 5, 5),
        ("  B3d (3|n, 5∤n, 7∤n, 17<=p)", 17, {5, 7}, {3}, 15, 5, 5),
        ("B4 (3∤n, 8<=omega)", 5, {3}, set(), 25, 7, 7),
    ]

    for name, p_min, forb, forced, k_base, wm5, wm6 in branches:
        ps5 = smallest_valid_primes(wm5, forb, forced)
        ps6 = smallest_valid_primes(wm6, forb, forced)
        rad5 = prod_list(ps5)
        rad6 = prod_list(ps6)
        n5_a1 = p_min * (k_base * rad5) ** 2
        n6_a1 = p_min * (k_base * rad6) ** 2
        n6_a5 = (p_min ** 5) * (k_base * rad6) ** 2

        print(f"\n[{name}]")
        print(f"  p_min={p_min}, k_base={k_base}")
        print(f"  omega>=5: rad(m) >= {rad5} = {'*'.join(map(str, ps5))}, a1 baseline = {n5_a1:,}")
        print(f"  omega>=6: rad(m) >= {rad6} = {'*'.join(map(str, ps6))}, a1 baseline = {n6_a1:,}")
        print(f"  omega>=6, alpha>=5 baseline p^5*(k_base*rad)^2 = {n6_a5:,}")
        print("  Thresholds k_min (odd) under omega>=6:")
        for label, B in TARGETS:
            k_req_a1 = max(k_base, ceil_odd(ceil_sqrt(ceil_div(B, p_min * rad6 * rad6))))
            m_req_a1 = k_req_a1 * rad6
            d_min_2m = 2 * m_req_a1
            k_req_a5 = max(k_base, ceil_odd(ceil_sqrt(ceil_div(B, (p_min**5) * rad6 * rad6))))
            print(
                f"    {label}: alpha=1(p<m) k>={k_req_a1} (m>={m_req_a1:,}, d>=2m={d_min_2m:,}); "
                f"alpha>=5 k>={k_req_a5}"
            )
    print("\n  Note: alpha=1, m < p is ALWAYS > 10^53 by dris_narrow_band_unconditional_tight.")


def part3_large_prime_and_zelinsky():
    print("\n" + "=" * 80)
    print("PART 3: large_prime_forces_n_ge, q|k DIRECT CUTOFF, & ZELINSKY P2^5, P3^6")
    print("=" * 80)

    branch_4 = [
        ("B1 (3|n, 5|n, p=5)", 5, {5, 7}, {3}, True),
        ("B2 (3|n, 5|n, 17<=p)", 17, {7}, {3, 5}, False),
        ("B3 (3|n, 5∤n, 13<=p)", 13, {5}, {3}, False),
    ]
    for name, p_min, forb, forced, p_fixed in branch_4:
        p4 = smallest_valid_primes(4, forb, forced)
        rad4 = prod_list(p4)
        ps5 = smallest_valid_primes(5, forb, forced)
        rad5 = prod_list(ps5)
        m_min_base = 15 * rad5
        coeff_m = p_min * (15 * rad4) ** 2
        # For q | k (k composite => k >= 3*q) and q >= max(p4)+2, rad(m) >= q * rad4:
        coeff_q_k = p_min * (3 * rad4) ** 2
        print(f"\n[{name}] 4-prime base={p4} (prod={rad4}), m_min_base={m_min_base:,}")
        for label, B in TARGETS:
            r_m_min = ceil_sqrt(ceil_div(B, coeff_m))
            r_p_min = ceil_div(B, m_min_base * m_min_base)
            # q^4 * coeff_q_k >= B
            q_cut_raw = int(sp.integer_nthroot(ceil_div(B, coeff_q_k) - 1, 4)[0]) + 1
            q_cut_prime = sp.nextprime(max(q_cut_raw - 1, max(p4)))
            p2_ub = int(sp.integer_nthroot(B - 1, 5)[0])
            p3_ub = int(sp.integer_nthroot(B - 1, 6)[0])
            print(
                f"  {label}: r in P.m => r >= {r_m_min} (forces n >= {coeff_m * r_m_min**2:,}); "
                f"q|k (NO sigma needed!) => q >= {q_cut_prime} (forces n >= {coeff_q_k * q_cut_prime**4:,}); "
                f"r=P.p (m>={m_min_base:,}) => r >= {r_p_min if not p_fixed else 'N/A(p=5)'}; "
                f"Zelinsky n<{label}: P2<={p2_ub}, P3<={p3_ub}"
            )


def eval_sigma_constraints_for_k(
    k: int,
    branch_id: str,
    p_fixed: int | None,
    p_min_branch: int,
    forb_n: set[int],
    forced_m_branch: set[int],
    wm_min: int,
    use_p_plus_one: bool = True,
) -> dict:
    k_fact = factor_int(k)
    k_primes = set(k_fact.keys())

    if k_primes & forb_n:
        return {"status": "invalid_branch_k"}
    if p_fixed is not None and p_fixed in k_primes:
        return {"status": "invalid_p_in_k"}
    if len(k_fact) == 1:
        q, a = next(iter(k_fact.items()))
        if a == 2:
            if q % 3 != 1 or q in (7, 13):
                return {"status": "killed_hagis_mcdaniel_cubic"}

    sigma_factors: dict[int, dict[int, int]] = {}
    total_r_val: dict[int, int] = {}
    for q, a in k_fact.items():
        eq = a + 1
        s_val = sigma_prime_pow(q, 2 * eq)
        f_s = factor_int(s_val)
        sigma_factors[q] = f_s
        for r, vr in f_s.items():
            total_r_val[r] = total_r_val.get(r, 0) + vr

    for r in total_r_val:
        if r in forb_n:
            return {"status": f"killed_forbidden_prime_{r}", "sigma_factors": sigma_factors}

    for r, vr_sum in total_r_val.items():
        guaranteed_in_m = (
            (r % 4 == 3)
            or (p_fixed is not None and r != p_fixed)
            or (branch_id == "B2" and r == 13)
        )
        if guaranteed_in_m:
            max_vr = 2 * (k_fact.get(r, 0) + 1)
            if vr_sum > max_vr:
                return {
                    "status": f"killed_valuation_r={r}_sum={vr_sum}_max={max_vr}",
                    "sigma_factors": sigma_factors,
                }

    r_in_sigma = set(total_r_val.keys())
    if p_fixed is not None:
        p_candidates = [("fixed", p_fixed)]
    else:
        p_candidates = [("other", p_min_branch)]
        for r in sorted(r_in_sigma):
            if r % 4 == 1 and r >= p_min_branch:
                if branch_id == "B2" and r == 13:
                    continue
                p_candidates.append(("sigma", r))

    best_n_lb = None
    best_detail = None

    for p_kind, p_val in p_candidates:
        vr_p = total_r_val.get(p_val, 0) if p_kind != "other" else 0
        alpha_min = 5 if vr_p >= 2 else 1

        forced_m = set(forced_m_branch) | k_primes | r_in_sigma
        forb_m = set(forb_n)

        if p_kind == "other":
            # P.p is NOT in forced_m, NOT in forb_n, and != 13 in B2
            excl_p = set(forced_m) | forb_n | ({13} if branch_id == "B2" else set())
            actual_p_lb = smallest_valid_euler_p(p_min_branch, excl_p)
        else:
            forced_m.discard(p_val)
            forb_m.add(p_val)
            actual_p_lb = p_val
            if use_p_plus_one:
                f_p1 = factor_int(p_val + 1)
                for s in f_p1:
                    if s != 2:
                        if s in forb_n:
                            forced_m = None
                            break
                        forced_m.add(s)
                if forced_m is None:
                    continue

        ps_m = smallest_valid_primes(wm_min, forb_m, forced_m)
        rad_m_lb = prod_list(ps_m)
        m_lb = k * rad_m_lb
        n_lb = (actual_p_lb ** alpha_min) * (m_lb ** 2)

        killed_1step = False
        v3_from_r1 = sum(1 for r in (forced_m - k_primes) if r % 3 == 1)
        v3_tot = total_r_val.get(3, 0) + v3_from_r1
        max_v3 = 2 * (k_fact.get(3, 0) + 1)
        if v3_tot > max_v3:
            killed_1step = True

        if not killed_1step and 7 in forb_n:
            for r in (forced_m - k_primes):
                if (r * r + r + 1) % 7 == 0:
                    killed_1step = True
                    break

        if not killed_1step:
            extra_r_primes = set()
            for r in sorted(forced_m - k_primes):
                if r <= 1000:
                    f_r2 = factor_int(r * r + r + 1)
                    for s in f_r2:
                        if s % 4 == 3 or (p_kind != "other" and s != p_val):
                            if s not in forb_n:
                                extra_r_primes.add(s)
            forced_m_1step = set(forced_m) | extra_r_primes
            if p_kind != "other":
                forced_m_1step.discard(p_val)
            else:
                excl_p1 = set(forced_m_1step) | forb_n | ({13} if branch_id == "B2" else set())
                actual_p_lb = smallest_valid_euler_p(p_min_branch, excl_p1)
            ps_m_1 = smallest_valid_primes(wm_min, forb_m, forced_m_1step)
            rad_m_lb_1 = prod_list(ps_m_1)
            m_lb_1 = k * rad_m_lb_1
            n_lb_1 = (actual_p_lb ** alpha_min) * (m_lb_1 ** 2)

            if best_n_lb is None or n_lb_1 < best_n_lb:
                best_n_lb = n_lb_1
                best_detail = {
                    "p_kind": p_kind,
                    "p_val": actual_p_lb,
                    "alpha_min": alpha_min,
                    "n_lb_0step": n_lb,
                    "n_lb_1step": n_lb_1,
                    "rad_lb_0": rad_m_lb,
                    "rad_lb_1": rad_m_lb_1,
                    "forced_m": sorted(forced_m),
                }

    if best_n_lb is None:
        return {"status": "killed_all_p_candidates_1step", "sigma_factors": sigma_factors}

    return {
        "status": "survives",
        "n_lb": best_n_lb,
        "detail": best_detail,
        "sigma_factors": sigma_factors,
    }


def part4_enumerate_k():
    print("\n" + "=" * 80)
    print("PART 4: EXHAUSTIVE COMPOSITE ODD k ENUMERATION (FIXED p_min_other + p+1)")
    print("=" * 80)

    configs = [
        ("B1 (3|n, 5|n, p=5)", "B1", 5, 5, {5, 7}, {3}, 5, 3300),
        ("B2 (3|n, 5|n, 17<=p)", "B2", None, 17, {7}, {3, 5}, 5, 6700),
        ("B3 (3|n, 5∤n, 13<=p)", "B3", None, 13, {5}, {3}, 5, 5500),
    ]

    for name, bid, p_fixed, p_min, forb, forced, wm_min, k_max in configs:
        print(f"\n--- {name}, scanning odd composite k in [15, {k_max}) ---")
        survivors_0 = {label: [] for label, _ in TARGETS}
        survivors_1 = {label: [] for label, _ in TARGETS}
        killed_counts = {}
        total_comp = 0

        for k in range(15, k_max, 2):
            if k == 9 or is_prime(k):
                continue
            res = eval_sigma_constraints_for_k(k, bid, p_fixed, p_min, forb, forced, wm_min, True)
            st = res["status"]
            if st in ("invalid_branch_k", "invalid_p_in_k"):
                continue
            total_comp += 1
            if st != "survives":
                key = st.split("_")[0] + "_" + st.split("_")[1] if "_" in st else st
                killed_counts[key] = killed_counts.get(key, 0) + 1
            else:
                n_lb_0 = res["detail"]["n_lb_0step"]
                n_lb_1 = res["detail"]["n_lb_1step"]
                for label, B in TARGETS:
                    if n_lb_0 < B:
                        survivors_0[label].append((k, n_lb_0, res["detail"]))
                    if n_lb_1 < B:
                        survivors_1[label].append((k, n_lb_1, res["detail"]))

        print(f"  Total branch-valid odd composite k < {k_max}: {total_comp}")
        print(f"  Eliminated: {sum(killed_counts.values())} {killed_counts}")
        for label, B in TARGETS:
            s0 = survivors_0[label]
            s1 = survivors_1[label]
            print(f"  Target {label}: 0-step(with p+1)={len(s0)} survivors | 1-step={len(s1)} survivors")
            for k_v, n_v, d_v in s0:
                print(
                    f"    [0step] k={k_v:4d} ({dict(factor_int(k_v))}): n_0={n_v:,}, n_1={d_v['n_lb_1step']:,}, "
                    f"p={d_v['p_val']}[{d_v['p_kind']}], a>={d_v['alpha_min']}, "
                    f"forced={d_v['forced_m']}"
                )


def part4b_structural_lean_blueprint():
    print("\n" + "=" * 80)
    print("PART 4B: STRUCTURAL BLUEPRINT FOR LEAN (B1, B2, B3)")
    print("=" * 80)
    print("\n[Key Uniform 1-Step Killers in B1/B2 (3|n, 5|n, 7∤n)]:")
    print("  Rule U1 (v_3(k) == 1 and 11 ∤ k):")
    print("    v_3(m) = 2 => sigma(3^4) = 11^2 | 2n => 11 in P.m (11%4=3).")
    print("    11 ∤ k => v_11(m) = 1 => sigma(11^2) = 133 = 7*19 | 2n => 7 | n, CONTRADICTION!")
    print("  Rule U2 in B2 (5 ∤ k and 31 ∤ k and 331 ∤ k):")
    print("    5 in P.m (5|n, p>=17). 5 ∤ k => v_5(m)=1 => sigma(5^2)=31 in P.m.")
    print("    31 ∤ k => v_31(m)=1 => sigma(31^2)=3*331 => 331 in P.m.")
    print("    331 ∤ k => v_331(m)=1 => sigma(331^2)=109893 = 7 * 15699 => 7 | n, CONTRADICTION!")
    assert (11**2 + 11 + 1) == 7 * 19
    assert (5**2 + 5 + 1) == 31
    assert (31**2 + 31 + 1) == 3 * 331
    assert (331**2 + 331 + 1) % 7 == 0
    print("  Rule U3 in B1/B2 (31 ∣ k with v_31(k) == 1): sigma(31^4) = 5 * 11 * 17351 => 11 in P.m, 17351 in P.m (17351%4=3)!")
    assert sigma_prime_pow(31, 4) == 5 * 11 * 17351
    print("  Rule U4 in B3 (3|n, 5∤n): 11 ∣ k =>")
    print("    v_11(k) == 1 => sigma(11^4) = 5 * 3221 => 5 | n, CONTRADICTION!")
    print("    v_11(k) == 2 => k=121? Hagis-McDaniel kills 11^2; or if another prime divides k, 11^2*3 = 363; sigma(11^6) = 43*45319 => 45319 in P.m!")
    assert sigma_prime_pow(11, 4) == 5 * 3221
    assert sigma_prime_pow(11, 6) == 43 * 45319

    # Check primes q < Q_cut(10^16) = 67 in B1/B2/B3 for witness prime size
    print("\n[Witnesses for prime q | k, q <= 61 (covers ALL of B <= 10^16)]:")
    for q in sp.primerange(3, 62):
        s4 = factor_int(sigma_prime_pow(q, 4))
        s6 = factor_int(sigma_prime_pow(q, 6))
        print(f"  q={q:2d}: sigma(q^4)={dict(s4)}, sigma(q^6)={dict(s6)}")


def part5_descartes_spoof():
    print("\n" + "=" * 80)
    print("PART 5: descartesSpoof VERIFICATION")
    print("=" * 80)
    N = 3**2 * 7**2 * 11**2 * 13**2 * 22021
    assert N == 198585576189
    f_N = factor_int(N)
    m_true = 3 * 7 * 11 * 13 * 19
    print(f"  N = {N:,}, true factorization = {dict(f_N)}, omega(N) = {len(f_N)}")
    print(f"  m_true = {m_true}, rad(m_true) = {m_true}, k_true = 1 < 15")
    print(f"  m_true = {m_true} < 57915 < 765765 (= 15*51051)")
    print(f"  N = {N:,} < 19,538,715,893,697 < 10^15 < 10^16 < 10^17 < 10^18")


if __name__ == "__main__":
    part1_and_2_baselines()
    part3_large_prime_and_zelinsky()
    part4_enumerate_k()
    part4b_structural_lean_blueprint()
    part5_descartes_spoof()
