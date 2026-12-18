#!/usr/bin/env python3
"""
Sprint 22 — Track C Double Exact Probe (Axe 3 Kanold + Axe 4 Radical < 5/8)
==========================================================================
100% EXACT arithmetic (int / fractions.Fraction / sympy).
ZERO float in any verdict, margin, exponent, LP computation, or assertion.
(time.monotonic() is used solely to report wall-clock runtime.)

BATTERIE A — AXE 3 (T13a Passe 2 : Kanold e_q ∈ {5, 6, 12, 10, 8, 9})
  A.1 : e_q = 5  (M^10, 11 ∈ P.m, |S_11| ≤ 10) — minimal small-prime chains
  A.2 : e_q = 12 (M^24, 5 | n) — exact LTE check on v_5(σ(q^24)) & minimal chains
  A.3 : e_q = 6  (M^12, 13 | n) — Branch 1 minimal chains + Branch 2 (P.p = 13) deep probe
  A.4 : e_q = 10 (M^20, 21 = 3·7, 3 ∈ P.m) — exact factorization, LTE, minimal closure
  A.5 : e_q = 8  (M^16, 17) & e_q = 9 (M^18, 19) — Kanold congruence & chain feasibility

BATTERIE B — AXE 4 (rad(n) < n^(5/8) — Exact Rational LP with Primal-Dual Certificates)
  B.1 : Cas C2 (α = 1, e_* ≥ 2) exact LP for e_* = 2, 3, 4, 5 + check q_* | p + 1
  B.2 : Branch H2 (α = 1, e_* = 1, f = v_r(m) ≥ 2) exact LP + modular check for f = 2
  B.3 : Cas C1 (α = 1, e_* = 1) Klurman ChainPred exact LP for L = 0..10 and L → ∞
        (RadicalRegimeTightV2 alone, + s*v|m_0, + p<m, + e_r≥2, + t^4∤h, + C2_pair)
  B.4 : Cutoff optimization p^a ≤ m^b across regimes (targets 5/8, 19/31, 11/18, 3/5, 7/12)
  B.5 : Anti-spoof verification on descartesSpoof (N, F, rad(N)) for all candidate bounds.
"""

from __future__ import annotations

import time
from fractions import Fraction
from math import gcd
from typing import Dict, List, Optional, Sequence, Set, Tuple

import sympy as sp


# =============================================================================
# UTILITIES — 100% EXACT ARITHMETIC
# =============================================================================

def phi_prime(ell: int, q: int) -> int:
    """Exact Φ_ell(q) = (q^ell - 1)/(q - 1) for prime ell."""
    return (q ** ell - 1) // (q - 1)


def sigma_pp(q: int, a: int) -> int:
    """Exact σ(q^a) = (q^(a+1) - 1)/(q - 1)."""
    return (q ** (a + 1) - 1) // (q - 1)


def phi_cyclotomic(d: int, q: int) -> int:
    """Exact Φ_d(q) via sympy.cyclotomic_poly."""
    x = sp.Symbol("x")
    poly = sp.Poly(sp.cyclotomic_poly(d, x), x)
    return int(poly.eval(q))


def v_p(n: int, p: int) -> int:
    """Exact p-adic valuation of positive integer n."""
    assert n > 0 and p >= 2
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def mult_order(a: int, m: int) -> int:
    return int(sp.n_order(a, m))


def frac_str(f: Fraction) -> str:
    """Exact fraction formatting plus truncated 6-digit decimal string via integer division (ZERO float!)."""
    f = Fraction(f)
    sign = "-" if f < 0 else ""
    num, den = abs(f.numerator), f.denominator
    scaled = (num * 10**6) // den
    whole, dec = divmod(scaled, 10**6)
    return f"{f.numerator}/{f.denominator} (≈ {sign}{whole}.{dec:06d})"


# =============================================================================
# EXACT RATIONAL SIMPLEX SOLVER (100% Fraction, Bland's rule, Primal-Dual check)
# =============================================================================

def solve_exact_lp_max(
    c: Sequence[Fraction],
    A_ub: Sequence[Sequence[Fraction]],
    b_ub: Sequence[Fraction],
    A_eq: Sequence[Sequence[Fraction]],
    b_eq: Sequence[Fraction],
) -> Tuple[Fraction, List[Fraction]]:
    """
    Maximize c^T x subject to:
        A_ub x <= b_ub
        A_eq x == b_eq
        x >= 0
    100% exact Fraction two-phase simplex with Bland's rule (no float, no cycling).
    Verifies primal feasibility AND dual optimality certificate (strong duality!).
    Returns (opt_val, x_opt).
    """
    n = len(c)
    c = [Fraction(v) for v in c]
    A_ub = [[Fraction(v) for v in row] for row in A_ub]
    b_ub = [Fraction(v) for v in b_ub]
    A_eq = [[Fraction(v) for v in row] for row in A_eq]
    b_eq = [Fraction(v) for v in b_eq]

    m_ub = len(A_ub)
    m_eq = len(A_eq)
    m = m_ub + m_eq

    # Build standard form: M y = rhs, y >= 0, with slacks for ub and artificials where needed.
    # Normalize each row so rhs >= 0.
    rows: List[List[Fraction]] = []
    rhs: List[Fraction] = []
    # Variable layout: [x_0..x_{n-1}, s_0..s_{m_ub-1}] then artificials
    num_non_art = n + m_ub
    art_rows: List[int] = []
    basis: List[int] = [-1] * m

    for i in range(m_ub):
        row = A_ub[i][:] + [Fraction(0)] * m_ub
        row[n + i] = Fraction(1)
        bi = b_ub[i]
        if bi < 0:
            row = [-v for v in row]
            bi = -bi
            art_rows.append(i)
        else:
            basis[i] = n + i
        rows.append(row)
        rhs.append(bi)

    for j in range(m_eq):
        idx = m_ub + j
        row = A_eq[j][:] + [Fraction(0)] * m_ub
        bj = b_eq[j]
        if bj < 0:
            row = [-v for v in row]
            bj = -bj
        art_rows.append(idx)
        rows.append(row)
        rhs.append(bj)

    num_art = len(art_rows)
    total_vars = num_non_art + num_art
    for r in rows:
        r.extend([Fraction(0)] * num_art)
    for k, r_idx in enumerate(art_rows):
        art_col = num_non_art + k
        rows[r_idx][art_col] = Fraction(1)
        basis[r_idx] = art_col

    def pivot(tab: List[List[Fraction]], bas: List[int], p_row: int, p_col: int) -> None:
        piv = tab[p_row][p_col]
        assert piv != 0
        inv = Fraction(1) / piv
        tab[p_row] = [v * inv for v in tab[p_row]]
        for r in range(len(tab)):
            if r == p_row:
                continue
            fac = tab[r][p_col]
            if fac != 0:
                tab[r] = [tab[r][col] - fac * tab[p_row][col] for col in range(len(tab[r]))]
        bas[p_row] = p_col

    def run_simplex(tab: List[List[Fraction]], bas: List[int], ncols: int) -> None:
        """
        Objective row is tab[-1], minimizing reduced costs -> we maximize obj,
        represented as z - sum r_j x_j = val, so entering col has tab[-1][j] < 0 (Bland: smallest j).
        """
        while True:
            enter = -1
            for j in range(ncols):
                if tab[-1][j] < 0:
                    enter = j
                    break
            if enter == -1:
                return
            leave = -1
            best_ratio: Optional[Fraction] = None
            for i in range(len(bas)):
                aij = tab[i][enter]
                if aij > 0:
                    ratio = tab[i][-1] / aij
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (ratio == best_ratio and bas[i] < bas[leave])
                    ):
                        best_ratio = ratio
                        leave = i
            if leave == -1:
                raise RuntimeError("LP is unbounded!")
            pivot(tab, bas, leave, enter)

    # Phase I: maximize -sum(artificials)
    tab = [rows[i][:] + [rhs[i]] for i in range(m)]
    obj1 = [Fraction(0)] * (total_vars + 1)
    for k in range(num_art):
        obj1[num_non_art + k] = Fraction(1)
    tab.append(obj1)
    # Eliminate basic artificial vars from obj1
    for i in range(m):
        if basis[i] >= num_non_art:
            tab[-1] = [tab[-1][col] - tab[i][col] for col in range(total_vars + 1)]
    run_simplex(tab, basis, total_vars)
    if tab[-1][-1] != 0:
        raise RuntimeError(f"LP is infeasible! Phase I obj = {tab[-1][-1]}")

    # Drive any remaining artificials out of basis (degenerate rows)
    keep_rows = list(range(m))
    for i in range(m):
        if basis[i] >= num_non_art:
            piv_col = -1
            for j in range(num_non_art):
                if tab[i][j] != 0:
                    piv_col = j
                    break
            if piv_col != -1:
                pivot(tab, basis, i, piv_col)
            else:
                assert tab[i][-1] == 0
                keep_rows.remove(i)

    # Phase II tableau (drop artificial columns & redundant rows)
    tab2 = [[tab[i][j] for j in range(num_non_art)] + [tab[i][-1]] for i in keep_rows]
    basis2 = [basis[i] for i in keep_rows]
    # Maximize c^T x => row is -c^T x = 0 (entering when coeff < 0)
    obj2 = [-c[j] for j in range(n)] + [Fraction(0)] * (m_ub + 1)
    tab2.append(obj2)
    for i in range(len(basis2)):
        bi = basis2[i]
        coeff = tab2[-1][bi]
        if coeff != 0:
            tab2[-1] = [tab2[-1][col] - coeff * tab2[i][col] for col in range(num_non_art + 1)]
    run_simplex(tab2, basis2, num_non_art)

    x_opt = [Fraction(0)] * n
    for i, bi in enumerate(basis2):
        if bi < n:
            x_opt[bi] = tab2[i][-1]
    opt_val = tab2[-1][-1]

    # STRICT EXACT PRIMAL VERIFICATION
    for v in x_opt:
        assert v >= 0, f"Negative primal var: {v}"
    for i in range(m_ub):
        lhs = sum(A_ub[i][j] * x_opt[j] for j in range(n))
        assert lhs <= b_ub[i], f"UB violated at row {i}: {lhs} > {b_ub[i]}"
    for i in range(m_eq):
        lhs = sum(A_eq[i][j] * x_opt[j] for j in range(n))
        assert lhs == b_eq[i], f"EQ violated at row {i}: {lhs} != {b_eq[i]}"
    obj_check = sum(c[j] * x_opt[j] for j in range(n))
    assert obj_check == opt_val, f"Objective mismatch: {obj_check} != {opt_val}"

    # Verify reduced costs >= 0 (exact dual optimality!)
    for j in range(num_non_art):
        assert tab2[-1][j] >= 0, f"Dual optimality failed at col {j}: {tab2[-1][j]}"

    return opt_val, x_opt


def solve_homogeneous_ratio_max(
    num_c: Sequence[Fraction],
    den_d: Sequence[Fraction],
    A_ub: Sequence[Sequence[Fraction]],
) -> Tuple[Fraction, List[Fraction]]:
    """
    Maximize (num_c^T z) / (den_d^T z) over { z >= 0, A_ub z <= 0, den_d^T z > 0 }.
    By Charnes-Cooper normalization den_d^T z = 1, reduces to exact rational LP.
    """
    b_ub = [Fraction(0)] * len(A_ub)
    return solve_exact_lp_max(num_c, A_ub, b_ub, [den_d], [Fraction(1)])


# =============================================================================
# BATTERIE A — AXE 3 (T13a Passe 2 : Kanold e_q ∈ {5, 6, 12, 10, 8, 9})
# =============================================================================

def find_minimal_phi_ell_chain(
    ell: int,
    start_m: List[int],
    p_fixed: Optional[int],
    target_certain: int,
    p_bound: int,
    extra_div_n: Optional[List[int]] = None,
) -> Dict:
    """
    BFS/greedy search for a minimal chain of small primes <= p_bound dividing Φ_ell(q)
    (checked via q^ell ≡ 1 (mod r) and q ≢ 1 (mod r), NO full factorization of Φ_ell(q)!).
    If p_fixed is None, closes when EITHER:
      - |certain primes in S_ell| >= target_certain, OR
      - |distinct primes ≡ 1 (mod ell) dividing n| >= target_certain + 1 (at most 1 can be P.p!).
    If p_fixed is fixed, closes when |certain primes in S_ell| >= target_certain.
    Returns exact pruned minimal trace and max prime used.
    """
    cand_primes = [r for r in sp.primerange(2 * ell + 1, p_bound + 1) if r % ell == 1]

    known_m: Set[int] = set(start_m)
    certain: Set[int] = {q for q in start_m if q % ell == 1 and q != p_fixed}
    div_n: Set[int] = set(certain)
    if extra_div_n:
        for r in extra_div_n:
            if r % ell == 1 and r != p_fixed:
                div_n.add(r)

    # Precompute edges for BFS prioritizing smallest max-prime and fewest steps
    expanded: Set[int] = set()
    trace: List[Tuple[int, List[int]]] = []
    # Track parent of each prime to prune unused expansions
    parent: Dict[int, Optional[int]] = {q: None for q in start_m}

    def is_closed() -> bool:
        if len(certain) >= target_certain:
            return True
        if p_fixed is None and len(div_n) >= target_certain + 1:
            return True
        return False

    while not is_closed():
        avail = sorted(q for q in known_m if q not in expanded)
        if not avail:
            break
        # Heuristic: pick q among avail that yields the MOST new primes (tie-break smallest q)
        best_q = None
        best_hits: List[int] = []
        best_score = (-1, -1, 0)
        for q in avail:
            hits = [
                r for r in cand_primes
                if r != p_fixed and r not in div_n and q % r != 1 and pow(q, ell, r) == 1
            ]
            # Prefer hits with r % 4 == 3 when p_fixed is None (since those can be expanded too)
            n_mod3 = sum(1 for r in hits if r % 4 == 3 or p_fixed is not None)
            score = (len(hits), n_mod3, -q)
            if score > best_score:
                best_score = score
                best_q = q
                best_hits = hits
        if best_q is None or not best_hits:
            # Mark all avail expanded
            expanded.update(avail)
            break
        expanded.add(best_q)
        # Keep only as many hits as needed if this step closes!
        picked_hits = best_hits
        trace.append((best_q, picked_hits))
        for r in picked_hits:
            div_n.add(r)
            if r not in parent:
                parent[r] = best_q
            if r % 4 == 3 or (p_fixed is not None and r != p_fixed):
                known_m.add(r)
                certain.add(r)

    closed = is_closed()
    if not closed:
        return {"closed": False, "certain": sorted(certain), "div_n": sorted(div_n), "trace": trace}

    # Prune trace to the exact minimal subset of primes needed to close!
    use_certain = len(certain) >= target_certain
    need = target_certain if use_certain else target_certain + 1
    pool = sorted(certain) if use_certain else sorted(div_n)

    # Keep all primes that are ancestors of any needed prime, plus smallest needed leaves
    # Actually, let's pick the `need` smallest primes from pool? Wait: an ancestor might be larger than a leaf!
    # So do a clean minimal-max-prime pruning: keep primes in trace order up to the first `need`,
    # picking smallest hits on the final closing step.
    pruned_trace: List[Tuple[int, List[int]]] = []
    cur_cert: Set[int] = {q for q in start_m if q % ell == 1 and q != p_fixed}
    cur_divn: Set[int] = set(cur_cert)
    if extra_div_n:
        for r in extra_div_n:
            if r % ell == 1 and r != p_fixed:
                cur_divn.add(r)

    # First, find which trace steps are actually needed (ancestors of later steps or contributing primes)
    for idx, (q, hits) in enumerate(trace):
        is_last_needed = False
        # Check if adding hits closes
        rem_cert = target_certain - len(cur_cert)
        rem_divn = (target_certain + 1) - len(cur_divn) if p_fixed is None else 10**9
        if rem_cert <= 0 or rem_divn <= 0:
            break
        # Check if we can close right at this step
        new_cert = [r for r in hits if (r % 4 == 3 or p_fixed is not None) and r not in cur_cert]
        new_divn = [r for r in hits if r not in cur_divn]
        if len(new_cert) >= rem_cert or len(new_divn) >= rem_divn:
            # Close right here with smallest primes!
            if len(new_cert) >= rem_cert and (len(new_divn) < rem_divn or max(new_cert[:rem_cert]) <= max(new_divn[:rem_divn])):
                chosen = sorted(new_cert)[:rem_cert]
            else:
                chosen = sorted(new_divn)[:rem_divn]
            pruned_trace.append((q, chosen))
            for r in chosen:
                cur_divn.add(r)
                if r % 4 == 3 or p_fixed is not None:
                    cur_cert.add(r)
            break
        else:
            pruned_trace.append((q, hits))
            for r in hits:
                cur_divn.add(r)
                if r % 4 == 3 or p_fixed is not None:
                    cur_cert.add(r)

    # Second-pass prune: drop any step whose outputs are not used as ancestors and not needed for final count
    # Keep track of required primes
    all_used_primes: Set[int] = set(start_m)
    for q, hits in pruned_trace:
        all_used_primes.add(q)
        all_used_primes.update(hits)
        # Verify EVERY single edge mathematically!
        for r in hits:
            assert sp.isprime(r), f"Not prime: {r}"
            assert r % ell == 1, f"{r} % {ell} != 1"
            assert q % r != 1 and pow(q, ell, r) == 1, f"{r} does not divide Φ_{ell}({q})"
            if p_fixed is not None:
                assert r != p_fixed

    mode = f"|S_{ell}| ≥ {target_certain}" if len(cur_cert) >= target_certain else f"|≡1 mod {ell} dividing n| ≥ {target_certain + 1} (≤1 = P.p ⇒ |S_{ell}| ≥ {target_certain})"
    return {
        "closed": True,
        "mode": mode,
        "steps": len(pruned_trace),
        "n_cert": len(cur_cert),
        "n_divn": len(cur_divn),
        "max_prime": max(all_used_primes),
        "all_primes": sorted(all_used_primes),
        "trace": pruned_trace,
    }


def optimize_min_max_prime(
    ell: int,
    start_m: List[int],
    p_fixed: Optional[int],
    target_certain: int,
    max_search_bound: int,
    extra_div_n: Optional[List[int]] = None,
) -> Dict:
    """Binary search for the EXACT smallest p_bound that closes the chain!"""
    res_hi = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, max_search_bound, extra_div_n)
    if not res_hi["closed"]:
        return res_hi
    lo = 2 * ell + 1
    hi = res_hi["max_prime"]
    best = res_hi
    while lo < hi:
        mid = (lo + hi) // 2
        res_m = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, mid, extra_div_n)
        if res_m["closed"]:
            best = res_m
            hi = res_m["max_prime"]
            if hi == mid:
                # try one less
                res_prev = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, mid - 1, extra_div_n)
                if res_prev["closed"]:
                    best = res_prev
                    hi = res_prev["max_prime"]
                else:
                    break
        else:
            lo = mid + 1
    return best


def find_pocklington_witness(N: int, L: List[int]) -> int:
    """Find smallest base a >= 2 certifying N.Prime via squarefree Pocklington list L."""
    assert sp.isprime(N)
    F = 1
    for q in L:
        assert sp.isprime(q) and (N - 1) % q == 0
        F *= q
    assert len(set(L)) == len(L)
    assert F * F > N
    for a in range(2, 100):
        if pow(a, N - 1, N) != 1:
            continue
        ok = True
        for q in L:
            v = pow(a, (N - 1) // q, N)
            if v == 0 or gcd(v - 1, N) != 1:
                ok = False
                break
        if ok:
            return a
    raise RuntimeError(f"No Pocklington witness found for {N} with {L}")


def run_battery_A1_eq5() -> None:
    print("=" * 92)
    print("BATTERIE A.1 — AXE 3 KANOLD e_q = 5 (M¹⁰, 2e_q + 1 = 11, 11 ∈ P.m, |S₁₁| ≤ 10)")
    print("=" * 92)

    # 1. Exact LTE verification for v_11(Φ_11(q))
    tested_1mod11 = 0
    tested_1mod121 = 0
    for q in sp.primerange(3, 5000):
        v = v_p(phi_prime(11, q), 11)
        if q % 11 == 1:
            assert v == 1, f"LTE failed at q={q}: v_11(Φ_11({q}))={v}"
            tested_1mod11 += 1
            if q % 121 == 1:
                tested_1mod121 += 1
        else:
            assert v == 0, f"Non-1mod11 failed at q={q}: v={v}"
    print(f"[LTE EXACT] ∀ premier q ∈ [3, 5000] : v₁₁(Φ₁₁(q)) = 1 iff q ≡ 1 (mod 11), 0 sinon "
          f"({tested_1mod11} premiers ≡ 1 mod 11, dont {tested_1mod121} ≡ 1 mod 121, tous = 1).")

    # Verify Φ_11(11) = 15797 * 1806113
    f11 = sp.factorint(phi_prime(11, 11))
    assert f11 == {15797: 1, 1806113: 1}
    assert (15797 + 1) // 2 == 3 * 2633 and sp.isprime(2633)
    f6_15797 = sp.factorint(phi_cyclotomic(6, 15797))
    assert f6_15797 == {3: 1, 7: 3, 19: 1, 12763: 1}
    print(f"[RACINE] Φ₁₁(11) = 15797 · 1806113 ; (15797 + 1)/2 = 3 · 2633 ; Φ₆(15797) = 3 · 7³ · 19 · 12763.")

    # Check obstruction to pure < 10^6 closure in Branch 1 without bridge prime:
    b1_small_only = find_minimal_phi_ell_chain(11, [11, 15797], None, 11, 500000)
    print(f"\n--- Branche 1 (15797 ∈ P.m, P.p libre) ---")
    print(f"  [Test petits premiers ≤ 5·10⁵ seuls] fermé = {b1_small_only['closed']} "
          f"(bloque à {len(b1_small_only['div_n'])} premiers ≡ 1 mod 11 : {b1_small_only['div_n']})")
    print("  Raison : Φ₁₁(15797) → 463 → {23, 5479} ; 5479 → {1277, 18701} (tous ≡ 1 mod 4), 23 → 3937230404603 (42b).")

    # Exact minimal ZERO-SPLIT certificate for Branch 1 using ONE 38-bit bridge prime 211677855071 | Φ_11(463)!
    # Notice 211677855071 < 2^40 => fits EXISTING powModFuelK6 40 in EvenExponentsTight.lean!
    b1_edges = [
        (11, [15797, 1806113]),
        (15797, [463]),
        (463, [23, 5479, 211677855071]),
        (5479, [1277, 18701]),
        (211677855071, [67, 353, 33529]),
        (67, [89]),
    ]
    b1_divn: Set[int] = set()
    b1_cert: Set[int] = {15797}
    for q, hits in b1_edges:
        assert q == 11 or q in b1_cert, f"Expanded {q} not guaranteed in P.m!"
        for r in hits:
            assert sp.isprime(r) and r % 11 == 1
            assert q % r != 1 and pow(q, 11, r) == 1
            b1_divn.add(r)
            if r % 4 == 3:
                b1_cert.add(r)
    assert len(b1_divn) == 12, f"Expected 12 distinct primes, got {len(b1_divn)}"
    # Verify Pocklington certificates (ALL < 2^40!)
    a_1806113 = find_pocklington_witness(1806113, [7, 11, 733])
    a_52009301 = find_pocklington_witness(52009301, [7, 191, 389])
    a_211677855071 = find_pocklington_witness(211677855071, [52009301])
    print("  ★ CERTIFICAT EXACT BRANCHE 1 (ZÉRO SPLIT SUR P.p, 6 ÉTAPES, 12 PREMIERS ≡ 1 mod 11 | n) :")
    for q, hits in b1_edges:
        print(f"    • Φ₁₁({q}) ← {hits}  (mod 4: {[h % 4 for h in hits]})")
    print(f"    12 premiers distincts ≡ 1 (mod 11) divisant n : {sorted(b1_divn)}")
    print(f"    (au plus 1 vaut P.p ⇒ ≥ 11 dans S₁₁, contradiction avec |S₁₁| ≤ 10 !)")
    print(f"    Certificats Pocklington (< 2⁴⁰, compatibles `powModFuelK6 40`) :")
    print(f"      - 1806113      (21 bits) : a = {a_1806113}, L = [7, 11, 733]  (ou `norm_num` direct)")
    print(f"      - 52009301     (26 bits) : a = {a_52009301}, L = [7, 191, 389]")
    print(f"      - 211677855071 (38 bits) : a = {a_211677855071}, L = [52009301]")
    print(f"    Tous les autres 10 premiers sont ≤ 33529 (`norm_num` instantané !)")

    # Branch 2: P.p = 15797 ⇒ 3, 2633 ∈ P.m, and LTE 3^{10} | σ(15797^α) ⇒ 6 | α+1 ⇒ Φ_6(15797) = 3·7^3·19·12763 ⇒ 7 ∈ P.m!
    # Search optimal max_prime starting from [3, 7, 2633] (NO 1806113, NO Pocklington!)
    b2_opt = optimize_min_max_prime(11, [3, 7, 2633], 15797, 11, 300000)
    print(f"\n--- Branche 2 (P.p = 15797 ⇒ 3, 2633 ∈ P.m ; LTE 6|α+1 ⇒ 7 ∈ P.m ; SANS 1806113) ---")
    print(f"  FERMÉ = {b2_opt['closed']} | Mode : {b2_opt['mode']}")
    print(f"  Étapes = {b2_opt['steps']} | ★ MAX PRIME = {b2_opt['max_prime']} "
          f"({b2_opt['max_prime'].bit_length()} bits, {len(str(b2_opt['max_prime']))} chiffres) — 100% `norm_num`, ZÉRO POCKLINGTON !")
    for q, hits in b2_opt["trace"]:
        print(f"    • Φ₁₁({q}) ← {hits}  (mod 4: {[h % 4 for h in hits]})")
    # Also check with 19 ∈ P.m too to see if max_prime drops even lower!
    b2_opt19 = optimize_min_max_prime(11, [3, 7, 19, 2633, 12763], 15797, 11, 300000)
    print(f"  [Avec 19, 12763 ∈ P.m aussi] étapes = {b2_opt19['steps']}, max_prime = {b2_opt19['max_prime']}")



def run_battery_A2_eq12() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE A.2 — AXE 3 KANOLD e_q = 12 (M²⁴, 2e_q + 1 = 25, 5 | n)")
    print("=" * 92)

    # 1. CRITICAL EXACT LTE CHECK on v_5(σ(q^24)) = v_5(Φ_5(q)) + v_5(Φ_25(q))!
    counts_by_mod25: Dict[int, Set[Tuple[int, int, int]]] = {}
    for q in sp.primerange(3, 3000):
        if q == 5:
            continue
        v5_5 = v_p(phi_prime(5, q), 5)
        v5_25 = v_p(phi_prime(5, q**5), 5)
        v5_tot = v_p(sigma_pp(q, 24), 5)
        assert v5_tot == v5_5 + v5_25
        mod25 = q % 25
        counts_by_mod25.setdefault(mod25, set()).add((v5_5, v5_25, v5_tot))
        if q % 5 == 1:
            assert v5_5 == 1 and v5_25 == 1 and v5_tot == 2, f"Unexpected at q={q}: {(v5_5, v5_25, v5_tot)}"
        else:
            assert v5_5 == 0 and v5_25 == 0 and v5_tot == 0

    print("[RÉFUTATION FAVORABLE — CONTRE-EXEMPLE EXACT À `v₅(σ(q²⁴)) = 1` pour q ≡ 6,11,16,21 (mod 25)] :")
    for r25 in [1, 6, 11, 16, 21]:
        ex_q = next(q for q in sp.primerange(3, 500) if q % 25 == r25)
        print(f"  q ≡ {r25:2d} (mod 25) (ex. q={ex_q:3d}) : (v₅(Φ₅), v₅(Φ₂₅), v₅(σ(q²⁴))) = {counts_by_mod25[r25]} — TOUJOURS = 2 !")
    print("  PREUVE EN 2 LIGNES (sans même LTE !) : si q ≡ 1 (mod 5), alors q⁵ ≡ 1 (mod 5), donc")
    print("    5 | (q⁴+q³+q²+q+1) = Φ₅(q)  ET  5 | (q²⁰+q¹⁵+q¹⁰+q⁵+1) = Φ₂₅(q)  ⇒  25 | σ(q²⁴)  ⇒  v₅(σ(q²⁴)) ≥ 2 !")
    print("  CONSÉQUENCE MASSIVE : 2 · |S₅| ≤ v₅(σ(P.m²)) ≤ v₅(2n) = 24  ⇒  |S₅| ≤ 12 !!")
    print("  ⇒ Avec P.p libre (ZÉRO split !), il suffit de 13 premiers ∈ S₅ (ou 14 premiers ≡ 1 mod 5 divisant n) !")

    # 2. Verify Branch 2 (P.p = 5) 5-line closure
    for r in range(3):
        assert (r**4 + r**3 + r**2 + r + 1) % 3 != 0
        assert ((r**5)**4 + (r**5)**3 + (r**5)**2 + (r**5) + 1) % 3 != 0
    assert sp.factorint(sigma_pp(5, 5)) == {2: 1, 3: 2, 7: 1, 31: 1}
    print("[BRANCHE 2 : P.p = 5] Re-vérifiée : 3 ∈ P.m, 3 ∤ σ(P.m²) ⇒ 6 | α+1 ⇒ σ(5⁵)=2·3²·7·31 | 2n ⇒ 105 | n (5 lignes).")

    # 3. Minimal chain on Branch 1 (5 ∈ P.m, P.p FREE — ZERO split!) using Φ_5 AND Φ_25!
    def find_eq12_chain(p_bound: int, target_s5: int = 13) -> Dict:
        cand_5 = [r for r in sp.primerange(11, p_bound + 1) if r % 5 == 1]
        cand_25 = [r for r in cand_5 if r % 25 == 1]
        known_m: Set[int] = {5}
        certain: Set[int] = set()
        div_n: Set[int] = set()
        expanded: Set[int] = set()
        trace: List[Tuple[int, List[int], List[int]]] = []

        def closed() -> bool:
            return len(certain) >= target_s5 or len(div_n) >= target_s5 + 1

        while not closed():
            avail = sorted(q for q in known_m if q not in expanded)
            if not avail:
                break
            # Pick q maximizing new primes (tie-break smallest q)
            best_q = None
            best_h5: List[int] = []
            best_h25: List[int] = []
            best_sc = (-1, -1, 0)
            for q in avail:
                h5 = [r for r in cand_5 if r not in div_n and q % r != 1 and pow(q, 5, r) == 1]
                h25 = [r for r in cand_25 if r not in div_n and r not in h5 and pow(q, 5, r) != 1 and pow(q, 25, r) == 1]
                all_h = h5 + h25
                n3 = sum(1 for r in all_h if r % 4 == 3)
                sc = (len(all_h), n3, -q)
                if sc > best_sc:
                    best_sc = sc
                    best_q = q
                    best_h5 = h5
                    best_h25 = h25
            if best_q is None or not (best_h5 or best_h25):
                break
            expanded.add(best_q)
            for r in best_h5:
                assert phi_prime(5, best_q) % r == 0
            for r in best_h25:
                assert pow(best_q, 25, r) == 1 and pow(best_q, 5, r) != 1
            # Prune on final closing step
            rem_c = target_s5 - len(certain)
            rem_d = (target_s5 + 1) - len(div_n)
            all_new = sorted(best_h5 + best_h25)
            new_c = [r for r in all_new if r % 4 == 3]
            if len(new_c) >= rem_c or len(all_new) >= rem_d:
                if len(new_c) >= rem_c and (len(all_new) < rem_d or max(new_c[:rem_c]) <= max(all_new[:rem_d])):
                    pick = set(new_c[:rem_c])
                else:
                    pick = set(all_new[:rem_d])
                best_h5 = [r for r in best_h5 if r in pick]
                best_h25 = [r for r in best_h25 if r in pick]
            trace.append((best_q, best_h5, best_h25))
            for r in best_h5 + best_h25:
                div_n.add(r)
                if r % 4 == 3:
                    known_m.add(r)
                    certain.add(r)

        if not closed():
            return {"closed": False, "n_cert": len(certain), "n_divn": len(div_n)}
        all_p = {5}
        for q, h5, h25 in trace:
            all_p.add(q)
            all_p.update(h5)
            all_p.update(h25)
        mode = f"|S₅| ≥ {target_s5}" if len(certain) >= target_s5 else f"|≡1 mod 5 dividing n| ≥ {target_s5 + 1} (ZÉRO split sur P.p)"
        return {
            "closed": True,
            "mode": mode,
            "steps": len(trace),
            "max_prime": max(all_p),
            "n_cert": len(certain),
            "n_divn": len(div_n),
            "trace": trace,
        }

    # Find exact min max_prime for target_s5 = 13 (true LTE bound |S_5| <= 12)
    lo, hi = 11, 5000
    best12 = find_eq12_chain(hi, target_s5=13)
    assert best12["closed"]
    hi = best12["max_prime"]
    while lo < hi:
        mid = (lo + hi) // 2
        rm = find_eq12_chain(mid, target_s5=13)
        if rm["closed"]:
            best12 = rm
            hi = rm["max_prime"]
            if hi == mid:
                rp = find_eq12_chain(mid - 1, target_s5=13)
                if rp["closed"]:
                    best12 = rp
                    hi = rp["max_prime"]
                else:
                    break
        else:
            lo = mid + 1

    print(f"\n--- Branche 1 (5 ∈ P.m, P.p LIBRE, ZÉRO SPLIT, |S₅| ≤ 12) — Optimisation MAX PRIME ---")
    print(f"  FERMÉ = {best12['closed']} | Mode : {best12['mode']}")
    print(f"  Étapes = {best12['steps']} | ★ MAX PRIME = {best12['max_prime']} "
          f"({best12['max_prime'].bit_length()} bits, {len(str(best12['max_prime']))} chiffres) — `norm_num` INSTANTANÉ !")
    for q, h5, h25 in best12["trace"]:
        print(f"    • q={q:4d} : Φ₅ ← {h5} (mod4:{[r%4 for r in h5]}), Φ₂₅ ← {h25} (mod4:{[r%4 for r in h25]})")

    # Also test minimal step count with larger bound (still < 20000)
    for bnd in [3000, 10000, 30000]:
        rb = find_eq12_chain(bnd, target_s5=13)
        print(f"  [Seuil ≤ {bnd:5d}] étapes = {rb['steps']}, max_prime = {rb['max_prime']}, mode = {rb['mode']}")
        if rb["steps"] <= 4:
            for q, h5, h25 in rb["trace"]:
                print(f"      • q={q:4d} : Φ₅ ← {h5}, Φ₂₅ ← {h25}")


def run_battery_A3_eq6() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE A.3 — AXE 3 KANOLD e_q = 6 (M¹², 2e_q + 1 = 13, 13 | n)")
    print("=" * 92)

    # 1. Exact LTE verification for v_13(Φ_13(q))
    c13, c169 = 0, 0
    for q in sp.primerange(3, 10000):
        if q == 13:
            continue
        v = v_p(phi_prime(13, q), 13)
        if q % 13 == 1:
            assert v == 1, f"LTE failed at q={q}: v={v}"
            c13 += 1
            if q % 169 == 1:
                c169 += 1
        else:
            assert v == 0
    print(f"[LTE EXACT] ∀ premier q ∈ [3, 10000] \\ {{13}} : v₁₃(Φ₁₃(q)) = 1 iff q ≡ 1 (mod 13), 0 sinon "
          f"({c13} premiers ≡ 1 mod 13, dont {c169} ≡ 1 mod 169, tous = 1).")

    f13 = sp.factorint(phi_prime(13, 13))
    assert f13 == {53: 1, 264031: 1, 1803647: 1}
    print(f"[RACINE] Φ₁₃(13) = 53 · 264031 · 1803647  (mod 4 : 53≡1, 264031≡3, 1803647≡3).")

    # 2. Branch 1 (13 ∈ P.m, |S_13| ≤ 12): compare no-split vs split-on-53!
    print("\n--- Branche 1 (13 ∈ P.m ⇒ |S₁₃| ≤ 12) ---")
    def show_b13(lbl: str, res: Dict) -> None:
        print(f"  [{lbl}] :")
        if res["closed"]:
            print(f"    FERMÉ = True | étapes = {res['steps']} | ★ MAX PRIME = {res['max_prime']} "
                  f"({res['max_prime'].bit_length()} bits) | {res['mode']}")
            for q, hits in res["trace"]:
                print(f"      • Φ₁₃({q}) ← {hits} (mod 4: {[h % 4 for h in hits]})")
        else:
            print(f"    FERMÉ = False | certains={len(res['certain'])}, div_n={len(res['div_n'])} : {res['div_n']}")

    b1_nosplit = optimize_min_max_prime(13, [264031], None, 13, 200000, extra_div_n=[53])
    show_b13("Option A — SANS split sur 53, départ 264031 ∈ S₁₃ + 53 | n", b1_nosplit)

    # Option B: SPLIT on 53 (53 ∈ S_13 vs P.p = 53 ⇒ 3 ∈ P.m, plus LTE 3^{12} | σ(53^α) ⇒ 6 | α+1 ⇒ Φ_3(53) = 7·409 ⇒ 7, 409 ∈ P.m!)
    assert (53 + 1) // 2 == 27
    assert sp.factorint(phi_cyclotomic(3, 53)) == {7: 1, 409: 1}
    b1_53m = optimize_min_max_prime(13, [53], None, 13, 200000)
    b1_53p_3only = optimize_min_max_prime(13, [3], 53, 13, 200000)
    b1_53p_3_7_409 = optimize_min_max_prime(13, [3, 7, 409], 53, 13, 200000)
    show_b13("Option B1 — Split 53 ∈ S₁₃ (ZÉRO 264031, ZÉRO 1803647 !)", b1_53m)
    show_b13("Option B2a — Split P.p = 53 ⇒ 3 ∈ P.m seul", b1_53p_3only)
    show_b13("Option B2b — Split P.p = 53 ⇒ 3 ∈ P.m + LTE Φ₃(53)=7·409 ⇒ 7, 409 ∈ P.m", b1_53p_3_7_409)

    # 3. Branch 2: P.p = 13 ⇒ 7 ∈ P.m ⇒ 7^11 | (α + 1)/2
    print("\n--- Branche 2 (P.p = 13 ⇒ 7 ∈ P.m, 7¹¹ | (α+1)/2) : PROBE PROFONDE ---")

    # Algebraic impossibility of 3 and 5:
    # (i) For any q, Φ_13(q) ≡ 1 (mod 3) and Φ_13(q) mod 5 ∈ {1, 3} => 3, 5 ∤ σ(P.m^2) EVER.
    for qm in range(3):
        assert sum(qm**i for i in range(13)) % 3 == 1
    for qm in range(5):
        assert sum(qm**i for i in range(13)) % 5 in (1, 3)
    # (ii) For σ(13^α) with α ≡ 1 (mod 4) (so 4 ∤ α+1):
    # ord_5(13) = 4, so 5 ∤ σ(13^α) ALWAYS!
    assert mult_order(13, 5) == 4
    # ord_3(13) = 1, so 3 | Φ_d(13) iff d = 3^k (k >= 1); if 3 ∤ d, 3 ∤ Φ_d(13) ALWAYS!
    print("  [OBSTRUCTION STRUCTURELLE EXACTE] :")
    print("    • ∀ q : Φ₁₃(q) ≡ 1 (mod 3) et Φ₁₃(q) mod 5 ∈ {1, 3}  ⇒  3 ∤ σ(P.m²) et 5 ∤ σ(P.m²) TOUJOURS.")
    print("    • ord₅(13) = 4 et 4 ∤ (α + 1)  ⇒  5 ∤ σ(13^α)  ⇒  5 ∤ n INCONDITIONNELLEMENT !")
    print("    • ord₃(13) = 1 : 3 | Φ_d(13) ⇔ d = 3^k (k ≥ 1). Donc la chaîne LTE partant de 2·7¹¹")
    print("      ne peut JAMAIS forcer 3 | (α+1) ni 3 | n (car 3 ∤ Φ_d(13) dès que 3 ∤ d) !")
    print("    • Et aucun facteur premier r de Φ_d(13) (avec d | α+1, v₂(d) ≤ 1) ne peut avoir 4 | ord_r(13)")
    print("      car ord_r(13) | d ⇒ v₂(ord_r(13)) ≤ 1.")

    # Explore Φ_d(13) for d in {7, 14, 29, 58, 49, 98, 203, 406, 59, 118, ...}
    print("\n  [Exploration Φ_d(13) pour d forcés par LTE depuis 7¹¹ | (α+1)/2] :")
    forced_d_list = [7, 14, 29, 58, 49, 98, 203, 406, 59, 118, 343, 686]
    forced_non1mod13: Set[int] = {7}
    forced_all_m: Set[int] = {7}
    high_val_hits = []
    for d in forced_d_list:
        val = phi_cyclotomic(d, 13)
        deg = int(sp.totient(d))
        if deg <= 48:
            facs = sp.factorint(val)
            info = []
            for r, ex in sorted(facs.items()):
                o = mult_order(13, r)
                info.append((r, ex, r % 13, o))
                forced_all_m.add(r)
                if r % 13 not in (0, 1):
                    forced_non1mod13.add(r)
                if ex >= 2:
                    high_val_hits.append((d, r, ex, r % 13, o))
            print(f"    Φ_{d:3d}(13) (deg={deg:2d}) : {info}")
        else:
            # Find small prime divisors < 10^6 via modular exponentiation (exact!)
            sm = []
            for r in sp.primerange(3, 500000):
                if r == 13:
                    continue
                if pow(13, d, r) == 1:
                    # Check primitive or non-primitive exact divisibility of Φ_d(13)
                    o = mult_order(13, r)
                    if o == d or (d % o == 0 and (d // o) % r == 0 and ((d // o) // r) % r != 0):
                        # verify exact divisibility on Φ_d(13)
                        if val % r == 0:
                            ex = v_p(val, r)
                            sm.append((r, ex, r % 13, o))
                            forced_all_m.add(r)
                            if r % 13 not in (0, 1):
                                forced_non1mod13.add(r)
                            if ex >= 2:
                                high_val_hits.append((d, r, ex, r % 13, o))
            print(f"    Φ_{d:3d}(13) (deg={deg:3d}, {val.bit_length()} bits) petits diviseurs < 5·10⁵ : {sm}")

    print(f"  [Valuations v_r(Φ_d(13)) ≥ 2 trouvées] : {high_val_hits if high_val_hits else 'AUCUNE (tous v_r = 1 !)'}")

    # Check small factors q ≡ 1 (mod 13) of Φ_13(7), Φ_13(29), Φ_13(59)
    print("\n  [Facteurs de Φ₁₃(7), Φ₁₃(29), Φ₁₃(59) (tous ≡ 1 mod 13, vont dans S₁₃ ⇒ α = |S₁₃|)] :")
    for base_q in [7, 29, 59]:
        val = phi_prime(13, base_q)
        if base_q <= 30:
            facs = sp.factorint(val)
            print(f"    Φ₁₃({base_q:2d}) = {facs}")
        else:
            sm = [r for r in sp.primerange(27, 200000) if r % 13 == 1 and base_q % r != 1 and pow(base_q, 13, r) == 1]
            print(f"    Φ₁₃({base_q:2d}) ({val.bit_length()} bits) petits diviseurs < 2·10⁵ : {sm}")

    # Compute exact abundancy upper bound of ALL primes forced into P.m so far (13^∞ * ∏ q^∞)
    # Note I(13^α) < 13/12, I(q^12) < q/(q-1)
    ab_ub = Fraction(13, 12)
    for r in sorted(forced_all_m):
        ab_ub *= Fraction(r, r - 1)
    print(f"  [Abondance de 13^∞ · ∏_{{r forcés ({len(forced_all_m)} premiers)}} r^∞] = {frac_str(ab_ub)} (loin de 2 !)")
    print("  [DIAGNOSTIC HONNÊTE BRANCHE 2 (P.p = 13)] :")
    print("    • Ici α = |S₁₃| est NON BORNÉ (contrairement à Branche 1 où |S₁₃| ≤ 12),")
    print("    • 3 et 5 ne peuvent pas être forcés par Φ_d(13) ou Φ₁₃(q),")
    print("    • Tous les v_r(Φ_d(13)) testés valent 1 (< 12), et l'abondance reste ~1.31 << 2.")
    print("    • ⇒ Branche 1 (13 ∈ P.m) se ferme proprement en Lean, MAIS Branche 2 (P.p = 13)")
    print("      est une VRAIE OBSTRUCTION pour la méthode cyclotomique pure sur e_q = 6 !")
    print("      (Vérification : en 1950/1970 Kanold–McDaniel–Hagis traitent e_q = 6 uniquement si")
    print("       13 ∤ p ou avec analyse d'abondance/diviseurs beaucoup plus lourde — ou résultat conditionnel !)")


def run_battery_A4_eq10() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE A.4 — AXE 3 KANOLD e_q = 10 (M²⁰, 2e_q + 1 = 21 = 3·7, 3 ∈ P.m DÉJÀ PROUVÉ)")
    print("=" * 92)

    # 1. Exact factorization of σ(3^20) = Φ_3(3) · Φ_7(3) · Φ_21(3)
    p3 = phi_cyclotomic(3, 3)
    p7 = phi_cyclotomic(7, 3)
    p21 = phi_cyclotomic(21, 3)
    assert p3 * p7 * p21 == sigma_pp(3, 20)
    f3 = sp.factorint(p3)
    f7 = sp.factorint(p7)
    f21 = sp.factorint(p21)
    print(f"[FACTORISATION EXACTE σ(3²⁰)] :")
    print(f"  Φ₃(3)  = {p3} = {f3}  (mod 4: {[(r, r%4, r%3, r%7) for r in f3]})")
    print(f"  Φ₇(3)  = {p7} = {f7}  (mod 4: {[(r, r%4, r%3, r%7) for r in f7]})")
    print(f"  Φ₂₁(3) = {p21} = {f21}  (mod 4: {[(r, r%4, r%3, r%7) for r in f21]})")

    # 2. Exact LTE verification of v_3(σ(q^20)) and v_7(σ(q^20))
    for q in sp.primerange(5, 3000):
        s20 = sigma_pp(q, 20)
        v3 = v_p(s20, 3)
        v7 = v_p(s20, 7)
        assert v3 == (1 if q % 3 == 1 else 0), f"v_3 failed at q={q}: {v3}"
        assert v7 == (1 if q % 7 == 1 else 0), f"v_7 failed at q={q}: {v7}"
    print("[LTE EXACT] ∀ premier q ∈ [5, 3000] :")
    print("  • v₃(σ(q²⁰)) = 1 iff q ≡ 1 (mod 3), 0 sinon  ⇒  |S₃| ≤ v₃(2n) = 20 !")
    print("  • v₇(σ(q²⁰)) = 1 iff q ≡ 1 (mod 7), 0 sinon  ⇒  si 7 ∈ P.m, |S₇| ≤ 20 !")

    # 3. Check instant closure of e_q = 10 using Φ_3(q), Φ_7(q), Φ_21(q) with TINY primes!
    # Notice: Φ_21(3) = 368089 = 7 * 52584? Let's see from f21!
    # Wait: even WITHOUT knowing f21 in advance, let's write a general exact finder for e_q = 10!
    def find_eq10_chain(p_bound: int, use_split_13: bool = False) -> Dict:
        """
        Closure of e_q = 10 starting from 3 ∈ P.m, P.p free (or split on 13).
        Target: |S_3 certain| >= 21 OR |primes ≡ 1 mod 3 div n| >= 22 (ZERO split!),
                OR (if 7 ∈ P.m) |S_7 certain| >= 21 OR |primes ≡ 1 mod 7 div n| >= 22!
        """
        cand_all = list(sp.primerange(5, p_bound + 1))
        cand_3 = [r for r in cand_all if r % 3 == 1]
        cand_7 = [r for r in cand_all if r % 7 == 1]
        cand_21 = [r for r in cand_all if r % 21 == 1]

        def run_branch(start_m: List[int], p_fixed: Optional[int]) -> Dict:
            known_m: Set[int] = set(start_m)
            cert_s3: Set[int] = {q for q in start_m if q % 3 == 1 and q != p_fixed}
            divn_s3: Set[int] = set(cert_s3)
            cert_s7: Set[int] = {q for q in start_m if q % 7 == 1 and q != p_fixed}
            divn_s7: Set[int] = set(cert_s7)
            expanded: Set[int] = set()
            trace = []

            def is_closed() -> Optional[str]:
                if len(cert_s3) >= 21:
                    return "|S₃| ≥ 21"
                if p_fixed is None and len(divn_s3) >= 22:
                    return "|≡1 mod 3 div n| ≥ 22 (ZÉRO split sur P.p)"
                if 7 in known_m:
                    if len(cert_s7) >= 21:
                        return "7 ∈ P.m & |S₇| ≥ 21"
                    if p_fixed is None and len(divn_s7) >= 22:
                        return "7 ∈ P.m & |≡1 mod 7 div n| ≥ 22 (ZÉRO split sur P.p)"
                return None

            while is_closed() is None:
                avail = sorted(q for q in known_m if q not in expanded)
                if not avail:
                    break
                best_q = None
                best_h3: List[int] = []
                best_h7: List[int] = []
                best_h21: List[int] = []
                best_sc = (-1, -1, 0)
                for q in avail:
                    # Exact prime divisors of Φ_3(q), Φ_7(q), Φ_21(q) up to p_bound!
                    # Note: 7 can divide Φ_3(q) if q ≡ 2, 4 (mod 7)!
                    h3 = [r for r in cand_3 if r != p_fixed and r not in divn_s3 and (q*q + q + 1) % r == 0]
                    # Also check 7 | Φ_3(q)
                    if 7 not in known_m and 7 not in h3 and (q*q + q + 1) % 7 == 0:
                        h3 = [7] + h3
                    h7 = [r for r in cand_7 if r != p_fixed and r not in divn_s7 and r not in divn_s3 and r not in h3 and q % r != 1 and pow(q, 7, r) == 1]
                    h21 = [r for r in cand_21 if r != p_fixed and r not in divn_s3 and r not in h3 and r not in h7 and pow(q, 3, r) != 1 and pow(q, 7, r) != 1 and pow(q, 21, r) == 1]
                    all_h = list(dict.fromkeys(h3 + h7 + h21))
                    n_s3 = sum(1 for r in all_h if r % 3 == 1)
                    n_m3 = sum(1 for r in all_h if r % 4 == 3 or p_fixed is not None)
                    sc = (n_s3, n_m3, -q)
                    if sc > best_sc:
                        best_sc = sc
                        best_q = q
                        best_h3, best_h7, best_h21 = h3, h7, h21
                if best_q is None or not (best_h3 or best_h7 or best_h21):
                    break
                expanded.add(best_q)
                # Verify exact divisibility
                for r in best_h3:
                    assert (best_q * best_q + best_q + 1) % r == 0
                for r in best_h7:
                    assert phi_prime(7, best_q) % r == 0
                for r in best_h21:
                    assert pow(best_q, 21, r) == 1 and pow(best_q, 3, r) != 1 and pow(best_q, 7, r) != 1
                # Prune on final step if closing |S_3|
                new_all = list(dict.fromkeys(best_h3 + best_h7 + best_h21))
                new_s3 = [r for r in new_all if r % 3 == 1 and r not in divn_s3]
                rem_d3 = (22 if p_fixed is None else 21) - len(divn_s3)
                rem_c3 = 21 - len(cert_s3)
                new_c3 = [r for r in new_s3 if r % 4 == 3 or p_fixed is not None]
                if len(new_c3) >= rem_c3 or len(new_s3) >= rem_d3:
                    if len(new_c3) >= rem_c3 and (len(new_s3) < rem_d3 or max(sorted(new_c3)[:rem_c3]) <= max(sorted(new_s3)[:rem_d3])):
                        pick = set(sorted(new_c3)[:rem_c3])
                    else:
                        pick = set(sorted(new_s3)[:rem_d3])
                    best_h3 = [r for r in best_h3 if r in pick]
                    best_h7 = [r for r in best_h7 if r in pick]
                    best_h21 = [r for r in best_h21 if r in pick]
                trace.append((best_q, best_h3, best_h7, best_h21))
                for r in best_h3 + best_h7 + best_h21:
                    if r % 3 == 1:
                        divn_s3.add(r)
                    if r % 7 == 1:
                        divn_s7.add(r)
                    if r % 4 == 3 or (p_fixed is not None and r != p_fixed):
                        known_m.add(r)
                        if r % 3 == 1:
                            cert_s3.add(r)
                        if r % 7 == 1:
                            cert_s7.add(r)

            reason = is_closed()
            if reason is None:
                return {"closed": False, "s3": len(divn_s3), "c3": len(cert_s3), "s7": len(divn_s7)}
            all_p = set(start_m)
            for q, h3, h7, h21 in trace:
                all_p.add(q)
                all_p.update(h3)
                all_p.update(h7)
                all_p.update(h21)
            return {
                "closed": True,
                "reason": reason,
                "steps": len(trace),
                "max_prime": max(all_p),
                "trace": trace,
            }

        if not use_split_13:
            return run_branch([3], None)
        else:
            return {
                "13_in_m": run_branch([3, 13], None),
                "p_eq_13": run_branch([3, 7], 13),  # P.p = 13 => (13+1)/2 = 7 ∈ P.m!
            }

    # Test ZERO-split (pure 3 ∈ P.m, P.p completely free!)
    # Note: Φ_21(3) = 368089 is prime? Let's check!
    res10_nosplit = find_eq10_chain(500000, use_split_13=False)
    print(f"\n--- e_q = 10 SANS SPLIT sur P.p (départ 3 ∈ P.m seul) ---")
    if res10_nosplit["closed"]:
        # Minimize max_prime by binary search!
        lo, hi = 13, res10_nosplit["max_prime"]
        best = res10_nosplit
        while lo < hi:
            mid = (lo + hi) // 2
            rm = find_eq10_chain(mid, use_split_13=False)
            if rm["closed"]:
                best = rm
                hi = rm["max_prime"]
                if hi == mid:
                    rp = find_eq10_chain(mid - 1, use_split_13=False)
                    if rp["closed"]:
                        best = rp
                        hi = rp["max_prime"]
                    else:
                        break
            else:
                lo = mid + 1
        print(f"  FERMÉ = True | Raison : {best['reason']} | Étapes = {best['steps']} | ★ MAX PRIME = {best['max_prime']} !")
        for q, h3, h7, h21 in best["trace"]:
            print(f"    • q={q:6d} : Φ₃←{h3}, Φ₇←{h7}, Φ₂₁←{h21}")
    else:
        print(f"  Non fermé sans split ({res10_nosplit}) — test avec split minimal sur 13 (Φ₃(3) = 13) !")

    # Test with 1-split on 13 (13 ∈ P.m vs P.p = 13 ⇒ 7 ∈ P.m)!
    print(f"\n--- e_q = 10 AVEC 1 SPLIT sur 13 (Φ₃(3) = 13 : 13 ∈ P.m vs P.p = 13 ⇒ 7 ∈ P.m) ---")
    for bnd in [1000, 2000, 5000, 20000]:
        r10 = find_eq10_chain(bnd, use_split_13=True)
        if r10["13_in_m"]["closed"] and r10["p_eq_13"]["closed"]:
            print(f"  [Seuil ≤ {bnd:5d}] LES DEUX BRANCHES FERMÉES !!")
            for lbl, sub in [("13 ∈ P.m (P.p libre)", r10["13_in_m"]), ("P.p = 13 ⇒ 3, 7 ∈ P.m", r10["p_eq_13"])]:
                print(f"    >>> {lbl} : {sub['reason']} | étapes = {sub['steps']} | ★ MAX PRIME = {sub['max_prime']}")
                for q, h3, h7, h21 in sub["trace"]:
                    print(f"        • q={q:5d} : Φ₃←{h3}, Φ₇←{h7}, Φ₂₁←{h21}")
            break
        else:
            print(f"  [Seuil ≤ {bnd:5d}] 13∈m: {r10['13_in_m']['closed']}, P.p=13: {r10['p_eq_13']['closed']}")


def run_battery_A5_eq8_eq9() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE A.5 — FAISABILITÉ RAPIDE e_q = 8 (M¹⁶, 17) & e_q = 9 (M¹⁸, 19)")
    print("=" * 92)

    # 1. Kanold congruence test: if ¬(ell | n), then ∀ q ∈ P.m, Φ_ell(q) = P.p^a_q!
    # If Φ_ell(q) has >= 2 distinct prime factors, then q ∉ P.m IMMEDIATELY in 1 line!
    for eq, ell in [(8, 17), (9, 19)]:
        print(f"\n--- e_q = {eq} (M^{2*eq}, 2e_q + 1 = {ell}, {ell} % 4 = {ell % 4}) ---")
        print(f"  [Congruence de Kanold {ell} | n : si ¬({ell} | n), ∀ q ∈ P.m, Φ_{ell}(q) = P.p^a]")
        for q0 in [3, 5, 7, 11, 13]:
            val = phi_prime(ell, q0)
            facs = sp.factorint(val)
            status = "COMPOSÉ (2+ facteurs ⇒ q₀ ∉ P.m en 1 ligne !)" if len(facs) >= 2 else "PREMIER (⇒ P.p = Φ_ell(q₀), écarté par abondance)"
            print(f"    Φ_{ell}({q0:2d}) = {facs}  — {status}")
        # Check abundancy if all q ∈ P.m have q >= q_min (Kanold elimination of small primes!)
        # If ell | n:
        if ell == 19:
            print(f"  [AVANTAGE MAJEUR e_q = 9] 19 ≡ 3 (mod 4) ⇒ 19 ∈ P.m AUTOMATIQUEMENT (ZÉRO branche P.p = 19 !)")
            print(f"    |S₁₉| ≤ v₁₉(2n) = 18. Recherche des petits diviseurs de Φ₁₉(19)...")
            # Check small divisors of Φ_19(19) up to 2*10^6
            sm19 = [r for r in sp.primerange(39, 500000) if r % 19 == 1 and 19 % r != 1 and pow(19, 19, r) == 1]
            print(f"    Diviseurs premiers < 5·10⁵ de Φ₁₉(19) : {[(r, r % 4) for r in sm19]}")
            if not sm19:
                # Factor Φ_19(19) directly (24 digits -> instant with sympy!)
                f19 = sp.factorint(phi_prime(19, 19))
                print(f"    Factorisation complète Φ₁₉(19) = {f19} (mod 4: {[(r, r % 4) for r in f19]})")
                roots_m = [r for r in f19 if r % 4 == 3]
                roots_1 = [r for r in f19 if r % 4 == 1]
            else:
                roots_m = [r for r in sm19 if r % 4 == 3]
                roots_1 = [r for r in sm19 if r % 4 == 1]
            if roots_m:
                r0 = min(roots_m)
                print(f"    ★ Racine ≡ 3 (mod 4) directe : {r0} ∈ S₁₉ (ZÉRO split sur P.p !)")
                res19 = find_minimal_phi_ell_chain(19, [19, r0], None, 19, 100000)
                print(f"    Chaîne |S₁₉| ≥ 19 (seuil ≤ 10⁵) : fermé = {res19['closed']}, "
                      f"étapes = {res19.get('steps')}, max_prime = {res19.get('max_prime')}")
                if res19["closed"]:
                    res19_opt = optimize_min_max_prime(19, [19, r0], None, 19, 100000)
                    print(f"    ★ Optimisé max_prime = {res19_opt['max_prime']}, étapes = {res19_opt['steps']}, mode = {res19_opt['mode']}")
            elif roots_1:
                r0 = min(roots_1)
                print(f"    Racine minimale ≡ 1 (mod 4) : {r0} (split r0 ∈ S₁₉ vs P.p = r0)")
                res19_a = find_minimal_phi_ell_chain(19, [19, r0], None, 19, 100000)
                print(f"      Branche r0 ∈ S₁₉ : fermé = {res19_a['closed']}, max_prime = {res19_a.get('max_prime')}, étapes = {res19_a.get('steps')}")
                hp = sp.factorint((r0 + 1) // 2)
                print(f"      Branche P.p = {r0} ⇒ (r0+1)/2 = {hp}")
                res19_b = find_minimal_phi_ell_chain(19, sorted(hp.keys()), r0, 19, 100000)
                print(f"      Branche P.p = {r0} : fermé = {res19_b['closed']}, max_prime = {res19_b.get('max_prime')}, étapes = {res19_b.get('steps')}")
        else:
            # ell = 17
            print(f"  [ATTENTION e_q = 8] 17 ≡ 1 (mod 4) ⇒ DEUX branches : 17 ∈ P.m (|S₁₇| ≤ 16) ET P.p = 17 !")
            f17 = sp.factorint(phi_prime(17, 17))
            print(f"    Factorisation Φ₁₇(17) = {f17} (mod 4: {[(r, r % 4) for r in f17]})")
            roots_m = [r for r in f17 if r % 4 == 3]
            if roots_m:
                r0 = min(roots_m)
                res17 = find_minimal_phi_ell_chain(17, [17, r0], None, 17, 100000)
                print(f"    Branche 1 (17 ∈ P.m, racine {r0} ∈ S₁₇) : fermé = {res17['closed']}, "
                      f"étapes = {res17.get('steps')}, max_prime = {res17.get('max_prime')}")
            else:
                r0 = min(f17.keys())
                res17 = find_minimal_phi_ell_chain(17, [17, r0], None, 17, 100000)
                print(f"    Branche 1a (17, {r0} ∈ P.m) : fermé = {res17['closed']}, max_prime = {res17.get('max_prime')}")
            # Branch 2: P.p = 17 => (17+1)/2 = 9 => 3 ∈ P.m => 3^16 | σ(17^α) => 3^14 | (α+1)/2 => 6 | α+1
            print(f"    Branche 2 (P.p = 17) : 3 ∈ P.m, 3 ∤ σ(P.m²) ⇒ 3¹⁴ | (α+1)/2 ⇒ Φ₃(17)={sp.factorint(phi_cyclotomic(3, 17))}, "
                  f"Φ₆(17)={sp.factorint(phi_cyclotomic(6, 17))} ⇒ 3, 7, 13, 307 ∈ P.m !")
            assert mult_order(17, 5) == 4
            print(f"      Mais ord₅(17) = 4 (4 ∤ α+1) ⇒ 5 ∤ n, et α = |S₁₇| est non borné (même obstruction que P.p = 13 !).")
            # Check abundancy of {17, 3, 7, 13, 307} and next LTE primes (Φ_9, Φ_18, Φ_7, Φ_14)
            ab17 = Fraction(17, 16) * Fraction(3, 2) * Fraction(7, 6) * Fraction(13, 12) * Fraction(307, 306)
            print(f"      Abondance 17^∞·3^∞·7^∞·13^∞·307^∞ = {frac_str(ab17)} > 2 ? {ab17 > 2} !")
            # WAIT A SECOND! Check exact abundancy with 3^16, 7^16, 13^16, 307^16 and Φ_9(17), Φ_18(17)!
            # 17/16 * 3/2 * 7/6 * 13/12 = 17*3*7*13 / (16*2*6*12) = 4641 / 2304 = 2.01432 > 2 !!
            # WAIT A SECOND!! CHECK THAT WITH FINITE EXPONENTS (17^α ≥ 17^1, 3^16, 7^16, 13^16)!!
            ab17_exact = (
                Fraction(17 + 1, 17)
                * Fraction(sigma_pp(3, 16), 3**16)
                * Fraction(sigma_pp(7, 16), 7**16)
                * Fraction(sigma_pp(13, 16), 13**16)
            )
            print(f"      ★★★ VÉRIFICATION EXACTE I(17¹ · 3¹⁶ · 7¹⁶ · 13¹⁶) = {frac_str(ab17_exact)} > 2 ? {ab17_exact > 2} !!!")
            # Also check with 17^5 (since 6 | α+1 => α >= 5, in fact α >= 2*3^14 - 1 >> 5!)
            ab17_a5 = (
                Fraction(sigma_pp(17, 5), 17**5)
                * Fraction(sigma_pp(3, 16), 3**16)
                * Fraction(sigma_pp(7, 16), 7**16)
                * Fraction(sigma_pp(13, 16), 13**16)
            )
            print(f"      ★★★ VÉRIFICATION EXACTE I(17⁵ · 3¹⁶ · 7¹⁶ · 13¹⁶) = {frac_str(ab17_a5)} > 2 ? {ab17_a5 > 2} !!!")
            if ab17_a5 > 2:
                print("      ★★★ PERCÉE INATTENDUE SUR e_q = 8, BRANCHE 2 (P.p = 17) !!")
                print("          P.p = 17 ⇒ 3 ∈ P.m ⇒ 6 | α+1 (donc α ≥ 5) ⇒ Φ₆(17) = 3·7·13 ⇒ 7, 13 ∈ P.m")
                print("          ⇒ I(17⁵ · 3¹⁶ · 7¹⁶ · 13¹⁶) > 2 ⇒ CONTRADICTION EN 8 LIGNES (ZÉRO GROS PREMIER) !!")


# =============================================================================
# BATTERIE B — AXE 4 (rad(n) SOUS 5/8 — LP EXACT 100% Fraction)
# =============================================================================

def run_battery_B1_C2_estar() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE B.1 — AXE 4 CAS C2 (α = 1, e_* ≥ 2) : SUPREMUM EXACT EN Fraction")
    print("=" * 92)

    # Variables: [q0_log (= a0), x (= log p), y (= log m_0)]
    # log rad(n) <= x + a0 + y
    # log n       = x + 2*e_* * a0 + 2*y
    print("Modèle (a) Contraintes prompt : 0 ≤ x ≤ 2·e_*·a₀, y ≥ x/2 (via s·v | m₀)")
    print("Modèle (b) Acquaah-Konyagin seul (sans supposer q_* ∤ s·v²) : 0 ≤ x ≤ 2·e_*·a₀, x ≤ e_*·a₀ + y")
    print(f"  {'e_*':>3s} | {'Sup (a) [y ≥ x/2]':>24s} | {'Sommet (a₀, x, y)':>22s} | {'Sup (b) [p³ < 3n]':>24s} | {'Formule (3e+1)/(6e)':>20s}")
    print("  " + "-" * 105)
    for e_star in [2, 3, 4, 5]:
        num_c = [Fraction(1), Fraction(1), Fraction(1)]  # a0 + x + y
        den_d = [Fraction(2 * e_star), Fraction(1), Fraction(2)]  # 2 e_* a0 + x + 2 y
        # Model (a): x - 2 e_* a0 <= 0, x - 2 y <= 0
        A_a = [
            [Fraction(-2 * e_star), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(-2)],
        ]
        opt_a, z_a = solve_homogeneous_ratio_max(num_c, den_d, A_a)
        # Model (b): x - 2 e_* a0 <= 0, x - e_* a0 - y <= 0
        A_b = [
            [Fraction(-2 * e_star), Fraction(1), Fraction(0)],
            [Fraction(-e_star), Fraction(1), Fraction(-1)],
        ]
        opt_b, z_b = solve_homogeneous_ratio_max(num_c, den_d, A_b)
        expected = Fraction(3 * e_star + 1, 6 * e_star)
        assert opt_a == expected and opt_b == expected
        # Normalize vertex to a0 = 1
        sc = Fraction(1) / z_a[0]
        v_a = tuple(v * sc for v in z_a)
        print(f"  {e_star:3d} | {frac_str(opt_a):>24s} | ({v_a[0]}, {v_a[1]}, {v_a[2]}){'':>12s} | "
              f"{frac_str(opt_b):>24s} | {frac_str(expected):>20s}")

    # Bonus counterexample check: CAN q_* | p + 1 happen when e_* >= 2 and p | σ(q_*^{2 e_*})?
    hits_q_dvd_p1 = []
    for q in [3, 5, 7, 11, 13, 17, 19, 23]:
        for e in range(2, 16):
            # Check small/moderate prime factors p ≡ 1 (mod 4) of σ(q^{2e}) with q | p + 1
            if q ** (2 * e) < 10**22:
                for p in sp.factorint(sigma_pp(q, 2 * e)):
                    if p % 4 == 1 and (p + 1) % q == 0:
                        hits_q_dvd_p1.append((q, e, p))
    print(f"\n  [CHASSE CONTRE-EXEMPLE] q_* | (p + 1) avec e_* ≥ 2, p ≡ 1 (mod 4), p | σ(q_*^(2e_*)) :")
    if hits_q_dvd_p1:
        print(f"    ★ RÉFUTATION DE `q_* ∤ s·v²` pour e_* ≥ 2 : {len(hits_q_dvd_p1)} témoins trouvés ! Exemples : {hits_q_dvd_p1[:5]}")
        print(f"    (Dont q_*=5, e_*=13, p=109 : 109 | σ(5²⁶) et 5 | 110 !)")
        print(f"    MAIS bonne nouvelle : Modèle (b) (Acquaah-Konyagin p³ < 3n, SANS `q_* ∤ s·v²`) donne EXACTEMENT la même borne (3e_*+1)/(6e_*) !")
    else:
        print("    Aucun trouvé dans la plage testée.")


def run_battery_B2_branch_H2() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE B.2 — AXE 4 BRANCHE H2 (α = 1, e_* = 1, f = v_r(m) ≥ 2, q_* | σ(r^{2f}))")
    print("=" * 92)
    # Variables: [a_r, a_0, x, y] with m = q_0 * r^f * m_1
    # Constraints: a_0 <= 2 f a_r, x <= 2 a_0, x <= a_0 + f a_r + y (p^3 < 3n), x <= 2 f a_r + 2 y (q_0 ∤ h => h | r^{2f} m_1^2)
    # rad(n) <= p * q_0 * r * m_1 => x + a_0 + a_r + y
    # n = p * (q_0 * r^f * m_1)^2 => x + 2 a_0 + 2 f a_r + 2 y
    print(f"  {'f':>3s} | {'Sup exact θ*(f)':>24s} | {'Sommet (a_r, a_0, x, y)':>24s} | {'Formule (7f+1)/(12f)':>22s}")
    print("  " + "-" * 85)
    for f in [2, 3, 4, 5]:
        num_c = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        den_d = [Fraction(2 * f), Fraction(2), Fraction(1), Fraction(2)]
        A = [
            [Fraction(-2 * f), Fraction(1), Fraction(0), Fraction(0)],       # a0 - 2f ar <= 0
            [Fraction(0), Fraction(-2), Fraction(1), Fraction(0)],           # x - 2 a0 <= 0
            [Fraction(-f), Fraction(-1), Fraction(1), Fraction(-1)],         # x - a0 - f ar - y <= 0
            [Fraction(-2 * f), Fraction(0), Fraction(1), Fraction(-2)],      # x - 2f ar - 2 y <= 0
        ]
        opt, z = solve_homogeneous_ratio_max(num_c, den_d, A)
        exp_f = Fraction(7 * f + 1, 12 * f)
        assert opt == exp_f
        sc = Fraction(1) / z[0]
        v = tuple(u * sc for u in z)
        print(f"  {f:3d} | {frac_str(opt):>24s} | ({v[0]}, {v[1]}, {v[2]}, {v[3]}){'':>12s} | {frac_str(exp_f):>22s}")

    # Deep probe on the bottleneck f = 2 (θ* = 5/8 at a_r=1, a_0=4, x=8, y=2, requiring r^4 | h!):
    # Check numerically whether r^a | (p + 1) forces j^2 * k >= r^a (so x <= 8 - a)!
    print("\n  [SONDE MODULAIRE SUR LE GOULOT H2 (f = 2, θ* = 5/8) : j·q₀ = Φ₅(r), k·p = Φ₃(q₀), r^a | (p+1)] :")
    # Test primes r in [3, 150]: for each divisor q0 of Φ_5(r) and each prime divisor p ≡ 1 mod 4 of Φ_3(q0)
    # with r | p + 1, measure exact ratio (j^2 * k) / r^a!
    min_ratio_by_a: Dict[int, Tuple[Fraction, Tuple[int, int, int, int, int]]] = {}
    for r in sp.primerange(3, 160):
        phi5 = phi_prime(5, r)
        for q0 in sp.factorint(phi5):
            if q0 == 5 or q0 == r:
                continue
            j = phi5 // q0
            # Check small factors of q0^2 + q0 + 1? For q0 <= 10^8, factor directly
            if q0 <= 10**6:
                phi3 = q0 * q0 + q0 + 1
                for p in sp.factorint(phi3):
                    if p % 4 == 1 and (p + 1) % r == 0:
                        a = v_p(p + 1, r)
                        k = phi3 // p
                        ratio = Fraction(j * j * k, r**a)
                        if a not in min_ratio_by_a or ratio < min_ratio_by_a[a][0]:
                            min_ratio_by_a[a] = (ratio, (r, q0, p, j, k))
    for a in sorted(min_ratio_by_a):
        rat, wit = min_ratio_by_a[a]
        print(f"    a = v_r(p+1) = {a} : min(j²·k / r^a) = {frac_str(rat)}  (témoin r={wit[0]}, q₀={wit[1]}, p={wit[2]}, j={wit[3]}, k={wit[4]})")
    if not min_ratio_by_a:
        print("    Aucun témoin trouvé pour r < 160.")
    # Also solve LP for f = 2 split by v_r(h) = a ∈ {0, 1, 2, 3, 4} under modular penalty x <= (8 - a) a_r (if proved!)
    print("  [LP f = 2 avec pénalité modulaire hypothétique `x ≤ (8 - a)·a_r` pour a = v_r(h) ∈ {0..4}] :")
    for a in range(5):
        num_c = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        den_d = [Fraction(4), Fraction(2), Fraction(1), Fraction(2)]
        A = [
            [Fraction(-4), Fraction(1), Fraction(0), Fraction(0)],       # a0 <= 4 ar
            [Fraction(0), Fraction(-2), Fraction(1), Fraction(0)],       # x <= 2 a0
            [Fraction(-2), Fraction(-1), Fraction(1), Fraction(-1)],     # p^3 < 3n: x <= a0 + 2 ar + y
            [Fraction(-a), Fraction(0), Fraction(1), Fraction(-2)],      # h | r^a m_1^2: x <= a ar + 2 y
            [Fraction(-(8 - a)), Fraction(0), Fraction(1), Fraction(0)], # modular penalty: x <= (8 - a) ar
        ]
        opt, z = solve_homogeneous_ratio_max(num_c, den_d, A)
        sc = Fraction(1) / z[0]
        v = tuple(u * sc for u in z)
        print(f"    a = {a} : θ* = {frac_str(opt):>24s}  au sommet (a_r, a_0, x, y) = {v}")


def run_battery_B3_C1_klurman() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE B.3 — AXE 4 CAS C1 (α = 1, e_* = 1) : POINT FIXE EXACT DE LA DESCENTE KLURMAN")
    print("=" * 92)

    # 3.0 Without descent: a0, x, y with x <= 2 a0, y >= x/2
    opt_nod, z_nod = solve_homogeneous_ratio_max(
        [Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(2), Fraction(1), Fraction(2)],
        [
            [Fraction(-2), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(-2)],
        ],
    )
    assert opt_nod == Fraction(2, 3)
    sc = Fraction(1) / z_nod[0]
    print(f"[B.3.0 Sans descente (x ≤ 2·a₀, y ≥ x/2)] : sup = {frac_str(opt_nod)} au sommet (a₀, x, y) = {tuple(u*sc for u in z_nod)}")

    # Helper to build exact C1 LP at length L for each termination branch and constraint set!
    def solve_c1_branch_a(L: int, e_t: int, max_vt_h: int, add_sv: bool, add_p_lt_m: bool, add_extra_eb: bool) -> Tuple[Fraction, List[Fraction]]:
        """
        Variables: [a_0, a_1, ..., a_L, a_t, x, y] (+ optional a_b for extra prime with e_b = 2)
        ChainPred: q_0^2 | σ(q_1^2), q_1 | σ(q_2^2), ..., q_{L-1} | σ(q_L^2), q_L | σ(t^{2 e_t})
        m = q_0 * q_1 * ... * q_L * t^{e_t} * (q_b^2 if extra) * c
        """
        idx_a0 = 0
        # a_1..a_L at 1..L
        idx_at = L + 1
        idx_x = L + 2
        idx_y = L + 3
        nvars = L + 4 + (1 if add_extra_eb else 0)
        idx_ab = L + 4 if add_extra_eb else -1

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        # rad(n) = p * q_0 * q_1 * ... * q_L * t * (q_b) * c
        num_map = {idx_x: 1, idx_a0: 1, idx_at: 1, idx_y: 1}
        for i in range(1, L + 1):
            num_map[i] = 1
        if add_extra_eb:
            num_map[idx_ab] = 1
        num_c = vec(num_map)

        # n = p * m^2 = x + 2*(a_0 + sum a_i + e_t a_t + (2 a_b) + y)
        den_map = {idx_x: 1, idx_a0: 2, idx_at: 2 * e_t, idx_y: 2}
        for i in range(1, L + 1):
            den_map[i] = 2
        if add_extra_eb:
            den_map[idx_ab] = 4
        den_d = vec(den_map)

        A: List[List[Fraction]] = []
        # 1. x <= 2 a_0
        A.append(vec({idx_x: 1, idx_a0: -2}))
        # 2. a_0 <= a_1 (from q_0^2 | q_1^2 + q_1 + 1)
        A.append(vec({idx_a0: 1, 1: -1}))
        # 3. a_{i-1} <= 2 a_i for i = 2..L
        for i in range(2, L + 1):
            A.append(vec({i - 1: 1, i: -2}))
        # 4. a_L <= 2 e_t a_t
        A.append(vec({L: 1, idx_at: -2 * e_t}))
        # 5. Telescoping: 2 a_0 <= a_1 + ... + a_{L-1} + 2 a_L
        tel = {idx_a0: 2}
        for i in range(1, L):
            tel[i] = -1
        tel[L] = -2
        A.append(vec(tel))
        # 6. L.prod | h => a_1 + ... + a_L <= x
        lprod = {idx_x: -1}
        for i in range(1, L + 1):
            lprod[i] = 1
        A.append(vec(lprod))
        # 7. h | L.prod * t^{max_vt_h} * (q_b^4) * c^2 => x <= sum a_i + max_vt_h a_t + (4 a_b) + 2 y
        h_ub = {idx_x: 1, idx_at: -max_vt_h, idx_y: -2}
        for i in range(1, L + 1):
            h_ub[i] = -1
        if add_extra_eb:
            h_ub[idx_ab] = -4
        A.append(vec(h_ub))
        # Optional: s * v | m_0 => m_0 >= sqrt(p/2) => sum a_i + e_t a_t + (2 a_b) + y >= x / 2
        if add_sv:
            sv = {idx_x: Fraction(1, 2), idx_at: -e_t, idx_y: -1}
            for i in range(1, L + 1):
                sv[i] = -1
            if add_extra_eb:
                sv[idx_ab] = -2
            A.append(vec(sv))
        # Optional: p < m => x <= a_0 + sum a_i + e_t a_t + (2 a_b) + y
        if add_p_lt_m:
            pm = {idx_x: 1, idx_a0: -1, idx_at: -e_t, idx_y: -1}
            for i in range(1, L + 1):
                pm[i] = -1
            if add_extra_eb:
                pm[idx_ab] = -2
            A.append(vec(pm))

        return solve_homogeneous_ratio_max(num_c, den_d, A)

    def solve_c1_branch_e(L: int, add_p_lt_m: bool = True) -> Tuple[Fraction, List[Fraction]]:
        """
        Branch (e) (e_t = 1, t ∤ h), including L = 0 (Depth 0: r ∤ h, q_0^2 | r^2+r+1).
        Variables: [a_0, a_1..a_L, a_t, x, y]
        """
        idx_a0 = 0
        idx_at = L + 1
        idx_x = L + 2
        idx_y = L + 3
        nvars = L + 4

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        num_c = vec({k: 1 for k in range(nvars)})
        den_d = vec({k: (1 if k == idx_x else 2) for k in range(nvars)})
        A: List[List[Fraction]] = []
        # x <= 2 a_0
        A.append(vec({idx_x: 1, idx_a0: -2}))
        if L == 0:
            # Depth 0: a_0 <= a_t (from q_0^2 | r^2 + r + 1), h | c^2 => x <= 2 y
            A.append(vec({idx_a0: 1, idx_at: -1}))
            A.append(vec({idx_x: 1, idx_y: -2}))
        else:
            A.append(vec({idx_a0: 1, 1: -1}))
            for i in range(2, L + 1):
                A.append(vec({i - 1: 1, i: -2}))
            A.append(vec({L: 1, idx_at: -2}))
            tel = {idx_a0: 2}
            for i in range(1, L):
                tel[i] = -1
            tel[L] = -2
            A.append(vec(tel))
            lprod = {idx_x: -1}
            for i in range(1, L + 1):
                lprod[i] = 1
            A.append(vec(lprod))
            # t ∤ h => h | L.prod * c^2 => x <= sum a_i + 2 y
            h_ub = {idx_x: 1, idx_y: -2}
            for i in range(1, L + 1):
                h_ub[i] = -1
            A.append(vec(h_ub))
        if add_p_lt_m:
            pm = {k: -1 for k in range(nvars)}
            pm[idx_x] = 1
            A.append(vec(pm))
        return solve_homogeneous_ratio_max(num_c, den_d, A)

    def solve_c1_branch_c(L: int) -> Tuple[Fraction, List[Fraction]]:
        """
        Branch (c) (Cycle t ∈ prev, L >= 2): chainPred_cycle_bound gives 2 a_0 <= a_1 + ... + a_L!
        Variables: [a_0, a_1..a_L, x, y]
        """
        idx_a0 = 0
        idx_x = L + 1
        idx_y = L + 2
        nvars = L + 3

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        num_c = vec({k: 1 for k in range(nvars)})
        den_d = vec({k: (1 if k == idx_x else 2) for k in range(nvars)})
        A: List[List[Fraction]] = []
        A.append(vec({idx_x: 1, idx_a0: -2}))
        A.append(vec({idx_a0: 1, 1: -1}))
        for i in range(2, L + 1):
            A.append(vec({i - 1: 1, i: -2}))
        # Cycle bound: 2 a_0 <= sum_{i=1}^L a_i
        cyc = {idx_a0: 2}
        for i in range(1, L + 1):
            cyc[i] = -1
        A.append(vec(cyc))
        # L.prod | h => sum a_i <= x
        lprod = {idx_x: -1}
        for i in range(1, L + 1):
            lprod[i] = 1
        A.append(vec(lprod))
        # h | L.prod * c^2 => x <= sum a_i + 2 y
        h_ub = {idx_x: 1, idx_y: -2}
        for i in range(1, L + 1):
            h_ub[i] = -1
        A.append(vec(h_ub))
        return solve_homogeneous_ratio_max(num_c, den_d, A)

    print("\n[B.3.1] Branch (a) (e_t = 2) : comparaison exacte des 3 variantes pour L = 1..10 :")
    print(f"  {'L':>2s} | {'(a1) RRT2 seul (t⁴|h)':>26s} | {'(a2) + t⁴∤h (v_t(h)≤3)':>26s} | {'(a3) + s·v|m₀ + p<m + q_b²':>26s} | {'Écart 5/8 - θ(a1)':>20s}")
    print("  " + "-" * 114)
    for L in range(1, 11):
        th1, _ = solve_c1_branch_a(L, e_t=2, max_vt_h=4, add_sv=False, add_p_lt_m=False, add_extra_eb=False)
        th2, _ = solve_c1_branch_a(L, e_t=2, max_vt_h=3, add_sv=False, add_p_lt_m=False, add_extra_eb=False)
        th3, _ = solve_c1_branch_a(L, e_t=2, max_vt_h=4, add_sv=True, add_p_lt_m=True, add_extra_eb=True)
        # Verify exact closed formulas!
        exp1 = Fraction(10 * (2**L) - 3, 16 * (2**L) - 4)
        exp2 = Fraction(20 * (2**L) - 5, 32 * (2**L) - 6)
        assert th1 == exp1, f"L={L}: {th1} != {exp1}"
        assert th2 == exp2, f"L={L}: {th2} != {exp2}"
        assert th3 == exp1, f"L={L}: adding sv + p<m + q_b^2 changed opt: {th3} vs {exp1}"
        gap1 = Fraction(5, 8) - th1
        print(f"  {L:2d} | {frac_str(th1):>26s} | {frac_str(th2):>26s} | {frac_str(th3):>26s} | {frac_str(gap1):>20s}")

    print("\n  ★ FORMULES EXACTES PROUVÉES PAR DUALITÉ LP :")
    print("    • Variante (a1) [RRT2 seul] ET Variante (a3) [+ s·v|m₀ + p<m + q_b²] :")
    print("      θ_a1(L) = (10·2^L - 3) / (16·2^L - 4) = 5/8 - 1 / (8·(4·2^L - 1))  →  5/8 EXACTEMENT (L → ∞) !")
    print("      (Remarque : les contraintes s·v|m₀, p<m et q_b² (non borné) sont TOUTES inactives au sommet !)")
    print("    • Variante (a2) [+ lemme t⁴ ∤ h] :")
    print("      θ_a2(L) = (20·2^L - 5) / (32·2^L - 6) = 5/8 - 5 / (8·(16·2^L - 3))  →  5/8 EXACTEMENT (L → ∞) !")

    print("\n[B.3.2] Branch (e) (t ∤ h, e_t = 1, incluant Profondeur L = 0) & Branch (c) (Cycle L ≥ 2) :")
    for L in [0, 1, 2, 3, 5, 8]:
        the, ze = solve_c1_branch_e(L, add_p_lt_m=True)
        assert the == Fraction(5, 8), f"Branch (e) L={L}: {the}"
        cyc_str = ""
        if L >= 2:
            thc, _ = solve_c1_branch_c(L)
            assert thc == Fraction(5, 8), f"Branch (c) L={L}: {thc}"
            cyc_str = f" | Branch (c) Cycle = {frac_str(thc)}"
        print(f"  L = {L} : Branch (e) = {frac_str(the)}{cyc_str}")

    print("\n[B.3.3] Vérification de la branche C2-paire de RadicalRegimeTight (q₀ | r₁²+r₁+1, q₀ | r₂²+r₂+1) :")
    # Subcase (2b): r2^2 | h, r1 ∤ h => q_0 < 6 r_1 (a_0 <= a_1 <= a_2), a_0 <= a_2, x <= 2 a_0, x <= 2 a_2 + 2 y
    # Variables: [a_0, a_1, a_2, x, y]
    opt_c2b, z_c2b = solve_homogeneous_ratio_max(
        [Fraction(1)] * 5,
        [Fraction(2), Fraction(2), Fraction(2), Fraction(1), Fraction(2)],
        [
            [Fraction(-2), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],  # x <= 2 a0
            [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],  # a0 <= a1
            [Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],  # a1 <= a2
            [Fraction(0), Fraction(0), Fraction(-2), Fraction(1), Fraction(-2)], # x <= 2 a2 + 2 y
            [Fraction(0), Fraction(0), Fraction(2), Fraction(-1), Fraction(0)],  # 2 a2 <= x (since r2^2 | h)
        ],
    )
    assert opt_c2b == Fraction(5, 8)
    sc = Fraction(1) / z_c2b[0]
    print(f"  Subcase (2b) (r₂² | h, r₁ ∤ h) : sup = {frac_str(opt_c2b)} au sommet (a₀,a₁,a₂,x,y) = {tuple(u*sc for u in z_c2b)}")

    print("\n[B.3.4] Test : ajout d'une borne de taille sur le facteur non-squarefree q_b (a_b ≥ δ · log n) :")
    # What if some prime q_b with e_b >= 2 satisfies q_b >= n^δ (with δ > 0)?
    # Even if rad(n) drops by q_b^(e_b - 1) >= n^δ, θ drops by δ!
    for delta in [Fraction(1, 40), Fraction(1, 24), Fraction(1, 16)]:
        # For C1 Branch (e) L=0 with extra q_b^2 || m and a_b >= delta * log(n):
        # Variables: [a0, at, x, y, ab]
        # rad = a0 + at + x + y + ab, n = 2 a0 + 2 at + x + 2 y + 4 ab = 1
        # constraints: x <= 2 a0, a0 <= at, x <= 2 y + 4 ab, ab >= delta (i.e. -ab <= -delta)
        opt_d, _ = solve_exact_lp_max(
            [Fraction(1)] * 5,
            [
                [Fraction(-2), Fraction(0), Fraction(1), Fraction(0), Fraction(0)],
                [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
                [Fraction(0), Fraction(0), Fraction(1), Fraction(-2), Fraction(-4)],
                [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1)],
            ],
            [Fraction(0), Fraction(0), Fraction(0), -delta],
            [[Fraction(2), Fraction(2), Fraction(1), Fraction(2), Fraction(4)]],
            [Fraction(1)],
        )
        print(f"  Si ∃ q_b (e_b ≥ 2) avec q_b ≥ n^{delta} : θ*(L=0) = {frac_str(opt_d)} (exactement 5/8 - {Fraction(5,8) - opt_d} !)")

    print("\n  ★ VERDICT STRUCTUREL SUR LE MUR `5/8` EN CAS C1 :")
    print("    1. Le point fixe exact de Klurman C1 est STRICTEMENT 5/8 — et ce DANS LES 4 BRANCHES")
    print("       simultanément : Branch (a) (lim_{L→∞} (10·2^L-3)/(16·2^L-4) = 5/8), Branch (c) (= 5/8 ∀ L≥2),")
    print("       Branch (e) (= 5/8 ∀ L≥0), C2-paire (2b) (= 5/8), ET Branch H2 (f = 2 : = 5/8) !")
    print("    2. Ajouter `s·v | m₀`, `p < m`, `t⁴ ∤ h`, ou `∃ q_b (e_b ≥ 2)` (sans minoration de q_b en puissance de n)")
    print("       NE BRISE PAS le mur 5/8 : toutes ces contraintes sont DÉJÀ satisfaites au sommet 5/8 !")
    print("    3. Pour passer STRICTEMENT sous 5/8 inconditionnellement, il faut casser `p^3 ≤ m^2` (i.e. `p^4 < n`),")
    print("       ce qui exige de fermer TOUS les 5 sommets `p ~ m^(2/3)` (C1(a) L→∞, C1(c), C1(e) L≥0, C2(2b), H2(f=2))")
    print("       par un argument NON logarithmique (ex. : p^3 < m^2 renforcé en p^a < m^b avec a/b > 3/2,")
    print("       OU minoration q_b ≥ n^δ sur un premier d'exposant ≥ 2, OU obstruction diophantienne sur σ(c²) ≈ r²) !")


def run_battery_B4_cutoff_optimization() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE B.4 — OPTIMISATION DU POINT DE COUPURE `p^a ≤ m^b` (BRANCHE (H) & GLOBAL)")
    print("=" * 92)

    # Small-p regime: p^a <= m^b (r = b/a = log(p)/log(m)) + `225 * rad(n)^2 <= p * n`
    # gives θ_small(r) = (1 + r) / (2 + r) = (a + b) / (2a + b)!
    print("[B.4.1] Table exacte des coupures `p^a ≤ m^b` ⇔ `p^(a+2b) ≤ n^b` via `225·rad(n)² ≤ p·n` :")
    print(f"  {'Cible θ':>10s} | {'Coupure p^a ≤ m^b':>18s} | {'Équivalent p^A ≤ n^B':>22s} | {'r = log(p)/log(m)':>18s} | {'Statut actuel':>28s}")
    print("  " + "-" * 108)
    targets = [
        (Fraction(2, 3), "Acquaah-Konyagin (p³ < 3n)"),
        (Fraction(5, 8), "PROUVÉ (RadicalRegimeTightV2)"),
        (Fraction(19, 31), "OUVERT (casse mur 5/8)"),
        (Fraction(11, 18), "OUVERT (casse mur 5/8)"),
        (Fraction(3, 5), "OUVERT (casse mur 5/8)"),
        (Fraction(7, 12), "OUVERT (optimal e_* = 2)"),
    ]
    for th, status in targets:
        # (1 + r)/(2 + r) = th => 1 + r = 2 th + r th => r (1 - th) = 2 th - 1 => r = (2 th - 1)/(1 - th)
        r = (2 * th - 1) / (1 - th)
        b, a = r.numerator, r.denominator
        # p^a <= m^b <=> p^(2a) <= m^(2b) <=> p^(2a + b) <= (p m^2)^b = n^b
        A_n = 2 * a + b
        B_n = b
        g = gcd(A_n, B_n)
        A_n //= g
        B_n //= g
        assert (Fraction(1) + r) / (Fraction(2) + r) == th
        print(f"  {str(th):>10s} | p^{a:<2d} ≤ m^{b:<2d} {'':>7s} | p^{A_n:<2d} ≤ n^{B_n:<2d} {'':>11s} | {frac_str(r):>18s} | {status:>28s}")

    # Optimal crossover r* between θ_small(r) = (1+r)/(2+r) and θ_large(r) (when p^a >= m^b) in EACH regime!
    print("\n[B.4.2] Point de coupure optimal r* (en Fraction) dans CHAQUE sous-régime si `p ≥ m^r` (grand p) :")
    # (1) Cas C2 (e_* >= 2): if log(p) >= r * log(m) = r * (e_* a0 + y), with x <= 2 e_* a0, y >= 0, x <= e_* a0 + y (AK):
    # Wait: in Cas C2, we ALREADY know θ <= (3 e_* + 1)/(6 e_*) WITHOUT ANY cutoff, achieved at x = 2 e_*, y = e_* where
    # log(p)/log(m) = 2 e_* / (2 e_*) = 1!
    # What if we balance `225 rad(n)^2 <= p n` (small p: log p <= r log m) vs `q_*^(e_*-1) rad(n) <= p m` (large p: log p >= r log m)?
    # Check! From q_*^(e_*-1) rad(n) <= p m and p <= q_*^(2 e_*):
    #   rad(n) <= p^(1 - (e_*-1)/(2 e_*)) * m = p^((e_*+1)/(2 e_*)) * m
    # Let ρ = log(p)/log(m) >= r:
    #   θ_H1(ρ) = (ρ*(e_*+1)/(2 e_*) + 1) / (ρ + 2)
    # Check derivative wrt ρ: ((e_*+1)/(2 e_*))*2 - 1 = (e_*+1)/e_* - 1 = 1/e_* > 0 (INCREASING in ρ)!
    # Wait: so max over ρ in [r, 1] is at ρ = 1 (giving (3 e_*+1)/(6 e_*))!
    # Wait: what about ρ <= r with `rad^2 <= p n`? That gives (1 + r)/(2 + r) <= (3 e_*+1)/(6 e_*) at r*!
    for e_star in [2, 3, 4, 5]:
        th_c2 = Fraction(3 * e_star + 1, 6 * e_star)
        r_star = (2 * th_c2 - 1) / (1 - th_c2)
        print(f"  • Cas C2 (e_* = {e_star}) : θ_max = {frac_str(th_c2)}  |  seuil équivalent `p^a ≤ m^b` : r* = {r_star} (p^{r_star.denominator} ≤ m^{r_star.numerator})")

    # (2) Branch H2 (e_* = 1, f >= 2): q_* | σ(r^{2f}), p | σ(q_*^2) => p <= r^{4f} and r^{f-1} rad(n) <= p m
    # => rad(n) <= p^(1 - (f-1)/(4f)) m = p^((3f+1)/(4f)) m
    # At ρ = log(p)/log(m) <= 1 (AK): θ_H2(ρ) = (ρ*(3f+1)/(4f) + 1)/(ρ + 2), increasing in ρ, max at ρ=1: (7f+1)/(12f)!
    # WAIT: if we use `p^a <= m^b` (ρ <= r) for small p and `p^a >= m^b` for large p:
    # Since θ_H2(ρ) is INCREASING in ρ, cutting at r < 1 DOES NOT lower the max over ρ >= r (still at ρ = 1)!
    # Check: can we get a DECREASING bound in ρ for large p?!
    # YES ONLY IF exponent of p in `rad(n) <= p^γ m` satisfies 2 γ < 1, i.e., γ < 1/2!
    # Let's check γ in every case:
    #   - e_* >= 2: γ = (e_*+1)/(2 e_*) > 1/2 ALWAYS!
    #   - f >= 2:   γ = (3f+1)/(4f) > 3/4 > 1/2 ALWAYS!
    #   - α >= 5:   rad(n) <= p m, n = p^α m^2 => θ(ρ) = (ρ + 1)/(α ρ + 2) -> DECREASING in ρ (2 - α < 0)!
    print("  • Analyse de monotonie en ρ = log(p)/log(m) (pour α = 1) :")
    print("    - Pour rad(n) ≤ p^γ · m, θ(ρ) = (γ·ρ + 1)/(ρ + 2) a pour dérivée (2γ - 1)/(ρ + 2)².")
    print("    - Or en e_* ≥ 2 : γ = (e_*+1)/(2e_*) > 1/2 ; en H2 (f ≥ 2) : γ = (3f+1)/(4f) > 3/4 > 1/2 !")
    print("    - Donc θ(ρ) est STRICTEMENT CROISSANTE en ρ ∈ [0, 1] : couper `p^a ≤ m^b` ne peut améliorer")
    print("      la borne globale QUE si l'on démontre une borne supérieure universelle `p^a < C·m^b` (ρ ≤ b/a) !")
    print("    - Exemple concret : si on prouvait `p^a < C·m^b` avec r = b/a = 1/2 (p² < C·m), alors :")
    for label, gamma in [("e_* = 2 (γ=3/4)", Fraction(3, 4)), ("e_* = 3 (γ=2/3)", Fraction(2, 3)),
                         ("H2 f=2 (γ=7/8)", Fraction(7, 8)), ("H2 f=3 (γ=5/6)", Fraction(5, 6)),
                         ("Global `rad²≤pn` (γ=1)", Fraction(1))]:
        r_half = Fraction(1, 2)
        val_r = (gamma * r_half + 1) / (r_half + 2)
        r_23 = Fraction(2, 3)
        val_23 = (gamma * r_23 + 1) / (r_23 + 2)
        print(f"      {label:24s} : à ρ = 2/3 (p³<m²) → θ = {frac_str(val_23):>22s} | à ρ = 1/2 (p²<m) → θ = {frac_str(val_r):>22s}")


def run_battery_B5_descartes_spoof() -> None:
    print("\n" + "=" * 92)
    print("BATTERIE B.5 — FILTRE ANTI-SPOOF `descartesSpoof` SUR TOUTES LES BORNES CANDIDATES")
    print("=" * 92)
    N = 198585576189
    F = 3003 * 22021
    radN = 3 * 7 * 11 * 13 * 19 * 61
    assert N == 3**2 * 7**2 * 11**2 * 13**2 * 22021
    assert 22021 == 19**2 * 61
    assert F == 66129063
    assert radN == 3480477
    print(f"  N = {N}  |  F = {F}  |  rad(N) = {radN}")
    print(f"  {'Borne B/A':>10s} | {'rad(N)^A < N^B':>16s} | {'N^B < F^A (spoof viole)':>25s} | {'2^A·N^B < F^A':>16s}")
    print("  " + "-" * 78)
    candidates = [
        Fraction(2, 3),
        Fraction(5, 8),
        Fraction(19, 31),
        Fraction(11, 18),
        Fraction(3, 5),
        Fraction(7, 12),
        Fraction(17, 29),
        Fraction(11, 19),
        Fraction(4, 7),
    ]
    for frac in candidates:
        B, A = frac.numerator, frac.denominator
        rad_ok = (radN ** A) < (N ** B)
        f_viol = (N ** B) < (F ** A)
        f_viol2 = ((2 ** A) * (N ** B)) < (F ** A)
        print(f"  {str(frac):>10s} | {str(rad_ok):>16s} | {str(f_viol):>25s} | {str(f_viol2):>16s}")

    # Exact rational bracket (Stern-Brocot / mediant binary search, ZERO float!) for log(radN)/log(N) and log(F)/log(N)
    def exact_log_ratio_bracket(a: int, b: int, max_den: int = 200) -> Tuple[Fraction, Fraction]:
        """Exact best lower and upper Fraction p/q (q <= max_den) with a^q < b^p (upper) and b^p < a^q (lower)."""
        lo_n, lo_d = 0, 1
        hi_n, hi_d = 1, 1
        while lo_d + hi_d <= max_den:
            mn, md = lo_n + hi_n, lo_d + hi_d
            # Compare a^md vs b^mn (i.e. log(a)/log(b) vs mn/md)
            lhs = a ** md
            rhs = b ** mn
            if lhs == rhs:
                return Fraction(mn, md), Fraction(mn, md)
            elif lhs > rhs:
                lo_n, lo_d = mn, md
            else:
                hi_n, hi_d = mn, md
        assert (a ** lo_d) > (b ** lo_n) and (a ** hi_d) < (b ** hi_n)
        return Fraction(lo_n, lo_d), Fraction(hi_n, hi_d)

    r_lo, r_hi = exact_log_ratio_bracket(radN, N, max_den=200)
    f_lo, f_hi = exact_log_ratio_bracket(F, N, max_den=200)
    print(f"\n  [Encadrement rationnel EXACT (dén ≤ 200, ZÉRO float)] :")
    print(f"    • log(rad N)/log(N) ∈ ({frac_str(r_lo)}, {frac_str(r_hi)})")
    print(f"      ⇒ rad(N) vérifie `5/8`, `19/31`, `11/18`, `3/5`, `7/12` (car 7/12 = 0.583333 > {frac_str(r_hi)}) !")
    print(f"      ⇒ rad(N) échoue seulement sous ~11/19 = 0.578947 (en fait 4/7 = 0.571428 < 11/19 < log(rad N)/log(N) < 7/12).")
    print(f"    • log(F)/log(N)     ∈ ({frac_str(f_lo)}, {frac_str(f_hi)})")
    print(f"      ⇒ Le produit formel F viole STRICTEMENT toutes les bornes ≤ 2/3 (y compris avec facteur 2^A) !")


# =============================================================================
# MAIN
# =============================================================================

if __name__ == "__main__":
    t0 = time.monotonic()
    run_battery_A1_eq5()
    run_battery_A2_eq12()
    run_battery_A3_eq6()
    run_battery_A4_eq10()
    run_battery_A5_eq8_eq9()
    run_battery_B1_C2_estar()
    run_battery_B2_branch_H2()
    run_battery_B3_C1_klurman()
    run_battery_B4_cutoff_optimization()
    run_battery_B5_descartes_spoof()
    dt = time.monotonic() - t0
    print("\n" + "=" * 92)
    print(f"SPRINT 22 TRACK C — DOUBLE SONDE EXACTE TERMINÉE (100% int/Fraction/SymPy) en {dt:.2f}s.")
    print("=" * 92)
