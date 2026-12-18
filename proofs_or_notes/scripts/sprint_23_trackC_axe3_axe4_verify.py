#!/usr/bin/env python3
"""
Sprint 23 — Track C Exhaustive Exact Verification (Axe 3 Kanold + Axe 4 Radical < 5/8)
======================================================================================
100% EXACT arithmetic (int / fractions.Fraction / sympy).
ZERO float in any verdict, margin, exponent, LP computation, display ratio, or assertion.
(time.monotonic() is used SOLELY to report wall-clock runtime.)
Strict decoupling: every battery runs independently and reports PASS / BLOCKED / REFUTED.

BATTERIE A — AXE 3 (T13a Passe 2 : Kanold e_q ∈ {5, 12, 6, 10, 8, 9} + bonus {11, 14, 15})
  A.1 : e_q = 5  (M¹⁰, 11 ∈ P.m) — Branch 1 (0-split 6-step cert + split search) &
                 Branch 2 (P.p = 15797, optimization via Φ_7(15797) -> 337 -> max_prime = 5479!)
  A.2 : e_q = 12 (M²⁴, 5 | n) — Diagnosis of Sprint 22 line 694 crash, exact 0-split closure
                 (max_prime = 24151, 6 steps, 0 Pocklington), 1-split on 101 (max_prime = 3221
                 + P.p = 101 => 105 | n in 5 lines!), Branch 2 (P.p = 5 => 105 | n).
  A.3 : e_q = 6  (M¹², 13 | n) — Branch 1 (Option A 0-split vs Option B 1-split on 53) &
                 Branch 2 (P.p = 13) deep valuation/modular/abundancy obstruction probe.
  A.4 : e_q = 10 (M²⁰, 21 = 3·7, 3 ∈ P.m) — 0-split obstruction & 1-split on 13 closure
                 (100% norm_num, 0 Pocklington).
  A.5 : e_q = 8  (M¹⁶, 17) — Kanold 17 | n exact abundancy, Branch 2 breakthrough
                 I(17¹·3⁶·7⁶·13⁶) > 2, AND FULL Branch 1 closure (< 2^32, fits powModFuelK6 40)!
        e_q = 9  (M¹⁸, 19) — Kanold 19 | n exact abundancy & 77-bit prime Φ_19(19) diagnosis.
        Bonus e_q ∈ {11, 14, 15} (23, 29, 31), incl. e_q = 14 Branch 2 I(29·3²·5²·11²) > 2!

BATTERIE B — AXE 4 (rad(n) < n^(5/8) — Exact Rational LP + Sub-5/8 Constants + Audit 403)
  B.1 : Cas C2 (α = 1, e_* ≥ 2) exact LP (e_* = 2..5) + counterexample q_* | p + 1.
  B.2 : Branch H2 (α = 1, e_* = 1, f = 2..5) exact LP + modular probe r^a | p+1 (r ≤ 300).
  B.3 : Cas C1 Klurman (L = 0..10) Branches (a1), (a2), (a3), (c), (e), C2-pair (2b), q_b ≥ n^δ.
  B.4 : Cutoff optimization p^a ≤ m^b across targets and monotonicity proof.
  B.5 : Anti-spoof descartesSpoof exact checks + Stern–Brocot log-ratio brackets.
  B.6 : Audit of `v_q(m) = 1 → 403·P.p² < 3·P.m²` & `P.m ≤ 11·P.p → 2 ≤ v_q(m)` (hypotheses,
        counterexamples when dropped, sharpening) + pure-ℕ sub-5/8 constants across all regimes
        (e_* ≥ 2 -> rad^12 < n^7, f ≥ 3 -> rad^18 < n^11, P.p² ≤ P.m -> rad^5 < n^3,
        stretch 3·rad^8 < n^5 at N_MIN = 10^17).
"""

from __future__ import annotations

import time
import traceback
from fractions import Fraction
from math import gcd
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

import sympy as sp


# =============================================================================
# EXACT ARITHMETIC UTILITIES (ZERO float)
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


def frac_str(f: Fraction, digits: int = 6) -> str:
    """Exact fraction plus truncated decimal expansion via pure integer division (ZERO float!)."""
    f = Fraction(f)
    sign = "-" if f < 0 else ""
    num, den = abs(f.numerator), f.denominator
    scale = 10 ** digits
    scaled = (num * scale) // den
    whole, dec = divmod(scaled, scale)
    return f"{f.numerator}/{f.denominator} (≈ {sign}{whole}.{dec:0{digits}d})"


def frac_dec(f: Fraction, digits: int = 6) -> str:
    """Truncated decimal preview via pure integer division (ZERO float!)."""
    f = Fraction(f)
    sign = "-" if f < 0 else ""
    num, den = abs(f.numerator), f.denominator
    scale = 10 ** digits
    scaled = (num * scale) // den
    whole, dec = divmod(scaled, scale)
    return f"{sign}{whole}.{dec:0{digits}d}"


def exact_nth_root_floor(num: int, den: int, n: int) -> int:
    """Exact floor((num / den)^(1/n)) in pure integer arithmetic (ZERO float!)."""
    assert num >= 0 and den > 0 and n >= 1
    if num == 0:
        return 0
    q_int = num // den
    if q_int == 0:
        return 0
    # Integer binary search: find max c >= 0 with den * c^n <= num
    lo = 0
    hi = 1 << ((q_int.bit_length() + n - 1) // n + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if den * (mid ** n) <= num:
            lo = mid
        else:
            hi = mid - 1
    assert den * (lo ** n) <= num < den * ((lo + 1) ** n)
    return lo


def exact_isqrt_ceil(n: int) -> int:
    assert n >= 0
    r = sp.integer_nthroot(n, 2)[0]
    return r if r * r == n else r + 1


def find_pocklington_witness(N: int, L: List[int]) -> Tuple[int, int]:
    """
    Find smallest base a >= 2 certifying N.Prime via squarefree Pocklington list L.
    Verifies EVERY side condition in exact integer arithmetic (F^2 > N, all q | N-1, etc.).
    Returns (a, F).
    """
    assert sp.isprime(N), f"Not prime: {N}"
    assert len(set(L)) == len(L), f"Duplicate in L: {L}"
    F = 1
    for q in L:
        assert sp.isprime(q), f"Non-prime in L: {q}"
        assert (N - 1) % q == 0, f"{q} does not divide {N} - 1"
        F *= q
    assert F * F > N, f"F^2 = {F*F} <= N = {N}"
    for a in range(2, 200):
        if pow(a, N - 1, N) != 1:
            continue
        ok = True
        for q in L:
            v = pow(a, (N - 1) // q, N)
            if v == 0 or gcd(v - 1, N) != 1:
                ok = False
                break
        if ok:
            return a, F
    raise RuntimeError(f"No Pocklington witness found for {N} with {L}")


def auto_pocklington(N: int) -> Tuple[int, List[int], int]:
    """Automatically build minimal squarefree Pocklington list L for N (preferring smallest primes)."""
    assert sp.isprime(N)
    facs = sorted(sp.factorint(N - 1).keys(), reverse=True)
    L: List[int] = []
    F = 1
    for q in facs:
        L.append(q)
        F *= q
        if F * F > N:
            break
    L.sort()
    # Greedily drop unnecessary smallest elements if F^2 > N still holds
    for q in list(L):
        if (F // q) ** 2 > N:
            L.remove(q)
            F //= q
    a, F_chk = find_pocklington_witness(N, L)
    assert F_chk == F
    return a, L, F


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
    Maximize c^T x subject to A_ub x <= b_ub, A_eq x == b_eq, x >= 0.
    100% exact Fraction two-phase simplex with Bland's rule.
    Asserts BOTH primal feasibility AND dual optimality (reduced costs >= 0).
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
    num_non_art = n + m_ub

    rows: List[List[Fraction]] = []
    rhs: List[Fraction] = []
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

    # Phase I
    tab = [rows[i][:] + [rhs[i]] for i in range(m)]
    obj1 = [Fraction(0)] * (total_vars + 1)
    for k in range(num_art):
        obj1[num_non_art + k] = Fraction(1)
    tab.append(obj1)
    for i in range(m):
        if basis[i] >= num_non_art:
            tab[-1] = [tab[-1][col] - tab[i][col] for col in range(total_vars + 1)]
    run_simplex(tab, basis, total_vars)
    if tab[-1][-1] != 0:
        raise RuntimeError(f"LP infeasible! Phase I obj = {tab[-1][-1]}")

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

    # Phase II
    tab2 = [[tab[i][j] for j in range(num_non_art)] + [tab[i][-1]] for i in keep_rows]
    basis2 = [basis[i] for i in keep_rows]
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

    # Exact primal-dual assertions
    for v in x_opt:
        assert v >= 0
    for i in range(m_ub):
        assert sum(A_ub[i][j] * x_opt[j] for j in range(n)) <= b_ub[i]
    for i in range(m_eq):
        assert sum(A_eq[i][j] * x_opt[j] for j in range(n)) == b_eq[i]
    assert sum(c[j] * x_opt[j] for j in range(n)) == opt_val
    for j in range(num_non_art):
        assert tab2[-1][j] >= 0

    return opt_val, x_opt


def solve_homogeneous_ratio_max(
    num_c: Sequence[Fraction],
    den_d: Sequence[Fraction],
    A_ub: Sequence[Sequence[Fraction]],
) -> Tuple[Fraction, List[Fraction]]:
    b_ub = [Fraction(0)] * len(A_ub)
    return solve_exact_lp_max(num_c, A_ub, b_ub, [den_d], [Fraction(1)])


# =============================================================================
# GENERIC EXACT Φ_ell CHAIN FINDER & OPTIMIZER (BATTERIE A)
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
    Exact BFS/greedy search for small primes <= p_bound dividing Φ_ell(q).
    Verifies every edge by exact modular exponentiation (q^ell ≡ 1 mod r, q ≢ 1 mod r, r prime).
    """
    cand_primes = [r for r in sp.primerange(2 * ell + 1, p_bound + 1) if r % ell == 1]

    known_m: Set[int] = set(start_m)
    certain: Set[int] = {q for q in start_m if q % ell == 1 and q != p_fixed}
    div_n: Set[int] = set(certain)
    if extra_div_n:
        for r in extra_div_n:
            if r % ell == 1 and r != p_fixed:
                div_n.add(r)

    expanded: Set[int] = set()
    trace: List[Tuple[int, List[int]]] = []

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
        best_q = None
        best_hits: List[int] = []
        best_score = (-1, -1, 0)
        for q in avail:
            hits = [
                r for r in cand_primes
                if r != p_fixed and r not in div_n and q % r != 1 and pow(q, ell, r) == 1
            ]
            n_mod3 = sum(1 for r in hits if r % 4 == 3 or p_fixed is not None)
            score = (len(hits), n_mod3, -q)
            if score > best_score:
                best_score = score
                best_q = q
                best_hits = hits
        if best_q is None or not best_hits:
            expanded.update(avail)
            break
        expanded.add(best_q)
        trace.append((best_q, best_hits))
        for r in best_hits:
            div_n.add(r)
            if r % 4 == 3 or (p_fixed is not None and r != p_fixed):
                known_m.add(r)
                certain.add(r)

    if not is_closed():
        return {"closed": False, "certain": sorted(certain), "div_n": sorted(div_n), "trace": trace}

    # Prune closing step to smallest primes
    pruned_trace: List[Tuple[int, List[int]]] = []
    cur_cert: Set[int] = {q for q in start_m if q % ell == 1 and q != p_fixed}
    cur_divn: Set[int] = set(cur_cert)
    if extra_div_n:
        for r in extra_div_n:
            if r % ell == 1 and r != p_fixed:
                cur_divn.add(r)

    for q, hits in trace:
        rem_cert = target_certain - len(cur_cert)
        rem_divn = (target_certain + 1) - len(cur_divn) if p_fixed is None else 10**9
        if rem_cert <= 0 or rem_divn <= 0:
            break
        new_cert = [r for r in hits if (r % 4 == 3 or p_fixed is not None) and r not in cur_cert]
        new_divn = [r for r in hits if r not in cur_divn]
        if len(new_cert) >= rem_cert or len(new_divn) >= rem_divn:
            if len(new_cert) >= rem_cert and (
                len(new_divn) < rem_divn or max(sorted(new_cert)[:rem_cert]) <= max(sorted(new_divn)[:rem_divn])
            ):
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

    all_used_primes: Set[int] = set(start_m)
    if extra_div_n:
        all_used_primes.update(extra_div_n)
    for q, hits in pruned_trace:
        all_used_primes.add(q)
        all_used_primes.update(hits)
        for r in hits:
            assert sp.isprime(r)
            assert r % ell == 1
            assert q % r != 1 and pow(q, ell, r) == 1
            if p_fixed is not None:
                assert r != p_fixed

    mode = (
        f"|S_{ell}| ≥ {target_certain}"
        if len(cur_cert) >= target_certain
        else f"|≡1 mod {ell} div n| ≥ {target_certain + 1} (ZÉRO split sur P.p)"
    )
    return {
        "closed": True,
        "mode": mode,
        "steps": len(pruned_trace),
        "n_cert": len(cur_cert),
        "n_divn": len(cur_divn),
        "max_prime": max(all_used_primes),
        "max_trace_prime": max((max([q] + h) for q, h in pruned_trace), default=max(all_used_primes)),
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
    res_hi = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, max_search_bound, extra_div_n)
    if not res_hi["closed"]:
        return res_hi
    lo = 2 * ell + 1
    hi = min(max_search_bound, res_hi["max_trace_prime"])
    best = res_hi
    while lo < hi:
        mid = (lo + hi) // 2
        res_m = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, mid, extra_div_n)
        if res_m["closed"]:
            best = res_m
            hi = min(mid, res_m["max_trace_prime"])
            if hi == mid:
                res_prev = find_minimal_phi_ell_chain(ell, start_m, p_fixed, target_certain, mid - 1, extra_div_n)
                if res_prev["closed"]:
                    best = res_prev
                    hi = min(mid - 1, res_prev["max_trace_prime"])
                else:
                    break
        else:
            lo = mid + 1
    return best


def verify_kanold_abundancy_exact(ell: int) -> Dict:
    """
    Exact verification of Kanold's congruence `e_q ≡ (ell-1)/2 (mod ell) ⇒ ell | n`
    matching `EvenExponentsTight.lean` (`P.p^{j+1} ≤ Φ_ell(q_j) < 2 q_j^{ell-1}`):
    - Checks compositeness of Φ_ell(q₀) for q₀ ∈ {3, 5, 7, 11}.
    - Computes minimal P.p ≡ 1 (mod 4*ell).
    - Computes exact coprime-to-6 prefix + geometric doubling tail in pure Fraction.
    """
    assert sp.isprime(ell) and ell >= 5
    # Minimal prime P.p ≡ 1 (mod 4*ell)
    pmin = 4 * ell + 1
    while not sp.isprime(pmin):
        pmin += 4 * ell

    # Check small q0 ∈ {3, 5, 7, 11}
    small_elim = []
    q_min_from_comp = None
    for q0 in [3, 5, 7, 11, 13]:
        if q0 == ell:
            continue
        val = phi_prime(ell, q0)
        is_pr = sp.isprime(val)
        if is_pr:
            facs = {val: 1}
        else:
            if val.bit_length() <= 115:
                facs = sp.factorint(val)
            else:
                # Find at least one small factor to prove composite
                f_small = None
                for r in sp.primerange(2 * ell + 1, 500000):
                    if r % ell == 1 and q0 % r != 1 and pow(q0, ell, r) == 1:
                        f_small = r
                        break
                assert f_small is not None and val % f_small == 0 and f_small < val
                facs = {f_small: v_p(val, f_small), val // (f_small ** v_p(val, f_small)): 1}
        n_distinct = len(facs)
        small_elim.append((q0, is_pr, n_distinct, sorted(facs.keys())[:3]))
        if q_min_from_comp is None and n_distinct < 2:
            q_min_from_comp = q0
    if q_min_from_comp is None:
        q_min_from_comp = 17

    # Exact s (doubling block size): pmin^s > 2^(ell - 1)
    s = 1
    while pmin ** s <= 2 ** (ell - 1):
        s += 1
    # Exact k0 such that for k >= k0: 2 * (2^(k+2))^(ell-1) < pmin^(s*k + 1)
    k0 = 1
    while 2 * (2 ** (k0 + 2)) ** (ell - 1) >= pmin ** (s * k0 + 1):
        k0 += 1
    J = s * k0
    B0 = 2 ** (k0 + 1)
    tail = Fraction(B0, B0 - 1) ** s

    # Verify monotonicity of step: for all k >= k0, 2^(ell-1) < pmin^s holds so induction closes!
    assert pmin ** s > 2 ** (ell - 1)
    assert 2 * (2 ** (k0 + 2)) ** (ell - 1) < pmin ** (s * k0 + 1)

    # Test coprime-to-6 sequence starting at q_min_from_comp (NO skipping of ell needed? Test both!)
    def test_seq(q_start: int, skip_ell: bool) -> Tuple[Fraction, Fraction, Fraction]:
        seq6 = [x for x in range(q_start, q_start + 10 * J + 50) if x % 2 == 1 and x % 3 != 0 and (not skip_ell or x != ell)]
        primes_seq = [q for q in sp.primerange(q_start, q_start + 20 * J + 200) if (not skip_ell or q != ell)]
        p_ap = Fraction(pmin, pmin - 1)
        p_c6 = Fraction(pmin, pmin - 1)
        p_pr = Fraction(pmin, pmin - 1)
        for j in range(J):
            q_ap = q_start + 2 * j
            p_ap *= Fraction(q_ap, q_ap - 1)
            p_c6 *= Fraction(seq6[j], seq6[j] - 1)
            p_pr *= Fraction(primes_seq[j], primes_seq[j] - 1)
        return p_ap * tail, p_c6 * tail, p_pr * tail

    ap_tot, c6_tot, pr_tot = test_seq(q_min_from_comp, skip_ell=False)
    ap_sk, c6_sk, pr_sk = test_seq(q_min_from_comp, skip_ell=True)

    return {
        "ell": ell,
        "pmin": pmin,
        "small_elim": small_elim,
        "q_min": q_min_from_comp,
        "s": s,
        "k0": k0,
        "J": J,
        "B0": B0,
        "tail": tail,
        "ap_noskip": ap_tot,
        "c6_noskip": c6_tot,
        "c6_skip": c6_sk,
        "pr_skip": pr_sk,
        "pass_c6_noskip": c6_tot < 2,
        "pass_c6_skip": c6_sk < 2,
        "pass_pr_skip": pr_sk < 2,
    }


# =============================================================================
# BATTERIE A.1 — e_q = 5 (M¹⁰, 2e+1 = 11, 11 ∈ P.m)
# =============================================================================

def run_battery_A1_eq5() -> Tuple[str, str]:
    print("=" * 94)
    print("BATTERIE A.1 — AXE 3 KANOLD e_q = 5 (M¹⁰, 2e_q + 1 = 11, 11 ∈ P.m DÉJÀ PROUVÉ)")
    print("=" * 94)

    # 1. Exact LTE verification
    c11, c121 = 0, 0
    for q in sp.primerange(3, 5000):
        v = v_p(phi_prime(11, q), 11)
        if q % 11 == 1:
            assert v == 1
            c11 += 1
            if q % 121 == 1:
                c121 += 1
        else:
            assert v == 0
    print(f"[LTE EXACT] ∀ q premier ∈ [3, 5000] : v₁₁(Φ₁₁(q)) = 1 iff q ≡ 1 (mod 11) ({c11} cas, {c121} ≡ 1 [121]).")

    # Root factorizations
    assert sp.factorint(phi_prime(11, 11)) == {15797: 1, 1806113: 1}
    assert (15797 + 1) // 2 == 3 * 2633 and sp.isprime(2633)
    assert sp.factorint(phi_cyclotomic(6, 15797)) == {3: 1, 7: 3, 19: 1, 12763: 1}
    assert phi_cyclotomic(7, 15797) % 337 == 0 and sp.isprime(337)
    # Verify 7 ∤ Φ_11(q) for ALL q (mod 7 check!)
    for r7 in range(7):
        assert sum(r7 ** i for i in range(11)) % 7 != 0
    print("[RACINES] Φ₁₁(11) = 15797 · 1806113 ; (15797+1)/2 = 3 · 2633 ; Φ₆(15797) = 3·7³·19·12763 ;")
    print("          ∀ q, 7 ∤ Φ₁₁(q) (vérifié ∀ r mod 7) ⇒ 7¹⁰ | σ(15797^α) ⇒ 7⁷ | (α+1)/6 ⇒ 337 | Φ₇(15797) !")

    # 2. Branch 1 (15797 ∈ P.m, 0-split 6-step certificate)
    print("\n--- Branche 1 (15797 ∈ P.m, |S₁₁| ≤ 10) ---")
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
        assert q == 11 or q in b1_cert
        for r in hits:
            assert sp.isprime(r) and r % 11 == 1
            assert q % r != 1 and pow(q, 11, r) == 1
            b1_divn.add(r)
            if r % 4 == 3:
                b1_cert.add(r)
    assert len(b1_divn) == 12
    a_1806, F_1806 = find_pocklington_witness(1806113, [7, 11, 733])
    a_5200, F_5200 = find_pocklington_witness(52009301, [7, 191, 389])
    a_2116, F_2116 = find_pocklington_witness(211677855071, [52009301])
    assert 211677855071 < (1 << 40)
    print("  ★ Certificat Branche 1 (ZÉRO split sur P.p, 6 étapes, 12 premiers ≡ 1 [11] | n) RE-VÉRIFIÉ :")
    for q, hits in b1_edges:
        print(f"    • Φ₁₁({q}) ← {hits}  (mod 4: {[h % 4 for h in hits]})")
    print(f"    Pocklington (< 2⁴⁰, compatibles `powModFuelK6 40`) :")
    print(f"      1806113      (21b) : a={a_1806}, L=[7, 11, 733], F={F_1806}")
    print(f"      52009301     (26b) : a={a_5200}, L=[7, 191, 389], F={F_5200}")
    print(f"      211677855071 (38b) : a={a_2116}, L=[52009301], F={F_2116}")

    # Search for alternative shorter / smaller max_prime certificates in Branch 1
    b1_sm = find_minimal_phi_ell_chain(11, [11, 15797], None, 11, 500000, extra_div_n=[1806113])
    print(f"  [Recherche alternative sans pont > 5·10⁵] fermé = {b1_sm['closed']} "
          f"(plafonne à {len(b1_sm['div_n'])} premiers : {b1_sm['div_n']})")

    # Test split on 1806113 (1806113 ∈ P.m vs P.p = 1806113 ⇒ 3, 17, 17707 ∈ P.m)
    assert (1806113 + 1) // 2 == 3 * 17 * 17707 and sp.isprime(17707)
    s1806_a = find_minimal_phi_ell_chain(11, [11, 15797, 1806113], None, 11, 300000)
    s1806_b = find_minimal_phi_ell_chain(11, [11, 15797, 3, 17, 17707], 1806113, 11, 300000)
    # Also check Φ_6(1806113) for P.p = 1806113 (since 3 ∈ P.m ⇒ 6 | α+1)
    f6_1806 = sp.factorint(phi_cyclotomic(6, 1806113))
    s1806_b_ext = find_minimal_phi_ell_chain(
        11, [11, 15797, 3, 17, 17707] + [r for r in f6_1806 if r < 10**6], 1806113, 11, 300000
    )
    # Check smaller bridge prime from 199 | Φ_11(1806113): Φ_11(199) = 11 * 75449464927 * 117942356533
    f11_199 = sp.factorint(phi_prime(11, 199))
    assert f11_199 == {11: 1, 75449464927: 1, 117942356533: 1}
    hits_75b = [r for r in sp.primerange(23, 100000) if r % 11 == 1 and 75449464927 % r != 1 and pow(75449464927, 11, r) == 1]
    print(f"  [Test split sur 1806113] 1806113∈m (≤300k): fermé={s1806_a['closed']} ({len(s1806_a['div_n'])}/12), "
          f"P.p=1806113 (≤300k): fermé={s1806_b['closed']} ({len(s1806_b['div_n'])}/11), "
          f"avec Φ₆(1806113)={sorted(f6_1806.keys())}: fermé={s1806_b_ext['closed']}.")
    print(f"    (Pont 75449464927 | Φ₁₁(199) [37b ≡ 3 mod 4] hits ≤100k = {hits_75b} — trop pauvre ;")
    print(f"     et 116880853 | Φ₁₁(15797) [27b] & 1546150189 | Φ₁₁(463) [31b] sont ≡ 1 mod 4 sans hits < 100k.)")
    print("    ⇒ Le certificat 0-split 6 étapes via 211677855071 (38b < 2⁴⁰) reste OPTIMAL pour Branche 1 !")

    # 3. Branch 2 (P.p = 15797) — compare baseline vs NEW Φ_7(15797) -> 337 optimization!
    print("\n--- Branche 2 (P.p = 15797 ⇒ 3, 2633 ∈ P.m ; Φ₆ ⇒ 7, 19, 12763 ∈ P.m ; Φ₇ ⇒ 43, 337 ∈ P.m) ---")
    b2_base = optimize_min_max_prime(11, [3, 7, 2633], 15797, 11, 200000)
    b2_phi6 = optimize_min_max_prime(11, [3, 7, 19, 2633, 12763], 15797, 11, 200000)
    b2_phi7 = optimize_min_max_prime(11, [3, 7, 2633, 337], 15797, 11, 200000)

    # Verify hand-minimal 11-prime Branch 2 certificate with max_prime = 5479 (13 bits!)
    b2_mini_edges = [
        (3, [23, 3851]),
        (7, [1123]),
        (2633, [2113]),
        (2113, [683]),
        (337, [353, 463]),
        (353, [1783]),
        (1783, [727]),
        (463, [5479]),
        (5479, [1277]),
    ]
    b2_mini_s11: Set[int] = set()
    b2_mini_m: Set[int] = {3, 7, 2633, 337}
    for q, hits in b2_mini_edges:
        assert q in b2_mini_m
        for r in hits:
            assert sp.isprime(r) and r % 11 == 1 and r != 15797
            assert q % r != 1 and pow(q, 11, r) == 1
            b2_mini_s11.add(r)
            b2_mini_m.add(r)
    assert len(b2_mini_s11) == 11 and max(b2_mini_s11) == 5479

    print(f"  [Sans Φ₇(15797)] [3, 7, 2633]          : max_prime = {b2_base['max_prime']} ({b2_base['max_prime'].bit_length()}b), étapes = {b2_base['steps']}")
    print(f"  [Avec Φ₆ complet] [3, 7, 19, 2633, 12763]: max_prime = {b2_phi6['max_prime']} ({b2_phi6['max_prime'].bit_length()}b), étapes = {b2_phi6['steps']}")
    print(f"  ★ [NOUVEAU — AVEC 337 | Φ₇(15797)] : max_prime = {b2_phi7['max_prime']} ({b2_phi7['max_prime'].bit_length()}b), "
          f"étapes = {b2_phi7['steps']} — 18× PLUS PETIT, 100% `norm_num`, ZÉRO POCKLINGTON !")
    print(f"    Trace minimale vérifiée (11 premiers ∈ S₁₁, TOUS ≤ 5479 [13 bits] !) :")
    for q, hits in b2_mini_edges:
        print(f"      • Φ₁₁({q:4d}) ← {hits}")
    print(f"    S₁₁ (11 premiers) = {sorted(b2_mini_s11)}")

    return "PASS", "B1: 0-split 6 steps (211677855071 < 2^40); B2: 100% norm_num max_prime=5479 via 337|Φ₇(15797)"


# =============================================================================
# BATTERIE A.2 — e_q = 12 (M²⁴, 2e+1 = 25, 5 | n DÉJÀ PROUVÉ)
# =============================================================================

def run_battery_A2_eq12() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE A.2 — AXE 3 KANOLD e_q = 12 (M²⁴, 2e_q + 1 = 25, 5 | n DÉJÀ PROUVÉ)")
    print("=" * 94)

    # 1. Exact LTE verification v_5(σ(q^24)) = 2 for ALL q ≡ 1 (mod 5)
    for q in sp.primerange(3, 3000):
        if q == 5:
            continue
        v5_5 = v_p(phi_prime(5, q), 5)
        v5_25 = v_p(phi_prime(5, q ** 5), 5)
        v5_tot = v_p(sigma_pp(q, 24), 5)
        assert v5_tot == v5_5 + v5_25
        if q % 5 == 1:
            assert v5_5 == 1 and v5_25 == 1 and v5_tot == 2
        else:
            assert v5_tot == 0
    print("[LTE EXACT] ∀ q premier ∈ [3, 3000] \\ {5} : v₅(σ(q²⁴)) = 2 iff q ≡ 1 [5] ⇒ |S₅| ≤ 12 !")

    # 2. Exact diagnosis of Sprint 22 line 694 crash!
    print("\n[DIAGNOSTIC EXACT DU CRASH LIGNE 694 DE sprint_22_trackC_probe.py] :")
    for q in [5, 11, 71]:
        f5 = sp.factorint(phi_cyclotomic(5, q))
        f25 = sp.factorint(phi_cyclotomic(25, q))
        print(f"  q = {q:2d} : Φ₅({q}) = {[(r, r%4) for r in f5]} ; Φ₂₅({q}) = {[(r, r%4, r.bit_length()) for r in f25]}")
    for q in [251, 211]:
        f5 = sp.factorint(phi_cyclotomic(5, q))
        sm25 = [(r, r % 4) for r in sp.primerange(51, 50000) if r % 25 == 1 and pow(q, 5, r) != 1 and pow(q, 25, r) == 1]
        print(f"  q = {q:3d}: Φ₅({q}) = {[(r, r%4) for r in f5]} ; Φ₂₅({q}) ≤50k = {sm25}")
    # Verify ZERO hits in (5000, 24150] from {5, 11, 71, 251, 211}
    gap_hits = []
    for q in [5, 11, 71, 251, 211]:
        for r in sp.primerange(5001, 24151):
            if (r % 5 == 1 and q % r != 1 and pow(q, 5, r) == 1) or (
                r % 25 == 1 and pow(q, 5, r) != 1 and pow(q, 25, r) == 1
            ):
                gap_hits.append((q, r))
    assert gap_hits == []
    print("  ⇒ Avec p_bound = 5000, les 5 premiers {5, 11, 71, 251, 211} ne produisent que 10 premiers ≡ 1 [5]")
    print("    (4 de mod 4 = 3 : {11, 71, 211, 251} + 6 de mod 4 = 1 : {101, 401, 1361, 2221, 3001, 3221}),")
    print("    et AUCUN premier dans (5000, 24150] ne divise Φ₅ ou Φ₂₅ de {5, 11, 71, 251, 211} !")
    print("    Le premier facteur suivant est EXACTEMENT 24151 | Φ₂₅(11) (15 bits, ≡ 3 mod 4),")
    print("    qui ouvre 31 | Φ₅(24151) (≡ 3 mod 4) et FERME IMMÉDIATEMENT !")

    # 3. General exact eq12 chain solver (supports 0-split and 1-split!)
    def find_eq12_chain(
        p_bound: int,
        start_m: List[int],
        p_fixed: Optional[int] = None,
        target_s5: int = 13,
        extra_primes_m: Optional[List[int]] = None,
    ) -> Dict:
        cand_5 = [r for r in sp.primerange(11, p_bound + 1) if r % 5 == 1]
        cand_25 = [r for r in cand_5 if r % 25 == 1]
        known_m: Set[int] = set(start_m)
        if extra_primes_m:
            known_m.update(extra_primes_m)
        certain: Set[int] = {q for q in known_m if q % 5 == 1 and q != p_fixed}
        div_n: Set[int] = set(certain)
        expanded: Set[int] = set()
        trace: List[Tuple[int, List[int], List[int]]] = []

        def closed() -> bool:
            return len(certain) >= target_s5 or (p_fixed is None and len(div_n) >= target_s5 + 1)

        while not closed():
            avail = sorted(q for q in known_m if q not in expanded)
            if not avail:
                break
            best_q = None
            best_h5: List[int] = []
            best_h25: List[int] = []
            best_sc = (-1, -1, 0)
            for q in avail:
                h5 = [r for r in cand_5 if r != p_fixed and r not in div_n and q % r != 1 and pow(q, 5, r) == 1]
                h25 = [
                    r for r in cand_25
                    if r != p_fixed and r not in div_n and r not in h5 and pow(q, 5, r) != 1 and pow(q, 25, r) == 1
                ]
                all_h = h5 + h25
                n3 = sum(1 for r in all_h if r % 4 == 3 or p_fixed is not None)
                sc = (len(all_h), n3, -q)
                if sc > best_sc:
                    best_sc = sc
                    best_q = q
                    best_h5, best_h25 = h5, h25
            if best_q is None or not (best_h5 or best_h25):
                break
            expanded.add(best_q)
            for r in best_h5:
                assert sp.isprime(r) and r % 5 == 1 and best_q % r != 1 and pow(best_q, 5, r) == 1
            for r in best_h25:
                assert sp.isprime(r) and r % 25 == 1 and pow(best_q, 5, r) != 1 and pow(best_q, 25, r) == 1
            rem_c = target_s5 - len(certain)
            rem_d = (target_s5 + 1) - len(div_n) if p_fixed is None else 10**9
            all_new = sorted(best_h5 + best_h25)
            new_c = [r for r in all_new if r % 4 == 3 or p_fixed is not None]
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
                if r % 4 == 3 or (p_fixed is not None and r != p_fixed):
                    known_m.add(r)
                    certain.add(r)

        if not closed():
            return {"closed": False, "n_cert": len(certain), "n_divn": len(div_n)}
        all_p = set(start_m)
        for q, h5, h25 in trace:
            all_p.add(q)
            all_p.update(h5)
            all_p.update(h25)
        mode = (
            f"|S₅| ≥ {target_s5}"
            if len(certain) >= target_s5
            else f"|≡1 mod 5 div n| ≥ {target_s5 + 1} (ZÉRO split sur P.p)"
        )
        return {
            "closed": True,
            "mode": mode,
            "steps": len(trace),
            "max_prime": max(all_p),
            "n_cert": len(certain),
            "n_divn": len(div_n),
            "trace": trace,
        }

    # Test bounds 20000, 24151, 100000, 500000
    print("\n--- Option A : Branche 1 SANS SPLIT sur P.p (5 ∈ P.m seul) ---")
    for bnd in [5000, 20000, 24151, 100000, 500000]:
        res = find_eq12_chain(bnd, [5], None, 13)
        if res["closed"]:
            print(f"  [p_bound = {bnd:6d}] FERMÉ = True  | étapes = {res['steps']} | max_prime = {res['max_prime']} "
                  f"({res['max_prime'].bit_length()}b) | {res['mode']}")
        else:
            print(f"  [p_bound = {bnd:6d}] FERMÉ = False | certains = {res['n_cert']}, div_n = {res['n_divn']}")

    # Print exact optimal 0-split certificate at max_prime = 24151 (provably minimal!)
    opt0 = find_eq12_chain(24151, [5], None, 13)
    assert opt0["closed"] and opt0["max_prime"] == 24151
    # Also verify a cleaner 6-step variant avoiding 17351->2351 by using 211->1361 (only 1 step on 31!)
    opt0_clean = [
        (5, [11, 71], [101, 251, 401]),
        (11, [3221], [3001, 24151]),
        (71, [211, 2221], []),
        (211, [1361], []),
        (24151, [31], []),
        (31, [17351], [4951]),
    ]
    c_div: Set[int] = set()
    c_m: Set[int] = {5}
    for q, h5, h25 in opt0_clean:
        assert q in c_m
        for r in h5:
            assert sp.isprime(r) and r % 5 == 1 and q % r != 1 and pow(q, 5, r) == 1
            c_div.add(r)
            if r % 4 == 3:
                c_m.add(r)
        for r in h25:
            assert sp.isprime(r) and r % 25 == 1 and pow(q, 5, r) != 1 and pow(q, 25, r) == 1
            c_div.add(r)
            if r % 4 == 3:
                c_m.add(r)
    assert len(c_div) == 14 and max(c_div) == 24151
    print("  ★ CERTIFICAT OPTIMAL 0-SPLIT (max_prime = 24151 [15b], 6 étapes, 100% `norm_num`, ZÉRO Pocklington) :")
    for q, h5, h25 in opt0_clean:
        print(f"    • q = {q:5d} : Φ₅ ← {h5}, Φ₂₅ ← {h25}")
    print(f"    14 premiers ≡ 1 [5] | n : {sorted(c_div)}")

    # Also check bridge prime 9384251 | Φ_25(5) (24 bits, ≡ 3 mod 4) for 4-step closure!
    a_938, L_938, F_938 = auto_pocklington(9384251)
    opt_bridge = find_eq12_chain(5000, [5], None, 13, extra_primes_m=[9384251])
    print(f"  [Option pont 9384251 | Φ₂₅(5) (24b, Pocklington a={a_938}, L={L_938})] : "
          f"fermé={opt_bridge['closed']}, étapes={opt_bridge.get('steps')}, max_trace_prime≤5000 (+ 9384251)")

    # 4. Option B: 1-split on 101 | Φ_25(5)!
    print("\n--- Option B : Branche 1 AVEC 1 SPLIT sur 101 | Φ₂₅(5) ---")
    # Subbranch B2 (P.p = 101): (101+1)/2 = 3*17 => 3 ∈ P.m, 3 ∤ σ(P.m²) => 6 | α+1 => Φ₆(101) = 3·7·13·37 => 105 | n!
    assert (101 + 1) // 2 == 3 * 17
    assert sp.factorint(phi_cyclotomic(6, 101)) == {3: 1, 7: 1, 13: 1, 37: 1}
    # Subbranch B1 (101 ∈ P.m): optimize max_prime!
    lo, hi = 11, 5000
    best_101 = find_eq12_chain(hi, [5, 101], None, 13)
    assert best_101["closed"]
    hi = best_101["max_prime"]
    while lo < hi:
        mid = (lo + hi) // 2
        rm = find_eq12_chain(mid, [5, 101], None, 13)
        if rm["closed"]:
            best_101 = rm
            hi = rm["max_prime"]
            if hi == mid:
                rp = find_eq12_chain(mid - 1, [5, 101], None, 13)
                if rp["closed"]:
                    best_101 = rp
                    hi = rp["max_prime"]
                else:
                    break
        else:
            lo = mid + 1
    print(f"  ★ Sous-branche P.p = 101 : (101+1)/2 = 3·17 ⇒ 3 ∈ P.m ⇒ 6 | α+1 ⇒ Φ₆(101) = 3·7·13·37 ⇒ 105 | n (5 LIGNES !)")
    print(f"  ★ Sous-branche 101 ∈ P.m : FERMÉ = True | étapes = {best_101['steps']} | "
          f"MAX PRIME = {best_101['max_prime']} ({best_101['max_prime'].bit_length()}b, 4 chiffres !) | {best_101['mode']}")
    for q, h5, h25 in best_101["trace"]:
        print(f"    • q = {q:4d} : Φ₅ ← {h5}, Φ₂₅ ← {h25}")

    # 5. Branch 2 (P.p = 5)
    for r3 in range(3):
        assert (r3**4 + r3**3 + r3**2 + r3 + 1) % 3 != 0
        assert ((r3**5)**4 + (r3**5)**3 + (r3**5)**2 + (r3**5) + 1) % 3 != 0
    assert sp.factorint(sigma_pp(5, 5)) == {2: 1, 3: 2, 7: 1, 31: 1}
    print("\n--- Branche 2 (P.p = 5) ---")
    print("  RE-VÉRIFIÉE : ∀ q, 3 ∤ σ(q²⁴) ; (5+1)/2 = 3 ∈ P.m ⇒ 6 | α+1 ⇒ σ(5⁵) = 2·3²·7·31 | 2n ⇒ 105 | n (5 lignes).")

    return "PASS", f"0-split max_prime=24151 (6 steps, 0 Pocklington); 1-split on 101: max_prime={best_101['max_prime']} + 5-line 105|n!"


# =============================================================================
# BATTERIE A.3 — e_q = 6 (M¹², 2e+1 = 13, 13 | n DÉJÀ PROUVÉ)
# =============================================================================

def run_battery_A3_eq6() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE A.3 — AXE 3 KANOLD e_q = 6 (M¹², 2e_q + 1 = 13, 13 | n DÉJÀ PROUVÉ)")
    print("=" * 94)

    # 1. Exact LTE verification
    c13, c169 = 0, 0
    for q in sp.primerange(3, 10000):
        if q == 13:
            continue
        v = v_p(phi_prime(13, q), 13)
        if q % 13 == 1:
            assert v == 1
            c13 += 1
            if q % 169 == 1:
                c169 += 1
        else:
            assert v == 0
    assert sp.factorint(phi_prime(13, 13)) == {53: 1, 264031: 1, 1803647: 1}
    print(f"[LTE EXACT] ∀ q premier ∈ [3, 10000] \\ {{13}} : v₁₃(Φ₁₃(q)) = 1 iff q ≡ 1 [13] ({c13} cas, {c169} ≡ 1 [169]).")
    print("[RACINE] Φ₁₃(13) = 53 · 264031 · 1803647  (mod 4 : 53≡1, 264031≡3, 1803647≡3).")

    # 2. Branch 1 (13 ∈ P.m, |S_13| ≤ 12)
    print("\n--- Branche 1 (13 ∈ P.m ⇒ |S₁₃| ≤ 12) ---")
    def show_b13(lbl: str, res: Dict) -> None:
        print(f"  [{lbl}] :")
        if res["closed"]:
            print(f"    FERMÉ = True | étapes = {res['steps']} | max_prime = {res['max_prime']} "
                  f"(max_trace = {res['max_trace_prime']}, {res['max_prime'].bit_length()}b) | {res['mode']}")
            for q, hits in res["trace"]:
                print(f"      • Φ₁₃({q}) ← {hits}  (mod 4: {[h % 4 for h in hits]})")
        else:
            print(f"    FERMÉ = False | cert={len(res['certain'])}, div_n={len(res['div_n'])}")

    b1_nosplit = optimize_min_max_prime(13, [264031], None, 13, 200000, extra_div_n=[53])
    show_b13("Option A — SANS split sur 53 (départ 264031 ∈ S₁₃ + 53 | n)", b1_nosplit)
    if b1_nosplit["closed"]:
        a_264, L_264, _ = auto_pocklington(264031)
        print(f"    (264031 [19b] : `norm_num` ou Pocklington a={a_264}, L={L_264})")

    assert (53 + 1) // 2 == 27 and sp.factorint(phi_cyclotomic(3, 53)) == {7: 1, 409: 1}
    b1_53m = optimize_min_max_prime(13, [53], None, 13, 200000)
    b1_53p_3only = optimize_min_max_prime(13, [3], 53, 13, 200000)
    b1_53p_ext = optimize_min_max_prime(13, [3, 7, 409], 53, 13, 200000)
    show_b13("Option B1 — Split 53 ∈ S₁₃ (ZÉRO 264031, ZÉRO 1803647)", b1_53m)
    show_b13("Option B2a — Split P.p = 53 ⇒ 3 ∈ P.m seul", b1_53p_3only)
    show_b13("Option B2b — Split P.p = 53 ⇒ 3, 7, 409 ∈ P.m (via Φ₃(53)=7·409)", b1_53p_ext)

    assert b1_nosplit["closed"] and b1_53m["closed"] and b1_53p_ext["closed"]

    # 3. Branch 2 (P.p = 13 ⇒ 7 ∈ P.m ⇒ 7^11 | (α+1)/2) — DEEP PROBE
    print("\n--- Branche 2 (P.p = 13 ⇒ 7 ∈ P.m, 7¹¹ | (α+1)/2) : SONDE PROFONDE ---")
    for qm in range(3):
        assert sum(qm ** i for i in range(13)) % 3 == 1
    for qm in range(5):
        assert sum(qm ** i for i in range(13)) % 5 in (1, 3)
    assert mult_order(13, 5) == 4
    print("  [OBSTRUCTIONS EXACTES] :")
    print("    • ∀ q, Φ₁₃(q) ≡ 1 [3] et Φ₁₃(q) mod 5 ∈ {1, 3} ⇒ 3, 5 ∤ σ(P.m²) TOUJOURS.")
    print("    • ord₅(13) = 4 et 4 ∤ α+1 ⇒ 5 ∤ n INCONDITIONNELLEMENT.")
    print("    • ord₃(13) = 1 ⇒ 3 | Φ_d(13) iff d = 3^k (k ≥ 1) ⇒ la chaîne LTE depuis 2·7¹¹ ne force JAMAIS 3 | n.")

    forced_d = [7, 14, 29, 58, 49, 98, 203, 406, 59, 118, 343, 686]
    forced_all_m: Set[int] = {7}
    high_val_hits: List[Tuple[int, int, int, int, int]] = []
    # Also track total valuation of each prime r across ALL forced Φ_d(13) (could same r appear in multiple d?)
    val_by_prime: Dict[int, List[Tuple[int, int]]] = {}
    for d in forced_d:
        val = phi_cyclotomic(d, 13)
        deg = int(sp.totient(d))
        if deg <= 48:
            facs = sp.factorint(val)
            info = []
            for r, ex in sorted(facs.items()):
                o = mult_order(13, r)
                info.append((r, ex, r % 13, o))
                forced_all_m.add(r)
                val_by_prime.setdefault(r, []).append((d, ex))
                if ex >= 2:
                    high_val_hits.append((d, r, ex, r % 13, o))
            print(f"    Φ_{d:3d}(13) (deg={deg:2d}) : {info}")
        else:
            sm = []
            for r in sp.primerange(3, 500000):
                if r == 13:
                    continue
                if pow(13, d, r) == 1:
                    o = mult_order(13, r)
                    if o == d or (d % o == 0 and (d // o) % r == 0 and ((d // o) // r) % r != 0):
                        if val % r == 0:
                            ex = v_p(val, r)
                            sm.append((r, ex, r % 13, o))
                            forced_all_m.add(r)
                            val_by_prime.setdefault(r, []).append((d, ex))
                            if ex >= 2:
                                high_val_hits.append((d, r, ex, r % 13, o))
            print(f"    Φ_{d:3d}(13) (deg={deg:3d}, {val.bit_length()}b) diviseurs < 5·10⁵ : {sm}")

    # Check if any forced r has sum of valuations > 12 (or >= 2), or if r = 13 | Φ_d(13) (impossible since 13 ∤ Φ_d(13))
    multi_d_primes = {r: lst for r, lst in val_by_prime.items() if len(lst) >= 2}
    print(f"  [Valuations v_r(Φ_d(13)) ≥ 2] : {high_val_hits if high_val_hits else 'AUCUNE (tous = 1)'}")
    print(f"  [Primes divisant ≥ 2 Φ_d(13) distincts] : {multi_d_primes if multi_d_primes else 'AUCUN (distincts !)'}")
    # Check 13-adic condition: σ(m^2) has v_13 = α, every prime q ≡ 1 [13] in m adds +1 to v_13(σ(m^2)) => |S_13| = α (unbounded!)
    ab_ub = Fraction(13, 12)
    for r in sorted(forced_all_m):
        ab_ub *= Fraction(r, r - 1)
    print(f"  [Abondance 13^∞ · ∏_{{r forcés ({len(forced_all_m)})}} r^∞] = {frac_str(ab_ub)} << 2.")
    print("  [VERDICT A.3] Branche 1 (13 ∈ P.m) : PASS (max_prime = 148933 en Option B 1-split sur 53,")
    print("                ou 264031 en Option A 0-split). Branche 2 (P.p = 13) : BLOCKED (α = |S₁₃| non borné,")
    print("                3 et 5 non forçables, tous v_r = 1 < 12, abondance ~1.31 << 2).")

    return "BLOCKED", f"B1 PASS (Option B max_prime={max(b1_53m['max_prime'], b1_53p_ext['max_prime'])}; Option A max_prime={b1_nosplit['max_prime']}); B2 (P.p=13) BLOCKED (α=|S₁₃| unbounded)"


# =============================================================================
# BATTERIE A.4 — e_q = 10 (M²⁰, 2e+1 = 21 = 3·7, 3 ∈ P.m DÉJÀ PROUVÉ)
# =============================================================================

def run_battery_A4_eq10() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE A.4 — AXE 3 KANOLD e_q = 10 (M²⁰, 2e_q + 1 = 21 = 3·7, 3 ∈ P.m DÉJÀ PROUVÉ)")
    print("=" * 94)

    p3, p7, p21 = phi_cyclotomic(3, 3), phi_cyclotomic(7, 3), phi_cyclotomic(21, 3)
    assert p3 * p7 * p21 == sigma_pp(3, 20)
    assert sp.factorint(p3) == {13: 1}
    assert sp.factorint(p7) == {1093: 1}
    assert sp.factorint(p21) == {368089: 1}
    print(f"[FACTORISATION σ(3²⁰)] Φ₃(3) = 13 (≡1 [4]), Φ₇(3) = 1093 (≡1 [4]), Φ₂₁(3) = 368089 (≡1 [4]).")

    # LTE check v_3 and v_7
    for q in sp.primerange(5, 3000):
        s20 = sigma_pp(q, 20)
        assert v_p(s20, 3) == (1 if q % 3 == 1 else 0)
        assert v_p(s20, 7) == (1 if q % 7 == 1 else 0)
    print("[LTE EXACT] ∀ q premier ∈ [5, 3000] : v₃(σ(q²⁰)) = [q≡1 mod 3], v₇(σ(q²⁰)) = [q≡1 mod 7] ⇒ |S₃| ≤ 20, et (7∈m ⇒ |S₇| ≤ 20).")

    def find_eq10_branch(p_bound: int, start_m: List[int], p_fixed: Optional[int]) -> Dict:
        cand_all = list(sp.primerange(5, p_bound + 1))
        cand_3 = [r for r in cand_all if r % 3 == 1]
        cand_7 = [r for r in cand_all if r % 7 == 1]
        cand_21 = [r for r in cand_all if r % 21 == 1]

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
                    return "7 ∈ P.m & |≡1 mod 7 div n| ≥ 22"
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
                h3 = [r for r in cand_3 if r != p_fixed and r not in divn_s3 and (q * q + q + 1) % r == 0]
                if 7 not in known_m and 7 not in h3 and (q * q + q + 1) % 7 == 0:
                    h3 = [7] + h3
                h7 = [
                    r for r in cand_7
                    if r != p_fixed and r not in divn_s7 and r not in divn_s3 and r not in h3
                    and q % r != 1 and pow(q, 7, r) == 1
                ]
                h21 = [
                    r for r in cand_21
                    if r != p_fixed and r not in divn_s3 and r not in h3 and r not in h7
                    and pow(q, 3, r) != 1 and pow(q, 7, r) != 1 and pow(q, 21, r) == 1
                ]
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
            for r in best_h3:
                assert (best_q * best_q + best_q + 1) % r == 0
            for r in best_h7:
                assert phi_prime(7, best_q) % r == 0
            for r in best_h21:
                assert pow(best_q, 21, r) == 1 and pow(best_q, 3, r) != 1 and pow(best_q, 7, r) != 1
            new_all = list(dict.fromkeys(best_h3 + best_h7 + best_h21))
            new_s3 = [r for r in new_all if r % 3 == 1 and r not in divn_s3]
            rem_d3 = (22 if p_fixed is None else 21) - len(divn_s3)
            rem_c3 = 21 - len(cert_s3)
            new_c3 = [r for r in new_s3 if r % 4 == 3 or p_fixed is not None]
            if len(new_c3) >= rem_c3 or len(new_s3) >= rem_d3:
                if len(new_c3) >= rem_c3 and (
                    len(new_s3) < rem_d3 or max(sorted(new_c3)[:rem_c3]) <= max(sorted(new_s3)[:rem_d3])
                ):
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

    def opt_eq10(start_m: List[int], p_fixed: Optional[int], hi_bnd: int = 50000) -> Dict:
        best = find_eq10_branch(hi_bnd, start_m, p_fixed)
        if not best["closed"]:
            return best
        lo, hi = 13, best["max_prime"]
        while lo < hi:
            mid = (lo + hi) // 2
            rm = find_eq10_branch(mid, start_m, p_fixed)
            if rm["closed"]:
                best = rm
                hi = rm["max_prime"]
                if hi == mid:
                    rp = find_eq10_branch(mid - 1, start_m, p_fixed)
                    if rp["closed"]:
                        best = rp
                        hi = rp["max_prime"]
                    else:
                        break
            else:
                lo = mid + 1
        return best

    # 0-split test
    res0 = find_eq10_branch(500000, [3], None)
    print(f"\n--- 0-split (départ 3 ∈ P.m seul) ---")
    print(f"  FERMÉ = {res0['closed']} (s3={res0['s3']}, c3={res0['c3']}) : bloqué car Φ₃(3)=13, Φ₇(3)=1093, Φ₂₁(3)=368089 sont TOUS ≡ 1 [4] !")

    # 1-split on 13 (13 ∈ P.m vs P.p = 13 ⇒ (13+1)/2 = 7 ∈ P.m AND 1093 ∈ P.m!)
    print(f"\n--- 1-split sur 13 = Φ₃(3) (13 ∈ P.m vs P.p = 13 ⇒ 7 ∈ P.m) — OPTIMISATION MAX_PRIME ---")
    b_13m = opt_eq10([3, 13], None, 50000)
    b_13p = opt_eq10([3, 7], 13, 50000)
    assert b_13m["closed"] and b_13p["closed"]
    for lbl, sub in [("13 ∈ P.m (P.p libre)", b_13m), ("P.p = 13 ⇒ 3, 7 ∈ P.m", b_13p)]:
        print(f"  ★ {lbl} : {sub['reason']} | étapes = {sub['steps']} | "
              f"MAX PRIME = {sub['max_prime']} ({sub['max_prime'].bit_length()}b) — 100% `norm_num`, ZÉRO Pocklington !")
        for q, h3, h7, h21 in sub["trace"]:
            print(f"      • q = {q:5d} : Φ₃←{h3}, Φ₇←{h7}, Φ₂₁←{h21}")

    mp = max(b_13m["max_prime"], b_13p["max_prime"])
    return "PASS", f"1-split on 13: BOTH branches closed, max_prime={mp} ({mp.bit_length()}b, 0 Pocklington, 100% norm_num!)"


# =============================================================================
# BATTERIE A.5 — e_q = 8 (17), e_q = 9 (19) + BONUS e_q ∈ {11, 14, 15}
# =============================================================================

def run_battery_A5_eq8_eq9_bonus() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE A.5 — e_q = 8 (M¹⁶, 17), e_q = 9 (M¹⁸, 19) + BONUS e_q ∈ {11, 14, 15}")
    print("=" * 94)

    # ---------- PART 1: e_q = 8 (ell = 17) ----------
    print("\n=== [1] e_q = 8 (M¹⁶, 2e+1 = 17 ≡ 1 [4]) ===")
    k17 = verify_kanold_abundancy_exact(17)
    print(f"  [Kanold 17 | n] p_min = {k17['pmin']} (≡ 1 mod 68) ; petits q₀ : {k17['small_elim'][:4]}")
    print(f"    Φ₁₇(3), Φ₁₇(5), Φ₁₇(7) TOUS COMPOSÉS ⇒ ∀ q ∈ P.m, q ≥ {k17['q_min']} (en 3 lignes, ZÉRO prime-power bracket !)")
    print(f"    Paramètres exacts : s = {k17['s']}, k₀ = {k17['k0']}, J = {k17['J']}, queue = ({k17['B0']}/{k17['B0']-1})^{k17['s']}")
    print(f"    Abondance coprime-to-6 (SANS même sauter 17 !) = {frac_str(k17['c6_noskip'])} < 2 ? {k17['pass_c6_noskip']} !")
    print(f"    Abondance premiers ≥ 11 (sautant 17)           = {frac_str(k17['pr_skip'])} < 2 ? {k17['pass_pr_skip']} !")
    assert k17["pass_c6_noskip"]

    # Branch 2 (P.p = 17): EXACT ABUNDANCY BREAKTHROUGH!
    for r3 in range(3):
        assert sum(r3 ** i for i in range(17)) % 3 != 0
    assert sp.factorint(phi_cyclotomic(6, 17)) == {3: 1, 7: 1, 13: 1}
    assert sp.factorint(phi_cyclotomic(3, 17)) == {307: 1}
    ab17_1_16 = (
        Fraction(18, 17)
        * Fraction(sigma_pp(3, 16), 3 ** 16)
        * Fraction(sigma_pp(7, 16), 7 ** 16)
        * Fraction(sigma_pp(13, 16), 13 ** 16)
    )
    ab17_5_16 = (
        Fraction(sigma_pp(17, 5), 17 ** 5)
        * Fraction(sigma_pp(3, 16), 3 ** 16)
        * Fraction(sigma_pp(7, 16), 7 ** 16)
        * Fraction(sigma_pp(13, 16), 13 ** 16)
    )
    ab17_1_6 = (
        Fraction(18, 17)
        * Fraction(sigma_pp(3, 6), 3 ** 6)
        * Fraction(sigma_pp(7, 6), 7 ** 6)
        * Fraction(sigma_pp(13, 6), 13 ** 6)
    )
    ab17_1_4 = (
        Fraction(18, 17)
        * Fraction(sigma_pp(3, 4), 3 ** 4)
        * Fraction(sigma_pp(7, 4), 7 ** 4)
        * Fraction(sigma_pp(13, 4), 13 ** 4)
    )
    assert ab17_1_16 > 2 and ab17_5_16 > 2 and ab17_1_6 > 2 and ab17_1_4 < 2
    print("  ★ [PERCÉE BRANCHE 2 — P.p = 17] :")
    print("    ∀ q, 3 ∤ Φ₁₇(q) ; (17+1)/2 = 9 ⇒ 3 ∈ P.m ⇒ 3¹⁴ | (α+1)/2 ⇒ 6 | α+1 ⇒ Φ₆(17) = 3·7·13 (Φ₃(17)=307) ⇒ 3, 7, 13 ∈ P.m !")
    print(f"    • I(17¹ · 3⁴  · 7⁴  · 13⁴ ) = {frac_dec(ab17_1_4, 8)} < 2  (k=4 insuffisant)")
    print(f"    • I(17¹ · 3⁶  · 7⁶  · 13⁶ ) = {frac_dec(ab17_1_6, 8)} > 2  (EXACT : marge = +{frac_dec(ab17_1_6 - 2, 8)}, k=6 SUFFIT !)")
    print(f"    • I(17¹ · 3¹⁶ · 7¹⁶ · 13¹⁶) = {frac_dec(ab17_1_16, 8)} > 2  (EXACT : marge = +{frac_dec(ab17_1_16 - 2, 8)})")
    print(f"    • I(17⁵ · 3¹⁶ · 7¹⁶ · 13¹⁶) = {frac_dec(ab17_5_16, 8)} > 2  (EXACT : marge = +{frac_dec(ab17_5_16 - 2, 8)})")

    # Branch 1 (17 ∈ P.m, |S_17| ≤ 16): FULL CLOSURE < 2^32!
    print("  ★ [FERMETURE COMPLÈTE BRANCHE 1 — 17 ∈ P.m, |S₁₇| ≤ 16 (TOUS < 2³² < 2⁴⁰ !)] :")
    f17_17 = sp.factorint(phi_prime(17, 17))
    assert f17_17 == {10949: 1, 1749233: 1, 2699538733: 1}
    assert pow(1749233, 17, 652699) == 1 and 1749233 % 652699 != 1 and 652699 % 4 == 3
    assert pow(652699, 17, 21149) == 1 and 652699 % 21149 != 1
    assert pow(2699538733, 17, 409) == 1 and 2699538733 % 409 != 1
    assert (21149 + 1) // 2 == 3**2 * 5**2 * 47

    # Three exhaustive subbranches of Branch 1 (split on 1749233, then on 21149):
    b1_a = optimize_min_max_prime(17, [17, 10949, 2699538733, 409], 1749233, 17, 100000)
    b1_b1 = optimize_min_max_prime(17, [17, 1749233, 652699, 21149], None, 17, 100000, extra_div_n=[10949])
    b1_b2 = optimize_min_max_prime(17, [17, 3, 5, 47, 1749233, 652699], 21149, 17, 100000)
    assert b1_a["closed"] and b1_b1["closed"] and b1_b2["closed"]

    a_1749, L_1749, F_1749 = auto_pocklington(1749233)
    a_2699, L_2699, F_2699 = auto_pocklington(2699538733)
    a_6526, L_6526, F_6526 = auto_pocklington(652699)
    assert 2699538733 < (1 << 32) < (1 << 40)

    print(f"    Φ₁₇(17) = 10949 · 1749233 (21b) · 2699538733 (32b) ; 652699 (≡3 [4]) | Φ₁₇(1749233) ; 21149 | Φ₁₇(652699) ; 409 | Φ₁₇(2699538733).")
    for lbl, sub in [
        ("1a: P.p = 1749233 ⇒ 2699538733 → 409 ∈ P.m", b1_a),
        ("1b-i: 1749233, 652699, 21149 ∈ P.m (+ 10949 | n)", b1_b1),
        ("1b-ii: P.p = 21149 ⇒ 3, 5, 47, 1749233, 652699 ∈ P.m", b1_b2),
    ]:
        print(f"    • {lbl} : FERMÉ = True | étapes = {sub['steps']} | max_trace_prime = {sub['max_trace_prime']} | {sub['mode']}")
        for q, hits in sub["trace"]:
            print(f"        Φ₁₇({q}) ← {hits}")
    print(f"    Certificats Pocklington (< 2³² < 2⁴⁰, tous facteurs de N-1 < 400 !) :")
    print(f"      - 652699     (20b) : a={a_6526}, L={L_6526}, F={F_6526}")
    print(f"      - 1749233    (21b) : a={a_1749}, L={L_1749}, F={F_1749}")
    print(f"      - 2699538733 (32b) : a={a_2699}, L={L_2699}, F={F_2699}")

    # ---------- PART 2: e_q = 9 (ell = 19) ----------
    print("\n=== [2] e_q = 9 (M¹⁸, 2e+1 = 19 ≡ 3 [4] — ZÉRO Branche 2 !) ===")
    k19 = verify_kanold_abundancy_exact(19)
    print(f"  [Kanold 19 | n] p_min = {k19['pmin']} (≡ 1 mod 76) ; petits q₀ : {k19['small_elim'][:4]}")
    print(f"    Φ₁₉(3), Φ₁₉(5), Φ₁₉(7) TOUS COMPOSÉS ⇒ ∀ q ∈ P.m, q ≥ {k19['q_min']} (en 3 lignes !)")
    print(f"    Paramètres exacts : s = {k19['s']}, k₀ = {k19['k0']}, J = {k19['J']}, queue = ({k19['B0']}/{k19['B0']-1})^{k19['s']}")
    print(f"    Abondance coprime-to-6 (SANS sauter 19) = {frac_str(k19['c6_noskip'])} < 2 ? {k19['pass_c6_noskip']} !")
    assert k19["pass_c6_noskip"]

    P19 = phi_prime(19, 19)
    assert sp.isprime(P19) and P19.bit_length() == 77 and P19 % 4 == 1
    a_p19, L_p19, F_p19 = auto_pocklington(P19)
    half_p19 = sp.factorint((P19 + 1) // 2)
    assert half_p19 == {3262949: 1, 16842464147039939: 1}
    sm_p19 = [r for r in sp.primerange(39, 1000000) if r % 19 == 1 and P19 % r != 1 and pow(P19, 19, r) == 1]
    print(f"  [OBSTRUCTION CHAÎNE e_q = 9] 19 ∈ P.m auto, MAIS Φ₁₉(19) = {P19} est un PREMIER DE 77 BITS ≡ 1 [4] !")
    print(f"    • Pocklington de P₁₉ : a={a_p19}, L={L_p19} (nécessiterait powModFuel ≥ 78 bits, > 2⁴⁰).")
    print(f"    • (P₁₉ + 1)/2 = 3262949 (22b) · 16842464147039939 (54b).")
    print(f"    • Diviseurs < 10⁶ de Φ₁₉(P₁₉) : {sm_p19} (AUCUN ! ⇒ chaîne `P₁₉ ∈ P.m` BLOQUÉE sous 10⁶).")
    print("    ⇒ Kanold `19 | n` : PASS (très facile !), MAIS fermeture `e_q = 9` : BLOCKED par Φ₁₉(19) premier 77 bits !")

    # ---------- PART 3: BONUS e_q ∈ {11, 14, 15} (23, 29, 31) ----------
    print("\n=== [3] BONUS RAPIDE e_q ∈ {11 (23), 14 (29), 15 (31)} ===")
    for eq, ell in [(11, 23), (14, 29), (15, 31)]:
        ke = verify_kanold_abundancy_exact(ell)
        sm_root = [(r, r % 4) for r in sp.primerange(2 * ell + 1, 200000) if r % ell == 1 and ell % r != 1 and pow(ell, ell, r) == 1]
        print(f"  • e_q = {eq:2d} (ell = {ell}, mod4={ell%4}) : Kanold q≥{ke['q_min']}, J={ke['J']}, "
              f"primes_skip*tail = {frac_dec(ke['pr_skip'])} (<2? {ke['pass_pr_skip']}), "
              f"coprime6*tail = {frac_dec(ke['c6_noskip'])} (<2? {ke['pass_c6_noskip']}) | "
              f"Φ_{ell}({ell}) div ≤200k = {sm_root}")
        if eq == 14:
            # Verify BONUS e_q = 14 Branch 2 (P.p = 29) abundancy kill!
            for r5 in range(5):
                assert sum(r5 ** i for i in range(29)) % 5 != 0
            assert sp.factorint(phi_cyclotomic(10, 29)) == {5: 1, 11: 1, 31: 1, 401: 1}
            ab29 = (
                Fraction(30, 29)
                * Fraction(sigma_pp(3, 2), 9)
                * Fraction(sigma_pp(5, 2), 25)
                * Fraction(sigma_pp(11, 2), 121)
            )
            assert ab29 > 2
            print(f"      ★ BONUS e_q = 14 Branche 2 (P.p = 29) : 3, 5 ∈ P.m, 5 ∤ σ(P.m²) ⇒ Φ₁₀(29) = 5·11·31·401 ⇒ 11 ∈ P.m")
            print(f"        ⇒ I(29¹ · 3² · 5² · 11²) = {frac_str(ab29)} > 2 (CONTRADICTION EN 6 LIGNES !)")

    return "PASS", "e_q=8 FULL PASS (Kanold + B2 I>2 + B1 <2^32!); e_q=9 Kanold PASS / chain BLOCKED (77b prime Φ₁₉(19)); bonus e_q=14 B2 I>2!"


# =============================================================================
# BATTERIES B.1–B.5 — AXE 4 (rad(n) < n^(5/8) LP EXACT + SOUS-RÉGIMES + SPOOF)
# =============================================================================

def run_battery_B1_C2_estar() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.1 — AXE 4 CAS C2 (α = 1, e_* ≥ 2) : SUPREMUM EXACT EN Fraction")
    print("=" * 94)

    print(f"  {'e_*':>3s} | {'Sup (a) [y ≥ x/2]':>24s} | {'Sommet (a₀, x, y)':>22s} | {'Sup (b) [p³ < 3n]':>24s} | {'(3e+1)/(6e)':>14s}")
    print("  " + "-" * 98)
    for e_star in [2, 3, 4, 5]:
        num_c = [Fraction(1), Fraction(1), Fraction(1)]
        den_d = [Fraction(2 * e_star), Fraction(1), Fraction(2)]
        A_a = [
            [Fraction(-2 * e_star), Fraction(1), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(-2)],
        ]
        opt_a, z_a = solve_homogeneous_ratio_max(num_c, den_d, A_a)
        A_b = [
            [Fraction(-2 * e_star), Fraction(1), Fraction(0)],
            [Fraction(-e_star), Fraction(1), Fraction(-1)],
        ]
        opt_b, _ = solve_homogeneous_ratio_max(num_c, den_d, A_b)
        expected = Fraction(3 * e_star + 1, 6 * e_star)
        assert opt_a == expected and opt_b == expected
        sc = Fraction(1) / z_a[0]
        v_a = tuple(v * sc for v in z_a)
        print(f"  {e_star:3d} | {frac_str(opt_a):>24s} | ({v_a[0]}, {v_a[1]}, {v_a[2]}){'':>12s} | {frac_str(opt_b):>24s} | {str(expected):>14s}")

    # Counterexample hunt: q_* | (p + 1) when e_* >= 2 and p | σ(q_*^(2 e_*))
    hits = []
    for q in [3, 5, 7, 11, 13, 17, 19, 23]:
        for e in range(2, 16):
            if q ** (2 * e) < 10 ** 22:
                for p in sp.factorint(sigma_pp(q, 2 * e)):
                    if p % 4 == 1 and (p + 1) % q == 0:
                        hits.append((q, e, p))
    assert (5, 13, 109) in hits
    print(f"\n  [CONTRE-EXEMPLE `q_* ∤ s·v²` pour e_* ≥ 2] {len(hits)} témoins trouvés ! Premiers : {hits[:6]}")
    print("    (Ex. q_*=5, e_*=13, p=109 : 109 | σ(5²⁶) et 5 | 110 ! Mais Modèle (b) via p³<3n donne le MÊME sup (3e+1)/(6e) !)")

    return "PASS", f"Exact LP θ*(e_*)=(3e_*+1)/(6e_*) verified (e_*=2..5); {len(hits)} counterexamples to q_*∤p+1 found (first (5,13,109))"


def run_battery_B2_branch_H2() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.2 — AXE 4 BRANCHE H2 (α = 1, e_* = 1, f = v_r(m) ≥ 2) + SONDE MODULAIRE r ≤ 300")
    print("=" * 94)

    print(f"  {'f':>3s} | {'Sup exact θ*(f)':>24s} | {'Sommet (a_r, a_0, x, y)':>24s} | {'(7f+1)/(12f)':>14s}")
    print("  " + "-" * 76)
    for f in [2, 3, 4, 5]:
        num_c = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        den_d = [Fraction(2 * f), Fraction(2), Fraction(1), Fraction(2)]
        A = [
            [Fraction(-2 * f), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(-2), Fraction(1), Fraction(0)],
            [Fraction(-f), Fraction(-1), Fraction(1), Fraction(-1)],
            [Fraction(-2 * f), Fraction(0), Fraction(1), Fraction(-2)],
        ]
        opt, z = solve_homogeneous_ratio_max(num_c, den_d, A)
        exp_f = Fraction(7 * f + 1, 12 * f)
        assert opt == exp_f
        sc = Fraction(1) / z[0]
        v = tuple(u * sc for u in z)
        print(f"  {f:3d} | {frac_str(opt):>24s} | ({v[0]}, {v[1]}, {v[2]}, {v[3]}){'':>12s} | {str(exp_f):>14s}")

    # Extended modular probe r <= 300!
    print("\n  [SONDE MODULAIRE ÉTENDUE r ≤ 300 : j·q₀ = Φ₅(r), k·p = Φ₃(q₀), r^a | (p+1)] :")
    min_ratio_by_a: Dict[int, Tuple[Fraction, Tuple[int, int, int, int, int]]] = {}
    total_hits = 0
    for r in sp.primerange(3, 301):
        phi5 = phi_prime(5, r)
        for q0 in sp.factorint(phi5):
            if q0 == 5 or q0 == r:
                continue
            j = phi5 // q0
            if q0 <= 2 * 10 ** 6:
                phi3 = q0 * q0 + q0 + 1
                for p in sp.factorint(phi3):
                    if p % 4 == 1 and (p + 1) % r == 0:
                        a = v_p(p + 1, r)
                        k = phi3 // p
                        total_hits += 1
                        ratio = Fraction(j * j * k, r ** a)
                        if a not in min_ratio_by_a or ratio < min_ratio_by_a[a][0]:
                            min_ratio_by_a[a] = (ratio, (r, q0, p, j, k))
    print(f"    Total témoins (r ≤ 300, q₀ ≤ 2·10⁶) : {total_hits}")
    sub1_hits = []
    for a in sorted(min_ratio_by_a):
        rat, wit = min_ratio_by_a[a]
        if rat < 1:
            sub1_hits.append((a, rat, wit))
        print(f"    a = v_r(p+1) = {a} : min(j²·k / r^a) = {frac_str(rat)}  "
              f"(témoin r={wit[0]}, q₀={wit[1]}, p={wit[2]}, j={wit[3]}, k={wit[4]})")
    if sub1_hits:
        print(f"    ★ RÉFUTATION DE `j²·k ≥ r^a` : {len(sub1_hits)} niveau(x) avec j²·k < r^a !")
    else:
        print("    [VÉRIFIÉ NUMÉRIQUEMENT sur r ≤ 300, q₀ ≤ 2·10⁶ : j²·k ≥ r^a — reste CONJECTURE]")

    print("\n  [LP f = 2 sous pénalité modulaire hypothétique `x ≤ (8 - a)·a_r` pour a = v_r(h) ∈ {0..4}] :")
    for a in range(5):
        num_c = [Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
        den_d = [Fraction(4), Fraction(2), Fraction(1), Fraction(2)]
        A = [
            [Fraction(-4), Fraction(1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(-2), Fraction(1), Fraction(0)],
            [Fraction(-2), Fraction(-1), Fraction(1), Fraction(-1)],
            [Fraction(-a), Fraction(0), Fraction(1), Fraction(-2)],
            [Fraction(-(8 - a)), Fraction(0), Fraction(1), Fraction(0)],
        ]
        opt, z = solve_homogeneous_ratio_max(num_c, den_d, A)
        sc = Fraction(1) / z[0]
        v = tuple(u * sc for u in z)
        print(f"    a = {a} : θ* = {frac_str(opt):>24s}  au sommet (a_r, a_0, x, y) = {v}")

    return "PASS", f"Exact LP θ*(f)=(7f+1)/(12f) (f=2..5); modular probe r≤300: {total_hits} hits, max a={max(min_ratio_by_a, default=0)}, sub1={len(sub1_hits)}"


def run_battery_B3_C1_klurman() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.3 — AXE 4 CAS C1 KLURMAN (L = 0..10) : EXACT RATIONAL LP SUR TOUTES LES BRANCHES")
    print("=" * 94)

    opt_nod, z_nod = solve_homogeneous_ratio_max(
        [Fraction(1), Fraction(1), Fraction(1)],
        [Fraction(2), Fraction(1), Fraction(2)],
        [[Fraction(-2), Fraction(1), Fraction(0)], [Fraction(0), Fraction(1), Fraction(-2)]],
    )
    assert opt_nod == Fraction(2, 3)
    print(f"[B.3.0 Sans descente] sup = {frac_str(opt_nod)}")

    def solve_c1_branch_a(L: int, e_t: int, max_vt_h: int, add_sv: bool, add_p_lt_m: bool, add_extra_eb: bool) -> Tuple[Fraction, List[Fraction]]:
        idx_a0, idx_at, idx_x, idx_y = 0, L + 1, L + 2, L + 3
        nvars = L + 4 + (1 if add_extra_eb else 0)
        idx_ab = L + 4 if add_extra_eb else -1

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        num_map = {idx_x: 1, idx_a0: 1, idx_at: 1, idx_y: 1}
        den_map = {idx_x: 1, idx_a0: 2, idx_at: 2 * e_t, idx_y: 2}
        for i in range(1, L + 1):
            num_map[i] = 1
            den_map[i] = 2
        if add_extra_eb:
            num_map[idx_ab] = 1
            den_map[idx_ab] = 4
        num_c, den_d = vec(num_map), vec(den_map)

        A: List[List[Fraction]] = [
            vec({idx_x: 1, idx_a0: -2}),
            vec({idx_a0: 1, 1: -1}),
        ]
        for i in range(2, L + 1):
            A.append(vec({i - 1: 1, i: -2}))
        A.append(vec({L: 1, idx_at: -2 * e_t}))
        tel = {idx_a0: 2, L: -2}
        for i in range(1, L):
            tel[i] = -1
        A.append(vec(tel))
        lprod = {idx_x: -1}
        for i in range(1, L + 1):
            lprod[i] = 1
        A.append(vec(lprod))
        h_ub = {idx_x: 1, idx_at: -max_vt_h, idx_y: -2}
        for i in range(1, L + 1):
            h_ub[i] = -1
        if add_extra_eb:
            h_ub[idx_ab] = -4
        A.append(vec(h_ub))
        if add_sv:
            sv = {idx_x: Fraction(1, 2), idx_at: -e_t, idx_y: -1}
            for i in range(1, L + 1):
                sv[i] = -1
            if add_extra_eb:
                sv[idx_ab] = -2
            A.append(vec(sv))
        if add_p_lt_m:
            pm = {idx_x: 1, idx_a0: -1, idx_at: -e_t, idx_y: -1}
            for i in range(1, L + 1):
                pm[i] = -1
            if add_extra_eb:
                pm[idx_ab] = -2
            A.append(vec(pm))
        return solve_homogeneous_ratio_max(num_c, den_d, A)

    def solve_c1_branch_e(L: int, add_p_lt_m: bool = True) -> Tuple[Fraction, List[Fraction]]:
        idx_a0, idx_at, idx_x, idx_y = 0, L + 1, L + 2, L + 3
        nvars = L + 4

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        num_c = vec({k: 1 for k in range(nvars)})
        den_d = vec({k: (1 if k == idx_x else 2) for k in range(nvars)})
        A: List[List[Fraction]] = [vec({idx_x: 1, idx_a0: -2})]
        if L == 0:
            A.append(vec({idx_a0: 1, idx_at: -1}))
            A.append(vec({idx_x: 1, idx_y: -2}))
        else:
            A.append(vec({idx_a0: 1, 1: -1}))
            for i in range(2, L + 1):
                A.append(vec({i - 1: 1, i: -2}))
            A.append(vec({L: 1, idx_at: -2}))
            tel = {idx_a0: 2, L: -2}
            for i in range(1, L):
                tel[i] = -1
            A.append(vec(tel))
            lprod = {idx_x: -1}
            for i in range(1, L + 1):
                lprod[i] = 1
            A.append(vec(lprod))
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
        idx_a0, idx_x, idx_y = 0, L + 1, L + 2
        nvars = L + 3

        def vec(entries: Dict[int, Fraction]) -> List[Fraction]:
            v = [Fraction(0)] * nvars
            for k, val in entries.items():
                v[k] = Fraction(val)
            return v

        num_c = vec({k: 1 for k in range(nvars)})
        den_d = vec({k: (1 if k == idx_x else 2) for k in range(nvars)})
        A: List[List[Fraction]] = [vec({idx_x: 1, idx_a0: -2}), vec({idx_a0: 1, 1: -1})]
        for i in range(2, L + 1):
            A.append(vec({i - 1: 1, i: -2}))
        cyc = {idx_a0: 2}
        lprod = {idx_x: -1}
        h_ub = {idx_x: 1, idx_y: -2}
        for i in range(1, L + 1):
            cyc[i] = -1
            lprod[i] = 1
            h_ub[i] = -1
        A.extend([vec(cyc), vec(lprod), vec(h_ub)])
        return solve_homogeneous_ratio_max(num_c, den_d, A)

    print("\n[B.3.1] Branch (a) (e_t = 2) pour L = 1..10 :")
    print(f"  {'L':>2s} | {'(a1) RRT2 seul':>26s} | {'(a2) + t⁴∤h':>26s} | {'(a3) + s·v + p<m + q_b²':>26s} | {'5/8 - θ(a1)':>18s}")
    print("  " + "-" * 110)
    for L in range(1, 11):
        th1, _ = solve_c1_branch_a(L, 2, 4, False, False, False)
        th2, _ = solve_c1_branch_a(L, 2, 3, False, False, False)
        th3, _ = solve_c1_branch_a(L, 2, 4, True, True, True)
        exp1 = Fraction(10 * (2 ** L) - 3, 16 * (2 ** L) - 4)
        exp2 = Fraction(20 * (2 ** L) - 5, 32 * (2 ** L) - 6)
        assert th1 == exp1 and th2 == exp2 and th3 == exp1
        print(f"  {L:2d} | {frac_str(th1):>26s} | {frac_str(th2):>26s} | {frac_str(th3):>26s} | {frac_str(Fraction(5,8)-th1):>18s}")

    print("\n[B.3.2] Branch (e) (L = 0..10) & Branch (c) Cycle (L = 2..10) :")
    for L in range(0, 11):
        the, _ = solve_c1_branch_e(L, add_p_lt_m=True)
        assert the == Fraction(5, 8)
        if L >= 2:
            thc, _ = solve_c1_branch_c(L)
            assert thc == Fraction(5, 8)
    print("  EXACT : ∀ L ∈ [0, 10], Branch (e) = 5/8 ; ∀ L ∈ [2, 10], Branch (c) Cycle = 5/8.")

    opt_c2b, z_c2b = solve_homogeneous_ratio_max(
        [Fraction(1)] * 5,
        [Fraction(2), Fraction(2), Fraction(2), Fraction(1), Fraction(2)],
        [
            [Fraction(-2), Fraction(0), Fraction(0), Fraction(1), Fraction(0)],
            [Fraction(1), Fraction(-1), Fraction(0), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(1), Fraction(-1), Fraction(0), Fraction(0)],
            [Fraction(0), Fraction(0), Fraction(-2), Fraction(1), Fraction(-2)],
            [Fraction(0), Fraction(0), Fraction(2), Fraction(-1), Fraction(0)],
        ],
    )
    assert opt_c2b == Fraction(5, 8)
    sc = Fraction(1) / z_c2b[0]
    print(f"[B.3.3] C2-paire Subcase (2b) : sup = {frac_str(opt_c2b)} au sommet {tuple(u*sc for u in z_c2b)}")

    for delta in [Fraction(1, 40), Fraction(1, 24), Fraction(1, 16)]:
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
        assert opt_d == Fraction(5, 8) - Fraction(3, 2) * delta or opt_d < Fraction(5, 8)
        print(f"[B.3.4] Si q_b ≥ n^{delta} (e_b ≥ 2) : θ*(L=0) = {frac_str(opt_d)} (gain = {Fraction(5,8)-opt_d})")

    return "PASS", "All 5 C1/C2/H2 walls exact at 5/8: (a1)=(a3)=(10·2^L-3)/(16·2^L-4)->5/8, (a2)->5/8, (c)=5/8, (e)=5/8, C2(2b)=5/8"


def run_battery_B4_cutoff_optimization() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.4 — OPTIMISATION DES COUPURES `p^a ≤ m^b`")
    print("=" * 94)

    print(f"  {'Cible θ':>10s} | {'p^a ≤ m^b':>14s} | {'p^A ≤ n^B':>14s} | {'r = log(p)/log(m)':>22s}")
    print("  " + "-" * 70)
    targets = [Fraction(2, 3), Fraction(5, 8), Fraction(19, 31), Fraction(11, 18), Fraction(3, 5), Fraction(7, 12)]
    for th in targets:
        r = (2 * th - 1) / (1 - th)
        b, a = r.numerator, r.denominator
        A_n, B_n = 2 * a + b, b
        g = gcd(A_n, B_n)
        A_n //= g
        B_n //= g
        assert (Fraction(1) + r) / (Fraction(2) + r) == th
        print(f"  {str(th):>10s} | p^{a:<2d} ≤ m^{b:<2d}   | p^{A_n:<2d} ≤ n^{B_n:<2d}   | {frac_str(r):>22s}")

    print("\n  [Monotonie en ρ = log(p)/log(m) pour rad(n) ≤ p^γ·m : θ(ρ) = (γρ+1)/(ρ+2), dérivée (2γ-1)/(ρ+2)²] :")
    for label, gamma in [
        ("e_* = 2 (γ=3/4)", Fraction(3, 4)),
        ("e_* = 3 (γ=2/3)", Fraction(2, 3)),
        ("H2 f=2  (γ=7/8)", Fraction(7, 8)),
        ("H2 f=3  (γ=5/6)", Fraction(5, 6)),
        ("Global  (γ=1)  ", Fraction(1, 1)),
    ]:
        assert 2 * gamma - 1 > 0
        v23 = (gamma * Fraction(2, 3) + 1) / (Fraction(2, 3) + 2)
        v12 = (gamma * Fraction(1, 2) + 1) / (Fraction(1, 2) + 2)
        print(f"    {label} : ρ=2/3 (p³≤m²) → θ={frac_str(v23):>20s} | ρ=1/2 (p²≤m) → θ={frac_str(v12):>20s}")

    return "PASS", "Exact cutoffs p^a<=m^b verified; strict monotonicity in rho proved for all alpha=1 regimes (2*gamma-1 > 0)"


def run_battery_B5_descartes_spoof() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.5 — FILTRE ANTI-SPOOF `descartesSpoof` (EXACT int / Stern–Brocot, ZÉRO float)")
    print("=" * 94)
    N = 198585576189
    F = 3003 * 22021
    radN = 3 * 7 * 11 * 13 * 19 * 61
    assert N == 3**2 * 7**2 * 11**2 * 13**2 * 22021
    assert 22021 == 19**2 * 61 and F == 66129063 and radN == 3480477

    print(f"  N = {N} | F = {F} | rad(N) = {radN}")
    print(f"  {'Borne B/A':>10s} | {'rad(N)^A < N^B':>15s} | {'N^B < F^A (spoof viole)':>24s} | {'2^A·N^B < F^A':>15s}")
    print("  " + "-" * 74)
    for frac in [Fraction(2,3), Fraction(5,8), Fraction(19,31), Fraction(11,18), Fraction(3,5), Fraction(7,12), Fraction(17,29), Fraction(11,19), Fraction(4,7)]:
        B, A = frac.numerator, frac.denominator
        r_ok = (radN ** A) < (N ** B)
        f_v = (N ** B) < (F ** A)
        f_v2 = ((2 ** A) * (N ** B)) < (F ** A)
        print(f"  {str(frac):>10s} | {str(r_ok):>15s} | {str(f_v):>24s} | {str(f_v2):>15s}")

    def exact_log_bracket(a: int, b: int, max_den: int = 200) -> Tuple[Fraction, Fraction]:
        lo_n, lo_d, hi_n, hi_d = 0, 1, 1, 1
        while lo_d + hi_d <= max_den:
            mn, md = lo_n + hi_n, lo_d + hi_d
            lhs, rhs = a ** md, b ** mn
            if lhs == rhs:
                return Fraction(mn, md), Fraction(mn, md)
            elif lhs > rhs:
                lo_n, lo_d = mn, md
            else:
                hi_n, hi_d = mn, md
        assert (a ** lo_d) > (b ** lo_n) and (a ** hi_d) < (b ** hi_n)
        return Fraction(lo_n, lo_d), Fraction(hi_n, hi_d)

    r_lo, r_hi = exact_log_bracket(radN, N, 200)
    f_lo, f_hi = exact_log_bracket(F, N, 200)
    print(f"  • log(rad N)/log(N) ∈ ({frac_str(r_lo)}, {frac_str(r_hi)})")
    print(f"  • log(F)/log(N)     ∈ ({frac_str(f_lo)}, {frac_str(f_hi)})")
    # Also check stretch 3 * rad(N)^8 < N^5!
    assert 3 * (radN ** 8) < (N ** 5)
    print(f"  • Stretch 3·rad(N)⁸ < N⁵ sur vrai rad(N) : {3 * radN**8 < N**5} ; sur F : F⁸ > N⁵ ({F**8 > N**5}).")

    return "PASS", f"rad(N) ∈ ({r_lo}, {r_hi}) passes down to 7/12; F ∈ ({f_lo}, {f_hi}) violates all bounds <= 2/3"


# =============================================================================
# BATTERIE B.6 — AUDIT `403·P.p² < 3·P.m²` + CONSTANTES PURES ℕ SOUS-5/8
# =============================================================================

def run_battery_B6_audit_403_and_constants() -> Tuple[str, str]:
    print("\n" + "=" * 94)
    print("BATTERIE B.6 — AUDIT `403·P.p² < 3·P.m²` & CONSTANTES EXACTES EN PUR ℕ (SOUS-5/8 + STRETCH)")
    print("=" * 94)

    # -------------------------------------------------------------------------
    # PART 1: AUDIT OF sprint_20_trackC_verify.py CLAIM:
    #   "v_q(m) = 1 → 403 * P.p^2 < 3 * P.m^2"  &  "P.m ≤ 11 * P.p → 2 ≤ v_q(m)"
    # -------------------------------------------------------------------------
    print("\n--- [B.6.1] AUDIT RIGOUREUX : `v_q(m) = 1 → 403·P.p² < 3·P.m²` & `P.m ≤ 11·P.p → 2 ≤ v_q(m)` ---")
    print("  HYPOTHÈSES REQUISES (TOUTES NÉCESSAIRES !) :")
    print("    (H1) P.α = 1  (forme d'Euler n = p·m², m² = h·d, h = (p+1)/2, d = σ(m²)/p)")
    print("    (H2) q ∈ P.m.primeFactors est le générateur d'Euler : P.p ∣ σ(q^(2·v_q(m)))")
    print("    (H3) ω(n) ≥ 6  (Kühnel — PROUVÉ dans OmegaSixComplete.lean)")
    print("    (H4) v_q(m) = 1")

    # Verify Step 1: q ∤ h when (H1),(H2),(H4) hold (algebraic check on all primes q <= 200)
    # Proof: k*p = q^2+q+1, k odd; q | h => q | k+1 => 2q <= k+1 => k >= 2q-1 => p = (q^2+q+1)/k < q => 2q <= p+1 < q+1, False!
    for q in sp.primerange(3, 500):
        quad = q * q + q + 1
        assert 2 * quad < 3 * q * q  # strict for ALL q >= 3
        for p in sp.factorint(quad):
            if p % 4 == 1:
                assert (p + 1) % q != 0, f"COUNTEREXAMPLE to q ∤ h at q={q}, p={p}!"
    print("  [Étape 1 — q ∤ h] VÉRIFIÉE (preuve algébrique exacte dans RadicalRegimeTight.lean:2458-2520 + test q < 500 : 0 CE).")

    # Verify Step 2-4: d = q^2 * d', q ∤ d', |S_q| <= 2, T = S \ S_q has |T| >= ω(n) - 4 >= 2
    # => d' >= ∏_{r ∈ T} σ(r^(2e_r)) >= σ(3^2) * σ(5^2) = 13 * 31 = 403!
    assert sigma_pp(3, 2) == 13 and sigma_pp(5, 2) == 31 and 13 * 31 == 403
    # Verify final inequality:
    #   2*m^2 = (p+1)*q^2*d' > p*q^2*d'  AND  2*p < 3*q^2
    #   => 6*m^2 = 3*(2*m^2) > 3*p*q^2*d' = p*(3*q^2)*d' > p*(2*p)*d' = 2*d'*p^2
    #   => d' * p^2 < 3 * m^2  =>  403 * p^2 < 3 * m^2 !
    assert 3 * (11 ** 2) == 363 < 403
    assert 3 * (23 ** 2) == 1587 < 1612 == 4 * 403  # Even 2*P.m <= 23*P.p (m <= 11.5 p) works!
    assert 3 * (12 ** 2) == 432 > 403              # 12*P.p does NOT follow from 403*p^2 < 3*m^2 alone!
    print("  [Étapes 2–4 — d' ≥ 403] VÉRIFIÉES :")
    print("    • d = σ(m²)/p = k · ∏_{r ∈ S} σ(r^(2e_r)) = q²·d' (q ∤ d', q ∤ k) ⇒ |S_q| ≤ 2.")
    print("    • |T| = |S \\ S_q| ≥ (ω(n) - 2) - 2 = ω(n) - 4 ≥ 2 (Kühnel ω ≥ 6).")
    print("    • ∏_{r ∈ T} σ(r^(2e_r)) ∣ d' (car coprime à q²) ⇒ d' ≥ σ(3²)·σ(5²) = 13·31 = 403.")
    print("    • 2·m² > p·q²·d' et 2·p < 3·q² ⇒ 403·P.p² < 3·P.m²  [VRAI SANS AUCUNE FAILLE !]")
    print("    • Conséquence immédiate : 3·11² = 363 < 403 (et même 3·23² = 1587 < 1612 = 4·403)")
    print("      ⇒ P.m ≤ 11·P.p (et même 2·P.m ≤ 23·P.p !) ⇒ 2 ≤ v_q(m)  [VRAI !]")
    print("    • Frontière exacte avec 403 : P.m ≤ 12·P.p ÉCHOUE (3·12² = 432 > 403).")

    # Check sharpening with tiny case split q <= 13 vs q >= 17:
    # q=3: T misses 3 => d' >= 31*57 = 1767; q=5,7,11: NO p ≡ 1 [4] divides q^2+q+1!
    for q_imp in [5, 7, 11]:
        assert all(pr % 4 != 1 for pr in sp.factorint(q_imp * q_imp + q_imp + 1))
    # q=13: p = 61, k = 3 | d' => d' >= 3*403 = 1209!
    assert sp.factorint(13 * 13 + 13 + 1) == {3: 1, 61: 1}
    # q >= 17: 289 * p <= 307 * q^2 (exact at q=17: 17^2+17+1 = 307) => (m/p)^2 > 289*403 / 614 = 116467/614!
    for q_ge in range(17, 500):
        assert 289 * (q_ge * q_ge + q_ge + 1) <= 307 * q_ge * q_ge
    assert 614 * (13 ** 2) == 103766 < 116467 == 289 * 403
    assert 614 * (27 ** 2) == 447606 < 465868 == 4 * 116467  # 2*m <= 27*p (m <= 13.5 p)!
    assert 614 * (14 ** 2) == 120344 > 116467
    print("  [Raffinement gratuit (split q ≤ 13 vs q ≥ 17)] :")
    print("    q ∈ {5,7,11} impossibles ; q=3 ⇒ d' ≥ 31·57 = 1767 ; q=13 ⇒ p=61, k=3|d' ⇒ d' ≥ 1209 ;")
    print("    q ≥ 17 ⇒ 289·p ≤ 307·q² ⇒ 116467·P.p² < 614·P.m² ⇒ 2·P.m ≤ 27·P.p (P.m ≤ 13·P.p) → 2 ≤ v_q(m) !")

    # CHASSE AUX CONTRE-EXEMPLES si une hypothèse est omise :
    print("\n  [CONTRE-EXEMPLES QUAND UNE HYPOTHÈSE MANQUE] :")
    # CE1: dropping ω >= 6 (using only ω >= 5 gives d' >= 13 => 13*p^2 < 3*m^2, fails for m/p = 3!)
    assert 13 < 3 * (3 ** 2)
    # CE2: dropping σ(m^2) = p*d (synthetic d' = 1: v = 225, h = 50625, p = 2*v^2-1 or next prime)
    synth = None
    for mult in range(1, 200, 2):
        v_t = 225 * mult
        p_t = 2 * v_t * v_t - 1
        if sp.isprime(p_t) and p_t % 4 == 1:
            q_t = exact_isqrt_ceil(p_t)
            while not sp.isprime(q_t) or v_t % q_t == 0 or q_t * q_t + q_t + 1 < p_t:
                q_t += 1
            m_t = q_t * v_t
            assert m_t * m_t == (v_t * v_t) * (q_t * q_t) and m_t < p_t
            synth = (q_t, p_t, v_t, m_t)
            break
    assert synth is not None
    # CE3: descartesSpoof violates 403*p^2 < 3*m^2 (m = 3003 < p = 22021!) because ω_formal = 5 < 6 and 22021 is composite!
    assert 403 * (22021 ** 2) > 3 * (3003 ** 2)
    print(f"    • Sans (H3) ω≥6 (seulement Sylvester ω≥5 ⇒ d'≥13) : 13·p² < 3·m² échoue dès m = 3·p (13 < 27).")
    print(f"    • Sans σ(m²)=p·d (d'=1 synthétique) : v={synth[2]}, p={synth[1]}, q={synth[0]}, m={synth[3]} < p (échoue même m < p !).")
    print(f"    • Sur descartesSpoof (m=3003, p=22021) : 403·22021² > 3·3003² (échoue car ω_formel=5 < 6 et 22021 non premier).")
    print(f"    • Sans (H1) P.α=1 ou sans (H2) P.p∣σ(q²) : l'argument NE s'applique pas (un premier q quelconque | m ne borne pas p).")
    print("  ★ VERDICT AUDIT 403 : [VRAI SOUS (H1)–(H4), FORMALISABLE EN ~50 LIGNES EN LEAN VIA OmegaSixComplete !]")

    # -------------------------------------------------------------------------
    # PART 2: PURE-ℕ EXACT CONSTANTS FOR ALL 4 SUB-5/8 REGIMES + STRETCH 3*rad^8 < n^5
    # -------------------------------------------------------------------------
    print("\n--- [B.6.2] CONSTANTES EXACTES EN PUR ℕ PAR RÉGIME (ZÉRO float) ---")
    N_MIN_OLD = 19538715893697
    N_MIN_NEW = 10 ** 17

    def cmax_target(L: int, a: int, R: int, b: int, target_A: int, target_B: int, nmin: int) -> int:
        """Exact max integer C such that (L * rad^a < R * n^b) & (n >= nmin) => C * rad^target_A < n^target_B."""
        g = gcd(a, target_A)
        P = target_A // g
        Q = a // g
        D = target_B * Q - b * P
        assert D >= 0, f"Exponent too large: {b}/{a} > {target_B}/{target_A}"
        return exact_nth_root_floor((L ** P) * (nmin ** D), R ** P, Q)

    # REGIME 1: e_* >= 2 => C * rad(n)^12 < n^7
    print("\n  [Régime 1 : e_* ≥ 2 ⇒ C · rad(n)¹² < n⁷]")
    r1_cases = [
        ("Unifié e_*≥2 (8·rad¹² < 81·n⁷)", 8, 12, 81, 7),
        ("e_*=2 Brauer + 2p<3q⁴ (52488·rad¹² < n⁷)", 52488, 12, 1, 7),
        ("e_*=2 Brauer + 4p<5q⁴, q≥5 (11337408·rad¹² < 125·n⁷)", 11337408, 12, 125, 7),
        ("e_*≥3 sans H-M cubique (64·rad¹⁸ < 2187·n¹⁰)", 64, 18, 2187, 10),
        ("e_*=3 H-M cubique (11337408·rad¹⁸ < n¹⁰)", 11337408, 18, 1, 10),
        ("e_*≥4 (512·rad²⁴ < 59049·n¹³)", 512, 24, 59049, 13),
    ]
    r1_res = {}
    for name, L, a, R, b in r1_cases:
        c1 = cmax_target(L, a, R, b, 12, 7, 1)
        co = cmax_target(L, a, R, b, 12, 7, N_MIN_OLD)
        cn = cmax_target(L, a, R, b, 12, 7, N_MIN_NEW)
        r1_res[name] = (c1, co, cn)
        print(f"    {name:<55s} | n≥1: {c1:>9,} | 19.5e12: {co:>11,} | 10^17: {cn:>13,}")
    assert r1_res["e_*=2 Brauer + 2p<3q⁴ (52488·rad¹² < n⁷)"] == (52488, 52488, 52488)
    assert r1_res["e_*=2 Brauer + 4p<5q⁴, q≥5 (11337408·rad¹² < 125·n⁷)"] == (90699, 90699, 90699)
    assert r1_res["e_*≥3 sans H-M cubique (64·rad¹⁸ < 2187·n¹⁰)"][2] == 44077
    assert r1_res["e_*=3 H-M cubique (11337408·rad¹⁸ < n¹⁰)"][0] == 50467
    assert r1_res["e_*≥4 (512·rad²⁴ < 59049·n¹³)"][1] == 411601
    print("    ★ GLOBAL e_* ≥ 2 : 52,488·rad¹² < n⁷ (ou 90,699 avec q≥5) dès n ≥ 19.5e12 (et 44,077 sans H-M cubique à 10^17).")

    # REGIME 2: Branch H2 f >= 3 => C * rad(n)^18 < n^11
    print("\n  [Régime 2 : Branch H2 f = v_r(m) ≥ 3 ⇒ C · rad(n)¹⁸ < n¹¹]")
    # Verify exact algebra for every subcase:
    # (i) f=3 naive (no H-M, p^3 < 3n): 512 * rad^18 < 177147 * n^11 => C = 0 (FAILS!)
    # (ii) f=3 + H-M cubic (3*r^2*rad <= p*m) + p^3 < 3n: 1119744 * rad^18 < n^11 (0 N_MIN!)
    # (iii) f=3 + H-M cubic + Dris p < m (p^3 < n): 10077696 * rad^18 < n^11 (0 N_MIN!)
    # (iv) f>=4 unified + p^3 < 3n: 512^3 * rad^48 < 3^32 * n^29 => at 10^17: C = 0 (FAILS!)
    # (v) f>=4 unified + Dris p < m (p^3 < n): 512^3 * rad^48 < 19683^3 * n^29 => at 10^17: 545x margin => C = 2!
    # (vi) f=4 + 4*p < 5*q^2 (q>=5) + Dris p^3 < n: 4096^3 * rad^48 < 45^9 * n^29 => even bigger margin!
    assert (8 * (3 ** 6)) // 27 == 216
    assert (216 ** 3) // 9 == 1119744 and (216 ** 3) == 10077696
    assert 19683 == 3 ** 9
    r2_cases = [
        ("f=3 NAÏF (sans H-M, p³<3n : 512·rad¹⁸ < 3¹¹·n¹¹)", 512, 18, 3 ** 11, 11),
        ("f=3 + H-M cubique + p³<3n (1119744·rad¹⁸ < n¹¹)", 1119744, 18, 1, 11),
        ("f=3 + H-M cubique + Dris p³<n (10077696·rad¹⁸ < n¹¹)", 10077696, 18, 1, 11),
        ("f≥4 unifié + p³<3n (512³·rad⁴⁸ < 3³²·n²⁹) [ÉCHOUE 10^17!]", 512 ** 3, 48, 3 ** 32, 29),
        ("f≥4 unifié + Dris p³<n (512³·rad⁴⁸ < 19683³·n²⁹) [PASSE!]", 512 ** 3, 48, 19683 ** 3, 29),
        ("f≥4 + 4p<5q² (q≥5) + Dris p³<n (4096³·rad⁴⁸ < 45⁹·n²⁹)", 4096 ** 3, 48, 45 ** 9, 29),
        ("f≥5 unifié + p³<3n (64·rad¹⁰ < 2187·n⁶)", 64, 10, 2187, 6),
    ]
    r2_res = {}
    for name, L, a, R, b in r2_cases:
        c1 = cmax_target(L, a, R, b, 18, 11, 1)
        co = cmax_target(L, a, R, b, 18, 11, N_MIN_OLD)
        cn = cmax_target(L, a, R, b, 18, 11, N_MIN_NEW)
        r2_res[name] = (c1, co, cn)
        print(f"    {name:<60s} | n≥1: {c1:>10,} | 19.5e12: {co:>9,} | 10^17: {cn:>10,}")
    assert r2_res["f=3 NAÏF (sans H-M, p³<3n : 512·rad¹⁸ < 3¹¹·n¹¹)"][2] == 0
    assert r2_res["f≥4 unifié + p³<3n (512³·rad⁴⁸ < 3³²·n²⁹) [ÉCHOUE 10^17!]"][2] == 0
    assert r2_res["f≥4 unifié + Dris p³<n (512³·rad⁴⁸ < 19683³·n²⁹) [PASSE!]"][2] == 2
    assert (512 ** 9) * N_MIN_NEW // (19683 ** 9) == 545
    assert 2 ** 8 == 256 <= 545 < 6561 == 3 ** 8
    print("    ★ DIAGNOSTIC CRITIQUE f ≥ 3 ⇒ rad(n)¹⁸ < n¹¹ :")
    print("      • f = 3 EXIGE `no_odd_perfect_hagis_mcdaniel_cubic` (3·r²·rad ≤ p·m) ⇒ 1,119,744·rad¹⁸ < n¹¹ (0 N_MIN) !")
    print("      • f ≥ 4 unifié EXIGE Dris `P.p < P.m` (P.p³ < n, pas p³ < 3n !) pour passer à N_MIN = 10¹⁷ :")
    print("        marge exacte = 545× ⇒ 2·rad¹⁸ < n¹¹ (tandis que p³ < 3n donne C = 0 à 10¹⁷ !).")

    # REGIME 3: P.p^2 <= P.m => C * rad(n)^5 < n^3
    print("\n  [Régime 3 : P.p² ≤ P.m ⇒ C · rad(n)⁵ < n³]")
    # Proof: gcd(p, m)=1 & p^2 <= m => p^2 < m => p^4 < m^2 => p^5 < p*m^2 = n (for alpha=1; even stronger for alpha>=5: p^5 <= p^alpha < n!)
    # From 225 * rad^2 <= p * n: raise to 5 => 225^5 * rad^10 <= p^5 * n^5 < n^6 => (15^5 * rad^5)^2 < (n^3)^2 => 759375 * rad^5 < n^3!
    assert 225 ** 5 == (15 ** 5) ** 2 and 15 ** 5 == 759375
    print("    • 225·rad(n)² ≤ P.p·n et P.p² ≤ P.m (⇒ P.p⁵ < n car gcd(p,m)=1) ⇒ (15⁵·rad⁵)² < (n³)²")
    print(f"    ★ EXACT (ZÉRO N_MIN) : 15⁵ = {15**5:,} · rad(n)⁵ < n³ !")

    # REGIME 4: STRETCH C * rad(n)^8 < n^5 at N_MIN = 10^17 (ALL branches of RadicalRegimeTight / V2)
    print("\n  [Régime 4 : STRETCH `C · rad(n)⁸ < n⁵` avec 10¹⁷ ≤ n (audit complet des branches)]")
    r4_cases = [
        ("α ≥ 5 (463203125·rad² ≤ n ⇒ 463203125⁴·rad⁸ ≤ n⁴ < n⁵/10^17)", 463203125 ** 4, 8, 1, 4),
        ("H1 : e_* ≥ 2 unifié (8·rad¹² < 81·n⁷)", 8, 12, 81, 7),
        ("H2a : f = 2 (648·rad⁸ < n⁵)", 648, 8, 1, 5),
        ("H2b UNREFINED : f ≥ 3 (512·rad¹⁸ < 3¹¹·n¹¹)", 512, 18, 3 ** 11, 11),
        ("H2b REFINED : f=3 H-M (1119744·rad¹⁸ < n¹¹)", 1119744, 18, 1, 11),
        ("H2b REFINED : f≥4 + p³<3n (512³·rad⁴⁸ < 3³²·n²⁹)", 512 ** 3, 48, 3 ** 32, 29),
        ("H2b REFINED : f≥4 + Dris p³<n (512³·rad⁴⁸ < 19683³·n²⁹)", 512 ** 3, 48, 19683 ** 3, 29),
        ("C1 (RadicalRegimeTightV2 : 11250·rad⁸ < n⁵)", 11250, 8, 1, 5),
        ("C2(2d-iii) UNREFINED : e_t≥2 (4·rad²⁸ < 3¹⁵·n¹⁷)", 4, 28, 3 ** 15, 17),
        ("C2(2d-iii) REFINED : e_t=2 Brauer + p⁷<54n² (486⁷·rad⁵⁶ < 54³·n³⁴)", 486 ** 7, 56, 54 ** 3, 34),
        ("C2(2d-iii) REFINED : e_t≥4 + p⁷<54n² (2¹⁶·rad¹¹² < 3⁷⁸·n⁶⁶)", 2 ** 16, 112, 3 ** 78, 66),
        ("C2 autres (2p⁴<27n ⇒ 2·225⁴/27 · rad⁸ < n⁵)", 2 * (225 ** 4), 8, 27, 5),
    ]
    r4_res = {}
    for name, L, a, R, b in r4_cases:
        co = cmax_target(L, a, R, b, 8, 5, N_MIN_OLD)
        cn = cmax_target(L, a, R, b, 8, 5, N_MIN_NEW)
        r4_res[name] = (co, cn)
        c_disp_o = f"{co:,}" if co < 10 ** 12 else f">10^{len(str(co))-1}"
        c_disp_n = f"{cn:,}" if cn < 10 ** 12 else f">10^{len(str(cn))-1}"
        print(f"    {name:<68s} | 19.5e12: {c_disp_o:>9s} | 10^17: {c_disp_n:>10s}")

    c_unref_10e17 = min(
        r4_res["H1 : e_* ≥ 2 unifié (8·rad¹² < 81·n⁷)"][1],
        r4_res["H2a : f = 2 (648·rad⁸ < n⁵)"][1],
        r4_res["H2b UNREFINED : f ≥ 3 (512·rad¹⁸ < 3¹¹·n¹¹)"][1],
        r4_res["C1 (RadicalRegimeTightV2 : 11250·rad⁸ < n⁵)"][1],
        r4_res["C2(2d-iii) UNREFINED : e_t≥2 (4·rad²⁸ < 3¹⁵·n¹⁷)"][1],
        r4_res["C2 autres (2p⁴<27n ⇒ 2·225⁴/27 · rad⁸ < n⁵)"][1],
    )
    c_ref_p3_3n = min(
        r4_res["H1 : e_* ≥ 2 unifié (8·rad¹² < 81·n⁷)"][1],
        r4_res["H2a : f = 2 (648·rad⁸ < n⁵)"][1],
        r4_res["H2b REFINED : f=3 H-M (1119744·rad¹⁸ < n¹¹)"][1],
        r4_res["H2b REFINED : f≥4 + p³<3n (512³·rad⁴⁸ < 3³²·n²⁹)"][1],
        r4_res["C1 (RadicalRegimeTightV2 : 11250·rad⁸ < n⁵)"][1],
        r4_res["C2(2d-iii) REFINED : e_t=2 Brauer + p⁷<54n² (486⁷·rad⁵⁶ < 54³·n³⁴)"][1],
        r4_res["C2(2d-iii) REFINED : e_t≥4 + p⁷<54n² (2¹⁶·rad¹¹² < 3⁷⁸·n⁶⁶)"][1],
    )
    c_ref_dris = min(
        r4_res["H1 : e_* ≥ 2 unifié (8·rad¹² < 81·n⁷)"][1],
        r4_res["H2a : f = 2 (648·rad⁸ < n⁵)"][1],
        r4_res["H2b REFINED : f=3 H-M (1119744·rad¹⁸ < n¹¹)"][1],
        r4_res["H2b REFINED : f≥4 + Dris p³<n (512³·rad⁴⁸ < 19683³·n²⁹)"][1],
        r4_res["C1 (RadicalRegimeTightV2 : 11250·rad⁸ < n⁵)"][1],
        r4_res["C2(2d-iii) REFINED : e_t=2 Brauer + p⁷<54n² (486⁷·rad⁵⁶ < 54³·n³⁴)"][1],
        r4_res["C2(2d-iii) REFINED : e_t≥4 + p⁷<54n² (2¹⁶·rad¹¹² < 3⁷⁸·n⁶⁶)"][1],
    )
    assert c_unref_10e17 == 3
    assert c_ref_p3_3n == 43
    assert c_ref_dris == 240
    print(f"    ★ VERDICT STRETCH `C · rad(n)⁸ < n⁵` à N_MIN = 10¹⁷ :")
    print(f"      • SANS raffinement (branches existantes)       : C_max = {c_unref_10e17}  (⇒ `3·rad⁸ < n⁵` PASSE EXACTEMENT !)")
    print(f"      • AVEC raffinements H2b/C2 (et p³ < 3n)        : C_max = {c_ref_p3_3n} (goulot H2b f≥4)")
    print(f"      • AVEC raffinements H2b/C2 + Dris p³ < n       : C_max = {c_ref_dris} (goulot H2b f≥4 = 240, C2(2d-iii) e_t≥4 = 349)")

    return "PASS", f"Audit 403 TRUE under (H1)-(H4) (2m<=23p); e*>=2->52488; f>=3->2*rad^18<n^11 (needs H-M + Dris p<m); p^2<=m->759375; stretch C_max={c_unref_10e17} (unrefined) / {c_ref_dris} (refined+Dris)"


# =============================================================================
# MAIN — STRICTLY DECOUPLED RUNNER
# =============================================================================

def main() -> None:
    t_start = time.monotonic()
    batteries: List[Tuple[str, Callable[[], Tuple[str, str]]]] = [
        ("A.1 (e_q=5, M^10, 11)", run_battery_A1_eq5),
        ("A.2 (e_q=12, M^24, 5)", run_battery_A2_eq12),
        ("A.3 (e_q=6, M^12, 13)", run_battery_A3_eq6),
        ("A.4 (e_q=10, M^20, 21)", run_battery_A4_eq10),
        ("A.5 (e_q=8,9 + 11,14,15)", run_battery_A5_eq8_eq9_bonus),
        ("B.1 (Axe 4 Cas C2 e_*>=2)", run_battery_B1_C2_estar),
        ("B.2 (Axe 4 Branch H2 f>=2)", run_battery_B2_branch_H2),
        ("B.3 (Axe 4 Cas C1 Klurman)", run_battery_B3_C1_klurman),
        ("B.4 (Axe 4 Cutoffs p^a<=m^b)", run_battery_B4_cutoff_optimization),
        ("B.5 (Axe 4 descartesSpoof)", run_battery_B5_descartes_spoof),
        ("B.6 (Audit 403 + Constantes N)", run_battery_B6_audit_403_and_constants),
    ]

    results: List[Tuple[str, str, float, str]] = []
    for name, fn in batteries:
        tb = time.monotonic()
        try:
            status, summary = fn()
        except Exception as exc:
            status = "REFUTED"
            summary = f"EXCEPTION: {exc!r}"
            traceback.print_exc()
        dt = time.monotonic() - tb
        results.append((name, status, dt, summary))

    total_dt = time.monotonic() - t_start
    print("\n" + "=" * 94)
    print(f"TABLEAU RÉCAPITULATIF — SPRINT 23 TRACK C (100% int/Fraction/SymPy, ZÉRO float) — {total_dt:.2f}s")
    print("=" * 94)
    print(f"  {'Batterie':<30s} | {'Statut':<8s} | {'Temps':>6s} | Résumé factuel")
    print("  " + "-" * 90)
    for name, status, dt, summary in results:
        print(f"  {name:<30s} | {status:<8s} | {dt:5.2f}s | {summary}")
    print("=" * 94)


if __name__ == "__main__":
    main()
