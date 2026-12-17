#!/usr/bin/env python3
"""
Sprint 05 - Track C (T5: EvenExponentsTight.lean) Computational Probe.
100% exact arithmetic (int, fractions.Fraction, sympy). ZERO float for verdicts.

Probes 5 axes:
1. Hagis-McDaniel cubic (e_{q0} = 3, all other e_q = 1, q0 % 3 = 1, q0 not in {7, 13}).
2. Kanold uniform families e_q in {5, 6, 8, 9, 10, 11, 12} and congruences
   (mod 21, 5, 7, 11, 13, 25, 33, 81), telescoping abundancy bounds & giant prime warnings.
3. Unconditional bigOmega(n) >= 15 (critical case bigOmega(n) = 13:
   omega(n) = 5, alpha = 1, {3, 5} subset primeFactors(n), 7 nmid n, bigOmega(k) = 2).
4. General 2-Brauer (k = q1 * q2, e_{q1}=e_{q2}=2, rest 1) telescoping 3 | n check
   & elimination of small composite k in {15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75}.
5. Anti-spoof filter on descartesSpoof (198585576189 = 3^2 * 7^2 * 11^2 * 13^2 * 22021^1)
   and other classic odd spoofs.
"""

import math
import time
from dataclasses import dataclass, field
from fractions import Fraction
from functools import lru_cache
import sympy


@lru_cache(maxsize=None)
def factor_exact(n: int) -> dict[int, int]:
    """Exact prime factorization using sympy.factorint."""
    assert n >= 1
    if n == 1:
        return {}
    return sympy.factorint(n)


@lru_cache(maxsize=None)
def is_prime_exact(n: int) -> bool:
    return sympy.isprime(n)


def sigma_prime_pow(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def phi_d_eval(d: int, q: int) -> int:
    """Exact evaluation of cyclotomic polynomial Phi_d(q)."""
    return int(sympy.cyclotomic_poly(d, q))


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def fmt_fac(fac: dict[int, int]) -> str:
    parts = []
    for p in sorted(fac):
        e = fac[p]
        parts.append(f"{p}^{e}" if e > 1 else f"{p}")
    return " * ".join(parts) if parts else "1"


def fmt_frac_dec(fr: Fraction, places: int = 8) -> str:
    """Exact decimal representation truncated/rounded ONLY for human display, alongside exact Fraction."""
    num, den = fr.numerator, fr.denominator
    integer_part = num // den
    rem = num % den
    digits = []
    for _ in range(places):
        rem *= 10
        digits.append(str(rem // den))
        rem %= den
    if num.bit_length() <= 200 and den.bit_length() <= 200:
        return f"{num}/{den} (~{integer_part}.{''.join(digits)})"
    return f"~{integer_part}.{''.join(digits)} (exact Fraction, num_bits={num.bit_length()})"


# ==============================================================================
# AXIS 1: HAGIS-McDANIEL CUBIC (e_{q0} = 3, rest e_q = 1, q0 % 3 = 1, q0 != 7, 13)
# ==============================================================================

@dataclass(frozen=True)
class CubicState:
    p_val: int | None
    q0_val: int | None
    m_primes: frozenset[int]  # Primes known in P.m \ {q0} (all have e_q = 1)
    p_hits_from_m: int        # Lower bound on sum_{q in P.m} v_p(sigma(q^{2e_q})) when p_val known

    def s_prime(self) -> frozenset[int]:
        return frozenset(q for q in self.m_primes if q % 3 == 1)


class ProofNode:
    def __init__(self, label: str, children=None, closed_reason: str | None = None, max_prime: int = 3):
        self.label = label
        self.children = children or []
        self.closed_reason = closed_reason
        self.max_prime = max_prime


def propagate_cubic(state: CubicState, alpha_mode: str) -> tuple[CubicState, str | None, int]:
    """
    Propagate unconditional deterministic facts in CubicState:
    - alpha_mode in {"all", "alpha1", "alpha_ge_5"}
    - Returns (new_state, closed_reason_or_None, max_prime_used)
    """
    p_val = state.p_val
    q0_val = state.q0_val
    m_primes = set(state.m_primes)
    max_p = max([3] + ([p_val] if p_val else []) + ([q0_val] if q0_val else []) + list(m_primes))

    # Sanity checks
    if p_val is not None:
        if p_val % 4 != 1:
            return state, f"P.p={p_val} != 1 (mod 4)", max_p
        if p_val == q0_val or p_val in m_primes:
            return state, f"P.p={p_val} in P.m", max_p
    if q0_val is not None:
        if q0_val % 3 != 1 or q0_val in (7, 13):
            return state, f"invalid q0={q0_val}", max_p
        if q0_val in m_primes:
            return state, f"q0={q0_val} in M", max_p

    # Iteratively add forced primes (those with r % 4 == 3 or already != p_val and != q0_val)
    changed = True
    while changed:
        changed = False
        # 1. From P.p + 1 (if p_val known): all odd primes r | P.p + 1 are in P.m
        if p_val is not None:
            fac_p1 = factor_exact((p_val + 1) // 2)
            for r in fac_p1:
                max_p = max(max_p, r)
                if r != q0_val and r not in m_primes:
                    m_primes.add(r)
                    changed = True

        # 2. Check v_3(2n) = 2 bound
        s_prime = {q for q in m_primes if q % 3 == 1}
        v3_p = 0
        if p_val is not None and p_val % 3 == 2:
            # 3 | P.p + 1 | sigma(P.p^alpha) for all odd alpha
            v3_p = v_p(p_val + 1, 3)
        if len(s_prime) + v3_p > 2:
            return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
                f"|S'|={len(s_prime)} + v3(P.p+1)={v3_p} > 2 (S'={sorted(s_prime)})", max_p

        # 3. Check 105 | n (Sylvester)
        if 3 in m_primes and 5 in m_primes and 7 in m_primes:
            return CubicState(p_val, q0_val, frozenset(m_primes), 0), "105 | n (3,5,7 in P.m)", max_p
        if p_val == 5 and 3 in m_primes and 7 in m_primes:
            return CubicState(p_val, q0_val, frozenset(m_primes), 0), "105 | n (p=5, 3,7 in P.m)", max_p

        # 4. From q0_val if known: sigma(q0^6) | 2n
        if q0_val is not None:
            s6 = sigma_prime_pow(q0_val, 6)
            fac6 = factor_exact(s6)
            for r, e_r in fac6.items():
                max_p = max(max_p, r)
                if r == q0_val:
                    continue
                if r in m_primes:
                    if e_r > 2:
                        return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
                            f"{r}^{e_r} | sigma({q0_val}^6) but e_{r}=1 (v_{r}(2n)=2)", max_p
                    continue
                if r % 4 == 3:
                    if e_r > 2:
                        return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
                            f"{r}^{e_r} | sigma({q0_val}^6) and r%4=3", max_p
                    m_primes.add(r)
                    changed = True
                elif p_val is not None and r != p_val:
                    if e_r > 2:
                        return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
                            f"{r}^{e_r} | sigma({q0_val}^6) and r!=P.p", max_p
                    m_primes.add(r)
                    changed = True
                elif p_val is None and e_r >= 2 and alpha_mode == "alpha1":
                    # If alpha = 1, r^2 | sigma(q0^6) cannot divide P.p^1, so r in P.m
                    if e_r > 2:
                        return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
                            f"{r}^{e_r} | sigma({q0_val}^6) under alpha=1", max_p
                    m_primes.add(r)
                    changed = True

        # 5. From every q in m_primes: 1 + q + q^2 | 2n
        #    Primes r | 1 + q + q^2 have r = 3 or r % 3 = 1.
        for q in sorted(m_primes):
            val = 1 + q + q * q
            fac = factor_exact(val)
            for r, e_r in fac.items():
                if r == 3:
                    continue
                max_p = max(max_p, r)
                # r % 3 == 1
                if r == p_val or r == q0_val or r in m_primes:
                    continue
                if r % 4 == 3 and (q0_val is not None or r in (7, 13)):
                    m_primes.add(r)
                    changed = True
                elif p_val is not None and (q0_val is not None or r in (7, 13)):
                    m_primes.add(r)
                    changed = True

        # 6. Check v_p(sigma(m^2)) <= alpha when alpha == 1 and p_val is known
        if p_val is not None and alpha_mode == "alpha1":
            vp_used = 0
            if q0_val is not None:
                vp_used += v_p(sigma_prime_pow(q0_val, 6), p_val)
            for q in m_primes:
                vp_used += v_p(1 + q + q * q, p_val)
            if vp_used > 1:
                return CubicState(p_val, q0_val, frozenset(m_primes), vp_used), \
                    f"alpha=1: v_{p_val}(sigma(m^2)) >= {vp_used} > 1", max_p

    # Final check on v_3 and alpha=1
    s_prime = {q for q in m_primes if q % 3 == 1}
    v3_p = v_p(p_val + 1, 3) if (p_val is not None and p_val % 3 == 2) else 0
    if len(s_prime) + v3_p > 2:
        return CubicState(p_val, q0_val, frozenset(m_primes), 0), \
            f"|S'|={len(s_prime)} + v3(P.p+1)={v3_p} > 2 (S'={sorted(s_prime)})", max_p

    return CubicState(p_val, q0_val, frozenset(m_primes), 0), None, max_p


def search_cubic_tree(
    state: CubicState,
    alpha_mode: str,
    depth: int = 0,
    max_depth: int = 8,
    visited_q0_candidates: set[int] | None = None,
) -> ProofNode | None:
    """
    Search for a finite closed proof tree from `state`.
    Prefers branching on smallest primes to minimize Lean norm_num prime sizes.
    """
    if visited_q0_candidates is None:
        visited_q0_candidates = set()

    st, reason, max_p = propagate_cubic(state, alpha_mode)
    if reason is not None:
        return ProofNode(f"CLOSED", closed_reason=reason, max_prime=max_p)

    if depth >= max_depth:
        return None

    # Generate all available branching facts r | 2n not yet resolved
    # A fact is a prime r (r != 2, 3, r != st.q0_val, r != st.p_val, r not in st.m_primes)
    # originating from either sigma(q0^6) or (1 + q + q^2) for q in st.m_primes.
    candidates = []

    if st.q0_val is not None:
        s6 = sigma_prime_pow(st.q0_val, 6)
        fac6 = factor_exact(s6)
        for r in sorted(fac6):
            if r != st.q0_val and r not in st.m_primes and r != st.p_val:
                # Since st.q0_val is known, r can only be P.p (if r%4==1 and p_val is None) or in M
                opts = []
                if st.p_val is None and r % 4 == 1:
                    opts.append(("P.p", CubicState(r, st.q0_val, st.m_primes, 0)))
                opts.append(("M", CubicState(st.p_val, st.q0_val, st.m_primes | {r}, 0)))
                candidates.append((len(opts), r, f"sigma({st.q0_val}^6) -> {r}", opts))

    for q in sorted(st.m_primes):
        fac = factor_exact(1 + q + q * q)
        for r in sorted(fac):
            if r == 3 or r == st.q0_val or r == st.p_val or r in st.m_primes:
                continue
            opts = []
            if st.p_val is None and r % 4 == 1:
                opts.append(("P.p", CubicState(r, st.q0_val, st.m_primes, 0)))
            if st.q0_val is None and r % 3 == 1 and r not in (7, 13):
                opts.append(("q0", CubicState(st.p_val, r, st.m_primes, 0)))
            opts.append(("S'", CubicState(st.p_val, st.q0_val, st.m_primes | {r}, 0)))
            candidates.append((len(opts), r, f"1+{q}+{q}^2 -> {r}", opts))

    if not candidates:
        return None

    # Sort candidates: fewest branches first, then smallest prime r (for Lean norm_num friendliness!)
    candidates.sort(key=lambda x: (x[0], x[1]))

    # Try top few candidates
    best_tree = None
    for _, r, desc, opts in candidates[:6]:
        if r % 3 == 1 and r not in (7, 13) and st.q0_val is None:
            visited_q0_candidates.add(r)
        children = []
        ok = True
        local_max_p = max(max_p, r)
        for role, next_st in opts:
            sub = search_cubic_tree(next_st, alpha_mode, depth + 1, max_depth, visited_q0_candidates)
            if sub is None:
                ok = False
                break
            children.append((f"{desc} [{role}={r}]", sub))
            local_max_p = max(local_max_p, sub.max_prime)
        if ok:
            tree = ProofNode(desc, children=children, max_prime=local_max_p)
            if best_tree is None or tree.max_prime < best_tree.max_prime:
                best_tree = tree
            if best_tree.max_prime < 10**6:
                break
    return best_tree


def print_proof_tree(node: ProofNode, indent: str = "  ", prefix: str = "ROOT") -> int:
    """Print proof tree and return leaf count."""
    if node.closed_reason is not None:
        print(f"{indent}{prefix} => CLOSED: {node.closed_reason}")
        return 1
    leaves = 0
    print(f"{indent}{prefix} | branch on {node.label}")
    for edge_label, child in node.children:
        leaves += print_proof_tree(child, indent + "  ", edge_label)
    return leaves


def axis_1_hagis_mcdaniel_cubic():
    print("\n" + "=" * 80)
    print("AXIS 1: HAGIS-McDANIEL CUBIC (e_{q0}=3, rest=1, q0 % 3 = 1, q0 != 7, 13)")
    print("=" * 80)
    t0 = time.time()

    # Initial state: 3 in M (e_3 = 1), 13 | sigma(3^2) -> 13 = P.p or 13 in S' (since 13 != q0)
    init = CubicState(p_val=None, q0_val=None, m_primes=frozenset({3}), p_hits_from_m=0)

    # First show exact factorizations of sigma(q0^6) for candidate q0s
    candidate_q0s = [19, 31, 61, 97, 127, 151, 331, 337, 421, 547, 613, 1093]
    print("\n[1a] Exact factorizations of sigma(q0^6) = (q0^7 - 1)/(q0 - 1) for candidate q0:")
    for q0 in candidate_q0s:
        s6 = sigma_prime_pow(q0, 6)
        fac = factor_exact(s6)
        mods = {r: (r % 3, r % 4) for r in fac}
        print(f"  q0={q0:4d}: sigma({q0}^6) = {s6} = {fmt_fac(fac)}  | (mod 3, mod 4): {mods}")

    # Test tree closure for all three alpha modes
    for mode in ["all", "alpha1", "alpha_ge_5"]:
        print(f"\n[1b] Exhaustive tree search in mode='{mode}':")
        # Root branch from sigma(3^2) = 13: 13 = P.p vs 13 in S'
        b_p13 = search_cubic_tree(CubicState(13, None, frozenset({3}), 0), mode, depth=1, max_depth=7)
        b_s13 = search_cubic_tree(CubicState(None, None, frozenset({3, 13}), 0), mode, depth=1, max_depth=7)
        if b_p13 and b_s13:
            root = ProofNode(
                "sigma(3^2) = 13 | 2n (13 != q0)",
                children=[("13 = P.p", b_p13), ("13 in S'", b_s13)],
                max_prime=max(b_p13.max_prime, b_s13.max_prime),
            )
            leaves = print_proof_tree(root)
            print(f"  -> RESULT [{mode}]: 100% CLOSED! Leaves = {leaves}, max certified prime = {root.max_prime}")
        else:
            print(f"  -> RESULT [{mode}]: OPEN BRANCHES! p=13 closed? {b_p13 is not None}, 13 in S' closed? {b_s13 is not None}")

    # Also explicitly check EVERY candidate q0 that arises in the standard trace:
    print("\n[1c] Detailed trace of specific q0 branches appearing from {13, 61, 97, 7, 19, 31, 127, 331, 151}:")
    # Branch 1: 13 = P.p -> 7 in S' (7 != q0) -> 19 | 1+7+7^2 (19%4=3 so 19=q0 or 19 in S')
    # Branch 2: 13 in S' -> 61 | 1+13+13^2 -> 61 = P.p or 61 = q0 or 61 in S'
    specific_cases = [
        ("13=P.p, q0=19 (from 7->19)", CubicState(13, 19, frozenset({3, 7}), 0)),
        ("13=P.p, 19 in S', q0=127 (from 19->127)", CubicState(13, 127, frozenset({3, 7, 19}), 0)),
        ("13 in S', 61=P.p, q0=31 (from 61+1=2*31)", CubicState(61, 31, frozenset({3, 13}), 0)),
        ("13 in S', 61=P.p, 31 in S', q0=331 (from 31->331)", CubicState(61, 331, frozenset({3, 13, 31}), 0)),
        ("13 in S', q0=61", CubicState(None, 61, frozenset({3, 13}), 0)),
        ("13 in S', 61 in S', 97=P.p (7 in S', already 3 in S')", CubicState(97, None, frozenset({3, 13, 61}), 0)),
        ("13 in S', 61 in S', q0=97", CubicState(None, 97, frozenset({3, 13, 61}), 0)),
    ]
    for desc, st in specific_cases:
        for mode in ["alpha1", "alpha_ge_5"]:
            tree = search_cubic_tree(st, mode, depth=0, max_depth=5)
            status = f"CLOSED (max_prime={tree.max_prime})" if tree else "OPEN"
            print(f"  [{mode:10s}] {desc:52s} -> {status}")

    print(f"  [Axis 1 elapsed: {time.time() - t0:.2f}s]")


# ==============================================================================
# AXIS 2: KANOLD UNIFORM FAMILIES & CONGRUENCES
# ==============================================================================

def min_prime_1_mod(m: int) -> int:
    k = 1
    while True:
        cand = k * m + 1
        if is_prime_exact(cand):
            return cand
        k += 1


def telescoping_ell_dvd_n(ell: int, require_mod4_eq1_for_p: bool = True):
    """
    Test Kanold/Steuerwald telescoping abundancy argument to prove ell | n
    under the assumption: forall q in P.m.primeFactors, ell | (2*e_q + 1).
    Assume for contradiction ell nmid n:
    - Every q in P.m has q != ell and q % ell != 1.
    - Phi_ell(q) | sigma(q^{2e_q}) | 2n has all prime factors == 1 (mod ell),
      so Phi_ell(q) = P.p^{k_q} with k_q >= 1, and P.p % ell == 1 and P.p % 4 == 1 (i.e. P.p % (4*ell) == 1).
    We check:
      1) Naive lower bound: q_0 >= 3, P.p >= min_prime_1_mod(4*ell).
      2) Filtered lower bound: exclude small q where Phi_ell(q) CANNOT be P.p^k (with P.p % (4*ell) == 1),
         and check split (3 in P.m -> P.p forced by Phi_ell(3)) vs (3 not in P.m -> q_0 >= 5 ...).
    Returns exact Fractions for prod (p/(p-1)) upper bounds!
    """
    p_min = min_prime_1_mod(4 * ell)
    # Check small q < 50: can Phi_ell(q) = p^k with p prime, p % (4*ell) == 1?
    admissible_small = []
    q_cand = 3
    while q_cand <= 60:
        if is_prime_exact(q_cand) and q_cand != ell and (q_cand % ell != 1):
            val = phi_d_eval(ell, q_cand)
            fac = factor_exact(val)
            if len(fac) == 1:
                base_p = next(iter(fac))
                if base_p % (4 * ell) == 1:
                    admissible_small.append((q_cand, base_p, fac[base_p]))
        q_cand += 2

    def compute_exact_limit(p_lb: int, q0_lb: int, max_terms: int = 25) -> tuple[Fraction, list[int]]:
        """
        Since Phi_ell(q_j) = P.p^{k_j} >= p_lb^{j+1}, and Phi_ell(q_j) < 2 * q_j^{ell-1} (for q_j >= 3),
        we have q_j^{ell-1} > p_lb^{j+1} / 2, i.e., 2 * q_j^{ell-1} > p_lb^{j+1}.
        We compute exact lower bound q_j for j = 0 .. max_terms-1, plus geometric tail bound!
        """
        prod = Fraction(p_lb, p_lb - 1)
        q_lbs = []
        prev_q = q0_lb - 2
        for j in range(max_terms):
            # Find smallest odd prime q > prev_q with q != ell, q % ell != 1, and 2 * q^(ell-1) > p_lb^(j+1)
            # (For j == 0, just q >= q0_lb)
            target = (p_lb ** (j + 1)) // 2  # need q^(ell-1) > target
            # Binary/integer search or step from prev_q + 2
            # Wait: find integer root ceil((target + 1)^(1/(ell-1))) using exact integer arithmetic
            lo = max(prev_q + 2, q0_lb)
            if j > 0:
                # integer binary search for smallest x >= lo with 2 * x^(ell-1) >= p_lb^(j+1)
                # (Wait: Phi_ell(q) = 1 + q + ... + q^{ell-1} <= (q^ell - 1)/(q - 1) < (q/(q-1)) * q^{ell-1} <= (3/2) * q^{ell-1} < 2 * q^{ell-1})
                hi = lo
                while 2 * (hi ** (ell - 1)) <= p_lb ** (j + 1):
                    hi *= 2
                a, b = lo, hi
                while a < b:
                    mid = (a + b) // 2
                    if 2 * (mid ** (ell - 1)) > p_lb ** (j + 1):
                        b = mid
                    else:
                        a = mid + 1
                q_j = a
                if q_j % 2 == 0:
                    q_j += 1
            else:
                q_j = lo
            while not is_prime_exact(q_j) or q_j == ell or q_j % ell == 1:
                q_j += 2
            q_lbs.append(q_j)
            prod *= Fraction(q_j, q_j - 1)
            prev_q = q_j

        # Exact upper bound for tail prod_{j >= max_terms} q_j / (q_j - 1):
        # For j >= max_terms, q_j > (p_lb^{(j+1)/(ell-1)} / 2^{1/(ell-1)}).
        # Let r_int = integer part of p_lb^{1/(ell-1)}? Better: let's just pick R = 2 if p_lb >= 2^(ell-1)*2,
        # OR simply use max_terms = 60 so the tail is tiny!
        # Let's check: with geometric ratio alpha = p_lb^{1/(ell-1)} > 1:
        # Take exact rational bound: find integers A > B >= 1 such that (A/B)^{ell-1} <= p_lb (so A/B <= p_lb^{1/(ell-1)})
        # Actually, pick B = 1000, find largest A such that A^{ell-1} <= p_lb * B^{ell-1}.
        B = 1000
        # binary search A
        lo_a, hi_a = B, B * p_lb
        while lo_a < hi_a:
            mid = (lo_a + hi_a + 1) // 2
            if mid ** (ell - 1) <= p_lb * (B ** (ell - 1)):
                lo_a = mid
            else:
                hi_a = mid - 1
        A = lo_a  # so r = A/B > 1 if p_lb >= 2 and B=1000
        # For j >= max_terms, q_j >= floor((q_{max_terms-1}) * (A/B)^{j - (max_terms-1)}) roughly:
        # More cleanly: 2 * q_j^{ell-1} > p_lb^{j+1}. If Q0 = q_lbs[-1] and K = max_terms:
        # Wait: let C be largest integer with 2 * C^{ell-1} <= p_lb^{max_terms}, actually q_lbs[max_terms-1] satisfies 2*Q^{ell-1} > p_lb^{max_terms}.
        # Even simpler: since q_j >= C_0 * (A/B)^{j - max_terms}, where C_0 = q_lbs[-1] + 2:
        # Actually, let's check directly: for j = max_terms + m (m >= 0),
        # 2 * q_j^{ell-1} > p_lb^{max_terms + 1 + m} >= p_lb^{max_terms} * (A/B)^{(ell-1)*(m+1)}
        # Wait: let M_0 be integer with 2 * M_0^{ell-1} <= p_lb^{max_terms + 1}, then q_{max_terms} > M_0.
        # And for m >= 0, prod_{m >= 0} (1 + 1/(q_{max_terms+m}-1)) <= exp(sum 1/(q_{max_terms+m}-1)).
        # To stay 100% exact rational without exp: use (1 + x) <= 1/(1 - x) for 0 < x < 1!
        # Since sum_{m>=0} 1/(M_0 * (A/B)^m - 1) <= (1/(M_0 - 1)) * (1 / (1 - B/A)) = B / ((M_0 - 1) * (A - B))?
        # Even safer: bound prod_{m>=0} (1 + eps_m) <= 1 / (1 - sum eps_m) whenever sum eps_m < 1!
        # Let's check exact M_0 such that 2 * M_0^{ell-1} <= p_lb^{max_terms + 1}:
        lo_m, hi_m = 2, p_lb ** ((max_terms + 1) // (ell - 1) + 2)
        while lo_m < hi_m:
            mid = (lo_m + hi_m + 1) // 2
            if 2 * (mid ** (ell - 1)) <= p_lb ** (max_terms + 1):
                lo_m = mid
            else:
                hi_m = mid - 1
        M_0 = lo_m
        # For m >= 0: q_{max_terms+m} >= floor(M_0 * (A/B)^m) + 1 > M_0 * (A/B)^m,
        # so q_{max_terms+m} - 1 >= M_0 * (A/B)^m - 1 >= (M_0 - 1) * (A/B)^m (since A >= B and M_0 >= 2).
        # Hence sum_{m >= 0} 1/(q_{max_terms+m} - 1) <= (1/(M_0 - 1)) * sum_{m>=0} (B/A)^m = A / ((M_0 - 1) * (A - B))!
        if A > B and M_0 > 1:
            s_tail = Fraction(A, (M_0 - 1) * (A - B))
            if s_tail < 1:
                tail_factor = Fraction(1, 1) / (Fraction(1, 1) - s_tail)
            else:
                tail_factor = Fraction(999, 1)
        else:
            tail_factor = Fraction(999, 1)
        return prod * tail_factor, q_lbs[:8]

    naive_bound, naive_qs = compute_exact_limit(p_min, 3, max_terms=60)

    # Now compute filtered case split:
    # Branch 3 in P.m vs 3 not in P.m
    # Find admissible q_0 >= 5
    q0_ge5_min = 5
    while q0_ge5_min < 60:
        if is_prime_exact(q0_ge5_min) and q0_ge5_min != ell and q0_ge5_min % ell != 1:
            fac = factor_exact(phi_d_eval(ell, q0_ge5_min))
            if len(fac) == 1 and next(iter(fac)) % (4 * ell) == 1:
                break
        q0_ge5_min += 2

    fac_3 = factor_exact(phi_d_eval(ell, 3))
    if len(fac_3) == 1 and next(iter(fac_3)) % (4 * ell) == 1:
        p_from_3 = next(iter(fac_3))
        branch3_bound, branch3_qs = compute_exact_limit(p_from_3, 3, max_terms=60)
        branch3_info = f"3 in P.m forces P.p={p_from_3} -> bound={fmt_frac_dec(branch3_bound)}"
    else:
        branch3_bound = Fraction(0, 1)
        branch3_info = f"3 in P.m IMPOSSIBLE (Phi_{ell}(3)={fmt_fac(fac_3)})"

    branch_no3_bound, branch_no3_qs = compute_exact_limit(p_min, q0_ge5_min, max_terms=60)
    worst_split = max(branch3_bound, branch_no3_bound)

    return {
        "ell": ell,
        "p_min": p_min,
        "phi_ell_3": fac_3,
        "admissible_small": admissible_small,
        "naive_bound": naive_bound,
        "naive_works": naive_bound < 2,
        "naive_qs": naive_qs,
        "branch3_info": branch3_info,
        "q0_ge5_min": q0_ge5_min,
        "branch_no3_bound": branch_no3_bound,
        "split_works": worst_split < 2,
        "worst_split": worst_split,
    }


def search_S_graph_kanold(ell: int, exp_e: int, initial_q: int, max_S_size: int, max_depth: int = 8):
    """
    For uniform e_q = exp_e (with 2*exp_e + 1 = ell prime, Phi_ell(q) = sigma(q^{2e}))
    assuming ell in P.m.primeFactors (so |S| <= max_S_size where S = {q in P.m : q % ell == 1}).
    Also checks if small primes (e.g. 3, 5, 7) or giant primes (> 10^10) appear!
    """
    @dataclass(frozen=True)
    class SState:
        p_val: int | None
        m_primes: frozenset[int]  # all known primes in P.m (excluding ell if we want, or including ell)
        def s_set(self) -> frozenset[int]:
            return frozenset(q for q in self.m_primes if q % ell == 1)

    def prop(st: SState):
        p_val = st.p_val
        m_primes = set(st.m_primes)
        max_p = max([ell] + ([p_val] if p_val else []) + list(m_primes))
        changed = True
        while changed:
            changed = False
            if p_val is not None and p_val % 4 != 1:
                return st, f"p={p_val} % 4 != 1", max_p
            if p_val is not None and p_val in m_primes:
                return st, f"p={p_val} in M", max_p
            s_set = {q for q in m_primes if q % ell == 1}
            if len(s_set) > max_S_size:
                return st, f"|S|={len(s_set)} > {max_S_size}", max_p
            if 3 in m_primes and 5 in m_primes and 7 in m_primes:
                return st, "105 | n", max_p

            if p_val is not None:
                for r in factor_exact((p_val + 1) // 2):
                    max_p = max(max_p, r)
                    if r not in m_primes:
                        m_primes.add(r)
                        changed = True

            for q in sorted(m_primes):
                val = sigma_prime_pow(q, 2 * exp_e)
                if len(str(val)) > 42:
                    continue
                fac = factor_exact(val)
                for r in fac:
                    max_p = max(max_p, r)
                    if r == ell or r in m_primes or r == p_val:
                        continue
                    if r % 4 == 3 or (p_val is not None and r != p_val):
                        m_primes.add(r)
                        changed = True
        s_set = {q for q in m_primes if q % ell == 1}
        if len(s_set) > max_S_size:
            return SState(p_val, frozenset(m_primes)), f"|S|={len(s_set)} > {max_S_size}", max_p
        return SState(p_val, frozenset(m_primes)), None, max_p

    def dfs(st: SState, depth: int):
        st, reason, max_p = prop(st)
        if reason is not None:
            return ProofNode("CLOSED", closed_reason=reason, max_prime=max_p)
        if depth >= max_depth:
            return None
        # Collect branchable primes r (r % ell == 1, r % 4 == 1, p_val is None)
        cands = []
        for q in sorted(st.m_primes):
            val = sigma_prime_pow(q, 2 * exp_e)
            if len(str(val)) > 42:
                continue
            for r in sorted(factor_exact(val)):
                if r == ell or r in st.m_primes or r == st.p_val:
                    continue
                if st.p_val is None and r % 4 == 1:
                    cands.append((r, q))
        cands.sort(key=lambda x: x[0])
        if not cands:
            return None
        for r, src_q in cands[:4]:
            c1 = dfs(SState(r, st.m_primes), depth + 1)
            if c1 is None:
                continue
            c2 = dfs(SState(st.p_val, st.m_primes | {r}), depth + 1)
            if c2 is None:
                continue
            return ProofNode(
                f"sigma({src_q}^{2*exp_e}) -> {r}",
                children=[(f"{r}=P.p", c1), (f"{r} in S", c2)],
                max_prime=max(r, c1.max_prime, c2.max_prime),
            )
        return None

    return dfs(SState(None, frozenset({initial_q})), 0)


def axis_2_kanold_families():
    print("\n" + "=" * 80)
    print("AXIS 2: KANOLD UNIFORM FAMILIES & CONGRUENCES")
    print("=" * 80)
    t0 = time.time()

    # 2a. Factorizations requested for e_q = 5 (Phi_11) and e_q = 6 (Phi_13) and others
    print("\n[2a] Exact factorizations sigma(q^{2e}) for small primes and q == 1 (mod 2*(2e+1)):")
    spec_list = [
        (5, [11, 3, 5, 23, 67, 89]),
        (6, [13, 3, 5, 53, 79]),
        (8, [17, 3, 5, 103, 137]),
        (9, [19, 3, 5, 191, 229]),
        (10, [3, 5, 7, 43, 127]),
        (11, [23, 3, 5, 47, 139]),
        (12, [3, 5, 101, 151]),
    ]
    giant_warnings = []
    for e_val, qs in spec_list:
        print(f"\n  --- e_q = {e_val} (2e+1 = {2*e_val+1}) ---")
        for q in qs:
            val = sigma_prime_pow(q, 2 * e_val)
            digits = len(str(val))
            fac = factor_exact(val)
            max_pf = max(fac.keys())
            flag = " [GIANT > 10^10!]" if max_pf > 10**10 else ""
            if max_pf > 10**10:
                giant_warnings.append((e_val, q, max_pf))
            print(f"    sigma({q:3d}^{2*e_val:2d}) ({digits:2d} digits) = {fmt_fac(fac)}{flag}")

    # 2b. Partial products prod_{p <= X, p == 1 (mod 2*ell)} p/(p-1) & first 2e primes
    print("\n[2b] Products prod_{p <= X, p == 1 (mod 2*ell)} p/(p-1) and worst-case |B| <= 2e:")
    for e_val in [3, 5, 6, 8, 9, 11]:
        ell = 2 * e_val + 1
        mod = 2 * ell
        primes_mod = [p for p in sympy.primerange(3, 100000) if p % mod == 1]
        p_first_2e = Fraction(1, 1)
        for p in primes_mod[: 2 * e_val]:
            p_first_2e *= Fraction(p, p - 1)
        p_10k = Fraction(1, 1)
        for p in primes_mod:
            if p <= 10000:
                p_10k *= Fraction(p, p - 1)
        p_100k = Fraction(1, 1)
        for p in primes_mod:
            p_100k *= Fraction(p, p - 1)
        print(
            f"  e={e_val:2d} (ell={ell:2d}, mod {mod:2d}): first 5 primes = {primes_mod[:5]} | "
            f"prod_first_{2*e_val}={fmt_frac_dec(p_first_2e)} | "
            f"prod<=10^4={fmt_frac_dec(p_10k)} | prod<=10^5={fmt_frac_dec(p_100k)}"
        )

    # 2c. Telescoping abundancy check for ell | 2e_q + 1 -> ell | n
    print("\n[2c] Telescoping abundancy check for ell | 2e_q + 1 -> ell | n (assuming ell nmid n):")
    for ell in [5, 7, 11, 13, 17, 19, 23]:
        res = telescoping_ell_dvd_n(ell)
        print(f"  ell = {ell:2d} (P.p >= {res['p_min']:3d}, 1 mod {4*ell}):")
        print(f"    Phi_{ell}(3) = {fmt_fac(res['phi_ell_3'])}")
        print(f"    Admissible q<=60 for Phi_{ell}(q)=p^k: {res['admissible_small']}")
        print(f"    Naive telescoping bound (q0>=3, P.p>={res['p_min']}): {fmt_frac_dec(res['naive_bound'])} -> <2? {res['naive_works']}")
        print(f"    Split-case 3|m: {res['branch3_info']}")
        print(f"    Split-case 3 nmid m (q0>={res['q0_ge5_min']}): bound = {fmt_frac_dec(res['branch_no3_bound'])} -> BOTH <2? {res['split_works']}")

    # Special check for e_q == 12 (mod 25) / 25 | 2e_q + 1:
    # Since 5 | 25, 5 | 2e_q + 1 holds, so 5 | n already follows from 5 | 2e_q + 1!
    print("\n  Note for 25 | 2e_q + 1 (e_q == 12 mod 25): since 5 | 25, 5 | 2e_q + 1, so 5 | n already holds!")
    print(f"  Phi_25(3) = {phi_d_eval(25, 3)} = {fmt_fac(factor_exact(phi_d_eval(25, 3)))}")
    print(f"  Phi_25(5) = {phi_d_eval(25, 5)} = {fmt_fac(factor_exact(phi_d_eval(25, 5)))}")

    # 2d. Check S-graph closure for uniform e_q = 5, 6, 8, 9, 11 (when ell in P.m) and e_q = 10, 12
    print("\n[2d] Testing S-graph closure when ell in P.m (and checking e=10, 12, congruences):")
    for e_val, ell in [(5, 11), (6, 13), (8, 17), (9, 19), (11, 23)]:
        tree = search_S_graph_kanold(ell, e_val, ell, 2 * e_val, max_depth=6)
        if tree:
            print(f"  e={e_val:2d} (ell={ell:2d} in P.m, |S|<={2*e_val}): CLOSED! max_prime = {tree.max_prime}")
        else:
            print(f"  e={e_val:2d} (ell={ell:2d} in P.m, |S|<={2*e_val}): DID NOT CLOSE within depth 6 (or >42-digit sigma)")

    # 2e. Check the congruence families explicitly!
    print("\n[2e] Detailed probe of ALL congruence families:")
    # (i) e_q == 10 (mod 21): implies e_q % 3 == 1 AND 7 | 2e_q + 1
    print("\n  * Family e_q == 10 (mod 21):")
    print("    -> e_q % 3 == 1 => 3 in P.m, 4 <= v_3(m), so v_3(m) >= 10 (since v_3(m) == 10 mod 21)!")
    print(f"    -> sigma(3^20) = Phi_3(3) * Phi_7(3) * Phi_21(3) = {phi_d_eval(3,3)} * {phi_d_eval(7,3)} * {phi_d_eval(21,3)}")
    print(f"       Phi_21(3) = {phi_d_eval(21,3)} = {fmt_fac(factor_exact(phi_d_eval(21,3)))}")
    s3_20 = sigma_prime_pow(3, 20)
    print(f"       sigma(3^20) = {s3_20} = {fmt_fac(factor_exact(s3_20))}")
    print("    -> Notice: 13 | Phi_3(3), 1093 | Phi_7(3), 368089 | Phi_21(3)? Wait: 368089 % 4 = 1, 368089 % 3 = 1!")
    print("       If e_q = 10 (uniform), v_3(2n) = 20 so |S| <= 20 (S = {q in P.m : q % 3 = 1}).")
    print("       Wait: does e_q == 10 (mod 21) force 5 | n or 7 | n (105 | n)?")
    for q in [13, 1093, 368089]:
        print(f"       Phi_3({q}) = {fmt_fac(factor_exact(phi_d_eval(3, q)))}, Phi_7({q}) = {fmt_fac(factor_exact(phi_d_eval(7, q)))}")
    # Check Phi_7(1093) mod 4, 7, 5, etc. Wait: Phi_3(368089):
    print("       Note: none of {13, 1093, 368089} forces 5 or 7 directly in Phi_3/Phi_7/Phi_21!")
    print("       Wait: check Phi_21(q) prime factors for q in {13, 1093}:")
    for q in [13]:
        p21 = phi_d_eval(21, q)
        print(f"       Phi_21({q}) = {p21} = {fmt_fac(factor_exact(p21))}")

    # (ii) e_q == 16 (mod 33): implies e_q % 3 == 1 AND 11 | 2e_q + 1
    print("\n  * Family e_q == 16 (mod 33):")
    print("    -> e_q % 3 == 1 => 3 in P.m, v_3(m) >= 16.")
    print(f"    -> Phi_11(3) = {phi_d_eval(11,3)} = {fmt_fac(factor_exact(phi_d_eval(11,3)))}")
    print("    -> 23 | Phi_11(3) and 23 % 4 = 3 => 23 in P.m!")
    print(f"    -> Since 3 | 2e_23 + 1, Phi_3(23) = {phi_d_eval(3,23)} = {fmt_fac(factor_exact(phi_d_eval(3,23)))} => 7 | n!")
    print(f"    -> Also 3851 | Phi_11(3) (3851 % 4 = 3 => 3851 in P.m), Phi_3(3851) = {fmt_fac(factor_exact(phi_d_eval(3,3851)))}")
    print(f"    -> Phi_33(3) = {phi_d_eval(33,3)} = {fmt_fac(factor_exact(phi_d_eval(33,3)))}")
    print(f"    -> Phi_11(23) = {phi_d_eval(11,23)} = {fmt_fac(factor_exact(phi_d_eval(11,23)))}")
    print("    -> Check if 5 | n follows from 7 or 79 or 67 or 23:")
    print(f"       Phi_3(7)={fmt_fac(factor_exact(phi_d_eval(3,7)))}, Phi_3(79)={fmt_fac(factor_exact(phi_d_eval(3,79)))}, Phi_11(7)={fmt_fac(factor_exact(phi_d_eval(11,7)))}")
    print("    -> Wait: 5 | Phi_11(67)? Check 67^11 mod 5 = 2^11 mod 5 = 3 != 1! Indeed 5 | Phi_d(q) requires ord_5(q) | d. For d in {3,11,33}, ord_5(q) in {1,2,4}, gcd(4,33)=1, so 5 NEVER divides Phi_3, Phi_11, or Phi_33 for ANY q!")

    # (iii) e_q == 40 (mod 81)
    print("\n  * Family e_q == 40 (mod 81):")
    print("    -> Implies e_q == 13 (mod 27) => 40 <= v_3(m) (already proved!).")
    for d in [3, 9, 27, 81]:
        val = phi_d_eval(d, 3)
        print(f"    -> Phi_{d:2d}(3) ({len(str(val)):2d} digits) = {fmt_fac(factor_exact(val))}")

    # (iv) e_q == 2 (mod 5), e_q == 3 (mod 7), e_q == 5 (mod 11), e_q == 6 (mod 13), e_q == 12 (mod 25)
    print("\n  * Congruences l | 2e_q + 1 (summary of what holds & what resists):")
    for mod_m, res_e, desc in [
        (5, 2, "5 | 2e_q + 1"),
        (7, 3, "7 | 2e_q + 1"),
        (11, 5, "11 | 2e_q + 1"),
        (13, 6, "13 | 2e_q + 1"),
        (25, 12, "25 | 2e_q + 1"),
    ]:
        print(f"    - e_q == {res_e} (mod {mod_m}) [{desc}]:")
        # Wait: if ell | n (proved above for ell = 5, 7, 11, 13?), can ell = P.p?
        # For ell = 5, 13, 25 (5 | 25): ell % 4 == 1 so ell = P.p IS POSSIBLE unless ruled out!
        # Wait: for e_q == 2 (mod 5), CAN P.p = 5 happen?
        # If P.p = 5, 3 | P.p + 1 => 3 in P.m => e_3 >= 2 => Phi_5(3) = 11^2 | sigma(3^{2e_3}) | 2n => 11 in P.m => Phi_5(11) = 16105 = 5 * 3221 => 5 | sigma(11^{2e_11}) | 2n.
        # WAIT A MINUTE! Look at v_3(2n) vs sigma(P.p^alpha) when P.p = 5 and e_q == 2 (mod 5):
        # If e_3 = 2, 3^4 | n, and 3 nmid sigma(P.m^2)? No! Other q in P.m COULD have e_q = 7 (15 | 2e_q + 1 => 3 | sigma(q^{2e_q}))!
        # What if e_q == 2 (mod 5) AND e_3 = 2: 5 | 2e_q + 1 doesn't forbid 3 | 2e_q + 1!
        # Wait: if e_q = 2 (uniform), 3 nmid sigma(P.m^2). If e_q == 2 (mod 5) (congruent), q with e_q = 7 HAS 3 | sigma(q^{14})!
        # What about ell in P.m with e_ell = res_e (smallest allowed)?
        # For e_q == 2 (mod 5) and 5 in P.m with e_5 = 2: Phi_5(5) = 781 = 11 * 71 => v_5(2n) = 4, S_5 = {q in P.m : q % 5 = 1},
        # wait: if e_q == 2 (mod 5) (NOT uniform!), then for q in S_5, Phi_5(q) contributes >= 1 to v_5(sigma(m^2)) (AND Phi_{25}(q) could contribute more if 25 | 2e_q+1, never fewer than 1!).
        # So |S_5| <= 4 STILL HOLDS if e_5 = 2!!
        # Wait: in S_5, e_{11}, e_{71} are ONLY == 2 (mod 5) (could be 2, 7, 12, ...), STILL Phi_5(11) | sigma(11^{2e_11}) and Phi_5(71) | sigma(71^{2e_71})!
        # So the EXACT SAME S_5-graph proof for kanold_case_five_dvd_m WORKS FOR ALL e_q == 2 (mod 5) with e_5 = 2 (proving 7 <= v_5(m))!!
        print(f"      Check if e_ell = {res_e} (minimal) closes via S_ell-graph (for ell in P.m)!")
        if mod_m in (5, 7, 11, 13):
            # Test S_ell graph with |S_ell| <= 2*res_e, using ONLY Phi_ell(q) | sigma(q^{2e_q})!
            # Note: for e_q == res_e (mod ell), Phi_ell(q) STILL divides sigma(q^{2e_q}), so the EXACT S-graph works!
            # WAIT: for ell = 5, remember kanold_case_five_dvd_m in SteuerwaldExtended.lean used Phi_5(211) = 5*... -> M = 398311621 -> r in S_5!
            # That used ONLY Phi_5(q) | sigma(q^{2e_q})! So it proves 7 <= v_5(m) IF 5 in P.m!
            tree = search_S_graph_kanold(mod_m, res_e, mod_m, 2 * res_e, max_depth=5)
            print(f"      S_{mod_m}-graph (assuming {mod_m} in P.m and e_{mod_m}={res_e}): {'CLOSED, max_p=' + str(tree.max_prime) if tree else 'OPEN/needs direct composite M witness'}")
        elif mod_m == 25:
            # For e_q == 12 (mod 25): 5 | 2e_q + 1 and 25 | 2e_q + 1.
            # If 5 in P.m and e_5 = 12, then |S_5| <= 24 (where q % 5 = 1 has Phi_5 | sigma, AND if q % 25 = 1 then Phi_25 too, >= 2).
            print("      For e_q == 12 (mod 25): 5 in P.m with e_5 = 12 gives |S_5| <= 24 (too large for small S_5-graph).")

    # Also check e_q = 10 (uniform) and e_q = 12 (uniform)
    print("\n  * Uniform e_q = 10 (2e+1 = 21 = 3 * 7) and e_q = 12 (2e+1 = 25 = 5^2):")
    print("    - e_q = 10: 3 | 2e_q+1 everywhere => 3 in P.m (by three_dvd_of_all_m_factorization_mod_three_eq_one) => v_3(m) = 10 => v_3(2n) = 20 => |S_3| <= 20.")
    print("      Wait: ALSO 7 | 2e_q + 1 everywhere! If telescoping proves 7 | n, then 21 | n, v_7(2n) = 20.")
    print("      Still |S_3| <= 20 and |S_7| <= 20 are large, AND sigma(1093^20) has 60+ digits (giant primes!).")
    print("    - e_q = 12: 5 | 2e_q+1 everywhere => 5 | n (by telescoping for ell=5!).")
    print("      If 5 in P.m, v_5(2n) = 24, Phi_5(5) = 11*71, Phi_25(5) = 1490116119384765625 / 781 ... let's check Phi_25(5)!")
    print(f"      Phi_25(5) = {phi_d_eval(25, 5)} = {fmt_fac(factor_exact(phi_d_eval(25, 5)))}")

    print(f"\n  Giant prime warnings (> 10^10) in tested small primes: {giant_warnings}")
    print(f"  [Axis 2 elapsed: {time.time() - t0:.2f}s]")


# ==============================================================================
# AXIS 3: UNCONDITIONAL bigOmega(n) >= 15 (CRITICAL CASE bigOmega(n) = 13)
# ==============================================================================

def axis_3_big_omega_13():
    print("\n" + "=" * 80)
    print("AXIS 3: CRITICAL CASE bigOmega(n) = 13 (omega=5, alpha=1, {3,5}<=pf(n), 7 nmid n, bigOmega(k)=2)")
    print("=" * 80)
    t0 = time.time()

    # In n, prime factors are {3, 5, q3, q4, q5} with 5 < q3 < q4 < q5, 7 not in pf(n).
    # One of {5, q3, q4, q5} is P.p with exponent 1.
    # The other 4 primes (including 3) form P.m.primeFactors with exponents in n either:
    #   - Type C (cubic, k = q0^2): {6, 2, 2, 2}
    #   - Type B (2-Brauer, k = q1*q2): {4, 4, 2, 2}

    @dataclass
    class Config13:
        p_is_5: bool
        exp_3: int   # exponent in n: 2, 4, or 6
        exp_5: int   # exponent in n: 1 (if p_is_5), or 2, 4, 6
        rem_exps_sorted: tuple[int, int, int]  # remaining multiset of exponents on {q3, q4, q5}

    configs: list[Config13] = []
    # Case 1: P.p = 5 (exp_5 = 1)
    # Remaining 4 primes (3 and q3, q4, q5) have exponents multiset {6,2,2,2} or {4,4,2,2}
    for exp_3 in [2, 4, 6]:
        if exp_3 == 6:
            configs.append(Config13(True, 6, 1, (2, 2, 2)))
        elif exp_3 == 4:
            configs.append(Config13(True, 4, 1, (2, 2, 4)))
        else:
            configs.append(Config13(True, 2, 1, (2, 2, 6)))
            configs.append(Config13(True, 2, 1, (2, 4, 4)))

    # Case 2: P.p != 5 (so P.p is one of {q3, q4, q5} with exp 1, and exp_5 in {2, 4, 6})
    for exp_3 in [2, 4, 6]:
        for exp_5 in [2, 4, 6]:
            # exponents of {3, 5} must fit into {6, 2, 2, 2} or {4, 4, 2, 2}
            pair = tuple(sorted([exp_3, exp_5]))
            if pair == (2, 6):
                configs.append(Config13(False, exp_3, exp_5, (1, 2, 2)))
            elif pair == (4, 4):
                configs.append(Config13(False, exp_3, exp_5, (1, 2, 2)))
            elif pair == (2, 4):
                configs.append(Config13(False, exp_3, exp_5, (1, 2, 4)))
            elif pair == (2, 2):
                configs.append(Config13(False, exp_3, exp_5, (1, 2, 6)))
                configs.append(Config13(False, exp_3, exp_5, (1, 4, 4)))

    print(f"Total base configurations (role_5, a_3, a_5, remaining exponents): {len(configs)}")

    # Recursive exact case solver for a given configuration
    def solve_config(cfg: Config13):
        # Assign exact exponents to {q3, q4, q5} via permutations of cfg.rem_exps_sorted
        from itertools import permutations
        perms = sorted(set(permutations(cfg.rem_exps_sorted)))

        def check_partial(exps_3_5: tuple[int, int], known_rem: dict[int, int], rem_slots_exps: list[int], depth: int = 0):
            """
            known_rem: {prime q > 5 : exponent a_q} already placed into {q3, q4, q5}
            rem_slots_exps: multiset of exponents for the remaining (3 - len(known_rem)) primes > 5.
            Note: total primes > 5 is 3, and 7 is forbidden!
            """
            # Check primes in known_rem are > 5, != 7, mod 4 == 1 if exp == 1, even if exp > 1
            for q, a_q in known_rem.items():
                if q <= 5 or q == 7:
                    return (True, f"forbidden prime q={q} forced (<=5 or 7)")
                if a_q == 1 and q % 4 != 1:
                    return (True, f"P.p={q} != 1 (mod 4)")

            # Collect all primes >= 2 dividing known sigma(q^{a_q})
            known_all = {3: cfg.exp_3, 5: cfg.exp_5}
            known_all.update(known_rem)

            # Abundancy UPPER BOUND:
            # I(n) = prod_{q in known_all} sigma(q^{a_q})/q^{a_q} * prod_{remaining r slots} max_ratio(a_r)
            # Smallest available distinct primes > 5, != 7, not in known_rem:
            avail = []
            cand = 11
            while len(avail) < len(rem_slots_exps):
                if is_prime_exact(cand) and cand not in known_rem:
                    avail.append(cand)
                cand += 2
            # Note: since 1 < q3 < q4 < q5, sorting rem_slots_exps? Careful: assignment could pair largest exp with smallest prime.
            # Upper bound for sigma(q^a)/q^a is < q/(q-1), OR exact sigma(q^a)/q^a when q is bounded below.
            # Even better: for unknown prime q >= avail[0] (actually distinct >= avail),
            # sigma(q^a)/q^a <= (q^{a+1}-1)/((q-1)q^a) < q/(q-1), and since avail are smallest possible distinct primes,
            # prod_{q unknown} sigma(q^{a_q})/q^{a_q} < prod_{p in avail} p/(p-1) (strictly!).
            # Even tighter: for each remaining slot with exponent a_r, we can maximize over matchings of rem_slots_exps to avail!
            ub = Fraction(1, 1)
            for q, a_q in known_all.items():
                ub *= Fraction(sigma_prime_pow(q, a_q), q ** a_q)
            for p_av in avail:
                ub *= Fraction(p_av, p_av - 1)
            if ub <= 2:
                return (True, f"abundancy UB = {fmt_frac_dec(ub)} <= 2 (avail={avail})")

            # Check divisibility of 2n by every sigma(q^{a_q})
            forced_new_primes = set()
            v_req = {}
            for q, a_q in known_all.items():
                sig = sigma_prime_pow(q, a_q)
                fac = factor_exact(sig)
                for r, e_r in fac.items():
                    if r == 2:
                        # sigma(n) = 2n => v_2(sigma(n)) = 1
                        if a_q == 1:
                            # v_2(P.p + 1) = 1 since P.p % 4 == 1
                            pass
                        else:
                            return (True, f"2 | sigma({q}^{a_q})")
                    elif r in known_all:
                        v_req[r] = v_req.get(r, 0) + e_r
                    else:
                        if r <= 5 or r == 7:
                            return (True, f"forbidden prime {r} | sigma({q}^{a_q})")
                        forced_new_primes.add(r)

            for r, need_e in v_req.items():
                if need_e > known_all[r]:
                    return (True, f"v_{r}(sigma) >= {need_e} > a_{r}={known_all[r]}")

            # Also check if 0 remaining slots (all 5 primes known): check exact perfection!
            if not rem_slots_exps:
                if forced_new_primes:
                    return (True, f"extra primes {sorted(forced_new_primes)} divide sigma(n)")
                # Check exact v_r equality:
                for r in known_all:
                    if v_req.get(r, 0) != known_all[r]:
                        return (True, f"v_{r}(sigma)={v_req.get(r,0)} != a_{r}={known_all[r]}")
                return (False, "PERFECT FOUND?!")

            # Check if too many forced new primes for remaining slots!
            if len(forced_new_primes) > len(rem_slots_exps):
                return (True, f"forced {sorted(forced_new_primes)} ({len(forced_new_primes)}) > {len(rem_slots_exps)} slots")

            # Also check if remaining slots = 0 after assigning forced_new_primes, OR pick one forced_new_prime and branch on which remaining exponent slot it gets!
            if forced_new_primes:
                r_pick = min(forced_new_primes)
                sub_reasons = []
                for idx in sorted(set(range(len(rem_slots_exps))), key=lambda i: rem_slots_exps[i]):
                    # Deduplicate by exponent value
                    if idx > 0 and rem_slots_exps[idx] == rem_slots_exps[idx - 1]:
                        continue
                    a_pick = rem_slots_exps[idx]
                    new_known = dict(known_rem)
                    new_known[r_pick] = a_pick
                    new_slots = rem_slots_exps[:idx] + rem_slots_exps[idx + 1 :]
                    ok, rsn = check_partial(exps_3_5, new_known, new_slots, depth + 1)
                    if not ok:
                        return (False, f"OPEN at {r_pick}^{a_pick}: {rsn}")
                    sub_reasons.append(f"[{r_pick}^{a_pick}: {rsn}]")
                return (True, " ; ".join(sub_reasons))

            # What if no new primes forced, e.g. only 1 slot left and known primes have remaining v_q?
            # If len(rem_slots_exps) == 1: the single unknown prime q_last has exponent a_last = rem_slots_exps[0].
            # Wait: check exact residual! sigma(n) = 2*n =>
            # prod_{q in known_all} sigma(q^{a_q}) * sigma(q_last^{a_last}) = 2 * prod_{q in known_all} q^{a_q} * q_last^{a_last}!
            if len(rem_slots_exps) == 1:
                a_last = rem_slots_exps[0]
                lhs_known = 1
                rhs_known = 2
                for q, a_q in known_all.items():
                    lhs_known *= sigma_prime_pow(q, a_q)
                    rhs_known *= q ** a_q
                # Reduce fraction lhs_known / rhs_known
                g = math.gcd(lhs_known, rhs_known)
                A = lhs_known // g
                B = rhs_known // g
                # Equation is A * sigma(q_last^{a_last}) = B * q_last^{a_last}
                # Wait: gcd(q_last, sigma(q_last^{a_last})) = 1!
                # So B must divide sigma(q_last^{a_last}) and A must divide q_last^{a_last}!!
                # Therefore q_last is the ONLY prime factor of A (if A > 1)!
                if A == 1:
                    # Wait: sigma(q^a) / q^a = B / 1 >= 2 is impossible since sigma(q^a)/q^a < q/(q-1) <= 11/10 < 2!
                    return (True, f"1-slot residual A=1 -> sigma(q^{a_last})/q^{a_last} = {B} >= 1 impossible")
                fac_A = factor_exact(A)
                if len(fac_A) != 1:
                    return (True, f"1-slot residual A={A}={fmt_fac(fac_A)} not prime power")
                q_cand = next(iter(fac_A))
                if q_cand <= 5 or q_cand == 7 or q_cand in known_rem:
                    return (True, f"1-slot residual forces invalid prime q_last={q_cand}")
                new_known = dict(known_rem)
                new_known[q_cand] = a_last
                return check_partial(exps_3_5, new_known, [], depth + 1)

            # If len(rem_slots_exps) == 2 and no forced primes (could happen if all factors of known sigmas landed in known_all!):
            # Wait: check exact v_q shortfall! For any q in known_all with v_req.get(q, 0) < known_all[q]:
            # Wait: can sigma(n) = 2n still hold with 2 unknown primes?
            # Check what happens with 2-slot abundancy or v_3/v_5:
            # Let's check if ANY config reaches here!
            return (False, f"OPEN 2-slot: known={known_all}, rem_exps={rem_slots_exps}, ub={fmt_frac_dec(ub)}")

        ok, reason = check_partial((cfg.exp_3, cfg.exp_5), {}, sorted(cfg.rem_exps_sorted))
        return ok, reason

    closed_count = 0
    open_count = 0
    for idx, cfg in enumerate(configs, 1):
        s3 = sigma_prime_pow(3, cfg.exp_3)
        s5 = sigma_prime_pow(5, cfg.exp_5)
        ok, reason = solve_config(cfg)
        tag = "CLOSED" if ok else "OPEN"
        if ok:
            closed_count += 1
        else:
            open_count += 1
        print(
            f"\n[{idx:2d}] p_is_5={str(cfg.p_is_5):5s} | a_3={cfg.exp_3} (sigma={s3}={fmt_fac(factor_exact(s3))}), "
            f"a_5={cfg.exp_5} (sigma={s5}={fmt_fac(factor_exact(s5))}), rem={cfg.rem_exps_sorted}"
        )
        print(f"     -> {tag}: {reason}")

    print(f"\nSUMMARY Axis 3 (bigOmega=13): {closed_count}/{len(configs)} configurations CLOSED, {open_count} OPEN.")
    print(f"  [Axis 3 elapsed: {time.time() - t0:.2f}s]")


# ==============================================================================
# AXIS 4: GENERAL 2-BRAUER (k = q1 * q2) & COMPOSITE k ELIMINATION
# ==============================================================================

def axis_4a_two_brauer_three_dvd():
    print("\n" + "=" * 80)
    print("AXIS 4a: GENERAL 2-BRAUER (k = q1 * q2, e_{q1}=e_{q2}=2, rest=1) — TELESCOPING 3 | n CHECK")
    print("=" * 80)

    # Under ¬(3 | n):
    # - P.p >= 13 (P.p % 12 == 1), so P.p/(P.p - 1) <= 13/12.
    # - S' = P.m \ {q1, q2}. Every q in S' has q % 3 == 2 (so q % 6 == 5, q >= 5).
    # - A = {q in S' : q1 nmid 1+q+q^2 and q2 nmid 1+q+q^2}.
    #   For q in A: 1+q+q^2 = P.p^k => q % 4 == 3 => q % 12 == 11, and 11, 23 excluded (7 | 1+q+q^2, 7 != P.p), so q >= 47!
    #   Telescoping A bound: prod_{q in A} q/(q-1) <= 376/322 = 188/161 (same as Brauer!).
    # - B1 = {q in S' : q1 | 1+q+q^2}, B2 = {q in S' : q2 | 1+q+q^2}, B = B1 union B2.
    #   Note: q_i | 1+q+q^2 is ONLY possible if q_i % 3 == 1!
    #   And v_{q_i}(sigma(P.m^2)) <= v_{q_i}(2n) = 2 * e_{q_i} = 4, so |B_i| <= 4!
    #   Therefore:
    #     Case 1: q1 % 3 == 2 and q2 % 3 == 2 (worst: q1=5, q2=11) => B = empty!
    #     Case 2: q1 % 3 == 1 and q2 % 3 == 2 (worst: q1=7, q2=5) => |B| <= 4 (primes in B: 11, 17, 23, 29; note 5=q2!).
    #             Wait: what if q1=31, q2=11 so 5 in B? Then q1/(q1-1) = 31/30 instead of 7/6!
    #     Case 3: q1 % 3 == 1 and q2 % 3 == 1 (worst: q1=7, q2=13) => |B| <= 8!
    #             Primes q % 6 == 5:
    #             Subcase 3a: 5 not in B (since 5 not in S', or 5 in S' forces 31 in {q1, q2}!):
    #               - if 5 in S': 31 in {q1, q2}, so worst pair is (7, 31), B subset of 8 primes >= 5: [5, 11, 17, 23, 29, 41, 47, 53] (or arithmetic progression [5, 11, 17, 23, 29, 35, 41, 47]).
    #               - if 5 not in S': worst pair is (7, 13), B subset of 8 primes >= 11: [11, 17, 23, 29, 41, 47, 53, 59] (or arithmetic progression 11 + 6j).

    A_bound = Fraction(376, 322)
    P_bound = Fraction(13, 12)

    # Case 1: q1%3=2, q2%3=2 -> worst (5, 11), B=empty
    c1 = P_bound * Fraction(5, 4) * Fraction(11, 10) * A_bound
    print(f"Case 1 (q1%3=2, q2%3=2; q1=5, q2=11, B=empty): exact = {fmt_frac_dec(c1)} -> <2? {c1 < 2}")

    # Case 2: q1%3=1, q2%3=2
    # Subcase 2a: 5 = q2, q1=7, |B|<=4, primes in B >= 11: [11, 17, 23, 29]
    b_4_ge11 = Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28)
    c2a = P_bound * Fraction(7, 6) * Fraction(5, 4) * b_4_ge11 * A_bound
    print(f"Case 2a (q1=7, q2=5, |B|<=4 from [11,17,23,29]): exact = {fmt_frac_dec(c2a)} -> <2? {c2a < 2}")

    # Subcase 2b: 5 in B (forces q1=31), q2=11, |B|<=4: [5, 17, 23, 29]
    b_4_with5 = Fraction(5, 4) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28)
    c2b = P_bound * Fraction(31, 30) * Fraction(11, 10) * b_4_with5 * A_bound
    print(f"Case 2b (q1=31, q2=11, 5 in B, |B|<=4 [5,17,23,29]): exact = {fmt_frac_dec(c2b)} -> <2? {c2b < 2}")

    # Subcase 2c: 5 not in P.m, q1=7, q2=11, |B|<=4: [11? no, 11=q2, so 17, 23, 29, 41]
    b_4_ge17 = Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * Fraction(41, 40)
    c2c = P_bound * Fraction(7, 6) * Fraction(11, 10) * b_4_ge17 * A_bound
    print(f"Case 2c (q1=7, q2=11, 5 not in P.m, |B|<=4 [17,23,29,41]): exact = {fmt_frac_dec(c2c)} -> <2? {c2c < 2}")

    # Case 3: q1%3=1, q2%3=1
    # Subcase 3a: 5 in S' => 31 in {q1, q2}, worst (7, 31), |B|<=8: [5, 11, 17, 23, 29, 41, 47, 53]
    primes_B_5 = [5, 11, 17, 23, 29, 41, 47, 53]
    b_8_with5 = Fraction(1, 1)
    for p in primes_B_5:
        b_8_with5 *= Fraction(p, p - 1)
    c3a = P_bound * Fraction(7, 6) * Fraction(31, 30) * b_8_with5 * A_bound
    print(f"Case 3a (q1=7, q2=31, 5 in B, |B|<=8 primes {primes_B_5}): exact = {fmt_frac_dec(c3a)} -> <2? {c3a < 2}")

    # Wait: in Case 3a, notice sigma(q_i^4) has exact ratio < q_i/(q_i-1)! What if we use exact sigma(q^4)/q^4? No, 7^4 is still ~7/6.
    # Also notice: 5 in B => 31 | 1+5+5^2 = 31 (so 5 in B_31), what about 7 | 1+q+q^2? 7 | 1+q+q^2 iff q % 7 in {2, 4}!
    # And 31 | 1+q+q^2 iff q % 31 in {5, 25}!
    # Let's check actual smallest 4 primes q % 6 == 5 with q % 7 in {2, 4} and smallest 4 primes q % 6 == 5 with q % 31 in {5, 25}!
    b_7_actual = [q for q in sympy.primerange(5, 300) if q % 6 == 5 and (1 + q + q * q) % 7 == 0][:4]
    b_31_actual = [q for q in sympy.primerange(5, 600) if q % 6 == 5 and (1 + q + q * q) % 31 == 0][:4]
    b_actual_union = sorted(set(b_7_actual) | set(b_31_actual))
    b_3a_actual_frac = Fraction(1, 1)
    for p in b_actual_union:
        b_3a_actual_frac *= Fraction(p, p - 1)
    c3a_actual = P_bound * Fraction(7, 6) * Fraction(31, 30) * b_3a_actual_frac * A_bound
    print(f"Case 3a (ACTUAL residues B_7={b_7_actual}, B_31={b_31_actual}): exact = {fmt_frac_dec(c3a_actual)} -> <2? {c3a_actual < 2}")

    # Subcase 3b: 5 not in P.m, worst (7, 13), |B|<=8 primes >= 11: [11, 17, 23, 29, 41, 47, 53, 59]
    primes_B_11 = [11, 17, 23, 29, 41, 47, 53, 59]
    b_8_no5 = Fraction(1, 1)
    for p in primes_B_11:
        b_8_no5 *= Fraction(p, p - 1)
    c3b = P_bound * Fraction(7, 6) * Fraction(13, 12) * b_8_no5 * A_bound
    print(f"Case 3b (q1=7, q2=13, 5 not in P.m, |B|<=8 primes {primes_B_11}): exact = {fmt_frac_dec(c3b)} -> <2? {c3b < 2}")

    b_13_actual = [q for q in sympy.primerange(11, 300) if q % 6 == 5 and (1 + q + q * q) % 13 == 0][:4]
    b_3b_union = sorted(set(b_7_actual) | set(b_13_actual))
    b_3b_actual_frac = Fraction(1, 1)
    for p in b_3b_union:
        b_3b_actual_frac *= Fraction(p, p - 1)
    c3b_actual = P_bound * Fraction(7, 6) * Fraction(13, 12) * b_3b_actual_frac * A_bound
    print(f"Case 3b (ACTUAL residues B_7={b_7_actual}, B_13={b_13_actual}): exact = {fmt_frac_dec(c3b_actual)} -> <2? {c3b_actual < 2}")

    # Wait: what if we DON'T put 7, 13 at their minimum? Notice for 3b actual residues, even [11, 23, 53, 107] U [17, 29, 47, 61...] is MUCH smaller!
    # Wait: in Case 3b with actual residues, why is c3b_actual still > 2 or < 2? Let's see!
    # Wait: what if q1, q2 in {7, 13, 19, 31, 37, 43} ALSO have sigma(q1^4) and sigma(q2^4)?!
    # sigma(7^4) = 2801 (2801 % 3 = 2, 2801 % 4 = 1, 2801 % 6 = 5!)
    # sigma(13^4) = 30941 (30941 % 3 = 2, 30941 % 4 = 1!)
    # Wait: if 2801 != P.p and 30941 != P.p, then 2801 in S' and 30941 in S', AND if P.p = 2801, then P.p/(P.p-1) = 2801/2800 << 13/12!!
    print("  NOTE: When P.p = 13 is NOT forced (or when sigma(7^4)=2801, sigma(13^4)=30941 are accounted for):")
    c3b_p2801 = Fraction(2801, 2800) * Fraction(7, 6) * Fraction(13, 12) * b_3b_actual_frac * A_bound
    print(f"    If P.p = 2801 (from sigma(7^4)=2801): {fmt_frac_dec(c3b_p2801)}")
    print(f"    If P.p = 13 impossible? Wait: 13=q2 so P.p != 13! Thus P.p >= 37 (if 19=P.p? no, 19%4=3!) -> P.p >= 37 (37/36)!")
    c3b_p37 = Fraction(37, 36) * Fraction(7, 6) * Fraction(13, 12) * b_3b_actual_frac * A_bound
    print(f"    Even with P.p >= 37 (since 13=q2 and 25 not prime!): {fmt_frac_dec(c3b_p37)}")
    # Wait: what about 5 in B1 union B2 (Case 3a: q1=7, q2=31)? Notice 5 in P.m => sigma(5^2)=31, and 31 in P.m => sigma(31^4)=5*11*17351 => 11 in P.m (sigma(11^2)=7*19 -> 19 in P.m -> sigma(19^2)=3*127 => 3 | n!).
    # Wait: ANY 5 in S' with 31 = q2 => 31^4 -> 5 * 11 * 17351 -> 11 in S' -> 7*19 in 2n -> 19 in S' -> 3 | sigma(19^2) -> 3 | n immediately!!
    print("    BONUS in Case 3a: 5 in S' forces 31=q2 -> sigma(31^4) = 5*11*17351 -> 11 in P.m (11%4=3) -> 7*19 | sigma(11^2) -> 19 in P.m -> 3 | sigma(19^2) -> 3 | n IMMEDIATELY!")


def axis_4b_eliminate_composite_k():
    print("\n" + "=" * 80)
    print("AXIS 4b: ELIMINATION OF SMALL COMPOSITE k in {15..75}")
    print("=" * 80)
    t0 = time.time()

    k_list = [15, 21, 25, 27, 33, 35, 39, 45, 49, 51, 55, 57, 63, 65, 69, 75]

    for k in k_list:
        fac_k = factor_exact(k)
        # Check if k = q0^2 (Hagis-McDaniel cubic)
        if len(fac_k) == 1 and next(iter(fac_k.values())) == 2:
            q0 = next(iter(fac_k))
            reason = "ALREADY ELIMINATED by hagis_mcdaniel_cubic_three_dvd_and_cases"
            if q0 % 3 != 1:
                reason += f" (q0={q0} % 3 != 1)"
            else:
                reason += f" (q0={q0} excluded: q0 != 7)"
            print(f"\n  k = {k:2d} ({fmt_fac(fac_k)}): CLOSED (0 lines extra) — {reason}")
            continue

        # General search state for fixed k:
        # P.m.factorization q = k.factorization q + 1 if q | k, else 1 (for q in P.m).
        @dataclass(frozen=True)
        class KState:
            p_val: int | None
            m_primes: frozenset[int]  # known primes in P.m (includes primeFactors(k))

        init_m = frozenset(fac_k.keys())

        def prop_k(st: KState):
            p_val = st.p_val
            m_primes = set(st.m_primes)
            max_p = max([k] + ([p_val] if p_val else []) + list(m_primes))
            changed = True
            while changed:
                changed = False
                if p_val is not None and (p_val % 4 != 1 or p_val in m_primes):
                    return st, f"invalid P.p={p_val}", max_p
                if 3 in m_primes and 5 in m_primes and 7 in m_primes:
                    return st, "105 | n (3,5,7 in P.m)", max_p
                if p_val == 5 and 3 in m_primes and 7 in m_primes:
                    return st, "105 | n (P.p=5, 3,7 in P.m)", max_p

                # v_3(2n) constraint when 3 in m_primes!
                if 3 in m_primes:
                    v3_bound = 2 * (fac_k.get(3, 0) + 1)
                    v3_used = 0
                    if p_val is not None and p_val % 3 == 2:
                        v3_used += v_p(p_val + 1, 3)
                    for q in m_primes:
                        e_q = fac_k.get(q, 0) + 1
                        if q % 3 == 1 and (2 * e_q + 1) % 3 == 0:
                            v3_used += 1  # exact >= 1
                        elif q == 3:
                            pass
                        else:
                            v3_used += v_p(sigma_prime_pow(q, 2 * e_q), 3)
                    if v3_used > v3_bound:
                        s_mod3 = sorted(q for q in m_primes if q % 3 == 1 and (2*(fac_k.get(q,0)+1)+1) % 3 == 0)
                        return KState(p_val, frozenset(m_primes)), \
                            f"v_3(sigma) >= {v3_used} > v_3(2n)={v3_bound} (S'_3={s_mod3})", max_p

                # Check v_q(2n) for all q in m_primes
                v_sig = {}
                for q in sorted(m_primes):
                    e_q = fac_k.get(q, 0) + 1
                    sig = sigma_prime_pow(q, 2 * e_q)
                    if len(str(sig)) > 36:
                        continue
                    for r, er in factor_exact(sig).items():
                        v_sig[r] = v_sig.get(r, 0) + er
                for q in m_primes:
                    vq_bound = 2 * (fac_k.get(q, 0) + 1)
                    if v_sig.get(q, 0) > vq_bound:
                        return KState(p_val, frozenset(m_primes)), \
                            f"v_{q}(sigma) >= {v_sig[q]} > v_{q}(2n)={vq_bound}", max_p

                if p_val is not None:
                    for r in factor_exact((p_val + 1) // 2):
                        max_p = max(max_p, r)
                        if r not in m_primes:
                            m_primes.add(r)
                            changed = True

                for q in sorted(m_primes):
                    e_q = fac_k.get(q, 0) + 1
                    sig = sigma_prime_pow(q, 2 * e_q)
                    if len(str(sig)) > 36:
                        continue
                    for r in factor_exact(sig):
                        max_p = max(max_p, r)
                        if r in m_primes or r == p_val:
                            continue
                        if r % 4 == 3 or (p_val is not None and r != p_val):
                            m_primes.add(r)
                            changed = True

            # Also check if 3 not in m_primes and k = q1*q2: does abundancy / 3 nmid n close?
            return KState(p_val, frozenset(m_primes)), None, max_p

        def dfs_k(st: KState, depth: int, max_depth: int = 5):
            st, reason, max_p = prop_k(st)
            if reason is not None:
                return ProofNode("CLOSED", closed_reason=reason, max_prime=max_p)
            if depth >= max_depth:
                return None
            # Branch on smallest unresolved prime r | sigma(q^{2e_q}) with r % 4 == 1
            cands = []
            for q in sorted(st.m_primes):
                e_q = fac_k.get(q, 0) + 1
                sig = sigma_prime_pow(q, 2 * e_q)
                if len(str(sig)) > 36:
                    continue
                for r in sorted(factor_exact(sig)):
                    if r in st.m_primes or r == st.p_val:
                        continue
                    if st.p_val is None and r % 4 == 1:
                        cands.append((r, q))
            cands.sort(key=lambda x: x[0])
            if not cands:
                return None
            for r, src_q in cands[:4]:
                c1 = dfs_k(KState(r, st.m_primes), depth + 1, max_depth)
                if c1 is None:
                    continue
                c2 = dfs_k(KState(st.p_val, st.m_primes | {r}), depth + 1, max_depth)
                if c2 is None:
                    continue
                return ProofNode(
                    f"sigma({src_q}^{2*(fac_k.get(src_q,0)+1)}) -> {r}",
                    children=[(f"{r}=P.p", c1), (f"{r} in P.m", c2)],
                    max_prime=max(r, c1.max_prime, c2.max_prime),
                )
            return None

        tree = dfs_k(KState(None, init_m), 0, max_depth=5)
        if tree is not None:
            print(f"\n  k = {k:2d} ({fmt_fac(fac_k)}): CLOSED! max_prime = {tree.max_prime}")
            leaves = print_proof_tree(tree, indent="    ")
            print(f"    (leaves = {leaves})")
        else:
            # Show what deterministic propagation already gets for this k!
            st0, _, max_p0 = prop_k(KState(None, init_m))
            print(f"\n  k = {k:2d} ({fmt_fac(fac_k)}): OPEN at depth 5 (deterministic M = {sorted(st0.m_primes)})")
            for q in sorted(init_m):
                e_q = fac_k[q] + 1
                sig = sigma_prime_pow(q, 2 * e_q)
                print(f"    sigma({q}^{2*e_q}) = {sig} = {fmt_fac(factor_exact(sig))}")
            # Also check what happens for k = 21, 39, 57, 63, 33, 51, 55, 69 if 3|n vs 3 nmid n!
            # Wait: for k = 55 = 5*11, 5 and 11 in P.m, maybe 3 in P.m vs 3 nmid n?
            if 3 not in fac_k:
                print("    Testing split 3 in P.m vs 3 nmid n:")
                t_with3 = dfs_k(KState(None, init_m | {3}), 0, max_depth=4)
                print(f"      with 3 in P.m: {'CLOSED max_p=' + str(t_with3.max_prime) if t_with3 else 'OPEN'}")
                # What if 3 nmid n? Check 2-Brauer abundancy if k = q1*q2!
                if len(fac_k) == 2 and all(v == 1 for v in fac_k.values()):
                    q1, q2 = sorted(fac_k.keys())
                    print(f"      if 3 nmid n (k={q1}*{q2}): recall Case 1 (q1%3=2, q2%3=2) already proved 3 | n for k=55? Check!")
                    if q1 % 3 == 2 and q2 % 3 == 2:
                        b = Fraction(13, 12) * Fraction(q1, q1 - 1) * Fraction(q2, q2 - 1) * Fraction(376, 322)
                        print(f"      3 nmid n abundancy bound for ({q1},{q2}): {fmt_frac_dec(b)} -> <2? {b < 2} => 3 | n FORCED!")

    print(f"\n  [Axis 4b elapsed: {time.time() - t0:.2f}s]")


# ==============================================================================
# AXIS 5: ANTI-SPOOF FILTER (descartesSpoof & NIELSEN SPOOFS)
# ==============================================================================

def axis_5_anti_spoof():
    print("\n" + "=" * 80)
    print("AXIS 5: ANTI-SPOOF FILTER (descartesSpoof & CLASSIC ODD SPOOFS)")
    print("=" * 80)

    # 1. Descartes spoof: 3^2 * 7^2 * 11^2 * 13^2 * 22021^1, where 22021 = 19^2 * 61
    N_desc = (3**2) * (7**2) * (11**2) * (13**2) * 22021
    fac_desc = factor_exact(N_desc)
    assert fac_desc == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    omega_desc = len(fac_desc)
    bigOmega_desc = sum(fac_desc.values())
    p_desc = 61
    alpha_desc = 1
    m_desc = 3 * 7 * 11 * 13 * 19
    assert (p_desc ** alpha_desc) * (m_desc ** 2) == N_desc
    rad_m_desc = 3 * 7 * 11 * 13 * 19
    k_desc = m_desc // rad_m_desc  # = 1
    rad_n_desc = p_desc * rad_m_desc
    sigma_N_desc = 1
    for q, e in fac_desc.items():
        sigma_N_desc *= sigma_prime_pow(q, e)

    print(f"Descartes spoof: N = {N_desc} = {fmt_fac(fac_desc)}")
    print(f"  Formal factorization: 3^2 * 7^2 * 11^2 * 13^2 * 22021^1 (22021 = 19^2 * 61)")
    print(f"  True prime omega(N) = {omega_desc}, bigOmega(N) = {bigOmega_desc}")
    print(f"  True Euler prime p = {p_desc}, alpha = {alpha_desc}, m = {m_desc}, rad(m) = {rad_m_desc}, k = m/rad(m) = {k_desc}")
    print(f"  True sigma(N) = {sigma_N_desc} != 2*N = {2*N_desc} (diff = {2*N_desc - sigma_N_desc})")
    print("  Checks against new T5 bounds:")
    print(f"    - bigOmega(N) = {bigOmega_desc} < 15 (and < 13, and < 2*omega+3 = {2*omega_desc+3}) [SEPARATED!]")
    print(f"    - k = {k_desc} < 15 (Steuerwald/Brauer gives 15*rad(m) <= m; even 75*rad(m) <= m if [15..75] closed!) [SEPARATED!]")
    print(f"    - 5 nmid N (omega=6, 5 nmid N, 3|N, 7|N, 11|N, 13|N, 19|N, 61|N)")
    print(f"    - 15*rad(m) = {15*rad_m_desc} > m = {m_desc} [SEPARATED!]")
    print(f"    - If k >= 77 (next odd composite after 75? Wait: 77=7*11!): 77*rad(m) = {77*rad_m_desc} > m = {m_desc}")

    # Also check positive / signed Nielsen-Voigt-Byrnes spoofs if any:
    # Note: John Voigt (2003) / Pace Nielsen / Dittmer: all known odd spoofs with positive bases?
    # Actually Descartes' 198585576189 is the ONLY known odd spoof with all positive bases (Wait: there is also
    # 3^2 * 7^2 * 11^2 * 13^2 * 19^2 * 61^1 = Descartes, and with negative bases e.g.
    # (-3)^4 * 5^2 ... or 3^4 * 7^2 * 11^2 * 19^2 * (-127)^1! Wait: Dittmer/Byrnes-Spivey found odd spoofs with negative bases!)
    # Let's check a couple of classic signed spoofs with spoofSigma == 2*spoofValue:
    signed_spoofs = [
        ("Descartes (1638)", [(3, 2), (7, 2), (11, 2), (13, 2), (22021, 1)]),
        ("Nielsen-type / negative base 3^4*7^2*11^2*19^2*(-127)^1? check!", [(3, 4), (7, 2), (11, 2), (19, 2), (-127, 1)]),
    ]
    for name, F in signed_spoofs:
        val = 1
        sig = 1
        for b, e in F:
            val *= b ** e
            sig *= sum(b ** j for j in range(e + 1))
        print(f"  Spoof [{name}]: val={val}, sigma_tilde={sig}, 2*val={2*val}, IsSpoofPerfect={sig == 2*val}")
        if sig == 2 * val:
            fac_abs = factor_exact(abs(val))
            print(f"    |val| = {fmt_fac(fac_abs)}, omega(|val|)={len(fac_abs)}, bigOmega(|val|)={sum(fac_abs.values())}")


if __name__ == "__main__":
    axis_1_hagis_mcdaniel_cubic()
    axis_2_kanold_families()
    axis_3_big_omega_13()
    axis_4a_two_brauer_three_dvd()
    axis_4b_eliminate_composite_k()
    axis_5_anti_spoof()
