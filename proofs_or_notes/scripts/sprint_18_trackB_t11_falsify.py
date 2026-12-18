#!/usr/bin/env python3
"""
Sprint 18 (Cycle 44) — Track B — Falsification & Exact Symbolic Verification for T11
(LockCOmegaGeThreeTight.lean: walls of alpha = 1 and omega(d) >= 3 outside T9).

STRICT ARITHMETIC RULE:
All verdicts, inequalities, exponents, and margins are evaluated in EXACT
arithmetic (`int`, `fractions.Fraction`, `sympy.Rational`, `sympy.Symbol`).
Floats are NEVER used for any verdict (high-precision SymPy N() is used ONLY
for human-readable log-ratio display alongside exact integer comparisons).
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp
from sympy import Rational, Symbol, factorint, isprime, primerange, simplify, log, N as sp_N


def sigma_prime_pow(q: int, exp: int) -> int:
    """Exact sigma_1(q^exp) = (q^(exp+1) - 1) // (q - 1)."""
    return (pow(q, exp + 1) - 1) // (q - 1)


def is_supported_on(val: int, allowed: set[int]) -> tuple[bool, dict[int, int]]:
    """Check if all prime factors of val lie in allowed; return (ok, factorization)."""
    rem = val
    fac: dict[int, int] = {}
    for r in sorted(allowed):
        c = 0
        while rem % r == 0:
            rem //= r
            c += 1
        if c > 0:
            fac[r] = c
    return (rem == 1, fac)


def exact_log_ratio_str(num: int, den: int) -> str:
    """Display log(num)/log(den) to 6 decimals via SymPy exact log, purely informational."""
    return str(sp_N(log(num) / log(den), 6))


# ============================================================================
# TEST 1 — Compression of small primes (omega(d) = 3, q1 < q2 < q0, and k >= 2)
# ============================================================================
def run_test_1() -> None:
    print("=" * 78)
    print("TEST 1 — COMPRESSION DES PETITS PREMIERS (omega(d) = 3 et k >= 2)")
    print("=" * 78)

    odd_primes_500 = list(primerange(3, 501))
    odd_primes_10k = list(primerange(3, 10001))

    # --- 1A: e1 = 1 => sigma(q1^2) = q1^2 + q1 + 1 cannot be product of >=2 primes > q1 ---
    counterex_1a = []
    boundary_1a = []
    prime_sigmas_500 = 0
    for q1 in odd_primes_500:
        s = q1 * q1 + q1 + 1
        fac = factorint(s)
        # Check if all prime factors are > q1
        if all(r > q1 for r in fac):
            omega_tot = sum(fac.values())
            if omega_tot >= 2:
                counterex_1a.append((q1, s, fac))
            else:
                prime_sigmas_500 += 1
        if q1 in (3, 5, 7, 11, 13, 17, 19, 23):
            boundary_1a.append((q1, s, fac))

    # Also extend check up to 10000
    counterex_1a_10k = []
    for q1 in odd_primes_10k:
        s = q1 * q1 + q1 + 1
        fac = factorint(s)
        if all(r > q1 for r in fac) and sum(fac.values()) >= 2:
            counterex_1a_10k.append((q1, s, fac))

    print(f"[1A] e1 = 1, q1 <= 500 ({len(odd_primes_500)} odd primes):")
    print(f"     Counterexamples (all factors > q1 and Omega >= 2): {len(counterex_1a)}")
    print(f"     Extended check q1 <= 10000 ({len(odd_primes_10k)} odd primes): {len(counterex_1a_10k)}")
    print(f"     Primes q1 <= 500 with q1^2+q1+1 prime: {prime_sigmas_500}")
    print("     Algebraic proof (unconditional in N for all q1 >= 1):")
    print("       If r1, r2 > q1 then r1*r2 >= (q1+1)^2 = q1^2 + 2*q1 + 1 > q1^2 + q1 + 1.")
    print("     Boundary cases q1 in {3,5,7,11,13,17,19,23}:")
    for q1, s, fac in boundary_1a:
        print(f"       q1={q1:2d}: q1^2+q1+1 = {s:4d} = {fac}")

    # --- 1B: Exhaustive search for q2^2 + q2 + 1 = q1^a * q0^b, 3 <= q1 < q2 < q0 <= 10000 ---
    sols_b_ge2 = []
    sols_b0 = []         # q2^2 + q2 + 1 = q1^a (b = 0)
    sols_b1_a0 = []      # q2^2 + q2 + 1 = q0 (prime)
    sols_b1_a1 = []      # q2^2 + q2 + 1 = q1 * q0
    sols_b1_a2 = []      # q2^2 + q2 + 1 = q1^2 * q0
    sols_b1_a_ge3 = []   # q2^2 + q2 + 1 = q1^a * q0, a >= 3

    for q2 in odd_primes_10k:
        val = q2 * q2 + q2 + 1
        fac = factorint(val)
        primes_f = sorted(fac.keys())
        if len(primes_f) == 1:
            r = primes_f[0]
            e = fac[r]
            if r > q2 and r <= 10000:
                if e >= 2:
                    sols_b_ge2.append((None, q2, r, 0, e))
                else:
                    sols_b1_a0.append((None, q2, r, 0, 1))
            elif r < q2:
                sols_b0.append((r, q2, None, e, 0))
        elif len(primes_f) == 2:
            r1, r2 = primes_f
            e1, e2 = fac[r1], fac[r2]
            if r1 < q2 < r2 <= 10000:
                if e2 >= 2:
                    sols_b_ge2.append((r1, q2, r2, e1, e2))
                elif e1 == 1:
                    sols_b1_a1.append((r1, q2, r2, e1, e2))
                elif e1 == 2:
                    sols_b1_a2.append((r1, q2, r2, e1, e2))
                else:
                    sols_b1_a_ge3.append((r1, q2, r2, e1, e2))

    print(f"\n[1B] Exhaustive solutions to q2^2 + q2 + 1 = q1^a * q0^b (3 <= q1 < q2 < q0 <= 10000):")
    print(f"     b >= 2 counterexamples: {len(sols_b_ge2)} (impossible: q0^2 >= (q2+2)^2 > q2^2+q2+1)")
    print(f"     b = 0 (q2^2+q2+1 = q1^a): {len(sols_b0)} solutions: {sols_b0}")
    print(f"     b = 1, a = 0 (q2^2+q2+1 = q0): {len(sols_b1_a0)} solutions (all satisfy q1*q2 < q2^2 < q0)")
    print(f"     b = 1, a = 1 (q2^2+q2+1 = q1*q0): {len(sols_b1_a1)} solutions")
    print(f"     b = 1, a = 2 (q2^2+q2+1 = q1^2*q0): {len(sols_b1_a2)} solutions")
    print(f"     b = 1, a >= 3 (q2^2+q2+1 = q1^a*q0): {len(sols_b1_a_ge3)} solutions")

    # Verify exact inequality q1^a < q2 and (q1*q2)^2 < q0^3 on all a >= 2 solutions
    a_ge2_all = sols_b1_a2 + sols_b1_a_ge3
    q1a_lt_q2_ok = all(q1**a < q2 for (q1, q2, q0, a, b) in a_ge2_all)
    q1q2_sq_lt_q0_cube_ok = all((q1 * q2) ** 2 < q0**3 for (q1, q2, q0, a, b) in a_ge2_all)
    print(f"     All a >= 2 solutions satisfy q1^a < q2? {q1a_lt_q2_ok}")
    print(f"     All a >= 2 solutions satisfy (q1*q2)^2 < q0^3? {q1q2_sq_lt_q0_cube_ok}")

    # Show all a >= 2 solutions sorted by exact ratio (comparing (q1*q2)^k vs q0^m via sympy log for display)
    print("     All a >= 2 solutions (q1, q2, q0, a, b) [sorted by log(q1*q2)/log(q0) desc]:")
    a_ge2_sorted = sorted(
        a_ge2_all,
        key=lambda t: sp_N(log(t[0] * t[1]) / log(t[2]), 15),
        reverse=True,
    )
    for t in a_ge2_sorted[:15]:
        q1, q2, q0, a, b = t
        print(f"       ({q1:3d}, {q2:4d}, {q0:4d}, a={a}, b={b}): "
              f"q1*q2={q1*q2:6d}, log(q1*q2)/log(q0) ~ {exact_log_ratio_str(q1*q2, q0)}, "
              f"(q1*q2)^2 < q0^3: {(q1*q2)**2 < q0**3}")
    if len(a_ge2_sorted) > 15:
        print(f"       ... ({len(a_ge2_sorted) - 15} more)")

    # CRITICAL COUNTEREXAMPLE CHECK on b=1, a=1 WITHOUT constraining q1 via sigma(q1^(2e1)):
    # Find solutions with (q1*q2)^2 >= q0^3 (i.e. log(q1*q2)/log(q0) >= 3/2)!
    a1_exceed_3_2 = [t for t in sols_b1_a1 if (t[0] * t[1]) ** 2 >= t[2] ** 3]
    a1_sorted = sorted(
        sols_b1_a1,
        key=lambda t: sp_N(log(t[0] * t[1]) / log(t[2]), 15),
        reverse=True,
    )
    print(f"     [WARNING / FALSIFICATION CHECK on b=1, a=1 WITHOUT sigma(q1^(2e1)) constraint]:")
    print(f"       Triples with (q1*q2)^2 >= q0^3: {len(a1_exceed_3_2)} / {len(sols_b1_a1)}!")
    print("       Top 5 largest log(q1*q2)/log(q0) among b=1, a=1:")
    for q1, q2, q0, a, b in a1_sorted[:5]:
        print(f"         ({q1:4d}, {q2:4d}, {q0:4d}): q2^2+q2+1 = {q1}*{q0}, "
              f"(q1*q2)^2 >= q0^3? {(q1*q2)**2 >= q0**3}, "
              f"log(q1*q2)/log(q0) ~ {exact_log_ratio_str(q1*q2, q0)}")
    print("       => IMPORTANT: q2^2+q2+1 = q1*q0 ALONE does NOT give q1*q2 < q0^(3/2)!")
    print("          Coupling with sigma(q1^(2e1)) | d is ESSENTIAL!")

    # Check which b=1 triples ALSO satisfy sigma(q1^(2e1)) supported on {q2, q0} for e1 in {1,2,3,4}
    coupled_survivors = []
    for q1, q2, q0, a, b in sols_b1_a1 + sols_b1_a2 + sols_b1_a_ge3:
        for e1 in (1, 2, 3, 4):
            ok, fac1 = is_supported_on(sigma_prime_pow(q1, 2 * e1), {q2, q0})
            if ok:
                coupled_survivors.append((q1, q2, q0, a, b, e1, fac1))
    print(f"     Triples with q2^2+q2+1 = q1^a*q0 (a>=1) AND sigma(q1^(2e1)) in <q2,q0> (e1<=4): "
          f"{len(coupled_survivors)}")
    for row in coupled_survivors:
        q1, q2, q0, a, b, e1, fac1 = row
        print(f"       ({q1}, {q2}, {q0}, a={a}, e1={e1}): sigma(q1^{2*e1})={fac1}, "
              f"(q1*q2)^4 < q0^5? {(q1*q2)**4 < q0**5}, "
              f"log(q1*q2)/log(q0) ~ {exact_log_ratio_str(q1*q2, q0)}")

    # Verify algebraic impossibility of (e1 = 1, e2 = 1, b = 1, a >= 2):
    # If e1 = 1, q1^2 + q1 + 1 = q2 or q0.
    # - If q1^2 + q1 + 1 = q2: q2^2 + q2 + 1 = (q1^2+q1+1)^2 + (q1^2+q1+1) + 1 = 3 mod q1,
    #   so q1 | 3 => q1 = 3, q2 = 13, 13^2+13+1 = 183 = 3*61 (a = 1, NOT a >= 2).
    # - If q1^2 + q1 + 1 = q0:
    #   * a >= 3 => q1^3 < q2 < q0 = q1^2+q1+1, impossible for q1 >= 2.
    #   * a = 2 => q2^2+q2+1 = q1^2*(q1^2+q1+1) = q1^4 + q1^3 + q1^2.
    #     Check with x = q1^2 + (q1-1)//2 (q1 odd >= 3):
    #     x^2 + x + 1 < q1^4 + q1^3 + q1^2 < (x+1)^2 + (x+1) + 1!
    x_sym = Symbol("k", integer=True, positive=True)  # q1 = 2k + 1
    q1_odd = 2 * x_sym + 1
    target = q1_odd**2 * (q1_odd**2 + q1_odd + 1)
    lo_x = q1_odd**2 + x_sym  # = q1^2 + (q1-1)/2
    hi_x = lo_x + 1
    diff_lo = sp.expand(target - (lo_x**2 + lo_x + 1))
    diff_hi = sp.expand((hi_x**2 + hi_x + 1) - target)
    print(f"     Algebraic check for impossibility of (e1=1, e2=1, a=2, q0=q1^2+q1+1, q1=2k+1):")
    print(f"       target - f(q1^2 + k)     = {diff_lo}  (> 0 for k >= 1)")
    print(f"       f(q1^2 + k + 1) - target = {diff_hi}  (> 0 for k >= 1)")
    assert sp.expand(diff_lo - (3 * x_sym**2 + 3 * x_sym)) == 0
    assert sp.expand(diff_hi - (5 * x_sym**2 + 7 * x_sym + 4)) == 0
    print("       [PROVED ALGEBRAICALLY]: (e1=1, e2=1, b=1, a>=2) has ZERO solutions in odd primes!")

    # --- 1C: Exact Fraction exponents across all 5 cases of (q1, q2) ---
    print("\n[1C] Exact Fraction exponents for (q1 * q2)^P < C_K * q0^Q across all 5 cases:")
    eps = Symbol("eps", positive=True)

    # Case summary (limit as eps -> 0 and exact rational function of eps):
    # 1) e1 = 1, e2 = 1:
    #    - b = 0 (a >= 3): NL abc => q1*q2 < K(eps)^{...} (q0 exponent = 0)
    #    - b = 1, a = 0: q1*q2 < q2^2 < q0 (q0 exponent = 1, exact N)
    #    - b = 1, a = 1: q1 < q0^(1/2) & q2^2 < q1*q0 => (q1*q2)^4 < q0^5 (exp = 5/4, exact N)
    #    - b = 1, a >= 2: IMPOSSIBLE in N (and unconditionally (q1*q2)^2 < q0^3, exp = 3/2)
    # 2) e1 >= 2, e2 = 1:
    #    - Loose q1 bound (rad < q1^2 q0^2): q1^(3 - 2*eps) < K(eps) * q0^(2 + 2*eps)
    #    - Tight q1 bound (rad < q1^2 q2 q0): q1^(3 - 2*eps) < K(eps) * (q2*q0)^(1 + eps)
    #    - b = 0 (a >= 3): NL abc (exp = 0)
    #    - b = 1, a = 0: q1*q2 < q0 (exp = 1, exact N)
    #    - b = 1, a = 1:
    #        * With tight q1 bound + q2^2 < q1*q0:
    #          q1^(6 - 4*eps) < K^2 * (q1*q0)^(1+eps) * q0^(2+2*eps) => q1^(5 - 5*eps) < K^2 * q0^(3 + 3*eps)
    #          (q1*q2)^2 < q1^3 * q0 => (q1*q2)^(10 - 10*eps) < K^6 * q0^(14 + 4*eps)
    #          => (q1*q2)^(5 - 5*eps) < K^3 * q0^(7 + 2*eps)  [exp = (7 + 2*eps)/(5 - 5*eps) -> 7/5]
    #        * With loose q1 bound (rad < q1^2 q0^2) + q2^2 < q1*q0:
    #          (q1*q2)^(6 - 4*eps) < K^3 * q0^(9 + 4*eps)     [exp = (9 + 4*eps)/(6 - 4*eps) -> 3/2]
    #    - b = 1, a >= 2: q1^2*q0 <= q1^a*q0 = q2^2+q2+1 < q2*q0 => q1^2 < q2 => (q1*q2)^2 < q0^3 [exp = 3/2, exact N!]
    # 3) e1 = 1, e2 >= 2:
    #    - q1 < q0^(1/2), and q2^(3 - 2*eps) < K(eps) * (q1*q0)^(1 + eps) < K(eps) * q0^((3/2)*(1 + eps))
    #    - (q1*q2)^(6 - 4*eps) = q1^(6-4*eps) * q2^(6-4*eps) < q0^(3-2*eps) * K^2 * q0^(3+3*eps) = K^2 * q0^(6 + eps)
    #      [exp = (6 + eps)/(6 - 4*eps) -> 1]
    # 4) e1 >= 2, e2 >= 2:
    #    - Multiply q1^(3-2*eps) < K (q2*q0)^(1+eps) and q2^(3-2*eps) < K (q1*q0)^(1+eps):
    #      (q1*q2)^(3 - 2*eps) < K^2 * (q1*q2)^(1 + eps) * q0^(2 + 2*eps)
    #      => (q1*q2)^(2 - 3*eps) < K^2 * q0^(2 + 2*eps)  [exp = (2 + 2*eps)/(2 - 3*eps) -> 1]

    def case_exponents(e: Fraction) -> dict[str, tuple[Fraction, Fraction]]:
        """Return {case_name: (Q/P exponent of q0 in q1*q2, K exponent in q1*q2)}."""
        return {
            "C1_e1=1_e2=1_a=1": (Fraction(5, 4), Fraction(0)),
            "C2a_e1>=2_e2=1_a=1_tight": ((7 + 2 * e) / (5 - 5 * e), Fraction(3) / (5 - 5 * e)),
            "C2a_e1>=2_e2=1_a=1_loose": ((9 + 4 * e) / (6 - 4 * e), Fraction(3) / (6 - 4 * e)),
            "C2b_e1>=2_e2=1_a>=2_exactN": (Fraction(3, 2), Fraction(0)),
            "C3_e1=1_e2>=2": ((6 + e) / (6 - 4 * e), Fraction(2) / (6 - 4 * e)),
            "C4_e1>=2_e2>=2": ((2 + 2 * e) / (2 - 3 * e), Fraction(2) / (2 - 3 * e)),
        }

    # Check threshold where tight C2a <= 3/2: (7 + 2*eps)/(5 - 5*eps) <= 3/2 <=> 14+4e <= 15-15e <=> e <= 1/19
    print("     Threshold for tight C2a <= 3/2: eps <= 1/19 (N >= 19).")
    print("     Threshold for C3 <= 3/2:        eps <= 3/7  (N >= 3).")
    print("     Threshold for C4 <= 3/2:        eps <= 2/13 (N >= 7).")
    print("     NOTE: Loose C2a has exp (9+4e)/(6-4e) = 3/2 + 10e/(6-4e) > 3/2 for all e > 0!")
    print("           Using tight rad < q1^2*q2*q0 strictly keeps ALL abc cases <= 3/2 for N >= 19!")
    print()

    for N_val in (19, 24, 27, 28, 30, 32, 36, 48, 60, 96):
        e = Fraction(1, N_val)
        exps = case_exponents(e)
        # Tight unified max (excluding loose C2a)
        tight_cases = {k: v for k, v in exps.items() if "loose" not in k}
        max_q0_exp = max(v[0] for v in tight_cases.values())
        max_k_exp = max(v[1] for v in tight_cases.values())
        # Also loose unified max
        loose_q0_exp = exps["C2a_e1>=2_e2=1_a=1_loose"][0]
        # Application to e0 = 3, g = 1:
        # From LockCOmegaGeThreeDeep hpart1: q0^14 < K(e)^2 * (q1*q2)^(1+e) * q0^(12*(1+e))
        # <=> q0^7 < K(e) * (q1*q2)^((1+e)/2) * q0^(6*(1+e))
        rhs_q0_tight = (6 + max_q0_exp / 2) * (1 + e)
        margin_tight = 7 - rhs_q0_tight
        rhs_q0_loose = (6 + loose_q0_exp / 2) * (1 + e)
        margin_loose = 7 - rhs_q0_loose
        print(
            f"     eps = 1/{N_val:2d}: max_tight(Q/P) = {str(max_q0_exp):7s} | "
            f"e0=3,g=1 margin(tight) = {str(margin_tight):9s} ({'OK' if margin_tight > 0 else 'FAIL'}) | "
            f"margin(loose) = {str(margin_loose):11s} ({'OK' if margin_loose > 0 else 'FAIL'})"
        )

    # --- 1D: Find exact smallest integer N closing e0 = 3, g = 1 ---
    min_N_tight = None
    min_N_loose = None
    for N_val in range(2, 200):
        e = Fraction(1, N_val)
        exps = case_exponents(e)
        tight_max = max(v[0] for k, v in exps.items() if "loose" not in k)
        loose_max = exps["C2a_e1>=2_e2=1_a=1_loose"][0]
        if min_N_tight is None and (6 + tight_max / 2) * (1 + e) < 7:
            min_N_tight = N_val
        if min_N_loose is None and (6 + loose_max / 2) * (1 + e) < 7:
            min_N_loose = N_val
    print(f"\n[1D] Smallest integer N with eps = 1/N closing e0 = 3, g = 1:")
    print(f"     With tight compression (Q/P = 3/2 for N >= 19): min N = {min_N_tight} (eps = 1/{min_N_tight})")
    print(f"     With loose compression ((9+4e)/(6-4e)):         min N = {min_N_loose} (eps = 1/{min_N_loose})")
    # Exact explicit q0 bound at N = 28, 36, 48, 60:
    # Note: In C2b ((q1*q2)^2 < q0^3), K-exponent in q1*q2 is 0!
    # In C2a_tight, (q1*q2)^(5-5e) < K^3 * q0^(7+2e); at N >= 19, q0^(7+2e) <= q0^((3/2)*(5-5e)),
    # so (q1*q2)^2 < K^(6/(5-5e)) * q0^3 <= K^(3/2) * q0^3 (check 6/(5-5e) vs 3/2: 12 <= 15-15e <=> e <= 1/5!).
    # Wait: in C4 (e1>=2, e2>=2), K-exp in q1*q2 is 2/(2-3e) <= 4/3 (for N >= 6).
    # In NL (b=0), q1*q2 < K(eps)^9 (at eps=1/24), wait at general eps=1/N:
    # Check exact Nagell-Ljunggren bound on q1*q2 at eps = 1/N (e=1, b>=3):
    # q2^3 < K(e) * (q2^(8/3))^(1+e) => q2^((1-8e)/3) < K(e) => (q1*q2)^3 < q2^6 < K(e)^(18/(1-8e))
    # For N >= 28: 1 - 8/28 = 5/7, so q1*q2 < K(1/N)^(6/(1-8/N)) = K(1/28)^(42/5) < K(1/28)^9!
    print("     Explicit e0 = 3, g = 1 bounds on q0 and rad(d) < q0^3 (assuming 3 < K(1/N)):")
    for N_val in (28, 30, 36, 48, 60, 96):
        e = Fraction(1, N_val)
        # In e0=3, g=1: q0^14 < K(e)^2 * (q1*q2)^(1+e) * q0^(12*(1+e)).
        # Case worst K-exponent for q1*q2 <= K(e)^kappa * q0^(3/2):
        # - C1, C2b: kappa = 0, q0-exp = 3/2
        # - C2a_tight: kappa = 3/(5-5e) < 1, q0-exp = (7+2e)/(5-5e) <= 3/2
        # - C3: kappa = 2/(6-4e) < 1, q0-exp = (6+e)/(6-4e) <= 3/2
        # - C4: kappa = 2/(2-3e) < 2, q0-exp = (2+2e)/(2-3e) <= 3/2
        # - b=0 (NL, e2=1, a>=3): q2^3 < K(e) * (q2^(8/3))^(1+e) => q2^(1-8e) < K(e)^3,
        #   q1^3 < q2^3 => q1*q2 < q2^2 < K(e)^(6/(1-8e)) [q0-exp = 0!!]
        #   Plug q1*q2 < K(e)^(6/(1-8e)) into q0^14 < K(e)^2 * (q1*q2)^(1+e) * q0^(12*(1+e)):
        #   q0^(2 - 12e) < K(e)^(2 + 6*(1+e)/(1-8e))!
        # Let's compute exact q0-bound exponent of K(1/N) in BOTH worst cases (C2b/C4 vs NL):
        # Worst of non-NL: q0^(14 - (12 + 3/2)*(1+e)) < K(e)^(2 + kappa_C4*(1+e))
        # Wait: C4 has q0-exp = (2+2e)/(2-3e), NOT 3/2! Using exact C4 exponent is much sharper!
        exps = case_exponents(e)
        worst_K_power_in_q0 = Fraction(0)
        worst_case_name = ""
        for cname, (q0e, ke) in exps.items():
            if "loose" in cname:
                continue
            lhs_net = 14 - (12 + q0e) * (1 + e)
            rhs_k = 2 + ke * (1 + e)
            k_in_q0 = rhs_k / lhs_net
            if k_in_q0 > worst_K_power_in_q0:
                worst_K_power_in_q0 = k_in_q0
                worst_case_name = cname
        # Also NL case (b=0): q0-exp = 0, ke = 6 / (1 - 8e)
        lhs_nl = 14 - 12 * (1 + e)
        rhs_nl = 2 + (Fraction(6) / (1 - 8 * e)) * (1 + e)
        k_in_q0_nl = rhs_nl / lhs_nl
        if k_in_q0_nl > worst_K_power_in_q0:
            worst_K_power_in_q0 = k_in_q0_nl
            worst_case_name = "NL_b=0"
        rad_k_exp = 3 * worst_K_power_in_q0
        # Unified conservative bound using (q1*q2)^2 < K(e)^4 * q0^3 (valid when kappa <= 2, wait NL has q0-exp=0):
        # Better: handle NL separately (or observe for N >= 28: q1*q2 < K^9 & q0^2 > ...).
        print(
            f"       N={N_val:2d}: worst case={worst_case_name:26s} | "
            f"q0 < K(1/{N_val})^({worst_K_power_in_q0}) (~{sp_N(Rational(worst_K_power_in_q0.numerator, worst_K_power_in_q0.denominator), 4)}) | "
            f"rad(d) < K(1/{N_val})^({rad_k_exp}) (ceil={math.ceil(rad_k_exp)})"
        )


# ============================================================================
# TEST 2 — Universal elimination of 1 < g_unram (2-equation abc + G trap)
# ============================================================================
def run_test_2() -> None:
    print("\n" + "=" * 78)
    print("TEST 2 — ELIMINATION UNIVERSELLE DE 1 < g_unram (2-eq abc + piege G)")
    print("=" * 78)

    # --- 2A: Active counterexample hunt for G = gcd(q0^(2e0+1), g(q0-1)-1) > 1 ---
    print("[2A] Active hunt for G = gcd(q0^(2e0+1), g*(q0-1)-1) > 1:")
    print(f"     Check prompt examples: q0=5, g=11 => g*(q0-1)-1 = {11*4-1}, gcd(5^3, 43) = {math.gcd(125, 43)}")
    print(f"                            q0=5, g=19 => g*(q0-1)-1 = {19*4-1} = {factorint(75)}, gcd(5^3, 75) = {math.gcd(125, 75)}")

    # Search for REAL arithmetic witnesses: q0 odd prime, e0 >= 1, sigma(q0^(2e0)) = g * p
    # with p = 1 (mod 4) prime, g > 1, AND q0 | g + 1 (so G >= q0)!
    real_G_witnesses = []
    real_G_sq_witnesses = []
    for q0 in primerange(3, 100):
        for e0 in range(1, 7):
            s = sigma_prime_pow(q0, 2 * e0)
            if s > 10**14:
                break
            fac = factorint(s)
            for p_cand in fac:
                if p_cand % 4 == 1 and fac[p_cand] == 1:
                    g = s // p_cand
                    if g > 1:
                        B = g * (q0 - 1) - 1
                        A = pow(q0, 2 * e0 + 1)
                        G = math.gcd(A, B)
                        if G > 1:
                            real_G_witnesses.append((q0, e0, g, p_cand, G, B))
                            if G >= q0 * q0:
                                real_G_sq_witnesses.append((q0, e0, g, p_cand, G, B))

    print(f"     REAL witnesses (q0 odd prime, sigma(q0^(2e0)) = g*p, p=1 mod 4 prime, G > 1):")
    print(f"       Total found (q0 < 100, e0 <= 6, sigma <= 10^14): {len(real_G_witnesses)}")
    print(f"       With G >= q0^2: {len(real_G_sq_witnesses)}")
    for w in real_G_witnesses[:8]:
        q0, e0, g, p_c, G, B = w
        print(f"       q0={q0:2d}, e0={e0}, p={p_c}, g={g} (g+1={g+1}), B=g(q0-1)-1={B}, G={G} (G < q0^(2e0+1): {G < q0**(2*e0+1)})")
    if real_G_sq_witnesses:
        print("       Examples with G >= q0^2:")
        for w in real_G_sq_witnesses[:5]:
            q0, e0, g, p_c, G, B = w
            print(f"         q0={q0:2d}, e0={e0}, p={p_c}, g={g}, G={G} = {factorint(G)}")

    # Verify edge case G = q0^(2e0+1) is impossible:
    # B = g*(q0-1)-1 < g*(q0-1) = (q0^(2e0+1)-1)/p < q0^(2e0+1) since p >= 5.
    # Also verify q0 | P.index ALWAYS (for alpha = 1):
    # If not (q0 | P.index), then q0^e0 | P.v => 2*q0^(2e0) <= 2*s*v^2 = p + 1,
    # contradicting p <= p*g = sigma(q0^(2e0)) < 2*q0^(2e0) - 1!
    q0_s, e0_s = Symbol("q0", integer=True, positive=True), Symbol("e0", integer=True, positive=True)
    # Check (q0 - 1)*(2*q0^(2e0) - 1) - (q0^(2e0+1) - 1) = (q0 - 2)*(q0^(2e0) - 1) > 0 for q0 >= 3, e0 >= 1!
    diff_q0_dvd = sp.factor((q0_s - 1) * (2 * q0_s**(2 * e0_s) - 1) - (q0_s**(2 * e0_s + 1) - 1))
    print(f"     Exact proof that sigma(q0^(2e0)) < 2*q0^(2e0) - 1 (hence q0 | P.index ALWAYS):")
    print(f"       (q0-1)*(2*q0^(2e0)-1) - (q0^(2e0+1)-1) = {diff_q0_dvd} > 0 for q0 >= 3, e0 >= 1.")

    # --- 2B: Exact SymPy symbolic check of G in reduced Eq. (II) ---
    print("\n[2B] Exact SymPy symbolic verification of G = q0^t in reduced Eq. (II):")
    eps = Symbol("eps", positive=True)
    G_s = Symbol("G", positive=True)
    q0 = Symbol("q0", positive=True)
    g_s = Symbol("g", positive=True)
    Rp = Symbol("R_prime", positive=True)  # R' = rad(d) / q0
    s_s = Symbol("s", positive=True)
    K_s = Symbol("K", positive=True)
    e0 = Symbol("e0", integer=True, positive=True)

    # Reduced Eq. (II): A/G + B/G = C/G
    # A = q0^(2e0+1), B = g*(q0-1) - 1 < g*(q0-1), C = 2*g*(q0-1)*s*v^2 < 2*A
    # Since q0 | d, rad(d) = q0 * R', and every prime factor of (A/G)*(B/G)*(C/G) divides:
    #   R2_upper = (B/G) * (q0 - 1) * rad(d) * v = (B/G) * (q0 - 1) * q0 * R' * v.
    # (2 divides q0-1; rad(g) | R'; rad(s) | rad(d); q0 | rad(d); v^2 -> v.)
    # Note: v^2 < q0^(2e0+1) / (g*(q0-1)*s) <= q0^(2e0+1) / (g*(q0-1)).
    # Thus R2_upper^2 < (g^2*(q0-1)^2 / G^2) * (q0-1)^2 * q0^2 * R'^2 * (q0^(2e0+1) / (g*(q0-1)))
    #                 = G^(-2) * g * (q0-1)^3 * R'^2 * q0^(2e0+3)
    #                 < G^(-2) * g * R'^2 * q0^(2e0+6).
    # abc on A/G + B/G = C/G: (A/G)^2 < (C/G)^2 < K^2 * (R2_upper^2)^(1+eps).
    # Multiply both sides by G^2:
    lhs_G_power = sp.simplify(2 - 2 * (1 + eps))
    print(f"     Exponent of G on RHS after multiplying (A/G)^2 < K^2 * (G^-2 * ...)^(1+eps) by G^2:")
    print(f"       2 - 2*(1 + eps) = {lhs_G_power}  (STRICTLY NEGATIVE => G^(2*eps) HELPS on LHS!)")
    print("     Because G >= 1 and eps > 0, G^(-2*eps) <= 1, so G drops out cleanly IN OUR FAVOR!")

    # Now check Eq. (I) + Eq. (II) symbolically!
    # Eq. (I): 1 + (q0 - 1) * g * p = q0^(2e0 + 1), coprime(1, (q0-1)*g*p) = 1.
    # rad(I) <= (q0 - 1) * rad(g) * p * q0 <= (q0 - 1) * R' * p * q0.
    # Multiply by g: g * rad(I) <= ((q0 - 1)*g*p) * R' * q0 < q0^(2e0 + 1) * R' * q0 = R' * q0^(2e0 + 2).
    # abc at eps1: q0^(2e0+1) < K(eps1) * rad(I)^(1+eps1)
    # => g^(1+eps1) * q0^(2e0+1) < K(eps1) * (R')^(1+eps1) * q0^((2e0+2)*(1+eps1))
    # => g^(1+eps1) < K(eps1) * (R')^(1+eps1) * q0^(1 + (2e0+2)*eps1).
    #
    # Eq. (II) at eps2 (with G^(-2*eps2) <= 1):
    # q0^(4e0 + 2) < K(eps2)^2 * g^(1+eps2) * (R')^(2+2*eps2) * q0^((2e0+6)*(1+eps2)).
    #
    # Combine at eps1 = eps2 = eps:
    eq2_q0_rhs = (2 * e0 + 6) * (1 + eps)
    eq1_q0_rhs = 1 + (2 * e0 + 2) * eps
    total_q0_rhs_no_R = sp.expand(eq2_q0_rhs + eq1_q0_rhs)
    net_q0_no_R = sp.expand((4 * e0 + 2) - total_q0_rhs_no_R)
    print(f"\n[2C] Symbolic combination of Eq. (I) and Eq. (II) at same eps:")
    print(f"     Eq. (I):  g^(1+eps) < K(eps) * (R')^(1+eps) * q0^({eq1_q0_rhs})")
    print(f"     Eq. (II): q0^(4*e0+2) < K(eps)^2 * g^(1+eps) * (R')^(2+2*eps) * q0^({eq2_q0_rhs})")
    print(f"     Combined: q0^(4*e0+2) < K(eps)^3 * (R')^(3+3*eps) * q0^({total_q0_rhs_no_R})")
    print(f"     Net q0 exp before R': ({4*e0+2}) - ({total_q0_rhs_no_R}) = {net_q0_no_R}")

    # General omega(d) = k (with q0 = max(d.pf), so R' < q0^(k-1)):
    k_s = Symbol("k", integer=True, positive=True)
    net_general_k = sp.collect(sp.expand(net_q0_no_R - 3 * (k_s - 1) * (1 + eps)), [e0, eps])
    coeff_e0 = sp.simplify(sp.diff(net_general_k, e0))
    print(f"\n     General omega(d) = k (R' < q0^(k-1), NO g | 2e0+1 assumed):")
    print(f"       Net q0 exponent = {net_general_k}")
    print(f"       d/d(e0) = {coeff_e0}  (> 0 whenever eps < 1/2 => UNIFORM for all e0 >= E(k)!)")
    print(f"       Limit as eps -> 0: 2*e0 - 3*k - 2 > 0  <=>  2*e0 >= 3*k + 3  <=>  e0 >= (3k + 4)//2")
    print()
    print("       Table for k = 2..8 (NO g | 2e0+1, NO compression):")
    for k in range(2, 9):
        E_k = (3 * k + 4) // 2  # smallest integer with 2*E_k >= 3*k + 3
        # At e0 = E_k: net = (2*E_k - 3*k - 2) - (4*E_k + 3*k + 5)*eps > 0
        num = 2 * E_k - 3 * k - 2
        den = 4 * E_k + 3 * k + 5
        eps_max = Fraction(num, den)
        min_N = (den // num) + 1  # smallest integer N with 1/N < num/den
        # Exact margin at eps = 1/min_N
        margin_at_min_N = Fraction(num) - Fraction(den, min_N)
        # Check if 2-eps optimization (eps1 != eps2) changes E_k?
        # As eps1, eps2 -> 0, limit is still 2*e0 - 3*k - 2, so E_k is IDENTICAL!
        print(
            f"         k={k}: E(k)={E_k:2d}, limit_margin={num}, eps < {eps_max} "
            f"=> min N = {min_N:2d} (eps=1/{min_N}, margin={margin_at_min_N}, q0 < K^(3*{min_N}/{margin_at_min_N.numerator}))"
        )

    # Verify universal formula N_k = 9*k + 14 (and E_k = (3*k + 4)//2) for ALL k >= 2:
    # Split by parity of k:
    # - k = 2m (m >= 1): E_k = 3m + 2, num = 2*E_k - 3k - 2 = 2, den = 4*E_k + 3k + 5 = 18m + 13 = 9k + 13.
    #   With N_k = 9k + 14: net = 2 - (9k + 13)/(9k + 14) = (9k + 15)/(9k + 14) > 1!
    # - k = 2m + 1 (m >= 1): E_k = 3m + 3, num = 2*E_k - 3k - 2 = 1, den = 4*E_k + 3k + 5 = 18m + 20 = 9k + 11.
    #   With N_k = 9k + 12 (or 9k + 14): net = 1 - (9k + 11)/(9k + 14) = 3/(9k + 14) > 0!
    m_s = Symbol("m", integer=True, positive=True)
    # Even k = 2m:
    net_even = sp.simplify(2 - (9 * (2 * m_s) + 13) / (9 * (2 * m_s) + 14))
    # Odd k = 2m + 1:
    net_odd = sp.simplify(1 - (9 * (2 * m_s + 1) + 11) / (9 * (2 * m_s + 1) + 14))
    print(f"       Universal N_k = 9*k + 14 algebraic verification (ALL k >= 2, ALL e0 >= (3k+4)//2):")
    print(f"         k = 2m   => margin at E(k) = {net_even} > 1 > 0")
    print(f"         k = 2m+1 => margin at E(k) = {net_odd} > 0")
    print(f"         Even tighter uniform formula: N_k = 9*k + 12 gives margin >= 1/(9*k+12) for ALL k >= 2!")
    for k in range(2, 20):
        E_k = (3 * k + 4) // 2
        num = 2 * E_k - 3 * k - 2
        den = 4 * E_k + 3 * k + 5
        assert Fraction(num) - Fraction(den, 9 * k + 12) > 0

    # Now check omega(d) = 3 WITH compression R' = q1*q2 < C_K * q0^(3/2):
    print("\n     Special case omega(d) = 3 WITH compression R' = q1*q2 < C_K * q0^(3/2) (N >= 19):")
    # Wait: check exact margin for e0 = 4 and e0 = 5!
    for e0_val in (4, 5, 6):
        # Limit as eps -> 0: (2*e0 - 5) - 3*(3/2) = 2*e0 - 19/2
        lim = Fraction(2 * e0_val) - Fraction(19, 2)
        eps_coeff = Fraction(4 * e0_val + 8) + Fraction(9, 2)  # (4*e0 + 8) + (9/2) = 4*e0 + 25/2
        if lim > 0:
            eps_thresh = lim / eps_coeff
            min_N = math.floor(1 / eps_thresh) + 1
            print(
                f"       e0={e0_val}: limit_margin = {lim} (> 0, CLOSES!) | "
                f"eps_coeff = {eps_coeff} | eps < {eps_thresh} => min N = {min_N}"
            )
        else:
            print(
                f"       e0={e0_val}: limit_margin = {lim} (<= 0, FAILS for general R' ~ q0^(3/2)!)"
            )

    print("     Checking specific N values for omega(d)=3, e0 >= 5, ANY g (ALL 6 compression cases):")
    for N_val in (24, 48, 60, 65, 66, 72, 96):
        e = Fraction(1, N_val)
        comp_cases = {
            "C1_e1=1_e2=1_a=1": (Fraction(5, 4), Fraction(0)),
            "C2a_tight": ((7 + 2 * e) / (5 - 5 * e), Fraction(3) / (5 - 5 * e)),
            "C2b_a>=2_exactN": (Fraction(3, 2), Fraction(0)),
            "C3_e1=1_e2>=2": ((6 + e) / (6 - 4 * e), Fraction(2) / (6 - 4 * e)),
            "C4_e1>=2_e2>=2": ((2 + 2 * e) / (2 - 3 * e), Fraction(2) / (2 - 3 * e)),
            "NL_b=0": (Fraction(0), Fraction(6) / (1 - 8 * e)),
        }
        # For each case: q0^(4e0+2) < K(e)^(3 + 3*(1+e)*ke) * q0^((2e0+7) + (4e0+8)*e + 3*(1+e)*q0e)
        # At e0 = 5: lhs = 22, rhs_q0 = 17 + 28*e + 3*(1+e)*q0e
        min_margin = None
        worst_k_exp = Fraction(0)
        worst_cname = ""
        for cname, (q0e, ke) in comp_cases.items():
            marg = 22 - (17 + 28 * e + 3 * (1 + e) * q0e)
            if min_margin is None or marg < min_margin:
                min_margin = marg
            if marg > 0:
                k_in_q0 = (3 + 3 * (1 + e) * ke) / marg
                if k_in_q0 > worst_k_exp:
                    worst_k_exp = k_in_q0
                    worst_cname = cname
        if min_margin > 0:
            rad_ceil = math.ceil(3 * worst_k_exp)
            print(
                f"       N={N_val:2d} (eps=1/{N_val}): min_margin={str(min_margin):8s} (OK — ALL e0>=5!) | "
                f"worst={worst_cname:15s}, q0 < K^({worst_k_exp}) (~{sp_N(Rational(worst_k_exp.numerator, worst_k_exp.denominator), 4)}), "
                f"rad(d) < K^{rad_ceil}"
            )
        else:
            print(f"       N={N_val:2d} (eps=1/{N_val}): min_margin={str(min_margin):8s} (FAIL)")

    # Subcase check for e0 = 4 (does ANY subcase of rad(g_unram) close at e0 = 4?):
    # Recall: rad(g_ram) | q0-1 is FREE! Only rad(g_unram) and s_out = s/gcd(s, q0*g*(q0-1)) cost R'-factors!
    # In Eq(I): rad(g_unram). In Eq(II): rad(g_unram)^2 * s_out. Total factor: rad(g_unram)^3 * s_out.
    # At e0 = 4, limit net q0 exponent before rad(g_unram)^3 * s_out is 2*(4) - 5 = 3!
    # So e0 = 4 closes iff rad(g_unram)^3 * s_out < C_K * q0^(3 - delta) with delta > 0!
    print("\n     Subcase audit for omega(d) = 3, e0 = 4, 1 < g_unram (budget = q0^3):")
    subcases_e4 = [
        ("rad(g_unram)=q1, s_out<=q2, e1=1 (q1<q0^(1/2), q2<q0)", Fraction(3, 2) + Fraction(1)),
        ("rad(g_unram)=q1, s_out=1,   e1>=2 (q1<q0^(2/3))", Fraction(3) * Fraction(2, 3)),
        ("rad(g_unram)=q1, s_out=q2,  e1>=2 (q1<q0^(2/3), q2<q0)", Fraction(3) * Fraction(2, 3) + Fraction(1)),
        ("rad(g_unram)=q1, s_out=q2,  e1>=2,e2>=2 (q1*q2<q0, q1<q0^(1/2))", Fraction(2) * Fraction(1, 2) + Fraction(1)),
        ("rad(g_unram)=q2, s_out<=q1, q2<q0^(3/4) (e1=1,e2=1,a=1)", Fraction(3) * Fraction(3, 4) + Fraction(1, 2)),
        ("rad(g_unram)=q2, s_out=1,   e2>=2 (q2<q0^(2/3))", Fraction(3) * Fraction(2, 3)),
        ("rad(g_unram)=q2, s_out=q1,  e2=1,a=2 (q1<q0^(1/2), q2<q0)", Fraction(3) + Fraction(1, 2)),
        ("rad(g_unram)=q1*q2, s_out=1 (q1*q2<q0^(3/2))", Fraction(3) * Fraction(3, 2)),
    ]
    for desc, exp_cost in subcases_e4:
        lim_margin = Fraction(3) - exp_cost
        status = f"CLOSES (margin={lim_margin})" if lim_margin > 0 else f"FAILS (margin={lim_margin})"
        print(f"       {desc:66s} => {status}")


# ============================================================================
# TEST 3 — Non-max generator q0 < q_max (omega(d) = 3 and k >= 2)
# ============================================================================
def run_test_3() -> None:
    print("\n" + "=" * 78)
    print("TEST 3 — NON-MAX GENERATEUR q0 < q_max (omega(d) = 3 et k >= 2)")
    print("=" * 78)

    # --- 3A: Exact Fraction check for k >= 2, k + 1 <= 2*e_max ---
    print("[3A] Exact Fraction abc inequality for q_max != q0, k + 1 <= 2*e_max:")
    # 1 + (q_max - 1)*sigma(q_max^(2*e_max)) = q_max^(2*e_max + 1)
    # rad <= (q_max - 1) * (rad(d)/q_max) * q_max = (q_max - 1) * rad(d) < q_max^(k + 1).
    # By abc: q_max^(2*e_max + 1) < K(eps) * q_max^((k + 1)*(1 + eps)).
    # For k = 3, e_max >= 2, eps = 1/24:
    lhs_k3 = Fraction(5)
    rhs_k3 = Fraction(4) * (1 + Fraction(1, 24))
    margin_k3 = lhs_k3 - rhs_k3
    assert rhs_k3 == Fraction(25, 6) and margin_k3 == Fraction(5, 6)
    print(f"     k=3, e_max>=2, eps=1/24: 4*(25/24) = {rhs_k3} < 5, margin = {margin_k3}")
    print(f"       => q_max^5 < K(1/24)^6  (and rad(d)^5 < q_max^15 < K(1/24)^18 => rad(d) < M0^4)")

    print("     General k >= 2, k + 1 <= 2*e_max (so 2*e_max + 1 >= k + 2):")
    for k in range(2, 9):
        # eps_a = 1/(k+2)
        ea = Fraction(1, k + 2)
        ma = (k + 2) - (k + 1) * (1 + ea)
        assert ma == Fraction(1, k + 2)
        # eps_b = 1/(2k+4)
        eb = Fraction(1, 2 * k + 4)
        mb = (k + 2) - (k + 1) * (1 + eb)
        assert mb == Fraction(k + 3, 2 * k + 4)
        print(
            f"       k={k}: eps=1/{k+2:2d} => margin={str(ma):5s} (q_max < K^{k+2:2d}) | "
            f"eps=1/{2*k+4:2d} => margin={str(mb):6s} (q_max^{k+3} < K^{2*k+4})"
        )

    # --- 3B: Exhaustive search for 3 <= q1 < q2 < q3 <= 10000 with q3^2 + q3 + 1 = q1^a1 * q2^a2 ---
    print("\n[3B] Exhaustive search: 3 <= q1 < q2 < q3 <= 10000, q3^2 + q3 + 1 = q1^a1 * q2^a2:")
    odd_primes_10k = list(primerange(3, 10001))

    sols_single = []     # a1 = 0 or a2 = 0 (q3^2+q3+1 = q_i^a, a >= 3)
    sols_sum3_q1_3 = []  # q1 = 3, a1 + a2 = 3 (includes Pell 3*q2^2!)
    sols_pell = []       # specifically q3^2 + q3 + 1 = 3 * q2^2
    sols_sum3 = []       # a1 >= 1, a2 >= 1, a1 + a2 = 3
    sols_sum_ge4 = []    # a1 >= 1, a2 >= 1, a1 + a2 >= 4

    for q3 in odd_primes_10k:
        val = q3 * q3 + q3 + 1
        fac = factorint(val)
        primes_f = sorted(fac.keys())
        if len(primes_f) == 1:
            r = primes_f[0]
            a = fac[r]
            if r < q3:
                sols_single.append((r, q3, a))
        elif len(primes_f) == 2:
            q1, q2 = primes_f
            a1, a2 = fac[q1], fac[q2]
            if 3 <= q1 < q2 < q3:
                assert a1 + a2 >= 3, f"Impossible a1+a2<=2: {(q1, q2, q3, a1, a2)}"
                if a1 + a2 == 3:
                    sols_sum3.append((q1, q2, q3, a1, a2))
                    if q1 == 3:
                        sols_sum3_q1_3.append((q1, q2, q3, a1, a2))
                        if a1 == 1 and a2 == 2:
                            sols_pell.append((q1, q2, q3))
                else:
                    sols_sum_ge4.append((q1, q2, q3, a1, a2))

    print(f"     Single-prime power (a1=0 or a2=0, q3^2+q3+1 = r^a, r<q3): {len(sols_single)}: {sols_single}")
    print(f"     Two primes, a1+a2 = 3: {len(sols_sum3)} solutions (of which q1=3: {len(sols_sum3_q1_3)})")
    print(f"       Pell solutions q3^2 + q3 + 1 = 3 * q2^2 (q3 <= 10000): {len(sols_pell)}: {sols_pell}")
    # Also check Pell equation Y^2 - 3 X^2 = 1 for larger prime solutions up to q3 <= 10^12!
    pell_large = []
    Y, X = 2, 1
    while True:
        # Next solution of Y^2 - 3 X^2 = 1: (Y, X) -> (2Y + 3X, Y + 2X)
        Y, X = 2 * Y + 3 * X, Y + 2 * X
        if Y % 2 == 0 and X % 2 == 1:
            q2_c = Y // 2
            q3_c = (3 * X - 1) // 2
            if q3_c > 10**15:
                break
            if isprime(q2_c) and isprime(q3_c):
                assert q3_c * q3_c + q3_c + 1 == 3 * q2_c * q2_c
                pell_large.append((3, q2_c, q3_c))
    print(f"       Pell prime solutions up to q3 <= 10^15: {pell_large}")

    print(f"     Two primes, a1+a2 >= 4: {len(sols_sum_ge4)} solutions")

    # Display sample & extremes of log(q1*q2)/log(q3) for sum=3 and sum>=4
    if sols_sum3:
        s3_by_ratio = sorted(sols_sum3, key=lambda t: sp_N(log(t[0] * t[1]) / log(t[2]), 15))
        print("     a1+a2 = 3 — smallest & largest log(q1*q2)/log(q3):")
        for label, item in [("min", s3_by_ratio[0]), ("max", s3_by_ratio[-1])]:
            q1, q2, q3, a1, a2 = item
            print(f"       {label}: ({q1}, {q2}, {q3}, a1={a1}, a2={a2}), "
                  f"q1*q2={q1*q2}, q1*q2 > q3: {q1*q2 > q3}, "
                  f"log(q1*q2)/log(q3) ~ {exact_log_ratio_str(q1*q2, q3)}")
        all_sum3_gt_q3 = all(t[0] * t[1] > t[2] for t in sols_sum3)
        print(f"       ALL a1+a2=3 solutions have q1*q2 > q3? {all_sum3_gt_q3} "
              f"(proves rad > q3^3, so single-eq abc CANNOT bound a1+a2=3!)")

    if sols_sum_ge4:
        s4_by_ratio = sorted(sols_sum_ge4, key=lambda t: sp_N(log(t[0] * t[1]) / log(t[2]), 15))
        print("     a1+a2 >= 4 — first 8 and extremes:")
        for item in sols_sum_ge4[:8]:
            q1, q2, q3, a1, a2 = item
            print(f"       ({q1:3d}, {q2:4d}, {q3:4d}, a1={a1}, a2={a2}): "
                  f"q1*q2={q1*q2:5d}, q1*q2 < q3: {q1*q2 < q3}, "
                  f"log(q1*q2)/log(q3) ~ {exact_log_ratio_str(q1*q2, q3)}")
        for label, item in [("min_ratio", s4_by_ratio[0]), ("max_ratio", s4_by_ratio[-1])]:
            q1, q2, q3, a1, a2 = item
            print(f"       {label}: ({q1}, {q2}, {q3}, a1={a1}, a2={a2}), "
                  f"log(q1*q2)/log(q3) ~ {exact_log_ratio_str(q1*q2, q3)}")
        # Check how many have q1*q2 > q3 even when a1+a2 >= 4!
        s4_gt = [t for t in sols_sum_ge4 if t[0] * t[1] >= t[2]]
        print(f"       Count of a1+a2 >= 4 with q1*q2 >= q3: {len(s4_gt)} / {len(sols_sum_ge4)}")

    # --- 3C: Impose ALSO sigma(q_other^(2*e_other)) supported on {q_A, q_B} for e_other in {1, 2, 3} ---
    all_t3_triples = sols_sum3 + sols_sum_ge4
    survivors_coupled = []
    for q1, q2, q3, a1, a2 in all_t3_triples:
        # Either q0 = q2 (so q_other = q1, sigma(q1^(2e)) in <q2, q3>)
        # or q0 = q1 (so q_other = q2, sigma(q2^(2e)) in <q1, q3>).
        for q0_role, q_oth, allowed in [
            ("q0=q2", q1, {q2, q3}),
            ("q0=q1", q2, {q1, q3}),
        ]:
            for e_oth in (1, 2, 3):
                ok, fac_oth = is_supported_on(sigma_prime_pow(q_oth, 2 * e_oth), allowed)
                if ok:
                    survivors_coupled.append((q1, q2, q3, a1, a2, q0_role, q_oth, e_oth, fac_oth))

    print(f"\n[3C] Triples from [3B] ALSO satisfying sigma(q_other^(2*e_other)) in <q_A, q_B> (e_other in {{1,2,3}}):")
    print(f"     Total surviving triples (out of {len(all_t3_triples)}): {len(survivors_coupled)}")
    for row in survivors_coupled:
        q1, q2, q3, a1, a2, role, q_oth, e_oth, fac_oth = row
        print(f"       ({q1}, {q2}, {q3}) [q3^2+q3+1 = {q1}^{a1}*{q2}^{a2}] | {role}, "
              f"sigma({q_oth}^{2*e_oth}) = {fac_oth}")


# ============================================================================
# TEST 4 — descartesSpoof (IMP-02) & elementary proof of 3 < K(1/N)
# ============================================================================
def run_test_4() -> None:
    print("\n" + "=" * 78)
    print("TEST 4 — descartesSpoof (IMP-02) & CONSTANTE ELEMENTAIRE 3 < K(1/N)")
    print("=" * 78)

    # --- 4A: descartesSpoof verification ---
    p_sp = 22021
    m_sp = 3003
    n_sp = p_sp * m_sp * m_sp
    d_sp = 819
    assert n_sp == 198585576189
    assert p_sp == 19 * 19 * 61 and not isprime(p_sp)
    assert m_sp == 3 * 7 * 11 * 13
    assert d_sp == 3 * 3 * 7 * 13
    sig_m2 = (
        sigma_prime_pow(3, 2)
        * sigma_prime_pow(7, 2)
        * sigma_prime_pow(11, 2)
        * sigma_prime_pow(13, 2)
    )
    assert sig_m2 == p_sp * d_sp
    rad_d = 3 * 7 * 13
    assert rad_d == 273
    print("[4A] descartesSpoof exact audit:")
    print(f"     n = {n_sp} = {p_sp} * {m_sp}^2, p_spoof = {p_sp} = {factorint(p_sp)} (COMPOSITE)")
    print(f"     d = {d_sp} = {factorint(d_sp)}, omega(d) = 3, rad(d) = {rad_d} < 345")
    print(f"     Prime-power sigmas of m = 3*7*11*13:")
    for q in (3, 7, 11, 13):
        s = sigma_prime_pow(q, 2)
        print(f"       sigma({q:2d}^2) = {s:3d} = {factorint(s)}")
    print(f"     Check Test 1A on q1=3, e1=1: sigma(3^2) = 13 = q_max (CONSISTENT with 1A!)")
    print(f"     Check Test 1B on q2=7, e2=1: sigma(7^2) = 57 = 3 * 19 (19 divides p_spoof, NOT d)")
    print(f"     Check why T11 separates descartesSpoof: p_spoof = 19^2*61 is composite => NO unique")
    print(f"     prime Euler generator q0 (both 7, 11, 13 contribute to p_spoof), AND e_q = 1 for all q,")
    print(f"     AND rad(d) = 273 < 345, m0 = 3003 < 3315, d = 819 < 10989227.")

    # --- 4B: Exact integer verification of 3 < K(1/N) via 3 + 125 = 128 ---
    print("\n[4B] Exact integer proof of c < K(1/N) via abc triple 3 + 5^3 = 2^7 (rad = 30):")
    # 128 < K(1/N) * 30^(1 + 1/N)
    # => c < K(1/N) follows from (c * 30)^N * 30 < 128^N!
    min_N_3_exact = None
    min_N_3_simple = None  # 30 * 3^N < 4^N (since 90/128 = 45/64 < 3/4)
    min_N_4_exact = None
    for N_val in range(1, 100):
        if min_N_3_exact is None and (90**N_val) * 30 < 128**N_val:
            min_N_3_exact = N_val
        if min_N_3_simple is None and 30 * (3**N_val) < 4**N_val:
            min_N_3_simple = N_val
        if min_N_4_exact is None and (120**N_val) * 30 < 128**N_val:
            min_N_4_exact = N_val

    print(f"     Exact (45^N * 30 < 64^N)   => 3 < K(1/N) for ALL N >= {min_N_3_exact}")
    print(f"       Check N={min_N_3_exact-1}: 45^{min_N_3_exact-1}*30 = {45**(min_N_3_exact-1)*30} vs 64^{min_N_3_exact-1} = {64**(min_N_3_exact-1)}")
    print(f"       Check N={min_N_3_exact}:  45^{min_N_3_exact}*30 = {45**min_N_3_exact*30} <  64^{min_N_3_exact} = {64**min_N_3_exact}")
    print(f"     Simple (30 * 3^N < 4^N)    => 3 < K(1/N) for ALL N >= {min_N_3_simple}")
    print(f"       Check N={min_N_3_simple-1}: 30*3^{min_N_3_simple-1} = {30*3**(min_N_3_simple-1)} vs 4^{min_N_3_simple-1} = {4**(min_N_3_simple-1)}")
    print(f"       Check N={min_N_3_simple}: 30*3^{min_N_3_simple} = {30*3**min_N_3_simple} <  4^{min_N_3_simple} = {4**min_N_3_simple}")
    print(f"     Exact (15^N * 30 < 16^N)   => 4 < K(1/N) for ALL N >= {min_N_4_exact}")

    # Bonus: check 1 + 2*3^7 = 5^4*7 (1 + 4374 = 4375, rad = 210) for 10 < K(1/N)
    min_N_10 = next(N for N in range(1, 100) if (2100**N) * 210 < 4375**N)
    print(f"     Bonus triple 1 + 2*3^7 = 5^4*7 (rad=210) => 10 < K(1/N) for ALL N >= {min_N_10}")

    # Verify explicitly on target N values
    target_Ns = [10, 12, 24, 28, 30, 36, 48, 60, 66, 72, 96]
    print("     Target N checks (exact int):")
    for N_val in target_Ns:
        ok_exact = (45**N_val) * 30 < 64**N_val
        ok_simple = 30 * (3**N_val) < 4**N_val
        ok_four = (15**N_val) * 30 < 16**N_val
        print(f"       N={N_val:2d}: 3<K(exact)={ok_exact}, 3<K(30*3^N<4^N)={ok_simple}, 4<K(exact)={ok_four}")


def main() -> None:
    t0 = time.perf_counter()
    run_test_1()
    run_test_2()
    run_test_3()
    run_test_4()
    dt = time.perf_counter() - t0
    print("\n" + "=" * 78)
    print(f"COMPLETED ALL TESTS IN EXACT ARITHMETIC in {dt:.3f} s")
    print("=" * 78)


if __name__ == "__main__":
    main()
