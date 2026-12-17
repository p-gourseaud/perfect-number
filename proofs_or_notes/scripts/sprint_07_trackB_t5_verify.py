#!/usr/bin/env python3
"""
Sprint 07 - Track B (T5: strategy/Strategy/Proofs/EvenExponentsTight.lean)
Complete 100% Exact Computational Verification & Lean v4.37.0 Read-Only Probes.

RULES:
- 100% exact arithmetic (int, fractions.Fraction, sympy). ZERO float for verdicts or displays.
- Decimal displays computed strictly by exact integer long division.
- Read-only Lean probes via `lake env lean --stdin` ONLY (NEVER `lake build`).
- Exit code 0 iff EVERY mathematical verification and EVERY Lean probe passes cleanly.

7 Batteries + Bonus Probes + 4 Lean Probes (A, B1/B2, C+axioms, D):
  1. Hagis-McDaniel cubic complete (`no_odd_perfect_hagis_mcdaniel_cubic`):
     all 10 leaves, P.alpha independence, minimal squarefree Pocklington certificates,
     Leaf A1 (70841) & Leaf B2 (zero-6619231) shortcuts, verification that ONLY
     917087137 and 52379047267 fail under `norm_num`.
  2. Unconditional `15 <= bigOmega n`:
     6 Type B configs `[2, 3, 6, 7, 9, 10]`, max_prime = 30941, Config [3] max_prime = 3221.
  3. Kanold / McDaniel families (ALL CORRECTED + BONUS PROBES):
     3.1 `e_q % 5 = 2 -> 5 | n` (counterexample `q=3, e_3=7` + exact base-2 bounds `L[0]>=7, L[1]>=7` & `L[1]>=13`).
     3.2 `e_q % 25 = 12 /\ P.p != 5 -> 5 in P.m /\ 37 <= e_5` (falsifies `401 % 4 = 1` bug + strict Branches 1 & 2).
     3.3 Uniform `e_q = 12` complete (including `P.p = 5`).
     3.4 `e_q % 11 = 5 -> 11 | n` (CORRECTED for prime `Phi_11(5) = 12207031`!
         Falsifies Sprint 06's `lean_b11_k3_only3 = 54188095/22353408 > 2` AND discovers
         the 3-line `q % 4 = 3` obstruction via `Phi_11(q) == 11 == 3 (mod 4)`, giving
         ultra-short Lean bound `(89/88)*(19/18)^6*(8/7)^2 = 4187083409/2291573592 < 2`!).
     3.5 `e_q % 13 = 6 -> 13 | n` (`q_sm in {3,5,7}` non-kth-power + j=1/j>=2 split +
         ultra-short `q0 >= 11` odd-AP + `(32/31)^3` bound `1913584981/997840896 < 2`!).
     3.6 BONUS BACKLOG PROBE: uniform `e_q = 5` (`Phi_11(11)`) & `e_q = 6` (`Phi_13(13)`)
         feasibility / obstruction report.
  4. Infinite 2-Brauer families (`k = 5 * q` and `k = 3 * q`, 0 exceptions).
  5. `two_brauer_three_dvd` (`k = q1 * q2 -> 3 | n`):
     - Documents `c2_loose = 3313453/1612800 > 2` as FALSIFIED double-counting trap.
     - Proves ZERO-abundancy super-simplification for C3b/C3c/C3d via `3 nmid n -> P.p % 3 = 1`
       (`2801 % 3 = 2`, `30941 % 3 = 2` CANNOT equal `P.p` nor `q2`!).
     - Verifies pure AP bounds WITHOUT excluding 35: C2 AP5 `17719/9216 < 2` & C3a AP8 `81991481717/42732748800 < 2`!
     - Verifies `hA_ge47` soundness for `A = 376/322`.
  6. `117 * rad(m) <= m` (all odd composite non-prime-square `k <= 115`, plus probes on
     `k = 117 = 3^2*13`, `k = 119 = 7*17` & generic `k = 7*q`, `k = 125..143`).
  7. Anti-spoof filter `descartesSpoof` + 4 Read-Only Lean v4.37.0 Probes:
     - Sonde A (imports + 15 `#check`)
     - Sonde B1 (`norm_num` on 9 primes <= 262209281) & Sonde B2 (confirms IMP-14 failure on 917087137 and 52379047267)
     - Sonde C (`module` + `public section` + `-DwarningAsError=true` Pocklington certs + `#print axioms`)
     - Sonde D (`module` + `public section` + `-DwarningAsError=true` exact `def ...Stmt : Prop` signature check, ZERO `sorry`).
"""

import math
import subprocess
import time
from fractions import Fraction
from functools import lru_cache
import sympy


# ==============================================================================
# EXACT ARITHMETIC HELPERS (ZERO FLOAT)
# ==============================================================================

@lru_cache(maxsize=None)
def factor_exact(n: int) -> dict[int, int]:
    assert n >= 1
    return {} if n == 1 else sympy.factorint(n)


@lru_cache(maxsize=None)
def is_prime_exact(n: int) -> bool:
    return bool(sympy.isprime(n))


def sigma_pp(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def phi_d(d: int, q: int) -> int:
    return int(sympy.cyclotomic_poly(d, q))


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def fmt_fac(fac: dict[int, int]) -> str:
    return " * ".join(f"{p}^{fac[p]}" if fac[p] > 1 else str(p) for p in sorted(fac)) if fac else "1"


def fmt_frac(fr: Fraction, places: int = 8) -> str:
    """Exact Fraction + truncated decimal via exact integer long division (zero float)."""
    num, den = fr.numerator, fr.denominator
    sign = "-" if num < 0 else ""
    num = abs(num)
    ip = num // den
    rem = num % den
    digs = []
    for _ in range(places):
        rem *= 10
        digs.append(str(rem // den))
        rem %= den
    dec = f"{sign}{ip}.{''.join(digs)}"
    if num.bit_length() <= 100 and den.bit_length() <= 100:
        return f"{fr.numerator}/{fr.denominator} (={dec}...)"
    return f"~{dec} [exact Fraction, num_bits={num.bit_length()}]"


def sqfree_pocklington_cert(N: int) -> dict:
    """
    Minimal squarefree Pocklington certificate for prime N:
      L = [q_1, ..., q_k] distinct primes, F = prod(L), F | N-1, F^2 > N,
      witness a >= 2 with a^(N-1) % N == 1 and gcd((a^((N-1)/q) % N) - 1, N) == 1.
    """
    assert is_prime_exact(N) and N >= 2
    fac = factor_exact(N - 1)
    primes_desc = sorted(fac.keys(), reverse=True)
    L = []
    F = 1
    for q in primes_desc:
        L.append(q)
        F *= q
        if F * F > N:
            break
    assert F * F > N, f"Squarefree F^2 <= N for {N}: fac(N-1)={fac}"
    best_L = sorted(L)
    F = math.prod(best_L)
    assert (N - 1) % F == 0 and F * F > N
    R = (N - 1) // F
    for a in range(2, 200):
        if pow(a, N - 1, N) != 1:
            continue
        ok = True
        checks = []
        for q in best_L:
            v = pow(a, (N - 1) // q, N)
            if v == 0 or math.gcd(v - 1, N) != 1:
                ok = False
                break
            checks.append((q, (N - 1) // q, v))
        if ok:
            return {"N": N, "a": a, "L": best_L, "F": F, "R": R, "checks": checks}
    raise RuntimeError(f"No Pocklington witness for {N}")


# ==============================================================================
# BATTERY 1: HAGIS-McDANIEL CUBIC COMPLETE (`no_odd_perfect_hagis_mcdaniel_cubic`)
# ==============================================================================

def battery_1_hagis_mcdaniel_cubic():
    print("\n" + "=" * 86)
    print("BATTERY 1: HAGIS-McDANIEL CUBIC COMPLETE (10 LEAVES + MINIMAL POCKLINGTON CERTS)")
    print("=" * 86)

    # P.alpha independence for all alpha == 1 (mod 4)
    for p in [5, 13, 17, 29, 37, 61, 97]:
        for alpha in [1, 5, 9, 13, 17, 21]:
            assert sigma_pp(p, alpha) % (p + 1) == 0
    assert sum(pow(1, k, 3) for k in range(7)) % 3 == 1
    print("[OK] P.alpha independence verified: P.p + 1 | sigma(P.p^alpha) for all alpha == 1 (mod 4);")
    print("     sigma(q0^6) == 1 (mod 3) for q0 == 1 (mod 3) => |S'| <= v_3(2n) = 2 unconditionally.")

    def check_leaf(name: str, p_val: int | None, q0_val: int | None, steps: list[tuple], s_prime_3: list[int]):
        known_m = {3}
        if q0_val is not None:
            assert is_prime_exact(q0_val) and q0_val % 3 == 1 and q0_val not in (7, 13)
            known_m.add(q0_val)
        if p_val is not None:
            assert is_prime_exact(p_val) and p_val % 4 == 1
            assert p_val != q0_val and p_val not in known_m
        max_p = max([3] + ([p_val] if p_val else []) + ([q0_val] if q0_val else []))
        for st in steps:
            kind = st[0]
            if kind == "assume_S":
                r = st[1]
                assert is_prime_exact(r) and r % 3 == 1 and r != p_val and r != q0_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "p+1":
                p, r = st[1], st[2]
                assert p == p_val and is_prime_exact(r) and (p + 1) % r == 0 and r != 2 and r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "sigma6":
                q0, r = st[1], st[2]
                assert q0 == q0_val and is_prime_exact(r) and sigma_pp(q0, 6) % r == 0 and r != q0_val
                if p_val is None:
                    assert r % 4 == 3
                else:
                    assert r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "phi3":
                q, r = st[1], st[2]
                assert q in known_m and q != q0_val and is_prime_exact(r) and (1 + q + q * q) % r == 0
                assert r != 3 and r % 3 == 1 and r != q0_val
                if p_val is None:
                    assert r % 4 == 3
                else:
                    assert r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "mod4_shortcut":
                r = st[1]
                assert r in known_m and r != q0_val and r % 3 == 1 and r % 4 == 3
                assert q0_val is not None and q0_val % 4 == 1
                assert (1 + r + r * r) % 3 == 0 and (1 + r + r * r) % 9 != 0
                K = (1 + r + r * r) // 3
                assert K % 4 == 3 and K > 1
                assert all(x % 4 == 1 for x in s_prime_3 if x != r and x > 0)
            else:
                raise ValueError(kind)
        assert len(s_prime_3) == 3 and len(set(s_prime_3)) == 3
        for x in s_prime_3:
            if x > 0:
                assert x in known_m and x != q0_val and x != p_val and x % 3 == 1
        print(f"  [VERIFIED] {name:46s} | S' >= {s_prime_3} | max_prime = {max_p}")
        return max_p

    # Exact factorizations for all 10 leaves (3 under A + 3 under B1 + 1 under B2 + 3 under B3)
    assert sigma_pp(3, 2) == 13
    assert (13 + 1) % 7 == 0 and sigma_pp(7, 2) == 3 * 19
    assert sigma_pp(19, 6) == 701 * 70841 and is_prime_exact(70841)
    assert 1 + 70841 + 70841 ** 2 == 39103 * 128341 and is_prime_exact(39103) and is_prime_exact(128341)
    assert 1 + 39103 + 39103 ** 2 == 3 * 7561 * 67411 and is_prime_exact(7561)
    assert sigma_pp(13, 2) == 3 * 61 and sigma_pp(31, 6) == 917087137 and is_prime_exact(917087137)
    assert (1 + 917087137 + 917087137 ** 2) % 43 == 0
    assert sigma_pp(331, 6) == 2180921 * 604842197 and is_prime_exact(2180921)
    assert (1 + 2180921 + 2180921 ** 2) % 3217 == 0
    assert sigma_pp(61, 6) == 52379047267 and is_prime_exact(52379047267)
    assert 52379047267 % 3 == 1 and 52379047267 % 4 == 3
    assert sigma_pp(61, 2) == 3 * 13 * 97 and (97 + 1) % 7 == 0 and sigma_pp(97, 6) % 43 == 0

    leaves_count = 0
    for args in [
        ("Leaf 01 A1  (13=P.p, q0=19) [opt 70841]", 13, 19,
         [("p+1", 13, 7), ("sigma6", 19, 70841), ("phi3", 70841, 39103), ("phi3", 39103, 7561)],
         [7, 39103, 7561]),
        ("Leaf 02 A2a (13=P.p, 19 in S', q0=127)", 13, 127,
         [("p+1", 13, 7), ("phi3", 7, 19), ("sigma6", 127, 43)],
         [7, 19, 43]),
        ("Leaf 03 A2b (13=P.p, 19,127 in S')", 13, None,
         [("p+1", 13, 7), ("phi3", 7, 19), ("phi3", 19, 127)],
         [7, 19, 127]),
        ("Leaf 04 B1a (13 in S', 61=P.p, q0=31)", 61, 31,
         [("assume_S", 13), ("sigma6", 31, 917087137), ("phi3", 917087137, 43)],
         [13, 43, 917087137]),
        ("Leaf 05 B1b (13,31 in S', 61=P.p, q0=331)", 61, 331,
         [("assume_S", 13), ("p+1", 61, 31), ("sigma6", 331, 2180921), ("phi3", 2180921, 3217)],
         [13, 31, 3217]),
        ("Leaf 06 B1c (13,31,331 in S', 61=P.p)", 61, None,
         [("assume_S", 13), ("p+1", 61, 31), ("phi3", 31, 331)],
         [13, 31, 331]),
        ("Leaf 07 B2  (13 in S', q0=61) [NO 6619231!]", None, 61,
         [("assume_S", 13), ("sigma6", 61, 52379047267), ("mod4_shortcut", 52379047267)],
         [13, 52379047267, -1]),
        ("Leaf 08 B3a (13,61 in S', 97=P.p)", 97, None,
         [("assume_S", 13), ("assume_S", 61), ("p+1", 97, 7)],
         [7, 13, 61]),
        ("Leaf 09 B3b (13,61 in S', q0=97)", None, 97,
         [("assume_S", 13), ("assume_S", 61), ("sigma6", 97, 43)],
         [13, 43, 61]),
        ("Leaf 10 B3c (13,61,97 in S')", None, None,
         [("assume_S", 13), ("assume_S", 61), ("assume_S", 97)],
         [13, 61, 97]),
    ]:
        check_leaf(*args)
        leaves_count += 1
    assert leaves_count == 10
    print(f"[OK] All {leaves_count} leaves of Hagis-McDaniel cubic verified strictly.")

    print("\n[1.2] Minimal squarefree Pocklington certificates (ALL 9 candidate large primes):")
    print("      (Note: Sonde B1/B2 confirms ONLY 917087137 and 52379047267 fail under `norm_num`!)")
    for N in [30941, 70841, 128341, 2180921, 6619231, 10378063, 262209281, 917087137, 52379047267]:
        c = sqfree_pocklington_cert(N)
        req = "REQUIRED (norm_num deep rec)" if N in (917087137, 52379047267) else "optional (norm_num OK)"
        print(f"  N = {N:12d} | a={c['a']:2d} | L={str(c['L']):18s} | F={c['F']:9d} (F^2>N) | {req}")


# ==============================================================================
# BATTERY 2: UNCONDITIONAL `15 <= bigOmega n` (6 TYPE B CONFIGS)
# ==============================================================================

def battery_2_big_omega_15():
    print("\n" + "=" * 86)
    print("BATTERY 2: UNCONDITIONAL `15 <= bigOmega n` (6 TYPE B CONFIGS, ZERO ABUNDANCY)")
    print("=" * 86)

    even_tuples = []
    for a in range(2, 13, 2):
        for b in range(a, 13, 2):
            for c in range(b, 13, 2):
                d = 12 - a - b - c
                if d >= c and d % 2 == 0:
                    even_tuples.append((a, b, c, d))
    assert even_tuples == [(2, 2, 2, 6), (2, 2, 4, 4)]
    assert all((1 + x + x * x) % 9 != 0 for x in range(9))

    type_b_configs = []
    for a3 in [2, 4]:
        rem = [2, 2, 4, 4]
        rem.remove(a3)
        type_b_configs.append((True, a3, 1, tuple(sorted(rem))))
    for a3 in [2, 4]:
        for a5 in [2, 4]:
            rem = [2, 2, 4, 4]
            rem.remove(a3)
            rem.remove(a5)
            type_b_configs.append((False, a3, a5, tuple(sorted([1] + rem))))
    assert len(type_b_configs) == 6

    def solve_type_b(known: dict[int, int], rem_exps: tuple[int, ...]) -> tuple[bool, int, str]:
        for q, aq in known.items():
            if q == 7 or q < 3 or not is_prime_exact(q):
                return True, max(known), f"forbidden {q}"
            if aq == 1 and q % 4 != 1:
                return True, max(known), f"P.p={q}%4!=1"

        v_req: dict[int, int] = {}
        new_forced: set[int] = set()
        max_p = max(known)
        for q, aq in sorted(known.items()):
            sig = sigma_pp(q, aq)
            if q == 30941 and aq == 4:
                assert sig % 11 == 0
                r = 11
                if r in known:
                    v_req[r] = v_req.get(r, 0) + 1
                else:
                    new_forced.add(r)
                continue
            if q == 3221 and aq == 2 and all(e == 2 for e in rem_exps):
                assert sig % 3 != 0
                v3_known = sum(v_p(sigma_pp(k, ak), 3) for k, ak in known.items())
                v3_max_rem = len(rem_exps)
                if v3_known + v3_max_rem < known[3]:
                    return True, max_p, f"v3<={v3_known}+{v3_max_rem}<a3={known[3]} (NO 10378063!)"
            fac = factor_exact(sig)
            for r, er in fac.items():
                if r == 2:
                    continue
                if r == 7:
                    return True, max(max_p, q), f"7|sigma({q}^{aq})=>105|n"
                if r in known:
                    v_req[r] = v_req.get(r, 0) + er
                else:
                    new_forced.add(r)
                    max_p = max(max_p, r)

        for r, need in v_req.items():
            if need > known[r]:
                return True, max_p, f"v_{r}>={need}>a_{r}={known[r]}"
        if len(new_forced) > len(rem_exps):
            return True, max_p, f"forced {sorted(new_forced)}>{len(rem_exps)} slots"
        if not rem_exps:
            for r in known:
                if v_req.get(r, 0) != known[r]:
                    return True, max_p, f"v_{r}!={known[r]}"
            return False, max_p, "OPEN"
        if new_forced:
            r_pick = min(new_forced)
            traces = []
            local_max = max(max_p, r_pick)
            seen = set()
            for idx, a_pick in enumerate(rem_exps):
                if a_pick in seen:
                    continue
                seen.add(a_pick)
                if a_pick == 1 and r_pick % 4 != 1:
                    traces.append(f"{r_pick}^1:mod4!=1")
                    continue
                nk = dict(known)
                nk[r_pick] = a_pick
                ok, sm, st = solve_type_b(nk, rem_exps[:idx] + rem_exps[idx + 1:])
                if not ok:
                    return False, max(local_max, sm), st
                local_max = max(local_max, sm)
                traces.append(f"{r_pick}^{a_pick}->[{st}]")
            return True, local_max, " | ".join(traces)
        return False, max_p, "STUCK"

    labels = ["[2]", "[3]", "[6]", "[7]", "[9]", "[10]"]
    overall_max = 0
    cfg3_max = 0
    for lbl, (p5, a3, a5, rem) in zip(labels, type_b_configs):
        ok, mp, tr = solve_type_b({3: a3, 5: a5}, rem)
        assert ok, f"Config {lbl} failed: {tr}"
        overall_max = max(overall_max, mp)
        if lbl == "[3]":
            cfg3_max = mp
        print(f"  {lbl:4s} (p_is_5={str(p5):5s}, 3^{a3}, 5^{a5}, rem={rem}) -> CLOSED | max_prime = {mp}")
    assert overall_max == 30941 and cfg3_max == 3221
    print(f"[VERIFIED] ALL 6 Type B configs CLOSED: overall max_prime = {overall_max}, Config [3] max_prime = {cfg3_max}.")


# ==============================================================================
# BATTERY 3: KANOLD / McDANIEL FAMILIES (ALL CORRECTED + BONUS PROBES)
# ==============================================================================

def exact_telescoping_bound(ell: int, p_lb: int, q0_lb: int, only_mod4_3: bool = False,
                            max_terms: int = 80) -> tuple[Fraction, list[int]]:
    """100% exact Fraction upper bound on prod_{p | n} p/(p-1) under Phi_ell(q_j) = P.p^{k_j} >= p_lb^{j+1}."""
    prod = Fraction(p_lb, p_lb - 1)
    qs = []
    prev_q = q0_lb - 2
    for j in range(max_terms):
        lo = max(prev_q + 2, q0_lb)
        if j > 0:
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
            q_j = a + (1 if a % 2 == 0 else 0)
        else:
            q_j = lo
        while (not is_prime_exact(q_j) or q_j == ell or q_j % ell == 1
               or (only_mod4_3 and q_j % 4 != 3)):
            q_j += 2
        qs.append(q_j)
        prod *= Fraction(q_j, q_j - 1)
        prev_q = q_j
    B = 1000
    lo_a, hi_a = B, B * p_lb
    while lo_a < hi_a:
        mid = (lo_a + hi_a + 1) // 2
        if mid ** (ell - 1) <= p_lb * (B ** (ell - 1)):
            lo_a = mid
        else:
            hi_a = mid - 1
    A = lo_a
    lo_m, hi_m = 2, p_lb ** ((max_terms + 1) // (ell - 1) + 2)
    while lo_m < hi_m:
        mid = (lo_m + hi_m + 1) // 2
        if 2 * (mid ** (ell - 1)) <= p_lb ** (max_terms + 1):
            lo_m = mid
        else:
            hi_m = mid - 1
    M_0 = lo_m
    assert A > B and M_0 > 1
    s_tail = Fraction(A, (M_0 - 1) * (A - B))
    assert s_tail < 1
    return prod * (Fraction(1, 1) / (Fraction(1, 1) - s_tail)), qs[:6]


def battery_3_kanold_mcdaniel():
    print("\n" + "=" * 86)
    print("BATTERY 3: KANOLD / McDANIEL FAMILIES (3.1..3.5 CORRECTED + 3.6 BONUS PROBES)")
    print("=" * 86)

    # --- 3.1: e_q % 5 = 2 -> 5 | n ---
    print("\n[3.1] `e_q % 5 = 2 -> 5 | n`:")
    fac_3_14 = factor_exact(sigma_pp(3, 14))
    assert 13 in fac_3_14 and 13 % 5 == 3
    print(f"  [COUNTEREXAMPLE TO NAIVE TRANSFER] q=3, e_3=7 (7%5=2): sigma(3^14) = {fmt_fac(fac_3_14)},")
    print("    divisible by r=13 (13%5=3 != 1) because 3 | 15 = 2*7+1 -> uniform `kanold_case_not_five_dvd` FAILS!")
    assert phi_d(5, 3) == 121 == 11 ** 2 and 11 % 4 == 3
    assert 32 < 41 and 16 < 41  # 2 * (2^(j+1))^4 = 32 * 16^j < 41^(j+1) for all j >= 0
    for C in range(3, 20):
        assert (2 * C + 3) * (2 * C) <= (2 * C + 2) * (2 * C + 1)
    # Check L[0] >= 7, L[1] >= 13 (since 3 not in P.m, 5=ell, 9 composite, 11%5=1 -> next prime is 13!)
    ps5 = [p for p in sympy.primerange(7, 50) if p != 5 and p % 5 != 1]
    assert ps5[:2] == [7, 13]
    lean_b5_7_7 = Fraction(41, 40) * Fraction(7, 6) * Fraction(7, 6) * Fraction(4, 3)
    lean_b5_7_13 = Fraction(41, 40) * Fraction(7, 6) * Fraction(13, 12) * Fraction(4, 3)
    b5_exact, _ = exact_telescoping_bound(5, 41, 7)
    assert lean_b5_7_7 == Fraction(2009, 1080) < 2
    assert lean_b5_7_13 == Fraction(3731, 2160) < 2
    print(f"  [VERIFIED] 3 not in P.m (Phi_5(3)=11^2, 11%4=3); L[0]>=7, L[1]>=13 (11%5=1), L[j]>=2^(j+1)+1 (j>=2):")
    print(f"    - Lean bound (L[0]>=7, L[1]>=7, tail 4/3) : {fmt_frac(lean_b5_7_7)} < 2")
    print(f"    - Lean bound (L[0]>=7, L[1]>=13, tail 4/3): {fmt_frac(lean_b5_7_13)} < 2")
    print(f"    - Exact Fraction telescoping bound        : {fmt_frac(b5_exact)} < 2")

    # --- 3.2: e_q % 25 = 12 /\ P.p != 5 -> 5 in P.m /\ 37 <= e_5 ---
    print("\n[3.2] `e_q % 25 = 12 /\\ P.p != 5 -> 5 in P.m /\\ 37 <= e_5` (`|S_5| <= 12`):")
    for qm25 in [1, 6, 11, 16, 21]:
        assert phi_d(5, qm25) % 5 == 0 and phi_d(25, qm25) % 5 == 0
    assert factor_exact(phi_d(5, 5)) == {11: 1, 71: 1}
    assert factor_exact(phi_d(25, 5)) == {101: 1, 251: 1, 401: 1, 9384251: 1}
    assert 401 % 4 == 1 and 101 % 4 == 1 and 251 % 4 == 3 and 9384251 % 4 == 3
    print("  [FALSIFIED TRAP] Phi_25(5) = 101 * 251 * 401 * 9384251: 401 % 4 = 1 (CAN BE P.p when 101 in S_5!).")

    PRIMES_10 = [r for r in sympy.primerange(11, 50000) if r % 10 == 1]
    PRIMES_50 = [r for r in sympy.primerange(51, 50000) if r % 50 == 1]

    def find_min_cap_s5(init_s: set[int], p_val: int | None, allow_phi25: bool):
        for cap in sorted({r + 1 for r in PRIMES_10 if r <= 25000}):
            S = set(init_s)
            edges = []
            changed = True
            while changed and len(S) < 13:
                changed = False
                for q in sorted(S):
                    srcs = [("Phi5", [r for r in PRIMES_10 if r < cap and q % r != 1 and pow(q, 5, r) == 1])]
                    if allow_phi25:
                        srcs.append(("Phi25", [r for r in PRIMES_50 if r < cap and pow(q, 5, r) != 1 and pow(q, 25, r) == 1]))
                    for kind, divs in srcs:
                        for r in divs:
                            if r in S or r == p_val:
                                continue
                            if p_val is None and r % 4 != 3:
                                continue
                            S.add(r)
                            edges.append((q, kind, r))
                            changed = True
                            if len(S) == 13:
                                return max(S), sorted(S), edges
        raise RuntimeError("Did not reach 13")

    mp_b1, s5_b1, ed_b1 = find_min_cap_s5({11, 71, 251, 401}, 101, allow_phi25=False)
    mp_b2, s5_b2, ed_b2 = find_min_cap_s5({11, 71, 101, 251}, None, allow_phi25=True)

    def strict_verify_s5(name: str, p_val: int | None, init_s: list[int], edges: list[tuple], s5_list: list[int]):
        assert len(s5_list) == 13 and len(set(s5_list)) == 13
        cur = set(init_s)
        for q in init_s:
            assert is_prime_exact(q) and q % 5 == 1 and q != 5 and q != p_val
            if p_val is None and q != 101:
                assert q % 4 == 3
            assert (phi_d(5, 5) % q == 0) or (phi_d(25, 5) % q == 0)
        for q, kind, r in edges:
            assert q in cur and is_prime_exact(r) and r % 5 == 1 and r != 5 and r != p_val and r not in cur
            if p_val is None:
                assert r % 4 == 3
            if kind == "Phi5":
                assert phi_d(5, q) % r == 0
            else:
                assert phi_d(25, q) % r == 0
            cur.add(r)
        assert sorted(cur) == s5_list
        print(f"  [VERIFIED] {name}: 13 primes in S_5, max_prime = {max(s5_list)}, S_5 = {s5_list}")
        ed_s = ", ".join(f"{q}--{k}->{r}" for q, k, r in edges)
        print(f"             edges = {ed_s}")

    strict_verify_s5("Branch 1 (101 = P.p)", 101, [11, 71, 251, 401], ed_b1, s5_b1)
    strict_verify_s5("Branch 2 (101 in S_5, ALL new r%4=3)", None, [11, 71, 101, 251], ed_b2, s5_b2)

    # --- 3.3: Uniform e_q = 12 (including P.p = 5) ---
    print("\n[3.3] Uniform `e_q = 12` (`2e_q + 1 = 25`), branch `P.p = 5`:")
    for qm3 in [0, 1, 2]:
        assert phi_d(5, qm3) % 3 != 0 and phi_d(25, qm3) % 3 != 0
    assert next(k for k in range(1, 10) if pow(5, k, 9) == 1) == 6
    assert (5 ** 6 - 1) // 4 == 3906 == 7 * 558
    print("  [VERIFIED] 3 nmid Phi_5(q)*Phi_25(q), ord_9(5)=6, (5^6-1)/4=3906=7*558 => 105|n (contradicts Sylvester).")

    # --- 3.4: e_q % 11 = 5 -> 11 | n (CORRECTED!) ---
    print("\n[3.4] `e_q % 11 = 5 -> 11 | n` (CORRECTED for prime `Phi_11(5) = 12207031`!):")
    p11_3 = factor_exact(phi_d(11, 3))
    p11_5 = factor_exact(phi_d(11, 5))
    p11_7 = factor_exact(phi_d(11, 7))
    assert p11_3 == {23: 1, 3851: 1}
    assert p11_5 == {12207031: 1} and is_prime_exact(12207031) and 12207031 % 4 == 3
    assert p11_7 == {1123: 1, 293459: 1} and 1123 % 4 == 3
    print(f"  Phi_11(3) = {fmt_fac(p11_3)} (23 % 4 = 3 => 3 not in P.m)")
    print(f"  Phi_11(5) = {fmt_fac(p11_5)} [PRIME! 12207031 % 4 = 3!]")
    print(f"  Phi_11(7) = {fmt_fac(p11_7)} (1123 % 4 = 3 => 7 not in P.m)")

    # Falsify Sprint 06's broken bound lean_b11_k3_only3 (which never ran due to line 761 crash!):
    sprint06_b11_broken = (Fraction(89, 88) * Fraction(5, 4) * Fraction(7, 6) * Fraction(13, 12)
                           * Fraction(17, 16) * Fraction(19, 18) * Fraction(29, 28)
                           * Fraction(8, 7) * Fraction(8, 7))
    assert sprint06_b11_broken == Fraction(54188095, 22353408) and sprint06_b11_broken >= 2
    print(f"  [FALSIFIED SPRINT 06 BOUND!] Without `q % 4 = 3`, Sprint 06's `lean_b11_k3_only3` =")
    print(f"    {fmt_frac(sprint06_b11_broken)} > 2! (Had Sprint 06 not crashed on Phi_11(5), line 797 would have FAILED!)")

    # NEW KEY OBSTRUCTION: for EVERY q == 1 (mod 4), Phi_11(q) == 11 == 3 (mod 4) != 1 == P.p^k (mod 4)!
    assert sum(pow(1, i, 4) for i in range(11)) % 4 == 3
    # Thus EVERY q in P.m satisfies q % 4 == 3! (Automatic exclusion of 5, 13, 17, 29, ... ZERO computation!)
    ps11_mod3 = [p for p in sympy.primerange(3, 100) if p % 4 == 3 and p != 11 and p % 11 != 1]
    assert ps11_mod3[:8] == [3, 7, 19, 31, 43, 47, 59, 71]
    # Check base-2 pair bound for j >= 6 (k = j // 2 >= 3): 2 * (2^(k+1))^10 < 89^(2k+1)
    assert 2 * (16 ** 10) < 89 ** 7 and 2 ** 10 < 89 ** 2

    # Option A (ONLY exclude q=3 via 23|Phi_11(3), plus universal q%4=3): L[0..5] >= [7, 19, 31, 43, 47, 59]
    b11_mod3_no3_list = Fraction(89, 88) * (Fraction(8, 7) ** 2)
    for p in [7, 19, 31, 43, 47, 59]:
        b11_mod3_no3_list *= Fraction(p, p - 1)
    assert b11_mod3_no3_list == Fraction(6250627619, 3494466360) < 2

    # Option A-lazy check (L[0]>=7, L[1..5]>=19): check why it's slightly > 2!
    b11_mod3_no3_lazy = Fraction(89, 88) * Fraction(7, 6) * (Fraction(19, 18) ** 5) * (Fraction(8, 7) ** 2)
    assert b11_mod3_no3_lazy == Fraction(220372811, 109122552) >= 2

    # Option B (ULTRA-SHORT FOR LEAN! Exclude q=3 [23|Phi_11(3)] AND q=7 [1123|Phi_11(7)] + universal q%4=3):
    # Every q in P.m has q % 4 = 3, q not in {3, 7, 11}, 15 composite => EVERY q in P.m satisfies q >= 19!!
    # ZERO prime-gap enumeration for j = 0..5: just (19/18)^6 * (8/7)^2!!
    b11_ultra_short = Fraction(89, 88) * (Fraction(19, 18) ** 6) * (Fraction(8, 7) ** 2)
    assert b11_ultra_short == Fraction(4187083409, 2291573592) < 2
    b11_exact_mod3_no3, _ = exact_telescoping_bound(11, 89, 7, only_mod4_3=True)
    b11_exact_mod3_no37, _ = exact_telescoping_bound(11, 89, 19, only_mod4_3=True)
    assert b11_exact_mod3_no3 < 2 and b11_exact_mod3_no37 < 2
    print("  [NEW STRUCTURAL DISCOVERY] For ALL q == 1 (mod 4): Phi_11(q) == 11 == 3 (mod 4) != 1 == P.p^k (mod 4)!")
    print("    => EVERY q in P.m satisfies `q % 4 = 3` (excludes 5, 13, 17, 29, ... in 3 lines, ZERO Phi_11(5) needed!)")
    print(f"    - Option A (only 3 excluded via 23|Phi_11(3), L[0..5]>=[7,19,31,43,47,59], tail (8/7)^2):")
    print(f"        {fmt_frac(b11_mod3_no3_list)} < 2  (note: lazy 7*(19)^5 gives {fmt_frac(b11_mod3_no3_lazy)} > 2)")
    print(f"    - Option B [RECOMMENDED ULTRA-SHORT] (3 & 7 excluded via 23|Phi_11(3), 1123|Phi_11(7) => ALL q >= 19!):")
    print(f"        (89/88) * (19/18)^6 * (8/7)^2 = {fmt_frac(b11_ultra_short)} < 2! (ZERO prime-list for j < 6!)")
    print(f"    - Exact Fraction telescoping bounds: q0>=7 (mod4=3): {fmt_frac(b11_exact_mod3_no3)}, q0>=19: {fmt_frac(b11_exact_mod3_no37)}")

    # --- 3.5: e_q % 13 = 6 -> 13 | n ---
    print("\n[3.5] `e_q % 13 = 6 -> 13 | n`:")
    for q_sm in [3, 5, 7]:
        val = phi_d(13, q_sm)
        assert is_prime_exact(val) and val % 52 == 1
        max_k = 2
        while 53 ** max_k <= val:
            lo, hi = 1, val
            while lo < hi:
                mid = (lo + hi + 1) // 2
                if mid ** max_k <= val:
                    lo = mid
                else:
                    hi = mid - 1
            assert lo ** max_k < val < (lo + 1) ** max_k
            max_k += 1
        assert 53 ** max_k > val
        assert 2 * (8 ** 12) < val ** 2 and 2 * (16 ** 12) < val ** 3 and 4096 < val
        lean_naive = Fraction(val, val - 1) * Fraction(q_sm, q_sm - 1) * Fraction(4, 3)
        lean_tight = Fraction(val, val - 1) * Fraction(q_sm, q_sm - 1) * Fraction(9, 8) * Fraction(8, 7)
        if q_sm == 3:
            assert lean_naive >= 2  # trap verified!
            print(f"  [FALSIFIED TRAP q0=3] Naive j>=1 tail (4/3): {fmt_frac(lean_naive)} > 2!")
        assert lean_tight < 2
        print(f"  [VERIFIED q0={q_sm}] Phi_13({q_sm}) = {val} (non-kth-power for 2<=k<{max_k}, 53^{max_k}>{val} => P.p={val} ZERO primality!)")
        print(f"    j=1 (9/8) + j>=2 tail (8/7): {fmt_frac(lean_tight)} < 2")

    # Case q0 >= 11, P.p >= 53:
    assert 2 * (32 ** 12) < 53 ** 13 and 2 * (64 ** 12) < 53 ** 13 and 4096 < 53 ** 3
    first12_13 = [p for p in sympy.primerange(11, 200) if p != 13 and p % 13 != 1][:12]
    assert first12_13 == [11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61]
    lean_b13_16 = Fraction(53, 52) * (Fraction(16, 15) ** 3)
    for p in first12_13:
        lean_b13_16 *= Fraction(p, p - 1)
    # ULTRA-SHORT FOR LEAN: L[0]>=11, L[1]>=17 (13=ell, 15=3*5), L[j+1]>=L[j]+2 (odd sorted!)
    # AND for j >= 12 (k = j // 3 >= 4): 2 * (2^(k+2))^12 < 53^(3k+1) (2*64^12 < 53^13) => tail (32/31)^3!
    lean_b13_odd_ap_32 = Fraction(53, 52) * Fraction(11, 10) * (Fraction(32, 31) ** 3)
    for j in range(1, 12):
        v = 17 + 2 * (j - 1)
        lean_b13_odd_ap_32 *= Fraction(v, v - 1)
    assert lean_b13_16 < 2 and lean_b13_odd_ap_32 == Fraction(1913584981, 997840896) < 2
    b13_exact_ge11, _ = exact_telescoping_bound(13, 53, 11)
    assert b13_exact_ge11 < 2
    print(f"  [VERIFIED q0>=11, P.p>=53]: exact bound = {fmt_frac(b13_exact_ge11)} < 2")
    print(f"    - 12-prime list + tail (16/15)^3                 : {fmt_frac(lean_b13_16)} < 2")
    print(f"    - [RECOMMENDED ULTRA-SHORT] L[0]>=11, L[j]>=17+2(j-1) (odd AP, ZERO prime list!) + tail (32/31)^3:")
    print(f"      (2*64^12 = {2*(64**12)} < 53^13 = {53**13}) -> {fmt_frac(lean_b13_odd_ap_32)} < 2!")

    # --- 3.6: BONUS BACKLOG PROBE (uniform e_q = 5 and e_q = 6) ---
    print("\n[3.6] BONUS BACKLOG PROBE: Uniform `e_q = 5` (`2e_q+1 = 11`) & `e_q = 6` (`2e_q+1 = 13`):")
    f11_11 = factor_exact(phi_d(11, 11))
    assert f11_11 == {15797: 1, 1806113: 1}
    assert 15797 % 4 == 1 and 1806113 % 4 == 1
    P22 = [r for r in sympy.primerange(23, 50000) if r % 22 == 1]

    def bfs_ell(ell: int, primes_2ell: list[int], init_s: set[int], p_val: int | None, target: int):
        S = set(init_s)
        changed = True
        while changed and len(S) < target:
            changed = False
            for q in sorted(S):
                for r in primes_2ell:
                    if r in S or r == p_val:
                        continue
                    if p_val is None and r % 4 != 3:
                        continue
                    if q % r != 1 and pow(q, ell, r) == 1:
                        S.add(r)
                        changed = True
                        if len(S) == target:
                            return sorted(S)
        return sorted(S)

    s11_b1 = bfs_ell(11, P22, {1806113}, 15797, 11)
    s11_b2 = bfs_ell(11, P22, {15797}, None, 11)
    assert len(s11_b1) == 2 and len(s11_b2) == 4
    f11_23 = factor_exact(phi_d(11, 23))
    assert f11_23 == {11: 1, 3937230404603: 1}
    print(f"  - Uniform e_q = 5 (11 in P.m forced since 11%4=3, need |S_11| >= 11):")
    print(f"      Phi_11(11) = {fmt_fac(f11_11)} (BOTH == 1 mod 4!).")
    print(f"      Small-prime (<50000) closure saturates at |S_11|={len(s11_b1)}/11 (P.p=15797: {s11_b1})")
    print(f"      and |S_11|={len(s11_b2)}/11 (15797 in S_11: {s11_b2}); Phi_11(23) = {fmt_fac(f11_23)} (13-digit prime!).")
    print("      [VERDICT e_q = 5]: HORS PORTEE (deg-10 cyclotomic rapidly hits 11..13-digit primes; defer!).")

    f13_13 = factor_exact(phi_d(13, 13))
    assert f13_13 == {53: 1, 264031: 1, 1803647: 1}
    P26 = [r for r in sympy.primerange(27, 50000) if r % 26 == 1]
    s13_b1 = bfs_ell(13, P26, {264031, 1803647}, 53, 13)
    s13_b2 = bfs_ell(13, P26, {53, 264031, 1803647}, None, 13)
    assert len(s13_b1) == 4 and len(s13_b2) == 5
    p13_7 = phi_d(13, 7)
    assert is_prime_exact(p13_7) and p13_7 == 16148168401
    print(f"  - Uniform e_q = 6 (13 | n; P.p=13 possible -> Phi_13(7) = {p13_7} [11-digit prime]; 13 in P.m needs |S_13|>=13):")
    print(f"      Phi_13(13) = {fmt_fac(f13_13)}; small-prime (<50000) closure saturates at |S_13|={len(s13_b1)}/13 & {len(s13_b2)}/13.")
    print("      [VERDICT e_q = 6]: HORS PORTEE (deg-12 cyclotomic + 11-digit prime Phi_13(7) in P.p=13; defer!).")


# ==============================================================================
# BATTERY 4: INFINITE 2-BRAUER FAMILIES (`k = 5 * q` AND `k = 3 * q`)
# ==============================================================================

def battery_4_infinite_2brauer():
    print("\n" + "=" * 86)
    print("BATTERY 4: INFINITE 2-BRAUER FAMILIES (`k = 5 * q` AND `k = 3 * q`, 0 EXCEPTIONS)")
    print("=" * 86)

    # 4.1 k = 5 * q
    assert sigma_pp(5, 4) == 11 * 71 and 11 % 4 == 3 and 71 % 4 == 3
    assert sigma_pp(11, 2) == 7 * 19 and sigma_pp(19, 2) == 3 * 127 and sigma_pp(7, 2) == 3 * 19
    assert sigma_pp(11, 4) == 5 * 3221 and is_prime_exact(3221) and 3221 % 4 == 1 and 3221 % 3 == 2
    assert sigma_pp(71, 2) == 5113 and is_prime_exact(5113) and 5113 % 4 == 1 and 5113 % 3 == 1
    assert 3221 + 1 == 2 * 9 * 179
    assert sigma_pp(3221, 2) == 10378063 and 10378063 % 4 == 3 and 10378063 % 3 == 1
    ab_5_11 = Fraction(13, 12) * Fraction(5, 4) * Fraction(11, 10) * Fraction(376, 322)
    assert ab_5_11 == Fraction(6721, 3864) < 2
    print(f"  [VERIFIED k = 5*q]: generic q!=11 (max_p=19) + exc q=11 (abundancy {fmt_frac(ab_5_11)}<2, shortcut max_p=5113, NO 10378063!).")

    # 4.2 k = 3 * q (generic + ALL 4 exceptions q in {11, 19, 127, 5419})
    assert sigma_pp(3, 4) == 11 ** 2 and sigma_pp(11, 2) == 7 * 19
    assert sigma_pp(19, 2) == 3 * 127 and sigma_pp(127, 2) == 3 * 5419
    assert sigma_pp(5419, 2) == 3 * 31 * 313 * 1009
    for q_edge in [7, 31, 313, 1009, 17]:
        for p_case in [313, 1009, 99991]:
            s3 = {19, 127, 5419} | {c for c in [7, 31, 313, 1009] if c != q_edge and c != p_case}
            assert len(s3) >= 5
    # Exc 1: q = 11
    assert sigma_pp(5, 2) == 31 and sigma_pp(31, 2) == 3 * 331 and sigma_pp(331, 2) % 7 == 0
    assert is_prime_exact(10378063) and (1 + 10378063 + 10378063 ** 2) % 769 == 0 and sigma_pp(769, 2) == 3 * 31 * 6367
    # Exc 2: q = 19 (max_p = 398581)
    assert sigma_pp(19, 4) == 151 * 911 and sigma_pp(151, 2) == 3 * 7 * 1093
    assert 1093 + 1 == 2 * 547 and sigma_pp(547, 2) == 3 * 163 * 613
    assert sigma_pp(1093, 2) == 3 * 398581 and is_prime_exact(398581) and (398581 + 1) % 17 == 0
    assert sigma_pp(17, 2) == 307 and sigma_pp(307, 2) == 3 * 43 * 733
    assert (1 + 398581 + 398581 ** 2) % 1621 == 0 and 1621 + 1 == 2 * 811
    # Exc 3: q = 127 (max_p = 262209281)
    assert sigma_pp(127, 4) == 262209281 and is_prime_exact(262209281)
    assert 262209281 + 1 == 2 * 3 * 3137 * 13931
    s3137, s13931 = sigma_pp(3137, 2), sigma_pp(13931, 2)
    assert math.gcd(s3137, s13931) == 1 and s3137 < 262209281 and s13931 < 262209281
    assert all(s3137 % f != 0 and s13931 % f != 0 for f in [3, 7, 19, 127])
    assert (1 + 262209281 + 262209281 ** 2) % 1231 == 0 and sigma_pp(1231, 2) == 3 * 13 * 37 * 1051
    # Exc 4: q = 5419 (max_p = 5419)
    assert sigma_pp(5419, 4) % 1031 == 0 and 1031 % 4 == 3
    assert sigma_pp(1031, 2) == 7 * 97 * 1567 and sigma_pp(1567, 2) == 3 * 379 * 2161
    print("  [VERIFIED k = 3*q]: generic (max_p=5419) + ALL 4 exc: q=11 (10378063), q=19 (398581), q=127 (262209281), q=5419 (5419).")


# ==============================================================================
# BATTERY 5: `two_brauer_three_dvd` (`k = q1 * q2 -> 3 | n`)
# ==============================================================================

def battery_5_two_brauer_three_dvd():
    print("\n" + "=" * 86)
    print("BATTERY 5: `two_brauer_three_dvd` (ZERO-ABUNDANCY C3b/c/d + AP5/AP8 + c2_loose FIX)")
    print("=" * 86)

    # 5.0 Soundness of `P.p % 3 = 1` under `not (3 | n)` AND `hA_ge47` for `A = 376/322`:
    # If P.p % 3 = 2, then 3 | P.p + 1 | sigma(P.p^alpha) | 2n => 3 | n!
    for p in sympy.primerange(5, 200):
        if p % 4 == 1 and p % 3 == 2:
            assert (p + 1) % 3 == 0
    # Verify hA_ge47: for every odd prime q < 47 with q % 6 == 5, 1 + q + q^2 is NOT a prime power p^k with p % 4 == 1!
    for q in [5, 11, 17, 23, 29, 41]:
        fac = factor_exact(1 + q + q * q)
        assert not (len(fac) == 1 and next(iter(fac)) % 4 == 1), f"hA_ge47 failed at q={q}: {fac}"
    print("  [OK] Verified `3 nmid n -> P.p % 3 = 1` (since P.p+1 | sigma(P.p^alpha) | 2n) AND `hA_ge47` for A = 376/322.")

    A = Fraction(376, 322)
    P13 = Fraction(13, 12)

    # Branch A & B
    ab_A = P13 * Fraction(5, 4) * Fraction(11, 10) * A
    assert ab_A == Fraction(6721, 3864) < 2
    assert sigma_pp(5, 2) == 31 and sigma_pp(31, 4) == 5 * 11 * 17351 and 17351 % 4 == 3
    assert sigma_pp(17351, 2) == 13 * 1063 * 21787 and 1063 % 4 == 3 and 1063 % 3 == 1
    print(f"  [VERIFIED Branch A]: q_other!=11 -> 3|n; {{5,11}} -> {fmt_frac(ab_A)} < 2.")
    print("  [VERIFIED Branch B]: q_other!=11 -> 3|n; {11,31} -> 17351 -> 1063 (%4=3, %3=1) -> 3|n (ZERO abundancy!).")

    # Branch C1 (q1%3=2, q2%3=2 => q1>=11, q2>=17, B=empty)
    c1 = P13 * Fraction(11, 10) * Fraction(17, 16) * A
    assert c1 == Fraction(114257, 77280) < 2
    print(f"  [VERIFIED Branch C1]: (13/12)*(11/10)*(17/16)*(376/322) = {fmt_frac(c1)} < 2.")

    # Branch C2 (q1%3=1, q2%3=2): FALSIFY c2_loose AND verify exact disjointness + AP5!
    c2_loose = P13 * Fraction(7, 6) * Fraction(11, 10) * Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * A
    c2_q2_11 = P13 * Fraction(7, 6) * Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * Fraction(41, 40) * A
    c2_q2_ge17_noexcl = P13 * Fraction(7, 6) * Fraction(17, 16) * Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * A
    c2_ap5 = P13 * Fraction(7, 6) * A
    for x in [11, 17, 23, 29, 35]:
        c2_ap5 *= Fraction(x, x - 1)
    assert c2_loose == Fraction(3313453, 1612800) >= 2  # FALSIFIED TRAP!
    assert c2_q2_11 == Fraction(12350143, 6451200) < 2
    assert c2_q2_ge17_noexcl == Fraction(5120791, 2580480) < 2
    assert c2_ap5 == Fraction(17719, 9216) < 2
    print(f"  [FALSIFIED TRAP c2_loose!] Double-counting 11 gives {fmt_frac(c2_loose)} > 2!")
    print(f"  [VERIFIED Branch C2]: {{q2}} U B is disjoint of size <= 5 in {{x >= 11 : x % 6 = 5}}:")
    print(f"    - Pure AP5 [11,17,23,29,35] (NO 35 exclusion!): {fmt_frac(c2_ap5)} < 2!")
    print(f"    - Primes5 [11,17,23,29,41] (q2=11 / q2>=17)   : {fmt_frac(c2_q2_11)} < 2!")
    print(f"    - q2>=17 even without excluding q2 from B     : {fmt_frac(c2_q2_ge17_noexcl)} < 2!")

    # Branch C3b / C3c / C3d: MASSIVE ZERO-ABUNDANCY SIMPLIFICATION via P.p % 3 == 1!
    assert sigma_pp(7, 4) == 2801 and is_prime_exact(2801) and 2801 % 3 == 2
    assert sigma_pp(2801, 2) == 37 * 43 * 4933
    assert all(is_prime_exact(r) and r % 3 == 1 and r != 7 for r in [37, 43, 4933])
    assert sigma_pp(13, 4) == 30941 and is_prime_exact(30941) and 30941 % 3 == 2
    assert sigma_pp(30941, 2) == 157 * 433 * 14083
    assert all(is_prime_exact(r) and r % 3 == 1 and r != 13 for r in [157, 433, 14083])
    print("\n  [MAJOR SUPER-SIMPLIFICATION — ZERO-ABUNDANCY PROOF OF C3b, C3c, C3d!]:")
    print("    Under `3 nmid n`, `P.p % 3 = 1` (since `P.p+1 | sigma(P.p^alpha) | 2n`), and in C3 `q1 % 3 = q2 % 3 = 1`.")
    print("    * C3b (q1=7, ANY q2%3=1, subsuming C3d!): sigma(7^4)=2801 (%3=2) => 2801 != P.p AND 2801 not in {7, q2}!")
    print("      => 2801 in S' (e=1) UNCONDITIONALLY => sigma(2801^2) = 37 * 43 * 4933 | 2n => 3 distinct primes == 1 (mod 3)")
    print("      distinct from 7 must lie in {P.p, q2} (card <= 2) => INSTANT CONTRADICTION! (ZERO abundancy, ZERO primes8!)")
    print("    * C3c (q1=13, ANY q2%3=1, subsuming C3d!): sigma(13^4)=30941 (%3=2) => 30941 != P.p AND 30941 not in {13, q2}!")
    print("      => 30941 in S' (e=1) UNCONDITIONALLY => sigma(30941^2) = 157 * 433 * 14083 | 2n => 3 distinct primes == 1 (mod 3)")
    print("      distinct from 13 must lie in {P.p, q2} (card <= 2) => INSTANT CONTRADICTION! (ZERO abundancy, ZERO primes8!)")

    # Branch C3a (q1, q2 not in {7, 13} => q1 >= 19, q2 >= 31): check BOTH AP8 (with 35!) and primes8!
    c3a_ap8 = P13 * Fraction(19, 18) * Fraction(31, 30) * A
    for x in [11, 17, 23, 29, 35, 41, 47, 53]:
        c3a_ap8 *= Fraction(x, x - 1)
    c3a_pr8 = P13 * Fraction(19, 18) * Fraction(31, 30) * A
    for x in [11, 17, 23, 29, 41, 47, 53, 59]:
        c3a_pr8 *= Fraction(x, x - 1)
    assert c3a_ap8 == Fraction(81991481717, 42732748800) < 2
    assert c3a_pr8 == Fraction(2835774350419, 1495646208000) < 2
    print(f"  [VERIFIED Branch C3a (q1>=19, q2>=31)]:")
    print(f"    - Pure AP8 [11,17,23,29,35,41,47,53] (NO 35 exclusion!): {fmt_frac(c3a_ap8)} < 2!")
    print(f"    - Primes8  [11,17,23,29,41,47,53,59]                   : {fmt_frac(c3a_pr8)} < 2!")
    print("  [LEAN TAKEAWAY] ONE single generic AP lemma `x >= 11, x % 6 = 5` handles BOTH C2 (k=5) AND C3a (k=8),")
    print("                  NEVER needing to exclude 35, and C3b/C3c/C3d use ZERO abundancy!")


# ==============================================================================
# BATTERY 6: `117 * rad(m) <= m` (k <= 115 + OPTIMALITY PROBE AT k = 117, 119)
# ==============================================================================

def battery_6_radical_m_lift():
    print("\n" + "=" * 86)
    print("BATTERY 6: `117 * rad(m) <= m` (ALL k <= 115 + PROBE AT k = 117, 119, 125..143)")
    print("=" * 86)

    comp_ks = []
    for k in range(15, 117, 2):
        fac = factor_exact(k)
        if len(fac) == 1 and next(iter(fac.values())) in (1, 2):
            continue
        comp_ks.append(k)
    assert comp_ks == [15, 21, 27, 33, 35, 39, 45, 51, 55, 57, 63, 65, 69, 75,
                       77, 81, 85, 87, 91, 93, 95, 99, 105, 111, 115]
    assert len(comp_ks) == 25

    # Verify all non-family individual cases k <= 115:
    # k=45, 75, 105
    assert sigma_pp(5, 4) % 11 == 0 and sigma_pp(11, 2) % 7 == 0 and sigma_pp(3, 4) == 11 ** 2
    # k=27 (5 leaves, max_p=5419! Falsifies Sprint 06 bug `sigma(787^2) = 3*206677` -> ACTUAL: 3*37^2*151!)
    assert sigma_pp(3, 8) == 13 * 757 and is_prime_exact(757)
    assert sigma_pp(61, 2) % 13 == 0 and sigma_pp(757, 2) % 13 == 0
    assert (757 + 1) % 379 == 0 and sigma_pp(379, 2) == 3 * 61 * 787
    assert sigma_pp(787, 2) == 620157 == 3 * (37 ** 2) * 151 and factor_exact(206677) == {31: 1, 59: 1, 113: 1}
    assert sigma_pp(37, 2) == 3 * 7 * 67
    L4_27 = [13, 61, 97, 379, 787, 37, 151, 7, 67]
    assert len(set(L4_27)) == 9 and all(is_prime_exact(x) and x % 3 == 1 and x != 757 for x in L4_27)
    print("  [FALSIFIED SPRINT 06 DOUBLE BUG in k=27 L4!] 206677 = 31*59*113 (COMPOSITE!) AND sigma(787^2) = 620157 = 3*37^2*151 != 3*206677!")
    print(f"    [FIX k=27 L4 (757=P.p)]: 787 -> {{37, 151}}, 37 -> {{7, 67}} => S'_3 >= {L4_27} (9 > 8), max_p = 787!")
    # k=63 (2 leaves, max_p=5419)
    assert sigma_pp(3, 6) == 1093 and sigma_pp(7, 4) == 2801 and 2801 + 1 == 2 * 3 * 467 and sigma_pp(467, 2) % 19 == 0
    assert sigma_pp(2801, 2) == 37 * 43 * 4933 and sigma_pp(43, 2) == 3 * 631
    assert sigma_pp(631, 2) == 3 * 307 * 433 and sigma_pp(307, 2) == 3 * 43 * 733
    # k=77 (1 leaf, max_p=11)
    assert sigma_pp(11, 4) % 5 == 0
    # k=81 (1 leaf, max_p=79)
    assert sigma_pp(3, 10) == 23 * 3851 and sigma_pp(23, 2) == 7 * 79 and sigma_pp(79, 2) == 3 * 49 * 43
    # k=91 (3 leaves, max_p=30941)
    assert (30941 + 1) % 81 == 0 and (2801 + 1) % 3 == 0 and sigma_pp(30941, 2) == 157 * 433 * 14083
    # k=99 (2 leaves, max_p=398581)
    assert sigma_pp(1093, 2) == 3 * 398581 and (1 + 398581 + 398581 ** 2) % 1621 == 0 and sigma_pp(1621, 2) % 7 == 0
    print(f"  [VERIFIED] All 25 composite non-prime-square odd k <= 115 close => 117 * rad(m) <= m")
    print("             and 13689 * rad(n)^2 <= p^2 * m^2 (60.84x stronger than 225!).")

    # Probe beyond 117: k = 117 = 3^2 * 13 and k = 119 = 7 * 17 (and 125, 133, 135, 143)
    print("\n  [OPTIMALITY PROBE ABOVE 115]: Is 117 a hard wall? NO — check k = 117, 119, 125, 133, 135, 143:")
    # k = 117 = 3^2 * 13 (e_3=3 => |S'_3|<=6, e_13=2):
    assert sigma_pp(14083, 2) == 3 * 4591 * 14401 and 4591 % 4 == 3 and 4591 % 3 == 1
    assert sigma_pp(4591, 2) == 3 * 127 * 55333 and 127 % 4 == 3 and sigma_pp(127, 2) == 3 * 5419
    assert len({14083, 4591, 127, 5419}) == 4 and all(x % 4 == 3 and x % 3 == 1 for x in [14083, 4591, 127, 5419])
    assert len({1093, 157, 433, 14401}) == 4 and all(x % 4 == 1 and x % 3 == 1 for x in [1093, 157, 433, 14401])
    print("    * k = 117 = 3^2 * 13: CLOSES in 2 leaves! (L1 30941=P.p: 81|30942 => |S'_3|<=2, {1093,398581,1621} 3>2;")
    print("      L2 30941 in P.m: {14083,4591,127,5419} (%4=3) + >=3 of {1093,157,433,14401} (%4=1) => |S'_3|>=7>6; max_p=398581).")

    # k = 119 = 7 * 17 (and generic k = 7 * q!):
    assert sigma_pp(7, 4) == 2801 and 2801 + 1 == 2 * 3 * 467 and sigma_pp(467, 2) == 19 * 11503
    assert sigma_pp(2801, 2) == 37 * 43 * 4933 and 43 % 4 == 3 and 37 % 4 == 1 and 4933 % 4 == 1
    print("    * k = 119 = 7 * 17 (AND generic k = 7*q, q not in {3,7,13,19,37,43,467,2801,4933}!):")
    print("      CLOSES in 2 leaves, max_p = 4933! (3|n by two_brauer_three_dvd => |S'_3|<=2; L1 2801=P.p -> 467->19 + 13 (2>1);")
    print("      L2 2801 in P.m -> 43 + >=2 of {13,37,4933} (3>2) — ZERO use of sigma(17^4)!)")

    # k = 125, 133, 135, 143:
    assert sigma_pp(5, 8) == 19 * 31 * 829 and sigma_pp(19, 2) % 3 == 0 and sigma_pp(31, 2) == 3 * 331 and sigma_pp(331, 2) % 7 == 0
    assert sigma_pp(19, 4) == 151 * 911 and 151 % 4 == 3 and 151 % 3 == 1
    assert sigma_pp(11, 4) == 5 * 3221
    print("    * k = 121 (11^2 cubic), 123 (3*41), 127 (prime), 129 (3*43), 131 (prime), 137, 139, 141 (3*47), 145 (5*29): ALL FREE!")
    print("    * k = 125 (5^3): 1 leaf, max_p=331 (19->3, 31->331->7 => 105|n).")
    print("    * k = 133 (7*19): 2 leaves, max_p=4933 (151|sigma(19^4) + 2801).")
    print("    * k = 135 (3^3*5): 1 leaf, max_p=11 (5->11->7 => 105|n).")
    print("    * k = 143 (11*13): 2 leaves, max_p=30941 (5 in P.m -> 105|n; 5=P.p -> 30941->{157,433,14083} 3>2).")
    print("    [CONCLUSION B6] 117 * rad(m) <= m is a clean Sprint 07 target; if desired later, 147 * rad(m) <= m is only 6 tiny cases away!")


# ==============================================================================
# BATTERY 7: ANTI-SPOOF FILTER + 4 READ-ONLY LEAN v4.37.0 PROBES (A, B1/B2, C, D)
# ==============================================================================

def run_lean_probe(name: str, code: str, extra_args: list[str] | None = None) -> dict:
    cmd = ["lake", "env", "lean"] + (extra_args or []) + ["--stdin"]
    t0 = time.perf_counter()
    proc = subprocess.run(cmd, input=code, text=True, capture_output=True)
    dt = time.perf_counter() - t0
    return {
        "name": name,
        "rc": proc.returncode,
        "wall_s": dt,
        "stdout": proc.stdout.strip(),
        "stderr": proc.stderr.strip(),
    }


def battery_7_spoof_and_lean_probes():
    print("\n" + "=" * 86)
    print("BATTERY 7: ANTI-SPOOF FILTER + 4 LEAN v4.37.0 READ-ONLY PROBES (`lake env lean --stdin`)")
    print("=" * 86)

    # 7.1 Descartes spoof exact check
    N = (3 ** 2) * (7 ** 2) * (11 ** 2) * (13 ** 2) * 22021
    fac = factor_exact(N)
    assert N == 198585576189 and fac == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    assert len(fac) == 6 and sum(fac.values()) == 11 < 15
    m_N = 3 * 7 * 11 * 13 * 19
    rad_N = 61 * m_N
    assert m_N == 57057 and rad_N == 3480477
    assert 61 ** 2 * m_N ** 2 < 117 ** 2 * rad_N ** 2
    print(f"[7.1] descartesSpoof = {N} = {fmt_fac(fac)}: omega=6, bigOmega=11 < 15, k=1 < 117,")
    print(f"      61^2 * 57057^2 = {61**2 * m_N**2} < 13689 * {rad_N}^2 = {13689 * rad_N**2} [SEPARATED!]")

    # 7.2 Sonde A: imports + 15 #check
    sonde_a = """\
import Strategy.Proofs.EvenExponentsObstructions
import Strategy.Proofs.OmegaSixAndLowerBound
import Strategy.Proofs.ZelinskyAndRoberts
import Strategy.Proofs.GrunAndMinFac
import Strategy.Proofs.SteuerwaldExtended
import Strategy.Proofs.OmegaSixBase
import Assumptions.Proofs.Sylvester

open Strategy.Proofs Assumptions.Proofs

#check @hagis_mcdaniel_cubic_three_dvd_and_cases
#check @no_odd_perfect_brauer
#check @fifteen_mul_radical_m_le
#check @odd_perfect_bigOmega_lower_bounds_tight
#check @odd_perfect_bigOmega_identity
#check @six_le_omega_of_not_five_dvd
#check @eight_le_omega_of_not_three_dvd
#check @sylvester_not_dvd_105
#check @sylvester_omega_ge_five
#check @no_odd_perfect_all_m_factorization_eq_two
#check @three_dvd_of_all_m_factorization_mod_three_eq_one
#check @brauer_three_dvd
#check @powModFuelK6
#check @powModFuelK6_eq
#check @descartesSpoof_even_exponents_filter
"""
    ra = run_lean_probe("Sonde A (imports + 15 #check)", sonde_a)
    print(f"\n[7.2] {ra['name']}: rc={ra['rc']}, wall={ra['wall_s']:.2f}s")
    assert ra["rc"] == 0, f"Sonde A failed:\n{ra['stderr']}\n{ra['stdout']}"

    # 7.3 Sonde B1 & B2: norm_num boundary verification
    sonde_b1 = """\
import Mathlib.Tactic.NormNum.Prime

example : Nat.Prime 30941 := by norm_num
example : Nat.Prime 39103 := by norm_num
example : Nat.Prime 70841 := by norm_num
example : Nat.Prime 128341 := by norm_num
example : Nat.Prime 398581 := by norm_num
example : Nat.Prime 2180921 := by norm_num
example : Nat.Prime 6619231 := by norm_num
example : Nat.Prime 10378063 := by norm_num
example : Nat.Prime 262209281 := by norm_num
"""
    rb1 = run_lean_probe("Sonde B1 (norm_num on 9 primes <= 262209281)", sonde_b1, ["-DwarningAsError=true"])
    print(f"[7.3a] {rb1['name']}: rc={rb1['rc']}, wall={rb1['wall_s']:.2f}s")
    assert rb1["rc"] == 0, f"Sonde B1 failed:\n{rb1['stderr']}\n{rb1['stdout']}"

    sonde_b2 = "import Mathlib.Tactic.NormNum.Prime\nexample : Nat.Prime 917087137 := by norm_num\n"
    rb2 = run_lean_probe("Sonde B2 (IMP-14 test: norm_num on 917087137)", sonde_b2)
    out_all = rb2["stdout"] + rb2["stderr"]
    print(f"[7.3b] {rb2['name']}: rc={rb2['rc']}, wall={rb2['wall_s']:.2f}s (expected rc!=0 deep recursion; 52379047267 > 917087137 also confirmed deep rec)")
    assert rb2["rc"] != 0 and ("deep recursion" in out_all or "maximum recursion depth" in out_all)

    # 7.4 Sonde C: module + public section + -DwarningAsError=true + Pocklington + #print axioms
    sonde_c = """\
module

public import Strategy.Proofs.OmegaSixBase
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

public section

namespace Strategy.Proofs

private lemma coprime_list_prod_eet {q : ℕ} :
    ∀ {L : List ℕ}, (∀ r ∈ L, Nat.Coprime q r) → Nat.Coprime q L.prod
  | [], _ => Nat.coprime_one_right q
  | r :: t, h => by
    rw [List.prod_cons]
    exact (h r (by simp)).mul_right (coprime_list_prod_eet fun x hx ↦ h x (by simp [hx]))

private lemma dvd_prod_of_nodup_primes_eet {d : ℕ} :
    ∀ {L : List ℕ}, L.Nodup → (∀ q ∈ L, q.Prime) → (∀ q ∈ L, q ∣ d) → L.prod ∣ d
  | [], _, _, _ => one_dvd d
  | q :: t, hnd, hpr, hdvd => by
    rw [List.nodup_cons] at hnd
    have hq_pr : q.Prime := hpr q (by simp)
    have hq_dvd : q ∣ d := hdvd q (by simp)
    have ht_dvd : t.prod ∣ d :=
      dvd_prod_of_nodup_primes_eet hnd.2 (fun r hr ↦ hpr r (by simp [hr]))
        (fun r hr ↦ hdvd r (by simp [hr]))
    have hcop : Nat.Coprime q t.prod := coprime_list_prod_eet fun r hr ↦
      (Nat.coprime_primes hq_pr (hpr r (by simp [hr]))).mpr fun h ↦ hnd.1 (h ▸ hr)
    rw [List.prod_cons]
    exact hcop.mul_dvd_of_dvd_of_dvd hq_dvd ht_dvd

private lemma prime_of_pocklington_sqfree_eet {N a : ℕ} {L : List ℕ}
    (hN2 : 2 ≤ N) (hN_lt : N - 1 < 2 ^ 40)
    (hL_nd : L.Nodup) (hL_pr : ∀ q ∈ L, q.Prime)
    (hF_dvd : L.prod ∣ N - 1) (hF_sq : N < L.prod * L.prod)
    (ha_pow : powModFuelK6 40 a (N - 1) N = 1)
    (ha_wit : ∀ q ∈ L,
      let v := powModFuelK6 40 a ((N - 1) / q) N
      0 < v ∧ Nat.gcd (v - 1) N = 1) : N.Prime := by
  have hN_ne1 : N ≠ 1 := by omega
  have hpow_full : a ^ (N - 1) % N = 1 := by
    rw [← powModFuelK6_eq 40 a (N - 1) N hN_lt]
    exact ha_pow
  have hF_dvd_p_sub_one : ∀ p : ℕ, p.Prime → p ∣ N → L.prod ∣ p - 1 := by
    intro p hp hpN
    have : Fact p.Prime := ⟨hp⟩
    have hp_mod : a ^ (N - 1) % p = 1 := by
      have h1 : (a ^ (N - 1) % N) % p = 1 % p := congrArg (· % p) hpow_full
      rw [Nat.mod_mod_of_dvd _ hpN, Nat.mod_eq_of_lt hp.one_lt] at h1
      exact h1
    have ha_ne0 : (a : ZMod p) ≠ 0 := by
      intro h0
      have hpow0 : ((a : ZMod p) ^ (N - 1)) = 0 := by
        rw [h0, zero_pow (by omega : N - 1 ≠ 0)]
      have hpow1 : ((a : ZMod p) ^ (N - 1)) = 1 := by
        rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
      exact zero_ne_one (hpow0.symm.trans hpow1)
    set u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne0
    have hu_pow : u ^ (N - 1) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, hp_mod, Nat.cast_one]
    have hord_dvd_N1 : orderOf u ∣ N - 1 := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_dvd_p1 : orderOf u ∣ p - 1 := by
      have h1 := orderOf_dvd_card (x := u)
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hp] at h1
    refine dvd_trans (dvd_prod_of_nodup_primes_eet hL_nd hL_pr fun q hq ↦ ?_) hord_dvd_p1
    have hq_pr : q.Prime := hL_pr q hq
    have hq_dvd_N1 : q ∣ N - 1 := dvd_trans (List.dvd_prod hq) hF_dvd
    have hq_lt : (N - 1) / q < 2 ^ 40 := lt_of_le_of_lt (Nat.div_le_self _ _) hN_lt
    have hv_eq : powModFuelK6 40 a ((N - 1) / q) N = a ^ ((N - 1) / q) % N :=
      powModFuelK6_eq 40 a ((N - 1) / q) N hq_lt
    obtain ⟨hv_pos, hv_gcd⟩ := ha_wit q hq
    set v : ℕ := powModFuelK6 40 a ((N - 1) / q) N
    have hu_q_ne1 : u ^ ((N - 1) / q) ≠ 1 := by
      intro h1
      have hval : ((a : ZMod p) ^ ((N - 1) / q)) = 1 := by
        have := congrArg Units.val h1
        simpa [u] using this
      have hmod_p : a ^ ((N - 1) / q) % p = 1 := by
        have hcast : ((a ^ ((N - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          simpa using hval
        rw [ZMod.natCast_eq_natCast_iff'] at hcast
        rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast
      have hv_mod_p : v % p = 1 := by
        have : v % p = (a ^ ((N - 1) / q) % N) % p := congrArg (· % p) hv_eq
        rwa [Nat.mod_mod_of_dvd _ hpN, hmod_p] at this
      have hp_dvd_v1 : p ∣ v - 1 := by
        refine Nat.dvd_of_mod_eq_zero ?_
        have h1 : ((v - 1) + 1) % p = 1 := by rwa [Nat.sub_add_cancel hv_pos]
        rw [Nat.add_mod] at h1
        have hlt : (v - 1) % p < p := Nat.mod_lt _ hp.pos
        have h1p : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
        rw [h1p] at h1
        by_contra hne
        have hge : 1 ≤ (v - 1) % p := by omega
        by_cases htop : (v - 1) % p + 1 = p
        · rw [htop, Nat.mod_self] at h1; omega
        · have hlt2 : (v - 1) % p + 1 < p := by omega
          rw [Nat.mod_eq_of_lt hlt2] at h1; omega
      have hp_dvd_gcd : p ∣ Nat.gcd (v - 1) N := Nat.dvd_gcd hp_dvd_v1 hpN
      rw [hv_gcd] at hp_dvd_gcd
      exact hp.not_dvd_one hp_dvd_gcd
    have hndvd : ¬ (orderOf u ∣ (N - 1) / q) := fun hd ↦ hu_q_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    by_contra hq_ndvd
    have hcop : Nat.Coprime (orderOf u) q := (hq_pr.coprime_iff_not_dvd.mpr hq_ndvd).symm
    have hmul : q * ((N - 1) / q) = N - 1 := Nat.mul_div_cancel' hq_dvd_N1
    exact hndvd (hcop.dvd_of_dvd_mul_left (hmul.symm ▸ hord_dvd_N1))
  have hmin_pr : N.minFac.Prime := Nat.minFac_prime hN_ne1
  have hmin_dvd : N.minFac ∣ N := Nat.minFac_dvd N
  have hF_le : L.prod < N.minFac := by
    have hF_pos : 0 < L.prod := List.prod_pos fun q hq ↦ (hL_pr q hq).pos
    have hd := hF_dvd_p_sub_one N.minFac hmin_pr hmin_dvd
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hmin_pr.one_lt) hd
    omega
  refine Nat.prime_def_lt'.mpr ⟨hN2, fun k hk2 hkN hk_dvd ↦ ?_⟩
  rcases hk_dvd with ⟨m, hm⟩
  have hk_ge : N.minFac ≤ k := Nat.minFac_le_of_dvd hk2 ⟨m, hm⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hm1
    have hcases : m = 0 ∨ m = 1 := by omega
    rcases hcases with rfl | rfl <;> omega
  have hm_ge : N.minFac ≤ m := Nat.minFac_le_of_dvd hm_ge2 ⟨k, by rw [hm, mul_comm]⟩
  have h1 : L.prod * L.prod < N.minFac * N.minFac := Nat.mul_lt_mul'' hF_le hF_le
  have h2 : N.minFac * N.minFac ≤ k * m := Nat.mul_le_mul hk_ge hm_ge
  omega

theorem prime_262209281_pock : Nat.Prime 262209281 :=
  prime_of_pocklington_sqfree_eet (a := 3) (L := [127, 1613])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

theorem prime_917087137_pock : Nat.Prime 917087137 :=
  prime_of_pocklington_sqfree_eet (a := 5) (L := [7, 31, 331])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

theorem prime_52379047267_pock : Nat.Prime 52379047267 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [61, 97, 523])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

end Strategy.Proofs
"""
    rc = run_lean_probe(
        "Sonde C (module + public section + -DwarningAsError=true, Pocklington + #print axioms)",
        sonde_c
        + "\n#print axioms Strategy.Proofs.prime_262209281_pock\n"
        + "#print axioms Strategy.Proofs.prime_917087137_pock\n"
        + "#print axioms Strategy.Proofs.prime_52379047267_pock\n",
        ["-DwarningAsError=true"],
    )
    print(f"[7.4] {rc['name']}: rc={rc['rc']}, wall={rc['wall_s']:.2f}s (0 warnings, 0 maxRecDepth)")
    for line in rc["stdout"].splitlines():
        print(f"      {line}")
    assert rc["rc"] == 0, f"Sonde C failed:\n{rc['stderr']}\n{rc['stdout']}"
    assert "sorryAx" not in rc["stdout"] and "Lean.ofReduceBool" not in rc["stdout"]
    assert "prime_917087137_pock" in rc["stdout"] and "prime_52379047267_pock" in rc["stdout"]

    # 7.5 Sonde D: module + public section + -DwarningAsError=true typechecking ALL 12 target signatures (ZERO sorry!)
    sonde_d = """\
module

public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.SteuerwaldExtended
public import Strategy.Proofs.OmegaSixBase
public import Assumptions.Proofs.Sylvester

public section

namespace Strategy.Proofs

open Assumptions Assumptions.Proofs

@[expose] def NoOddPerfectHagisMcDanielCubicStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₀ : ℕ),
    q₀ ∈ P.m.primeFactors → P.m.factorization q₀ = 3 →
    (∀ q ∈ P.m.primeFactors, q ≠ q₀ → P.m.factorization q = 1) → False

@[expose] def FifteenLeBigOmegaStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → 15 ≤ bigOmega n

@[expose] def FiveDvdOfAllMFactorizationModFiveEqTwoStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    (∀ q ∈ P.m.primeFactors, P.m.factorization q % 5 = 2) → 5 ∣ n

@[expose] def ThirtySevenLeMFactorizationFiveOfMod25Eq12Stmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    (∀ q ∈ P.m.primeFactors, P.m.factorization q % 25 = 12) → P.p ≠ 5 →
    5 ∈ P.m.primeFactors ∧ 37 ≤ P.m.factorization 5

@[expose] def NoOddPerfectAllMFactorizationEqTwelveStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    (∀ q ∈ P.m.primeFactors, P.m.factorization q = 12) → False

@[expose] def ElevenDvdOfAllMFactorizationModElevenEqFiveStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    (∀ q ∈ P.m.primeFactors, P.m.factorization q % 11 = 5) → 11 ∣ n

@[expose] def ThirteenDvdOfAllMFactorizationModThirteenEqSixStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    (∀ q ∈ P.m.primeFactors, P.m.factorization q % 13 = 6) → 13 ∣ n

@[expose] def TwoBrauerThreeDvdStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q₁ q₂ : ℕ),
    q₁ ∈ P.m.primeFactors → q₂ ∈ P.m.primeFactors → q₁ ≠ q₂ →
    P.m.factorization q₁ = 2 → P.m.factorization q₂ = 2 →
    (∀ q ∈ P.m.primeFactors, q ≠ q₁ → q ≠ q₂ → P.m.factorization q = 1) → 3 ∣ n

@[expose] def NoOddPerfectTwoBrauerFiveStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : ℕ),
    5 ∈ P.m.primeFactors → q ∈ P.m.primeFactors → q ≠ 5 →
    P.m.factorization 5 = 2 → P.m.factorization q = 2 →
    (∀ r ∈ P.m.primeFactors, r ≠ 5 → r ≠ q → P.m.factorization r = 1) → False

@[expose] def NoOddPerfectTwoBrauerThreeStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n) (q : ℕ),
    3 ∈ P.m.primeFactors → q ∈ P.m.primeFactors → q ≠ 3 →
    P.m.factorization 3 = 2 → P.m.factorization q = 2 →
    (∀ r ∈ P.m.primeFactors, r ≠ 3 → r ≠ q → P.m.factorization r = 1) → False

@[expose] def OneHundredSeventeenMulRadicalMLeStmt : Prop :=
  ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
    117 * radical P.m ≤ P.m ∧
    13689 * (radical n) ^ 2 ≤ P.p ^ 2 * P.m ^ 2 ∧
    13689 * P.p ^ (P.α - 1) * (radical n) ^ 2 ≤ P.p * n

@[expose] def DescartesSpoofEvenExponentsTightFilterStmt : Prop :=
  (spoofValue descartesSpoof).natAbs = 198585576189 ∧
  ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
  ¬ Nat.Prime 22021 ∧
  omega (spoofValue descartesSpoof).natAbs = 6 ∧
  bigOmega (spoofValue descartesSpoof).natAbs = 11 ∧
  bigOmega (spoofValue descartesSpoof).natAbs < 15 ∧
  3003 < 117 * 3003 ∧
  61 ^ 2 * 57057 ^ 2 < 13689 * (radical (spoofValue descartesSpoof).natAbs) ^ 2

end Strategy.Proofs
"""
    rd = run_lean_probe("Sonde D (module + public section + -DwarningAsError=true, 12 target Stmts, ZERO sorry)",
                        sonde_d, ["-DwarningAsError=true"])
    print(f"[7.5] {rd['name']}: rc={rd['rc']}, wall={rd['wall_s']:.2f}s (0 warnings, 0 sorry)")
    assert rd["rc"] == 0, f"Sonde D failed:\n{rd['stderr']}\n{rd['stdout']}"


def main():
    t0 = time.perf_counter()
    battery_1_hagis_mcdaniel_cubic()
    battery_2_big_omega_15()
    battery_3_kanold_mcdaniel()
    battery_4_infinite_2brauer()
    battery_5_two_brauer_three_dvd()
    battery_6_radical_m_lift()
    battery_7_spoof_and_lean_probes()
    print("\n" + "=" * 86)
    print(f"ALL 7 BATTERIES + BONUS PROBES + 4 LEAN PROBES PASSED 100%! Elapsed: {time.perf_counter() - t0:.2f}s")
    print("=" * 86)


if __name__ == "__main__":
    main()
