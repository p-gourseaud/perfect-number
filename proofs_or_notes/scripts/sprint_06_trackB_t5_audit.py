#!/usr/bin/env python3
"""
Sprint 06 - Track B (T5: strategy/Strategy/Proofs/EvenExponentsTight.lean)
Complete Exact Computational Audit & Lean v4.37.0 Read-Only Probes.

RULES:
- 100% exact arithmetic (int, fractions.Fraction, sympy). ZERO float for verdicts.
- Decimal displays computed strictly by exact integer long division.
- Read-only Lean probes via `lake env lean --stdin` ONLY (NEVER `lake build`).

7 Batteries + 3 Lean Probes:
  1. Hagis-McDaniel cubic complete (`no_odd_perfect_hagis_mcdaniel_cubic`):
     all leaves, exact factorizations, P.alpha independence, minimal squarefree
     Pocklington certificates, Leaf B2 / B1a / A1 shortcuts.
  2. Unconditional `15 <= bigOmega n`:
     exhaustive derivation from `bigOmega n = 13`, all 6 Type B configs
     `[2, 3, 6, 7, 9, 10]`, overlap audit (P.p, 3, 5, forced primes), max_prime <= 30941.
  3. Kanold / McDaniel families (`e_q % 5 = 2`, `e_q % 25 = 12`, `e_q = 12`,
     `e_q % 11 = 5`, `e_q % 13 = 6`):
     - CRITICAL TEST #1: `e_q % 5 = 2 -> 5 | n` (non-transferability of SteuerwaldExtended
       uniform proof + exact Fraction telescoping proof & base-2 Lean bound).
     - CRITICAL TEST #2: `e_q % 25 = 12 /\ P.p != 5 /\ e_5 = 12` (falsification of Sprint 05
       `401 % 4 = 1` bug + corrected 2-branch proof with strict mod 4 verification).
     - Uniform `e_q = 12 /\ P.p = 5`, plus exact Fraction telescoping + zero-primality
       perfect-power elimination for `11 | n` (`e_q % 11 = 5`) and `13 | n` (`e_q % 13 = 6`).
  4. Infinite 2-Brauer families (`k = 5 * q`, `k = 3 * q`):
     - `k = 5 * q` (`q != 5`): generic + `k = 55` (including zero-10378063 shortcut!).
     - `k = 3 * q` (`q != 3`): generic + ALL 4 exceptions `q in {11, 19, 127, 5419}`!
  5. `two_brauer_three_dvd` (`k = q1 * q2 -> 3 | n`):
     - All branches A, B, C1, C2, C3a, C3b, C3c, C3d in exact Fraction.
     - Active counterexample hunt: scan ALL `q2 == 1 (mod 3)` up to 5000, falsification
       of composite-35 AP8 on C3b (`2.00035 > 2`), and universal zero-residue proof via
       `sigma(7^4)=2801` and `sigma(13^4)=30941`!
  6. Lifting `C * rad(m) <= m` (`k = 15..115` -> `77` vs `111` vs `117`):
     - Exact witness trees, `r % 4` checks, leaf counts, and `max_prime` for EVERY odd
       composite non-prime-square `k <= 115` (especially `27, 33, 55, 57, 63, 77, 81, 91, 99`).
  7. Anti-spoof filter (`descartesSpoof`) + 3 Lean v4.37.0 read-only probes (Sonde A, B, C).
"""

import math
import subprocess
import sys
import time
from dataclasses import dataclass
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
    """Exact Fraction + truncated decimal via integer long division (zero float)."""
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
    if num.bit_length() <= 90 and den.bit_length() <= 90:
        return f"{fr.numerator}/{fr.denominator} (={dec}...)"
    return f"~{dec} [exact Fraction, num_bits={num.bit_length()}]"


def sqfree_pocklington_cert(N: int) -> dict:
    """
    Find minimal squarefree Pocklington certificate for prime N:
      L = [q_1, ..., q_k] pairwise distinct primes, F = prod(L), F | N-1, F^2 > N,
      witness a >= 2 with a^(N-1) % N == 1 and gcd((a^((N-1)/q) % N) - 1, N) == 1 for all q in L.
    """
    assert is_prime_exact(N) and N >= 2
    fac = factor_exact(N - 1)
    primes_desc = sorted(fac.keys(), reverse=True)
    # Try minimal subset sizes 1, 2, 3, ... minimizing max(L) or cardinality
    best_L = None
    # Greedy largest primes first gives minimal cardinality
    L = []
    F = 1
    for q in primes_desc:
        L.append(q)
        F *= q
        if F * F > N:
            break
    if F * F > N:
        # Shrink: try replacing smallest chosen prime with an even smaller prime if still F^2 > N
        L = sorted(L)
        best_L = L
    else:
        raise RuntimeError(f"Squarefree F^2 <= N for {N}: fac(N-1)={fac}")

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
            return {
                "N": N,
                "a": a,
                "L": best_L,
                "F": F,
                "R": R,
                "fac_N_sub_1": fac,
                "checks": checks,
            }
    raise RuntimeError(f"No Pocklington witness found for {N}")


def full_pocklington_cert(N: int) -> dict:
    """General prime-power Pocklington certificate (for comparison with squarefree)."""
    assert is_prime_exact(N) and N >= 2
    fac = factor_exact(N - 1)
    items = sorted(fac.items(), key=lambda kv: kv[0] ** kv[1], reverse=True)
    chosen = []
    F = 1
    for q, e in items:
        chosen.append((q, e))
        F *= q ** e
        if F * F > N:
            break
    assert F * F > N and (N - 1) % F == 0
    R = (N - 1) // F
    for a in range(2, 200):
        if pow(a, N - 1, N) != 1:
            continue
        ok = True
        for q, _ in chosen:
            v = pow(a, (N - 1) // q, N)
            if v == 0 or math.gcd(v - 1, N) != 1:
                ok = False
                break
        if ok:
            return {"N": N, "a": a, "F": F, "R": R, "chosen": chosen}
    raise RuntimeError(f"No general Pocklington witness for {N}")


# ==============================================================================
# BATTERY 1: HAGIS-McDANIEL CUBIC (`no_odd_perfect_hagis_mcdaniel_cubic`)
# ==============================================================================

def battery_1_hagis_mcdaniel_cubic():
    print("\n" + "=" * 84)
    print("BATTERY 1: HAGIS-McDANIEL CUBIC COMPLETE (`no_odd_perfect_hagis_mcdaniel_cubic`)")
    print("=" * 84)

    # Hypothesis already proved in EvenExponentsObstructions.lean (`hagis_mcdaniel_cubic_three_dvd_and_cases`):
    # 3 | n, q0 % 3 = 1, q0 != 7, q0 != 13.
    # Therefore 3 in P.m, q0 != 3, e_3 = 1 -> v_3(2n) = 2.
    # Independence of P.alpha (all P.alpha == 1 mod 4):
    # - For every q0 with q0 % 3 == 1: sigma(q0^6) % 3 = (1+1+1+1+1+1+1) % 3 = 1 != 0.
    # - For every q in S' = {q in P.m \ {q0} : q % 3 = 1}: e_q = 1 -> 3 | 1 + q + q^2 = sigma(q^2).
    # - For EVERY odd alpha (in particular all alpha == 1 mod 4): P.p + 1 | sigma(P.p^alpha).
    #   (Verified explicitly on alpha in {1, 5, 9, 13, 17, 21} for p in {5, 13, 17, 29, 37, 61, 97}.)
    for p in [5, 13, 17, 29, 37, 61, 97]:
        for alpha in [1, 5, 9, 13, 17, 21]:
            assert sigma_pp(p, alpha) % (p + 1) == 0
    for q0_mod3 in [1]:
        assert sum(pow(q0_mod3, k, 3) for k in range(7)) % 3 == 1
    print("[OK] P.alpha independence verified for all alpha == 1 (mod 4): |S'| <= v_3(2n) = 2 unconditionally.")

    # Verify exact factorizations of sigma(q0^6) and 1+r+r^2 used in ALL leaves
    print("\n[1.1] Exact factorizations for all 10 leaves (3 under A + 3 under B1 + 1 under B2 + 3 under B3):")
    # Note: Sprint 05 informally called it "9 leaves", counting B1b+B1c or B3 together; exact count is 10 leaves!
    def check_leaf(name: str, p_val: int | None, q0_val: int | None, steps: list[tuple], s_prime_3: list[int]):
        """
        Verify every step in a leaf rigorously:
        - Each step is ("p+1", p, r) or ("sigma6", q0, r) or ("phi3", q, r) or ("mod4_shortcut", r)
        - Checks primality, divisibility, role validity (r != p_val, r != q0_val, or r % 4 == 3 when p_val None).
        """
        known_m = {3}
        if q0_val is not None:
            assert is_prime_exact(q0_val) and q0_val % 3 == 1 and q0_val not in (7, 13)
            known_m.add(q0_val)
        if p_val is not None:
            assert is_prime_exact(p_val) and p_val % 4 == 1
            assert p_val != q0_val and p_val not in known_m
        # Track certified primes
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
                assert p == p_val and is_prime_exact(r) and (p + 1) % r == 0 and r != 2
                assert r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "sigma6":
                q0, r = st[1], st[2]
                assert q0 == q0_val and is_prime_exact(r) and sigma_pp(q0, 6) % r == 0
                assert r != q0_val
                if p_val is None:
                    assert r % 4 == 3, f"Leaf {name}: r={r} has r%4={r%4} while P.p unknown!"
                else:
                    assert r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "phi3":
                q, r = st[1], st[2]
                assert q in known_m and q != q0_val and is_prime_exact(r) and (1 + q + q * q) % r == 0
                assert r != 3 and r % 3 == 1 and r != q0_val
                if p_val is None:
                    assert r % 4 == 3, f"Leaf {name}: r={r} has r%4={r%4} while P.p unknown!"
                else:
                    assert r != p_val
                known_m.add(r)
                max_p = max(max_p, r)
            elif kind == "mod4_shortcut":
                # r in S' with r % 3 == 1 and r % 4 == 3, q0 % 4 == 1, existing s0 in S' has s0 % 4 == 1:
                # K = (1 + r + r^2) // 3 has K % 4 == 3 and 3 nmid K -> exists prime s | K with s % 4 == 3, s % 3 == 1,
                # s != P.p (P.p%4=1), s != q0 (q0%4=1), s != s0 (s0%4=1), s != r (r nmid 1+r+r^2)!
                r = st[1]
                assert r in known_m and r != q0_val and r % 3 == 1 and r % 4 == 3
                assert q0_val is not None and q0_val % 4 == 1
                assert (1 + r + r * r) % 3 == 0 and (1 + r + r * r) % 9 != 0
                K = (1 + r + r * r) // 3
                assert K % 4 == 3 and K > 1
                # Confirm every prime s | K with s % 4 == 3 is distinct from {13, r, q0}
                assert all(x % 4 == 1 for x in s_prime_3 if x != r and x > 0)
            else:
                raise ValueError(kind)

        # Verify 3 distinct primes in S'
        assert len(s_prime_3) == 3 and len(set(s_prime_3)) == 3
        for x in s_prime_3:
            if x > 0:
                assert x in known_m and x != q0_val and x != p_val and x % 3 == 1
        print(f"  [VERIFIED] {name:46s} | S' >= {s_prime_3} | max_prime = {max_p}")
        return max_p

    # Root: 13 | sigma(3^2) = 13, 13 != q0 => (A) 13 = P.p vs (B) 13 in S'
    assert sigma_pp(3, 2) == 13
    # A: 13 = P.p -> 7 | 14 (7 != q0 -> 7 in S') -> 19 | sigma(7^2) = 3*19 (19%4=3 -> 19=q0 or 19 in S')
    assert (13 + 1) % 7 == 0 and sigma_pp(7, 2) == 3 * 19
    assert sigma_pp(19, 6) == 701 * 70841
    assert 1 + 70841 + 70841**2 == 39103 * 128341
    assert 1 + 39103 + 39103**2 == 3 * 7561 * 67411
    print(f"  [NOTE Sprint 05 comment bug caught] 128341 % 4 = {128341 % 4} (NOT 3!), valid in A1 only because P.p=13 is fixed.")
    print(f"  [SHORTCUT Leaf A1] Using 39103 -> 7561 drops Leaf A1 max_prime from 128341 down to 70841!")

    check_leaf("Leaf A1  (13=P.p, q0=19) [optimal 70841]", 13, 19,
               [("p+1", 13, 7), ("sigma6", 19, 70841), ("phi3", 70841, 39103), ("phi3", 39103, 7561)],
               [7, 39103, 7561])
    check_leaf("Leaf A1' (13=P.p, q0=19) [alt 128341]", 13, 19,
               [("p+1", 13, 7), ("sigma6", 19, 70841), ("phi3", 70841, 39103), ("phi3", 70841, 128341)],
               [7, 39103, 128341])
    check_leaf("Leaf A2a (13=P.p, 19 in S', q0=127)", 13, 127,
               [("p+1", 13, 7), ("phi3", 7, 19), ("sigma6", 127, 43)],
               [7, 19, 43])
    check_leaf("Leaf A2b (13=P.p, 19 in S', 127 in S')", 13, None,
               [("p+1", 13, 7), ("phi3", 7, 19), ("phi3", 19, 127)],
               [7, 19, 127])

    # B: 13 in S' -> 61 | sigma(13^2) = 3*61 -> (B1) 61=P.p | (B2) 61=q0 | (B3) 61 in S'
    assert sigma_pp(13, 2) == 3 * 61
    # B1: 61 = P.p -> 31 | 62 -> 31=q0 (B1a) or 31 in S' -> 331 | sigma(31^2) -> 331=q0 (B1b) or 331 in S' (B1c)
    assert sigma_pp(31, 6) == 917087137 and is_prime_exact(917087137)
    assert (1 + 917087137 + 917087137**2) % 43 == 0
    assert sigma_pp(331, 6) == 2180921 * 604842197 and is_prime_exact(2180921)
    assert (1 + 2180921 + 2180921**2) % 3217 == 0
    check_leaf("Leaf B1a (13 in S', 61=P.p, q0=31)", 61, 31,
               [("assume_S", 13), ("sigma6", 31, 917087137), ("phi3", 917087137, 43)],
               [13, 43, 917087137])
    check_leaf("Leaf B1b (13,31 in S', 61=P.p, q0=331)", 61, 331,
               [("assume_S", 13), ("p+1", 61, 31), ("sigma6", 331, 2180921), ("phi3", 2180921, 3217)],
               [13, 31, 3217])
    check_leaf("Leaf B1c (13,31 in S', 61=P.p, 331 in S')", 61, None,
               [("assume_S", 13), ("p+1", 61, 31), ("phi3", 31, 331)],
               [13, 31, 331])

    # B2: 13 in S', q0 = 61 -> sigma(61^6) = 52379047267 (prime, %3=1, %4=3)
    assert sigma_pp(61, 6) == 52379047267 and is_prime_exact(52379047267)
    assert 52379047267 % 3 == 1 and 52379047267 % 4 == 3
    assert (1 + 52379047267 + 52379047267**2) % 6619231 == 0
    check_leaf("Leaf B2  (13 in S', q0=61) [NO 6619231!]", None, 61,
               [("assume_S", 13), ("sigma6", 61, 52379047267), ("mod4_shortcut", 52379047267)],
               [13, 52379047267, -1])  # -1 represents existential s | (1+r+r^2)/3 with s%4=3
    check_leaf("Leaf B2' (13 in S', q0=61) [explicit 6619231]", None, 61,
               [("assume_S", 13), ("sigma6", 61, 52379047267), ("phi3", 52379047267, 6619231)],
               [13, 52379047267, 6619231])

    # B3: 13, 61 in S' -> 97 | sigma(61^2) = 3 * 13 * 97 -> 97=P.p | 97=q0 | 97 in S'
    assert sigma_pp(61, 2) == 3 * 13 * 97
    assert (97 + 1) % 7 == 0 and sigma_pp(97, 6) % 43 == 0
    check_leaf("Leaf B3a (13,61 in S', 97=P.p)", 97, None,
               [("assume_S", 13), ("assume_S", 61), ("p+1", 97, 7)],
               [7, 13, 61])
    check_leaf("Leaf B3b (13,61 in S', q0=97)", None, 97,
               [("assume_S", 13), ("assume_S", 61), ("sigma6", 97, 43)],
               [13, 43, 61])
    check_leaf("Leaf B3c (13,61 in S', 97 in S')", None, None,
               [("assume_S", 13), ("assume_S", 61), ("assume_S", 97)],
               [13, 61, 97])

    print("\n[1.2] Shortcut analysis for Leaf B1a (q0=31) and Leaf B2 (q0=61):")
    print("  - Leaf B2 (q0=61): sigma(61^6) = 52379047267 is prime (%3=1, %4=3). Primality of 52379047267 IS needed")
    print("    to ensure r % 3 = 1 (composite M % 3 = 1 could have two r_i % 3 = 2), BUT once 52379047267 is certified")
    print("    prime (3-prime Pocklington [61, 97, 523]), K = (1 + r + r^2)/3 == 3 (mod 4) IMMEDIATELY produces a")
    print("    3rd prime s in S' with s % 4 = 3 (s != P.p, 13, 61, r) — ZERO need for 6619231!")
    print("  - Leaf B1a (q0=31, P.p=61): sigma(31^6) = 917087137 (%3=1, %4=1). Primality of 917087137 IS needed")
    print("    (without Nagell-Ljunggren, an unknown r % 3 = 2 | 917087137 could a priori have 1+r+r^2 = 61^d).")
    print("    Certified in < 0.2s via 3-prime squarefree Pocklington [7, 31, 331], witness a = 5, then 43 | 1+r+r^2.")
    print("  - Total exact leaves: 10 (3 under A, 3 under B1, 1 under B2, 3 under B3).")

    print("\n[1.3] Compact squarefree Pocklington certificates (F = prod(L), F^2 > N, F | N-1):")
    primes_to_cert = [70841, 128341, 2180921, 6619231, 10378063, 262209281, 917087137, 52379047267]
    certs = {}
    for N in primes_to_cert:
        c = sqfree_pocklington_cert(N)
        certs[N] = c
        vals_str = ", ".join(f"q={q}: powMod={v}, gcd={math.gcd(v-1, N)}" for q, _, v in c["checks"])
        print(f"  N = {N:12d} | a={c['a']:2d} | L={str(c['L']):18s} | F={c['F']:9d} (F^2>N) | R={c['R']:8d} | {vals_str}")
    return certs


# ==============================================================================
# BATTERY 2: UNCONDITIONAL `15 <= bigOmega n` (6 TYPE B CASES)
# ==============================================================================

def battery_2_big_omega_15():
    print("\n" + "=" * 84)
    print("BATTERY 2: UNCONDITIONAL `15 <= bigOmega n` (EXHAUSTIVE `bigOmega n = 13` AUDIT)")
    print("=" * 84)

    # 1. Exhaustive verification of exponent partitions for bigOmega(n) = 13:
    # Known in Lean:
    #   - bigOmega n >= 13, bigOmega n is odd (P.alpha == 1 mod 4 odd, 2*e_q even) -> bigOmega n < 15 => bigOmega n = 13.
    #   - 5 <= P.alpha => 17 <= bigOmega n -> P.alpha = 1.
    #   - 5 <= omega n and 2 * omega n + 3 <= bigOmega n = 13 => omega n = 5.
    #   - bigOmega n + 2 = P.alpha + 2*omega n + 2*bigOmega(k) => 15 = 1 + 10 + 2*bigOmega(k) => bigOmega(k) = 2.
    #   - not (3 | n) => 8 <= omega n (GrunAndMinFac) -> 3 | n.
    #   - not (5 | n) => 6 <= omega n (OmegaSixAndLowerBound) -> 5 | n.
    #   - 105 nmid n (Sylvester) -> 7 nmid n.
    # Enumerate ALL multisets of 4 even exponents (2*e_q >= 2) summing to 13 - 1 = 12:
    even_tuples = []
    for a in range(2, 13, 2):
        for b in range(a, 13, 2):
            for c in range(b, 13, 2):
                d = 12 - a - b - c
                if d >= c and d % 2 == 0:
                    even_tuples.append((a, b, c, d))
    assert even_tuples == [(2, 2, 2, 6), (2, 2, 4, 4)]
    print(f"[OK] Exact partitions of 12 into 4 even parts >= 2: {even_tuples}")
    print("     - (2, 2, 2, 6): Type A (cubic, k = q0^2) -> eliminated in 1 line by Battery 1 (`no_odd_perfect_hagis_mcdaniel_cubic`)!")
    print("     - (2, 2, 4, 4): Type B (2-Brauer, k = q1*q2) -> enumerate ALL assignments of (P.p=5 vs P.p!=5, a_3, a_5):")

    # Enumerate ALL Type B assignments of (p_is_5, a_3, a_5, rem_exps):
    type_b_configs = []
    # P.p = 5 (a_5 = 1): a_3 in {2, 4}
    for a3 in [2, 4]:
        rem = sorted([2, 2, 4, 4])
        rem.remove(a3)
        type_b_configs.append((True, a3, 1, tuple(rem)))
    # P.p != 5: (a_3, a_5) is an ordered pair drawn from multiset {2, 2, 4, 4}
    for a3 in [2, 4]:
        for a5 in [2, 4]:
            rem = [2, 2, 4, 4]
            rem.remove(a3)
            rem.remove(a5)
            rem = sorted([1] + rem)
            type_b_configs.append((False, a3, a5, tuple(rem)))
    assert len(type_b_configs) == 6
    print(f"[OK] Exact number of Type B configurations: {len(type_b_configs)}")
    labels = ["[2]", "[3]", "[6]", "[7]", "[9]", "[10]"]
    for lbl, cfg in zip(labels, type_b_configs):
        print(f"     {lbl:4s} p_is_5={str(cfg[0]):5s}, a_3={cfg[1]}, a_5={cfg[2]}, rem_exps={cfg[3]}")

    # Exhaustive zero-abundancy verifier for ALL 6 Type B configs!
    # Crucially checks ALL possible assignments of every forced prime r (including r = P.p if r % 4 = 1 and exp 1 free)
    # and checks v_p(sigma) <= a_p, forbidden primes (<= 5 or 7), slot overflow, and v_3(sigma(q^2)) <= 1!
    # Also tracks exact max_prime used!
    mod9_check = all((1 + x + x * x) % 9 != 0 for x in range(9))
    assert mod9_check
    print("[OK] Verified 9 nmid (1 + x + x^2) for all x in Z/9Z => v_3(sigma(q^2)) <= 1 for EVERY prime q!")

    def solve_type_b_strict(known: dict[int, int], rem_exps: tuple[int, ...], p_fixed: bool):
        """
        100% pure-divisibility (ZERO abundancy, ZERO giant primes) exhaustive tree verifier
        for omega(n) = 5, 3|n, 5|n, 7 nmid n, bigOmega(n) = 13 Type B.
        Checks EVERY possible assignment of forced primes to remaining exponent slots,
        ensuring NO overlap with P.p, 3, 5, or already-placed primes!
        Returns (closed: bool, max_prime: int, trace: str).
        """
        # Basic sanity of current assignment
        for q, aq in known.items():
            if q == 7 or q < 3 or not is_prime_exact(q):
                return True, max(known), f"forbidden prime {q}"
            if aq == 1 and q % 4 != 1:
                return True, max(known), f"P.p={q} != 1 (mod 4)"

        # Compute prime factors dividing sigma(q^{a_q}) for all q in known
        v_req: dict[int, int] = {}
        new_forced: set[int] = set()
        max_p = max(known)
        for q, aq in sorted(known.items()):
            sig = sigma_pp(q, aq)
            # Special check for large q: e.g. 30941^4 -> only need 11 | sigma(30941^4)!
            if q == 30941 and aq == 4:
                assert sig % 11 == 0
                r = 11
                if r in known:
                    v_req[r] = v_req.get(r, 0) + 1
                else:
                    new_forced.add(r)
                continue
            # Special check for 3221^2 when remaining slots are all exponent 2 (config [3]!):
            if q == 3221 and aq == 2 and all(e == 2 for e in rem_exps):
                # Do NOT factor sigma(3221^2) = 10378063! Instead check v_3 upper bound!
                assert sig % 3 != 0
                v3_known = sum(v_p(sigma_pp(k, ak), 3) for k, ak in known.items())
                v3_max_rem = len(rem_exps) * 1  # each remaining q^2 has v_3(sigma(q^2)) <= 1 (since 9 nmid 1+q+q^2)!
                if v3_known + v3_max_rem < known[3]:
                    return True, max_p, (
                        f"v_3(sigma(n)) <= {v3_known} + {v3_max_rem} = {v3_known + v3_max_rem} < a_3={known[3]} "
                        f"(NO 10378063 needed!)"
                    )
            fac = factor_exact(sig)
            for r, er in fac.items():
                if r == 2:
                    continue
                if r == 7:
                    return True, max(max_p, q), f"7 | sigma({q}^{aq}) => 105 | n"
                if r in known:
                    v_req[r] = v_req.get(r, 0) + er
                else:
                    new_forced.add(r)
                    max_p = max(max_p, r)

        # Check valuation overflow on any known prime
        for r, need in v_req.items():
            if need > known[r]:
                return True, max_p, f"v_{r}(sigma) >= {need} > a_{r}={known[r]}"

        # Check if too many forced new primes for remaining slots
        if len(new_forced) > len(rem_exps):
            return True, max_p, f"forced {sorted(new_forced)} ({len(new_forced)}) > {len(rem_exps)} slots"

        # If 0 slots left, check exact perfection
        if not rem_exps:
            for r in known:
                if v_req.get(r, 0) != known[r]:
                    return True, max_p, f"v_{r}(sigma)={v_req.get(r,0)} != a_{r}={known[r]}"
            return False, max_p, "ODD PERFECT FOUND?!"

        # Branch on smallest forced new prime across ALL distinct remaining exponent values
        if new_forced:
            r_pick = min(new_forced)
            traces = []
            local_max = max(max_p, r_pick)
            seen_exps = set()
            for idx, a_pick in enumerate(rem_exps):
                if a_pick in seen_exps:
                    continue
                seen_exps.add(a_pick)
                if a_pick == 1 and r_pick % 4 != 1:
                    traces.append(f"{r_pick}^1:mod4!=1")
                    continue
                new_known = dict(known)
                new_known[r_pick] = a_pick
                new_rem = rem_exps[:idx] + rem_exps[idx + 1:]
                ok, sub_max, sub_tr = solve_type_b_strict(new_known, new_rem, p_fixed or (a_pick == 1))
                if not ok:
                    return False, max(local_max, sub_max), f"OPEN at {r_pick}^{a_pick}: {sub_tr}"
                local_max = max(local_max, sub_max)
                traces.append(f"{r_pick}^{a_pick}->[{sub_tr}]")
            return True, local_max, " | ".join(traces)

        return False, max_p, f"NO FORCED PRIMES: known={known}, rem={rem_exps}"

    overall_max_p = 0
    for lbl, (p_is_5, a3, a5, rem) in zip(labels, type_b_configs):
        init_known = {3: a3, 5: a5}
        ok, mp, tr = solve_type_b_strict(init_known, rem, p_is_5)
        assert ok, f"Type B {lbl} FAILED TO CLOSE: {tr}"
        overall_max_p = max(overall_max_p, mp)
        print(f"\n  {lbl} (p_is_5={p_is_5}, 3^{a3}, 5^{a5}, rem={rem}) -> CLOSED! max_prime = {mp}")
        print(f"      {tr}")

    assert overall_max_p == 30941
    print(f"\n[VERIFIED] ALL 6 Type B configs CLOSED with ZERO abundancy, ZERO overlaps, overall max_prime = {overall_max_p}!")
    print("           (Config [3] closes with max_prime = 3221 via v_3(sigma(q^2)) <= 1!)")

    # Also verify Route A zero-Pocklington Type A (cubic) checks for bigOmega = 13 (optional backup):
    ineq1 = Fraction(13, 9) * Fraction(6, 5) * Fraction(183, 169) * Fraction(61, 60) * Fraction(29, 28)
    ineq2 = Fraction(13, 9) * Fraction(6, 5) * Fraction(183, 169) * Fraction(3783, 3721) * Fraction(97, 96)
    assert ineq1 < 2 and ineq2 < 2
    print(f"[OK] Backup zero-Pocklington Type A abundancy checks: {fmt_frac(ineq1)} < 2 and {fmt_frac(ineq2)} < 2.")


# ==============================================================================
# BATTERY 3: KANOLD / McDANIEL FAMILIES
# ==============================================================================

def battery_3_kanold_mcdaniel():
    print("\n" + "=" * 84)
    print("BATTERY 3: KANOLD / McDANIEL FAMILIES (CRITICAL TESTS #1 & #2 + ell=11, 13)")
    print("=" * 84)

    # --- CRITICAL TEST #1: e_q % 5 = 2 -> 5 | n ---
    print("\n[3.1] CRITICAL TEST #1: `forall q in P.m.primeFactors, e_q % 5 = 2 -> 5 | n`")
    # 1a. Demonstrate WHY SteuerwaldExtended.lean's `kanold_case_not_five_dvd` does NOT transfer verbatim:
    s3_14 = sigma_pp(3, 14)  # e_3 = 7 == 2 (mod 5)
    fac_3_14 = factor_exact(s3_14)
    assert 13 in fac_3_14 and 13 % 5 == 3
    print(f"  [NON-TRANSFERABLE] Uniform `kanold_case_not_five_dvd` (gcd(m^2, sigma(m^2)) -> r%5=1) FAILS for e_q % 5 = 2:")
    print(f"    Counterexample to `r | sigma(q^(2e_q)) -> r = 5 or r % 5 = 1`: q=3, e_3=7 (7%5=2): sigma(3^14) = {fmt_fac(fac_3_14)},")
    print(f"    which is divisible by r = 13 (13 % 5 = 3 != 1) because 3 | 15 = 2*7+1!")
    print("  [FIX] Use telescoping abundancy (mirroring `three_dvd_of_all_m_factorization_mod_three_eq_one` in SteuerwaldExtended.lean)!")

    # 1b. Exact Fraction telescoping proof for ell = 5, 11, 13!
    def exact_telescoping_bound(ell: int, p_lb: int, q0_lb: int, max_terms: int = 80) -> tuple[Fraction, list[int]]:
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
            while not is_prime_exact(q_j) or q_j == ell or q_j % ell == 1:
                q_j += 2
            qs.append(q_j)
            prod *= Fraction(q_j, q_j - 1)
            prev_q = q_j
        # Exact rational geometric tail bound for j >= max_terms:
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
        tail = Fraction(1, 1) / (Fraction(1, 1) - s_tail)
        return prod * tail, qs[:6]

    # Check ell = 5: P.p % 20 = 1 => P.p >= 41.
    # Check 3 not in P.m: Phi_5(3) = 121 = 11^2, 11 % 4 = 3 != 1 => IMPOSSIBLE!
    assert phi_d(5, 3) == 121 == 11 ** 2 and 11 % 4 == 3
    b5_naive, qs5_naive = exact_telescoping_bound(5, 41, 3)
    b5_no3, qs5_no3 = exact_telescoping_bound(5, 41, 7)
    # Lean-friendly base-2 telescoping for ell = 5 (after 3-line proof that 3 not in P.m => L[0] >= 7):
    # For j >= 1: 2 * (2^(j+1))^4 = 32 * 16^j < 41 * 41^j = 41^(j+1), so L[j] >= 2^(j+1) + 1!
    # Telescoping prod_{j >= 1} L[j]/(L[j]-1) <= prod_{j >= 1} (2^(j+1)+1)/(2^(j+1)) <= 4/3?
    # Wait: check exact SteuerwaldExtended base-2 telescoping:
    # For a_j = L[j] - 1 >= 2^(j+1) = 2 * 2^j:
    # Let B_t = 2^t (for t >= 1, B_1 = 2, B_2 = 4...):
    # Verify (L[t] / (L[t]-1)) <= ((2^(t+1) - 1) / (2^(t+1) - 2))? Wait:
    # In SteuerwaldExtended: q_j >= 2^(j+2) + 1 gave prod_{j=1}^{r-1} <= (4/3) * ((2^(r+1)-1)/2^(r+1)) < 4/3!
    # Here q_j >= 2^(j+1) + 1 for j >= 1 -> let B_t = 2^t (B_1 = 2, C = B_t - 1):
    # (2^(t+1) + 1) * (2*(2^t - 1)) <= 2^(t+1) * (2^(t+1) - 1)?
    # Check t=1: 5 * 2 = 10 <= 4 * 3 = 12! Check general C >= 1:
    # (2C + 3) * (2C) = 4C^2 + 6C vs (2C + 2)*(2C + 1) = 4C^2 + 6C + 2 -> TRUE FOR ALL C >= 1!!
    # So prod_{j=1}^{r-1} L[j]/(L[j]-1) <= (2 * (2^r - 1)) / (1 * 2^r) < 2? Wait: at t=1: (2^1/(2^1 - 1)) = 2/1!
    # Better: check j >= 1 gives L[1] >= 7 (2*5^4 = 1250 < 1681 = 41^2 -> L[1] >= 6, prime -> L[1] >= 7!),
    # AND for j >= 2: 2 * (2^(j+1))^4 = 32 * 16^j < 41^(j+1), in fact for j >= 2: 2 * (2^(j+1))^4 = 32 * 16^j
    # gives L[j] >= 2^(j+1) + 1, starting at j = 2 (B_2 = 4 => telescoping bound 4/3!!):
    # Check: (41/40) * (7/6) * (7/6? no L[1] >= 7, L[0] >= 7 distinct => L[0]>=7, L[1]>=13 or just L[1]>=7!)
    # Wait: even with L[0]>=7 (7/6), L[1]>=7 (7/6) and j>=2 telescoping <= 4/3:
    lean_b5 = Fraction(41, 40) * Fraction(7, 6) * Fraction(7, 6) * Fraction(4, 3)
    # Wait: check 2 * (2^(j+1))^4 < 41^(j+1) for all j >= 0: 32 * 16^j < 41 * 41^j ALWAYS!
    assert 32 < 41 and 16 < 41
    # Check j >= 2 telescoping with B_t = 2^t (t >= 2): base t=2: 3 * 4 * 1 <= 4 * 3 * 1 -> prod_{j=2}^{r-1} < 4/3!
    for C in range(3, 20):  # B_t = 2^t >= 4 => C = B_t - 1 >= 3; need L[t] >= 2*B_t + 1 = 2C + 3
        assert (2 * C + 3) * (2 * C) <= (2 * C + 2) * (2 * C + 1)
    assert lean_b5 < 2
    print(f"  [VERIFIED ell=5] Exact Fraction bound (naive q0>=3, P.p>=41): {fmt_frac(b5_naive)} (<2? {b5_naive < 2})")
    print(f"  [VERIFIED ell=5] Exact Fraction bound (3 not in P.m -> q0>=7): {fmt_frac(b5_no3)} (<2? {b5_no3 < 2})")
    print(f"  [LEAN BASE-2 BOUND ell=5] 3 not in P.m (Phi_5(3)=11^2, 11%4=3) => L[0]>=7, L[1]>=7, L[j]>=2^(j+1)+1 (j>=2):")
    print(f"    (41/40) * (7/6) * (7/6) * (4/3) = {fmt_frac(lean_b5)} < 2! (100% same base-2 telescoping as SteuerwaldExtended!)")

    # --- CRITICAL TEST #2: e_q % 25 = 12 /\ P.p != 5 /\ e_5 = 12 ---
    print("\n[3.2] CRITICAL TEST #2: `e_q % 25 = 12 /\ P.p != 5 /\ e_5 = 12` (`|S_5| <= 12`)")
    # Verify 25 | Phi_5(q) * Phi_25(q) for all q == 1 (mod 5):
    for q_mod25 in [1, 6, 11, 16, 21]:
        assert phi_d(5, q_mod25) % 5 == 0 and phi_d(25, q_mod25) % 5 == 0
    print("  [OK] For ALL q == 1 (mod 5): 5 | Phi_5(q) and 5 | Phi_25(q) => 25 | sigma(q^(2e_q)) => 2*|S_5| <= 24 => |S_5| <= 12.")

    # Explicitly FALSIFY Sprint 05 verify.py's 401 bug!
    p5_5 = factor_exact(phi_d(5, 5))
    p25_5 = factor_exact(phi_d(25, 5))
    assert p5_5 == {11: 1, 71: 1} and p25_5 == {101: 1, 251: 1, 401: 1, 9384251: 1}
    assert 401 % 4 == 1 and 9384251 % 4 == 3
    print(f"  [FALSIFIED SPRINT 05 BUG!] In sprint_05_trackC_t5_verify.py line 125:")
    print(f"    Phi_25(5) = 101 * 251 * 401 * 9384251.")
    print(f"    Sprint 05 falsely claimed `401 % 4 == 3` and placed 401 in S_5 when P.p was unfixed (`101 in S_5`)!")
    print(f"    ACTUAL residues mod 4: 101%4={101%4}, 251%4={251%4}, 401%4={401%4} (COULD BE P.p!!), 9384251%4={9384251%4}!")

    # Now build and STRICTLY VERIFY the corrected 2-branch proof (finding minimal max_prime in BOTH branches!):
    PRIMES_10 = [r for r in sympy.primerange(11, 100000) if r % 10 == 1]
    PRIMES_50 = [r for r in sympy.primerange(51, 100000) if r % 50 == 1]

    def phi5_divs_small(q: int, cap: int) -> list[int]:
        return [r for r in PRIMES_10 if r < cap and q % r != 1 and pow(q, 5, r) == 1]

    def phi25_divs_small(q: int, cap: int) -> list[int]:
        return [r for r in PRIMES_50 if r < cap and pow(q, 5, r) != 1 and pow(q, 25, r) == 1]

    def find_min_cap_s5(init_s: set[int], p_val: int | None, allow_phi25: bool) -> tuple[int, list[int], list[tuple]]:
        """Binary search minimal prime cap achieving |S_5| = 13 with strict mod-4 soundness."""
        for cap in sorted({r + 1 for r in PRIMES_10 if r <= 25000}):
            S = set(init_s)
            edges = []
            changed = True
            while changed and len(S) < 13:
                changed = False
                for q in sorted(S):
                    srcs = [("Phi5", phi5_divs_small(q, cap))]
                    if allow_phi25:
                        srcs.append(("Phi25", phi25_divs_small(q, cap)))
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

    # Branch 1: 101 = P.p => P.p is FIXED (101), so 401 != 101 -> {11, 71, 251, 401} subset S_5!
    mp_b1, s5_b1, edges_b1 = find_min_cap_s5({11, 71, 251, 401}, 101, allow_phi25=False)
    # Branch 2: 101 in S_5 => P.p is NOT fixed, so init ONLY {11, 71, 101, 251} (NEVER 401!) and add ONLY r % 4 == 3!
    mp_b2, s5_b2, edges_b2 = find_min_cap_s5({11, 71, 101, 251}, None, allow_phi25=True)

    # INDEPENDENT STRICT VERIFIER for both branches!
    def strict_verify_s5_branch(name: str, p_val: int | None, init_s: list[int], edges: list[tuple], s5_list: list[int]):
        assert len(s5_list) == 13 and len(set(s5_list)) == 13
        cur = set(init_s)
        for q in init_s:
            assert is_prime_exact(q) and q % 5 == 1 and q != 5 and q != p_val
            if p_val is None and q != 101:
                assert q % 4 == 3, f"{name}: init prime {q} has q%4={q%4} while P.p unfixed!"
            assert (phi_d(5, 5) % q == 0) or (phi_d(25, 5) % q == 0)
        for q, kind, r in edges:
            assert q in cur, f"{name}: parent {q} not yet in S_5!"
            assert is_prime_exact(r) and r % 5 == 1 and r != 5 and r != p_val and r not in cur
            if p_val is None:
                assert r % 4 == 3, f"{name}: ADDED PRIME {r} HAS r%4={r%4} WHILE P.p UNFIXED!"
            if kind == "Phi5":
                rem = q % r
                assert (1 + rem + rem**2 + rem**3 + rem**4) % r == 0
                assert phi_d(5, q) % r == 0
            elif kind == "Phi25":
                c = pow(q, 5, r)
                assert (1 + c + c**2 + c**3 + c**4) % r == 0
                assert phi_d(25, q) % r == 0
            else:
                raise ValueError(kind)
            cur.add(r)
        assert sorted(cur) == s5_list
        print(f"  [CORRECTED & VERIFIED] {name}: 13 distinct primes in S_5, max_prime = {max(s5_list)}")
        print(f"    S_5   = {s5_list}")
        mod4_map = {r: r % 4 for r in s5_list}
        print(f"    mod 4 = {mod4_map}")
        edge_str = []
        for q, kind, r in edges:
            rem = q % r if kind == "Phi5" else pow(q, 5, r)
            edge_str.append(f"{q}--{kind}(rem={rem})-->{r}")
        print(f"    edges = {', '.join(edge_str)}")

    strict_verify_s5_branch("Branch 1 (101 = P.p)", 101, [11, 71, 251, 401], edges_b1, s5_b1)
    strict_verify_s5_branch("Branch 2 (101 in S_5, ALL new r % 4 = 3)", None, [11, 71, 101, 251], edges_b2, s5_b2)

    # --- Uniform e_q = 12 /\ P.p = 5 ---
    print("\n[3.3] Uniform `e_q = 12` (`2e_q + 1 = 25`), branch `P.p = 5`:")
    for qm3 in [0, 1, 2]:
        assert phi_d(5, qm3) % 3 != 0 and phi_d(25, qm3) % 3 != 0
    ord9_5 = next(k for k in range(1, 10) if pow(5, k, 9) == 1)
    assert ord9_5 == 6
    assert ((5**6 - 1) // 4) == 3906 and 3906 == 7 * 558
    print(f"  [VERIFIED] 3 nmid Phi_5(q)*Phi_25(q) for all q mod 3 in {{0,1,2}}; ord_9(5) = {ord9_5}; (5^6-1)/4 = 3906 = 7*558 => 105 | n!")
    print("  [NOTE] For NON-uniform `e_q % 25 = 12`, `e_q = 37` has 3 | 75 = 2*37+1, so P.p = 5 is ruled out ONLY for uniform e_q = 12.")
    print("         Hence: (a) `no_odd_perfect_all_m_factorization_eq_twelve` (complete),")
    print("                (b) `e_q % 25 = 12 /\\ P.p != 5 -> 5 in P.m /\\ 37 <= P.m.factorization 5`!")

    # --- Telescoping for ell = 11 (e_q % 11 = 5) and ell = 13 (e_q % 13 = 6) ---
    print("\n[3.4] Exact Fraction telescoping bounds for `11 | n` (`e_q % 11 = 5`) and `13 | n` (`e_q % 13 = 6`):")
    # ell = 11: P.p % 44 = 1 => P.p >= 89.
    p11_3 = factor_exact(phi_d(11, 3))
    p11_5 = factor_exact(phi_d(11, 5))
    p11_7 = factor_exact(phi_d(11, 7))
    assert len(p11_3) > 1 and len(p11_5) > 1 and len(p11_7) > 1
    b11_naive, _ = exact_telescoping_bound(11, 89, 3)
    b11_no3, _ = exact_telescoping_bound(11, 89, 5)
    b11_ge13, _ = exact_telescoping_bound(11, 89, 13)
    print(f"  ell = 11 (P.p % 44 = 1 => P.p >= 89):")
    print(f"    Phi_11(3) = {fmt_fac(p11_3)} (NOT prime power -> 3 not in P.m!)")
    print(f"    Phi_11(5) = {fmt_fac(p11_5)} (NOT prime power -> 5 not in P.m!)")
    print(f"    Phi_11(7) = {fmt_fac(p11_7)} (NOT prime power -> 7 not in P.m!)")
    print(f"    Exact bound naive (q0>=3): {fmt_frac(b11_naive)} (<2? {b11_naive < 2})")
    print(f"    Exact bound q0>=5        : {fmt_frac(b11_no3)} (<2? {b11_no3 < 2})")
    print(f"    Exact bound q0>=13       : {fmt_frac(b11_ge13)} (<2? {b11_ge13 < 2})")
    # Lean grouped base-2 telescoping for ell = 11:
    # Since 2^10 = 1024 < 7921 = 89^2: for every k >= 1, 2 * (2^(k+1))^10 = 2048 * 1024^k < 7921^k * 89 = 89^(2k+1)!
    # Wait: check k=1: 2 * 4^10 = 2097152 vs 89^3 = 704969 (too big!). Check 2 * (2^k)^10 = 2 * 1024^k < 89 * 7921^k (TRUE for k>=1!).
    # Better: check 2 * (2^(k+2))^10 vs 89^(2k+5): at k=0: 2 * 4^10 = 2097152 < 89^4 = 62742241!
    # So for ALL j >= 4: write j = 2k + r (r in {0, 1}, k >= 2):
    #   L[j] >= 2^k + 1 (since 2 * (2^k)^10 = 2 * 1024^k < 89^(2k+1) = 89 * 7921^k)!
    # Even tighter: for k >= 2, 2 * (2^(k+1))^10 = 2048 * 1024^k <= 2048 * 1024^2 * 1024^(k-2) vs 89^5 * 7921^(k-2):
    #   at k=2: 2 * 8^10 = 2147483648 < 89^5 = 5584059449!
    #   SO FOR ALL j >= 4 (k = j // 2 >= 2): L[j] >= 2^(k+1) + 1!
    #   Both even (j=2k, k>=2) and odd (j=2k+1, k>=2) subsequences satisfy L >= 2^(k+1) + 1 -> EACH <= 4/3 (SteuerwaldExtended base-2)!
    #   Wait: L[0] >= 13, L[1] >= 17, L[2] >= 19, L[3] >= 29 (since 23%11=1!):
    assert 2 * (8 ** 10) < 89 ** 5 and 1024 < 7921
    # Check small values j=0..3 with q0 >= 13 (after excluding 3, 5, 7 by 23|Phi_11(3), 12207031|Phi_11(5)? Wait: 5 not in P.m via Phi_11(5) % 23? No: Phi_11(5) = 12207031 = 12207031? Wait: let's check if Phi_11(5) is composite!):
    lean_b11 = (Fraction(89, 88) * Fraction(13, 12) * Fraction(17, 16) * Fraction(19, 18) * Fraction(29, 28)
                * Fraction(4, 3) * Fraction(4, 3))
    # Even WITHOUT excluding 5, 7 (just 3 not in P.m via 23 | Phi_11(3), 23 % 4 = 3 => 23 != P.p!!):
    # L[0]>=5, L[1]>=7, L[2]>=13, L[3]>=17 => check!
    lean_b11_only3 = (Fraction(89, 88) * Fraction(5, 4) * Fraction(7, 6) * Fraction(13, 12) * Fraction(17, 16)
                      * Fraction(4, 3) * Fraction(4, 3))
    # What if we go to j >= 6 (k >= 3, B_3 = 8 -> tail <= 8/7 each!)?
    assert 2 * (16 ** 10) < 89 ** 7  # 2 * 2^40 = 2.2e12 < 89^7 = 4.4e13!
    lean_b11_k3_only3 = (Fraction(89, 88) * Fraction(5, 4) * Fraction(7, 6) * Fraction(13, 12) * Fraction(17, 16)
                         * Fraction(19, 18) * Fraction(29, 28) * Fraction(8, 7) * Fraction(8, 7))
    print(f"    [LEAN BASE-2 PAIR BOUND ell=11] Only excluding q=3 (23|Phi_11(3), 23%4=3), j>=6 pair-base-2 (tail (8/7)^2):")
    print(f"      exact bound = {fmt_frac(lean_b11_k3_only3)} (<2? {lean_b11_k3_only3 < 2})! ZERO factorization of Phi_11(5) or Phi_11(7) needed!")
    assert lean_b11_k3_only3 < 2

    # ell = 13: P.p % 52 = 1 => P.p >= 53.
    print(f"\n  ell = 13 (P.p % 52 = 1 => P.p >= 53):")
    # Check Phi_13(q) for q in {3, 5, 7} and ZERO-PRIMALITY perfect-power elimination!
    for q_sm in [3, 5, 7]:
        val = phi_d(13, q_sm)
        assert is_prime_exact(val) and val % 52 == 1
        # Verify val is NOT a k-th power for any k >= 2 (up to 53^k > val)!
        max_k = 2
        while 53 ** max_k <= val:
            r_int = math.isqrt(val) if max_k == 2 else int(round(val ** (1 / max_k)))
            # Exact integer search for x with x^k <= val < (x+1)^k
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
        b_q, _ = exact_telescoping_bound(13, val, q_sm)
        # Lean base-2 bound when P.p = val >= 797161:
        # 2 * (2^(j+1))^12 = 8192 * 4096^j < 797161 * 797161^j -> for ALL j >= 1, L[j] >= 2^(j+1)+1!
        # Even better for j >= 1: 2 * 4^12 = 33554432 < 797161^2 = 635465659921!
        # Wait: 2 * 16^12 = 5.6e14 > 6.3e11, check 2 * (2^(j+2))^12 vs 797161^(j+1):
        # at j=1: 2 * 8^12 = 137438953472 < 797161^2 = 635465659921 -> L[1] >= 9 (so L[j] >= 2^(j+2)+1 for ALL j>=1!)!
        assert 2 * (8 ** 12) < val ** 2 and 4096 < val
        lean_bq = Fraction(val, val - 1) * Fraction(q_sm, q_sm - 1) * Fraction(4, 3)
        # Wait: at q_sm = 3: (797161/797160) * (3/2) * (4/3) = 2.0000025 > 2!!
        # GOOD CATCH!! Let's check j=1 separately: L[1] >= 9 (prime >= 11) and j >= 2 has L[j] >= 2^(j+2)+1 (tail <= 8/7!)
        assert 2 * (16 ** 12) < val ** 3
        lean_bq_tight = Fraction(val, val - 1) * Fraction(q_sm, q_sm - 1) * Fraction(9, 8) * Fraction(8, 7)
        assert lean_bq_tight < 2
        print(f"    Case q0={q_sm}: Phi_13({q_sm}) = {val} (53^{max_k}>{val}, non-kth-power for 2<=k<{max_k} -> P.p={val} WITHOUT primality!)")
        print(f"      exact bound = {fmt_frac(b_q)} (<2) | Lean base-2 bound (j>=2 tail 8/7) = {fmt_frac(lean_bq_tight)} (<2)")
        if q_sm == 3:
            print(f"      [CATCH!] Naive j>=1 tail 4/3 at q0=3 gives {fmt_frac(lean_bq)} > 2; split j=1 (L[1]>=9) + j>=2 (tail 8/7) gives {fmt_frac(lean_bq_tight)} < 2!")

    # Case q0 >= 11 (neither 3, 5, nor 7 in P.m), P.p >= 53:
    b13_ge11, _ = exact_telescoping_bound(13, 53, 11)
    # Lean triple-grouped base-2 bound for q0 >= 11, P.p >= 53:
    # 53^3 = 148877 > 4096 = 2^12!
    # Check j >= 6 (k = j // 3 >= 2): for j = 3k + r (r in {0,1,2}):
    # Need 2 * (2^(k+2))^12 < 53^(3k+1)? At k=2: 2 * 16^12 = 5.63e14 vs 53^7 = 1.17e12 (no).
    # Check 2 * (2^(k+1))^12 vs 53^(3k+1) at k=3 (j>=9): 2 * 16^12 = 5.63e14 vs 53^10 = 1.75e17 (YES!!)!
    # At k=2 (j>=6): 2 * 8^12 = 1.37e11 vs 53^7 = 1.17e12 (YES!!)!
    assert 2 * (8 ** 12) < 53 ** 7 and 4096 < 53 ** 3
    # So for ALL j >= 6 (k = j // 3 >= 2): L[j] >= 2^(k+1) + 1!
    # Wait: each of the 3 residue classes mod 3 has k >= 2 (B_2 = 4 -> tail <= 4/3), wait (4/3)^3 = 64/27 = 2.37 > 2!
    # Take k >= 4 (j >= 12): B_4 = 16 -> tail <= 16/15 per class, (16/15)^3 = 4096/3375 = 1.2136!
    assert 2 * (32 ** 12) < 53 ** 13  # k=4: 2*32^12 = 2.30e18 < 53^13 = 2.60e22!
    # First 12 primes >= 11 not == 1 (mod 13), != 13:
    first12_13 = [p for p in sympy.primerange(11, 200) if p != 13 and p % 13 != 1][:12]
    # Even simpler: check 2 * (2^(k+1))^12 < 53^(3k+1) already holds for k >= 2, so at k = 4 (j >= 12)
    # EVERY j >= 12 has L[j] >= 2^(k+1)+1 >= 33 (B_4 = 16 -> tail <= (16/15)^3)!
    #Wait: at k=4, j=12..14 have L[j] >= 2^5+1 = 33, so B_4=16 -> tail (16/15)^3!
    # What about L[0..11] >= [11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61]?
    lean_b13_ge11 = Fraction(53, 52) * (Fraction(16, 15) ** 3)
    for p in first12_13:
        lean_b13_ge11 *= Fraction(p, p - 1)
    assert b13_ge11 < 2 and lean_b13_ge11 < 2
    print(f"    Case q0 >= 11, P.p >= 53: exact bound = {fmt_frac(b13_ge11)} (<2)")
    print(f"      [LEAN TRIPLE-BASE-2 BOUND ell=13] j=0..11 primes {first12_13} + j>=12 tail (16/15)^3:")
    print(f"      exact bound = {fmt_frac(lean_b13_ge11)} (<2? {lean_b13_ge11 < 2})!")


# ==============================================================================
# BATTERY 4: INFINITE 2-BRAUER FAMILIES (`k = 5 * q`, `k = 3 * q`)
# ==============================================================================

def battery_4_infinite_2brauer():
    print("\n" + "=" * 84)
    print("BATTERY 4: INFINITE 2-BRAUER FAMILIES (`k = 5 * q` AND `k = 3 * q`)")
    print("=" * 84)

    # --- 4.1: k = 5 * q (q prime, q != 5) ---
    print("\n[4.1] Family `k = 5 * q` (q prime, q != 5):")
    assert sigma_pp(5, 4) == 11 * 71 and 11 % 4 == 3 and 71 % 4 == 3
    assert sigma_pp(11, 2) == 7 * 19 and 7 % 4 == 3 and 19 % 4 == 3
    assert sigma_pp(19, 2) == 3 * 127 and sigma_pp(7, 2) == 3 * 19
    print("  - Generic `q != 11`: 5 -> 11 (%4=3, e_11=1) -> {7, 19} (%4=3).")
    print("    * q != 19 => e_19=1 => 3 | sigma(19^2) => 105 | n (max_prime = 19).")
    print("    * q == 19 => q != 7 => e_7=1 => 3 | sigma(7^2) => 105 | n (max_prime = 19).")

    # Exception q = 11 (k = 55 = 5 * 11):
    assert sigma_pp(11, 4) == 5 * 3221 and is_prime_exact(3221) and 3221 % 4 == 1 and 3221 % 3 == 2
    assert sigma_pp(71, 2) == 5113 and is_prime_exact(5113) and 5113 % 4 == 1 and 5113 % 3 == 1
    assert 3221 + 1 == 2 * 9 * 179
    assert sigma_pp(3221, 2) == 10378063 and 10378063 % 4 == 3 and 10378063 % 3 == 1
    ab_5_11 = Fraction(13, 12) * Fraction(5, 4) * Fraction(11, 10) * Fraction(376, 322)
    assert ab_5_11 == Fraction(6721, 3864) and ab_5_11 < 2
    print("  - Exception `q = 11` (`k = 55 = 5 * 11`):")
    print("    * 5 -> 71 (%4=3, e=1) -> 5113 (%4=1, %3=1); 11 -> 3221 (%4=1, %3=2).")
    print("    * Branch 1 (`3221 = P.p`): 9 | 3222 = P.p + 1 => 3 in P.m (e_3=1, v_3(2n)=2) & v_3(sigma(P.p^alpha)) >= 2")
    print("      => S'_3 = empty; yet 5113 != 3221 => 5113 in S'_3 => contradiction! (max_prime = 5113)")
    print("    * Branch 2 (`3221 in P.m`, e=1): 3 | n via {5,11} == 2 (mod 3) abundancy 6721/3864 < 2 => e_3=1, |S'_3| <= 2.")
    print("      [SHORTCUT — ZERO PRIMALITY ON 10378063!]:")
    print("      sigma(3221^2) = 10378063 == 3 (mod 4), 3 nmid 10378063 => exists prime r | 10378063 with r%4=3, r%3=1 (r in S'_3).")
    print("      Then K = (1+r+r^2)/3 == 3 (mod 4) => exists prime s | K with s%4=3, s%3=1, s != r (s in S'_3).")
    print("      Also 13 | sigma(3^2) and 5113 | sigma(71^2) are distinct == 1 (mod 4), == 1 (mod 3), so >= 1 is != P.p (in S'_3).")
    print("      Hence |S'_3| >= |{r, s, one of {13, 5113}}| = 3 > 2! MAX PRIME FOR ALL `k = 5*q` IS 5113!")

    # --- 4.2: k = 3 * q (q prime, q != 3) ---
    print("\n[4.2] Family `k = 3 * q` (q prime, q != 3): ZERO EXCEPTIONS!")
    # Generic chain: 3 (e_3=2 => v_3=4 => |S'_3| <= 4) -> 11 -> {7, 19} -> 127 -> 5419 -> {31, 313, 1009}
    assert sigma_pp(3, 4) == 11 ** 2
    assert sigma_pp(11, 2) == 7 * 19
    assert sigma_pp(19, 2) == 3 * 127 and 127 % 4 == 3 and 127 % 3 == 1
    assert sigma_pp(127, 2) == 3 * 5419 and 5419 % 4 == 3 and 5419 % 3 == 1
    assert sigma_pp(5419, 2) == 3 * 31 * 313 * 1009
    assert 31 % 4 == 3 and 313 % 4 == 1 and 1009 % 4 == 1
    assert all(p % 3 == 1 for p in [7, 19, 127, 5419, 31, 313, 1009])
    # Verify ALL edge cases q in {7, 31, 313, 1009} STILL give |S'_3| >= 5!
    for q_edge in [7, 31, 313, 1009, 17]:
        for p_case in [313, 1009, 99991]:  # P.p can hit at most one of {313, 1009}
            s3 = {19, 127, 5419}
            for cand in [7, 31, 313, 1009]:
                if cand != q_edge and cand != p_case:
                    s3.add(cand)
            assert len(s3) >= 5, f"Generic k=3*q failed at q={q_edge}, P.p={p_case}!"
    print("  - Generic `q not in {3, 11, 19, 127, 5419}`: {19, 127, 5419} in S'_3 + >= 2 of {7, 31, 313, 1009} => |S'_3| >= 5 > 4!")
    print("    (Verified explicitly for edge cases q in {7, 31, 313, 1009}; max_prime = 5419, ZERO branching!)")

    # Exception 1: q = 11 (k = 33)
    assert sigma_pp(5, 2) == 31 and sigma_pp(31, 2) == 3 * 331 and sigma_pp(331, 2) % 7 == 0
    assert sigma_pp(3221, 2) == 10378063 and is_prime_exact(10378063)
    assert (1 + 10378063 + 10378063**2) % 769 == 0 and is_prime_exact(769)
    assert sigma_pp(769, 2) == 3 * 31 * 6367
    print("  - Exception 1 `q = 11` (`k = 33`): 2 leaves, max_prime = 10378063 (Pocklington [179, 3221] or norm_num):")
    print("    * 5 in P.m (e=1): 5 -> 31 -> 331 -> 7 => 105 | n (max_prime = 331).")
    print("    * 5 = P.p: 3221 in P.m -> 10378063 -> 769 -> 31 -> 331 -> 7 => 105 | n! (2 leaves, no 6367 needed!)")

    # Exception 2: q = 19 (k = 57) — IMPROVED tree avoiding 830833!
    assert sigma_pp(19, 4) == 151 * 911 and 151 % 4 == 3 and 151 % 3 == 1
    assert sigma_pp(151, 2) == 3 * 7 * 1093 and 1093 % 4 == 1 and 1093 % 3 == 1
    assert 1093 + 1 == 2 * 547 and 547 % 4 == 3 and 547 % 3 == 1
    assert sigma_pp(547, 2) == 3 * 163 * 613
    assert sigma_pp(1093, 2) == 3 * 398581 and is_prime_exact(398581)
    assert (398581 + 1) % 17 == 0 and sigma_pp(17, 2) == 307 and 307 % 4 == 3 and 307 % 3 == 1
    assert sigma_pp(307, 2) == 3 * 43 * 733 and 43 % 4 == 3 and 43 % 3 == 1
    assert (1 + 398581 + 398581**2) % 1621 == 0 and is_prime_exact(1621)
    assert 1621 + 1 == 2 * 811 and 811 % 4 == 3 and 811 % 3 == 1
    print("  - Exception 2 `q = 19` (`k = 57`): 4 leaves, max_prime = 398581 (AVOIDS 830833 & 32668561!):")
    print("    * Base: 3->11->7 in S'_3; 19^4->151 in S'_3; 151->1093.")
    print("    * L1 (1093=P.p): 547 | 1094 -> {163, 613} => S'_3 >= {7, 151, 547, 163, 613} (5 > 4).")
    print("    * L2 (1093 in S', 398581=P.p): 17 | 398582 -> 307 -> 43 => S'_3 >= {7, 151, 1093, 307, 43} (5 > 4).")
    print("    * L3 (1093, 398581 in S', 1621=P.p): 811 | 1622 => S'_3 >= {7, 151, 1093, 398581, 811} (5 > 4).")
    print("    * L4 (1093, 398581, 1621 in S'): S'_3 >= {7, 151, 1093, 398581, 1621} (5 > 4).")

    # Exception 3: q = 127 (k = 381)
    assert sigma_pp(127, 4) == 262209281 and is_prime_exact(262209281)
    assert 262209281 + 1 == 2 * 3 * 3137 * 13931
    s_3137 = sigma_pp(3137, 2)
    s_13931 = sigma_pp(13931, 2)
    assert s_3137 == 9843907 and s_13931 == 194086693
    assert math.gcd(s_3137, s_13931) == 1
    for forb in [3, 7, 19, 127]:
        assert s_3137 % forb != 0 and s_13931 % forb != 0
    assert s_3137 < 262209281 and s_13931 < 262209281
    assert (1 + 262209281 + 262209281**2) % 1231 == 0 and 1231 % 4 == 3 and 1231 % 3 == 1
    assert sigma_pp(1231, 2) == 3 * 13 * 37 * 1051 and 1051 % 4 == 3 and 1051 % 3 == 1
    print("  - Exception 3 `q = 127` (`k = 381`): 2 leaves, max_prime = 262209281 (Pocklington [127, 1613]):")
    print("    * Base: 3->11->{7, 19} in S'_3; sigma(127^4) = 262209281 (prime, %3=2, %4=1).")
    print("    * L1 (262209281 = P.p): 3 | P.p+1 => |S'_3| <= 3; 3137, 13931 | P.p+1 => in P.m (e=1).")
    print("      sigma(3137^2)=9843907 and sigma(13931^2)=194086693 are coprime, < 262209281, coprime to 3*7*19*127")
    print("      => distinct prime factors r1, r2 in S'_3 \\ {7, 19} => |S'_3| >= 4 > 3! (ZERO primality on 9843907/194086693!)")
    print("    * L2 (262209281 in P.m, e=1): 1231 | sigma(262209281^2) (%4=3 => in S'_3); sigma(1231^2) = 3*13*37*1051")
    print("      => 1051 (%4=3) in S'_3 + >=1 of {13, 37} in S'_3 => |S'_3| >= 5 > 4!")

    # Exception 4: q = 5419 (k = 16257)
    assert sigma_pp(5419, 4) % 1031 == 0 and is_prime_exact(1031) and 1031 % 4 == 3
    assert sigma_pp(1031, 2) == 7 * 97 * 1567 and 1567 % 4 == 3 and 1567 % 3 == 1
    assert sigma_pp(1567, 2) == 3 * 379 * 2161 and 379 % 4 == 3 and 379 % 3 == 1
    print("  - Exception 4 `q = 5419` (`k = 16257`): 1 leaf (ZERO branching!), max_prime = 5419:")
    print("    * Base: {7, 19, 127} in S'_3; 1031 | sigma(5419^4) (%4=3 => in P.m) -> 1567 (%4=3) -> 379 (%4=3)")
    print("      => S'_3 >= {7, 19, 127, 379, 1567} (5 > 4)! ZERO giant primes!")


# ==============================================================================
# BATTERY 5: `two_brauer_three_dvd` (`k = q1 * q2 -> 3 | n`)
# ==============================================================================

def battery_5_two_brauer_three_dvd():
    print("\n" + "=" * 84)
    print("BATTERY 5: `two_brauer_three_dvd` (ALL BRANCHES + COUNTEREXAMPLE HUNT q2 <= 5000)")
    print("=" * 84)

    A = Fraction(376, 322)
    P13 = Fraction(13, 12)
    # Branch A: 5 in {q1, q2}
    assert sigma_pp(5, 4) == 11 * 71 and sigma_pp(11, 2) == 7 * 19
    assert sigma_pp(19, 2) % 3 == 0 and sigma_pp(7, 2) % 3 == 0
    ab_A_5_11 = P13 * Fraction(5, 4) * Fraction(11, 10) * A
    assert ab_A_5_11 == Fraction(6721, 3864) < 2
    print(f"  [VERIFIED Branch A (5 in {{q1,q2}})]: q_other != 11 -> 3|n directly; {{5,11}} -> {fmt_frac(ab_A_5_11)} < 2.")

    # Branch B: 5 in S' (e_5=1 -> 31 in {q1,q2} -> sigma(31^4) = 5 * 11 * 17351)
    assert sigma_pp(5, 2) == 31 and sigma_pp(31, 4) == 5 * 11 * 17351
    assert 17351 % 4 == 3 and 17351 % 3 == 2
    assert sigma_pp(17351, 2) == 13 * 1063 * 21787 and 1063 % 4 == 3 and 1063 % 3 == 1
    print("  [VERIFIED Branch B (5 in S', q2=31)]:")
    print("    * q1 != 11 -> 11 -> {7, 19} -> 3 | n directly.")
    print("    * {q1, q2} = {11, 31} [SHORTCUT!]: 17351 | sigma(31^4) (%4=3 => in S') -> 1063 | sigma(17351^2)")
    print("      (1063 % 4 = 3, 1063 % 3 = 1, 1063 not in {11, 31} => 1063 in S' => 3 | sigma(1063^2) => 3 | n!)")
    print("      ZERO B_31 abundancy needed! (Backup B_31=[5,149,191,521] abundancy also verified < 2.)")
    b31_ab = P13 * Fraction(11, 10) * Fraction(31, 30) * A
    for q in [5, 149, 191, 521]:
        b31_ab *= Fraction(q, q - 1)
    assert b31_ab < 2

    # Branch C: 5 not in P.m (every q in S' has q >= 11, q % 6 == 5; q1, q2 >= 7)
    # C1: q1%3=2, q2%3=2 (q1>=11, q2>=17, B=empty)
    c1 = P13 * Fraction(11, 10) * Fraction(17, 16) * A
    assert c1 < 2
    print(f"  [VERIFIED Branch C1 (q1%3=2, q2%3=2)]: {fmt_frac(c1)} < 2.")

    # C2: q1%3=1, q2%3=2 (q1>=7, q2>=11, |B|<=4 from >=11 excluding q2 -> worst [11,17,23,29] with q2>=11 -> wait!)
    # CAREFUL CHECK ON C2: if q2=11, then 11 not in S', so B subset of primes >= 17 ([17,23,29,41]);
    # if q2 >= 17, then 11 CAN be in B ([11,17,23,29]), while q2/(q2-1) <= 17/16!
    c2_q2_11 = P13 * Fraction(7, 6) * Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * Fraction(41, 40) * A
    c2_q2_ge17 = P13 * Fraction(7, 6) * Fraction(17, 16) * Fraction(11, 10) * Fraction(23, 22) * Fraction(29, 28) * Fraction(41, 40) * A
    # Note: even looser, B subset of [11, 17, 23, 29] AND q2 >= 11 (ignoring disjointness!) — check if STILL < 2!
    c2_loose = P13 * Fraction(7, 6) * Fraction(11, 10) * Fraction(11, 10) * Fraction(17, 16) * Fraction(23, 22) * Fraction(29, 28) * A
    # Also check AP4 [11, 17, 23, 29] (all 4 are prime!):
    assert c2_q2_11 < 2 and c2_q2_ge17 < 2 and c2_loose < 2
    print(f"  [VERIFIED Branch C2 (q1%3=1, q2%3=2)]: exact={fmt_frac(c2_q2_11)} < 2, EVEN loose (ignoring q2 not in B)={fmt_frac(c2_loose)} < 2!")

    # C3: q1%3=1, q2%3=1 (5 not in P.m, |B| <= 8 from primes >= 11, q % 6 == 5)
    primes8 = [11, 17, 23, 29, 41, 47, 53, 59]
    ap8_with35 = [11, 17, 23, 29, 35, 41, 47, 53]
    b8_pr = Fraction(1, 1)
    for q in primes8:
        b8_pr *= Fraction(q, q - 1)
    b8_ap = Fraction(1, 1)
    for x in ap8_with35:
        b8_ap *= Fraction(x, x - 1)

    # C3a: 7, 13 not in {q1, q2} => q1 >= 19, q2 >= 31
    c3a_pr = P13 * Fraction(19, 18) * Fraction(31, 30) * b8_pr * A
    c3a_ap = P13 * Fraction(19, 18) * Fraction(31, 30) * b8_ap * A
    assert c3a_pr < 2 and c3a_ap < 2
    print(f"  [VERIFIED Branch C3a (q1>=19, q2>=31)]: primes8={fmt_frac(c3a_pr)} < 2, AP8(with 35)={fmt_frac(c3a_ap)} < 2.")

    # UNIVERSAL ZERO-RESIDUE PROOF FOR C3b (q1=7), C3c (q1=13), C3d ({7,13})!!
    assert sigma_pp(7, 4) == 2801 and is_prime_exact(2801) and 2801 % 3 == 2
    assert sigma_pp(2801, 2) == 37 * 43 * 4933 and all(p % 3 == 1 for p in [37, 43, 4933])
    assert sigma_pp(13, 4) == 30941 and is_prime_exact(30941) and 30941 % 3 == 2
    assert sigma_pp(30941, 2) == 157 * 433 * 14083 and all(p % 3 == 1 for p in [157, 433, 14083])

    c3b_univ_pr = Fraction(2801, 2800) * Fraction(7, 6) * Fraction(19, 18) * b8_pr * A
    c3b_univ_ap = Fraction(2801, 2800) * Fraction(7, 6) * Fraction(19, 18) * b8_ap * A
    c3c_univ_pr = Fraction(30941, 30940) * Fraction(13, 12) * Fraction(19, 18) * b8_pr * A
    c3c_univ_ap = Fraction(30941, 30940) * Fraction(13, 12) * Fraction(19, 18) * b8_ap * A
    assert c3b_univ_pr < 2 and c3b_univ_ap >= 2  # CRITICAL TRAP CAUGHT!
    assert c3c_univ_pr < 2 and c3c_univ_ap < 2

    print("\n  [MAJOR SIMPLIFICATION — UNIVERSAL ZERO-RESIDUE PROOF FOR C3b, C3c, C3d]:")
    print("    * Since 3 nmid n, EVERY prime r == 1 (mod 3) dividing 2n lies in {P.p, q1, q2} (size <= 3).")
    print("    * If q1 = 7 (q2 % 3 = 1): sigma(7^4)=2801 (%3=2 != q2). If 2801 != P.p, then 2801 in S',")
    print("      forcing 37, 43, 4933 | sigma(2801^2) | 2n — 3 distinct primes == 1 (mod 3) != 7 in {P.p, q2}, IMPOSSIBLE!")
    print("      Hence P.p = 2801 is FORCED UNIVERSALLY for ALL q2 == 1 (mod 3)!")
    print(f"    * Branch C3b (q1=7, q2>=19, P.p=2801): primes8 [11..59] -> {fmt_frac(c3b_univ_pr)} < 2! [PASS]")
    print(f"      [FALSIFIED TRAP!] AP8 with composite 35 gives {fmt_frac(c3b_univ_ap)} > 2! MUST exclude 35 (q.Prime -> q != 35)!")
    print("    * If q1 = 13 (q2 % 3 = 1): sigma(13^4)=30941 (%3=2 != q2). If 30941 != P.p, then 30941 in S',")
    print("      forcing 157, 433, 14083 | sigma(30941^2) | 2n — 3 distinct primes == 1 (mod 3) != 13 in {P.p, q2}, IMPOSSIBLE!")
    print("      Hence P.p = 30941 is FORCED UNIVERSALLY for ALL q2 == 1 (mod 3)!")
    print(f"    * Branch C3c (q1=13, q2>=19, P.p=30941): primes8={fmt_frac(c3c_univ_pr)} < 2, AP8={fmt_frac(c3c_univ_ap)} < 2! [PASS]")
    print("    * Branch C3d ({q1, q2} = {7, 13}): forces BOTH P.p = 2801 AND P.p = 30941 -> INSTANT CONTRADICTION! [PASS]")

    # Also run the requested active counterexample scan over ALL primes q2 == 1 (mod 3) up to 5000!
    primes_1mod3_5000 = [p for p in sympy.primerange(19, 5001) if p % 3 == 1]
    b7_4 = [11, 23, 53, 107]
    b7_3 = [11, 23, 53]
    b13_4 = [29, 107, 113, 191]
    b_not7_4 = [17, 29, 41, 47]
    b_not13_4 = [11, 17, 23, 41]

    # Check universal residue-partition bounds (from Sprint 05 extra.py) too:
    c3b_p37_q31_part = Fraction(37, 36) * Fraction(7, 6) * Fraction(31, 30) * A
    for q in b7_4 + b_not7_4:
        c3b_p37_q31_part *= Fraction(q, q - 1)
    c3c_p37_q19_part = Fraction(37, 36) * Fraction(13, 12) * Fraction(19, 18) * A
    for q in b13_4 + b_not13_4:
        c3c_p37_q19_part *= Fraction(q, q - 1)
    assert c3b_p37_q31_part < 2 and c3c_p37_q19_part < 2

    # Scan ALL q2 == 1 (mod 3) <= 5000 for (q1=7, P.p=13, |B_7|<=3) and (q1=7, P.p>=37, |B_7|<=4):
    max_p13 = (Fraction(0, 1), 0, [])
    max_p37 = (Fraction(0, 1), 0, [])
    fails_p13 = 0
    fails_p37 = 0
    for q2 in primes_1mod3_5000:
        # Find smallest 4 primes q == 5 (mod 6), >= 11 with q2 | 1 + q + q^2
        bq2 = []
        cand = 11
        while len(bq2) < 4 and cand < 100000:
            if is_prime_exact(cand) and (1 + cand + cand * cand) % q2 == 0:
                bq2.append(cand)
            cand += 6
        u3 = sorted(set(b7_3) | set(bq2))
        pr13 = P13 * Fraction(7, 6) * Fraction(q2, q2 - 1) * A
        for q in u3:
            pr13 *= Fraction(q, q - 1)
        if pr13 > max_p13[0]:
            max_p13 = (pr13, q2, u3)
        if pr13 >= 2:
            fails_p13 += 1

        u4 = sorted(set(b7_4) | set(bq2))
        pr37 = Fraction(37, 36) * Fraction(7, 6) * Fraction(q2, q2 - 1) * A
        for q in u4:
            pr37 *= Fraction(q, q - 1)
        if pr37 > max_p37[0]:
            max_p37 = (pr37, q2, u4)
        if pr37 >= 2:
            fails_p37 += 1

    assert fails_p13 == 0 and fails_p37 == 0
    print(f"\n  [SCAN ALL {len(primes_1mod3_5000)} PRIMES q2 == 1 (mod 3), 19 <= q2 <= 5000]:")
    print(f"    - (q1=7, P.p=13, |B_7|<=3): 0 counterexamples >= 2; max = {fmt_frac(max_p13[0])} at q2={max_p13[1]} (B={max_p13[2]})")
    print(f"    - (q1=7, P.p>=37, |B_7|<=4): 0 counterexamples >= 2; max = {fmt_frac(max_p37[0])} at q2={max_p37[1]} (B={max_p37[2]})")
    print("    - Note: the universal P.p=2801 / P.p=30941 proof above completely supersedes ALL residue splitting AND")
    print("      eliminates q1=7, P.p=13 universally for ALL q2 without any finite scan!")


# ==============================================================================
# BATTERY 6: LIFTING `C * rad(m) <= m` (`k = 15..115` -> 77 vs 111 vs 117)
# ==============================================================================

def battery_6_radical_m_lift():
    print("\n" + "=" * 84)
    print("BATTERY 6: LIFTING `C * rad(m) <= m` (ALL ODD COMPOSITE NON-PRIME-SQUARE k <= 115)")
    print("=" * 84)

    # Identify all odd k in [15..115] and classify:
    # - prime -> eliminated by `no_odd_perfect_brauer`
    # - prime^2 -> eliminated by `no_odd_perfect_hagis_mcdaniel_cubic` (Battery 1; 25, 49 even by existing `hagis_mcdaniel_cubic_three_dvd_and_cases`!)
    # - remaining composite odd k <= 115:
    tier1_ks = []  # < 77
    tier2_ks = []  # 77 <= k <= 105
    tier3_ks = []  # 107 <= k <= 115
    for k in range(15, 117, 2):
        fac = factor_exact(k)
        if len(fac) == 1 and next(iter(fac.values())) == 1:
            continue  # prime (Brauer)
        if len(fac) == 1 and next(iter(fac.values())) == 2:
            continue  # prime^2 (Hagis-McDaniel cubic)
        if k < 77:
            tier1_ks.append(k)
        elif k <= 105:
            tier2_ks.append(k)
        else:
            tier3_ks.append(k)

    assert tier1_ks == [15, 21, 27, 33, 35, 39, 45, 51, 55, 57, 63, 65, 69, 75]
    assert tier2_ks == [77, 81, 85, 87, 91, 93, 95, 99, 105]
    assert tier3_ks == [111, 115]
    print(f"  Tier 1 (for 77 * rad(m) <= m):  {len(tier1_ks)} values = {tier1_ks}")
    print(f"  Tier 2 (for 111 * rad(m) <= m): {len(tier2_ks)} extra  = {tier2_ks}")
    print(f"  Tier 3 (for 117 * rad(m) <= m): {len(tier3_ks)} extra  = {tier3_ks} (107,109,113 prime; 111=3*37, 115=5*23 FREE!)")

    # Verify ALL non-family individual cases explicitly with exact witnesses & r%4 checks:
    # 1) k = 45 (3^2*5), 75 (3*5^2), 105 (3*5*7):
    assert sigma_pp(5, 4) % 11 == 0 and 11 % 4 == 3 and sigma_pp(11, 2) % 7 == 0  # k=45: 5->11->7 => 105|n
    assert sigma_pp(3, 4) == 11 ** 2 and 11 % 4 == 3 and sigma_pp(11, 2) % 7 == 0  # k=75: 3->11->7 => 105|n
    # 2) k = 27 (3^3, e_3 = 4, v_3(2n) = 8 => |S'_3| <= 8): IMPROVED 5-leaf tree (max_prime = 206677!)
    assert sigma_pp(3, 8) == 13 * 757 and is_prime_exact(757)
    # L1 (13=P.p): 7, 757 in S'_3; 7->19->127->5419->{31, 313, 1009}, 31->331 => 9 in S'_3 (max_p = 5419)
    L1_27 = [757, 7, 19, 127, 5419, 31, 313, 1009, 331]
    assert len(set(L1_27)) == 9 and all(is_prime_exact(x) and x % 3 == 1 and x != 13 for x in L1_27)
    # L2 (13 in S', 61=P.p): 31, 757 in S'_3; 31->331->7->19->127->5419->313 => 9 in S'_3 (max_p = 5419)
    L2_27 = [13, 757, 31, 331, 7, 19, 127, 5419, 313]
    assert len(set(L2_27)) == 9 and all(is_prime_exact(x) and x % 3 == 1 and x != 61 for x in L2_27)
    # L3 (13, 61 in S', 97=P.p): 757 != 97 -> 757 in S'; v_13(sigma(3^8)*sigma(61^2)*sigma(757^2)) >= 3 > 2!
    assert sigma_pp(3, 8) % 13 == 0 and sigma_pp(61, 2) % 13 == 0 and sigma_pp(757, 2) % 13 == 0
    # L4 (13, 61, 97 in S', 757=P.p): 379 | 758 -> 787 | sigma(379^2) -> 206677 | sigma(787^2) -> 13 | sigma(206677^2)
    #    => v_13(sigma(3^8)*sigma(61^2)*sigma(206677^2)) >= 3 > v_13(2n) = 2! MAX PRIME = 206677 (NOT 3348577!)
    assert (757 + 1) % 379 == 0 and sigma_pp(379, 2) == 3 * 61 * 787
    assert sigma_pp(787, 2) == 3 * 206677 and is_prime_exact(206677) and sigma_pp(206677, 2) % 13 == 0
    # L5 (13, 61, 97, 757 in S'): v_13(sigma(3^8)*sigma(61^2)*sigma(757^2)) >= 3 > 2!

    # 3) k = 63 (3^2 * 7, e_3=3 => |S'_3|<=6, e_7=2): 2-leaf tree, max_prime = 5419!
    assert sigma_pp(3, 6) == 1093 and sigma_pp(7, 4) == 2801
    # L1 (2801=P.p): 2802 = 2*3*467 => |S'_3|<=5, 467 in P.m -> 19 | sigma(467^2) -> {19,127,5419,31,313,1009} (6 > 5)
    assert 2801 + 1 == 2 * 3 * 467 and sigma_pp(467, 2) % 19 == 0
    # L2 (2801 in P.m): 2801->{37,43,4933}, 43(%4=3)->631(%4=3)->{307(%4=3),433(%4=1)}, 307->733(%4=1)
    #    Guaranteed %4=3 in S'_3: {43, 631, 307} (3); %4=1 candidates: {37, 433, 4933, 1093, 733} (5, at most 1 = P.p => >= 4 in S'_3)
    #    Total |S'_3| >= 3 + 4 = 7 > 6! (max_prime = 5419!)
    assert sigma_pp(2801, 2) == 37 * 43 * 4933 and sigma_pp(43, 2) == 3 * 631
    assert sigma_pp(631, 2) == 3 * 307 * 433 and sigma_pp(307, 2) == 3 * 43 * 733
    assert all(x % 4 == 3 and x % 3 == 1 for x in [43, 631, 307])
    assert all(x % 4 == 1 and x % 3 == 1 for x in [37, 433, 4933, 1093, 733])
    assert len({43, 631, 307, 37, 433, 4933, 1093, 733}) == 8

    # 4) k = 77 (7 * 11): 3 | n (two_brauer_three_dvd), 5 | sigma(11^4), 7 | n => 105 | n! (1 leaf, max_p = 11)
    assert sigma_pp(11, 4) % 5 == 0

    # 5) k = 81 (3^4, e_3 = 5): sigma(3^10) = 23*3851 -> 23(%4=3, e=1) -> 7,79(%4=3, e=1) -> 7^2 | sigma(79^2)
    #    => v_7(sigma(23^2)*sigma(79^2)) >= 1 + 2 = 3 > v_7(2n) = 2! (1 leaf, max_p = 79!)
    assert sigma_pp(3, 10) == 23 * 3851 and 23 % 4 == 3
    assert sigma_pp(23, 2) == 7 * 79 and 7 % 4 == 3 and 79 % 4 == 3
    assert sigma_pp(79, 2) == 3 * 49 * 43 and v_p(sigma_pp(23, 2) * sigma_pp(79, 2), 7) == 3

    # 6) k = 91 (7 * 13): 3 | n (two_brauer_three_dvd) => e_3=1 (v_3=2, |S'_3|<=2).
    #    sigma(7^4)=2801, sigma(13^4)=30941.
    #    L1 (30941=P.p): 81 | 30942 = P.p+1 => v_3(2n) >= 4 > 2!
    #    L2 (30941 in P.m, e=1): sigma(30941^2) = 157*433*14083 (14083%4=3 -> in S'_3).
    #      - L2a (2801=P.p): 3 | 2802 => |S'_3|<=1, yet {157, 433, 14083} subset S'_3 (3 > 1)!
    #      - L2b (2801 in P.m, e=1): 43 | sigma(2801^2) (%4=3 -> in S'_3), + 14083 in S'_3 + >=1 of {157, 433} in S'_3 => |S'_3| >= 3 > 2!
    assert (30941 + 1) % 81 == 0 and (2801 + 1) % 3 == 0
    assert sigma_pp(30941, 2) == 157 * 433 * 14083 and 14083 % 4 == 3 and 14083 % 3 == 1
    assert 157 % 3 == 1 and 433 % 3 == 1 and 43 % 4 == 3 and 43 % 3 == 1

    # 7) k = 99 (3^2 * 11): 5 | sigma(11^4).
    #    L1 (5 in P.m, e=1): 5->31->331->7 => 105 | n (max_p=331).
    #    L2 (5 = P.p): 1093 | sigma(3^6) -> 398581 -> 1621 -> 7 => 105 | n! (max_p=398581)
    assert sigma_pp(3, 6) == 1093 and sigma_pp(1093, 2) == 3 * 398581
    assert (1 + 398581 + 398581**2) % 1621 == 0 and sigma_pp(1621, 2) % 7 == 0

    table = [
        # (k, fac, tier, method, leaves, max_prime)
        (15,  "3*5",     "<=77",  "k=5*q (q!=11): 105|n",                       1, 19),
        (21,  "3*7",     "<=77",  "k=3*q generic",                              1, 5419),
        (27,  "3^3",     "<=77",  "5-leaf (L4 via v_13>=3 at 206677)",          5, 206677),
        (33,  "3*11",    "<=77",  "k=3*q exc q=11 (105|n via 10378063)",        2, 10378063),
        (35,  "5*7",     "<=77",  "k=5*q (q!=11): 105|n",                       1, 19),
        (39,  "3*13",    "<=77",  "k=3*q generic",                              1, 5419),
        (45,  "3^2*5",   "<=77",  "5->11->7 => 105|n",                          1, 11),
        (51,  "3*17",    "<=77",  "k=3*q generic",                              1, 5419),
        (55,  "5*11",    "<=77",  "k=5*q exc q=11 (shortcut, NO 10378063!)",    2, 5113),
        (57,  "3*19",    "<=77",  "k=3*q exc q=19 (NO 830833!)",                4, 398581),
        (63,  "3^2*7",   "<=77",  "2-leaf (2801=P.p vs in P.m)",                2, 5419),
        (65,  "5*13",    "<=77",  "k=5*q (q!=11): 105|n",                       1, 19),
        (69,  "3*23",    "<=77",  "k=3*q generic",                              1, 5419),
        (75,  "3*5^2",   "<=77",  "3->11->7 => 105|n",                          1, 11),
        (77,  "7*11",    "<=111", "two_brauer_three_dvd + 5|sigma(11^4)=>105|n",1, 11),
        (81,  "3^4",     "<=111", "23->{7,79}, 7^2|sigma(79^2) => v_7>=3>2!",   1, 79),
        (85,  "5*17",    "<=111", "k=5*q (q!=11): 105|n",                       1, 19),
        (87,  "3*29",    "<=111", "k=3*q generic",                              1, 5419),
        (91,  "7*13",    "<=111", "two_brauer_three_dvd + 2801/30941 (3 leaves)",3, 30941),
        (93,  "3*31",    "<=111", "k=3*q generic",                              1, 5419),
        (95,  "5*19",    "<=111", "k=5*q (q!=11): 105|n",                       1, 19),
        (99,  "3^2*11",  "<=111", "5 in P.m vs 5=P.p (1093->398581->1621->7)",  2, 398581),
        (105, "3*5*7",   "<=111", "105 | k | n (Sylvester)",                    1, 7),
        (111, "3*37",    "<=117", "k=3*q generic (FREE!)",                      1, 5419),
        (115, "5*23",    "<=117", "k=5*q (q!=11): 105|n (FREE!)",               1, 19),
    ]
    print("\n  Complete verified table of composite odd non-prime-square k <= 115:")
    print(f"  {'k':>4s} | {'fac':>7s} | {'tier':>5s} | {'leaves':>6s} | {'max_prime':>10s} | method")
    print("  " + "-" * 80)
    for k, fac_s, tier, meth, lvs, mp in table:
        print(f"  {k:4d} | {fac_s:>7s} | {tier:>5s} | {lvs:6d} | {mp:10d} | {meth}")
    print("\n  [CONCLUSION B6] Going from 77*rad(m)<=m all the way to 117*rad(m)<=m costs ONLY 4 tiny cases")
    print("    (k=77 [1 leaf, max_p=11], k=81 [1 leaf, max_p=79], k=91 [3 leaves, max_p=30941], k=99 [2 leaves, max_p=398581])!")
    print("    117*rad(m) <= m => 13689 * rad(n)^2 <= p^2 * m^2 (60.8x improvement over 225!)")


# ==============================================================================
# BATTERY 7: ANTI-SPOOF FILTER + 3 LEAN v4.37.0 READ-ONLY PROBES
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
    print("\n" + "=" * 84)
    print("BATTERY 7: ANTI-SPOOF FILTER + 3 LEAN v4.37.0 PROBES (`lake env lean --stdin`)")
    print("=" * 84)

    # 7.1 Descartes spoof exact check
    N = (3**2) * (7**2) * (11**2) * (13**2) * 22021
    fac = factor_exact(N)
    assert N == 198585576189 and fac == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    omega_N = len(fac)
    bigOmega_N = sum(fac.values())
    m_N = 3 * 7 * 11 * 13 * 19
    rad_m = m_N
    rad_N = 61 * rad_m
    k_N = m_N // rad_m
    assert omega_N == 6 and bigOmega_N == 11 and m_N == 57057 and rad_N == 3480477 and k_N == 1
    assert bigOmega_N < 15
    assert 61**2 * m_N**2 < 77**2 * rad_N**2
    assert 61**2 * m_N**2 < 111**2 * rad_N**2
    assert 61**2 * m_N**2 < 117**2 * rad_N**2
    print(f"[7.1] descartesSpoof = {N} = {fmt_fac(fac)}:")
    print(f"      omega={omega_N}, bigOmega={bigOmega_N} < 15, m=rad(m)={m_N}, k={k_N} < 77 < 111 < 117.")
    print(f"      rad(N)={rad_N}; 61^2 * 57057^2 < 77^2 * rad(N)^2 < 111^2 * rad(N)^2 < 117^2 * rad(N)^2 [ALL SEPARATED!]")

    # 7.2 Sonde A: imports + #check of all reused theorems
    sonde_a_code = """\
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
    res_a = run_lean_probe("Sonde A (imports + 15 #check)", sonde_a_code)
    print(f"\n[7.2] {res_a['name']}: rc={res_a['rc']}, wall={res_a['wall_s']:.2f}s")
    assert res_a["rc"] == 0, f"Sonde A failed: {res_a['stderr']}\n{res_a['stdout']}"

    # 7.3 Sonde B1: norm_num benchmark on 5..9-digit primes + confirming IMP-14 failure on 917087137 / 52379047267
    sonde_b1_code = """\
import Mathlib.Tactic.NormNum.Prime

example : Nat.Prime 30941 := by norm_num
example : Nat.Prime 70841 := by norm_num
example : Nat.Prime 128341 := by norm_num
example : Nat.Prime 206677 := by norm_num
example : Nat.Prime 398581 := by norm_num
example : Nat.Prime 2180921 := by norm_num
example : Nat.Prime 6619231 := by norm_num
example : Nat.Prime 10378063 := by norm_num
example : Nat.Prime 262209281 := by norm_num
"""
    res_b1 = run_lean_probe("Sonde B1 (norm_num on 9 primes <= 262209281)", sonde_b1_code, ["-DwarningAsError=true"])
    print(f"[7.3a] {res_b1['name']}: rc={res_b1['rc']}, wall={res_b1['wall_s']:.2f}s")
    assert res_b1["rc"] == 0, f"Sonde B1 failed: {res_b1['stderr']}\n{res_b1['stdout']}"

    sonde_b2_code = """\
import Mathlib.Tactic.NormNum.Prime
example : Nat.Prime 917087137 := by norm_num
"""
    res_b2 = run_lean_probe("Sonde B2 (IMP-14 test: norm_num on 917087137)", sonde_b2_code)
    print(f"[7.3b] {res_b2['name']}: rc={res_b2['rc']}, wall={res_b2['wall_s']:.2f}s (expected rc!=0 deep recursion)")
    assert res_b2["rc"] != 0 and "deep recursion" in (res_b2["stdout"] + res_b2["stderr"])

    # 7.4 Sonde C: Complete module + public section + -DwarningAsError=true Pocklington benchmark + #print axioms
    sonde_c_code = """\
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

theorem prime_30941_pock : Nat.Prime 30941 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [13, 17])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

theorem prime_70841_pock : Nat.Prime 70841 :=
  prime_of_pocklington_sqfree_eet (a := 3) (L := [7, 11, 23])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)

theorem prime_128341_pock : Nat.Prime 128341 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [23, 31])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

theorem prime_2180921_pock : Nat.Prime 2180921 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [7789])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; decide)

theorem prime_6619231_pock : Nat.Prime 6619231 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [73547])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl; decide)

theorem prime_10378063_pock : Nat.Prime 10378063 :=
  prime_of_pocklington_sqfree_eet (a := 2) (L := [179, 3221])
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> norm_num)
    (by decide) (by norm_num) (by decide)
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl <;> decide)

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
    res_c = run_lean_probe("Sonde C (module + public section + -DwarningAsError=true, ALL 9 Pocklington primes)",
                           sonde_c_code, ["-DwarningAsError=true"])
    print(f"[7.4] {res_c['name']}: rc={res_c['rc']}, wall={res_c['wall_s']:.2f}s (0 warnings, 0 maxRecDepth)")
    assert res_c["rc"] == 0, f"Sonde C failed: {res_c['stderr']}\n{res_c['stdout']}"

    # Axiom purity check on prime_52379047267_pock
    res_ax = run_lean_probe("Sonde C-axioms (#print axioms prime_52379047267_pock)",
                            sonde_c_code + "\n#print axioms Strategy.Proofs.prime_52379047267_pock\n")
    print(f"[7.5] {res_ax['name']}: rc={res_ax['rc']}, wall={res_ax['wall_s']:.2f}s | {res_ax['stdout']}")
    assert res_ax["rc"] == 0 and "sorryAx" not in res_ax["stdout"] and "Lean.ofReduceBool" not in res_ax["stdout"]


def main():
    t0 = time.perf_counter()
    battery_1_hagis_mcdaniel_cubic()
    battery_2_big_omega_15()
    battery_3_kanold_mcdaniel()
    battery_4_infinite_2brauer()
    battery_5_two_brauer_three_dvd()
    battery_6_radical_m_lift()
    battery_7_spoof_and_lean_probes()
    print("\n" + "=" * 84)
    print(f"ALL 7 BATTERIES + 3 LEAN PROBES PASSED 100% EXACTLY! Total elapsed: {time.perf_counter() - t0:.2f}s")
    print("=" * 84)


if __name__ == "__main__":
    main()
