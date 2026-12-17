#!/usr/bin/env python3
"""
Audit computationnel 100 % exact (int / fractions.Fraction, ZERO float) et sondes Lean v4.37.0
pour T1b (OmegaSixComplete.lean — Régime 4 : P.p = q5 sur les 181 paires de OmegaSixBase.lean).

Batteries :
  1. Analyse complète des 79 paires NON BORNÉES (graphe interne des killers, cas 5 et 31,
     analyse v5(n) et v3(n), chasse aux contre-exemples / bornes serrées, fermeture exacte).
  2. Enumération friable (2*y - 1) avec double contrôle par force brute et fermeture EXACTE
     des 102 paires BORNÉES (92 boundedPairsGe17K6 + 10 boundedPairsQ13K6).
  3. Vérification des candidats q5 forcés sur les 79 paires non bornées + filtre descartesSpoof.
  4. Sondes Lean v4.37.0 en lecture seule (lake env lean --stdin, ZERO lake build) :
     signatures exactes + benchmarks réels by decide sur (17, 257, 65535), les 102 paires bornées,
     et les bornes d'abondance des 79 paires non bornées.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys
import time
import sympy


REPO_ROOT = Path(__file__).resolve().parents[2]
OMEGA_SIX_BASE = REPO_ROOT / "strategy" / "Strategy" / "Proofs" / "OmegaSixBase.lean"


def fmt_frac_dec(fr: Fraction, digits: int = 6) -> str:
    """Format an exact Fraction to fixed decimal places using pure integer arithmetic."""
    num, den = fr.numerator, fr.denominator
    sign = "-" if num < 0 else ""
    num = abs(num)
    scale = 10**digits
    scaled = (num * scale) // den
    ip, fp = divmod(scaled, scale)
    return f"{sign}{ip}.{fp:0{digits}d}"


def sigma_pp(p: int, e: int) -> int:
    return (p ** (e + 1) - 1) // (p - 1)


def abund_pp(p: int, e: int | None) -> Fraction:
    if e is None:
        return Fraction(p, p - 1)
    return Fraction(sigma_pp(p, e), p**e)


def strip_primes(val: int, ps: list[int]) -> int:
    for p in ps:
        while val % p == 0:
            val //= p
    return val


def classify_cofactor(rem: int, q4: int) -> tuple[str, int | dict[int, int] | None]:
    """
    Classify the cofactor `rem` obtained after stripping {3, 5, q3, q4} from Phi_d(x) or sigma(x^(2e)).
    Returns (status, info):
      - ("INTERNAL", None) if rem == 1
      - ("FORCES_Q5", w) if rem = w^k with w prime, w > q4, w % 4 == 1
      - ("IMP_PRIME", w) if rem = w^k with w prime, (w <= q4 or w % 4 == 3)
      - ("IMP_COMP", rem) if rem has >= 2 distinct prime factors outside {3, 5, q3, q4}
    """
    if rem == 1:
        return ("INTERNAL", None)
    pp = sympy.perfect_power(rem)
    w = int(pp[0]) if pp else rem
    if sympy.isprime(w):
        if w > q4 and w % 4 == 1:
            return ("FORCES_Q5", w)
        return ("IMP_PRIME", w)
    return ("IMP_COMP", rem)


def parse_lean_tables() -> dict[str, list]:
    """Read exact tables from OmegaSixBase.lean (lines 1976-2017)."""
    text = OMEGA_SIX_BASE.read_text(encoding="utf-8")

    def extract_block(name: str) -> str:
        m = re.search(rf"@\[expose\] def {name}\b.*?:=\s*(.*?)(?=\n@\[expose\] def |\nprivate def )", text, re.S)
        assert m is not None, f"Could not find {name} in {OMEGA_SIX_BASE}"
        return m.group(1)

    # unboundedPairsGe17K6
    b_unb17 = extract_block("unboundedPairsGe17K6")
    unb17: list[tuple[int, int]] = []
    for m in re.finditer(r"\[([0-9,\s]+)\]\.map\s+\((\d+),\s*·\)", b_unb17):
        q3 = int(m.group(2))
        for q4s in m.group(1).split(","):
            unb17.append((q3, int(q4s.strip())))
    for m in re.finditer(r"\[\((\d+),\s*(\d+)\)\]", b_unb17):
        unb17.append((int(m.group(1)), int(m.group(2))))

    # boundedPairsGe17K6
    b_bnd17 = extract_block("boundedPairsGe17K6")
    bnd17: list[tuple[int, int, int]] = []
    for m in re.finditer(r"\[((?:\(\d+,\s*\d+\)[,\s]*)+)\]\.map\s+fun\s+p\s+↦\s+\((\d+),\s*p\.1,\s*p\.2\)", b_bnd17):
        q3 = int(m.group(2))
        for pm in re.finditer(r"\((\d+),\s*(\d+)\)", m.group(1)):
            bnd17.append((q3, int(pm.group(1)), int(pm.group(2))))

    # unboundedPairsQ13K6
    b_unb13 = extract_block("unboundedPairsQ13K6")
    m13u = re.search(r"\[([0-9,\s]+)\]\.map\s+\(13,\s*·\)", b_unb13)
    assert m13u is not None
    unb13 = [(13, int(x.strip())) for x in m13u.group(1).split(",")]

    # boundedPairsQ13K6
    b_bnd13 = extract_block("boundedPairsQ13K6")
    bnd13 = [(13, int(pm.group(1)), int(pm.group(2))) for pm in re.finditer(r"\((\d+),\s*(\d+)\)", b_bnd13)]

    return {
        "unb17": unb17,
        "bnd17": bnd17,
        "unb13": unb13,
        "bnd13": bnd13,
    }


def derive_181_pairs() -> dict[str, list]:
    """Independently derive the exact 181 pairs under P.p = q5 from five_primes_classification_k6."""
    # Check (11, 13): if v3 >= 4, v5 >= 2, v11 >= 2 => 4123/2025 > 2
    lb_11_ge4 = abund_pp(3, 4) * abund_pp(5, 2) * abund_pp(11, 2)
    assert lb_11_ge4 == Fraction(4123, 2025) and lb_11_ge4 > 2

    # Check q3 = 13: if v3 >= 4, v5 >= 2, v13 >= 2 => 228811/114075 > 2
    lb_13_ge4 = abund_pp(3, 4) * abund_pp(5, 2) * abund_pp(13, 2)
    assert lb_13_ge4 == Fraction(228811, 114075) and lb_13_ge4 > 2

    unb13: list[tuple[int, int]] = []
    bnd13: list[tuple[int, int, int]] = []
    q4 = 17
    while 72 * (13 - 1) * (q4 - 1) * (q4 + 1) < 65 * 13 * q4 * (q4 + 2):
        D = 72 * (13 - 1) * (q4 - 1) - 65 * 13 * q4
        if D <= 0:
            unb13.append((13, q4))
        else:
            m5 = (72 * (13 - 1) * (q4 - 1) - 1) // D
            bnd13.append((13, q4, m5))
        q4 = int(sympy.nextprime(q4))

    unb17: list[tuple[int, int]] = []
    bnd17: list[tuple[int, int, int]] = []
    for q3 in [17, 19, 23, 29, 31, 37, 41]:
        q4 = int(sympy.nextprime(q3))
        while 16 * (q3 - 1) * (q4 - 1) * (q4 + 1) < 15 * q3 * q4 * (q4 + 2):
            D = 16 * (q3 - 1) * (q4 - 1) - 15 * q3 * q4
            if D <= 0:
                unb17.append((q3, q4))
            else:
                m5 = (16 * (q3 - 1) * (q4 - 1) - 1) // D
                bnd17.append((q3, q4, m5))
            q4 = int(sympy.nextprime(q4))

    return {"unb17": unb17, "bnd17": bnd17, "unb13": unb13, "bnd13": bnd13}


def killer_survivors(primes_n: list[int], euler_p: int, mode: str = "full") -> list[int]:
    """
    Return non-Euler primes in `primes_n` lacking a valid killer edge (r, d).
    Modes:
      - "ord_only": checks d >= 3 prime | (r-1)/2, pow(x, d, r) == 1, and Phi_d(x) % r == 0
      - "k6r": additionally checks smooth(Phi_d(x), primes_n) for d in {3, 5}
      - "full": additionally checks smooth(Phi_d(x), primes_n) for all d >= 3
      - "witness": checks d in {3, 5} smoothness + witnesses [1609, 3581, 24169, 35671] for d >= 7
    """
    witnesses = [1609, 3581, 24169, 35671]
    bad = []
    for x in primes_n:
        if x == euler_p:
            continue
        has_edge = False
        for r in primes_n:
            if r == x:
                continue
            for d in sorted(sympy.factorint((r - 1) // 2)):
                if d < 3 or pow(x, d, r) != 1 or x % r == 1:
                    continue
                if mode == "ord_only":
                    has_edge = True
                    break
                if d == 3:
                    if strip_primes(1 + x + x * x, primes_n) != 1:
                        continue
                elif d == 5:
                    if strip_primes(1 + x + x**2 + x**3 + x**4, primes_n) != 1:
                        continue
                elif mode == "full":
                    phi_d = (x**d - 1) // (x - 1)
                    if strip_primes(phi_d, primes_n) != 1:
                        continue
                elif mode == "witness":
                    if any((w not in primes_n) and pow(x, d, w) == 1 and x % w != 1 for w in witnesses):
                        continue
                has_edge = True
                break
            if has_edge:
                break
        if not has_edge:
            bad.append(x)
    return bad


def battery_0_extract_and_verify() -> tuple[list[tuple[int, int]], list[tuple[int, int, int]], list[tuple[int, int, int]]]:
    print("=" * 78)
    print("0. EXTRACTION & DOUBLE CONTRÔLE DES 181 PAIRES (OmegaSixBase.lean)")
    print("=" * 78)
    lean_tbl = parse_lean_tables()
    derived = derive_181_pairs()

    assert lean_tbl["unb17"] == derived["unb17"]
    assert lean_tbl["bnd17"] == derived["bnd17"]
    assert lean_tbl["unb13"] == derived["unb13"]
    assert lean_tbl["bnd13"] == derived["bnd13"]

    unb79 = [(11, 13)] + lean_tbl["unb13"] + lean_tbl["unb17"]
    bnd13_10 = lean_tbl["bnd13"]
    bnd17_92 = lean_tbl["bnd17"]
    assert len(unb79) == 79
    assert len(bnd13_10) == 10
    assert len(bnd17_92) == 92
    assert len(unb79) + len(bnd13_10) + len(bnd17_92) == 181

    # Verify per-q3 counts
    by_q3_unb: dict[int, int] = {}
    for q3, _ in unb79:
        by_q3_unb[q3] = by_q3_unb.get(q3, 0) + 1
    assert by_q3_unb == {11: 1, 13: 8, 17: 47, 19: 16, 23: 6, 29: 1}

    by_q3_bnd: dict[int, int] = {}
    for q3, _, _ in bnd13_10 + bnd17_92:
        by_q3_bnd[q3] = by_q3_bnd.get(q3, 0) + 1
    assert by_q3_bnd == {13: 10, 17: 43, 19: 18, 23: 10, 29: 8, 31: 7, 37: 4, 41: 2}

    print(f"79 paires NON BORNÉES vérifiées (exact match Lean) : {by_q3_unb}")
    print(f"102 paires BORNÉES vérifiées (exact match Lean)    : {by_q3_bnd}")
    print("  (11, 13) : I(3^4)*I(5^2)*I(11^2) = 4123/2025 > 2 => v3 = 2 forcé.")
    print("  q3 = 13  : I(3^4)*I(5^2)*I(13^2) = 228811/114075 > 2, sigma(13^1)=2*7 => v3 = 2 forcé.")
    return unb79, bnd13_10, bnd17_92


def battery_1_unbounded_79(unb79: list[tuple[int, int]]) -> list[tuple[int, int, int, int, int, int]]:
    print("\n" + "=" * 78)
    print("1. BATTERIE 1 — ANALYSE COMPLÈTE DES 79 PAIRES NON BORNÉES (P.p = q5)")
    print("=" * 78)

    # 1.1 Internal killer graph in {3, 5, q3, q4}
    patterns: dict[tuple[str, str, str, str], list[tuple[int, int]]] = {}
    pairs_5_valid: list[tuple[int, int, list]] = []
    pairs_5_none: list[tuple[int, int, list]] = []
    pairs_31_details: list[tuple[int, int, dict]] = []
    forced_q5_from_edges: list[tuple[int, int, int, int, int, int]] = []
    mod1_false_hits: list[tuple[int, int, int, int, int]] = []

    for q3, q4 in unb79:
        ps = [3, 5, q3, q4]
        edge_info: dict[int, list[tuple[int, int, str, object]]] = {}
        for x in ps:
            lst = []
            for r in ps:
                if r == x:
                    continue
                for d in sorted(sympy.factorint((r - 1) // 2)):
                    if d < 3 or pow(x, d, r) != 1:
                        continue
                    phi_d = (x**d - 1) // (x - 1)
                    if phi_d % r != 0:
                        mod1_false_hits.append((q3, q4, x, r, d))
                        lst.append((r, d, "MOD1_NO_DIV", None))
                        continue
                    rem = strip_primes(phi_d, ps)
                    st, info = classify_cofactor(rem, q4)
                    lst.append((r, d, st, info))
                    if st == "FORCES_Q5":
                        assert isinstance(info, int)
                        forced_q5_from_edges.append((q3, q4, info, x, r, d))
            edge_info[x] = lst

        def best_status(lst: list[tuple[int, int, str, object]]) -> str:
            sts = {e[2] for e in lst}
            if "INTERNAL" in sts:
                return "INT"
            if "FORCES_Q5" in sts:
                return "FQ5"
            if sts - {"MOD1_NO_DIV"}:
                return "IMP"
            return "NONE"

        pat = tuple(best_status(edge_info[x]) for x in ps)
        assert len(pat) == 4
        patterns.setdefault(pat, []).append((q3, q4))  # type: ignore[arg-type]

        valid_5 = [e for e in edge_info[5] if e[2] in ("INTERNAL", "FORCES_Q5")]
        if valid_5:
            pairs_5_valid.append((q3, q4, valid_5))
        else:
            pairs_5_none.append((q3, q4, edge_info[5]))

        if 31 in (q3, q4):
            pairs_31_details.append((q3, q4, edge_info))

    print("\n--- 1.1 Graphe interne des killers dans {3, 5, q3, q4} ---")
    print("Distribution des motifs (3, 5, q3, q4) [INT=100% interne, FQ5=force q5, IMP=edge impossible, NONE=aucun]:")
    for pat, plist in sorted(patterns.items()):
        print(f"  {pat}: {len(plist)} paires -> {plist[:8]}{' ...' if len(plist) > 8 else ''}")

    print(f"\nPaires où `5` n'a AUCUNE arête interne valide : {len(pairs_5_none)} / 79")
    for q3, q4, e5 in pairs_5_none:
        if e5:
            print(f"  ({q3}, {q4}) arêtes 5^d ≡ 1 mais impossibles : {e5}")
    print(f"Paires où `5` possède une arête interne valide : {len(pairs_5_valid)} / 79")
    for q3, q4, e5 in pairs_5_valid:
        print(f"  ({q3}, {q4}) : {e5} (Phi_3(5) = {1 + 5 + 25})")

    print("\nDétail complet des 5 paires avec 31 ∈ {q3, q4} :")
    for q3, q4, info in pairs_31_details:
        print(f"  ({q3}, {q4}) : {info}")

    print(f"\nHits pièges x ≡ 1 (mod r) où x^d ≡ 1 (mod r) mais r ∤ Phi_d(x) : {len(mod1_false_hits)}")
    for item in mod1_false_hits:
        print(f"  {item}")

    print(f"\nTriplets (q3, q4, q5) forcés par une arête interne Phi_d(x) : {len(forced_q5_from_edges)}")
    for t in forced_q5_from_edges:
        print(f"  {t}")

    # 1.2 Analysis of v5(n) and v3(n) across the 79 pairs
    print("\n--- 1.2 Analyse v5(n) et v3(n) sur les 79 paires ---")
    # Verify v5(sigma(3^(2e))) = 0 always (ord_5(3) = 4 even)
    assert pow(3, 2, 5) == 4 and pow(3, 4, 5) == 1
    # Check all primes q in {q3, q4} across 79 pairs:
    primes_79 = sorted({q for q3, q4 in unb79 for q in (q3, q4)})
    q_mod5_eq1 = [q for q in primes_79 if q % 5 == 1]
    q_mod3_eq1 = [q for q in primes_79 if q % 3 == 1]
    print(f"Primes q ∈ {{q3, q4}} avec q ≡ 1 [MOD 5] ({len(q_mod5_eq1)}): {q_mod5_eq1}")
    for q in q_mod5_eq1:
        phi5 = 1 + q + q**2 + q**3 + q**4
        print(f"  Phi_5({q}) = {sympy.factorint(phi5)}")
    # Verify NEVER both q3 % 5 == 1 and q4 % 5 == 1 in unb79!
    both_mod5 = [(q3, q4) for q3, q4 in unb79 if q3 % 5 == 1 and q4 % 5 == 1]
    assert len(both_mod5) == 0, both_mod5
    print("Vérifié : sur les 79 paires, JAMAIS q3 ≡ 1 [MOD 5] et q4 ≡ 1 [MOD 5] simultanément => 25 ∣ σ(q5^α) impossible si q5 ≡ 1 [MOD 5] !")

    print(f"Primes q ∈ {{q3, q4}} avec q ≡ 1 [MOD 3] ({len(q_mod3_eq1)}): {q_mod3_eq1}")
    for q in q_mod3_eq1:
        phi3 = 1 + q + q**2
        fac = sympy.factorint(phi3)
        if q <= 43 or set(fac.keys()).issubset({3, 5, 11, 13, 17, 19, 23, 29, q}):
            print(f"  Phi_3({q}) = {fac}")

    # Check v3 = 6 on ge17: sigma(3^6) = 1093 prime, (1093+1)/2 = 547 prime > 251 = max(q4)
    assert sigma_pp(3, 6) == 1093 and sympy.isprime(1093) and sympy.isprime(547)
    max_q4_unb = max(q4 for _, q4 in unb79)
    assert max_q4_unb == 251 < 547
    # Check v3 = 2, 4, 6, 8, 10 and v5 = 2, 4
    assert sigma_pp(3, 2) == 13
    assert sigma_pp(3, 4) == 121 == 11**2
    assert sigma_pp(5, 2) == 31 and 31 % 4 == 3
    assert sigma_pp(5, 4) == 781 == 11 * 71 and 71 % 4 == 3
    print("Small exponents verified: σ(3^2)=13, σ(3^4)=11^2, σ(3^6)=1093 (547 ∣ 1094, 547 > 251), σ(5^2)=31 (3 mod 4), σ(5^4)=11*71.")

    # 1.3 Active counterexample hunting & tight bounds on the 79 pairs
    print("\n--- 1.3 Chasse aux contre-exemples / bornes serrées & fermeture des 79 paires ---")
    # (a) Refute naive (6, 6, 4, 2) on ge17
    fail_6642 = []
    for q3, q4 in unb79:
        if q3 >= 17:
            val = abund_pp(3, 6) * abund_pp(5, 6) * abund_pp(q3, 4) * abund_pp(q4, 2)
            if val <= 2:
                fail_6642.append((q3, q4, val))
    assert [x[:2] for x in fail_6642] == [(17, 229), (17, 233), (17, 239), (17, 241), (17, 251)]
    print(f"[RÉFUTÉ (6,6,4,2) sur ge17] {len(fail_6642)} contre-exemples exacts : "
          + ", ".join(f"({a},{b}): {fmt_frac_dec(v)}" for a, b, v in fail_6642))

    # (b) Verify (8, 6, 4, 2) passes ALL 70 ge17 pairs
    min_8642 = None
    for q3, q4 in unb79:
        if q3 >= 17:
            val = abund_pp(3, 8) * abund_pp(5, 6) * abund_pp(q3, 4) * abund_pp(q4, 2)
            assert val > 2, (q3, q4, val)
            if min_8642 is None or val < min_8642[2]:
                min_8642 = (q3, q4, val)
    assert min_8642 is not None
    print(f"[VÉRIFIÉ (8,6,4,2) sur les 70 ge17] Min atteint en ({min_8642[0]}, {min_8642[1]}) = "
          f"{min_8642[2].numerator}/{min_8642[2].denominator} (~{fmt_frac_dec(min_8642[2])}) > 2 !")

    # (c) Refute naive (2, 2, 2, 2) on q3 <= 13, verify (2, 4, 2, 2) passes ALL 9 q3 <= 13 pairs
    fail_2222 = []
    min_2422 = None
    for q3, q4 in unb79:
        if q3 <= 13:
            v2222 = abund_pp(3, 2) * abund_pp(5, 2) * abund_pp(q3, 2) * abund_pp(q4, 2)
            if v2222 <= 2:
                fail_2222.append((q3, q4, v2222))
            v2422 = abund_pp(3, 2) * abund_pp(5, 4) * abund_pp(q3, 2) * abund_pp(q4, 2)
            assert v2422 > 2
            if min_2422 is None or v2422 < min_2422[2]:
                min_2422 = (q3, q4, v2422)
    assert [x[:2] for x in fail_2222] == [(13, 37), (13, 41), (13, 43)]
    assert min_2422 is not None
    print(f"[RÉFUTÉ (2,2,2,2) sur q3<=13] 3 contre-exemples : "
          + ", ".join(f"({a},{b}): {fmt_frac_dec(v)}" for a, b, v in fail_2222))
    print(f"[VÉRIFIÉ (2,4,2,2) sur les 9 q3<=13] Min en ({min_2422[0]}, {min_2422[1]}) = "
          f"{min_2422[2].numerator}/{min_2422[2].denominator} (~{fmt_frac_dec(min_2422[2])}) > 2 !")

    # (d) Check v_q3 = 2 on ge17 (q3 in {17, 19, 23, 29})
    assert sigma_pp(17, 2) == 307 and sympy.isprime(307) and 307 % 4 == 3
    assert sigma_pp(19, 2) == 381 == 3 * 127 and sympy.isprime(127) and 127 % 4 == 3
    assert max(q4 for q3, q4 in unb79 if q3 == 19) == 89 < 127
    assert sigma_pp(23, 2) == 553 == 7 * 79
    assert sigma_pp(29, 2) == 871 == 13 * 67
    print("[VÉRIFIÉ v_{q3} = 2 impossible sur les 70 ge17] σ(17^2)=307 (3 mod 4), σ(19^2)=3*127 (127>89, 3 mod 4), 7∣σ(23^2), 13∣σ(29^2).")

    # (e) Check v5 = 2 on (13, 31), (17, 31), (19, 31), (23, 31), (29, 31)
    assert abund_pp(3, 2) * abund_pp(5, 2) * abund_pp(13, 2) * abund_pp(31, 2) == Fraction(20191, 10075) > 2
    for q3 in (17, 19, 23):
        val = abund_pp(3, 8) * abund_pp(5, 2) * abund_pp(q3, 4) * abund_pp(31, 2)
        assert val > 2
    val_29_31 = abund_pp(3, 8) * abund_pp(5, 2) * abund_pp(29, 4) * abund_pp(31, 2)
    assert val_29_31 < 2
    ub4_29_31 = Fraction(3, 2) * abund_pp(5, 2) * Fraction(29, 28) * Fraction(31, 30)
    assert ub4_29_31 < 2
    # Exact bound on q5 for (29, 31) under v5 = 2:
    # (3/2)*(31/25)*(29/28)*(31/30)*q5/(q5-1) > 2  <=>  961*29*q5 > 1000*28*(q5-1)
    D_29_31 = 1000 * 28 - 961 * 29
    assert D_29_31 == 131
    m5_29_31 = (1000 * 28 - 1) // D_29_31
    assert m5_29_31 == 213
    cand_29_31 = [q5 for q5 in range(33, m5_29_31 + 1, 2)
                  if sympy.isprime(q5) and q5 % 4 == 1 and strip_primes((q5 + 1) // 2, [3, 5, 29, 31]) == 1]
    assert cand_29_31 == [53, 61, 89, 149, 173]
    for q5 in cand_29_31:
        dead_ord = killer_survivors([3, 5, 29, 31, q5], q5, mode="ord_only")
        assert 3 in dead_ord
    print(f"[RÉFUTÉ (29,31,v5=2) avec I>2] I(3^8,5^2,29^4,31^2) = ~{fmt_frac_dec(val_29_31)} < 2 ; "
          f"fermé par ub4 < 2 => q5 <= 213 => candidats {cand_29_31}, tous tués dès ord_only (3 sans arête pour les 5) !")
    print("Fermeture des 79 paires non bornées : 0 SURVIVANT !")

    return forced_q5_from_edges


def gen_smooth_4(q3: int, q4: int, lim: int) -> tuple[int, list[int]]:
    vals = [1]
    for p in (3, 5, q3, q4):
        nxt = []
        for v in vals:
            cur = v
            while cur <= lim:
                nxt.append(cur)
                cur *= p
        vals = nxt
    return len(vals), vals


def battery_2_bounded_102(bnd13_10: list[tuple[int, int, int]], bnd17_92: list[tuple[int, int, int]]) -> None:
    print("\n" + "=" * 78)
    print("2. BATTERIE 2 — ENUMÉRATION FRIABLE & FERMETURE DES 102 PAIRES BORNÉES")
    print("=" * 78)

    all_mode_b_surv: list[tuple[str, int, int, int]] = []

    for label, pairs in [("boundedPairsQ13K6 (10)", bnd13_10), ("boundedPairsGe17K6 (92)", bnd17_92)]:
        tot_smooth = 0
        max_smooth = (0, None)
        tot_cands = 0
        surv_ord: list[tuple[int, int, int]] = []
        surv_k6r: list[tuple[int, int, int]] = []
        surv_wit: list[tuple[int, int, int]] = []
        surv_full: list[tuple[int, int, int]] = []

        for q3, q4, m5 in pairs:
            lim = (m5 + 1) // 2
            nsm, ys = gen_smooth_4(q3, q4, lim)
            tot_smooth += nsm
            if nsm > max_smooth[0]:
                max_smooth = (nsm, (q3, q4, m5))
            cands_smooth = sorted({2 * y - 1 for y in ys if q4 < 2 * y - 1 <= m5 and (2 * y - 1) % 4 == 1 and sympy.isprime(2 * y - 1)})
            # Brute-force cross-check over [q4+2 .. m5]
            cands_brute = [q5 for q5 in range(q4 + 2, m5 + 1, 2)
                           if q5 % 4 == 1 and sympy.isprime(q5) and strip_primes((q5 + 1) // 2, [3, 5, q3, q4]) == 1]
            assert cands_smooth == cands_brute, (q3, q4, m5, cands_smooth, cands_brute)
            tot_cands += len(cands_smooth)

            for q5 in cands_smooth:
                ps = [3, 5, q3, q4, q5]
                if not killer_survivors(ps, q5, mode="ord_only"):
                    surv_ord.append((q3, q4, q5))
                if not killer_survivors(ps, q5, mode="k6r"):
                    surv_k6r.append((q3, q4, q5))
                    all_mode_b_surv.append((label, q3, q4, q5))
                if not killer_survivors(ps, q5, mode="witness"):
                    surv_wit.append((q3, q4, q5))
                if not killer_survivors(ps, q5, mode="full"):
                    surv_full.append((q3, q4, q5))

        print(f"\n[{label}]")
        print(f"  Double contrôle friable == force brute : OK (0 manque, 0 surplus)")
        print(f"  Produits friables totaux : {tot_smooth} ; max = {max_smooth[0]} sur {max_smooth[1]}")
        print(f"  Candidats q5 premiers ≡ 1 [MOD 4] : {tot_cands}")
        print(f"  Survivants ord_only (sans friabilité Phi_d) : {len(surv_ord)} -> {surv_ord}")
        print(f"  Survivants hasKillerEdgeK6R (d ∈ {{3,5}})    : {len(surv_k6r)} -> {surv_k6r}")
        print(f"  Survivants witness (+ [1609,3581,24169,35671]) : {len(surv_wit)} -> {surv_wit}")
        print(f"  Survivants killer_survivors COMPLET (tout d)   : {len(surv_full)} -> {surv_full}")
        assert len(surv_wit) == 0 and len(surv_full) == 0

    print("\n--- 2.3 Analyse détaillée des 9 survivants de hasKillerEdgeK6R (d ∈ {3, 5}) ---")
    for label, q3, q4, q5 in all_mode_b_surv:
        ps = [3, 5, q3, q4, q5]
        fp1 = sympy.factorint(q5 + 1)
        ub = Fraction(3, 2) * Fraction(5, 4) * Fraction(q3, q3 - 1) * Fraction(q4, q4 - 1) * Fraction(q5, q5 - 1)
        e3_min = 2
        lb = abund_pp(3, e3_min) * abund_pp(5, 2) * abund_pp(q3, 2) * abund_pp(q4, 2) * abund_pp(q5, 1)
        print(f"\n  Triplet ({q3}, {q4}, {q5}) [{label}] :")
        print(f"    q5 + 1 = {fp1} | lb_min(v3=2,a=1)={fmt_frac_dec(lb)}, ub_asymp={fmt_frac_dec(ub)}")
        print(f"    α=1 : v3(q5+1)={fp1.get(3, 0)}, v5(q5+1)={fp1.get(5, 0)}")
        # Check alpha=1 closure (v3, v5 parity / abundancy)
        # Check v5 parity when v5(q5+1) is odd and no x in {3,q3,q4} has q_i == 1 (mod 5) or check v_x >= 6
        v5_sources = [x for x in (3, q3, q4) if x % 5 == 1]
        v3_sources = [x for x in (5, q3, q4) if x % 3 == 1]
        lb_66661 = abund_pp(3, 8) * abund_pp(5, 6) * abund_pp(q3, 6) * abund_pp(q4, 6) * abund_pp(q5, 1)
        print(f"    α=1 sources: v3_src={v3_sources}, v5_src={v5_sources}, I(3^8,5^6,q3^6,q4^6,q5^1)={fmt_frac_dec(lb_66661)} (>2? {lb_66661 > 2})")
        for x in (3, 5, q3, q4):
            # Inspect why x fails full killer check
            edges = []
            for r in ps:
                if r == x:
                    continue
                for d in sorted(sympy.factorint((r - 1) // 2)):
                    if d >= 3 and pow(x, d, r) == 1 and x % r != 1:
                        phi = (x**d - 1) // (x - 1)
                        rem = strip_primes(phi, ps)
                        edges.append((r, d, rem == 1, sympy.factorint(rem) if len(str(rem)) < 35 else f"{len(str(rem))}d"))
            print(f"    x={x}: killer edges = {edges}")
        # Check A_r(q5), B_r(q5) for r=3, 5 and r>=7 mod q^2
        A3, B3 = (q5**3 - 1) // (q5 - 1), (q5**3 + 1) // (q5 + 1)
        A5, B5 = (q5**5 - 1) // (q5 - 1), (q5**5 + 1) // (q5 + 1)
        rge7_hits = []
        for q in (q3, q4):
            for r in sorted(sympy.factorint((q - 1) // 2)):
                if r >= 7:
                    m1 = pow(q5, r, q)
                    if m1 == 1 or m1 == q - 1:
                        m2 = pow(q5, r, q * q)
                        rge7_hits.append((q, r, "A" if m1 == 1 else "B", m2 in (1, q * q - 1)))
        print(f"    5<=α: rem(A3)={strip_primes(A3,[3,5,q3,q4])}, rem(B3)={strip_primes(B3,[3,5,q3,q4])}, "
              f"rem(A5)={strip_primes(A5,[3,5,q3,q4])}, rem(B5)={strip_primes(B5,[3,5,q3,q4])}, "
              f"r>=7 hits={rge7_hits}")
        assert strip_primes(A3, [3, 5, q3, q4]) > 1 and strip_primes(B3, [3, 5, q3, q4]) > 1
        assert strip_primes(A5, [3, 5, q3, q4]) > 1 and strip_primes(B5, [3, 5, q3, q4]) > 1
        assert all(not sq for _, _, _, sq in rge7_hits)


def battery_3_forced_and_descartes(forced_q5: list[tuple[int, int, int, int, int, int]]) -> None:
    print("\n" + "=" * 78)
    print("3. BATTERIE 3 — CANDIDATS q5 FORCÉS SUR LES 79 PAIRES & FILTRE descartesSpoof")
    print("=" * 78)
    for q3, q4, q5, x, r, d in forced_q5:
        rem_p1 = strip_primes((q5 + 1) // 2, [3, 5, q3, q4])
        fp1 = sympy.factorint((q5 + 1) // 2)
        print(f"  Forcé ({q3}, {q4}, q5={q5}) [via Φ_{d}({x}), r={r}] : (q5+1)/2 = {fp1}, friable? {rem_p1 == 1}")
        assert rem_p1 > 1

    # Also test (13, 31, 61) which came from sigma(13^2) = 3*61 (already closed by v3=2,v5=2 -> I>2)
    assert strip_primes((61 + 1) // 2, [3, 5, 13, 31]) == 1
    assert killer_survivors([3, 5, 13, 31, 61], 61, mode="full") == [31]
    print("  Extra check (13, 31, 61) de σ(13^2)=3*61 : tué par I(3^2,5^2,13^2,31^2) > 2 ET par killer_survivors (31 sans arête).")

    # Verify descartesSpoof
    factors_formal = [(3, 2), (7, 2), (11, 2), (13, 2), (22021, 1)]
    val = 1
    sig_formal = 1
    rad_formal = 1
    for b, e in factors_formal:
        val *= b**e
        sig_formal *= sum(b**j for j in range(e + 1))
        rad_formal *= b
    assert val == 198585576189
    assert sig_formal == 2 * val
    assert rad_formal == 66129063
    assert not sympy.isprime(22021)
    assert sympy.factorint(22021) == {19: 2, 61: 1}
    true_pf = sympy.factorint(val)
    assert true_pf == {3: 2, 7: 2, 11: 2, 13: 2, 19: 2, 61: 1}
    true_omega = len(true_pf)
    assert true_omega == 6 and len(factors_formal) == 5
    true_sigma = 1
    for p, e in true_pf.items():
        true_sigma *= sigma_pp(p, e)
    assert true_sigma != 2 * val
    assert val % 5 != 0
    assert val % 12 == 9 and val % 468 == 117
    print(f"descartesSpoof vérifié : val={val}, formal_omega={len(factors_formal)}, true_omega={true_omega} "
          f"({true_pf}), 22021=19^2*61 non premier, 5 ∤ val, σ(val)≠2*val.")


def run_lean_stdin(code: str, timeout: int = 120) -> tuple[int, float, str, str]:
    t0 = time.perf_counter()
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=code,
        text=True,
        capture_output=True,
        cwd=str(REPO_ROOT),
        timeout=timeout,
    )
    dt = time.perf_counter() - t0
    return proc.returncode, dt, proc.stdout, proc.stderr


def battery_4_lean_probes() -> None:
    print("\n" + "=" * 78)
    print("4. BATTERIE 4 — SONDES LEAN v4.37.0 (lake env lean --stdin, ZERO lake build)")
    print("=" * 78)

    # 4.1 Exact signatures
    sig_code = """import Strategy.Proofs.OmegaSixBase
import Strategy.Proofs.OmegaSixAndLowerBound
import Assumptions.Proofs.SylvesterOmega
import Assumptions.Helpers

open Strategy.Proofs Assumptions Assumptions.Proofs

#check @five_primes_classification_k6
#check @six_le_omega_of_not_five_dvd
#check @sylvester_omega_ge_five
#check @powModK6_eq
#check @isPrimeK6_sound
#check @smoothListK6_sound
#check @cyclotomic_three_chain_contra_k6
#check @cyclotomic_five_chain_contra_k6
#check @div_sigma_prime_pow_cyclotomic_k6
"""
    rc, dt_sig, out, err = run_lean_stdin(sig_code)
    assert rc == 0, f"Lean signature probe failed:\n{out}\n{err}"
    print(f"4.1 Signatures exactes (9 théorèmes) : OK ({dt_sig:.2f}s)")

    # 4.2 Baseline import + helper definitions time
    prelude = """import Strategy.Proofs.OmegaSixBase

open Strategy.Proofs

def extendByPrimeK6T (p lim : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, y => if y ≤ lim then y :: extendByPrimeK6T p lim f (y * p) else []

def smooth4UpToK6T (q₃ q₄ lim : ℕ) : List ℕ :=
  [3, 5, q₃, q₄].foldl (fun acc p ↦ acc.flatMap (extendByPrimeK6T p lim 20)) [1]

def oddPrimeDivsFuelK6T : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, d, m =>
    if m ≤ 1 then []
    else if m < d * d then [m]
    else if m % d == 0 then d :: oddPrimeDivsFuelK6T f (d + 2) (stripPowK6 d 32 m)
    else oddPrimeDivsFuelK6T f (d + 2) m

def oddPrimeDivsK6T (m : ℕ) : List ℕ :=
  oddPrimeDivsFuelK6T 100 3 (stripPowK6 2 32 m)

def hasKillerEdgeK6T (ps : List ℕ) (x : ℕ) : Bool :=
  ps.any fun r ↦
    (r != x) &&
    ((oddPrimeDivsK6T ((r - 1) / 2)).any fun d ↦
      (powModK6 x d r == 1) &&
      (x % r != 1) &&
      (if d == 3 then smoothListK6 ps (1 + x + x * x)
       else if d == 5 then smoothListK6 ps (1 + x + x ^ 2 + x ^ 3 + x ^ 4)
       else !([1609, 3581, 24169, 35671].any fun w ↦
         !(ps.elem w) && powModK6 x d w == 1 && x % w != 1)))

def checkBoundedPairK6T (t : ℕ × ℕ × ℕ) : Bool :=
  let q₃ := t.1
  let q₄ := t.2.1
  let m₅ := t.2.2
  (smooth4UpToK6T q₃ q₄ ((m₅ + 1) / 2)).all fun y ↦
    let q₅ := 2 * y - 1
    if q₄ < q₅ && q₅ ≤ m₅ && q₅ % 4 == 1 && isPrimeK6 q₅ then
      let ps := [3, 5, q₃, q₄, q₅]
      !([3, 5, q₃, q₄].all (hasKillerEdgeK6T ps))
    else true
"""
    rc0, dt_base, out0, err0 = run_lean_stdin(prelude)
    assert rc0 == 0, f"Prelude failed:\n{out0}\n{err0}"
    print(f"4.2 Baseline import OmegaSixBase + defs : {dt_base:.2f}s")

    probes = [
        ("pair (17, 257, 65535)", "theorem t_17_257 : checkBoundedPairK6T (17, 257, 65535) = true := by decide\n"),
        ("batch 1 (ge17 take 30)", "theorem t_b1 : (boundedPairsGe17K6.take 30).all checkBoundedPairK6T = true := by decide\n"),
        ("batch 2 (ge17 drop 30 take 31)", "theorem t_b2 : ((boundedPairsGe17K6.drop 30).take 31).all checkBoundedPairK6T = true := by decide\n"),
        ("batch 3 (ge17 drop 61)", "theorem t_b3 : (boundedPairsGe17K6.drop 61).all checkBoundedPairK6T = true := by decide\n"),
        ("batch q13 (10 pairs)", "theorem t_q13 : boundedPairsQ13K6.all checkBoundedPairK6T = true := by decide\n"),
        (
            "79 unbounded abundancy checks",
            """
def sigPowK6T (p e : ℕ) : ℕ := (List.range (e + 1)).foldl (fun acc i ↦ acc + p ^ i) 0
def checkUnbGe17T (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 8 * 5 ^ 6 * p.1 ^ 4 * p.2 ^ 2) <
    sigPowK6T 3 8 * sigPowK6T 5 6 * sigPowK6T p.1 4 * sigPowK6T p.2 2
def checkUnbQ13T (p : ℕ × ℕ) : Bool :=
  2 * (3 ^ 2 * 5 ^ 4 * p.1 ^ 2 * p.2 ^ 2) <
    sigPowK6T 3 2 * sigPowK6T 5 4 * sigPowK6T p.1 2 * sigPowK6T p.2 2
theorem t_unb17 : unboundedPairsGe17K6.all checkUnbGe17T = true := by decide
theorem t_unb13 : unboundedPairsQ13K6.all checkUnbQ13T = true := by decide
theorem t_unb11 : checkUnbQ13T (11, 13) = true := by decide
""",
        ),
    ]
    for name, snippet in probes:
        rc, dt, out, err = run_lean_stdin(prelude + snippet)
        assert rc == 0, f"Lean probe '{name}' failed:\n{out}\n{err}"
        delta = max(0.0, dt - dt_base)
        print(f"    {name:34s} : total {dt:.2f}s (delta ~ {delta:.2f}s vs baseline) [OK]")

    # Combined single-file compile check for all 102 bounded + 79 unbounded
    all_in_one = prelude + "\n" + "\n".join(s for _, s in probes[1:])
    rc_all, dt_all, out_all, err_all = run_lean_stdin(all_in_one)
    assert rc_all == 0, f"Combined Lean benchmark failed:\n{out_all}\n{err_all}"
    print(f"4.3 Compilation combinée (102 bornées + 79 non bornées) : {dt_all:.2f}s total (zéro maxRecDepth) [OK]")


def main() -> int:
    unb79, bnd13_10, bnd17_92 = battery_0_extract_and_verify()
    forced_q5 = battery_1_unbounded_79(unb79)
    battery_2_bounded_102(bnd13_10, bnd17_92)
    battery_3_forced_and_descartes(forced_q5)
    battery_4_lean_probes()
    print("\n" + "=" * 78)
    print("TOUTES LES BATTERIES T1b RÉUSSIES (0 ERREUR, 0 SURVIVANT, LEAN BENCHMARK OK)")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    sys.exit(main())
