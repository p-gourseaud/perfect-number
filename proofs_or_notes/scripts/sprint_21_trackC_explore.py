#!/usr/bin/env python3
"""
Sprint 21 — Track C Exploration Script
100% EXACT arithmetic (int / Fraction / SymPy). ZERO float in verdicts, margins, or assertions.

Front 1 — Verrou C résiduel ultime (P.α = 1, ω(d) = 3, q₀ = q_max, e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2})
  - Test 1A: Scission a₂ = 0 vs a₂ ≥ 1 (brute-force Φ₇(q₀) pour q₀ ≤ 5000, LP exact Fraction,
             témoins c₀ = 1 et a₂ ≥ 1)
  - Test 1B: Couplage P.v / V₀ (`1 + P.p = 2 P.s P.v²`, `eq2` avec V₀) + percée JointRadicalBound
             `Fin k` sur `{q₁, ..., q_{k-1}, eq2}` combiné avec `Eq1` (`eq1_elim_g_t12`).

Front 2 — Axe 3 : Kanold `e_q = 5` (M¹⁰), `e_q = 6` (M¹²), et `e_q % 5 = 2` (dont `e_q = 12`)
  - Test 2A: Arbre cyclotomique exact pour `e_q = 5` (Φ₁₁)
  - Test 2B: Arbre cyclotomique exact pour `e_q = 6` (Φ₁₃)
  - Test 2C: Arbre cyclotomique exact pour `e_q % 5 = 2` (Φ₅) et `e_q = 12` (Φ₅ · Φ₂₅).
"""

from __future__ import annotations

import itertools
import time
from fractions import Fraction
from math import gcd
from typing import Dict, List, Optional, Sequence, Tuple

import sympy as sp


# =============================================================================
# EXACT RATIONAL LINEAR PROGRAMMING (VERTEX ENUMERATION, 100% FRACTION)
# =============================================================================

def solve_linear_system_exact(
    A: List[List[Fraction]], b: List[Fraction]
) -> Optional[List[Fraction]]:
    """Exact Gaussian elimination over Q (Fraction). Returns unique solution or None if singular."""
    n = len(A)
    M = [row[:] + [b[i]] for i, row in enumerate(A)]
    for col in range(n):
        pivot = None
        for r in range(col, n):
            if M[r][col] != 0:
                pivot = r
                break
        if pivot is None:
            return None
        if pivot != col:
            M[col], M[pivot] = M[pivot], M[col]
        piv_val = M[col][col]
        for j in range(col, n + 1):
            M[col][j] /= piv_val
        for r in range(n):
            if r != col and M[r][col] != 0:
                factor = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] -= factor * M[col][j]
    return [M[i][n] for i in range(n)]


def lp_vertices_exact(
    A_ub: List[List[Fraction]],
    b_ub: List[Fraction],
    A_eq: Optional[List[List[Fraction]]] = None,
    b_eq: Optional[List[Fraction]] = None,
) -> List[Tuple[Fraction, ...]]:
    """
    Enumerate ALL feasible vertices of {v : A_ub v <= b_ub, A_eq v = b_eq}
    in exact Fraction arithmetic. Assumes polytope is bounded (caller includes box bounds).
    """
    A_eq = A_eq or []
    b_eq = b_eq or []
    d = len(A_ub[0]) if A_ub else len(A_eq[0])
    n_eq = len(A_eq)
    need = d - n_eq
    if need < 0:
        raise ValueError("More equalities than variables")
    verts_set = set()
    for comb in itertools.combinations(range(len(A_ub)), need):
        mat = [A_eq[i] for i in range(n_eq)] + [A_ub[j] for j in comb]
        rhs = [b_eq[i] for i in range(n_eq)] + [b_ub[j] for j in comb]
        sol = solve_linear_system_exact(mat, rhs)
        if sol is None:
            continue
        # Check ALL inequalities and equalities strictly in exact Fraction
        ok = True
        for row, bi in zip(A_eq, b_eq):
            if sum(c * v for c, v in zip(row, sol)) != bi:
                ok = False
                break
        if not ok:
            continue
        for row, bi in zip(A_ub, b_ub):
            if sum(c * v for c, v in zip(row, sol)) > bi:
                ok = False
                break
        if ok:
            verts_set.add(tuple(sol))
    return sorted(verts_set)


def lp_opt_exact(
    A_ub: List[List[Fraction]],
    b_ub: List[Fraction],
    obj: List[Fraction],
    maximize: bool = True,
    A_eq: Optional[List[List[Fraction]]] = None,
    b_eq: Optional[List[Fraction]] = None,
) -> Tuple[bool, Optional[Fraction], List[Tuple[Fraction, ...]]]:
    """
    Solve exact rational LP over bounded polytope by vertex enumeration.
    Returns (feasible, opt_val, optimal_vertices).
    """
    verts = lp_vertices_exact(A_ub, b_ub, A_eq, b_eq)
    if not verts:
        return False, None, []
    vals = [sum(c * v for c, v in zip(obj, pt)) for pt in verts]
    opt = max(vals) if maximize else min(vals)
    opt_pts = [pt for pt, val in zip(verts, vals) if val == opt]
    return True, opt, opt_pts


def lp_feasibility_margin_exact(
    A_ub: List[List[Fraction]],
    b_ub: List[Fraction],
    relax_mask: List[bool],
    box_ub: List[List[Fraction]],
    box_b: List[Fraction],
    A_eq: Optional[List[List[Fraction]]] = None,
    b_eq: Optional[List[Fraction]] = None,
) -> Tuple[Fraction, List[Tuple[Fraction, ...]]]:
    """
    Find minimum t (can be negative if strictly feasible, positive if infeasible!)
    such that for rows with relax_mask[i]=True: a_i^T v <= b_i + t,
    and for rows with relax_mask[i]=False: a_i^T v <= b_i,
    plus box constraints and A_eq v = b_eq.
    Variable vector is (v_0, ..., v_{d-1}, t), with -100 <= t <= 100.
    If t_min > 0: INFEASIBLE by exact margin t_min!
    If t_min <= 0: FEASIBLE (with max simultaneous slack = -t_min >= 0)!
    """
    d = len(box_ub[0])
    new_A = []
    new_b = []
    for row, bi, rel in zip(A_ub, b_ub, relax_mask):
        new_A.append(row + [Fraction(-1) if rel else Fraction(0)])
        new_b.append(bi)
    for row, bi in zip(box_ub, box_b):
        new_A.append(row + [Fraction(0)])
        new_b.append(bi)
    # Bound t in [-100, 100]
    new_A.append([Fraction(0)] * d + [Fraction(1)])
    new_b.append(Fraction(100))
    new_A.append([Fraction(0)] * d + [Fraction(-1)])
    new_b.append(Fraction(100))
    new_A_eq = [row + [Fraction(0)] for row in (A_eq or [])]
    new_b_eq = list(b_eq or [])
    obj = [Fraction(0)] * d + [Fraction(1)]
    feas, opt, pts = lp_opt_exact(new_A, new_b, obj, maximize=False, A_eq=new_A_eq, b_eq=new_b_eq)
    assert feas and opt is not None
    assert Fraction(-100) < opt < Fraction(100), f"t hit artificial bound: {opt}"
    return opt, [pt[:-1] for pt in pts]


def F(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def ceil_frac(q: Fraction) -> int:
    return -(-q.numerator // q.denominator)


def phi_prime(p: int, q: int) -> int:
    """Φ_p(q) = (q^p - 1) // (q - 1) for prime p."""
    return (q ** p - 1) // (q - 1)


def sigma_pp(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def rad_int(n: int) -> int:
    res = 1
    for p in sp.factorint(n):
        res *= p
    return res


def fmt_pt(pt: Tuple[Fraction, ...], names: Sequence[str]) -> str:
    return "(" + ", ".join(f"{n}={v}" for n, v in zip(names, pt)) + ")"


# =============================================================================
# FRONT 1 — TEST 1A : VERROU C RÉSIDUEL (e₀ = 3, 1 < g_unram, e₂ ∈ {1, 2})
# =============================================================================

def run_front1_test1A() -> None:
    print("=" * 88)
    print("FRONT 1 — TEST 1A : Φ₇(q₀) (q₀ ≤ 5000), SCISSION a₂ = 0 vs a₂ ≥ 1 (LP EXACT FRACTION)")
    print("=" * 88)

    # -------------------------------------------------------------------------
    # 1A.0 : Brute-force sur tous les premiers q₀ ≤ 5000
    # -------------------------------------------------------------------------
    primes_5000 = list(sp.primerange(2, 5001))
    total_unram_factors = 0
    min_unram_r = None
    ram_count = 0
    q0_with_sq_unram = []
    for q0 in primes_5000:
        val = phi_prime(7, q0)
        facs = sp.factorint(val)
        for r, exp in facs.items():
            if r == 7:
                assert q0 % 7 == 1, f"7 | Φ₇({q0}) mais q₀ ≢ 1 (mod 7)"
                assert exp == 1, f"v₇(Φ₇({q0})) = {exp} ≠ 1!"
                ram_count += 1
            else:
                assert r % 7 == 1, f"r={r} | Φ₇({q0}) mais r ≢ 1 (mod 7)!"
                assert r >= 29, f"r={r} < 29!"
                assert q0 % r != 1, f"q₀={q0} ≡ 1 (mod {r})!"
                total_unram_factors += 1
                if min_unram_r is None or r < min_unram_r:
                    min_unram_r = r
                if exp >= 2:
                    q0_with_sq_unram.append((q0, r, exp))
    print(f"\n[1A.0 OK] Brute-force Φ₇(q₀) sur {len(primes_5000)} premiers q₀ ≤ 5000 :")
    print(f"  • v₇(Φ₇(q₀)) = 1 exact dans {ram_count} cas (tous q₀ ≡ 1 mod 7), 0 sinon.")
    print(f"  • {total_unram_factors} facteurs premiers non ramifiés r ≠ 7 : TOUS vérifient r ≡ 1 (mod 7),")
    print(f"    r ≥ 29 (min atteint r = {min_unram_r}), et q₀ ≢ 1 (mod r).")
    print(f"  • Cas r² | Φ₇(q₀) (q₀ ≤ 5000) : {q0_with_sq_unram[:10]} (total {len(q0_with_sq_unram)}).")
    print("  • COROLLAIRE EXACT pour a₂ = 0 et 1 < g_unram : a₁ ≥ 1 ⇒ q₁ ≡ 1 (mod 7) ⇒ q₁ ≥ 29 > 7")
    print("    ⇒ 7 ∉ {q₁, q₂, q₀} = d.pf ⇒ 7 ∤ d ⇒ g_ram = 1 AUTOMATIQUEMENT (g = q₁^{a₁} exact)!")

    # -------------------------------------------------------------------------
    # 1A.1 : Scission a₂ = 0 (g = q₁^{a₁}, 1 ≤ a₁ ≤ 2 e₁) — LP EXACT Fraction
    # -------------------------------------------------------------------------
    print("\n--- [1A.1] LP EXACT (Fraction) pour a₂ = 0 (q₂ ∤ g, g = q₁^{a₁}) ---")
    print("Variables : (x, y, E₁, α₁) = (log q₁, log q₂, 2 e₁ log q₁, a₁ log q₁) / log q₀")
    print("Contraintes de base :")
    print("  0 ≤ x ≤ y ≤ 1,  2x ≤ E₁ ≤ 10,  0 ≤ α₁ ≤ E₁,  α₁ ≤ 6")
    print("  drop_q0 (Fin 2): E₁ - x + (2e₂ - 1)y ≤ 1")
    print("  divisibilité σ(q₂^{2e₂}) | q₁^{2e₁ - a₁} q₀^6 :")
    print("    • Cas b₂₀ ≥ 1 (q₀ | σ(q₂^{2e₂})) : 2e₂ y ≥ 1 ET (pour b₂₀=1 : 2e₂ y - 1 ≤ E₁ - α₁)")
    print("    • Cas b₂₀ = 0 (q₀ ∤ σ(q₂^{2e₂})) : 2e₂ y ≤ E₁ - α₁  [NB: déjà fermé par EffectiveABC seul!]")
    print("  Comparaison 2 jeux d'équations abc sur q₀ :")
    print("    • Modèle M1 (T12.3 éliminant g seul) : 1 ≤ 3x + 3y")
    print("    • Modèle M2 (Eq1 + Eq2 sans éliminer g) : α₁ ≤ 1 + x + y  ET  2 ≤ α₁ + 2x + 2y")

    names_a2_0 = ("x", "y", "E1", "a1")

    def build_and_solve_a2_0(
        e2: int,
        model: str,
        b20_mode: str,
        e1_fixed: Optional[int] = None,
    ) -> Tuple[Fraction, List[Tuple[Fraction, ...]]]:
        # Box / structural inequalities (NOT relaxed)
        box_A = [
            [F(-1), F(0), F(0), F(0)],     # -x <= 0
            [F(1), F(-1), F(0), F(0)],     # x - y <= 0
            [F(0), F(1), F(0), F(0)],      # y <= 1
            [F(2), F(0), F(-1), F(0)],     # 2x - E1 <= 0
            [F(0), F(0), F(1), F(0)],      # E1 <= 10
            [F(0), F(0), F(0), F(-1)],     # -a1 <= 0
            [F(0), F(0), F(-1), F(1)],     # a1 - E1 <= 0
            [F(0), F(0), F(0), F(1)],      # a1 <= 6
        ]
        box_b = [F(0), F(0), F(1), F(0), F(10), F(0), F(0), F(6)]

        A_eq = []
        b_eq = []
        if e1_fixed is not None:
            A_eq.append([F(2 * e1_fixed), F(0), F(-1), F(0)])
            b_eq.append(F(0))

        # Core arithmetic / abc / JRB inequalities (RELAXED to measure exact margin t_min)
        A_ub = []
        b_ub = []
        rel = []

        # drop_q0: E1 - x + (2*e2 - 1)*y <= 1
        A_ub.append([F(-1), F(2 * e2 - 1), F(1), F(0)])
        b_ub.append(F(1))
        rel.append(True)

        # abc on q0
        if model == "M1_T12.3":
            # 1 <= 3x + 3y  <=>  -3x - 3y <= -1
            A_ub.append([F(-3), F(-3), F(0), F(0)])
            b_ub.append(F(-1))
            rel.append(True)
        elif model == "M2_Eq1_Eq2":
            # Eq1: a1 <= 1 + x + y  <=>  -x - y + a1 <= 1
            A_ub.append([F(-1), F(-1), F(0), F(1)])
            b_ub.append(F(1))
            rel.append(True)
            # Eq2: 2 <= a1 + 2x + 2y  <=>  -2x - 2y - a1 <= -2
            A_ub.append([F(-2), F(-2), F(0), F(-1)])
            b_ub.append(F(-2))
            rel.append(True)
        else:
            raise ValueError(model)

        # Divisibility σ(q2^{2e2}) | q1^{2e1 - a1} q0^6
        if b20_mode == "b20=0":
            # 2*e2*y <= E1 - a1  <=>  2*e2*y - E1 + a1 <= 0
            A_ub.append([F(0), F(2 * e2), F(-1), F(1)])
            b_ub.append(F(0))
            rel.append(True)
        elif b20_mode == "b20>=1_loose":
            # 2*e2*y >= 1  <=>  -2*e2*y <= -1
            A_ub.append([F(0), F(-2 * e2), F(0), F(0)])
            b_ub.append(F(-1))
            rel.append(True)
            # 2*e2*y <= E1 - a1 + 6
            A_ub.append([F(0), F(2 * e2), F(-1), F(1)])
            b_ub.append(F(6))
            rel.append(True)
        elif b20_mode == "b20=1_exact":
            # b20 = 1 => 2*e2*y >= 1 AND 2*e2*y - 1 = b21*x <= E1 - a1
            A_ub.append([F(0), F(-2 * e2), F(0), F(0)])
            b_ub.append(F(-1))
            rel.append(True)
            A_ub.append([F(0), F(2 * e2), F(-1), F(1)])
            b_ub.append(F(1))
            rel.append(True)
        elif b20_mode == "b20>=2_exact":
            # b20 >= 2 => 2*e2*y >= 2 (impossible for e2=1 since y <= 1; for e2=2 gives y >= 1/2)
            A_ub.append([F(0), F(-2 * e2), F(0), F(0)])
            b_ub.append(F(-2))
            rel.append(True)
        else:
            raise ValueError(b20_mode)

        return lp_feasibility_margin_exact(A_ub, b_ub, rel, box_A, box_b, A_eq, b_eq)

    for e2 in [2, 1]:
        print(f"\n  >>> Cas a₂ = 0, e₂ = {e2} :")
        modes = ["b20=0", "b20>=1_loose", "b20=1_exact"]
        if e2 == 2:
            modes.append("b20>=2_exact")
        for model in ["M1_T12.3", "M2_Eq1_Eq2"]:
            for b20_mode in modes:
                t_min, pts = build_and_solve_a2_0(e2, model, b20_mode)
                status = f"INFAISABLE (marge +{t_min})" if t_min > 0 else f"FAISABLE (slack max {-t_min})"
                print(f"    {model:10s} | {b20_mode:13s} | {status:28s} | sommet: {fmt_pt(pts[0], names_a2_0)}")
        # Also test fixed e1 = 1, 2, 3, 4 for M2_Eq1_Eq2 + b20=1_exact
        if e2 == 1:
            print("    Détail e₂ = 1, M2_Eq1_Eq2, b₂₀ = 1 (car b₂₀ ≤ 2e₂ - 1 = 1) selon e₁ fixé :")
            for e1 in [1, 2, 3, 4, 5]:
                t_min, pts = build_and_solve_a2_0(1, "M2_Eq1_Eq2", "b20=1_exact", e1_fixed=e1)
                status = f"INFAISABLE (marge +{t_min})" if t_min > 0 else f"FAISABLE (slack max {-t_min})"
                print(f"      e₁={e1} : {status:28s} | {fmt_pt(pts[0], names_a2_0)}")

    # Assert key exact discovery for a2 = 0, e2 = 2:
    t_e2_2_m2, _ = build_and_solve_a2_0(2, "M2_Eq1_Eq2", "b20>=1_loose")
    assert t_e2_2_m2 > 0, f"Expected a2=0, e2=2, M2_Eq1_Eq2 infeasible, got {t_e2_2_m2}"
    t_e2_2_m2_b0, _ = build_and_solve_a2_0(2, "M2_Eq1_Eq2", "b20=0")
    assert t_e2_2_m2_b0 > 0, f"Expected a2=0, e2=2, b20=0, M2_Eq1_Eq2 infeasible, got {t_e2_2_m2_b0}"
    t_e2_2_m1, _ = build_and_solve_a2_0(2, "M1_T12.3", "b20>=1_loose")
    print(f"\n  [CLÉ 1A.1] Pour a₂ = 0, e₂ = 2 :")
    print(f"    • Avec T12.3 seul (M1) : marge t_min = {t_e2_2_m1} ({'INFAISABLE' if t_e2_2_m1 > 0 else 'FAISABLE!'})")
    print(f"    • Avec Eq2 directe utilisant g ≤ q₁^{{2e₁}} (M2) : INFAISABLE pour TOUT b₂₀ (marge +{t_e2_2_m2} / +{t_e2_2_m2_b0})!")
    print("      Preuve 3 lignes : drop_q0 ⇒ E₁ - x + 3y ≤ 1 ; x ≤ y ⇒ x ≤ 1/4 ;")
    print("      Eq2 ⇒ 2 ≤ α₁ + 2x + 2y ≤ E₁ + 2x + 2y ≤ (1 + x - 3y) + 2x + 2y = 1 + 3x - y ≤ 1 + 2x ≤ 3/2 < 2!")
    print("    • Pour a₂ = 0, e₂ = 1 : M2 reste FAISABLE pour e₁ = 1, 2 (fermé seulement pour e₁ ≥ 3? Vérifié ci-dessus!).")

    # Check exact threshold e1 for a2=0, e2=1, M2, b20=1_exact
    t_e1_3, _ = build_and_solve_a2_0(1, "M2_Eq1_Eq2", "b20=1_exact", e1_fixed=3)
    t_e1_2, _ = build_and_solve_a2_0(1, "M2_Eq1_Eq2", "b20=1_exact", e1_fixed=2)
    t_e1_1, _ = build_and_solve_a2_0(1, "M2_Eq1_Eq2", "b20=1_exact", e1_fixed=1)
    assert t_e1_1 <= 0 and t_e1_2 <= 0 and t_e1_3 > 0, (t_e1_1, t_e1_2, t_e1_3)

    # -------------------------------------------------------------------------
    # 1A.2 : Scission a₂ ≥ 1 (q₂ | g, e₂ ∈ {1, 2})
    # -------------------------------------------------------------------------
    print("\n--- [1A.2] Scission a₂ ≥ 1 (q₂ | g, q₂ ≡ 1 mod 7, q₂ ≥ 29) ---")

    # (i) e2 = 1, a2 = 2 : σ(q₁^{2e₁}) = q₀^{c₀} (1 ≤ c₀ ≤ 6)
    print("\n  (i) Cas e₂ = 1, a₂ = 2 ⇒ q₂ ∤ σ(q₁^{2e₁}) ⇒ σ(q₁^{2e₁}) = q₀^{c₀} (1 ≤ c₀ ≤ 6) :")
    # Check abc exponent for c0 >= 2
    for c0 in range(2, 7):
        # 1 + (q1 - 1) q0^{c0} = q1^{2e1 + 1}; rad < q1^2 q0 < 2^{1/c0} q1^{2 + 2e1/c0}
        # margin = (2e1 + 1) - (2 + 2e1/c0) = 2e1*(1 - 1/c0) - 1
        m_e1_2 = 4 * (1 - F(1, c0)) - 1
        assert m_e1_2 >= 1
        print(f"    c₀ = {c0} : e₁ = 1 impossible (q₁²+q₁+1 < q₀² ≤ q₀^{c0}) ; "
              f"e₁ ≥ 2 ⇒ marge abc = 2e₁(1 - 1/{c0}) - 1 ≥ {m_e1_2} (fermé sous EffectiveABC seul!).")

    # Check c0 = 1 (q0 = σ(q1^{2e1})) : LP exact + brute force search of witnesses!
    print("    c₀ = 1 (q₀ = σ(q₁^{2e₁}), donc E₁ = 2e₁ x = 1) :")
    # Proof via drop_q0 + b20 >= 1:
    # - b20 = 0 => σ(q2^2) = q1^{b21} (b21 >= 3) => fermé sous EffectiveABC seul (marge 1/3) & Nagell-Ljunggren!
    # - b20 = 1 => 2y >= 1 => y >= 1/2.
    #   * e1 >= 2 => x = 1/(2e1) <= 1/4, drop_q0: 1 - x + y <= 1 => y <= x => 1/2 <= 1/4 CONTRADICTION (marge 1/4)!
    #   * e1 = 1 => q0 = q1^2 + q1 + 1, x = 1/2. Since q2 > q1, q2^2+q2+1 > q0 => b21 >= 1 =>
    #     q2^2+q2+1 >= q1*q0 => 2y >= 3/2 => y >= 3/4. drop_q0: 1 - 1/2 + 3/4 = 5/4 > 1 CONTRADICTION (marge 1/4)!
    # Verify BOTH via exact LP!
    for label, e1_min, extra_A, extra_b in [
        ("e₁ ≥ 2, b₂₀ = 1", 2, [[F(0), F(-2), F(0)], [F(4), F(0), F(0)]], [F(-1), F(1)]),  # 2y >= 1, x <= 1/4
        ("e₁ = 1, b₂₀ = 1, b₂₁ ≥ 1", 1, [[F(1), F(-2), F(0)]], [F(-1)]),  # x + 1 <= 2y  <=> x - 2y <= -1
    ]:
        # vars: (x, y, E1) with E1 = 1
        box_A = [
            [F(-1), F(0), F(0)],
            [F(1), F(-1), F(0)],
            [F(0), F(1), F(0)],
        ]
        box_b = [F(0), F(0), F(1)]
        A_eq = [[F(0), F(0), F(1)]]
        b_eq = [F(1)]
        if e1_min == 1:
            A_eq.append([F(2), F(0), F(-1)])
            b_eq.append(F(0))
        A_ub = [[F(-1), F(1), F(1)]] + extra_A  # drop_q0: E1 - x + y <= 1
        b_ub = [F(1)] + extra_b
        rel = [True] * len(A_ub)
        t_m, pts = lp_feasibility_margin_exact(A_ub, b_ub, rel, box_A, box_b, A_eq, b_eq)
        assert t_m > 0, f"Expected contradiction for {label}, got {t_m}"
        print(f"      LP EXACT ({label}) : INFAISABLE (marge +{t_m})! Sommet: {fmt_pt(pts[0], ('x','y','E1'))}")

    # Numerical witness search for c0 = 1: q0 = σ(q1^{2e1}) prime, q2^2 | Φ7(q0), q2^2+q2+1 | q1^{2e1} q0^5
    print("    Recherche numérique de témoins (q₁, e₁, q₀ = σ(q₁^{2e₁}), q₂) :")
    q0_prime_cases = []
    # Scan (q1, e1) with q0 <= 10^10 (feasible to factor Φ7(q0) when q0 <= 10^6, or check small q2^2 | Φ7(q0))
    for q1 in sp.primerange(3, 200):
        for e1 in range(1, 8):
            q0 = sigma_pp(q1, 2 * e1)
            if q0 > 10 ** 6:
                break
            if sp.isprime(q0):
                q0_prime_cases.append((q1, e1, q0))
    sq_div_hits = []
    full_hits = []
    for q1, e1, q0 in q0_prime_cases:
        # Check ALL primes q2 with q1 < q2 < q0 and q2 ≡ 1 (mod 7) and q2^2 | Φ7(q0)
        # Note: if q2^2 | Φ7(q0), then q0^7 ≡ 1 (mod q2^2) and q0 ≢ 1 (mod q2)
        # Better: for q0 <= 10^4 factor Φ7(q0) directly; for q0 <= 10^6 check primes q2 < q0 with q2 ≡ 1 (mod 7)
        if q0 <= 3000:
            facs = sp.factorint(phi_prime(7, q0))
            cand_q2 = [(r, ex) for r, ex in facs.items() if q1 < r < q0 and r % 7 == 1 and ex >= 2]
        else:
            cand_q2 = []
            for r in sp.primerange(max(29, q1 + 1), q0):
                if r % 7 == 1 and q0 % r != 1:
                    if pow(q0, 7, r * r) == 1:
                        cand_q2.append((r, 2))
        for q2, ex in cand_q2:
            sq_div_hits.append((q1, e1, q0, q2, ex))
            s2 = q2 * q2 + q2 + 1
            if ((q1 ** (2 * e1)) * (q0 ** 5)) % s2 == 0:
                full_hits.append((q1, e1, q0, q2, ex))
    print(f"      Scanné {len(q0_prime_cases)} couples (q₁ < 200, e₁ ≤ 7) avec q₀ = σ(q₁^{{2e₁}}) premier ≤ 10⁶ :")
    print(f"      • Couples avec q₂² | Φ₇(q₀) (q₁ < q₂ < q₀) : {sq_div_hits}")
    print(f"      • Couples satisfaisant AUSSI q₂²+q₂+1 | q₁^{{2e₁}} q₀⁵ : {full_hits}")
    assert len(full_hits) == 0

    # (ii) e2 = 1, a2 = 1 AND e2 = 2, a2 in {1, 2, 3, 4} : LP EXACT Fraction
    print("\n  (ii) LP EXACT (Fraction) pour a₂ ≥ 1 (e₂ ∈ {1, 2}, c₂ = v_{q₂}(σ(q₁^{2e₁})) ≤ 2e₂ - a₂) :")
    print("  Variables : (x, y, E₁, α₁) avec γ = α₁ + a₂·y, b₁₀ = E₁ - c₂·y (entier ≥ 0), b₂₀ ∈ {0, ..., 2e₂-1}.")
    print("  Rappel : b₂₀ = 0 est DÉJÀ fermé par EffectiveABC seul ; b₁₀ = 0 ∧ c₂ ≥ 2 aussi (marge ≥ e₁ - 1)!")

    def solve_a2_ge1_lp(
        e2: int,
        a2: int,
        c2: int,
        b10: int,  # integer >= 0 (or -1 for free b10 >= 0)
        b20: int,  # integer >= 1 (since b20=0 is closed by EffectiveABC)
        model: str = "M2_Eq1_Eq2",
    ) -> Tuple[Fraction, List[Tuple[Fraction, ...]]]:
        # vars: (x, y, E1, a1)
        box_A = [
            [F(-1), F(0), F(0), F(0)],     # -x <= 0
            [F(1), F(-1), F(0), F(0)],     # x - y <= 0
            [F(0), F(1), F(0), F(0)],      # y <= 1
            [F(2), F(0), F(-1), F(0)],     # 2x - E1 <= 0
            [F(0), F(0), F(1), F(0)],      # E1 <= 10
            [F(0), F(0), F(0), F(-1)],     # -a1 <= 0
            [F(0), F(0), F(-1), F(1)],     # a1 - E1 <= 0
            [F(0), F(a2), F(0), F(1)],     # a1 + a2*y <= 6
        ]
        box_b = [F(0), F(0), F(1), F(0), F(10), F(0), F(0), F(6)]

        A_eq = []
        b_eq = []
        A_ub = []
        b_ub = []
        rel = []

        # drop_q0: E1 - x + (2*e2 - 1)*y <= 1
        A_ub.append([F(-1), F(2 * e2 - 1), F(1), F(0)])
        b_ub.append(F(1))
        rel.append(True)

        # abc on q0 (with gamma = a1 + a2*y)
        if model == "M1_T12.3":
            A_ub.append([F(-3), F(-3), F(0), F(0)])
            b_ub.append(F(-1))
            rel.append(True)
        else:
            # Eq1: a1 + a2*y <= 1 + x + y  <=>  -x + (a2 - 1)*y + a1 <= 1
            A_ub.append([F(-1), F(a2 - 1), F(0), F(1)])
            b_ub.append(F(1))
            rel.append(True)
            # Eq2: 2 <= (a1 + a2*y) + 2x + 2y  <=>  -2x - (2 + a2)*y - a1 <= -2
            A_ub.append([F(-2), F(-(2 + a2)), F(0), F(-1)])
            b_ub.append(F(-2))
            rel.append(True)

        # σ(q1^{2e1}) = q2^{c2} q0^{b10}  =>  E1 = c2*y + b10
        if b10 >= 0:
            # E1 - c2*y = b10 (enforced as relaxed <= and >= so margin reflects incompatibility!)
            A_ub.append([F(0), F(-c2), F(1), F(0)])
            b_ub.append(F(b10))
            rel.append(True)
            A_ub.append([F(0), F(c2), F(-1), F(0)])
            b_ub.append(F(-b10))
            rel.append(True)
            # Also b10 + b20 <= 6
            if b10 + b20 > 6:
                return F(1), [(F(0), F(0), F(0), F(0))]
        else:
            # Just E1 >= c2*y
            A_ub.append([F(0), F(c2), F(-1), F(0)])
            b_ub.append(F(0))
            rel.append(True)

        # σ(q2^{2e2}) = q1^{b21} q0^{b20} with b21 >= 0, a1 + b21*x <= E1
        # => 2*e2*y >= b20  AND  2*e2*y - b20 <= E1 - a1
        A_ub.append([F(0), F(-2 * e2), F(0), F(0)])
        b_ub.append(F(-b20))
        rel.append(True)
        A_ub.append([F(0), F(2 * e2), F(-1), F(1)])
        b_ub.append(F(b20))
        rel.append(True)

        return lp_feasibility_margin_exact(A_ub, b_ub, rel, box_A, box_b, A_eq, b_eq)

    for e2 in [1, 2]:
        print(f"\n  >>> Cas e₂ = {e2} (a₂ ∈ {{1..{2*e2}}}, b₂₀ ∈ {{1..{2*e2-1}}}) :")
        feasible_cases = []
        infeasible_count = 0
        for a2 in range(1, 2 * e2 + 1):
            for c2 in range(0, 2 * e2 - a2 + 1):
                for b20 in range(1, 2 * e2):
                    # b10 in {0, ..., 6 - b20}; skip (b10=0, c2=0) impossible since σ(q1^{2e1}) > 1
                    # skip (b10=0, c2>=2) already closed by EffectiveABC alone (abc margin >= e1 - 1)
                    for b10 in range(0, 7 - b20):
                        if b10 == 0 and c2 == 0:
                            continue
                        if b10 == 0 and c2 >= 2:
                            continue
                        t_m, pts = solve_a2_ge1_lp(e2, a2, c2, b10, b20, "M2_Eq1_Eq2")
                        if t_m <= 0:
                            feasible_cases.append((a2, c2, b10, b20, t_m, pts[0]))
                        else:
                            infeasible_count += 1
        print(f"    Sous-cas (a₂, c₂, b₁₀, b₂₀) testés : {infeasible_count} INFAISABLES, {len(feasible_cases)} FAISABLES :")
        for a2, c2, b10, b20, t_m, pt in feasible_cases:
            print(f"      FAISABLE : a₂={a2}, c₂={c2}, b₁₀={b10}, b₂₀={b20} | slack max {-t_m} | {fmt_pt(pt, names_a2_0)}")

    # Numerical check for e2 = 1, a2 = 1, c2 = 1, b10 = 0 (i.e. q2 = σ(q1^{2e1}), q2 | Φ7(q0))
    print("\n  (iii) Sondage numérique c₂ = 1, b₁₀ = 0 (q₂ = σ(q₁^{2e₁}), q₂ ≡ 1 mod 7, e₂ = 1, b₂₀ = 1) :")
    # Here q2 = σ(q1^{2e1}) and σ(q2^2) = q1^{b21} * q0!
    # Check congruence! q2 = 1 + q1 + ... + q1^{2e1} ≡ 1 (mod q1) => q2^2 + q2 + 1 ≡ 3 (mod q1)!!
    # So q1 | q2^2 + q2 + 1  <=>  q1 = 3!!
    # If b21 = 0 => q0 = q2^2 + q2 + 1 (exact!)
    # If q1 = 3 and b21 >= 1 => v3(q2^2+q2+1) = 1 (since q2 ≡ 1 mod 3 => q2 = 1 + 3k => q2^2+q2+1 ≡ 3 mod 9 iff 3k ≢ ... wait check!)
    congruence_hits = []
    for q1 in sp.primerange(3, 500):
        for e1 in range(1, 6):
            q2 = sigma_pp(q1, 2 * e1)
            if q2 > 10 ** 7:
                break
            if sp.isprime(q2) and q2 % 7 == 1:
                s2 = q2 * q2 + q2 + 1
                # Remove powers of q1 from s2
                v1 = 0
                rem = s2
                while rem % q1 == 0:
                    rem //= q1
                    v1 += 1
                if sp.isprime(rem):
                    q0 = rem
                    if pow(q0, 7, q2) == 1 and q0 % q2 != 1:
                        congruence_hits.append((q1, e1, q2, v1, q0))
    print(f"      Sondage q₁ < 500, e₁ ≤ 5, q₂ = σ(q₁^{{2e₁}}) premier ≤ 10⁷ (≡ 1 mod 7), q₀ = (q₂²+q₂+1)/q₁^{{b₂₁}} premier")
    print(f"      et q₂ | Φ₇(q₀) : {len(congruence_hits)} témoins trouvés : {congruence_hits[:5]}")


# =============================================================================
# FRONT 1 — TEST 1B : COUPLAGE P.v / V₀ ET PERCÉE JOINT RADICAL BOUND `Fin k`
# =============================================================================

def run_front1_test1B() -> None:
    print("\n" + "=" * 88)
    print("FRONT 1 — TEST 1B : COUPLAGE P.v (`1+p=2sv²`) & PERCÉE `JointRadicalBound` `{q₁,…,q_{k-1}, eq2}`")
    print("=" * 88)

    # -------------------------------------------------------------------------
    # 1B.1 : Test honnête du LP avec z = log(V₀)/log(q₀) et v_s = log(P.s)/log(q₀)
    # -------------------------------------------------------------------------
    print("\n--- [1B.1] Test LP exact incluant z = log(V₀)/log(q₀) et v_s = log(P.s)/log(q₀) ---")
    print("  1) Équation 1 + P.p = 2·P.s·P.v² sous EffectiveABC :")
    print("     c = 2·P.s·P.v² = P.p + 1 (taille 6 - γ), rad(a·b·c) = P.p · rad(2·P.s·P.v) ≥ P.p (taille ≥ 6 - γ).")
    print("     ⇒ Inégalité abc : 6 - γ ≤ (6 - γ) + log(rad(2·P.s·P.v))/log(q₀) est AUTOMATIQUEMENT SATISFAITE")
    print("       (marge ≤ 0 pour TOUT paramètre, car P.p est premier de taille c - 1)!")

    # Verify in exact Fraction LP on (x, y, E1, a1, z, v_s) for e2=1, a2=0, b20=1, e1=1
    # Constraints:
    #   0 <= x <= y <= 1, E1 = 2x, 0 <= a1 <= E1
    #   drop_q0: x + y <= 1
    #   Eq1: a1 <= 1 + x + y
    #   Eq2 with V0: 4 <= a1 + x + y + z
    #   V0 bound from d <= q1^{2e1} q2^2 q0^6: 2z + v_s <= 6 - a1  (since P.s*P.v^2 = q1^{2e1-d1}*...*V0^2)
    #   b20=1: 2y >= 1, 2y - 1 <= E1 - a1
    #   0 <= z, 0 <= v_s <= 6
    # Maximize z - (3 - a1/2) and test feasibility!
    # vars: (x, y, a1, z, v_s)  [E1 = 2x substituted]
    box_A = [
        [F(-1), F(0), F(0), F(0), F(0)],    # x >= 0
        [F(1), F(-1), F(0), F(0), F(0)],    # x <= y
        [F(0), F(1), F(0), F(0), F(0)],     # y <= 1
        [F(0), F(0), F(-1), F(0), F(0)],    # a1 >= 0
        [F(-2), F(0), F(1), F(0), F(0)],    # a1 <= 2x
        [F(0), F(0), F(0), F(-1), F(0)],    # z >= 0
        [F(0), F(0), F(0), F(0), F(-1)],    # v_s >= 0
        [F(0), F(0), F(0), F(1), F(0)],     # z <= 6
        [F(0), F(0), F(0), F(0), F(1)],     # v_s <= 6
    ]
    box_b = [F(0), F(0), F(1), F(0), F(0), F(0), F(0), F(6), F(6)]
    A_ub = [
        [F(1), F(1), F(0), F(0), F(0)],     # drop_q0: x + y <= 1
        [F(-1), F(-1), F(1), F(0), F(0)],   # Eq1: a1 - x - y <= 1
        [F(-1), F(-1), F(-1), F(-1), F(0)], # Eq2(V0): 4 <= a1 + x + y + z
        [F(0), F(0), F(1), F(2), F(1)],     # 2z + v_s + a1 <= 6
        [F(0), F(-2), F(0), F(0), F(0)],    # 2y >= 1
        [F(-2), F(2), F(1), F(0), F(0)],    # 2y - 1 <= 2x - a1
    ]
    b_ub = [F(1), F(1), F(-4), F(6), F(-1), F(1)]
    rel = [True] * len(A_ub)
    t_v0, pts_v0 = lp_feasibility_margin_exact(A_ub, b_ub, rel, box_A, box_b)
    assert t_v0 <= 0
    # Check that at optimal vertex, z = 3 - a1/2 and v_s = 0!
    pt = pts_v0[0]
    x_v, y_v, a1_v, z_v, vs_v = pt
    print(f"  2) LP exact avec (x, y, α₁, z, v_s) pour e₂=1, a₂=0, e₁=1, b₂₀=1 :")
    print(f"     FAISABLE (slack max {-t_v0}) ! Sommet : {fmt_pt(pt, ('x','y','a1','z','v_s'))}")
    print(f"     Vérification : 2z + v_s + α₁ = {2*z_v + vs_v + a1_v} ≤ 6 (v_s libre jusqu'à 0, z sature 3 - α₁/2).")
    print("  [VERDICT HONNÊTE 1B.1] NON : `1 + P.p = 2 P.s P.v²` et `z` séparément N'AMÉLIORENT PAS le LP")
    print("  (dès que d_i = 2e_i, P.s = 1, P.v = V₀ libre de saturer rad(V₀) = V₀ et z = 3 - γ/2,")
    print("   ce qui redonne EXACTEMENT l'inégalité Eq2 : 2 ≤ γ + 2x + 2y).")

    # -------------------------------------------------------------------------
    # 1B.2 : PERCÉE MAJEURE — JointRadicalBound `Fin k` sur {q₁,...,q_{k-1}, eq2} + Eq1 !
    # -------------------------------------------------------------------------
    print("\n--- [1B.2] PERCÉE : `JointRadicalBound` `Fin k` sur {q₁, …, q_{k-1}, eq2} + `Eq1` ---")
    print("  Système Fin k (SANS P.p dans le radical joint !) :")
    print("    • i = 1..k-1 : 1 + (q_i - 1)·σ(q_i^{2e_i}) = q_i^{2e_i + 1}")
    print("    • i = k (eq2): a_k + b_k = c_k  où  G·a_k = g(q₀ - 1) - 1, G·b_k = q₀^{2e₀ + 1},")
    print("                   G·c_k = 2·g·(q₀ - 1)·P.s·P.v²,  G = gcd(g(q₀-1)-1, q₀^{2e₀+1}).")
    print("  Radical joint : rad(∏_{i=1}^k a_i b_i c_i) ≤ a_k · (q₀-1) · (∏_{i<k} (q_i-1)) · (q₀·R') · P.v")
    print("  Multiplié par G puis ÉLEVÉ AU CARRÉ avec (G·a_k)² < g²(q₀-1)² et g(q₀-1)P.v² < q₀^{2e₀+1} :")
    print("    (∏_{i<k} q_i^{2e_i+1})^{2(1-η)} · q₀^{2(2e₀+1)(1-η)} < C² · g · (R')⁴ · q₀^{2e₀ + 6}")
    print("  Combiné avec Eq1 (`eq1_elim_g_t12`, déjà prouvé dans LockCOmegaGeThreeTight.lean) :")
    print("    g ≤ g^{1+ε} < K(ε) · (R')^{1+ε} · q₀^{1 + (2e₀ + 2)ε}")
    print("  ⇒ (∏_{i<k} q_i^{2e_i+1})^{2(1-η)} · q₀^{2(2e₀+1)(1-η)} < C²·K(ε) · (R')^{5+ε} · q₀^{2e₀ + 7 + (2e₀+2)ε}")

    # Exact SymPy verification of exponents
    e0_s, ei_s, eta_s, eps_s = sp.symbols("e0 ei eta eps", positive=True)
    exp_q0_sym = sp.expand(2 * (2 * e0_s + 1) * (1 - eta_s) - (2 * e0_s + 7 + (2 * e0_s + 2) * eps_s))
    exp_qi_sym = sp.expand(2 * (2 * ei_s + 1) * (1 - eta_s) - (5 + eps_s))
    assert exp_q0_sym == sp.expand((2 * e0_s - 5) - (4 * e0_s + 2) * eta_s - (2 * e0_s + 2) * eps_s)
    assert exp_qi_sym == sp.expand((4 * ei_s - 3) - (4 * ei_s + 2) * eta_s - eps_s)

    # Check uniform lower bounds for ALL e0 >= 3 and ALL ei >= 1:
    # 4*e0 + 2 <= 14*(2*e0 - 5) <=> 72 <= 24*e0 <=> e0 >= 3 (exact at e0=3)
    # 2*e0 + 2 <= 8*(2*e0 - 5)  <=> 42 <= 14*e0 <=> e0 >= 3 (exact at e0=3)
    # 4*ei + 2 <= 6*(4*ei - 3)  <=> 20 <= 20*ei <=> ei >= 1 (exact at ei=1)
    # 1 <= 1*(4*ei - 3)         <=> 4 <= 4*ei   <=> ei >= 1 (exact at ei=1)
    assert sp.simplify(14 * (2 * e0_s - 5) - (4 * e0_s + 2)) == 24 * (e0_s - 3)
    assert sp.simplify(8 * (2 * e0_s - 5) - (2 * e0_s + 2)) == 14 * (e0_s - 3)
    assert sp.simplify(6 * (4 * ei_s - 3) - (4 * ei_s + 2)) == 20 * (ei_s - 1)
    assert sp.simplify((4 * ei_s - 3) - 1) == 4 * (ei_s - 1)
    # Also bound 2*e0 + 1 <= 7*(2*e0 - 5) for e0 >= 3:
    assert sp.simplify(7 * (2 * e0_s - 5) - (2 * e0_s + 1)) == 12 * (e0_s - 3)
    # Also bound 2*ei + 1 <= 3*(4*ei - 3) for ei >= 1:
    assert sp.simplify(3 * (4 * ei_s - 3) - (2 * ei_s + 1)) == 10 * (ei_s - 1)

    print("\n  [SYMPY OK] Identités uniformes EXACTES pour TOUT k ≥ 2, TOUT e₀ ≥ 3, TOUT e_i ≥ 1, TOUT g ≥ 1 :")
    print(f"    • Exposant net de q₀  : {exp_q0_sym}")
    print("      ≥ (2e₀ - 5) · (1 - 14η - 8ε)  [avec égalité exacte à e₀ = 3 !]")
    print(f"    • Exposant net de q_i : {exp_qi_sym}")
    print("      ≥ (4e_i - 3) · (1 - 6η - ε)   [avec égalité exacte à e_i = 1 !]")
    print("    • Pour TOUT e₀ ≥ 3 : 2e₀ - 5 ≥ (2e₀ + 1)/7 ≥ 1 ; pour TOUT e_i ≥ 1 : 4e_i - 3 ≥ (2e_i + 1)/3 ≥ 1 !")

    # Exact Fraction table for η = ε = 1/N (where M = max(C, K(1/N), 1) so C^2 * K <= M^3)
    print("\n  Table exacte (Fraction) à η = ε = 1/N, M := max(C(k, 1/N), K(1/N), 1) (RHS ≤ M³) :")
    N_min_sym = next(N for N in range(2, 100) if 1 - F(14, N) - F(8, N) > 0 and 1 - F(6, N) - F(1, N) > 0)
    assert N_min_sym == 23
    print(f"    N_min exact (η = ε = 1/N) = {N_min_sym} (car 14 + 8 = 22) !")
    for N in [23, 24, 32, 44, 48, 64, 96]:
        eta = F(1, N)
        eps = F(1, N)
        alpha_q0 = 1 - 14 * eta - 8 * eps
        alpha_qi = 1 - 6 * eta - eps
        alpha_min = min(alpha_q0, alpha_qi)
        assert alpha_min == alpha_q0 > 0
        # Since ALL primes in d.pf have exponent >= alpha_q0:
        # rad(d)^{alpha_q0} <= q0^{alpha_q0} * prod_{i<k} q_i^{alpha_qi} < M^3
        # => rad(d) < M^{3 / alpha_q0} !
        exp_rad = F(3, 1) / alpha_q0
        # Also (q0^{2e0+1})^{alpha_q0 / 7} < M^3 => q0^{2e0+1} < M^{21 / alpha_q0}
        exp_q0_pow = F(21, 1) / alpha_q0
        # And tighter: prod_{i=1}^k q_i^{(2e_i+1)/7} < M^{3 / alpha_q0}
        print(f"    N={N:2d} : α_q0={str(alpha_q0):6s}, α_qi={str(alpha_qi):6s} | "
              f"rad(d) < M^{ceil_frac(exp_rad):2d} (exact {exp_rad}) | "
              f"q₀^{{2e₀+1}} < M^{ceil_frac(exp_q0_pow):3d} (exact {exp_q0_pow})")

    # Check exact cleanest choice N = 44 (alpha_q0 = 1/2 => rad(d) < M^6, q0^{2e0+1} < M^{42}!)
    assert 1 - F(22, 44) == F(1, 2)
    assert F(3, 1) / F(1, 2) == F(6, 1)
    assert F(21, 1) / F(1, 2) == F(42, 1)

    # Also check pure JointRadicalBoundStmt (WITHOUT separate EffectiveABC!)
    # Recall Sprint 20: JRB(k=1, η₁) => EffectiveABC(ε) with η₁ = ε / (1 + ε) => 1/(1 - η₁) = 1 + ε!
    # At ε = 1/44 => η₁ = (1/44)/(45/44) = 1/45! And C(1, 1/45) gives K(1/44) = C(1, 1/45)^{45/44} <= max(C1, 1)^2!
    eps44 = F(1, 44)
    eta1_44 = eps44 / (1 + eps44)
    assert eta1_44 == F(1, 45)
    assert F(1, 1) / (1 - eta1_44) == 1 + eps44
    print("\n  [PURE JRB SANS EffectiveABC SÉPARÉ] Via JRB(k=1, η₁=1/45) ⇒ EffectiveABC(ε=1/44) :")
    print(f"    • η = 1/44 (Fin k) et η₁ = {eta1_44} (Fin 1) ⇒ α_q0 = 1/2, α_qi = 37/44 > 1/2 :")
    print("    • rad(d) < M^6  (avec M = max(C_k, K_{1/44}, 1)), ou rad(d) < M_J^8 (avec M_J = max(C_k, C_1, 1)) !")
    print("    • q₀^{2e₀+1} < M^{42} (indépendant de e₀, de g, de q₀ = q_max ou non, et pour TOUT k ≥ 2) !")

    # Numerical sanity check of EVERY algebraic step of 1B.2 on synthetic parameters!
    # Build synthetic (q1, q2, q0, e1, e2, e0, g, p_cand, s, v) satisfying:
    #   σ(q0^{2e0}) = g * p_cand,  1 + p_cand = 2 * s * v^2  (even without full odd-perfectness!)
    # Check exact identities: A + B = C, rad_bound, (G*a_k)^2*(q0-1)^2*q0^2*v^2 < g*q0^{2e0+6}, etc.
    synth_checked = 0
    for q0 in [3, 5, 7, 11, 13, 17, 19, 29, 31]:
        for e0 in [3, 4]:
            sig0 = sigma_pp(q0, 2 * e0)
            facs = sp.factorint(sig0)
            # Pick largest prime factor as p_cand, cofactor as g
            p_cand = max(facs.keys())
            g_cand = sig0 // p_cand
            if 3 * g_cand >= q0 ** (2 * e0):
                continue
            # Write p_cand + 1 = 2 * s_cand * v_cand^2 (take v_cand = largest square part of (p_cand+1)//2)
            half = (p_cand + 1) // 2
            hf = sp.factorint(half)
            v_cand = 1
            s_cand = 1
            for pr, ex in hf.items():
                v_cand *= pr ** (ex // 2)
                s_cand *= pr ** (ex % 2)
            assert p_cand + 1 == 2 * s_cand * (v_cand ** 2)
            A = g_cand * (q0 - 1) - 1
            B = q0 ** (2 * e0 + 1)
            C_val = 2 * g_cand * (q0 - 1) * s_cand * (v_cand ** 2)
            assert A >= 1 and A + B == C_val
            G = gcd(A, B)
            ak, bk, ck = A // G, B // G, C_val // G
            assert ak + bk == ck and gcd(ak, bk) == 1
            assert F(ak, ck) == F(A, C_val)
            assert ck % 2 == 0  # c_k is ALWAYS even while q_i^{2e_i+1} is odd => distinct ratios!
            assert g_cand * (q0 - 1) * (v_cand ** 2) < B
            assert (G * ak) ** 2 * ((q0 - 1) ** 2) * (q0 ** 2) * (v_cand ** 2) < g_cand * (q0 ** (2 * e0 + 6))
            # Check radical bound on eq2 alone: rad(ak*bk*ck) | ak * (q0-1) * q0 * rad(g*s) * v_cand
            R_eq2 = ak * (q0 - 1) * q0 * rad_int(g_cand * s_cand) * v_cand
            assert R_eq2 % rad_int(ak * bk * ck) == 0
            synth_checked += 1
    print(f"  [SANITY 1B.2 OK] {synth_checked} instances synthétiques exactes (q₀ ∈ [3..31], e₀ ∈ {{3,4}}) :")
    print("    A + B = C, gcd(a_k, b_k) = 1, a_k/c_k = A/C (c_k PAIR ≠ c_i IMPAIR),")
    print("    rad(a_k b_k c_k) | a_k(q₀-1)q₀·rad(g·s)·v, et (Ga_k)²(q₀-1)²q₀²v² < g·q₀^{2e₀+6} : 100% VÉRIFIÉ !")

    # Check what 1B.2 gives at e0 = 2 (bonus diagnostic)
    exp_q0_e2 = exp_q0_sym.subs({e0_s: 2, eta_s: 0, eps_s: 0})
    assert exp_q0_e2 == -1
    print(f"  [BONUS e₀ = 2] À e₀ = 2 : exposant net de q₀ = {exp_q0_e2}, donc ∏_{{i<k}} q_i^{{4e_i - 3}} ≲ q₀")
    print("    (strictement plus fort que drop_q0 dès qu'un e_i ≥ 2, e.g. e_i=2 ⇒ q_i⁵ ≲ q₀ au lieu de q_i³ ≲ q₀ !).")


# =============================================================================
# FRONT 2 — AXE 3 : KANOLD `e_q = 5`, `e_q = 6`, `e_q % 5 = 2` (ET `e_q = 12`)
# =============================================================================

_FACTOR_CACHE: Dict[Tuple[int, int], Dict[int, int]] = {}


def factor_phi(p: int, q: int) -> Dict[int, int]:
    key = (p, q)
    if key not in _FACTOR_CACHE:
        _FACTOR_CACHE[key] = sp.factorint(phi_prime(p, q))
    return _FACTOR_CACHE[key]


def abundancy_lower_bound(
    m_primes: Sequence[int],
    p_euler: Optional[int],
    e_min: int,
) -> Fraction:
    """
    Exact rational lower bound on I(n) = σ(n)/n given:
      - distinct odd primes m_primes ⊆ P.m.primeFactors, each with v_q(m) >= e_min
      - optional Euler prime p_euler (∉ m_primes) with σ(p^α)/p^α >= (p + 1)/p.
    Contradiction if this lower bound >= 2 (since σ(n)/n = 2 and n has >0 other primes or even >=2 strict).
    Note: equality = 2 is impossible unless m_primes ∪ {p_euler} are ALL prime factors of n and α=1, e_q=e_min;
    strict > 2 is ALWAYS an immediate contradiction!
    """
    val = Fraction(1, 1)
    for q in m_primes:
        val *= Fraction(sigma_pp(q, 2 * e_min), q ** (2 * e_min))
    if p_euler is not None:
        val *= Fraction(p_euler + 1, p_euler)
    return val


def odd_prime_factors(n: int) -> List[int]:
    return sorted(p for p in sp.factorint(n).keys() if p > 2)


def explore_cyclotomic_tree(
    phi_deg: int,
    init_m: Tuple[int, ...],
    init_p: Optional[int],
    e_min: int,
    e_exact: Optional[int] = None,
    max_depth: int = 8,
    max_q_expand: int = 200000,
    max_nodes: int = 2000,
) -> dict:
    """
    Search for a MINIMAL FINITE refutation tree using ONLY:
      - ¬(105 | n), i.e., {3, 5, 7} ⊆ primes(n)
      - Exact abundancy lower bound > 2 (in Fraction)
      - Valuation overflow (if e_exact is given: v_q(n) = 2*e_exact for q ∈ P.m)
      - P.p ≡ 1 (mod 4) uniqueness
      - Odd prime factors of (P.p + 1) // 2 lie in P.m
      - Prime factors of Φ_{phi_deg}(q) divide n for q ∈ P.m
    Returns a dict describing the refutation tree (if found) or deepest open branches.
    """
    stats = {"nodes": 0, "max_prime_used": 0}

    def check_contradiction(
        m_set: frozenset[int],
        p_val: Optional[int],
        div_n: frozenset[int],
        val_counts: Dict[int, int],
    ) -> Optional[str]:
        all_p = div_n | m_set | ({p_val} if p_val is not None else set())
        if {3, 5, 7}.issubset(all_p):
            return "105 | n"
        # Check exact abundancy lower bound > 2
        # Even if p_val is None, all primes in all_p \ m_set that are ≡ 3 (mod 4) are in m_set already;
        # among primes in div_n \ m_set (all ≡ 1 mod 4), at most ONE can be P.p!
        ab = abundancy_lower_bound(sorted(m_set), p_val, e_min)
        if ab > 2:
            return f"I(n) >= {ab} > 2 (m={sorted(m_set)}, p={p_val})"
        # If p_val is None and there are >= 2 distinct primes in div_n \ m_set, check worst-case abundancy
        # (whichever one is P.p, all others are in P.m!)
        cand_p = sorted(div_n - m_set)
        if p_val is None and len(cand_p) >= 1:
            # Worst case: either one of cand_p is P.p (others in m), or none of cand_p is P.p (all in m)
            worst_ab = abundancy_lower_bound(sorted(m_set | set(cand_p)), None, e_min)
            for cp in cand_p:
                ab_cp = abundancy_lower_bound(sorted((m_set | set(cand_p)) - {cp}), cp, e_min)
                if ab_cp < worst_ab:
                    worst_ab = ab_cp
            if worst_ab > 2:
                return f"I(n) >= {worst_ab} > 2 (pour tout choix P.p parmi {cand_p})"
        if e_exact is not None:
            for q, cnt in val_counts.items():
                if q in m_set and cnt > 2 * e_exact:
                    return f"v_{q}(σ(m²)) >= {cnt} > {2*e_exact} = v_{q}(n)"
        return None

    def close_forced(
        m_set: frozenset[int],
        p_val: Optional[int],
        div_n: frozenset[int],
        expanded: frozenset[int],
    ) -> Tuple[frozenset[int], frozenset[int]]:
        """Move all primes in div_n that cannot be P.p into m_set, and add odd prime factors of (p_val+1)/2."""
        m = set(m_set)
        d = set(div_n) | m
        if p_val is not None:
            d.add(p_val)
            for s in odd_prime_factors((p_val + 1) // 2):
                m.add(s)
                d.add(s)
        for r in list(d):
            if r % 4 == 3:
                m.add(r)
            elif p_val is not None and r != p_val:
                m.add(r)
        return frozenset(m), frozenset(d)

    def dfs(
        m_set: frozenset[int],
        p_val: Optional[int],
        div_n: frozenset[int],
        expanded: frozenset[int],
        val_counts: Dict[int, int],
        depth: int,
    ) -> Optional[dict]:
        stats["nodes"] += 1
        if stats["nodes"] > max_nodes:
            return None
        m_set, div_n = close_forced(m_set, p_val, div_n, expanded)
        contra = check_contradiction(m_set, p_val, div_n, val_counts)
        if contra is not None:
            return {"closed": True, "reason": contra, "m": sorted(m_set), "p": p_val}
        if depth >= max_depth:
            return None

        # Strategy 1: Expand unexpanded primes q in m_set (prefer smallest q first!)
        unexp = sorted(q for q in m_set if q not in expanded and q <= max_q_expand)
        # Try expanding ONE smallest prime q (deterministic step, NO branching!)
        if unexp:
            # Prefer primes q whose Φ_{phi_deg}(q) has small factors or known primes
            q = unexp[0]
            facs = factor_phi(phi_deg, q)
            max_f = max(facs.keys())
            new_div = set(div_n) | set(facs.keys())
            new_vc = dict(val_counts)
            for r, ex in facs.items():
                new_vc[r] = new_vc.get(r, 0) + ex
            sub = dfs(m_set, p_val, frozenset(new_div), expanded | {q}, new_vc, depth + 1)
            if sub is not None and sub["closed"]:
                stats["max_prime_used"] = max(stats["max_prime_used"], max_f)
                return {
                    "closed": True,
                    "step": f"expand Φ_{phi_deg}({q}) = {facs}",
                    "max_factor": max_f,
                    "child": sub,
                }
            # If smallest q didn't close within depth, also try next smallest unexpanded q (up to 3)
            for q_alt in unexp[1:3]:
                facs_a = factor_phi(phi_deg, q_alt)
                max_fa = max(facs_a.keys())
                new_div_a = set(div_n) | set(facs_a.keys())
                new_vc_a = dict(val_counts)
                for r, ex in facs_a.items():
                    new_vc_a[r] = new_vc_a.get(r, 0) + ex
                sub_a = dfs(m_set, p_val, frozenset(new_div_a), expanded | {q_alt}, new_vc_a, depth + 1)
                if sub_a is not None and sub_a["closed"]:
                    stats["max_prime_used"] = max(stats["max_prime_used"], max_fa)
                    return {
                        "closed": True,
                        "step": f"expand Φ_{phi_deg}({q_alt}) = {facs_a}",
                        "max_factor": max_fa,
                        "child": sub_a,
                    }

        # Strategy 2: If p_val is None and there are primes r in div_n \ m_set (all ≡ 1 mod 4),
        # split on smallest such r: either P.p = r OR r ∈ P.m!
        if p_val is None:
            cands = sorted(r for r in (div_n - m_set) if r <= max_q_expand)
            for r in cands[:2]:
                # Branch A: P.p = r
                sub_p = dfs(m_set, r, div_n, expanded, val_counts, depth + 1)
                if sub_p is not None and sub_p["closed"]:
                    # Branch B: r ∈ P.m
                    sub_m = dfs(m_set | {r}, None, div_n, expanded, val_counts, depth + 1)
                    if sub_m is not None and sub_m["closed"]:
                        stats["max_prime_used"] = max(stats["max_prime_used"], r)
                        return {
                            "closed": True,
                            "step": f"split r = {r} (P.p = {r} vs {r} ∈ P.m)",
                            "branch_p": sub_p,
                            "branch_m": sub_m,
                        }
        return None

    res = dfs(frozenset(init_m), init_p, frozenset(init_m), frozenset(), {}, 0)
    return {"result": res, "stats": stats}


def print_tree(node: dict, indent: int = 2) -> Tuple[int, int]:
    """Pretty-print refutation tree and return (leaf_count, max_prime_in_tree)."""
    pad = " " * indent
    if "reason" in node:
        print(f"{pad}✗ FEUILLE : {node['reason']}")
        return 1, 0
    step = node["step"]
    if "child" in node:
        print(f"{pad}• {step}")
        leaves, mp = print_tree(node["child"], indent + 2)
        return leaves, max(mp, node.get("max_factor", 0))
    else:
        print(f"{pad}◆ {step}")
        print(f"{pad}  ├─ [Cas P.p] :")
        l1, m1 = print_tree(node["branch_p"], indent + 6)
        print(f"{pad}  └─ [Cas ∈ P.m] :")
        l2, m2 = print_tree(node["branch_m"], indent + 6)
        return l1 + l2, max(m1, m2)


def run_front2() -> None:
    print("\n" + "=" * 88)
    print("FRONT 2 — AXE 3 : KANOLD `e_q = 5` (Φ₁₁), `e_q = 6` (Φ₁₃), `e_q % 5 = 2` (Φ₅) & `e_q = 12`")
    print("=" * 88)

    # -------------------------------------------------------------------------
    # TEST 2A : e_q = 5 (2e_q + 1 = 11, Φ₁₁)
    # -------------------------------------------------------------------------
    print("\n--- [TEST 2A] Kanold e_q = 5 (M¹⁰) : 11 ∈ P.m, Φ₁₁(q) | n ---")
    phi11_11 = phi_prime(11, 11)
    fac_11_11 = factor_phi(11, 11)
    print(f"  Φ₁₁(11) = {phi11_11} = {fac_11_11}")
    for r in sorted(fac_11_11.keys()):
        mod4 = r % 4
        extra = f", (r+1)/2 = {(r+1)//2} = {sp.factorint((r+1)//2)}" if mod4 == 1 else " (FORCED ∈ P.m!)"
        print(f"    r = {r} ({r.bit_length()} bits, r ≡ {mod4} mod 4){extra}")

    # Inspect Φ₁₁(q) for small primes that appear
    small_11_cands = [3, 5, 7, 11, 13, 19, 23, 37, 43, 67, 89, 15797]
    print("  Factorisations utiles Φ₁₁(q) :")
    for q in [3, 5, 7, 13, 19, 23, 37, 43, 67, 89]:
        fq = factor_phi(11, q)
        print(f"    Φ₁₁({q:2d}) = {fq}")

    # Expand prime factors of Φ₁₁(11) and (r+1)/2!
    for r in sorted(fac_11_11.keys()):
        if r <= 50000:
            print(f"    Φ₁₁({r}) = {factor_phi(11, r)}")

    # Run automated minimal tree search for e_q = 5
    print("\n  Recherche d'arbre de réfutation FINI et MINIMAL pour e_q = 5 :")
    t2a = explore_cyclotomic_tree(
        phi_deg=11, init_m=(11,), init_p=None, e_min=5, e_exact=5,
        max_depth=10, max_q_expand=50000, max_nodes=1000,
    )
    if t2a["result"] is not None:
        leaves, mp = print_tree(t2a["result"])
        print(f"  [2A SUCCÈS] Arbre FINI trouvé : {leaves} feuilles, plus grand premier = {mp} ({mp.bit_length()} bits, {len(str(mp))} chiffres) !")
    else:
        print(f"  [2A] Aucun arbre fermé trouvé dans depth≤10, q≤50000 (noeuds={t2a['stats']['nodes']}). Diagnostic manuel :")
        # Print factors of (r+1)/2 for r in Φ₁₁(11) and their Φ₁₁!
        for r in sorted(fac_11_11.keys()):
            if r % 4 == 1:
                hp = odd_prime_factors((r + 1) // 2)
                print(f"    Si P.p = {r} : impairs((r+1)/2) = {hp} ∈ P.m !")
                for s in hp:
                    if s <= 1000:
                        print(f"      Φ₁₁({s}) = {factor_phi(11, s)}")

    # -------------------------------------------------------------------------
    # TEST 2B : e_q = 6 (2e_q + 1 = 13, Φ₁₃)
    # -------------------------------------------------------------------------
    print("\n--- [TEST 2B] Kanold e_q = 6 (M¹²) : 13 | n ⇒ (13 ∈ P.m) OU (P.p = 13 ⇒ 7 ∈ P.m) ---")
    fac_13_13 = factor_phi(13, 13)
    fac_13_7 = factor_phi(13, 7)
    print(f"  Φ₁₃(13) = {phi_prime(13, 13)} = {fac_13_13}")
    for r in sorted(fac_13_13.keys()):
        mod4 = r % 4
        extra = f", (r+1)/2 = {(r+1)//2} = {sp.factorint((r+1)//2)}" if mod4 == 1 else " (FORCED ∈ P.m!)"
        print(f"    r = {r} ({r.bit_length()} bits, r ≡ {mod4} mod 4){extra}")
    print(f"  Φ₁₃(7)  = {phi_prime(13, 7)} = {fac_13_7}")
    for r in sorted(fac_13_7.keys()):
        mod4 = r % 4
        extra = f", (r+1)/2 = {(r+1)//2} = {sp.factorint((r+1)//2)}" if mod4 == 1 else " (FORCED ∈ P.m!)"
        print(f"    r = {r} ({r.bit_length()} bits, r ≡ {mod4} mod 4){extra}")

    print("  Factorisations utiles Φ₁₃(q) :")
    for q in [3, 5, 11, 17, 19, 23, 29, 31, 53]:
        print(f"    Φ₁₃({q:2d}) = {factor_phi(13, q)}")

    print("\n  Recherche d'arbres de réfutation FINIS pour e_q = 6 :")
    print("  >> Branche 1 : 13 ∈ P.m")
    t2b_1 = explore_cyclotomic_tree(
        phi_deg=13, init_m=(13,), init_p=None, e_min=6, e_exact=6,
        max_depth=10, max_q_expand=50000, max_nodes=1000,
    )
    if t2b_1["result"] is not None:
        l1, mp1 = print_tree(t2b_1["result"])
        print(f"  [2B-B1 SUCCÈS] {l1} feuilles, max prime = {mp1} ({mp1.bit_length()} bits, {len(str(mp1))} chiffres) !")
    else:
        print(f"  [2B-B1] Non fermé dans depth≤10, q≤50000 (noeuds={t2b_1['stats']['nodes']}).")

    print("  >> Branche 2 : P.p = 13 ⇒ 7 ∈ P.m")
    t2b_2 = explore_cyclotomic_tree(
        phi_deg=13, init_m=(7,), init_p=13, e_min=6, e_exact=6,
        max_depth=10, max_q_expand=50000, max_nodes=1000,
    )
    if t2b_2["result"] is not None:
        l2, mp2 = print_tree(t2b_2["result"])
        print(f"  [2B-B2 SUCCÈS] {l2} feuilles, max prime = {mp2} ({mp2.bit_length()} bits, {len(str(mp2))} chiffres) !")
    else:
        print(f"  [2B-B2] Non fermé dans depth≤10, q≤50000 (noeuds={t2b_2['stats']['nodes']}).")

    # -------------------------------------------------------------------------
    # TEST 2C : e_q % 5 = 2 (Kanold quintique, Φ₅) et e_q = 12 (Φ₅ · Φ₂₅)
    # -------------------------------------------------------------------------
    print("\n--- [TEST 2C] Kanold quintique `e_q % 5 = 2` (5 | n, Φ₅(q) | n ∀ q ∈ P.m) ---")
    for q in [3, 5, 11, 71, 3221]:
        fq = factor_phi(5, q)
        print(f"  Φ₅({q:4d}) = {phi_prime(5, q)} = {fq}")
        for r in sorted(fq.keys()):
            mod4 = r % 4
            extra = f" [(r+1)/2 = {sp.factorint((r+1)//2)}]" if mod4 == 1 else " [≡3 mod 4 ⇒ ∈ P.m]"
            print(f"      r = {r} ({r.bit_length()} bits){extra}")

    # Check exact abundancy bound for P.p = 5, {3, 11} ⊆ P.m (e_q >= 2):
    ab_p5 = abundancy_lower_bound([3, 11], 5, 2)
    ab_p5_71 = abundancy_lower_bound([3, 11, 71], 5, 2)
    ab_p5_73 = abundancy_lower_bound([3, 11, 73], 5, 2)
    print(f"\n  Abondance exacte (Branche P.p = 5, 3, 11 ∈ P.m, e_q ≥ 2) :")
    print(f"    • I(5 · 3⁴ · 11⁴)       = {ab_p5}  (2 - I = {2 - ab_p5})")
    print(f"    • I(5 · 3⁴ · 11⁴ · 71⁴) = {ab_p5_71}  ({'> 2 CONTRADICTION!' if ab_p5_71 > 2 else '< 2'})")
    print(f"    • I(5 · 3⁴ · 11⁴ · 73⁴) = {ab_p5_73}  ({'> 2 CONTRADICTION!' if ab_p5_73 > 2 else '< 2'})")
    assert ab_p5_71 > 2 and ab_p5_73 < 2
    print("    ⇒ Dans la branche P.p = 5, TOUT facteur premier q ≤ 71 dans P.m ferme IMMÉDIATEMENT par abondance > 2 !")

    print("\n  Recherche d'arbres de réfutation FINIS pour `∀ q ∈ P.m, v_q(m) % 5 = 2` (Φ₅ seul) :")
    print("  >> Branche 1 : 5 ∈ P.m")
    t2c_1 = explore_cyclotomic_tree(
        phi_deg=5, init_m=(5,), init_p=None, e_min=2, e_exact=None,
        max_depth=12, max_q_expand=500000, max_nodes=2000,
    )
    if t2c_1["result"] is not None:
        l1, mp1 = print_tree(t2c_1["result"])
        print(f"  [2C-B1 SUCCÈS (Φ₅ seul!)] {l1} feuilles, max prime = {mp1} ({mp1.bit_length()} bits, {len(str(mp1))} chiffres) !")
    else:
        print(f"  [2C-B1] Non fermé avec Φ₅ seul dans depth≤12, q≤500000 (noeuds={t2c_1['stats']['nodes']}).")
        # Print manual expansion of 5 -> 11, 71 -> ...
        for q in [71, 3221]:
            fq = factor_phi(5, q)
            print(f"    Φ₅({q}) = {fq}")
            for r in sorted(fq.keys()):
                if r <= 500000:
                    print(f"      Φ₅({r}) = {factor_phi(5, r)}")

    print("  >> Branche 2 : P.p = 5 ⇒ 3 ∈ P.m ⇒ 11 ∈ P.m ⇒ 3221 ∈ P.m")
    t2c_2 = explore_cyclotomic_tree(
        phi_deg=5, init_m=(3,), init_p=5, e_min=2, e_exact=None,
        max_depth=12, max_q_expand=500000, max_nodes=2000,
    )
    if t2c_2["result"] is not None:
        l2, mp2 = print_tree(t2c_2["result"])
        print(f"  [2C-B2 SUCCÈS (Φ₅ seul!)] {l2} feuilles, max prime = {mp2} ({mp2.bit_length()} bits, {len(str(mp2))} chiffres) !")
    else:
        print(f"  [2C-B2] Non fermé avec Φ₅ seul dans depth≤12, q≤500000 (noeuds={t2c_2['stats']['nodes']}).")
        f3221 = factor_phi(5, 3221)
        print(f"    Φ₅(3221) = {f3221}")
        for r in sorted(f3221.keys()):
            if r <= 10 ** 7:
                print(f"      r={r}: Φ₅({r}) = {factor_phi(5, r)}")

    # Also test Φ₂₅(q) for e_q = 12 (2e_q + 1 = 25) on key small primes!
    print("\n  Complément e_q = 12 (Φ₂₅(q) = Φ₅(q⁵) | σ(q²⁴) | n) :")
    for q in [3, 5, 11]:
        phi25_q = phi_prime(5, q ** 5)
        f25 = sp.factorint(phi25_q)
        print(f"    Φ₂₅({q:2d}) = {phi25_q} = {f25}")


if __name__ == "__main__":
    t0 = time.monotonic()
    run_front1_test1A()
    run_front1_test1B()
    run_front2()
    dt = time.monotonic() - t0
    print("\n" + "=" * 88)
    print(f"EXPLORATION SPRINT 21 TRACK C TERMINÉE (100% exact, zéro float) en {dt:.2f}s.")
    print("=" * 88)
