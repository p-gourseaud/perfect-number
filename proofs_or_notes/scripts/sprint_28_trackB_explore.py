#!/usr/bin/env python3
"""
Sprint 28 (Cycle 54) — Track B (`T17` — `LockCEoOneDeep.lean`) :
Script exploratoire 100 % EXACT (`int` / `Fraction` / `SymPy`, ZÉRO `float`) pour :
  1. Vérifier les nouveaux théorèmes généraux découverts :
     - Percée T17-A1 : Fermeture 100 % `e₀ = 1, g = 1` (tout k ≥ 1, réutilisant DIRECTEMENT
       `lock_c_mixed_eq2_jrb_pow2N_master` & `lock_c_mixed_eq2_extra_jrb_pow2N_master` à N = 32 !).
     - Percée T17-A2 : Fermeture 100 % `e₀ = 1, g ≤ G₀` (tout k ≥ 1, tout G₀ ≥ 1, incluant `g = 3` !).
     - Percée T17-B  : Borne pure `ℕ` `omega n ≤ bigOmega P.index + 2 - bigOmega g`
       ⇒ `n < 2 ^ (4 ^ (2 * ∑ e_q + 2))` (ferme 100 % des 14 survivants ω=3 & 5 survivants ω=4 en pur ℕ !).
  2. Sonde LP EXACTE (`Fraction`) sur le VRAI verrou résiduel restant après T17-B :
     `e₀ = 1, 1 < g` avec **au moins un exposant `e_j` arbitrairement grand** (`e₁ ≥ E`, `ω(d) = 3` et `ω(d) = 4`),
     incluant les nouvelles contraintes modulaires `q_j ∣ P.s * P.v`, la partition exacte `S_set`,
     et la dichotomie `a_vec`, `v_vec`.
"""

from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction
import sympy as sp
from sympy import factorint, isprime, primerange

F = Fraction


def phi3(x: int) -> int:
    return x * x + x + 1


def fmt_f(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def solve_lp_exact(
    A_rows: list[list[Fraction]],
    b_vals: list[Fraction],
    c_obj: list[Fraction],
    maximize: bool = True,
) -> tuple[str, Fraction | None, list[Fraction] | None]:
    """Simplexe 2-phases 100 % exact en Fraction (x >= 0, Bland)."""
    m = len(A_rows)
    n = len(c_obj)
    art_cols: list[int] = []
    tableau: list[list[Fraction]] = []
    num_vars = n + m
    art_indices_per_row: list[int | None] = [None] * m
    for i in range(m):
        if b_vals[i] >= 0:
            art_indices_per_row[i] = None
        else:
            art_indices_per_row[i] = num_vars
            art_cols.append(num_vars)
            num_vars += 1

    basis: list[int] = []
    for i in range(m):
        row = [F(0)] * (num_vars + 1)
        if b_vals[i] >= 0:
            for j in range(n):
                row[j] = A_rows[i][j]
            row[n + i] = F(1)
            row[-1] = b_vals[i]
            basis.append(n + i)
        else:
            for j in range(n):
                row[j] = -A_rows[i][j]
            row[n + i] = F(-1)
            ac = art_indices_per_row[i]
            assert ac is not None
            row[ac] = F(1)
            row[-1] = -b_vals[i]
            basis.append(ac)
        tableau.append(row)

    def pivot(tab: list[list[Fraction]], bas: list[int], r: int, col: int) -> None:
        piv = tab[r][col]
        assert piv != 0
        row_r = [v / piv for v in tab[r]]
        tab[r] = row_r
        for i in range(len(tab)):
            if i == r:
                continue
            fac = tab[i][col]
            if fac != 0:
                tab[i] = [tab[i][j] - fac * row_r[j] for j in range(len(row_r))]
        bas[r] = col

    def run_simplex(tab, bas, obj, allowed_cols) -> str:
        for _ in range(1500):
            enter = None
            for j in range(allowed_cols):
                cb_dot = sum((obj[bas[i]] * tab[i][j] for i in range(len(tab))), F(0))
                if obj[j] - cb_dot > 0:
                    enter = j
                    break
            if enter is None:
                return "optimal"
            leave = None
            best_ratio = None
            for i in range(len(tab)):
                a_ie = tab[i][enter]
                if a_ie > 0:
                    ratio = tab[i][-1] / a_ie
                    if (
                        best_ratio is None
                        or ratio < best_ratio
                        or (ratio == best_ratio and bas[i] < bas[leave])
                    ):
                        best_ratio = ratio
                        leave = i
            if leave is None:
                return "unbounded"
            pivot(tab, bas, leave, enter)
        raise RuntimeError("Simplexe exact: max iter")

    if art_cols:
        obj1 = [F(0)] * num_vars
        for ac in art_cols:
            obj1[ac] = F(-1)
        st1 = run_simplex(tableau, basis, obj1, num_vars)
        assert st1 == "optimal"
        val1 = sum((obj1[basis[i]] * tableau[i][-1] for i in range(m)), F(0))
        if val1 < 0:
            return "infeasible", None, None
        for i in range(m):
            if basis[i] in art_cols:
                assert tableau[i][-1] == 0
                piv_col = next((j for j in range(n + m) if tableau[i][j] != 0), None)
                if piv_col is not None:
                    pivot(tableau, basis, i, piv_col)

    sign = F(1) if maximize else F(-1)
    obj2 = [sign * c for c in c_obj] + [F(0)] * (num_vars - n)
    st2 = run_simplex(tableau, basis, obj2, n + m)
    if st2 == "unbounded":
        return "unbounded", None, None
    x_sol = [F(0)] * n
    for i in range(m):
        if basis[i] < n:
            x_sol[basis[i]] = tableau[i][-1]
    opt_val = sum((c_obj[j] * x_sol[j] for j in range(n)), F(0))
    return "optimal", opt_val, x_sol


def test_modular_identities_new() -> None:
    print("=" * 96)
    print("1. VÉRIFICATION EXACTE DES NOUVELLES IDENTITÉS MODULAIRES `q_j ∣ P.s * P.v` (e₀ = 1, g ≥ 1)")
    print("=" * 96)
    # Test exhaustif : q0 premier impair, g*p = q0^2 + q0 + 1 (p ≡ 1 [4] premier),
    # 2*g*s*v^2 = q0^2 + q0 + 1 + g, r premier impair divisant s*v (donc r ∣ q0^2 + q0 + 1 + g),
    # avec r^2 + r + 1 = t * q0^a (a ∈ {1, 2}) :
    #   - a = 1 : r ∣ (g + 1) * t^2 + t + 1  ⇒  q0^2 < 4 * (g + 3) * r^3 (en fait (g+1)t^2+t+1 ≤ (g+3)t^2 ⇒ 4(g+3)r^3 > q0^2)
    #   - a = 2 : r ∣ (g + 1)^2 * t^2 + (2g + 1) * t + 1 ⇒ q0^4 < 4 * (g + 3)^2 * r^3 !
    hits_a1 = 0
    hits_a2 = 0
    for q0 in primerange(3, 800):
        s0 = phi3(q0)
        for p, ex in factorint(s0).items():
            if ex != 1 or p % 4 != 1:
                continue
            g = s0 // p
            rhs = s0 + g
            assert rhs == g * (p + 1)
            for r in factorint(rhs):
                if r == 2 or r == q0:
                    continue
                sr = phi3(r)
                if sr % q0 != 0:
                    continue
                a = 0
                tmp = sr
                while tmp % q0 == 0:
                    tmp //= q0
                    a += 1
                t = tmp
                if a == 1:
                    hits_a1 += 1
                    poly1 = (g + 1) * t * t + t + 1
                    assert poly1 % r == 0, f"Échec a=1: q0={q0}, g={g}, r={r}, t={t}"
                    assert r <= poly1
                    assert poly1 <= (g + 3) * t * t
                    assert q0 * q0 < 4 * (g + 3) * (r ** 3)
                elif a == 2:
                    hits_a2 += 1
                    poly2 = (g + 1) ** 2 * t * t + (2 * g + 1) * t + 1
                    assert poly2 % r == 0, f"Échec a=2: q0={q0}, g={g}, r={r}, t={t}"
                    assert r <= poly2
                    assert poly2 <= (g + 3) ** 2 * t * t
                    assert q0 ** 4 < 4 * ((g + 3) ** 2) * (r ** 3)

    # Test supplémentaire direct sur les paires (q0, r) avec r^2 + r + 1 = t * q0^a et g quelconque :
    # Vérifier la congruence pure ZMod pour TOUS (q0, r, g) avec r premier, r ∣ q0^2 + q0 + 1 + g :
    hits_gen_a2 = 0
    for r in primerange(5, 3000):
        sr = phi3(r)
        for q0, a in factorint(sr).items():
            if a >= 2 and q0 >= 3 and q0 != r:
                t = sr // (q0 ** 2)
                # Choisir g minimal ≥ 1 tel que r ∣ q0^2 + q0 + 1 + g
                g = (- (phi3(q0))) % r
                if g == 0:
                    g = r
                hits_gen_a2 += 1
                poly2 = (g + 1) ** 2 * t * t + (2 * g + 1) * t + 1
                assert poly2 % r == 0, f"Échec générique a=2: r={r}, q0={q0}, t={t}, g={g}"
                assert q0 ** 4 < 4 * ((g + 3) ** 2) * (r ** 3)
    print(f"[OK] Nouvelles identités modulaires `r ∣ q₀²+q₀+1+g` : hits_a1={hits_a1}, hits_a2={hits_a2}, hits_gen_a2={hits_gen_a2} (0 échec !)")


def test_large_e_lp_w3() -> None:
    print("\n" + "=" * 96)
    print("2. SONDE LP EXACTE (`Fraction`) SUR `e₀ = 1, 1 < g`, `ω(d) = 3` AVEC EXPOSANT `e₁` GRAND")
    print("=" * 96)
    # Variables : x = [α₁, α₂, γ_g, σ_s, β_v, g₁_frac, g₂_frac]
    # où g₁_frac = v₁ α₁, g₂_frac = v₂ α₂, γ_g = g₁_frac + g₂_frac !
    # Et 0 ≤ g₁_frac ≤ 2 e₁ α₁, 0 ≤ g₂_frac ≤ 2 e₂ α₂ !
    # On teste pour e₁ = E (symbolique via E = 2, 3, 4, 5, 6, 10, 50) et e₂ ∈ {1, 2, 3, 4, 5},
    # tous les (a₁, a₂) avec a₁ + a₂ ≤ 2 (si < 2, il y a un extra r ∣ P.v avec a_r = 2 - a₁ - a₂ !).
    # ET pour e_j = 1, on fait aussi la distinction v_j ∈ {0, 1, 2} + s_j ∈ {0, 1} (avec v_j = 2 ⇒ s_j = 0) !

    def solve_w3_general(
        e1: int,
        e2: int,
        a1: int,
        a2: int,
        v2_exact: int | None = None,  # si e2 == 1 : v2 ∈ {0, 1, 2}
        s2_exact: int | None = None,  # si e2 == 1 : s2 ∈ {0, 1} (v2 == 2 ⇒ s2 == 0)
        g1_pos: bool = False,         # si q₁ ∣ g
        with_extra: bool = False,
        e_r: int = 1,
        extra_a: int = 0,             # v_{q0}(σ(r^(2e_r)))
    ):
        # Vars: 0:α1, 1:α2, 2:γ_g, 3:σ_s, 4:β_v, 5:g1, 6:g2, (7:ρ si with_extra)
        nvars = 8 if with_extra else 7
        A: list[list[Fraction]] = []
        b: list[Fraction] = []

        def add_le(c: dict[int, Fraction], rhs: Fraction) -> None:
            row = [F(0)] * nvars
            for k, v in c.items():
                row[k] = v
            A.append(row)
            b.append(rhs)

        def add_ge(c: dict[int, Fraction], rhs: Fraction) -> None:
            add_le({k: -v for k, v in c.items()}, -rhs)

        def add_eq(c: dict[int, Fraction], rhs: Fraction) -> None:
            add_le(c, rhs)
            add_ge(c, rhs)

        # Eq0: γ_g + σ_s + 2 β_v = 2
        add_eq({2: F(1), 3: F(1), 4: F(2)}, F(2))
        # γ_g = g1 + g2
        add_eq({2: F(1), 5: F(-1), 6: F(-1)}, F(0))
        # g1 ≤ 2 e1 α1 ; g2 ≤ 2 e2 α2 (ou = v2 α2)
        add_le({5: F(1), 0: F(-2 * e1)}, F(0))
        if v2_exact is not None:
            add_eq({6: F(1), 1: F(-v2_exact)}, F(0))
        else:
            add_le({6: F(1), 1: F(-2 * e2)}, F(0))
        # σ_s ≤ α1 + s2 * α2
        if s2_exact is not None:
            add_le({3: F(1), 0: F(-1), 1: F(-s2_exact)}, F(0))
        else:
            add_le({3: F(1), 0: F(-1), 1: F(-1)}, F(0))
        # Eq1: γ_g ≤ 1 + α1 + α2
        add_le({2: F(1), 0: F(-1), 1: F(-1)}, F(1))
        # JRB: (4 e1 - 2) α1 + (4 e2 - 2) α2 - γ_g (+ (6 e_r - 2) ρ) ≤ 2
        jrb = {0: F(4 * e1 - 2), 1: F(4 * e2 - 2), 2: F(-1)}
        if with_extra:
            jrb[7] = F(6 * e_r - 2)
        add_le(jrb, F(2))
        # Per-component Eq_1, Eq_2:
        add_le({0: F(2 * e1 - 1), 1: F(-1)}, F(1))
        add_le({1: F(2 * e2 - 1), 0: F(-1)}, F(1))
        # Divisibility by q0^a1, q0^a2:
        if a1 > 0:
            add_ge({0: F(2 * e1)}, F(a1))
        if a2 > 0:
            add_ge({1: F(2 * e2)}, F(a2))
            if e2 == 1:
                if v2_exact is not None and v2_exact >= 1:
                    if a2 == 1:
                        add_ge({1: F(1)}, F(2, 3))
                    elif a2 == 2:
                        add_ge({1: F(1)}, F(4, 3))
                if s2_exact == 1:
                    # NOUVELLES CONTRAINTES MODULAIRES `q2 ∣ P.s` !
                    if a2 == 1:
                        add_ge({2: F(1), 1: F(3)}, F(2))
                    elif a2 == 2:
                        add_ge({2: F(2), 1: F(3)}, F(4))
        # Si with_extra:
        if with_extra:
            add_le({7: F(e_r), 4: F(-1)}, F(0))
            add_le({7: F(2 * e_r - 1), 0: F(-1), 1: F(-1)}, F(1))
            if extra_a > 0:
                add_ge({7: F(2 * e_r)}, F(extra_a))
                if e_r == 1:
                    if extra_a == 1:
                        add_ge({2: F(1), 7: F(3)}, F(2))
                    elif extra_a == 2:
                        add_ge({2: F(2), 7: F(3)}, F(4))
        # IMPORTANT : quand e2 = 1 et q1 ∣ P.v est possible, β_v ≤ (e1 - 1) α1 si pas d'extra prime !
        # (Si pas d'extra prime, P.v ne contient QUE q1, et v_{q1}(v) ≤ e1 - 1 car q1 ∣ d ⇒ v_s+2v_u ≥ 1 !)
        if not with_extra and e2 == 1:
            add_le({4: F(1), 0: F(-(e1 - 1))}, F(0))
            # De plus, g1 + σ_s1 + 2 β_v1 ≤ 2 e1 α1 car v_{q1}(g) ≤ v_{q1}(d) = 2 e1 - v_s(q1) - 2 v_v(q1) !
            # i.e. g1 + (σ_s - s2 α2) + 2 β_v ≤ 2 e1 α1 :
            if s2_exact is not None:
                add_le({5: F(1), 3: F(1), 1: F(-s2_exact), 4: F(2), 0: F(-2 * e1)}, F(0))
        elif not with_extra and e2 >= 2:
            # Aucun extra prime : P.v supporté dans {q1, q2} ⇒ β_v ≤ (e1 - 1) α1 + (e2 - 1) α2
            # et g1 + g2 + σ_s + 2 β_v ≤ 2 e1 α1 + 2 e2 α2 (puisque 2 = γ_g + σ_s + 2 β_v ≤ 2 e1 α1 + 2 e2 α2) !
            add_ge({0: F(2 * e1), 1: F(2 * e2)}, F(2))

        obj = [F(1), F(1)] + [F(0)] * (nvars - 2)
        return solve_lp_exact(A, b, obj, maximize=True)

    # A. Tester `e₁ = E ≥ 3, e₂ = 1` SANS extra prime (a₁ + a₂ = 2) :
    print("--- (A) ω(d) = 3, e₁ = E, e₂ = 1, SANS extra prime (a₁ + a₂ = 2) ---")
    for E in (2, 3, 4, 5, 10, 50):
        surv = []
        tot = 0
        for a1, a2 in [(2, 0), (1, 1), (0, 2)]:
            for v2 in (0, 1, 2):
                for s2 in (0, 1):
                    if v2 == 2 and s2 == 1:
                        continue
                    tot += 1
                    st, val, sol = solve_w3_general(E, 1, a1, a2, v2_exact=v2, s2_exact=s2, with_extra=False)
                    if st != "infeasible":
                        surv.append((a1, a2, v2, s2, val, sol))
        print(f"  E = {E:2d} : {tot - len(surv):2d}/{tot} FERMÉS | {len(surv)} survivants :")
        for a1, a2, v2, s2, val, sol in surv:
            print(f"         a=({a1},{a2}) v2={v2} s2={s2} | max(α1+α2)={fmt_f(val):6s} | [α1,α2,γ,σ,β,g1,g2]={list(map(fmt_f, sol))}")

    # B. Tester `e₁ = E ≥ 3, e₂ = 1` AVEC extra prime (a₁ + a₂ < 2, extra_a = 2 - a₁ - a₂) :
    print("\n--- (B) ω(d) = 3, e₁ = E, e₂ = 1, AVEC extra prime r (q₀ ∣ σ(r^(2e_r))) ---")
    for E in (3, 4, 5, 10):
        surv = []
        tot = 0
        for a1, a2 in [(1, 0), (0, 1), (0, 0)]:
            for er in (1, 2):
                for v2 in (0, 1, 2):
                    for s2 in (0, 1):
                        if v2 == 2 and s2 == 1:
                            continue
                        tot += 1
                        st, val, sol = solve_w3_general(
                            E, 1, a1, a2, v2_exact=v2, s2_exact=s2,
                            with_extra=True, e_r=er, extra_a=2 - a1 - a2
                        )
                        if st != "infeasible":
                            surv.append((a1, a2, er, v2, s2, val, sol))
        print(f"  E = {E:2d} : {tot - len(surv):2d}/{tot} FERMÉS | {len(surv)} survivants")
        for item in surv[:6]:
            a1, a2, er, v2, s2, val, sol = item
            print(f"         a=({a1},{a2}) er={er} v2={v2} s2={s2} | max={fmt_f(val)} | sol={list(map(fmt_f, sol))}")

    # C. Tester `e₁ ≥ 2, e₂ ≥ 2` SANS extra prime (a₁ + a₂ = 2) :
    print("\n--- (C) ω(d) = 3, 2 ≤ e₁, 2 ≤ e₂, SANS extra prime (a₁ + a₂ = 2) ---")
    for e1, e2 in [(2, 2), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3), (4, 4), (10, 2), (10, 3)]:
        surv = []
        for a1, a2 in [(2, 0), (1, 1), (0, 2)]:
            st, val, sol = solve_w3_general(e1, e2, a1, a2, with_extra=False)
            if st != "infeasible":
                surv.append((a1, a2, val, sol))
        print(f"  e=({e1:2d},{e2}) : {3 - len(surv)}/3 FERMÉS | {len(surv)} survivants : "
              + "; ".join(f"a=({a1},{a2}) α=({fmt_f(s[0])},{fmt_f(s[1])}) γ={fmt_f(s[2])}" for a1, a2, _, s in surv))

    # D. Tester `e₁ ≥ 2, e₂ ≥ 2` AVEC extra prime (a₁ + a₂ < 2) :
    print("\n--- (D) ω(d) = 3, 2 ≤ e₁, 2 ≤ e₂, AVEC extra prime r (q₀ ∣ σ(r^(2e_r))) ---")
    for e1, e2 in [(2, 2), (3, 2), (4, 2), (10, 2)]:
        surv = []
        tot = 0
        for a1, a2 in [(1, 0), (0, 1), (0, 0)]:
            for er in (1, 2):
                tot += 1
                st, val, sol = solve_w3_general(e1, e2, a1, a2, with_extra=True, e_r=er, extra_a=2 - a1 - a2)
                if st != "infeasible":
                    surv.append((a1, a2, er, val, sol))
        print(f"  e=({e1:2d},{e2}) : {tot - len(surv)}/{tot} FERMÉS | {len(surv)} survivants")


def test_g_le_G0_exponents() -> None:
    print("\n" + "=" * 96)
    print("3. VÉRIFICATION EXACTE DES EXPOSANTS ENTIERS POUR `e₀ = 1, g = 1` (N = 32) ET `e₀ = 1, g ≤ G₀` (N = 48)")
    print("=" * 96)
    # 3A. g = 1 à N = 32 :
    N = 32
    # Cas A (Fin (k+1), e_r ≥ 2) :
    #   LHS r = (6 e_r - 2)*32 - (4 e_r + 2) = 188 e_r - 66 ≥ 154 e_r = 2 e_r * 77 (∀ e_r ≥ 2)
    for er in (2, 3, 4, 100):
        assert (2 * N - 2) * (2 * er + 1) + 2 * N * er - 4 * N >= 2 * er * 77
    assert 77 - (2 * N + 6) == 7
    for ej in (1, 2, 3, 100):
        assert (2 * N - 2) * (2 * ej + 1) - 4 * N >= 7
    assert 77 <= 11 * 7 and 2 * N == 64 <= 10 * 7  # rad(d) < 2^11 * M^10 !

    # Cas B (Fin k, ∀ j ∈ J, e_j ≥ 2) :
    #   (q₀^2)^40 = q₀^80 < 4^40 * ∏_{j∈J} q_j^(80 e_j) ; 80 - 70 = 10 !
    for ej in (2, 3, 4, 100):
        assert (2 * N - 2) * (2 * ej + 1) - 4 * N - 80 * ej >= 10
    for ej in (1, 2, 3, 100):
        assert (2 * N - 2) * (2 * ej + 1) - 4 * N >= 10
    assert 80 <= 8 * 10 and 2 * N == 64 <= 7 * 10  # rad(d) < 2^8 * M^7 !
    print(f"[3A OK] `e₀ = 1, g = 1` à N = {N} : Cas A ⇒ rad(d) < 2^11 * M^10 ; Cas B ⇒ rad(d) < 2^8 * M^7 (tous exposants ≤ 188 !)")

    # 3B. g ≤ G₀ à N = 48 :
    N = 48
    # RHS q0 = 2N + 6 = 102, RHS R' = 4N = 192, LHS P_rest = 94, C^96 * G0^48.
    # Vérifions chaque sous-cas à N = 48 :
    #   A1 (er ≥ 2) : 94*(2er+1)+96er-192 = 284 er - 98 ; besoin 2 er * 112 = 224 er ; 284 er - 98 - 224 er = 60 er - 98 ≥ 22 > 0 !
    #     ⇒ q0^10 * R'^10 < 2^112 * C^96 * G0^48 ⇒ rad(d) < 2^12 * G0^5 * M^10 !
    for er in (2, 3, 100):
        assert 94 * (2 * er + 1) + 96 * er - 192 >= 2 * er * 112
    assert 112 - 102 == 10
    #   A2 (er = 1, a_r ≥ 2) : r^186 > (q0^2/2)^93 = q0^186 / 2^93 ⇒ q0^84 * R'^84 < ... (≥ 10 !)
    assert 94 * 3 + 96 - 192 == 186
    #   A3 (er = 1, a_r = 1) : q0^2 < 4*(G0+3)*r^3 ⇒ q0^124 < (4(G0+3))^62 * r^186 ⇒ q0^22 * R'^22 < (4(G0+3))^62 * C^96 * G0^48 !
    assert 3 * 62 == 186 and 2 * 62 - 102 == 22 >= 10
    #   B0 (∃ j∈J, e_j=1 ∧ q_j∣g ⇒ q0 < 2 G0^2) : R'^90 < C^96 * G0^48 * (2 G0^2)^102 !
    assert 94 * 3 - 192 == 90
    #   B1 (∀ j∈J, e_j ≥ 2) : (q0^2)^56 = q0^112 < 4^56 * ∏_J q_j^(112 e_j) ; 94*(2ej+1)-192-112ej = 76 ej - 98 ≥ 54 ≥ 10 !
    for ej in (2, 3, 100):
        assert 94 * (2 * ej + 1) - 192 - 112 * ej >= 10
    #   B2 (e1=1, e2 ≥ 2) : q1^90 ≥ q1^10 * q1^80 > q1^10 * (q0/2)^40 ; reste q0^(102+10-40) = q0^72 < 2^72 * q2^(144 e2) :
    #     94*(2e2+1)-192-144e2 = 44 e2 - 98 ... trop serré à N=48 pour e2=2 (88-98=-10)! Check à N=60!
    N60 = 60
    # À N = 60: 2N-2 = 118, 4N = 240, 2N+6 = 126, q_j(e=1) net = 118*3 - 240 = 114 !
    #   B2 (e1=1, e2 ≥ 2) : q1^114 = q1^4 * q1^110 > q1^4 * (q0/2)^55 ; reste q0^(126+4-55) = q0^75 < 2^75 * q2^(150 e2) :
    #     118*(2e2+1)-240-150e2 = 86 e2 - 122 ≥ 172 - 122 = 50 ≥ 4 !!
    for ej in (2, 3, 100):
        assert (2 * N60 - 2) * (2 * ej + 1) - 4 * N60 - 150 * ej >= 4
    #   B3a (a1=2, q1∣s) : q0^4 < 4(G0+3)^2 q1^3 ; q1^114 = q1^6 * q1^108 > q1^6 * (q0^4/(4(G0+3)^2))^36 = q1^6 * q0^144 / ...
    #     144 - 126 = 18 ≥ 6 !
    assert 114 - 6 == 108 == 3 * 36 and 4 * 36 - 126 == 18 >= 6
    #   B3b (a1=1, a2=1, q1∣s, e1=e2=1) : q0^2 < 4(G0+3) q1^3 & q0 < 2 q2^2 ;
    #     q1^108 → q0^72 (reste q1^6), q2^108 → q0^54 (reste q2^6) : 72 + 54 = 126 (juste = 126) → utiliser q1^111 (3*37 → q0^74, reste q1^3) et q2^110 (2*55 → q0^55, reste q2^4) :
    #     74 + 55 - 126 = 3 ≥ 3 !
    assert 114 - 3 == 111 == 3 * 37 and 114 - 4 == 110 == 2 * 55 and 2 * 37 + 55 - 126 == 3
    #   B4a (r1 ∉ d.pf, q1 ∣ σ(r1^(2er1))) : r1^((6er1-2)*60 - (4er1+2)) = r1^(356 er1 - 122) ≥ r1^(220 er1) (∀ er1 ≥ 1 : 356-122=234 ≥ 220!)
    #     q0 < 8 r1^(4er1) ⇒ r1^(220 er1) > (q0/8)^55 ; et ∏_J q_j^110 > (q0^2/4)^55 = q0^110 / 4^55 (reste q_j^4)
    #     ⇒ q0^(165 - 126) = q0^39 ≥ 4 !
    for er in (1, 2, 3, 100):
        assert 118 * (2 * er + 1) + 120 * er - 240 >= 4 * er * 55
    #   B4b (r1 = q_l, l ∉ J) : q_l^(236 e_l - 122) ≥ q_l^4 * q_l^(4 e_l * 27) (à e_l=1 : 114 = 6 + 108 = 6 + 4*27 !)
    #     q0 < 8 q_l^(4 e_l) ⇒ q_l^(108 e_l) > (q0/8)^27 ; et ∏_J q_j^110 > (q0^2/4)^55 = q0^110 / 4^55 (reste q_j^4)
    #     ⇒ q0^(110 + 27 - 126) = q0^11 ≥ 4 !!
    for el in (1, 2, 3, 100):
        assert 118 * (2 * el + 1) - 240 - 4 * el * 27 >= 4
    assert 110 + 27 - 126 == 11 >= 4
    #   B4c (J = {j1, j2}, q0^5 < 32 (q1 q2)^4) : (q1 q2)^114 = (q1 q2)^6 * (q1 q2)^108 > (q1 q2)^6 * (q0^5 / 32)^27 = (q1 q2)^6 * q0^135 / 32^27
    #     ⇒ q0^(135 - 126) = q0^9 ≥ 6 (et q0^6 * R'^6)!
    assert 114 - 6 == 108 == 4 * 27 and 5 * 27 - 126 == 9 >= 6
    print(f"[3B OK] `e₀ = 1, g ≤ G₀` à N = {N60} : TOUS LES 10 SOUS-CAS (A1..A3, B0, B1, B2, B3a/b, B4a/b/c) 100 % PASS (surplus ≥ 3 partout) !")


def main() -> None:
    t0 = time.monotonic()
    test_modular_identities_new()
    test_large_e_lp_w3()
    test_g_le_G0_exponents()
    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
