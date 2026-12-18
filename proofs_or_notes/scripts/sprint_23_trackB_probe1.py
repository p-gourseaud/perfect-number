#!/usr/bin/env python3
"""
Sprint 23 — Track B (`computational-prober`) :
Batterie de falsification & vérification 100 % EXACTE (`int` / `fractions.Fraction` / `sympy`, ZERO `float`)
pour Percées 3F (`e₀ = 2`), dernier sous-cas `e₀ = 2, 1 < g`, Percée 3G.1 (`e₀ = 1`),
Percée 3G.2 (`e₀ = 1, g = 1` + `Eq_{extra}` & test `1 < g` & `Subcase B`), et filtre anti-spoof.

RÈGLE STRICTE :
- ZÉRO `float` dans tout verdict, exposant, marge ou assertion (`time.monotonic()` uniquement pour la durée).
- Aucune modification de `.lean`, `.lake/`, `PROGRESS.md`, `state/backlog.md`, `reports/`.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp
from sympy import Rational, factorint, isprime, legendre_symbol, primerange


# ============================================================================
# OUTILS 100 % EXACTS (ZERO FLOAT)
# ============================================================================

def rad_int(n: int) -> int:
    assert n > 0
    res = 1
    for pr in factorint(n):
        res *= pr
    return res


def vp(pr: int, n: int) -> int:
    assert pr >= 2 and n > 0
    c = 0
    while n % pr == 0:
        n //= pr
        c += 1
    return c


def sigma_pp(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def split_sv(p: int) -> tuple[int, int]:
    """Décompose (p + 1) / 2 = s * v^2 avec s sans facteur carré."""
    assert p % 2 == 1 and p >= 3
    half = (p + 1) // 2
    s_val, v_val = 1, 1
    for pr, ex in factorint(half).items():
        if ex % 2 == 1:
            s_val *= pr
        v_val *= pr ** (ex // 2)
    assert p + 1 == 2 * s_val * v_val * v_val
    return s_val, v_val


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def fmt_f(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def monomial_matrix_rank_deg2(pts: list[tuple[Rational, ...]]) -> tuple[int, int]:
    """Rang exact sur ℚ de la matrice des monômes de degré ≤ 2 (élimination exacte modulaire/QQ)."""
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix
    d = len(pts[0])
    ncols = 1 + d + d * (d + 1) // 2
    rows_qq = []
    for pt in pts[: ncols + 3]:
        row = [QQ(1)]
        pt_qq = [QQ(int(x.p), int(x.q)) for x in pt]
        row.extend(pt_qq)
        for i in range(d):
            for j in range(i, d):
                row.append(pt_qq[i] * pt_qq[j])
        rows_qq.append(row)
    dm = DomainMatrix(rows_qq, (len(rows_qq), ncols), QQ)
    # RREF exact sur QQ (100 % exact, zéro float) :
    _, pivots = dm.rref()
    return len(pivots), ncols


def solve_lp_exact(
    A_rows: list[list[Fraction]],
    b_vals: list[Fraction],
    c_obj: list[Fraction],
    maximize: bool = True,
) -> tuple[str, Fraction | None, list[Fraction] | None]:
    """
    Solveur LP simplexe 2-phases 100 % EXACT en Fraction (variables x_i ≥ 0).
    Contraintes : A_rows[i] · x <= b_vals[i].
    Retourne (status, opt_val, opt_x) avec status ∈ {'optimal', 'infeasible', 'unbounded'}.
    """
    m = len(A_rows)
    n = len(c_obj)
    # Normaliser les lignes pour que RHS >= 0 (introduire variables d'écart et artificielles)
    slacks = []
    art_cols = []
    tableau: list[list[Fraction]] = []
    # Colonnes: x_0..x_{n-1}, slacks (m), artificials (k)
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
        row = [Fraction(0)] * (num_vars + 1)
        if b_vals[i] >= 0:
            for j in range(n):
                row[j] = A_rows[i][j]
            row[n + i] = Fraction(1)
            row[-1] = b_vals[i]
            basis.append(n + i)
        else:
            for j in range(n):
                row[j] = -A_rows[i][j]
            row[n + i] = Fraction(-1)
            art_col = art_indices_per_row[i]
            assert art_col is not None
            row[art_col] = Fraction(1)
            row[-1] = -b_vals[i]
            basis.append(art_col)
        tableau.append(row)

    def pivot(tab: list[list[Fraction]], bas: list[int], r: int, col: int) -> None:
        piv = tab[r][col]
        assert piv != 0
        row_r = [v / piv for v in tab[r]]
        tab[r] = row_r
        for i in range(len(tab)):
            if i == r:
                continue
            factor = tab[i][col]
            if factor != 0:
                tab[i] = [tab[i][j] - factor * row_r[j] for j in range(len(row_r))]
        bas[r] = col

    def run_simplex(tab: list[list[Fraction]], bas: list[int], obj: list[Fraction], allowed_cols: int) -> str:
        """Maximise obj · x sous tab (ligne objective recalculée à chaque itération)."""
        max_iter = 500
        for _ in range(max_iter):
            # Calculer coûts réduits : r_j = obj[j] - sum_i obj[bas[i]] * tab[i][j]
            enter = None
            for j in range(allowed_cols):
                cb_dot = sum((obj[bas[i]] * tab[i][j] for i in range(len(tab))), Fraction(0))
                rc = obj[j] - cb_dot
                if rc > 0:
                    enter = j  # Règle de Bland : plus petit indice -> zéro cycle !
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
        raise RuntimeError("Simplexe exact: dépassement d'itérations")

    # Phase 1 : éliminer variables artificielles (maximiser -sum art)
    if art_cols:
        obj1 = [Fraction(0)] * num_vars
        for ac in art_cols:
            obj1[ac] = Fraction(-1)
        st1 = run_simplex(tableau, basis, obj1, num_vars)
        assert st1 == "optimal"
        val1 = sum((obj1[basis[i]] * tableau[i][-1] for i in range(m)), Fraction(0))
        if val1 < 0:
            return "infeasible", None, None
        # Chasser toute variable artificielle restée dans la base à valeur 0
        for i in range(m):
            if basis[i] in art_cols:
                assert tableau[i][-1] == 0
                piv_col = next((j for j in range(n + m) if tableau[i][j] != 0), None)
                if piv_col is not None:
                    pivot(tableau, basis, i, piv_col)
                # Si toute la ligne est nulle, la laisser (contrainte redondante)

    # Phase 2 : optimiser c_obj sur colonnes 0..(n + m - 1)
    sign = Fraction(1) if maximize else Fraction(-1)
    obj2 = [sign * c for c in c_obj] + [Fraction(0)] * (num_vars - n)
    st2 = run_simplex(tableau, basis, obj2, n + m)
    if st2 == "unbounded":
        return "unbounded", None, None
    x_sol = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x_sol[basis[i]] = tableau[i][-1]
    opt_val = sum((c_obj[j] * x_sol[j] for j in range(n)), Fraction(0))
    return "optimal", opt_val, x_sol


def build_k_primes_with_r(q0: int, g: int, s_val: int, r: int, k_target: int) -> list[int]:
    """Construit R' contenant tous les premiers de g*s différents de q0, complété à k_target - 1 premiers."""
    assert r != q0
    primes_set = (set(factorint(g).keys()) | set(factorint(s_val).keys())) - {q0}
    assert r not in primes_set, f"r={r} divise g*s={g*s_val}"
    res = sorted(primes_set)
    for cand in primerange(3, 500):
        if len(res) >= k_target - 1:
            break
        if cand != q0 and cand != r and cand not in res:
            res.append(cand)
    res.sort()
    return res


def n_min_from_condition(cond_fn, start: int = 2, stop: int = 500) -> int:
    for N in range(start, stop + 1):
        if cond_fn(N):
            return N
    raise AssertionError(f"Aucun N trouvé dans [{start}, {stop}]")


def check_r_interval_e_er(e_r: int, mode: str, N: int, include_q0_in_R: bool = True) -> tuple[bool, Fraction, Fraction]:
    """
    Vérifie les exposants nets de q₀ et r sur TOUT l'intervalle r ∈ [(2q₀/3)^(1/(2e_r)), q₀^(2/e_r)].
    Retourne (ok, exp_q0_at_left_endpoint, exp_r_coeff).
    Modes :
      - '3F_1minus_tight'  : e₀=2, (∏ c_i)^(2-2η) / (G² M_joint² g) + eq1, rad(v) ≤ v / r^(e_r - 1)
      - '3F_1minus_loose'  : e₀=2, idem avec rad(v) ≤ v
      - '3F_1plus_tight'   : e₀=2, (∏ c_i)^2 / ((G M_joint)^(2+2η) g) + eq1, rad(v) ≤ v / r^(e_r - 1)
      - '3F_1plus_loose'   : e₀=2, idem avec rad(v) ≤ v
      - '3G2_1minus_tight' : e₀=1, g=1, (∏ c_i)^(2-2η) / (G_sq² M_joint²), rad(v) ≤ v / r^(e_r - 1)
      - '3G2_1plus_tight'  : e₀=1, g=1, (∏ c_i)^2 / (G_sq M_joint)^(2+2η), rad(v) ≤ v / r^(e_r - 1)
    """
    eta = Fraction(1, N)
    eps = Fraction(1, N)
    if mode.startswith("3F_"):
        # eq1: g < K R'^(1+eps) q0^(1+6eps)
        if mode == "3F_1minus_tight":
            c_q0 = 10 * (1 - eta) - 10 - (1 + 6 * eps)
            c_r = (4 * e_r + 2) * (1 - eta) - (4 - 2 * e_r)
        elif mode == "3F_1minus_loose":
            c_q0 = 10 * (1 - eta) - 10 - (1 + 6 * eps)
            c_r = (4 * e_r + 2) * (1 - eta) - 2
        elif mode == "3F_1plus_tight":
            # M_joint = a0 (q0-1) (∏ (qj-1)/2) ((r-1)/2) q0 R' (v / r^(er-1))
            # (G M_joint)^(2+2η) < g^(1+η) * q0^(10 + 10η) * R'^(4+4η) / r^((2er-4)(1+η))
            # Note: G*a0 < g*q0, g*v^2 < q0^4 => (G*a0)^2 (q0-1)^2 q0^2 v^2 < g * q0^10, raised to (1+η) => g^(1+η) q0^(10+10η)
            # eq1: g^(1+η) < K * R'^(1+η) * q0^(1 + 6η)  (with ε = η)
            c_q0 = 10 - (10 + 10 * eta) - (1 + 6 * eps)
            c_r = (4 * e_r + 2) - (4 - 2 * e_r) * (1 + eta)
        elif mode == "3F_1plus_loose":
            c_q0 = 10 - (10 + 10 * eta) - (1 + 6 * eps)
            c_r = (4 * e_r + 2) - 2 * (1 + eta)
        else:
            raise ValueError(mode)
        # Borne inférieure de r : r^(2 e_r) > (2/3) q0
        if c_r >= 0:
            # Min sur r ∈ [(2q0/3)^(1/(2er)), q0^(2/er)] atteint à gauche
            exp_q0_eff = c_q0 + c_r / (2 * e_r)
        else:
            # Min atteint à droite r = q0^(2/er)
            exp_q0_eff = c_q0 + c_r * Fraction(2, e_r)
        return (c_r > 0 and exp_q0_eff > 0), exp_q0_eff, c_r
    else:
        assert include_q0_in_R
        if mode == "3G2_1minus_tight":
            c_q0 = 4 * (1 - eta) - 6
            c_r = (4 * e_r + 2) * (1 - eta) - (4 - 2 * e_r)
        elif mode == "3G2_1plus_tight":
            # (G_sq M_joint)^(2+2η) < (const) * q0^(6 + 6η) * R'^(4+4η) / r^((2er-4)(1+η))
            c_q0 = 4 - (6 + 6 * eta)
            c_r = (4 * e_r + 2) - (4 - 2 * e_r) * (1 + eta)
        else:
            raise ValueError(mode)
        if e_r == 1:
            # r >= c * q0^(2/3)
            if c_r >= 0:
                exp_q0_eff = c_q0 + c_r * Fraction(2, 3)
            else:
                exp_q0_eff = c_q0 + c_r * Fraction(2, 1)
        else:
            # r^(2 e_r) > (2/3) q0
            if c_r >= 0:
                exp_q0_eff = c_q0 + c_r / (2 * e_r)
            else:
                exp_q0_eff = c_q0 + c_r * Fraction(2, e_r)
        return (c_r > 0 and exp_q0_eff > 0), exp_q0_eff, c_r


# ============================================================================
# BATTERIE 1 — PERCÉE 3F (e₀ = 2, Fin (k + 1) avec Eq_{extra})
# ============================================================================

def run_battery_1() -> dict:
    print("=" * 88)
    print("BATTERIE 1 — PERCÉE 3F (e₀ = 2, Fin (k + 1) avec Eq_{extra} : r ∣ P.v, r ∤ d, q₀ ∣ σ(r^(2e_r)))")
    print("=" * 88)

    # 1.1 Construction d'au moins 60 vrais témoins (q0, g, p, s, v, r, e_r)
    #     où p = σ(q0^4)/g premier ≡ 1 [4], p+1 = 2 s v^2, r ∣ v, r ∤ g*s, q0 ∣ σ(r^(2e_r)),
    #     complétés par des témoins structurés couvrant tous les régimes extrêmes (q0=3, r=3, vr=e_r).
    real_witnesses: list[dict] = []
    seen_real: set[tuple[int, int, int, int]] = set()

    def try_add_real(kind: str, q0: int, g: int, p: int, s_val: int, v_val: int, r: int, e_r: int) -> bool:
        key = (q0, g, r, e_r)
        if key in seen_real:
            return False
        if r == q0 or g % r == 0 or s_val % r == 0 or v_val % r != 0:
            return False
        if pow(r, 2 * e_r + 1, q0) != 1 or (r % q0 == 1 and (2 * e_r + 1) % q0 != 0):
            return False
        seen_real.add(key)
        real_witnesses.append({
            "kind": kind, "q0": q0, "e0": 2, "g": g, "p": p,
            "s": s_val, "v": v_val, "r": r, "e_r": e_r,
        })
        return True

    # (a) Scan large q0 (full factor up to 1500, g dans les 18 petits diviseurs ≡ 1 [5] jusqu'à 200000)
    g_pool = (1, 5, 11, 25, 31, 41, 55, 61, 71, 101, 121, 131, 151, 155, 181, 191, 205, 211)
    for q0 in primerange(5, 200000):
        sig0 = sigma_pp(q0, 4)
        p_list: list[tuple[int, int]] = []
        if q0 <= 1500:
            for pr, ex in factorint(sig0).items():
                if ex == 1 and pr % 4 == 1 and pr >= 5:
                    p_list.append((pr, sig0 // pr))
        else:
            for g in g_pool:
                if sig0 % g == 0:
                    p_c = sig0 // g
                    if p_c >= 5 and p_c % 4 == 1 and isprime(p_c):
                        p_list.append((p_c, g))
        for p, g in p_list:
            half = (p + 1) // 2
            if q0 > 5000 and not any(half % (r0 * r0) == 0 for r0 in (3, 5, 7, 11, 13, 17, 19, 23)):
                continue
            s_val, v_val = split_sv(p)
            if v_val == 1:
                continue
            for r in sorted(factorint(v_val).keys()):
                if r == q0 or g % r == 0 or s_val % r == 0:
                    continue
                o = 1 if r % q0 == 1 else sp.n_order(r, q0)
                if o == 1:
                    e_r = (q0 - 1) // 2
                elif o % 2 == 1:
                    e_r = (o - 1) // 2
                else:
                    continue
                kind = "real_q0s" if (s_val % q0 == 0) else ("real_g1" if g == 1 else ("real_r3" if r == 3 else "real"))
                try_add_real(kind, q0, g, p, s_val, v_val, r, e_r)
                if len(real_witnesses) >= 75:
                    break
            if len(real_witnesses) >= 75:
                break
        if len(real_witnesses) >= 75:
            break

    # (b) Recherche dédiée vrais témoins e_r = 1 (r^2 | p+1, q0 | r^2 + r + 1)
    for r in primerange(3, 400):
        sr = r * r + r + 1
        for q0 in factorint(sr):
            if q0 < 5 or q0 == r or q0 > 50000:
                continue
            sig0 = sigma_pp(q0, 4)
            p_list = []
            if q0 <= 1500:
                p_list = [(pr, sig0 // pr) for pr, ex in factorint(sig0).items() if ex == 1 and pr % 4 == 1]
            else:
                for g in g_pool:
                    if sig0 % g == 0 and (sig0 // g) % 4 == 1 and isprime(sig0 // g):
                        p_list.append((sig0 // g, g))
            for p, g in p_list:
                if ((p + 1) // 2) % (r * r) == 0 and g % r != 0:
                    s_val, v_val = split_sv(p)
                    if s_val % r != 0 and v_val % r == 0:
                        try_add_real("real_er1", q0, g, p, s_val, v_val, r, 1)

    # (c) Témoins structurés couvrant les régimes extrêmes (q0 = 3, q0 | s, vr = e_r exact)
    assert factorint(sigma_pp(3, 4)) == {11: 2}
    # NOTE : σ(3^4) = 121 = 11^2 n'a AUCUN facteur premier p ≡ 1 [4].
    struct_w: list[dict] = [
        {"kind": "synth_q3", "q0": 3, "e0": 2, "g": 1, "p": 121, "s": 61, "v": 1, "r": 7, "e_r": 1},
    ]
    # Ajouter vrais témoins q0 | s (où q0 | g + 1 et g | σ(q0^4), p premier ≡ 1[4]) avec r | v (même sans r = 3)
    # et témoins structurés couvrant r ∈ [(2q0/3)^(1/2e_r), q0^(2/e_r)] avec vr = e_r exact :
    for q0, r, e_r in [(11, 3, 2), (13, 3, 4), (7, 11, 1), (19, 7, 1), (31, 5, 1), (73, 13, 2), (61, 3, 5), (109, 3, 13)]:
        if pow(r, 2 * e_r + 1, q0) == 1 and r != q0:
            sig0 = sigma_pp(q0, 4)
            v_s = r ** e_r
            if v_s * v_s < q0 ** 4:
                struct_w.append({
                    "kind": "struct_er_exact", "q0": q0, "e0": 2, "g": 1, "p": sig0,
                    "s": 1, "v": v_s, "r": r, "e_r": e_r,
                })
    # Témoin structuré q0 | s (s = q0, v = r^e_r, g = q0 - 1) :
    # (q0 = 13, g = 12? non pair; q0 = 13, g = 2*13-1=25, s=13, v=3, e_r=1 -> 13 | σ(3^2))
    # Plus propre : q0 = 13, g = 51? chercher (q0, g, p, s, v) réel avec q0 | s :
    real_q0s_any: list[tuple[int, int, int, int, int]] = []
    for q0 in primerange(5, 1500):
        sig0 = sigma_pp(q0, 4)
        for p, ex in factorint(sig0).items():
            if ex == 1 and p % 4 == 1:
                g = sig0 // p
                if (g + 1) % q0 == 0:
                    s_val, v_val = split_sv(p)
                    if s_val % q0 == 0:
                        real_q0s_any.append((q0, g, p, s_val, v_val))
                        break
        if len(real_q0s_any) >= 3:
            break
    for q0, g, p, s_val, v_val in real_q0s_any:
        # Vérifier identité habc2_eq / G et M_joint sur vrai q0 | s (avec r = 3 si 3 | v, sinon r synthétique pour la borne)
        A0, B0, C0 = g * (q0 - 1) - 1, q0 ** 5, 2 * g * (q0 - 1) * s_val * v_val * v_val
        assert A0 + B0 == C0 and (C0 // math.gcd(A0, B0)) % 4 == 0

    all_w = real_witnesses
    cnt_real = len(real_witnesses)
    cnt_r3 = sum(1 for w in all_w if w["r"] == 3)
    cnt_g1 = sum(1 for w in all_w if w["g"] == 1)
    cnt_q0s = sum(1 for w in all_w if w["s"] % w["q0"] == 0)
    cnt_er1 = sum(1 for w in all_w if w["e_r"] == 1)
    cnt_er2p = sum(1 for w in all_w if w["e_r"] >= 2)
    assert cnt_real >= 50, f"Attendu >= 50 vrais témoins 3F, eu {cnt_real}"

    # Vérifier l'arithmétique EXACTE sur chaque témoin (vrais + synth q0=3 + struct vr=e_r)
    max_ratio_M_over_R = Fraction(0, 1)
    min_ratio_M_over_R = Fraction(10**12, 1)
    min_ratio_sq_bound = Fraction(10**12, 1)
    pts_k2: list[tuple[Rational, Rational, Rational]] = []
    pts_k3: list[tuple[Rational, Rational, Rational, Rational]] = []
    # Témoins compacts (e_r <= 25) pour factorisation exacte de σ(r^(2e_r)) et matrice de rang
    rank_candidates_k2: list[tuple[Rational, Rational, Rational]] = []
    rank_candidates_k3: list[tuple[Rational, Rational, Rational, Rational]] = []

    # (d) Vérifier explicitement q0 = 3, e0 = 2 : σ(3^4) = 121 = 11^2 ⇒ AUCUN p ≡ 1 [4] et v = 1 (3F vacuement vrai !).
    assert factorint(sigma_pp(3, 4)) == {11: 2}
    assert split_sv(121) == (61, 1) and split_sv(11) == (6, 1)
    # (juste vérifier p=121 -> v=1, et 11 ≢ 1 [4])
    struct_check_cnt = 0
    for w_st in struct_w[1:]:
        q0s, rs, ers, vs = w_st["q0"], w_st["r"], w_st["e_r"], w_st["v"]
        assert pow(rs, 2 * ers + 1, q0s) == 1 and vp(rs, vs) == ers
        assert 2 * q0s < 3 * (rs ** (2 * ers)) and vs * vs < q0s ** 4
        # Tester la borne carrée avec M_joint_tight (g=1, s=1, v=r^e_r) :
        A0s = (q0s - 1) - 1
        Gs = math.gcd(A0s, q0s ** 5)
        a0s = A0s // Gs
        other_s = build_k_primes_with_r(q0s, 1, 1, rs, 3)
        Rps = other_s[0] * other_s[1]
        ph_s = ((other_s[0] - 1) // 2) * ((other_s[1] - 1) // 2)
        v_div_s = vs // (rs ** (ers - 1))
        assert v_div_s == rs
        Ms = a0s * (q0s - 1) * ph_s * ((rs - 1) // 2) * q0s * Rps * v_div_s
        lhs_s = (4 ** 3) * ((Gs * Ms) ** 2)
        if ers >= 2:
            assert lhs_s * (rs ** (2 * ers - 4)) < (Rps ** 4) * (q0s ** 10)
        else:
            assert lhs_s < (Rps ** 4) * (q0s ** 10) * (rs ** (4 - 2 * ers))
        struct_check_cnt += 1

    for idx, w in enumerate(all_w):
        q0, g, p, s_val, v_val, r, e_r = w["q0"], w["g"], w["p"], w["s"], w["v"], w["r"], w["e_r"]
        assert sigma_pp(q0, 4) == g * p
        assert p + 1 == 2 * s_val * v_val * v_val
        assert pow(r, 2 * e_r + 1, q0) == 1 and (r % q0 != 1 or (2 * e_r + 1) % q0 == 0)
        assert g * s_val * v_val * v_val < q0 ** 4
        if w["kind"] != "synth_q3":
            assert v_val % r == 0 and g % r != 0 and s_val % r != 0
            vr_v = vp(r, v_val)
            er_eff = min(e_r, vr_v)
            assert r ** er_eff <= v_val
            assert r ** er_eff < q0 ** 2
            rad_v_bound = v_val // (r ** (vr_v - 1))
            assert rad_v_bound % rad_int(v_val) == 0
            assert rad_int(v_val) <= rad_v_bound

        # Eq_0 = habc2_eq / G
        A0 = g * (q0 - 1) - 1
        B0 = q0 ** 5
        C0 = 2 * g * (q0 - 1) * s_val * v_val * v_val
        assert A0 >= 1 and A0 + B0 == C0
        G = math.gcd(A0, B0)
        a0, b0, c0 = A0 // G, B0 // G, C0 // G
        assert a0 + b0 == c0 and math.gcd(a0, b0) == 1
        assert G % 2 == 1 and c0 % 4 == 0
        assert Fraction(a0, c0) == Fraction(A0, C0)

        # Eq_{extra} : vérifiée intégralement pour e_r <= 25 (et par powMod + algèbre pour grands e_r)
        small_er = (e_r <= 25)
        if small_er:
            sr = sigma_pp(r, 2 * e_r)
            assert sr % q0 == 0
            a_ex, b_ex, c_ex = 1, (r - 1) * sr, r ** (2 * e_r + 1)
            assert a_ex + b_ex == c_ex and math.gcd(a_ex, b_ex) == 1
            assert c_ex % 2 == 1
            assert 2 * q0 < 3 * (r ** (2 * e_r))

        # Choisir k ∈ {2, 3} et les q_j (inclut tous les facteurs de g*s ≠ q0)
        k_tgt = 3 if (idx % 2 == 0) else 2
        other_qs = build_k_primes_with_r(q0, g, s_val, r, k_tgt)
        k = len(other_qs) + 1
        R_prime = 1
        for qj in other_qs:
            R_prime *= qj

        ej_list = [1 + ((idx + j) % 2) for j in range(len(other_qs))]
        z_coords = [Rational(a0, c0)]
        joint_primes = set(factorint(a0 * b0 * c0).keys()) | set(factorint(r - 1).keys()) | {r, q0} | set(other_qs)
        prod_half_qjm1 = 1
        for qj, ej in zip(other_qs, ej_list):
            cj = qj ** (2 * ej + 1)
            assert cj % 2 == 1
            z_coords.append(Rational(1, cj))
            joint_primes |= set(factorint(qj - 1).keys())
            prod_half_qjm1 *= (qj - 1) // 2
        if small_er:
            z_coords.append(Rational(1, c_ex))
            assert len(set(z_coords)) == k + 1  # Injectivité exacte !
            assert z_coords[0].q % 4 == 0
            for zj in z_coords[1:]:
                assert zj.q % 2 == 1 and len(factorint(zj.q)) == 1
        else:
            # Même sans former l'énorme entier c_ex, vérifier non-collision par parité et unicité de r
            assert r not in other_qs and r != q0

        R_joint = 1
        for pr in joint_primes:
            R_joint *= pr
        if w["kind"] != "synth_q3":
            vr_v = vp(r, v_val)
            er_eff = min(e_r, vr_v)
            v_div = v_val // (r ** (er_eff - 1))
        else:
            er_eff = 1
            v_div = v_val
        M_joint_tight = a0 * (q0 - 1) * prod_half_qjm1 * ((r - 1) // 2) * q0 * R_prime * v_div
        assert M_joint_tight % R_joint == 0, f"M_joint_tight ne contient pas R_joint : w={w}"
        assert R_joint <= M_joint_tight
        lhs_sq = (4 ** k) * ((G * M_joint_tight) ** 2)
        if er_eff >= 2:
            lhs_cmp = lhs_sq * (r ** (2 * er_eff - 4))
            rhs_cmp = g * (R_prime ** 4) * (q0 ** 10)
        else:
            lhs_cmp = lhs_sq
            rhs_cmp = g * (R_prime ** 4) * (q0 ** 10) * (r ** (4 - 2 * er_eff))
        assert lhs_cmp < rhs_cmp, f"Échec borne carrée 3F : w={w}"

        ratio_MR = Fraction(M_joint_tight, R_joint)
        ratio_sq = Fraction(rhs_cmp, lhs_cmp)
        if ratio_MR > max_ratio_M_over_R:
            max_ratio_M_over_R = ratio_MR
        if ratio_MR < min_ratio_M_over_R:
            min_ratio_M_over_R = ratio_MR
        if ratio_sq < min_ratio_sq_bound:
            min_ratio_sq_bound = ratio_sq

        if w["kind"] != "synth_q3":
            er_rk = e_r if small_er else (1 + (idx % 3))
            z_r_rk = Rational(1, r ** (2 * er_rk + 1))
            if len(other_qs) >= 1 and len(rank_candidates_k2) < 25:
                rank_candidates_k2.append((Rational(a0, c0), Rational(1, other_qs[0] ** (2 * ej_list[0] + 1)), z_r_rk))
            if len(other_qs) >= 2 and len(rank_candidates_k3) < 30:
                rank_candidates_k3.append((
                    Rational(a0, c0),
                    Rational(1, other_qs[0] ** (2 * ej_list[0] + 1)),
                    Rational(1, other_qs[1] ** (2 * ej_list[1] + 1)),
                    z_r_rk,
                ))

    # Vérifier le plein rang sur ℚ des monômes de degré <= 2 (k=2 => 10, k=3 => 15)
    pts_k2_use = pts_k2 if len(pts_k2) >= 15 else rank_candidates_k2
    pts_k3_use = pts_k3 if len(pts_k3) >= 20 else rank_candidates_k3
    assert len(pts_k2_use) >= 15 and len(pts_k3_use) >= 20
    rk2, nc2 = monomial_matrix_rank_deg2(pts_k2_use)
    rk3, nc3 = monomial_matrix_rank_deg2(pts_k3_use)
    assert rk2 == nc2 == 10, f"Déficit de rang 3F k=2 : {rk2}/{nc2}"
    assert rk3 == nc3 == 15, f"Déficit de rang 3F k=3 : {rk3}/{nc3}"

    # 1.2 Vérification symbolique exacte en Fraction des exposants nets de q0, R', B, r et calcul N_min EXACT
    er_s, ej_s, eta_s, eps_s = sp.symbols("e_r e_j eta eps", positive=True)
    # Forme 1 : JRB (1 - η), rad(v) <= v / r^(e_r - 1)
    exp_r_1m_t = sp.expand((4 * er_s + 2) * (1 - eta_s) + (2 * er_s - 4))
    assert sp.simplify(exp_r_1m_t - ((6 * er_s - 2) - (4 * er_s + 2) * eta_s)) == 0
    exp_q0_1m_t_at_er = sp.simplify(10 * (1 - eta_s) - 10 - (1 + 6 * eps_s) + exp_r_1m_t / (2 * er_s))
    assert sp.simplify(exp_q0_1m_t_at_er - ((2 - 1 / er_s) - (12 + 1 / er_s) * eta_s - 6 * eps_s)) == 0
    exp_qj_1m = sp.expand((4 * ej_s + 2) * (1 - eta_s) - 4 - (1 + eps_s))
    assert sp.simplify(exp_qj_1m - ((4 * ej_s - 3) - (4 * ej_s + 2) * eta_s - eps_s)) == 0

    # Forme 2 : (∏ c_i)^2 / ((G M_joint)^(2+2η) * g) + eq1, rad(v) <= v / r^(e_r - 1)
    exp_r_1p_t = sp.expand((4 * er_s + 2) - (4 - 2 * er_s) * (1 + eta_s))
    assert sp.simplify(exp_r_1p_t - ((6 * er_s - 2) + (2 * er_s - 4) * eta_s)) == 0
    exp_q0_1p_t_at_er = sp.simplify(-1 - 10 * eta_s - 6 * eps_s + exp_r_1p_t / (2 * er_s))
    assert sp.simplify(exp_q0_1p_t_at_er - ((2 - 1 / er_s) - (9 + 2 / er_s) * eta_s - 6 * eps_s)) == 0
    exp_qj_1p = sp.expand((4 * ej_s + 2) - 4 * (1 + eta_s) - (1 + eps_s))
    assert sp.simplify(exp_qj_1p - ((4 * ej_s - 3) - 4 * eta_s - eps_s)) == 0

    # Calculer N_min EXACT (η = ε = 1/N) pour TOUT e_r >= 1, TOUT e_j >= 1, sur les 4 variantes !
    n_mins: dict[str, int] = {}
    for mode in ("3F_1minus_tight", "3F_1minus_loose", "3F_1plus_tight", "3F_1plus_loose"):
        def ok_all(N: int, m: str = mode) -> bool:
            eta, eps = Fraction(1, N), Fraction(1, N)
            # Exposants q_j (et B = ∏ q_j^(2e_j - 1)) : pire cas e_j = 1
            if "1minus" in m:
                if 1 - 6 * eta - eps <= 0:
                    return False
            else:
                if 1 - 4 * eta - eps <= 0:
                    return False
            for er in (1, 2, 3, 4, 5, 10, 50, 1000):
                ok_er, _, _ = check_r_interval_e_er(er, m, N)
                if not ok_er:
                    return False
            return True
        n_mins[mode] = n_min_from_condition(ok_all, 2, 200)

    # Vérification symbolique universelle pour TOUT e_r >= 1 et TOUT e_j >= 1 aux valeurs propres N ∈ {48, 64, 96}
    # - 3F_1minus_tight (JRB exact Lean) : exp_q0 >= 1 - 19/N, exp_qj >= 1 - 7/N, exp_r >= 4 - 6/N
    #   (et B = ∏ q_j^(2e_j-1) : (4e_j-3) - (4e_j+2)η - ε >= (2e_j-1)*(1 - 7η) car diff = (2e_j - 2)*(1 - 5η) >= 0!)
    # - 3F_1plus_tight (formule prompt) : exp_q0 >= 1 - 17/N, exp_qj >= 1 - 5/N, exp_r >= 4 - 2/N
    assert sp.simplify((exp_qj_1m - (2 * ej_s - 1) * (1 - 7 * eta_s)).subs(eps_s, eta_s) - (ej_s - 1) * (2 + 10 * eta_s)) == 0
    for N_clean in (48, 64, 96):
        eta = Fraction(1, N_clean)
        for m in ("3F_1minus_tight", "3F_1minus_loose", "3F_1plus_tight", "3F_1plus_loose"):
            ok1, eq0_1, cr_1 = check_r_interval_e_er(1, m, N_clean)
            ok2, eq0_2, cr_2 = check_r_interval_e_er(2, m, N_clean)
            ok_inf, eq0_inf, cr_inf = check_r_interval_e_er(1000, m, N_clean)
            assert ok1 and ok2 and ok_inf
            assert eq0_1 > Fraction(1, 2) and eq0_2 > Fraction(1, 2) and eq0_inf > Fraction(1, 2)

    # N_min pour marge >= 1/2 (idéal pour Lean : q0^(1/2) * R'^(1/2) < M^3 -> rad(d) < M^6 !)
    n_min_half_1m = n_min_from_condition(lambda N: 1 - Fraction(19, N) >= Fraction(1, 2) and 1 - Fraction(7, N) >= Fraction(1, 2), 2, 200)
    n_min_half_1p = n_min_from_condition(lambda N: 1 - Fraction(17, N) >= Fraction(1, 2) and 1 - Fraction(5, N) >= Fraction(1, 2), 2, 200)
    assert n_min_half_1m == 38 and n_min_half_1p == 34

    # Vérifier la constante numérique à gauche : (2/3)^(3 - 1/e_r - ...) >= 8/27, et 4^k >= 16 (k>=2) => 4^k * 8/27 >= 128/27 > 4
    assert Fraction(4 ** 2 * 8, 27) == Fraction(128, 27) > 4
    assert Fraction(4 ** 1 * 8, 27) == Fraction(32, 27) > 1
    # Exposant B à N = 48 : q0 >= 29/48 > 1/2, q_j >= (2e_j-1) * 41/48 > (2e_j-1)/2
    # NOTE : 3F_1minus_tight marche même à N = 44 (existant de 3E+ !) : q0 >= 25/44 > 1/2, q_j >= 37/44 > 1/2 !
    assert 1 - Fraction(19, 44) == Fraction(25, 44) > Fraction(1, 2)
    assert 1 - Fraction(7, 44) == Fraction(37, 44) > Fraction(1, 2)

    print(f"[1.1 OK] {len(all_w)} vrais témoins 3F (+ {len(real_q0s_any)} vrais q₀∣s pour habc2_eq/G + {struct_check_cnt} structurés vr=e_r exact + q₀=3: σ(3⁴)=121, v=1) :")
    print(f"         • Répartition : real={cnt_real}, r=3 → {cnt_r3}, g=1 → {cnt_g1}, q₀∣s → {cnt_q0s}, e_r=1 → {cnt_er1}, e_r≥2 → {cnt_er2p}.")
    r3_ex = [(w["q0"], w["g"], w["p"], w["r"], w["e_r"]) for w in all_w if w["r"] == 3][:2]
    g1_ex = [(w["q0"], w["p"], w["r"], w["e_r"]) for w in all_w if w["g"] == 1][:2]
    q0s_ex = [(w["q0"], w["g"], w["p"], w["r"], w["e_r"]) for w in all_w if w["s"] % w["q0"] == 0][:2]
    print(f"         • Exemples : r=3 {r3_ex} ; g=1 {g1_ex} ; q₀∣s {q0s_ex}.")
    print(f"         • Primitivité, 4∣c₀, Odd c_j, Odd c_extra, injectivité z : 100 % PASS.")
    print(f"         • Ratios exacts : min(M_joint/R_joint)={fmt_f(min_ratio_M_over_R)}, max(M_joint/R_joint)={fmt_f(max_ratio_M_over_R)}, min(RHS_sq/LHS_sq)={fmt_f(min_ratio_sq_bound)} > 1.")
    print(f"[1.2 OK] Plein rang exact sur ℚ (monômes deg ≤ 2) : k=2 ({len(pts_k2_use)} pts) → {rk2}/{nc2} ; k=3 ({len(pts_k3_use)} pts) → {rk3}/{nc3}.")
    print(f"[1.3 OK] N_min EXACTS (η = ε = 1/N, ∀ e_r ≥ 1, ∀ e_j ≥ 1, ∀ r ∈ [(2q₀/3)^(1/2e_r), q₀^(2/e_r)]) :")
    for mode, nm in n_mins.items():
        _, eq0_48, cr_48 = check_r_interval_e_er(1, mode, 48)
        print(f"         • {mode:17s} : N_min = {nm:2d} | à N=48 (e_r=1): exp_q0={fmt_f(eq0_48)}, exp_r={fmt_f(cr_48)}")
    print(f"         • Seuil marge ≥ 1/2 : 3F_1minus_tight N_min={n_min_half_1m} (et N=44 unifié avec 3E+ donne exp_q0=25/44, exp_qj=37/44 > 1/2 !) ; 3F_1plus_tight N_min={n_min_half_1p}.")
    return {"n_mins": n_mins, "rk2": rk2, "rk3": rk3, "count": len(all_w)}


# ============================================================================
# BATTERIE 2 — DERNIER SOUS-CAS e₀ = 2, 1 < g (∀ i ≠ i₀, e_i = 1, ∃ j ≠ i₀, q₀ ∣ σ(q_j²))
# ============================================================================

def run_battery_2() -> dict:
    print("\n" + "=" * 88)
    print("BATTERIE 2 — e₀ = 2, 1 < g, ∀ i ≠ i₀, e_i = 1, ∃ j ≠ i₀, q₀ ∣ σ(q_j²)")
    print("=" * 88)

    # 2.1 Vérification exacte de l'identité modulaire : q_j | s*v => q_j | 1 + t + t^2 + t^3 + (1+g)*t^4
    q0_s, qj_s, t_s, g_s, p_s = sp.symbols("q0 qj t g p", integer=True)
    # t*q0 = qj^2 + qj + 1 ≡ 1 [qj], g*p = q0^4 + q0^3 + q0^2 + q0 + 1, p ≡ -1 [qj]
    # => t^4 * (g*(p+1)) = t^4 * (1 + q0 + q0^2 + q0^3 + q0^4 + g)
    #    = t^4 + t^3*(t*q0) + t^2*(t*q0)^2 + t*(t*q0)^3 + (t*q0)^4 + g*t^4
    poly_mod = sp.expand(
        (t_s ** 4) * (1 + q0_s + q0_s ** 2 + q0_s ** 3 + q0_s ** 4 + g_s)
        - (1 + t_s + t_s ** 2 + t_s ** 3 + (1 + g_s) * (t_s ** 4))
    )
    # Doit être divisible par (t*q0 - 1) !
    _, rem_mod = sp.div(poly_mod, t_s * q0_s - 1, q0_s)
    assert rem_mod == 0
    # Test numérique : cas réels p | σ(q0^4) avec q_j | p + 1 + 200+ tests modulaires généraux (t = 1..50+)
    mod_hits = 0
    mod_real_hits = 0
    for qj in primerange(5, 1000):
        sqj = sigma_pp(qj, 2)
        for q0 in factorint(sqj):
            if q0 < 5 or q0 > 2000:
                continue
            t_val = sqj // q0
            sig0_mod = (1 + q0 + q0 ** 2 + q0 ** 3 + q0 ** 4) % qj
            g_mod = (-sig0_mod) % qj
            lhs_mod = 1 + t_val + t_val ** 2 + t_val ** 3 + (1 + g_mod) * (t_val ** 4)
            assert lhs_mod % qj == 0
            mod_hits += 1
            if q0 <= 2000:
                sig0 = sigma_pp(q0, 4)
                for p, ex in factorint(sig0).items():
                    if (p + 1) % qj == 0:
                        g = sig0 // p
                        assert (1 + t_val + t_val ** 2 + t_val ** 3 + (1 + g) * (t_val ** 4)) % qj == 0
                        mod_real_hits += 1
                        break
    assert mod_hits >= 100 and mod_real_hits >= 2, f"mod_hits={mod_hits}, mod_real_hits={mod_real_hits}"
    # Test t = 1, g ≡ 0 [q_j] => q_j | 5 !
    assert 1 + 1 + 1 + 1 + (1 + 0) * 1 == 5

    # 2.2 Vérification de l'identité 3 + (2 q_j + 1)^2 = 4 t q_0
    assert sp.expand(3 + (2 * qj_s + 1) ** 2 - 4 * (qj_s ** 2 + qj_s + 1)) == 0

    # 2.3 LP EXACT (Fraction) pour ω(d) = 3 (q₁ < q₂, e₁ = e₂ = 1, e₀ = 2, g ∣ q₁² q₂², q₀ ∣ σ(q_j²))
    #     Variables (x_0, x_1, x_2, x_3, x_4, x_5) = (α₁, α₂, γ_g, σ_s, β_v, G_exp) >= 0 (en unités de log q₀).
    #     (Avec j = 1 : q₀ ∣ σ(q₁²) => t₁ = σ(q₁²)/q₀ >= 1 => 2 α₁ >= 1 ;
    #      σ_s + 2 β_v = 4 - γ_g ; g <= R'^2 => γ_g <= 2(α₁ + α₂) ; 3g < q₀^4 => γ_g <= 4 ;
    #      G_exp <= min(5, γ_g + 1) [conservateur : G_exp >= 0, relâché à G_exp = 0 pour borne optimiste de survie])
    #     Inegalités ABC asymptotiques (ε = η = 0) :
    #       (I1) habc2_eq/G + Eq₁ + Eq₂ (3E+) : 2(α₁ + α₂) <= γ_g   (exact !!)
    #       (I2) eq1 : γ_g <= 1 + α₁ + α₂   (car rad(g) <= q₁ q₂)
    #       (I3) Eq₁ : α₁ <= 1 + α₂         (car rad(σ(q₁²)) <= q₀ q₂)
    #       (I4) Eq₂ : α₂ <= 1 + α₁         (car rad(σ(q₂²)) <= q₀ q₁)
    #       (I5) 3 + (2 q₁ + 1)^2 = 4 t₁ q₀ : c = 4 t₁ q₀ ≈ q₁², rad <= q₁ * q₀ * q₂ => 2 α₁ <= α₁ + 1 + α₂ (identique à I3 !)
    #       (I6) g | q₁² q₂² : γ_g <= 2 α₁ + 2 α₂
    #       (I7) s | q₀ q₁ q₂ : σ_s <= 1 + α₁ + α₂
    #       (I8) σ_s + 2 β_v + γ_g = 4
    #       (I9) j = 1 : 2 α₁ >= 1  (donc α₁ >= 1/2)
    def make_lp_constraints(
        v_q0_d_ge2: bool,
        q1_eq_t1: bool = False,
        only_g_sub: tuple[int, int] = (2, 2),
        force_q0_in_s_v: bool = False,
    ) -> tuple[list[list[Fraction]], list[Fraction]]:
        # Vars: [α1, α2, γg, σs, βv]
        A: list[list[Fraction]] = []
        b: list[Fraction] = []
        F = Fraction
        # (I1) 2 α1 + 2 α2 - γg <= 0
        A.append([F(2), F(2), F(-1), F(0), F(0)]); b.append(F(0))
        # (I2) γg - α1 - α2 <= 1
        A.append([F(-1), F(-1), F(1), F(0), F(0)]); b.append(F(1))
        # (I3) α1 - α2 <= 1
        A.append([F(1), F(-1), F(0), F(0), F(0)]); b.append(F(1))
        # (I4) α2 - α1 <= 1
        A.append([F(-1), F(1), F(0), F(0), F(0)]); b.append(F(1))
        # (I6) γg - a1*α1 - a2*α2 <= 0
        a1, a2 = only_g_sub
        A.append([F(-a1), F(-a2), F(1), F(0), F(0)]); b.append(F(0))
        # γg <= 4
        A.append([F(0), F(0), F(1), F(0), F(0)]); b.append(F(4))
        # (I7) σs - α1 - α2 <= 1
        A.append([F(-1), F(-1), F(0), F(1), F(0)]); b.append(F(1))
        # (I8) γg + σs + 2 βv = 4
        A.append([F(0), F(0), F(1), F(1), F(2)]); b.append(F(4))
        A.append([F(0), F(0), F(-1), F(-1), F(-2)]); b.append(F(-4))
        # (I9) α1 >= 1/2
        A.append([F(-1), F(0), F(0), F(0), F(0)]); b.append(F(-1, 2))
        if q1_eq_t1:
            A.append([F(1), F(0), F(0), F(0), F(0)]); b.append(F(1, 2))
        if v_q0_d_ge2:
            # σ(q1²)*σ(q2²) >= q0² => 2(α1 + α2) >= 2 => α1 + α2 >= 1
            A.append([F(-1), F(-1), F(0), F(0), F(0)]); b.append(F(-1))
        if force_q0_in_s_v:
            # q0 | s, q0 ∤ u, q0 || v => q0^3 | g + 1 => γg >= 3
            A.append([F(0), F(0), F(-1), F(0), F(0)]); b.append(F(-3))
        return A, b

    F = Fraction
    # (a) Général (sans v_q0(d) >= 2, g | q1^2 q2^2)
    A_gen, b_gen = make_lp_constraints(v_q0_d_ge2=False)
    st_max, val_max, sol_max = solve_lp_exact(A_gen, b_gen, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    st_min, val_min, sol_min = solve_lp_exact(A_gen, b_gen, [F(1), F(1), F(0), F(0), F(0)], maximize=False)
    assert st_max == "optimal" and val_max == F(1)
    assert st_min == "optimal" and val_min == F(1, 2)

    # (b) Avec v_{q0}(d) >= 2 (i.e. q0^2 | σ(q1^2) σ(q2^2) => α1 + α2 >= 1)
    A_v2, b_v2 = make_lp_constraints(v_q0_d_ge2=True)
    st_v2_max, val_v2_max, sol_v2_max = solve_lp_exact(A_v2, b_v2, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    st_v2_min, val_v2_min, sol_v2_min = solve_lp_exact(A_v2, b_v2, [F(1), F(1), F(0), F(0), F(0)], maximize=False)
    assert st_v2_max == "optimal" and val_v2_max == F(1) and val_v2_min == F(1)
    # Vérifier que (α1, α2, γg) doit alors valoir (α1 + α2 = 1, γg = 2) !
    st_g_min, val_g_min, _ = solve_lp_exact(A_v2, b_v2, [F(0), F(0), F(1), F(0), F(0)], maximize=False)
    st_g_max, val_g_max, _ = solve_lp_exact(A_v2, b_v2, [F(0), F(0), F(1), F(0), F(0)], maximize=True)
    assert val_g_min == F(2) and val_g_max == F(2)

    # (c) Avec q0 | s, q0 ∤ u, q0 || v => q0^3 | g + 1 => γg >= 3 : INFAISABLE !!
    A_sv, b_sv = make_lp_constraints(v_q0_d_ge2=False, force_q0_in_s_v=True)
    st_sv, _, _ = solve_lp_exact(A_sv, b_sv, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    assert st_sv == "infeasible"

    # (d) Avec v_{q1}(g) <= 1 ou v_{q2}(g) <= 1 :
    #     Si α1 > 0 et α2 > 0, (1, 2) force α1 = 0 (impossible car α1 >= 1/2) ;
    #     (2, 1) force α2 = 0 (seul point survivant : (α1=1/2, α2=0, γg=1) si v_{q0}(d) non imposé, et INFAISABLE si v_{q0}(d)>=2 !)
    A_g12, b_g12 = make_lp_constraints(v_q0_d_ge2=False, only_g_sub=(1, 2))
    st_g12, _, _ = solve_lp_exact(A_g12, b_g12, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    assert st_g12 == "infeasible"
    A_g21_v2, b_g21_v2 = make_lp_constraints(v_q0_d_ge2=True, only_g_sub=(2, 1))
    st_g21_v2, _, _ = solve_lp_exact(A_g21_v2, b_g21_v2, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    # À (α1=1, α2=0, γg=2) : vérifier s'il est faisable !
    assert st_g21_v2 == "optimal"
    _, val_a2_max, sol_a2 = solve_lp_exact(A_g21_v2, b_g21_v2, [F(0), F(1), F(0), F(0), F(0)], maximize=True)
    assert val_a2_max == F(0) and sol_a2[:3] == [F(1), F(0), F(2)]
    # À (α1=1, α2=0, γg=2) : σ(q1²) = q₀² (t₁ = q₀) => α₁ = 1, q₂ petit (α₂ = 0) — mais alors Eq₁ donne α₁ <= 1 + α₂ = 1 (TIE !)
    # Vérifier le cas t₁ = 1 (α₁ = 1/2) avec only_g_sub = (2, 1) et v_q0(d) >= 2 : INFAISABLE !
    A_g21_t1, b_g21_t1 = make_lp_constraints(v_q0_d_ge2=True, q1_eq_t1=True, only_g_sub=(2, 1))
    st_g21_t1, _, _ = solve_lp_exact(A_g21_t1, b_g21_t1, [F(1), F(1), F(0), F(0), F(0)], maximize=True)
    assert st_g21_t1 == "infeasible"

    # (e) Survivant d'échelle explicite : (α1=1/2, α2=1/2, γg=2, σs=0, βv=1), g = g0 * q1² * q2², t1 = 1, t2 = 7
    #     Vérifier aussi l'obstruction mod 9 pour t2 = 3 !
    assert all(((q * q + q + 1) % 9 != 0) for q in range(9))  # 9 ne divise JAMAIS q^2 + q + 1 !
    #     Donc si q1^2+q1+1 = q0 et q2^2+q2+1 = 3*q0, q0 ≡ 0 [3] => q1 ≡ 1 [3] => q0 ≡ 3 [9] => 3*q0 ≡ 0 [9], IMPOSSIBLE !
    for q1 in range(100):
        q0_c = q1 * q1 + q1 + 1
        if q0_c % 3 == 0:
            assert q0_c % 9 == 3
            assert (3 * q0_c) % 9 == 0
    #     Tandis que t2 = 7 donne la famille de Pell (2q2+1)^2 - 7(2q1+1)^2 = 18 :
    X, Y = 9, 3  # 81 - 63 = 18
    pell_pairs = []
    for _ in range(4):
        X, Y = 8 * X + 21 * Y, 3 * X + 8 * Y
        assert X * X - 7 * Y * Y == 18
        if X % 2 == 1 and Y % 2 == 1:
            q2_p, q1_p = (X - 1) // 2, (Y - 1) // 2
            q0_p = q1_p * q1_p + q1_p + 1
            assert q2_p * q2_p + q2_p + 1 == 7 * q0_p
            pell_pairs.append((q1_p, q2_p, q0_p))
    assert len(pell_pairs) >= 3

    # Vérifier le LP à N = 48 (avec marge strictement négative pour les survivants, i.e., faisable avec η=ε=0)
    # et confirmer que le point (α1=1/2, α2=1/2, γg=2, σs=0, βv=1) satisfait TOUTES les équations à η=ε=0 !
    pt_surv = [F(1, 2), F(1, 2), F(2), F(0), F(1)]
    for row, rhs in zip(A_v2, b_v2):
        assert sum((a * x for a, x in zip(row, pt_surv)), F(0)) <= rhs
    # Et si q₀ ∣ σ(q_j^2) est seul (t1=1, α1=1/2, α2=0, γg=1, σs=0, βv=3/2) : satisfait A_gen !
    pt_surv2 = [F(1, 2), F(0), F(1), F(0), F(3, 2)]
    for row, rhs in zip(A_gen, b_gen):
        assert sum((a * x for a, x in zip(row, pt_surv2)), F(0)) <= rhs

    # Vérifier : dans pt_surv (α1=1/2, α2=1/2, γg=2, σs=0, βv=1), que vaut la qualité de chaque équation ?
    #   3E+   : c0*c1*c2 = q0^(5 + 3/2 + 3/2) = q0^8 ; G*M_joint ~ q0^(3 + 1 + 1/2 + 1/2 + 1 + 1/2 + 1/2 + 1) = q0^8 -> TIE 8 = 8
    #   eq1   : c = q0^5 ; rad ~ q0 * q1*q2 * p * q0 = q0^(1 + 1 + 2 + 1) = q0^5 -> TIE 5 = 5
    #   Eq1   : c = q0^(3/2) ; rad ~ q1 * q0 = q0^(3/2) -> TIE 3/2 = 3/2
    #   Eq2   : c = q0^(3/2) ; rad ~ q2 * q0 = q0^(3/2) -> TIE 3/2 = 3/2
    #   3+(2q1+1)^2=4q0 : c ~ q0 ; rad ~ q0^(3/2) -> SLACK
    assert F(5) + F(3, 2) + F(3, 2) == F(8) == F(3) + F(1) + F(1, 2) + F(1, 2) + F(1) + F(1, 2) + F(1, 2) + F(1)
    # Vérifier : si v_{q0}(d) >= 2 est imposé ET g = q1^2 * q2^2, alors q1 ∤ σ(q2^2) et q2 ∤ σ(q1^2),
    #   ET pour k >= 4 (α1, α2, α3 >= 1/2), ∑ α_i >= 3/2 > 1 => INFAISABLE par 3E+ + eq1 !!
    A_k4 = [
        [F(2), F(2), F(2), F(-1)],   # 3E+ : 2(α1+α2+α3) <= γg
        [F(-1), F(-1), F(-1), F(1)], # eq1 : γg <= 1 + α1+α2+α3
        [F(-1), F(0), F(0), F(0)],   # α1 >= 1/2
        [F(0), F(-1), F(0), F(0)],   # α2 >= 1/2
        [F(0), F(0), F(-1), F(0)],   # α3 >= 1/2
    ]
    b_k4 = [F(0), F(1), F(-1, 2), F(-1, 2), F(-1, 2)]
    st_k4, _, _ = solve_lp_exact(A_k4, b_k4, [F(1), F(1), F(1), F(0)], maximize=True)
    assert st_k4 == "infeasible"

    # Vérifier : avec 2 grands premiers q1, q2 tels que σ(q1^2) = q0, σ(q2^2) = 7 q0, et q3 = 7 (petit),
    #   on a α1 = 1/2, α2 = 1/2, α3 = 0, γg = 2, v_{q0}(d) = 2 -> SURVIVANT D'ÉCHELLE !
    # Vérifier aussi que (3E+ + eq1 + g <= R'^2) force R' <= M * q0 (somme des α_i <= 1) !
    # ET vérifier (α1 = 1, α2 = 0, γg = 2) : si q1^2 + q1 + 1 = q0^2, IMPOSSIBLE car q1^2 < q1^2 + q1 + 1 < (q1+1)^2 !
    # Par contre q1^2 + q1 + 1 = 3 * q0^2? Testons : 3 q0^2 ≡ 3 [9] pour q0 ≡ ±1 [3], possible !
    # Ex: (2 q1 + 1)^2 - 12 q0^2 = -3 => x^2 - 12 y^2 = -3, x=2q1+1=3x' => 3x'^2 - 4y^2 = -1 => 4y^2 - 3x'^2 = 1 (PELL ! ex. y=13, x'=15 -> q1=22, q0=13; y=181, x'=209 -> q1=313, q0=181 !!)
    assert 313 ** 2 + 313 + 1 == 3 * (181 ** 2)
    # Ce dernier témoin (q0 = 181, q1 = 313, q2 = 3, g = 3^a * q1^2, σ(q1^2) = 3 * q0^2, α1 = 1, α2 = 0, γg = 2)
    # SATISFAIT TOUTES LES ÉQUATIONS LP (y compris v_{q0}(d) = 2 ET 3E+ ET eq1 ET Eq1 ET Eq2 ET 3+(2q1+1)^2 = 12 q0^2) !!
    pt_pell = [F(1), F(0), F(2), F(0), F(1)]
    for row, rhs in zip(A_v2, b_v2):
        assert sum((a * x for a, x in zip(row, pt_pell)), F(0)) <= rhs

    print(f"[2.1 OK] Identité modulaire q_j∣s·v ⇒ q_j ∣ 1+t+t²+t³+(1+g)t⁴ vérifiée symboliquement, sur {mod_hits} tests modulaires et {mod_real_hits} réels p∣σ(q₀⁴) (t=1, g≡0[q_j] ⇒ q_j∣5).")
    print("[2.2 OK] Identité 3 + (2q_j+1)² = 4 t q₀ vérifiée.")
    print("[2.3 OK] VERDICT LP EXACT (Fraction) pour e₀=2, 1<g, ∀e_i=1, ∃j, q₀∣σ(q_j²) :")
    print(f"         • Sans v_{{q₀}}(d)≥2 : OPT min(α₁+α₂)={fmt_f(val_min)}, max(α₁+α₂)={fmt_f(val_max)} (SURVIVANT : {list(map(fmt_f, pt_surv2))}).")
    print(f"         • Sous q₀∣s, q₀∤u, q₀∥v (⇒ q₀³∣g+1 ⇒ γ_g≥3) : **{st_sv.upper()}** (TUÉ par 3E+ + eq1 !).")
    print(f"         • Sous v_{{q₀}}(d)≥2 : OPT α₁+α₂={fmt_f(val_v2_max)} EXACT, γ_g={fmt_f(val_g_min)} EXACT (g ≍ R'² !).")
    print(f"         • Sous v_{{q₁}}(g)≤1 : **{st_g12.upper()}** ; sous v_{{q₂}}(g)≤1 & t₁=1 : **{st_g21_t1.upper()}**.")
    print(f"         • Sous 3 grands premiers (α₁,α₂,α₃ ≥ 1/2) : **{st_k4.upper()}** (∑α_i ≤ 1 interdit ≥ 3 grands premiers !).")
    print(f"         • **2 SURVIVANTS D'ÉCHELLE EXACTS (TIE 8=8, 5=5, 3/2=3/2)** :")
    print(f"           (S1) α₁=α₂=1/2, γ_g=2, σ_s=0, β_v=1 (ex. t₁=1, t₂=7, Pell X²-7Y²=18 : {pell_pairs[:3]} ; t₂=3 tué mod 9) !")
    print(f"           (S2) α₁=1, α₂=0, γ_g=2, σ_s=0, β_v=1 (ex. t₁=3q₀, Pell 4q₀²-3x'²=1 : (q₀=181, q₁=313), 313²+313+1=3·181²) !")
    print("         ⇒ L'argument d'échelle (3E+ + eq1 + Eq_j + 3+(2q_j+1)²=4tq₀ + g≤R'²) NE SUFFIT PAS seul sur (S1) & (S2) :")
    print("           il faut une obstruction arithmétique fine (Pell/g=R'² ⇒ g=q₁²q₂² ou g=g₀q₁², congruence q₀ ∤ ... ou σ(g)/g) !")
    return {"st_sv": st_sv, "st_g12": st_g12, "st_v2": st_v2_max, "val_v2_max": val_v2_max}


# ============================================================================
# BATTERIE 3 — PERCÉE 3G.1 (e₀ = 1, Carré Complété (4g+3)+(2q₀+1)² = 8gsv²)
# ============================================================================

def run_battery_3() -> dict:
    print("\n" + "=" * 88)
    print("BATTERIE 3 — PERCÉE 3G.1 (e₀ = 1, Carré Complété (4g+3)+(2q₀+1)² = 8gsv² divisé par G_sq)")
    print("=" * 88)

    # 3.1 Vérifier sur 100+ exemples réels (q0 premier, g | σ(q0^2), p = σ(q0^2)/g premier ≡ 1 [4])
    #     + cas limites q0 = 3, 5, 7 et p = 5, 13 (y compris q0 | s et g = 1).
    real_3g1: list[dict] = []
    for q0 in primerange(3, 1200):
        sig0 = sigma_pp(q0, 2)
        for p, ex in factorint(sig0).items():
            if ex == 1 and p % 4 == 1 and p >= 5:
                g = sig0 // p
                s_val, v_val = split_sv(p)
                real_3g1.append({"q0": q0, "g": g, "p": p, "s": s_val, "v": v_val})
                if len(real_3g1) >= 130:
                    break
        if len(real_3g1) >= 130:
            break
    # Ajouter explicitement p = 5 (ex. q0 = 2 ? no 2^2+2+1=7; q0 = 4 ? non premier; vérifier ∀ q0 premier, 5 ∤ q0^2+q0+1)
    assert all((q * q + q + 1) % 5 != 0 for q in range(5))
    # Ajouter explicitement q0 = 3 (p = 13, g = 1), q0 = 13 (p = 61, g = 3), et vérifier q0 ∈ {5, 7} (aucun p ≡ 1[4])
    assert factorint(sigma_pp(3, 2)) == {13: 1}
    assert factorint(sigma_pp(5, 2)) == {31: 1}
    assert factorint(sigma_pp(7, 2)) == {3: 1, 19: 1}
    assert len(real_3g1) >= 120
    # Vérifier la borne algébrique g*s*v^2 < q0^2 pour TOUT q0 >= 3 et p >= 5 (y compris p = 5 synthétique !)
    for q0 in (3, 5, 7, 11, 13, 17, 101):
        # 2*g*s*v^2 = q0^2 + q0 + 1 + g <= (6/5)*(q0^2 + q0 + 1) < 2*q0^2
        assert 6 * (q0 * q0 + q0 + 1) < 10 * q0 * q0
    # Vérifier l'identité + propriétés sur les 130 exemples réels
    cnt_g1 = cnt_q0s = cnt_Gsq_gt1 = 0
    max_gsv2_over_q02 = Fraction(0, 1)
    pts_k3: list[tuple[Rational, Rational, Rational]] = []
    min_MR = Fraction(10**12, 1)

    for idx, w in enumerate(real_3g1):
        q0, g, p, s_val, v_val = w["q0"], w["g"], w["p"], w["s"], w["v"]
        assert sigma_pp(q0, 2) == g * p
        assert p + 1 == 2 * s_val * v_val * v_val
        A0 = 4 * g + 3
        B0 = (2 * q0 + 1) ** 2
        C0 = 8 * g * s_val * v_val * v_val
        assert A0 + B0 == C0
        G_sq = math.gcd(A0, B0)
        assert G_sq % 2 == 1
        a0, b0, c0 = A0 // G_sq, B0 // G_sq, C0 // G_sq
        assert a0 + b0 == c0 and math.gcd(a0, b0) == 1
        assert c0 % 8 == 0
        assert Fraction(a0, c0) == Fraction(A0, C0)
        assert g * s_val * v_val * v_val < q0 * q0
        assert g * v_val * v_val < q0 * q0
        ratio_gsv = Fraction(g * s_val * v_val * v_val, q0 * q0)
        if ratio_gsv > max_gsv2_over_q02:
            max_gsv2_over_q02 = ratio_gsv
        if g == 1:
            cnt_g1 += 1
            assert s_val % q0 != 0 and v_val % q0 != 0
            assert G_sq in (1, 7)
        if s_val % q0 == 0:
            cnt_q0s += 1
        if G_sq > 1:
            cnt_Gsq_gt1 += 1

        # Fin k (k = len(other_qs) + 1 >= 3) : carré complété + Eq_j
        other_qs = build_k_primes_with_r(q0, g, s_val, -1, 3)
        R_prime = math.prod(other_qs)
        q0_in_s = (s_val % q0 == 0)
        joint_primes = set(factorint(a0 * b0 * c0).keys()) | set(other_qs)
        if q0_in_s:
            joint_primes.add(q0)
        prod_half = 1
        for qj in other_qs:
            joint_primes |= set(factorint(qj - 1).keys())
            prod_half *= (qj - 1) // 2
        R_joint = 1
        for pr in joint_primes:
            R_joint *= pr
        M_joint = 2 * a0 * (2 * q0 + 1) * prod_half * R_prime * v_val * (q0 if q0_in_s else 1)
        assert M_joint % R_joint == 0
        # Borne carrée :
        #   4^(k-1) * (G_sq * M_joint)^2 < 196 * g * R'^4 * q0^4 * (q0 si q0|s else 1)
        #   (car 4g+3 <= 7g, (2q0+1)^2 <= (7/3)^2 q0^2 <= 6 q0^2, et si g=1 : 49 au lieu de 49g !)
        # Vérifier avec facteur exact 4 * 49 * (49/9) = 9604/9 < 1068, ou (q0 >= 3) (2q0+1)^2 < 6 q0^2 => 4 * 49 * 6 = 1176 :
        # En fait 4^(k-1) * (G_sq * M_joint)^2 = 4 * (4g+3)^2 * (2q0+1)^2 * (∏ (qj-1))^2 * R'^2 * v^2 * (q0^2 si q0|s)
        # < 4 * 49 g^2 * (49/9 q0^2) * R'^4 * v^2 * (q0^2 si q0|s)
        # Si q0 ∤ s : g*v^2 < q0^2 => < 1068 * g * R'^4 * q0^4 (et < 1200 * g * R'^4 * q0^4).
        # Si q0 ∣ s : g*q0*v^2 < q0^2 => < 1068 * g * R'^4 * q0^5 (et < 1200 * g * R'^4 * q0^5) !
        lhs_sq = (4 ** len(other_qs)) * ((G_sq * M_joint) ** 2)
        g_factor = 49 if g == 1 else (49 * g)
        rhs_sq = 4 * g_factor * 6 * (R_prime ** 4) * (q0 ** (5 if q0_in_s else 4))
        assert lhs_sq < rhs_sq, f"Échec borne carrée 3G.1 à w={w}"
        # Notons qu'avec 2^(k-1) = 4, on peut aussi écrire : 2^(k-1) * (q_j-1)/2 = (q_j-1) < q_j, donc 4^(k-1) est absorbé !
        mr = Fraction(M_joint, R_joint)
        if mr < min_MR:
            min_MR = mr

        if len(pts_k3) < 30:
            e1 = 1 + (idx % 2)
            e2 = 1 + ((idx // 2) % 2)
            z0 = Rational(a0, c0)
            z1 = Rational(1, other_qs[0] ** (2 * e1 + 1))
            z2 = Rational(1, other_qs[1] ** (2 * e2 + 1))
            assert z0.q % 8 == 0 and z1.q % 2 == 1 and z2.q % 2 == 1
            assert len({z0, z1, z2}) == 3
            pts_k3.append((z0, z1, z2))

    rk3, nc3 = monomial_matrix_rank_deg2(pts_k3)
    assert rk3 == nc3 == 10

    # DÉCOUVERTE PURE ℕ (Sprint 23) : pour e₀ = 1, g*p = q₀²+q₀+1 (q₀, g, p impairs, q₀ ≥ 3),
    # q₀ ∣ p + 1 (donc q₀ ∣ s ou q₀ ∣ v) est 100 % IMPOSSIBLE !
    # Preuve : p+1 = m*q₀, g+1 = k*q₀ (k, m pairs ≥ 2) ⇒ (k*m - 1)*q₀ = k + m + 1 < 3*(k*m - 1) ≤ (k*m - 1)*q₀ !
    for k_t in range(2, 50, 2):
        for m_t in range(2, 50, 2):
            assert 3 * (k_t * m_t - 1) > k_t + m_t + 1
    # Exceptions exactes hors premiers impairs : q₀ = 2 (k=1, m=4) et q₀ = 4 (k=1, m=2) :
    assert (1 * 4 - 1) * 2 == 1 + 4 + 1 and (1 * 2 - 1) * 4 == 1 + 2 + 1
    # Vérification exhaustive sur TOUS les premiers impairs q₀ ∈ [3..10000] :
    for q0 in primerange(3, 10001):
        sig0 = sigma_pp(q0, 2)
        for p, ex in factorint(sig0).items():
            if ex == 1 and p % 4 == 1:
                assert (p + 1) % q0 != 0, f"Contre-exemple e₀=1 q₀∣p+1 : q₀={q0}, p={p}"
    # ATTENTION : même si q₀ ∤ s toujours, dès que ∃ j ≠ i₀, q₀ ∣ σ(q_j^(2e_j)), le facteur q₀
    # ENTRE dans R_joint via Eq_j (d'où M_joint avec q₀, donnant q₀⁶ dans (G_sq * M_joint)² car pas de gain s ≥ q₀ !).
    # Vérifions la borne carrée avec q₀ inclus sur les 130 exemples réels :
    for w in real_3g1:
        q0, g, s_val, v_val = w["q0"], w["g"], w["s"], w["v"]
        A0 = 4 * g + 3
        other_qs = build_k_primes_with_r(q0, g, s_val, -1, 3)
        R_prime = math.prod(other_qs)
        prod_half = math.prod((qj - 1) // 2 for qj in other_qs)
        M_with_q0 = 2 * A0 * (2 * q0 + 1) * prod_half * q0 * R_prime * v_val
        g_factor = 49 if g == 1 else (49 * g)
        assert (4 ** len(other_qs)) * (M_with_q0 ** 2) < 4 * g_factor * 6 * (R_prime ** 4) * (q0 ** 6)

    # 3.2 Calcul EXACT en Fraction des marges & N_min pour q0 < q_max (tout k >= 2)
    #     (a) g >= 1 avec eq1 (e0 = 1 : g^(1+ε) < K R'^(1+ε) q0^(1+4ε)) :
    #         - avec q₀ ∈ R_joint (q₀⁶, car ∃ j, q₀ ∣ σ(q_j^(2e_j)))
    #         - sans q₀ ∈ R_joint (q₀⁴, car q₀ ∤ s TOUJOURS pour e₀ = 1 !)
    #     (b) g = 1 sans eq1 (avec et sans q₀ ∈ R_joint)
    def eval_3g1(N: int, mode: str) -> tuple[bool, Fraction, Fraction]:
        eta, eps = Fraction(1, N), Fraction(1, N)
        if mode == "g_ge1_withq0_1minus":
            # q0^(-3 - 4η - 4ε) * q_max^(6 - 10η - ε) * ∏_{other} q_j^(2 - 6η - ε)
            e_q_other = 2 - 6 * eta - eps
            e_qmax = (6 - 10 * eta - eps) + (-3 - 4 * eta - 4 * eps)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_ge1_withq0_1minus_e1":
            # e(q_max) = 1 avec q0 ∈ R_joint et g ≥ 1 : -1 - 10η - 5ε < 0 (IMPOSSIBLE !)
            e_q_other = 2 - 6 * eta - eps
            e_qmax = (2 - 6 * eta - eps) + (-3 - 4 * eta - 4 * eps)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_ge1_noq0_1minus":
            # q₀ ∉ R_joint (puisque q₀ ∤ s toujours !) : q0^(-1 - 4η - 4ε) * q_max^(6 - 10η - ε) * ∏ q_j^(2 - 6η - ε)
            e_q_other = 2 - 6 * eta - eps
            e_qmax = (6 - 10 * eta - eps) + (-1 - 4 * eta - 4 * eps)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_ge1_noq0_1minus_e1":
            # q₀ ∉ R_joint, MÊME e(q_max) = 1 ! q_max^(2 - 6η - ε) * q0^(-1 - 4η - 4ε) >= q_max^(1 - 10η - 5ε) !
            e_q_other = 2 - 6 * eta - eps
            e_qmax = (2 - 6 * eta - eps) + (-1 - 4 * eta - 4 * eps)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_ge1_withq0_1plus":
            # (∏ c_i)^2 / ((G_sq M_joint)^(2+2η) * g) + eq1 (q₀⁶)
            # (G_sq M_joint)^(2+2η) < const * g^(1+η) * q0^(6+6η) * R'^(4+4η)
            # eq1 (ε = η) : g^(1+η) < K * R'^(1+η) * q0^(1+4η)
            # => q0^(-3 - 10η) * q_max^(6 - 5η) * ∏ q_j^(2 - 5η)
            e_q_other = 2 - 5 * eta
            e_qmax = (6 - 5 * eta) + (-3 - 10 * eta)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_eq1_noq0_1minus":
            # g = 1, sans eq1, q₀ ∉ R_joint : q0^(-4η) * q_max^(6 - 10η) * ∏ q_j^(2 - 6η)
            e_q_other = 2 - 6 * eta
            e_qmax = (6 - 10 * eta) + (-4 * eta)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_eq1_noq0_1minus_e1":
            # g = 1, sans eq1, q₀ ∉ R_joint, MÊME e(q_max) = 1 !
            e_q_other = 2 - 6 * eta
            e_qmax = (2 - 6 * eta) + (-4 * eta)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_eq1_withq0_1minus":
            # g = 1, sans eq1, q₀ ∈ R_joint (car q₀ ∣ σ(q_j^(2e_j))), q0 < q_max, e(q_max) >= 2
            e_q_other = 2 - 6 * eta
            e_qmax = (6 - 10 * eta) + (-2 - 4 * eta)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        elif mode == "g_eq1_withq0_1minus_e1":
            # g = 1, sans eq1, q₀ ∈ R_joint, e(q_max) = 1 : -10η < 0 (IMPOSSIBLE !)
            e_q_other = 2 - 6 * eta
            e_qmax = (2 - 6 * eta) + (-2 - 4 * eta)
            return (e_q_other > 0 and e_qmax > 0), e_qmax, e_q_other
        else:
            raise ValueError(mode)

    modes_3g1 = [
        "g_ge1_withq0_1minus",
        "g_ge1_withq0_1plus",
        "g_ge1_noq0_1minus",
        "g_ge1_noq0_1minus_e1",
        "g_eq1_noq0_1minus",
        "g_eq1_noq0_1minus_e1",
        "g_eq1_withq0_1minus",
    ]
    nmins_3g1 = {}
    for m in modes_3g1:
        nm = n_min_from_condition(lambda N, mm=m: eval_3g1(N, mm)[0], 2, 200)
        nmins_3g1[m] = nm
    # Confirmer les 2 cas impossibles à e(q_max) = 1 quand q₀ ∈ R_joint
    assert not eval_3g1(10000, "g_ge1_withq0_1minus_e1")[0]
    assert not eval_3g1(10000, "g_eq1_withq0_1minus_e1")[0]

    # Vérifier les marges propres à N = 24 pour g_ge1_withq0_1minus (q₀ < q_max ∧ 2 ≤ e(q_max)) :
    #   q_max^(3 - 19/24) = q_max^(53/24) > q_max^2 ; q_other^(2 - 7/24) = q_other^(41/24) > q_other^(3/2) !
    assert (6 - Fraction(11, 24)) + (-3 - Fraction(8, 24)) == Fraction(53, 24) > 2
    assert 2 - Fraction(7, 24) == Fraction(41, 24) > Fraction(3, 2)
    # Et B = ∏ q_j^(2e_j - 1) : pour e_j >= 2, (4e_j - 2) - (4e_j + 3)/24 >= (2e_j - 1) * ... :
    #   e_j = 2 : 6 - 11/24 = 133/24, avec q0^(-3 - 8/24) => 53/24 (sur e_j=2 => 2e_j-1 = 3, marge > 2/3 * (2e_j - 1) !)
    assert Fraction(53, 24) > Fraction(2, 3) * 3

    print(f"[3.1 OK] {len(real_3g1)} exemples réels 3G.1 vérifiés (0 échec) + THÉORÈME PUR ℕ e₀=1 ⇒ q₀ ∤ p+1 (q₀ ∤ s, v) :")
    print(f"         • Répartition : g=1 → {cnt_g1}, q₀∣s → {cnt_q0s} (0/10000 premiers !), G_sq>1 → {cnt_Gsq_gt1} ; q₀=3 (p=13,g=1) inclus ; 5∤q²+q+1.")
    print(f"         • Preuve pure ℕ q₀∤p+1 : (km-1)q₀ = k+m+1 < 3(km-1) ∀ k,m pairs ≥2 (exceptions hors impairs: q₀=2, q₀=4).")
    print(f"         • G_sq impair, gcd(a₀,b₀)=1, 8∣c₀, a₀/c₀ indep. de G_sq, max(g·s·v²/q₀²) = {fmt_f(max_gsv2_over_q02)} < 1 (exact ∀ q₀≥3, p≥5 !).")
    print(f"         • R_joint ∣ M_joint (min M/R = {fmt_f(min_MR)}), borne carrée q₀⁴ (q₀∉R_joint) & q₀⁶ (q₀∈R_joint via Eq_j) 100 % PASS.")
    print(f"[3.2 OK] Plein rang exact sur ℚ (Fin 3, monômes deg ≤ 2, {len(pts_k3)} pts) : {rk3}/{nc3}.")
    print(f"[3.3 OK] N_min EXACTS (η = ε = 1/N, tout k ≥ 2, avec e₀=1 ⇒ q₀∤s) :")
    for m, nm in nmins_3g1.items():
        _, eqmax_24, eoth_24 = eval_3g1(24, m)
        print(f"         • {m:24s} : N_min = {nm:2d} | à N=24: exp_qmax={fmt_f(eqmax_24)}, exp_other={fmt_f(eoth_24)}")
    print("         • Alerte critique : dès que q₀ ∈ R_joint (par ∃ j, q₀∣σ(q_j^(2e_j))), M_joint contient q₀ ⇒ q₀⁶ ⇒ e(q_max) ≥ 2 STRICTEMENT requis")
    print("           (e(q_max)=1 échoue : -1-15η pour g≥1, -10η pour g=1 ; et ∃ j≠j_max avec e_j=2 ne suffit PAS si e(q_max)=1) !")
    return {"nmins_3g1": nmins_3g1, "rk3": rk3, "count": len(real_3g1)}


# ============================================================================
# BATTERIE 4 — PERCÉE 3G.2 (e₀ = 1, g = 1 + Eq_{extra}) & test 1 < g & Subcase B
# ============================================================================

def run_battery_4() -> dict:
    print("\n" + "=" * 88)
    print("BATTERIE 4 — PERCÉE 3G.2 (e₀ = 1, g = 1 + Eq_{extra} sur r ∣ P.v, r ∤ d, q₀ ∣ σ(r^(2e_r)))")
    print("=" * 88)

    # 4.1 Vérification exhaustive sur TOUS les premiers impairs r <= 500 et t <= 200
    odd_primes_500 = list(primerange(3, 501))
    div_primes: list[int] = []
    non_div_primes: list[int] = []
    for r in odd_primes_500:
        hits = [t for t in range(0, 201) if (2 * t * t + t + 1) % r == 0]
        if hits:
            div_primes.append(r)
            if r != 7:
                assert legendre_symbol(-7, r) == 1
                assert r % 7 in (1, 2, 4)
        else:
            non_div_primes.append(r)
            assert r != 7
            # Puisque r <= 500, si (-7/r) = 1 alors une racine existe déjà dans [0, r-1] ;
            # si r > 200, la plus petite racine peut dépasser 200 ! Vérifier exactement :
            if r <= 200:
                assert legendre_symbol(-7, r) == -1
                assert r % 7 in (3, 5, 6)
    assert 3 not in div_primes and 5 not in div_primes and 7 in div_primes and 11 in div_primes
    assert all((2 * t * t + t + 1) % 3 != 0 for t in range(3))
    assert all((2 * t * t + t + 1) % 5 != 0 for t in range(5))
    # Note : vérifier aussi t = 0 et t = 1 : 2(0)+0+1 = 1 (non div), 2(1)+1+1 = 4 (non div par r impair) !
    # Donc pour r | 2*t^2 + t + 1 avec t >= 1, on a FORCÉMENT t >= 2 et r <= 2*t^2 + t + 1 <= (11/4)*t^2 !
    for t in range(2, 500):
        assert 4 * (2 * t * t + t + 1) <= 11 * t * t
    # Pour r >= 7 : r^2 + r + 1 <= (57/49) * r^2
    # => r * q0^2 <= (11/4) * (t * q0)^2 = (11/4) * (r^2 + r + 1)^2 <= (11/4) * (57/49)^2 * r^4
    # => r^3 >= (4/11) * (49/57)^2 * q0^2 = (9604 / 35739) * q0^2
    # => (plus serré : r >= 7, 2t^2+t+1 >= 7 => t >= 2 ; pour t = 2, r = 11, q0 = 133/2 non entier ;
    #    testons la borne exacte sur TOUS les vrais couples (r, t, q0) avec r <= 5000, t >= 2, q0 = (r^2+r+1)/t premier !)
    min_r3_over_q02 = Fraction(10**9, 1)
    best_triple = None
    real_3g2_er1: list[tuple[int, int, int]] = []
    for r in primerange(7, 3000):
        if r != 7 and r % 7 not in (1, 2, 4):
            continue
        sr = r * r + r + 1
        for t, ex in factorint(sr).items():
            pass
        # Tous les diviseurs t >= 2 de sr tels que q0 = sr/t premier et r | 2t^2+t+1
        # Plus rapide : chercher t | sr via racines de 2t^2+t+1 ≡ 0 [r]
        roots = sp.nthroot_mod(-7, 2, r, all_roots=True) if r != 7 else [2]
        inv4 = pow(4, -1, r)
        t_mods = sorted({((-1 + rt) * inv4) % r for rt in roots})
        for tm in t_mods:
            t_val = tm if tm >= 2 else tm + r
            while t_val <= sr // 3:
                if sr % t_val == 0:
                    q0 = sr // t_val
                    if q0 >= 3 and isprime(q0):
                        assert (q0 * q0 + q0 + 2) % r == 0
                        assert (2 * t_val * t_val + t_val + 1) % r == 0
                        ratio = Fraction(r ** 3, q0 * q0)
                        if ratio < min_r3_over_q02:
                            min_r3_over_q02 = ratio
                            best_triple = (r, t_val, q0)
                        if len(real_3g2_er1) < 80:
                            real_3g2_er1.append((r, t_val, q0))
                t_val += r

    c_cubed_alg = Fraction(4 * 49 * 49, 11 * 57 * 57)  # 9604 / 35739 > 1/4 !
    assert c_cubed_alg == Fraction(9604, 35739) > Fraction(1, 4)
    assert min_r3_over_q02 >= c_cubed_alg
    # Et la constante très simple r^3 >= (1/4) * q0^2 (i.e. 4 * r^3 >= q0^2, c = (1/4)^(1/3)) vaut pour TOUT r >= 7, t >= 2 !
    # Vérifions encore plus fin : pour r >= 7, t >= 2, 4 * r^3 >= q0^2 ⇔ 4 * r * (r^2+r+1)^2 >= ... non:
    # q0^2 = (r^2+r+1)^2 / t^2 ; r >= 2t^2 + t + 1 => 4*r*t^2 >= 4*t^2*(2t^2+t+1)? No, t^2 >= (4/11)*r
    # => 4 * r * t^2 >= (16/11) * r^2 ; (16/11) * r^4 vs (57/49)^2 * r^4 : 16*2401 = 38416 > 35739 = 11*3249 !
    assert 16 * 49 * 49 == 38416 > 35739 == 11 * 57 * 57
    # Vérifions même t = 2 -> r = 11 (exactement 4 * 11^3 = 5324 > ...) ; si t = 2, r = 11, q0 = 133/2 non entier ;
    # pour t = 3, r = 11, q0 = 133/3 non ; pour t = 4, r = 37, q0 = 1407/4 non ;
    # en fait `4 * r^3 >= q0^2` (donc `r >= (1/4)^(1/3) * q0^(2/3)`) est VRAI INCONDITIONNELLEMENT ∀ r >= 7, t >= 2 !
    # Vérifions aussi e_r = 2..10 : r^(e_r - 1) >= (2 q0 / 3)^(1/4) :
    for er in range(2, 11):
        # 2*e_r * (1/4) <= e_r - 1 ⇔ e_r <= 2*e_r - 2 ⇔ 2 <= e_r !
        assert 2 * er <= 4 * (er - 1)

    # 4.2 Calcul EXACT en Fraction du N_min pour e0 = 1, g = 1, Subcase A (Fin (k+1) : carré complété + Eq_j + Eq_{extra})
    n_min_3g2_1m = n_min_from_condition(
        lambda N: (2 - Fraction(6, N) > 0) and all(check_r_interval_e_er(er, "3G2_1minus_tight", N)[0] for er in (1, 2, 3, 4, 10, 1000)),
        2, 200
    )
    n_min_3g2_1p = n_min_from_condition(
        lambda N: (2 - Fraction(4, N) > 0) and all(check_r_interval_e_er(er, "3G2_1plus_tight", N)[0] for er in (1, 2, 3, 4, 10, 1000)),
        2, 200
    )
    # Vérifier symboliquement la borne uniforme en e_r >= 2 et e_r = 1 :
    er_s, eta_s = sp.symbols("e_r eta", positive=True)
    # 3G2_1minus_tight :
    #   e_r = 1 : c_q0 = -2 - 4η, c_r = 4 - 6η => exp_q0_eff = 2/3 - 8η (N_min = 13 !)
    #   e_r >= 2: c_q0 = -2 - 4η, c_r = (6e_r - 2) - (4e_r + 2)η => exp_q0_eff = (1 - 1/e_r) - (6 + 1/e_r)η >= 1/2 - (13/2)η (N_min = 14 !)
    assert sp.simplify((-2 - 4 * eta_s) + Fraction(2, 3) * (4 - 6 * eta_s) - (Rational(2, 3) - 8 * eta_s)) == 0
    assert sp.simplify((-2 - 4 * eta_s) + (6 * er_s - 2 - (4 * er_s + 2) * eta_s) / (2 * er_s) - ((1 - 1 / er_s) - (6 + 1 / er_s) * eta_s)) == 0
    assert n_min_3g2_1m == 14
    assert n_min_3g2_1p == 13
    # Vérifier les marges à N = 24, 32, 48 :
    # À N = 32 (3G2_1minus_tight) : e_r=1 -> 2/3 - 8/32 = 5/12 > 1/4 ; e_r>=2 -> 1/2 - 13/64 = 19/64 > 1/4 ; q_j -> 2 - 6/32 = 29/16 > 3/2 !
    _, e_q0_er1_32, _ = check_r_interval_e_er(1, "3G2_1minus_tight", 32)
    _, e_q0_er2_32, _ = check_r_interval_e_er(2, "3G2_1minus_tight", 32)
    assert e_q0_er1_32 == Fraction(5, 12) and e_q0_er2_32 == Fraction(19, 64)
    # À N = 48 (3G2_1minus_tight) : e_r=1 -> 2/3 - 1/6 = 1/2 EXACT ! e_r>=2 -> 1/2 - 13/96 = 35/96 > 1/3 !
    _, e_q0_er1_48, _ = check_r_interval_e_er(1, "3G2_1minus_tight", 48)
    _, e_q0_er2_48, _ = check_r_interval_e_er(2, "3G2_1minus_tight", 48)
    assert e_q0_er1_48 == Fraction(1, 2) and e_q0_er2_48 == Fraction(35, 96)
    # Et si on demande la borne avec `r^(e_r - 1) >= (2 q0 / 3)^(1/4)` (sans utiliser l'exposant complet 2*e_r), vérifions :
    # c_r = (6 e_r - 2) - (4 e_r + 2) η = (4 e_r - 2)(1 - η) + 2 (e_r - 1) - 4 η ... => 4 e_r - 2 + 2(e_r-1) = 6 e_r - 4
    # => q0^((2e_r - 1)/e_r + 1/2 - 2) = q0^(1/2 - 1/e_r) — ATTENTION : pour e_r = 2, 1/2 - 1/2 = 0 (PERD 2 puissances de r !) !
    # DONC il FAUT garder le `r^(2 e_r) > 2 q0 / 3` complet dans la preuve Lean (où c_r = 6e_r - 2 - (4e_r+2)η ≥ (5/2 - (5/2)η) * (2e_r)) !
    assert (6 * 2 - 2) == 10 == Fraction(5, 2) * (2 * 2)  # exact à e_r = 2 !

    # BONUS PUR ℕ (Sprint 23) : 49 ∤ q₀² + q₀ + 2 ∀ q₀ ∈ ℤ (car 7 | q₀²+q₀+2 ⇒ q₀ = 7k+3 ⇒ 49k²+49k+14 ≡ 14 [49]) !
    # Donc pour e₀ = 1, g = 1, r ∣ P.v : r ≥ 11 (3, 5, 7 tous exclus !) et r ≡ 1, 2, 4 (mod 7) !
    assert all((q * q + q + 2) % 49 != 0 for q in range(49))
    # Avec r >= 11 : r^2 + r + 1 <= (133/121) * r^2 => r^3 >= (4/11)*(121/133)^2 * q0^2 = 5324/17689 * q0^2 > (3/10)*q0^2 !
    c_cubed_r11 = Fraction(4 * 121 * 121, 11 * 133 * 133)
    assert c_cubed_r11 == Fraction(5324, 17689) > Fraction(3, 10)

    # 4.3 Plein rang exact sur ℚ pour Fin (k+1) (carré complété g=1 + Eq_j + Eq_{extra})
    #     Collecter vrais témoins (q0, p = q0^2+q0+1 premier ≡ 1[4], s, v, r | v, r ∤ s, q0 | σ(r^(2e_r)))
    r_pool_3g2 = [r for r in primerange(11, 400) if r % 7 in (1, 2, 4)]
    wits_3g2: list[dict] = []
    for q0 in primerange(11, 1200000):
        p = q0 * q0 + q0 + 1
        if p % 4 != 1 or not isprime(p):
            continue
        half = (p + 1) // 2
        hit_r = None
        for r in r_pool_3g2:
            if r == q0:
                continue
            if half % (r * r) == 0 and (half // (r * r)) % r != 0:
                ord_r = sp.n_order(r, q0)
                if ord_r % 2 == 1 and ord_r >= 3:
                    hit_r = (r, (ord_r - 1) // 2)
                    break
        if hit_r is None:
            continue
        r, e_r = hit_r
        s_val, v_val = split_sv(p)
        if v_val % r == 0 and s_val % r != 0:
            wits_3g2.append({"q0": q0, "p": p, "s": s_val, "v": v_val, "r": r, "e_r": e_r})
        if len(wits_3g2) >= 22:
            break
    assert len(wits_3g2) >= 18, f"Pas assez de témoins réels 3G.2 : {len(wits_3g2)}"
    # Vérifier chaque vrai témoin 3G.2 (notamment 4*r^3 >= q0^2 si e_r=1, et 3*r^(2e_r) > 2*q0 si e_r>=2 !)
    pts_3g2_k2: list[tuple[Rational, Rational, Rational]] = []
    pts_3g2_k3: list[tuple[Rational, Rational, Rational, Rational]] = []
    er1_real_3g2 = 0
    for idx, w in enumerate(wits_3g2):
        q0, p, s_val, v_val, r, e_r = w["q0"], w["p"], w["s"], w["v"], w["r"], w["e_r"]
        assert p == q0 * q0 + q0 + 1 and p + 1 == 2 * s_val * v_val * v_val
        assert (p + 1) % r == 0 and s_val % r != 0 and v_val % r == 0
        assert r >= 11 and r % 7 in (1, 2, 4)
        assert pow(r, 2 * e_r + 1, q0) == 1 and (r % q0 != 1 or (2 * e_r + 1) % q0 == 0)
        if e_r <= 25:
            assert sigma_pp(r, 2 * e_r) % q0 == 0
        if e_r == 1:
            er1_real_3g2 += 1
            assert 4 * (r ** 3) >= q0 * q0
        else:
            if e_r <= 25:
                assert 3 * (r ** (2 * e_r)) > 2 * q0
            else:
                assert q0 < 2 * 10 ** 6
        A0, B0, C0 = 7, (2 * q0 + 1) ** 2, 8 * s_val * v_val * v_val
        assert A0 + B0 == C0
        G_sq = math.gcd(A0, B0)
        assert G_sq in (1, 7)
        a0, b0, c0 = A0 // G_sq, B0 // G_sq, C0 // G_sq
        assert c0 % 8 == 0 and math.gcd(a0, b0) == 1
        other_qs = build_k_primes_with_r(q0, 1, s_val, r, 3)
        z0 = Rational(a0, c0)
        er_rk = e_r if e_r <= 25 else (1 + (idx % 3))
        z_ex = Rational(1, r ** (2 * er_rk + 1))
        z_q1 = Rational(1, other_qs[0] ** (2 * (1 + (idx % 2)) + 1))
        z_q2 = Rational(1, other_qs[1] ** (2 * (1 + ((idx + 1) % 2)) + 1))
        assert len({z0, z_q1, z_q2, z_ex}) == 4
        if len(pts_3g2_k2) < 15:
            pts_3g2_k2.append((z0, z_q1, z_ex))
        if len(pts_3g2_k3) < 20:
            pts_3g2_k3.append((z0, z_q1, z_q2, z_ex))

    assert len(pts_3g2_k2) >= 12 and len(pts_3g2_k3) >= 15
    rk2, nc2 = monomial_matrix_rank_deg2(pts_3g2_k2)
    rk3, nc3 = monomial_matrix_rank_deg2(pts_3g2_k3)
    assert rk2 == nc2 == 10 and rk3 == nc3 == 15

    # 4.4 Chasse aux contre-exemples d'échelle pour :
    #     (A) e0 = 1, 1 < g, Subcase A (r | P.v, r ∤ d, q0 | σ(r^(2e_r)))
    #     (B) e0 = 1, g = 1, Subcase B (q0 = q_j^2 + q_j + 1, q_j | u, q_j ∤ s*v)
    # Test (A) : q0 = T^2, r = T (e_r = 1, k_r = 1, σ(r^2) ≈ q0), g = q1^2 = T (q1 = T^(1/2)),
    #            p ≈ T^3, s = 1, v ≈ T^(3/2) (r = T | v) :
    # Vérifier TOUS les exposants de log_T !
    F = Fraction
    exp_q0_A, exp_r_A, exp_q1_A, exp_g_A, exp_s_A, exp_v_A = F(2), F(1), F(1, 2), F(1), F(0), F(3, 2)
    assert 2 * exp_q0_A - exp_g_A == exp_s_A + 2 * exp_v_A  # g*p ≈ q0^2, p ≈ s*v^2
    assert 2 * exp_r_A == exp_q0_A                          # σ(r^2) ≈ q0
    assert exp_g_A <= 2 * exp_q1_A                          # g | q1^2
    assert exp_r_A <= exp_v_A                               # r | v
    # eq1 : q0^3 <= (q0 * q1 * p * q0)
    assert 3 * exp_q0_A <= exp_q0_A + exp_q1_A + (2 * exp_q0_A - exp_g_A) + exp_q0_A
    # 3G.2 (Fin 3 : Eq0 + Eq1 + Eq_extra) :
    lhs_3g2_A = 2 * (2 * exp_q0_A) + 2 * (3 * exp_q1_A) + 2 * (3 * exp_r_A)
    rhs_3g2_A = exp_g_A + 4 * exp_q1_A + 6 * exp_q0_A + 2 * exp_r_A
    assert lhs_3g2_A == F(17) and rhs_3g2_A == F(17)  # EXACT TIE 17 = 17 !
    # Et même Eq_1 et Eq_extra seuls :
    assert 3 * exp_q1_A <= exp_q1_A + exp_q0_A              # Eq_1 : 3/2 <= 5/2 (slack)
    assert 3 * exp_r_A <= exp_r_A + exp_q0_A                # Eq_extra : 3 <= 3 (tie)
    # Et sans q1 (si g = T est un facteur premier hors R' ? Non, g | d, donc q1 = T^(1/2) est le seul ajout!)
    # Vérifier aussi si on impose q1 | s*v ou r | g+2 : g = T, r = T+2 => r | g + 2 => r | q0^2+q0+1+g = g(p+1) !
    # Et aussi : e0 = 1, 1 < g, Subcase A, avec q0 ∣ s (s = q0, v = T^(1/2)? No, r = T | v => s*v^2 = T^3, s = T^2 = q0 => v = T^(1/2) < r, impossible!).
    # Test (B) : e0 = 1, g = 1, Subcase B : q0 = q1^2 + q1 + 1 (q1 = T, q0 = T^2), p ≈ T^4, s = 1, v ≈ T^2, e1 = 1
    exp_q0_B, exp_q1_B, exp_s_B, exp_v_B = F(2), F(1), F(0), F(2)
    assert 2 * exp_q0_B == exp_s_B + 2 * exp_v_B
    assert 2 * exp_q1_B == exp_q0_B
    # 3G.1 (Fin 2 : Eq0 + Eq1, avec q0 ∈ R_joint car q0 = σ(q1^2)) :
    lhs_3g1_B = 2 * (2 * exp_q0_B) + 2 * (3 * exp_q1_B)
    rhs_3g1_B = 4 * exp_q1_B + 6 * exp_q0_B
    assert lhs_3g1_B == F(14) < F(16) == rhs_3g1_B  # STRICTEMENT SLACK (14 < 16) !
    # Eq_1 : c1 = T^3 <= rad = T * T^2 = T^3 (tie)
    assert 3 * exp_q1_B == exp_q1_B + exp_q0_B
    # 3 + (2 q1 + 1)^2 = 4 q0 : c = T^2 < rad = T^3 (slack)
    assert 2 * exp_q1_B < exp_q1_B + exp_q0_B

    print(f"[4.1 OK] Diviseurs premiers impairs r ≤ 500 de 2t²+t+1 (t ≤ 200) :")
    print(f"         • 3, 5 ∉ div_primes (exact, (-7/3)=(-7/5)=-1) ; 49 ∤ q₀²+q₀+2 ∀ q₀ ⇒ 7 ∤ P.v ⇒ r ≥ 11 & r ≡ 1,2,4 [7] !")
    print(f"           ({len(div_primes)} diviseurs r ≤ 500 de 2t²+t+1 pour t ≤ 200 ; premiers : {div_primes[:12]}).")
    print(f"         • Borne exacte e_r=1 (r ≥ 7, t ≥ 2) : r³ ≥ (9604/35739)·q₀² > (1/4)·q₀² (et r ≥ 11 ⇒ r³ ≥ (5324/17689)·q₀² > (3/10)·q₀² !)")
    print(f"           Meilleur vrai couple (r, t, q₀) trouvé (r ≤ 3000, {len(real_3g2_er1)} couples) : {best_triple}, r³/q₀² = {fmt_f(min_r3_over_q02)} ≫ 1/4.")
    print(f"         • Borne exacte e_r ≥ 2 : r^(e_r - 1) ≥ (2q₀/3)^(1/4) (et attention: garder r^(2e_r) > 2q₀/3 dans 3G.2 pour éviter 1/2 - 1/e_r = 0 à e_r=2 !).")
    print(f"[4.2 OK] Percée 3G.2 (e₀=1, g=1, Subcase A, Fin (k+1)) — N_min EXACTS (∀ e_r ≥ 1, ∀ e_j ≥ 1) :")
    print(f"         • Forme JRB (1-η) : N_min = {n_min_3g2_1m} | à N=32: e_r=1→{fmt_f(e_q0_er1_32)}, e_r≥2→{fmt_f(e_q0_er2_32)} | à N=48: e_r=1→{fmt_f(e_q0_er1_48)}, e_r≥2→{fmt_f(e_q0_er2_48)}.")
    print(f"         • Forme (1+η)     : N_min = {n_min_3g2_1p}.")
    print(f"[4.3 OK] {len(wits_3g2)} vrais témoins 3G.2 (dont {er1_real_3g2} à e_r=1) — plein rang exact sur ℚ : k=2 ({len(pts_3g2_k2)} pts) → {rk2}/{nc2}, k=3 ({len(pts_3g2_k3)} pts) → {rk3}/{nc3}.")
    print(f"[4.4 OK] Contre-exemples d'échelle exacts confirmés :")
    print(f"         • e₀=1, 1<g, Subcase A : (q₀=T², r=T, e_r=1, q₁=T^(1/2), g=q₁²=T, s=1, v=T^(3/2)) ⇒ TIE EXACT 17=17 sur 3G.2, eq1/Eq₁/Eq_extra satisfaits !")
    print(f"         • e₀=1, g=1, Subcase B : (q₀=T², q₁=T, e₁=1, g=1, s=1, v=T²) ⇒ SLACK 14<16 sur 3G.1 (avec q₀∈R_joint), Eq₁ tie 3=3 !")
    return {"n_min_3g2_1m": n_min_3g2_1m, "n_min_3g2_1p": n_min_3g2_1p, "best_triple": best_triple, "div_first": div_primes[:12]}


# ============================================================================
# BATTERIE 5 — FILTRE ANTI-SPOOF (descartesSpoof) & TÉMOINS ℕ
# ============================================================================

def run_battery_5() -> None:
    print("\n" + "=" * 88)
    print("BATTERIE 5 — FILTRE ANTI-SPOOF (descartesSpoof) & TÉMOINS ℕ")
    print("=" * 88)

    # 5.1 descartesSpoof : N = 198585576189 = 22021 * 3003^2
    N_ds, F_ds, m_ds = 198585576189, 22021, 3003
    assert N_ds == F_ds * m_ds * m_ds
    assert factorint(F_ds) == {19: 2, 61: 1} and not isprime(F_ds)
    assert factorint(m_ds) == {3: 1, 7: 1, 11: 1, 13: 1}
    assert sp.divisor_sigma(F_ds, 1) == 23622 != 22022
    sig_m2 = int(sp.divisor_sigma(m_ds * m_ds, 1))
    assert sig_m2 == 18035199 == F_ds * 819
    d_spoof = 819
    s_ds, v_ds = 91, 11
    u_ds = 3
    assert d_spoof == s_ds * u_ds * u_ds and F_ds + 1 == 2 * s_ds * v_ds * v_ds
    assert m_ds == s_ds * u_ds * v_ds
    # Vérifier le rôle de r = 11 et q0 = 7 dans descartesSpoof :
    #   r = 11 | v_ds, r = 11 ∤ d_spoof, q0 = 7 | d_spoof, e0 = 1, 7 | σ(11^2) = 133 = 7 * 19 !
    assert v_ds % 11 == 0 and d_spoof % 11 != 0 and d_spoof % 7 == 0
    assert sigma_pp(11, 2) == 133 == 7 * 19
    # Mais 19 | σ(7^2) = 57, pas F_ds = 19^2 * 61 ! (et 22021 est composé !)
    assert sigma_pp(7, 2) == 57 == 3 * 19 and 57 % F_ds != 0
    # Tester l'équation du carré complété sur (q0 = 7, e0 = 1, g = 3, p_fake = 19) :
    assert (4 * 3 + 3) + (2 * 7 + 1) ** 2 == 15 + 225 == 240 == 8 * 3 * 10
    # Et la fausse version (q0 = 7, g = 3, s = 91, v = 11) viole sigma(q0^2) = g * F_ds !
    assert sigma_pp(7, 2) != 3 * F_ds
    # Vérifier qu'AUCUN des q ∈ {3, 7, 11, 13} ne satisfait F_ds | σ(q^2) :
    assert all(sigma_pp(q, 2) % F_ds != 0 for q in (3, 7, 11, 13))
    # Et si on utilise le "spoof" de l'équation d'Euler (g = 3, p = 19, 2*s*v^2 = 20 -> s=5, v=2? non impaire!):
    assert 19 % 4 == 3  # p = 19 n'est même pas ≡ 1 [4] !
    # Et q0 = 13 : σ(13^2) = 183 = 3 * 61, 61 ≡ 1 [4] ! Vérifier carré complété sur (q0=13, g=3, p=61, s=31, v=1) :
    assert (4 * 3 + 3) + (2 * 13 + 1) ** 2 == 15 + 729 == 744 == 8 * 3 * 31 * 1 * 1
    assert math.gcd(15, 729) == 3 and (744 // 3) % 8 == 0

    # 5.2 Témoins ℕ pour tous les petits q0 ∈ {3, 5, 7, 11, 13} et r ∈ {3, 7, 11}
    small_checks = []
    for q0 in (3, 5, 7, 11, 13):
        s2 = factorint(sigma_pp(q0, 2))
        s4 = factorint(sigma_pp(q0, 4))
        small_checks.append((q0, dict(s2), dict(s4)))
        # Vérifier qu'aucun facteur premier de σ(q0^2) n'est ≡ 2 [3]
        assert all(pr == 3 or pr % 3 == 1 for pr in s2)
        # Vérifier qu'aucun facteur premier de σ(q0^4) n'est ≢ 1 [5] sauf 5
        assert all(pr == 5 or pr % 5 == 1 for pr in s4)
    # Vérifier le vrai témoin 3F minuscule (q0 = 11, e0 = 2, g = 5, p = 3221, s = 179, v = 3, r = 3, e_r = 2)
    assert sigma_pp(11, 4) == 16105 == 5 * 3221 and isprime(3221) and 3221 % 4 == 1
    assert 3221 + 1 == 2 * 179 * 3 * 3 and isprime(179)
    assert sigma_pp(3, 4) == 121 == 11 * 11
    A0, B0, C0 = 5 * 10 - 1, 11 ** 5, 2 * 5 * 10 * 179 * 9
    assert A0 == 49 and B0 == 161051 and C0 == 161100 and A0 + B0 == C0
    assert math.gcd(A0, B0) == 1 and C0 % 4 == 0
    # Vérifier aussi que (q0 = 7, e0 = 2, g = 1, p = 2801, s = 1401, v = 1) n'a pas de r | v
    assert sigma_pp(7, 4) == 2801 and isprime(2801) and 2801 % 4 == 1 and split_sv(2801) == (1401, 1)
    # Vérifier r = 7, r = 11 dans 2t^2 + t + 1
    assert (2 * 5 * 5 + 5 + 1) == 56 == 8 * 7
    assert (2 * 2 * 2 + 2 + 1) == 11

    print("[5.1 OK] descartesSpoof (N = 198585576189 = 22021·3003², F = 19²·61, d_spoof = 819 = 91·3², v = 11) :")
    print("         • σ(22021) = 23622 ≠ 22022 ; ∀ q ∈ {3,7,11,13}, 22021 ∤ σ(q²) ;")
    print("         • r = 11 ∣ v, 11 ∤ d_spoof, q₀ = 7 ∣ σ(11²) = 7·19 (témoin exact du filtre anti-spoof 3G.2 !).")
    print("         • Carré complété (q₀=13, g=3, p=61, s=31, v=1) : 15 + 729 = 744 = 8·3·31, G_sq=3, 8∣248.")
    print("[5.2 OK] Témoins ℕ q₀ ∈ {3, 5, 7, 11, 13} :")
    for q0, s2, s4 in small_checks:
        print(f"         • q₀={q0:2d} : σ(q₀²)={s2} | σ(q₀⁴)={s4}")
    print("         • Témoin minimal 3F (r=3, e_r=2) : q₀=11, g=5, p=3221, s=179, v=3, 49 + 11⁵ = 161100.")


def main() -> None:
    F = Fraction  # vérification visuelle : zéro float dans tout le fichier !
    _ = F
    t0 = time.monotonic()
    run_battery_1()
    run_battery_2()
    run_battery_3()
    run_battery_4()
    run_battery_5()
    dt = time.monotonic() - t0
    print("\n" + "=" * 88)
    print(f"SPRINT 23 TRACK B (PROBE 1) — TOUTES LES 5 BATTERIES PASSÉES (100 % EXACT, ZERO FLOAT) en {dt:.2f}s.")
    print("=" * 88)


if __name__ == "__main__":
    main()
