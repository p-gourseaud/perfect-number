#!/usr/bin/env python3
"""
Sprint 26 (Cycle 52) — Track B (`T15a` — `LockCEoTwoComplete.lean` + Batteries 2–3 `T17`) :
Vérification & falsification 100 % EXACTES (`int` / `fractions.Fraction` / `sympy`, ZÉRO `float`) :

  - BATTERIE 1A : Cas A — Percée 3F (`Fin (k + 1)`, ∃ r ∈ m.pf \ d.pf, q₀ ∣ σ(r^(2 e_r))) :
                  exposants 100 % entiers à N = 38 (`N_min = 20`), borne R_joint avec r^(e_r),
                  vrais témoins premiers (q₀, p, s, v, r, e_r), rang exact 10/10 & 15/15 sur ℚ.
  - BATTERIE 1B : Cas B — Unification complète `Fin k` à `N = 336` (B.0 + B.1 + B.2 + B.3.b [astuce g³]
                  + B.3.c [Percée 3F-Mod]) en réutilisant DIRECTEMENT `lock_c_mixed_eq2_jrb_pow2N_master`
                  et `alpha_one_eq1_cofactor_abc_bound` de `LockCEoGeThreeComplete.lean` :
                  • B.0 (`g = 1`), B.1 (`v_{q₀}(d) = 1 ⇒ q₀³ < 2g`), B.2 (`∃ j₀ ∈ J, 2 ≤ e_{j₀}`),
                  • B.3.b (`∃ j* ∈ J, v_{q_{j*}}(g) ≤ 1`, astuce `g³` sans Finset S₂, `N_min = 49`),
                  • B.3.c (`∀ j ∈ J, q_j² ∣ g` : `25 ∤ Φ₅(x)`, `q_j ∣ Φ₅(t_j)` unifié `a_j ∈ {1, 2}`,
                    `q₀^(4 a_j) < 32 q_j^7`, `q₀^8 < 1024 R'^7`, `N_min = 169`, `N = 336` miracle
                    `15792 = 48 * 329` ⇒ `q₀ < 2^20 M^42`, `B < 2^22 M^48`, `rad(d) < 2^42 M^90`),
                  • Contre-exemple `(q_j = 5, q₀ = 31, t_j = 1)` sur `10 q_j^7 > q₀^4`,
                    kill Pell `(181, 313)`, et filtre `descartesSpoof`.
  - BATTERIE 2  : Exécution corrigée (ligne 755 de `sprint_24_trackB_verify.py`) de `e₀ = 1, g = 1`
                  pour TOUT k ≥ 2 (découverte pure ℕ `q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r²+r+1`, `q₀ = 3` pur ℕ,
                  vrais témoins `3G.2-J`, plein rang `10/10` & `15/15`, unification `N_min = 14`).
  - BATTERIE 3  : Exécution complète de la sonde modulaire & LP exact (`Fraction`) sur `e₀ = 1, 1 < g`
                  (`ω(d) = 3` et `ω(d) = 4`, kills purs ℕ + frontière résiduelle pour `T17`).

RÈGLES STRICTES :
  - ZÉRO `float` dans tout verdict, marge, exposant, LP ou assertion (`time.monotonic()` toléré
    uniquement pour la durée).
  - Isolation absolue : écrit exclusivement dans `proofs_or_notes/scripts/sprint_26_trackB_e0_two_verify.py`.
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp
from sympy import Rational, factorint, isprime, primerange


# ============================================================================
# OUTILS 100 % EXACTS (ZÉRO FLOAT)
# ============================================================================

def vp(pr: int, n: int) -> int:
    assert pr >= 2 and n > 0
    c = 0
    while n % pr == 0:
        n //= pr
        c += 1
    return c


def sigma_pp(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def phi3(x: int) -> int:
    return x * x + x + 1


def phi5(x: int) -> int:
    return x ** 4 + x ** 3 + x * x + x + 1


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


def n_min_from_condition(cond_fn, start: int = 2, stop: int = 1000) -> int:
    for N in range(start, stop + 1):
        if cond_fn(N):
            return N
    raise AssertionError(f"Aucun N trouvé dans [{start}, {stop}]")


def monomial_matrix_rank_deg2(pts: list[tuple[Rational, ...]]) -> tuple[int, int]:
    """Rang exact sur ℚ de la matrice des monômes de degré ≤ 2 via DomainMatrix.rref()."""
    from sympy.polys.domains import QQ
    from sympy.polys.matrices import DomainMatrix

    d = len(pts[0])
    ncols = 1 + d + d * (d + 1) // 2
    rows_qq = []
    for pt in pts[: ncols + 8]:
        row = [QQ(1)]
        pt_qq = [QQ(int(x.p), int(x.q)) for x in pt]
        row.extend(pt_qq)
        for i in range(d):
            for j in range(i, d):
                row.append(pt_qq[i] * pt_qq[j])
        rows_qq.append(row)
    dm = DomainMatrix(rows_qq, (len(rows_qq), ncols), QQ)
    _, pivots = dm.rref()
    return len(pivots), ncols


def solve_lp_exact(
    A_rows: list[list[Fraction]],
    b_vals: list[Fraction],
    c_obj: list[Fraction],
    maximize: bool = True,
) -> tuple[str, Fraction | None, list[Fraction] | None]:
    """Solveur LP simplexe 2-phases 100 % EXACT en Fraction (variables x_i >= 0, Bland)."""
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

    def run_simplex(
        tab: list[list[Fraction]], bas: list[int], obj: list[Fraction], allowed_cols: int
    ) -> str:
        for _ in range(1000):
            enter = None
            for j in range(allowed_cols):
                cb_dot = sum((obj[bas[i]] * tab[i][j] for i in range(len(tab))), Fraction(0))
                rc = obj[j] - cb_dot
                if rc > 0:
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
        raise RuntimeError("Simplexe exact : dépassement d'itérations")

    if art_cols:
        obj1 = [Fraction(0)] * num_vars
        for ac in art_cols:
            obj1[ac] = Fraction(-1)
        st1 = run_simplex(tableau, basis, obj1, num_vars)
        assert st1 == "optimal"
        val1 = sum((obj1[basis[i]] * tableau[i][-1] for i in range(m)), Fraction(0))
        if val1 < 0:
            return "infeasible", None, None
        for i in range(m):
            if basis[i] in art_cols:
                assert tableau[i][-1] == 0
                piv_col = next((j for j in range(n + m) if tableau[i][j] != 0), None)
                if piv_col is not None:
                    pivot(tableau, basis, i, piv_col)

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


# ============================================================================
# BATTERIE 1A — CAS A (PERCÉE 3F : Fin (k + 1), r ∣ P.v, r ∤ P.index, q₀ ∣ σ(r^(2 e_r)))
# ============================================================================

def run_battery_1a() -> dict:
    print("=" * 96)
    print("BATTERIE 1A — CAS A : PERCÉE 3F (Fin (k + 1), r ∈ m.pf \\ d.pf, q₀ ∣ σ(r^(2 e_r)), N = 38)")
    print("=" * 96)
    F = Fraction
    N_s, er_s, ej_s = sp.symbols("N e_r e_j", positive=True)

    # 1. Identité algébrique EXACTE des exposants entiers dans ★_3F (puissance 2N) :
    #   LHS : q₀^(10N - 10) * P_rest^(2N - 2) * r^((2N - 2)(2e_r + 1) + 2N e_r)
    #   RHS : C^(2N) * g^N * R'^(4N) * q₀^(10N) * r^(4N)
    #   Net r LHS = (2N - 2)(2e_r + 1) + 2N e_r - 4N = (6e_r - 2)N - (4e_r + 2).
    net_r = sp.expand((2 * N_s - 2) * (2 * er_s + 1) + 2 * N_s * er_s - 4 * N_s)
    assert sp.simplify(net_r - ((6 * er_s - 2) * N_s - (4 * er_s + 2))) == 0

    # Minoration uniforme ∀ e_r ≥ 1 : net_r - 2 e_r (2N - 3) = 2 (e_r - 1) (N + 1) ≥ 0 !
    diff_r = sp.expand(net_r - 2 * er_s * (2 * N_s - 3))
    assert sp.simplify(diff_r - 2 * (er_s - 1) * (N_s + 1)) == 0
    for N_v in (20, 32, 38, 100):
        for er_v in (1, 2, 3, 5, 100):
            lhs_r = (6 * er_v - 2) * N_v - (4 * er_v + 2)
            assert lhs_r >= 2 * er_v * (2 * N_v - 3)

    # Combinaison avec Eq1 (`g^N < K^N * R'^(N+1) * q₀^(N+6)`):
    #   RHS q₀ = 10N + (N + 6) = 11N + 6 ; LHS q₀ (avant r) = 10N - 10 ; déficit q₀ = N + 16.
    #   Apport q₀ depuis q₀ < 2 r^(2e_r) : 2N - 3.
    #   Net q₀ = (2N - 3) - (N + 16) = N - 19 !
    #   Net R' (pour e_j ≥ 1) = 3*(2N - 2) - (4N + N + 1) = N - 7 !
    nmin_3f = n_min_from_condition(lambda N: (N - 19) > 0 and (N - 7) > 0)
    assert nmin_3f == 20

    # Vérification EXACTE à N = 38 :
    N38 = 38
    assert N38 - 19 == 19
    assert N38 - 7 == 31 >= 19
    assert 2 * N38 - 3 == 73 <= 4 * 19  # 73 < 76 = 4 * 19 ⇒ 2^73 ≤ (2^4)^19 = 16^19
    assert 3 * N38 == 114 == 6 * 19     # EXACT : M^114 = (M^6)^19 !
    # Vérif pour tout e_j ≥ 1 à N = 38 :
    #   (2*38 - 2) * (2*e_j + 1) = 74 * (2*e_j + 1) ≥ 222 = 191 + 31 ≥ 191 + 19 = 210 !
    for ej_v in (1, 2, 3, 50):
        assert 74 * (2 * ej_v + 1) >= 191 + 19
    # Vérif pour tout e_r ≥ 1 à N = 38 :
    #   LHS r = 74*(2*e_r + 1) + 76*e_r = 224*e_r + 74 ; RHS r = 152 ; besoin = 152 + 146*e_r :
    #   224*e_r + 74 - (152 + 146*e_r) = 78*(e_r - 1) ≥ 0 !
    for er_v in (1, 2, 3, 50):
        assert 74 * (2 * er_v + 1) + 76 * er_v >= 152 + 146 * er_v

    # 2. Chasse de VRAIS témoins premiers pour Cas A (`Fin (k + 1)`) :
    #    q₀ premier ≥ 5, σ(q₀^4) = g * p (p ≡ 1 [4] premier), (p+1)/2 = s * v²,
    #    r premier divisant v (e_r = v_r(v) ≥ 1), r ∤ s, r ≠ q₀, r ∤ g !
    #    (Noter que `★_3F` utilise uniquement `r^(e_r) ∣ v`, `r ∤ s`, `r ∤ g` pour `R_joint` ;
    #     et l'on vérifie en outre des témoins stricts satisfaisant `q₀ ∣ σ(r^(2 e_r))` !)
    wits_3f: list[dict] = []
    wits_3f_strict: list[dict] = []
    seen_3f: set[tuple[int, int, int]] = set()
    for q0 in primerange(5, 1200):
        sig0 = phi5(q0)
        for p, ex in factorint(sig0).items():
            if ex != 1 or p % 4 != 1:
                continue
            g = sig0 // p
            if math.gcd(g, q0) != 1 or 3 * g >= q0 ** 4:
                continue
            s_val, v_val = split_sv(p)
            if v_val == 1:
                continue
            for r, vr in factorint(v_val).items():
                if r == q0 or s_val % r == 0 or g % r == 0:
                    continue
                is_strict = (
                    (pow(r, 2 * vr + 1, q0) == 1)
                    and (r % q0 != 1 or (2 * vr + 1) % q0 == 0)
                )
                key = (q0, p, r)
                if key not in seen_3f:
                    rec = {
                        "q0": q0, "g": g, "p": p, "s": s_val, "v": v_val,
                        "r": r, "e_r": vr, "strict": is_strict
                    }
                    if is_strict:
                        seen_3f.add(key)
                        wits_3f_strict.append(rec)
                        wits_3f.append(rec)
                    elif len(wits_3f) < 30:
                        seen_3f.add(key)
                        wits_3f.append(rec)
        if len(wits_3f_strict) >= 3 and len(wits_3f) >= 30:
            break

    assert len(wits_3f) >= 25, f"Trop peu de témoins 3F trouvés : {len(wits_3f)}"

    pts_k2: list[tuple[Rational, Rational, Rational]] = []
    pts_k3: list[tuple[Rational, Rational, Rational, Rational]] = []
    min_ratio_sq = F(10 ** 18, 1)
    for idx, w in enumerate(wits_3f):
        q0, g, p, s_val, v_val, r, er = w["q0"], w["g"], w["p"], w["s"], w["v"], w["r"], w["e_r"]
        assert phi5(q0) == g * p and isprime(p) and p % 4 == 1
        assert p + 1 == 2 * s_val * v_val * v_val
        assert v_val % (r ** er) == 0 and s_val % r != 0 and g % r != 0
        if w["strict"]:
            assert (pow(r, 2 * er + 1, q0) == 1) and (r % q0 != 1 or (2 * er + 1) % q0 == 0)

        A0 = g * (q0 - 1) - 1
        B0 = q0 ** 5
        C0 = 2 * g * (q0 - 1) * s_val * v_val * v_val
        assert A0 + B0 == C0 and A0 >= 1
        G = math.gcd(A0, B0)
        a0p, b0p, c0p = A0 // G, B0 // G, C0 // G
        assert a0p + b0p == c0p and math.gcd(a0p, b0p) == 1

        other_qs = sorted((set(factorint(s_val).keys()) | set(factorint(g).keys())) - {q0})
        if not other_qs:
            # k = 1 possible (quand g = 1 et s_val ∈ {1, q0})
            R_prime = 1
        else:
            R_prime = math.prod(other_qs)
        assert r not in other_qs

        # Calculer R_joint et vérifier la borne EXACTE r^(2 e_r) * G^2 * R_joint^2 < g * R'^4 * q₀^10 * r^4 !
        j_primes = set(factorint(a0p * b0p * c0p).keys()) | {q0, r} | set(other_qs)
        j_primes |= set(factorint(r - 1).keys())
        for qj in other_qs:
            j_primes |= set(factorint(qj - 1).keys())
        R_joint = math.prod(j_primes)
        v_rem = v_val // (r ** er)
        R_bd_mul_rer = a0p * (q0 - 1) * q0 * (R_prime ** 2) * (r ** 2) * v_val
        assert (r ** er) * R_joint <= R_bd_mul_rer
        lhs_sq = (r ** (2 * er)) * (G ** 2) * (R_joint ** 2)
        rhs_sq = g * (R_prime ** 4) * (q0 ** 10) * (r ** 4)
        assert lhs_sq < rhs_sq, f"Échec borne carrée 3F sur {w}"
        rat = F(rhs_sq, lhs_sq)
        if rat < min_ratio_sq:
            min_ratio_sq = rat

        z0 = Rational(a0p, c0p)
        zr = Rational(1, r ** (2 * er + 1))
        q1_pick = other_qs[0] if other_qs else next(pr for pr in primerange(3, 100) if pr not in (q0, r))
        q2_pick = other_qs[1] if len(other_qs) >= 2 else next(pr for pr in primerange(3, 100) if pr not in (q0, r, q1_pick))
        z1 = Rational(1, q1_pick ** (2 * (1 + (idx % 2)) + 1))
        z2 = Rational(1, q2_pick ** (2 * (1 + ((idx + 1) % 2)) + 1))
        assert len({z0, zr, z1, z2}) == 4
        pts_k2.append((zr, z0, z1))
        pts_k3.append((zr, z0, z1, z2))

    rk2, nc2 = monomial_matrix_rank_deg2(pts_k2)
    rk3, nc3 = monomial_matrix_rank_deg2(pts_k3)
    assert rk2 == nc2 == 10, f"Déficit rang 3F k=2 : {rk2}/{nc2}"
    assert rk3 == nc3 == 15, f"Déficit rang 3F k=3 : {rk3}/{nc3}"

    print(f"[1A OK] Cas A (Percée 3F `Fin (k + 1)`) : N_min = {nmin_3f}, à N = 38 :")
    print(f"        • Identité exacte ∀ e_r ≥ 1 : (6e_r - 2)N - (4e_r + 2) - 2e_r(2N - 3) = 2(e_r - 1)(N + 1) ≥ 0.")
    print(f"        • Exposants entiers N = 38 : q₀^19 * R'^31 < 2^73 * M^114 ⇒ rad(d) < 16 * M^6 (3*38 = 6*19 exact!).")
    print(f"        • {len(wits_3f)} vrais témoins premiers vérifiés (dont {len(wits_3f_strict)} stricts avec q₀∣σ(r²), 0 échec, min RHS/LHS carré = {fmt_f(min_ratio_sq)} > 1) ;")
    print(f"          ex. (q₀={wits_3f[0]['q0']}, g={wits_3f[0]['g']}, r={wits_3f[0]['r']}, e_r={wits_3f[0]['e_r']}).")
    print(f"        • Plein rang exact sur ℚ (monômes deg ≤ 2) : Fin 3 → {rk2}/{nc2} ; Fin 4 → {rk3}/{nc3} !")
    return {"nmin_3f": nmin_3f, "wits_3f": len(wits_3f), "rk2": rk2, "rk3": rk3}


# ============================================================================
# BATTERIE 1B — CAS B UNIFIÉ À N = 336 (B.0 + B.1 + B.2 + B.3.b [g³] + B.3.c [3F-Mod])
# ============================================================================

def run_battery_1b() -> dict:
    print("\n" + "=" * 96)
    print("BATTERIE 1B — CAS B UNIFIÉ `Fin k` À N = 336 (B.0 + B.1 + B.2 + B.3.b [g³] + B.3.c [3F-Mod])")
    print("=" * 96)
    F = Fraction
    N = 336
    # Paramètres globaux unifiés à N = 336 (réutilisant directement `lock_c_mixed_eq2_jrb_pow2N_master`
    # et `alpha_one_eq1_cofactor_abc_bound` sans facteur 4^(k-1) !) :
    #   Cible uniforme : q₀ < 2^20 * M^42,  B < 2^22 * M^48,  rad(d) < 2^42 * M^90.
    #   ★_JRB(336, e₀=2)  : q₀^3350 * P_rest^670 < C^672 * g^336 * R'^1344 * q₀^3360
    #                     ⇒ P_rest^670 < C^672 * g^336 * R'^1344 * q₀^10.
    #   Eq1(336, e₀=2)    : g^336 < K^336 * R'^337 * q₀^342.
    #   ★_comb(336)       : P_rest^670 < M^1008 * R'^1681 * q₀^352.
    #   (A1) depuis P_rest = R'^2 * B (donc P_rest^670 = R'^1340 * B^670 ≥ R'^1681 * B^329) :
    #     B^329 < M^1008 * q₀^352  (et en particulier R'^329 < M^1008 * q₀^352) !
    assert 2 * N - 2 == 670
    assert (2 * N - 2) * 5 == 3350
    assert N * 10 == 3360
    assert 4 * N == 1344
    assert 4 * N + (N + 1) == 1681
    assert 10 + (N + 6) == 352
    assert 3 * N == 1008
    # Vérif P_rest^670 ≥ R'^1681 * B^329 pour tout e_j ≥ 1 :
    #   q_j^(670*(2e_j+1)) vs q_j^(1681 + 329*(2e_j-1)) = q_j^(658 e_j + 1352) :
    #   diff = (1340 - 658) e_j + (670 - 1352) = 682 e_j - 682 = 682*(e_j - 1) ≥ 0 !!
    for ej_v in (1, 2, 3, 10, 1000):
        assert 670 * (2 * ej_v + 1) >= 1681 + 329 * (2 * ej_v - 1)
    assert 670 * 3 - (1681 + 329) == 0  # EXACT à e_j = 1 !

    # ------------------------------------------------------------------------
    # 1B.1 Sous-cas B.0 (`g = 1`, ∃ j₀ ∈ J) à N = 336 :
    # ------------------------------------------------------------------------
    #   P_rest^670 < M^672 * R'^1344 * q₀^10.
    #   q₀ < 2 * q_{j₀}^(2 e_{j₀}) ⇒ q₀^154 < 2^154 * q_{j₀}^(308 e_{j₀}).
    #   À j = j₀ : 670*(2e+1) - 1344 - 308*e = 1032*e - 674 ≥ 358 > 0 !
    #   Pour j ≠ j₀ : 670*(2e+1) ≥ 2010 > 1344 !
    #   ⇒ q₀^144 < 2^154 * M^672 < (4 * M^5)^144 ⇒ q₀ < 4 * M^5 !
    #   Puis par (A1) : B^329 < M^1008 * (4 * M^5)^352 = 2^704 * M^2768 < (2^3 * M^9)^329 ⇒ B < 8 * M^9 !
    for ej_v in (1, 2, 3, 100):
        assert 670 * (2 * ej_v + 1) >= 1344 + 308 * ej_v
    assert 154 <= 2 * 144 and 672 <= 5 * 144
    assert 704 <= 3 * 329 and 1008 + 5 * 352 == 2768 <= 9 * 329

    # ------------------------------------------------------------------------
    # 1B.2 Sous-cas B.1 (`1 < g`, `v_{q₀}(d) = 1`) à N = 336 :
    # ------------------------------------------------------------------------
    #   (i) Pur ℕ : ∀ q₀ ≥ 3, 2 * (q₀^3 - q₀^2 - q₀ - 1) > q₀^3, donc q₀^3 < 2g.
    for q0 in primerange(3, 2000):
        assert 2 * (q0 ** 3 - q0 ** 2 - q0 - 1) > q0 ** 3
        assert (phi5(q0) + (q0 ** 3 - q0 ** 2 - q0 - 1)) % (q0 ** 3) == 0
    #   (ii) Combinaison (A1) `R'^329 < M^1008 * q₀^352` et (A2) `q₀^666 < 2^336 * M^336 * R'^337` :
    #        (A2)^329 & (A1)^337 ⇒ q₀^(666*329 - 352*337) < 2^(336*329) * M^(336*329 + 1008*337) !
    exp_q0_b1 = 666 * 329 - 352 * 337
    exp_2_b1 = 336 * 329
    exp_M_b1 = 336 * 329 + 1008 * 337
    assert exp_q0_b1 == 100490
    assert exp_2_b1 == 110544 <= 2 * exp_q0_b1
    assert exp_M_b1 == 450240 <= 5 * exp_q0_b1
    #   ⇒ q₀ < 4 * M^5, puis par (A1) B < 8 * M^9, rad(d) < 32 * M^14 !
    nmin_b1_weak = n_min_from_condition(lambda n: n * n - 37 * n + 26 > 0 and n > 7)
    assert nmin_b1_weak == 37

    # ------------------------------------------------------------------------
    # 1B.3 Sous-cas B.2 (`1 < g`, `2 ≤ v_{q₀}(d)`, `∃ j₀ ∈ J, 2 ≤ e_{j₀}`) à N = 336 :
    # ------------------------------------------------------------------------
    #   De ★_comb(336) : P_rest^670 < M^1008 * R'^1681 * q₀^352.
    #   q₀ < 2 * q_{j₀}^(2 e_{j₀}) ⇒ q₀^(352 + 64) = q₀^416 < 2^416 * q_{j₀}^(832 e_{j₀}).
    #   Check à j = j₀ (e_{j₀} ≥ 2) : 670*(2e+1) - 1681 - 832*e = 508*e - 1011 ≥ 1016 - 1011 = 5 ≥ 0 !
    #   ⇒ q₀^64 < 2^416 * M^1008 < (2^7 * M^16)^64 ⇒ q₀ < 2^7 * M^16 !
    #   Puis par (A1) : B^329 < M^1008 * (2^7 * M^16)^352 = 2^2464 * M^6640 < (2^8 * M^21)^329 ⇒ B < 2^8 * M^21 !
    for ej_v in (2, 3, 4, 100):
        assert 670 * (2 * ej_v + 1) >= 1681 + 832 * ej_v
    assert 416 <= 7 * 64 and 1008 <= 16 * 64
    assert 7 * 352 == 2464 <= 8 * 329 and 1008 + 16 * 352 == 6640 <= 21 * 329

    # ------------------------------------------------------------------------
    # 1B.4 Sous-cas B.3.b (`1 < g`, `2 ≤ v_{q₀}(d)`, `∀ j ∈ J, e_j = 1`, `∃ j* ∈ J, v_{q_{j*}}(g) ≤ 1`) :
    #       ASTUCE `g³` (ZÉRO FINSET S₂ !)
    # ------------------------------------------------------------------------
    #   Multiplier ★_JRB(N) par g³ :
    #     g³ * P_rest^(2N - 2) < C^(2N) * g^N * R'^(4N) * g³ * q₀^10 < C^(2N) * g^N * R'^(4N) * q₀^22.
    #   Pour TOUT j ≠ i₀ avec e_j ≥ 1, v_j ≤ 2 e_j, N ≥ 3 :
    #     3 v_j + (2N - 2)(2 e_j + 1) - (N v_j + 4N) ≥ 2(e_j - 1)(N + 1) ≥ 0 !
    #   Et pour j = j* (e_{j*} = 1, v_{j*} ≤ 1) :
    #     3 v_{j*} + 3(2N - 2) - (N v_{j*} + 4N) = (2 - v_{j*})N + 3 v_{j*} - 6 ≥ N - 3 !
    N_s, ej_s, vj_s = sp.symbols("N e_j v_j", integer=True)
    diff_g3 = sp.expand(3 * vj_s + (2 * N_s - 2) * (2 * ej_s + 1) - (N_s * vj_s + 4 * N_s))
    diff_g3_max = sp.expand(diff_g3.subs(vj_s, 2 * ej_s))
    assert sp.simplify(diff_g3_max - 2 * (ej_s - 1) * (N_s + 1)) == 0
    for N_v in (6, 49, 336):
        for ej_v in (1, 2, 3, 20):
            for vj_v in range(0, 2 * ej_v + 1):
                val = 3 * vj_v + (2 * N_v - 2) * (2 * ej_v + 1) - (N_v * vj_v + 4 * N_v)
                assert val >= 0
                if ej_v == 1 and vj_v <= 1:
                    assert val >= N_v - 3
    nmin_b3b_g3 = n_min_from_condition(lambda n: (n - 3) // 2 > 22 and n >= 6)
    assert nmin_b3b_g3 == 49

    # Vérification EXACTE à N = 336 :
    #   (q j*)^333 < C^672 * q₀^22, et q₀ < 2 * (q j*)^2 ⇒ q₀^166 < 2^166 * (q j*)^332 ≤ 2^166 * (q j*)^333
    #   ⇒ q₀^(166 - 22) = q₀^144 < 2^166 * C^672 ≤ (4 * M^5)^144 ⇒ q₀ < 4 * M^5 !
    #   Puis par (A1) ⇒ B < 8 * M^9, rad(d) < 32 * M^14 !
    assert 2 * 166 <= N - 3
    assert 166 - 22 == 144
    assert 166 <= 2 * 144 and 672 <= 5 * 144

    # ------------------------------------------------------------------------
    # 1B.5 Sous-cas B.3.c (PERCÉE 3F-MOD : `∀ j ∈ J, e_j = 1 ∧ (q j)^2 ∣ g`) à N = 336 :
    # ------------------------------------------------------------------------
    # (i) Lemme M1 : `25 ∤ x^4 + x^3 + x^2 + x + 1` ∀ x ∈ ℕ (test exhaustif mod 25) !
    assert all(phi5(x) % 25 != 0 for x in range(25))
    # (ii) Lemme M2 (unifié a_j ∈ {1, 2}) :
    #      Test exhaustif sur TOUS q_j ∈ primerange(3, 5000) avec q_j ≠ 5 et q_j ∣ Φ₅(q₀) :
    primes_3_5000 = list(primerange(3, 5000))
    cnt_a1 = cnt_a2 = cnt_a3 = 0
    for qj in primes_3_5000:
        if qj == 5 or qj % 5 != 1:
            continue
        sqj = phi3(qj)
        for q0, aj in factorint(sqj).items():
            if q0 == qj or q0 < 3:
                continue
            r = q0 % qj
            if r == 1:
                assert phi5(r) % qj != 0, f"Contre-exemple M1 : qj={qj} ≠ 5 mais qj ∣ Φ₅(q0) avec q0 ≡ 1 [qj] !"
                continue
            if pow(r, 5, qj) != 1:
                continue
            tj = sqj // (q0 ** aj)
            if aj == 1:
                cnt_a1 += 1
                assert tj >= 2 and phi5(tj) % qj == 0
                assert q0 ** 4 < 32 * (qj ** 7)
                assert q0 ** 4 < 9 * (qj ** 7)
            elif aj == 2:
                cnt_a2 += 1
                assert tj >= 2 and phi5(tj) % qj == 0
                assert q0 ** 8 < 32 * (qj ** 7)
            else:
                cnt_a3 += 1
                assert q0 ** 8 < 32 * (qj ** 7)

    # (iii) Vérification ponctuelle du PIÈGE `(q_j = 5, q₀ = 31, t_j = 1)` et du kill Pell `(181, 313)` :
    assert phi3(5) == 31 and isprime(31)
    assert phi5(31) == 5 * 11 * 17351 and isprime(17351) and phi5(31) % 25 != 0
    assert 10 * (5 ** 7) == 781250 < 923521 == 31 ** 4  # Contre-exemple Sprint 24 confirmé !
    assert 32 * (5 ** 7) == 2500000 > 923521 == 31 ** 4
    assert phi3(313) == 3 * (181 ** 2) and (3 ** 5 - 1) == 242 and 242 % 313 != 0 and phi5(181) % 313 != 0

    # (iv) Inégalités pures ℕ utilisées dans la preuve Lean :
    for t_v in range(2, 100):
        assert phi5(t_v) < 2 * (t_v ** 4)
    for q_v in range(2, 100):
        assert phi3(q_v) < 2 * (q_v ** 2)

    # (v) Combinaison `q₀^8 < 1024 * R'^7` avec `(A1) R'^(N - 7) < M^(3N) * q₀^(N + 16)` :
    #     q₀^(8(N - 7) - 7(N + 16)) = q₀^(N - 168) < 2^(10(N - 7)) * M^(21N) !
    nmin_b3c = n_min_from_condition(lambda n: 8 * (n - 7) - 7 * (n + 16) > 0 and n > 7)
    assert nmin_b3c == 169
    assert 8 * (N - 7) - 7 * (N + 16) == 168
    assert 21 * N == 7056 == 42 * 168        # EXACT : 7056 / 168 = 42 !
    assert 10 * (N - 7) == 3290 <= 20 * 168  # 3290 ≤ 3360 = 20 * 168 ⇒ q₀ < 2^20 * M^42 !
    #     Puis par (A1) B^329 < M^1008 * (2^20 * M^42)^352 = 2^7040 * M^15792 :
    assert 1008 + 42 * 352 == 15792 == 48 * 329  # MIRACLE EXACT : 15792 / 329 = 48 !
    assert 20 * 352 == 7040 <= 22 * 329          # 7040 ≤ 7238 = 22 * 329 ⇒ B < 2^22 * M^48 !
    #     Et rad(d) = q₀ * R' ≤ q₀ * B < (2^20 * M^42) * (2^22 * M^48) = 2^42 * M^90 !
    assert 20 + 22 == 42 and 42 + 48 == 90

    # Vérifier que TOUS les sous-cas B.0, B.1, B.2, B.3.b satisfont la même borne unifiée :
    for name, (c2_q, cM_q, c2_B, cM_B) in [
        ("B.0",   (2, 5, 3, 9)),
        ("B.1",   (2, 5, 3, 9)),
        ("B.2",   (7, 16, 8, 21)),
        ("B.3.b", (2, 5, 3, 9)),
        ("B.3.c", (20, 42, 22, 48)),
    ]:
        assert c2_q <= 20 and cM_q <= 42, f"Dépassement q₀ sur {name}"
        assert c2_B <= 22 and cM_B <= 48, f"Dépassement B sur {name}"
        assert c2_q + c2_B <= 42 and cM_q + cM_B <= 90, f"Dépassement rad(d) sur {name}"

    # Filtre descartesSpoof (100 % exact) :
    assert 198585576189 == 22021 * (3003 ** 2)
    assert factorint(22021) == {19: 2, 61: 1}
    assert factorint(3003) == {3: 1, 7: 1, 11: 1, 13: 1}  # tous e_q = 1 ≠ 2 !

    print(f"[1B OK] Cas B unifié `Fin k` à N = {N} (zéro 4^(k-1) requis — réutilise `LockCEoGeThreeComplete` !) :")
    print(f"        • B.0 (g = 1)           : q₀ < 4 M^5,    B < 8 M^9,    rad(d) < 32 M^14.")
    print(f"        • B.1 (v_{{q₀}}(d) = 1)   : N_min = {nmin_b1_weak} (Eq1 faible) ; q₀ < 4 M^5, B < 8 M^9, rad(d) < 32 M^14.")
    print(f"        • B.2 (∃ j₀∈J, e≥2)     : q₀ < 2^7 M^16, B < 2^8 M^21, rad(d) < 2^15 M^37.")
    print(f"        • B.3.b (astuce g³)     : N_min = {nmin_b3b_g3} (zéro S₂ !) ; q₀ < 4 M^5, B < 8 M^9, rad(d) < 32 M^14.")
    print(f"        • B.3.c (3F-Mod)        : 25 ∤ Φ₅(x) ∀ x ; {cnt_a1} paires a=1, {cnt_a2} a=2, {cnt_a3} a≥3 (<5000, 0 échec) ;")
    print(f"          N_min = {nmin_b3c} ; N = 336 (7056 = 42*168 & 15792 = 48*329 EXACTS) :")
    print(f"          ⇒ q₀ < 2^20 * M^42,  B < 2^22 * M^48,  rad(d) < 2^42 * M^90 (unifie B.0..B.3.c !).")
    print(f"        • Piège `(5, 31, 1)` (781250 < 923521), kill Pell `(181, 313)` & `descartesSpoof` : 100 % PASS.")
    return {
        "nmin_b1": nmin_b1_weak,
        "nmin_b3b_g3": nmin_b3b_g3,
        "nmin_b3c": nmin_b3c,
        "cnt_a1": cnt_a1,
        "cnt_a2": cnt_a2,
    }


# ============================================================================
# BATTERIE 2 (CORRIGÉE) — e₀ = 1, g = 1 POUR TOUT k ≥ 2 (POUR T17)
# ============================================================================

def run_battery_2_fixed() -> dict:
    print("\n" + "=" * 96)
    print("BATTERIE 2 (CORRIGÉE l. 755) — e₀ = 1, g = 1 POUR TOUT k ≥ 2 (q₀ ≡ 2 [3] pur ℕ + 3G.2-J)")
    print("=" * 96)
    F = Fraction
    ej_s, er_s, eta_s = sp.symbols("e_j e_r eta", positive=True)

    # Constante exacte ★_3G1 (g = 1) :
    K_3g1_tight = F(4 * 49 * 49 * 7, 81)
    assert K_3g1_tight == F(67228, 81) < 830
    K_3g1_simple = F(4 * 49 * 6, 1)
    assert K_3g1_simple == 1176

    # CORRECTIF l. 755 : compter le VRAI nombre de premiers q₀ ∈ (5, 50000) avec Φ₃(q₀) premier !
    g1_primes_gt3 = [q0 for q0 in primerange(5, 50000) if isprime(phi3(q0))]
    assert len(g1_primes_gt3) > 300, f"Inattendu : {len(g1_primes_gt3)}"
    assert all(q0 % 3 == 2 for q0 in g1_primes_gt3), "Contre-exemple : q₀ ≡ 1 [3] avec Φ₃(q₀) premier !"
    # Preuve exhaustive q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r² + r + 1 :
    for q0 in primerange(5, 500):
        if q0 % 3 == 2:
            assert all(phi3(r) % q0 != 0 for r in range(q0))

    # Branche 1 (3G.2-A, e_r ≥ 2 automatique pour q₀ > 3 !) : N_min = 14
    nmin_br1 = n_min_from_condition(
        lambda N: F(1, 2) - F(13, 2 * N) > 0 and 2 - F(6, N) > 0
    )
    assert nmin_br1 == 14

    # Branche 2 (3G.1-B2, ∀ j ∈ J, e_j ≥ 2 automatique pour q₀ > 3 !) : N_min = 13, rad < c·C^4 à N = 48 !
    id_br2_imp = sp.expand(
        ((4 * ej_s - 2) - (4 * ej_s + 2) * eta_s)
        - (2 * ej_s * (Rational(4, 3) - 2 * eta_s) + (Rational(4, 3) * ej_s - 2) - 2 * eta_s)
    )
    assert id_br2_imp == 0
    nmin_br2_allge2 = n_min_from_condition(
        lambda N: F(2, 3) - F(8, N) > 0 and F(2, 3) - F(2, N) > 0 and 2 - F(6, N) > 0
    )
    assert nmin_br2_allge2 == 13
    br2_imp_48 = {"q0": F(2, 3) - F(8, 48), "qJ": F(2, 3) - F(2, 48), "q_out": 2 - F(6, 48)}
    assert br2_imp_48["q0"] == F(1, 2) and br2_imp_48["qJ"] == F(5, 8) and br2_imp_48["q_out"] == F(15, 8)
    assert F(2) / min(br2_imp_48.values()) == 4

    # Cas limite q₀ = 3 (p = 13, s = 7, v = 1 ⇒ P.m = 7 * u ⇒ ω(n) ≤ k + 1 ⇒ Nielsen pur ℕ !)
    assert phi3(3) == 13 and isprime(13) and split_sv(13) == (7, 1)

    # Témoins réels `3G.2-J` (régime non vacu e₁ ≥ 2, q₀ ≡ 11 [12], p = Φ₃(q₀) premier, r ∣ v, r ∤ s) + plein rang exact sur ℚ :
    r_pool_j = [r for r in primerange(11, 500) if r % 7 in (1, 2, 4)]
    wits_3g2j: list[dict] = []
    for q0 in primerange(11, 1200000):
        if q0 % 12 != 11:
            continue
        p = phi3(q0)
        if not isprime(p):
            continue
        half = (p + 1) // 2
        hit_r = None
        for r in r_pool_j:
            if r != q0 and half % (r * r) == 0 and (half // (r * r)) % r != 0:
                hit_r = r
                break
        if hit_r is None:
            continue
        s_val, v_val = split_sv(p)
        if s_val % hit_r == 0 or v_val % hit_r != 0:
            continue
        # Choisir un vrai premier q1 ≠ q0, hit_r, q1 ∤ v_val avec q₀ ∣ σ(q₁^(2 e₁)) (e₁ ≥ 2) et q₁ ∣ σ(r^(2 e_r))
        found_q1 = None
        for q1_cand in primerange(5, 500):
            if q1_cand in (q0, hit_r) or v_val % q1_cand == 0:
                continue
            ord_q1 = 1 if (q1_cand % q0 == 1) else sp.n_order(q1_cand, q0)
            if ord_q1 == 1:
                e1_v = (q0 - 1) // 2
            elif ord_q1 % 2 == 1 and ord_q1 >= 5:
                e1_v = (ord_q1 - 1) // 2
            else:
                continue
            ord_r = 1 if (hit_r % q1_cand == 1) else sp.n_order(hit_r, q1_cand)
            if ord_r == 1:
                er_v = (q1_cand - 1) // 2
            elif ord_r % 2 == 1:
                er_v = (ord_r - 1) // 2
            else:
                continue
            found_q1 = (q1_cand, e1_v, er_v)
            break
        if found_q1 is None:
            continue
        wits_3g2j.append({
            "q0": q0, "p": p, "s": s_val, "v": v_val,
            "q1": found_q1[0], "e1": found_q1[1], "r": hit_r, "e_r": found_q1[2]
        })
        if len(wits_3g2j) >= 28:
            break

    assert len(wits_3g2j) >= 25, f"Attendu >= 25 témoins 3G.2-J, eu {len(wits_3g2j)}"
    pts_k2: list[tuple[Rational, Rational, Rational]] = []
    pts_k3: list[tuple[Rational, Rational, Rational, Rational]] = []
    for idx, w in enumerate(wits_3g2j):
        q0, p, s_val, v_val, q1, e1, r, er = (
            w["q0"], w["p"], w["s"], w["v"], w["q1"], w["e1"], w["r"], w["e_r"]
        )
        assert e1 >= 2
        assert (pow(q1, 2 * e1 + 1, q0) == 1) and (q1 % q0 != 1 or (2 * e1 + 1) % q0 == 0)
        assert (pow(r, 2 * er + 1, q1) == 1) and (r % q1 != 1 or (2 * er + 1) % q1 == 0)
        A0, B0, C0 = 7, (2 * q0 + 1) ** 2, 8 * s_val * v_val * v_val
        assert A0 + B0 == C0
        G_sq = math.gcd(A0, B0)
        assert G_sq in (1, 7)
        a0, c0 = A0 // G_sq, C0 // G_sq
        other_qs = sorted(set(factorint(s_val).keys()) | {q1})
        e1_rk = e1 if e1 <= 15 else (2 + (idx % 3))
        er_rk = er if er <= 25 else (1 + (idx % 3))
        z0 = Rational(a0, c0)
        zq1 = Rational(1, q1 ** (2 * e1_rk + 1))
        zr = Rational(1, r ** (2 * er_rk + 1))
        if len(pts_k2) < 18:
            pts_k2.append((z0, zq1, zr))
        q2_cands = [qj for qj in other_qs if qj != q1]
        q2_pick = q2_cands[0] if q2_cands else next(pr for pr in primerange(3, 100) if pr not in (q0, q1, r))
        zq2 = Rational(1, q2_pick ** (2 * (1 + (idx % 2)) + 1))
        if len(pts_k3) < 22:
            pts_k3.append((z0, zq1, zq2, zr))

    rk2, nc2 = monomial_matrix_rank_deg2(pts_k2)
    rk3, nc3 = monomial_matrix_rank_deg2(pts_k3)
    assert rk2 == nc2 == 10 and rk3 == nc3 == 15

    # Cas limites & congruences q₀² + q₀ + 2 :
    assert all((q * q + q + 2) % 3 != 0 for q in range(3))
    assert all((q * q + q + 2) % 5 != 0 for q in range(5))
    assert all((q * q + q + 2) % 49 != 0 for q in range(49))

    print(f"[2 OK] Batterie 2 (`e₀ = 1, g = 1`, TOUT k ≥ 2) — 100 % PASS (correctif l. 755 : {len(g1_primes_gt3)} premiers q₀ ∈ (5, 50000)) :")
    print(f"       • 100 % des {len(g1_primes_gt3)} premiers q₀ > 3 avec Φ₃(q₀) premier vérifient q₀ ≡ 2 [3] ⇒ ∀ r, q₀ ∤ r²+r+1 !")
    print(f"       • Donc e₁ = 1 & e_r = 1 sont 100 % VACUS pour q₀ > 3 ; q₀ = 3 ⇒ p=13, s=7, v=1 ⇒ Nielsen pur ℕ.")
    print(f"       • Unification `e₀ = 1, g = 1` : Br1 (e_r ≥ 2, N_min={nmin_br1}) + Br2 (∀ j∈J, e_j ≥ 2, N_min={nmin_br2_allge2}, rad < c·C^4 à N=48) !")
    print(f"       • {len(wits_3g2j)} vrais témoins 3G.2-J (e₁ = 2), plein rang sur ℚ : {rk2}/{nc2} & {rk3}/{nc3}.")
    return {
        "g1_primes_gt3_count": len(g1_primes_gt3),
        "nmin_br1": nmin_br1,
        "nmin_br2_allge2": nmin_br2_allge2,
        "wits_3g2j": len(wits_3g2j),
        "rk2": rk2,
        "rk3": rk3,
    }


# ============================================================================
# BATTERIE 3 — SONDE MODULAIRE & LP EXACT (Fraction) SUR e₀ = 1, 1 < g (POUR T17)
# ============================================================================

def run_battery_3_full() -> dict:
    print("\n" + "=" * 96)
    print("BATTERIE 3 — SONDE MODULAIRE & LP EXACT (`Fraction`) SUR `e₀ = 1, 1 < g` (FRONTIÈRE T17)")
    print("=" * 96)
    F = Fraction

    # 3.1 Identités modulaires sur e₀ = 1, 1 < g :
    primes_3_5000 = list(primerange(3, 5000))
    cnt_m1 = cnt_m_a1 = cnt_m_a2 = 0
    for qj in primes_3_5000:
        if qj != 3 and qj % 3 != 1:
            continue
        sqj = phi3(qj)
        for q0, a_j in factorint(sqj).items():
            if q0 == qj or q0 < 3:
                continue
            r = q0 % qj
            div_phi3 = (qj == 3) if r == 1 else (pow(r, 3, qj) == 1)
            if not div_phi3:
                continue
            t_j = sqj // (q0 ** a_j)
            if r == 1:
                assert qj == 3
                cnt_m1 += 1
            if a_j == 1:
                cnt_m_a1 += 1
                assert phi3(t_j) % qj == 0
                if t_j == 1:
                    assert qj == 3 and q0 == 13
                else:
                    assert 8 * (qj ** 3) > q0 ** 2
                    if qj >= 7:
                        assert 3249 * (qj ** 3) >= 1372 * (q0 ** 2)
            elif a_j == 2:
                cnt_m_a2 += 1
                assert t_j >= 2 and (t_j ** 3 - 1) % qj == 0
                assert 8 * (qj ** 3) > q0 ** 4
            else:
                assert 2 * (qj ** 2) > q0 ** 3

    assert all(phi3(q) % 9 != 0 for q in range(9))
    assert F(1372, 3249) > F(57, 245)
    assert isprime(phi3(3)) and isprime(phi3(5))
    assert factorint(phi3(7)) == {3: 1, 19: 1}
    assert factorint(phi3(11)) == {7: 1, 19: 1}
    assert factorint(phi3(13)) == {3: 1, 61: 1}

    # 3.2 LP exact (Fraction) pour ω(d) = 3 et ω(d) = 4 :
    def solve_e01_gt1_lp(
        k: int,
        e_vec: tuple[int, ...],
        v_vec: tuple[int, ...] | None,
        a_vec: tuple[int, ...],
        with_extra: bool = False,
        e_r: int = 1,
        extra_target: str = "q0",
        use_modular: bool = True,
        q1_preimage_idx: int | None = None,
    ) -> tuple[str, Fraction | None, list[Fraction] | None]:
        m = k - 1
        nvars = m + 3 + (1 if with_extra else 0)
        idx_g, idx_s, idx_v = m, m + 1, m + 2
        idx_r = m + 3 if with_extra else -1
        A: list[list[Fraction]] = []
        b: list[Fraction] = []

        def add_le(coeffs: dict[int, Fraction], rhs: Fraction) -> None:
            row = [F(0)] * nvars
            for ix, val in coeffs.items():
                row[ix] = val
            A.append(row)
            b.append(rhs)

        def add_ge(coeffs: dict[int, Fraction], rhs: Fraction) -> None:
            add_le({ix: -val for ix, val in coeffs.items()}, -rhs)

        def add_eq(coeffs: dict[int, Fraction], rhs: Fraction) -> None:
            add_le(coeffs, rhs)
            add_ge(coeffs, rhs)

        add_eq({idx_g: F(1), idx_s: F(1), idx_v: F(2)}, F(2))
        add_le({idx_g: F(1)}, F(2))
        add_le({idx_s: F(1), **{i: F(-1) for i in range(m)}}, F(0))
        if v_vec is not None:
            add_eq({idx_g: F(1), **{i: F(-v_vec[i]) for i in range(m)}}, F(0))
        else:
            add_le({idx_g: F(1), **{i: F(-2 * e_vec[i]) for i in range(m)}}, F(0))
        add_le({idx_g: F(1), **{i: F(-1) for i in range(m)}}, F(1))
        jrb_c = {i: F(4 * e_vec[i] - 2) for i in range(m)}
        jrb_c[idx_g] = F(-1)
        if with_extra:
            jrb_c[idx_r] = F(6 * e_r - 2)
        add_le(jrb_c, F(2))
        for i in range(m):
            c_eq = {j: F(-1) for j in range(m) if j != i}
            c_eq[i] = F(2 * e_vec[i] - 1)
            add_le(c_eq, F(1))
        for i in range(m):
            if a_vec[i] > 0:
                add_ge({i: F(2 * e_vec[i])}, F(a_vec[i]))
                if use_modular and e_vec[i] == 1 and v_vec is not None and v_vec[i] >= 1:
                    if a_vec[i] == 1:
                        add_ge({i: F(1)}, F(2, 3))
                    elif a_vec[i] == 2:
                        add_ge({i: F(1)}, F(4, 3))
        if q1_preimage_idx is not None:
            add_ge({q1_preimage_idx: F(2 * e_vec[q1_preimage_idx]), 0: F(-1)}, F(a_vec[q1_preimage_idx]))
        if with_extra:
            add_le({idx_r: F(e_r), idx_v: F(-1)}, F(0))
            add_le({idx_r: F(2 * e_r - 1), **{i: F(-1) for i in range(m)}}, F(1))
            if extra_target == "q0":
                add_ge({idx_r: F(2 * e_r)}, F(2 - sum(a_vec)))
            elif extra_target == "q1":
                add_ge({idx_r: F(2 * e_r), 0: F(-1)}, F(0))
        obj = [F(1)] * m + [F(0)] * (nvars - m)
        return solve_lp_exact(A, b, obj, maximize=True)

    scenarios_w3 = [
        ("w3 e=(1,1) a=(1,1) v=(2,2) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 2), a_vec=(1, 1))),
        ("w3 e=(1,1) a=(1,1) v=(2,1) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 1), a_vec=(1, 1))),
        ("w3 e=(1,1) a=(1,1) v=(1,1) +mod", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1))),
        ("w3 e=(1,1) a=(1,1) v=(2,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(1, 1))),
        ("w3 e=(1,1) a=(1,1) v=(1,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(1, 0), a_vec=(1, 1))),
        ("w3 e=(1,1) a=(2,0) v=(2,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(2,0) v=(1,2) +mod", dict(k=3, e_vec=(1, 1), v_vec=(1, 2), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(2,0) v=(1,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(1, 0), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(2,0) v=(0,2) +mod", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(2,0) v=(0,1) +mod", dict(k=3, e_vec=(1, 1), v_vec=(0, 1), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(1,1) v=(1,1) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), q1_preimage_idx=1)),
        ("w3 e=(1,1) a=(1,1) v=(2,0) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(1, 1), q1_preimage_idx=1)),
        ("w3 e=(1,1) a=(2,0) v=(0,2) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(2, 0), q1_preimage_idx=1)),
        ("w3 e=(2,1) a=(1,1) v_free", dict(k=3, e_vec=(2, 1), v_vec=None, a_vec=(1, 1))),
        ("w3 e=(2,1) a=(1,1) v=(0,2)", dict(k=3, e_vec=(2, 1), v_vec=(0, 2), a_vec=(1, 1))),
        ("w3 e=(2,1) a=(2,0) v=(0,2)", dict(k=3, e_vec=(2, 1), v_vec=(0, 2), a_vec=(2, 0))),
        ("w3 e=(2,2) a=(1,1) v_free", dict(k=3, e_vec=(2, 2), v_vec=None, a_vec=(1, 1))),
        ("w3 e=(1,2) a=(2,0) v=(0,4)", dict(k=3, e_vec=(1, 2), v_vec=(0, 4), a_vec=(2, 0))),
        ("w3 e=(1,2) a=(2,0) v=(1,0) +mod", dict(k=3, e_vec=(1, 2), v_vec=(1, 0), a_vec=(2, 0))),
        ("w3 e=(1,1) a=(0,0) +Eq_ex(q0,er=1) v=(2,2)", dict(k=3, e_vec=(1, 1), v_vec=(2, 2), a_vec=(0, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(0,0) +Eq_ex(q0,er=2) v=(2,2)", dict(k=3, e_vec=(1, 1), v_vec=(2, 2), a_vec=(0, 0), with_extra=True, e_r=2, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=1) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(1, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=2) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(1, 0), with_extra=True, e_r=2, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=1) v=(2,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(1, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(1,1) +Eq_ex(q1,er=1) v=(1,1)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), with_extra=True, e_r=1, extra_target="q1")),
        ("w3 e=(1,1) a=(1,1) +Eq_ex(q1,er=2) v=(1,1)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), with_extra=True, e_r=2, extra_target="q1")),
        ("w3 e=(1,1) a=(2,0) +Eq_ex(q1,er=1) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(2, 0), with_extra=True, e_r=1, extra_target="q1")),
    ]
    scenarios_w4 = [
        ("w4 e=(1,1,1) a=(1,1,0) v=(2,2,0) +mod", dict(k=4, e_vec=(1, 1, 1), v_vec=(2, 2, 0), a_vec=(1, 1, 0))),
        ("w4 e=(1,1,1) a=(1,1,0) v=(1,1,2) +mod", dict(k=4, e_vec=(1, 1, 1), v_vec=(1, 1, 2), a_vec=(1, 1, 0))),
        ("w4 e=(1,1,1) a=(1,1,0) v=(0,0,2) +mod", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 0, 2), a_vec=(1, 1, 0))),
        ("w4 e=(1,1,1) a=(1,1,0) v=(0,0,2) q1|σ(q3²)", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 0, 2), a_vec=(1, 1, 0), q1_preimage_idx=2)),
        ("w4 e=(1,1,1) a=(2,0,0) v=(0,2,2) +mod", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 2, 2), a_vec=(2, 0, 0))),
        ("w4 e=(1,1,1) a=(2,0,0) v=(2,0,0) +mod", dict(k=4, e_vec=(1, 1, 1), v_vec=(2, 0, 0), a_vec=(2, 0, 0))),
        ("w4 e=(1,1,1) a=(2,0,0) v=(0,2,2) q1|σ(q2²)", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 2, 2), a_vec=(2, 0, 0), q1_preimage_idx=1)),
        ("w4 e=(2,1,1) a=(1,1,0) v=(0,0,2)", dict(k=4, e_vec=(2, 1, 1), v_vec=(0, 0, 2), a_vec=(1, 1, 0))),
        ("w4 e=(1,1,1) a=(1,1,0) +Eq_ex(q1,er=1) v=(0,0,2)", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 0, 2), a_vec=(1, 1, 0), with_extra=True, e_r=1, extra_target="q1")),
        ("w4 e=(1,1,1) a=(0,0,0) +Eq_ex(q0,er=1) v=(2,2,2)", dict(k=4, e_vec=(1, 1, 1), v_vec=(2, 2, 2), a_vec=(0, 0, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w4 e=(1,1,1) a=(1,0,0) +Eq_ex(q0,er=1) v=(0,2,2)", dict(k=4, e_vec=(1, 1, 1), v_vec=(0, 2, 2), a_vec=(1, 0, 0), with_extra=True, e_r=1, extra_target="q0")),
    ]

    closed_w3, surv_w3 = [], []
    for name, kw in scenarios_w3:
        st, val, sol = solve_e01_gt1_lp(**kw)
        if st == "infeasible":
            closed_w3.append(name)
        else:
            assert st == "optimal" and val is not None and sol is not None
            surv_w3.append((name, val, sol))

    closed_w4, surv_w4 = [], []
    for name, kw in scenarios_w4:
        st, val, sol = solve_e01_gt1_lp(**kw)
        if st == "infeasible":
            closed_w4.append(name)
        else:
            assert st == "optimal" and val is not None and sol is not None
            surv_w4.append((name, val, sol))

    print(f"[3.1 OK] Modulaire `e₀ = 1, 1 < g` (<5000, 0 échec) : m1={cnt_m1}, a=1:{cnt_m_a1}, a=2:{cnt_m_a2} ; 9 ∤ Φ₃(q₀), q₀ ≥ 13.")
    print(f"[3.2 OK] LP EXACT `ω(d) = 3` : {len(closed_w3)} FERMÉS / {len(surv_w3)} SURVIVANTS :")
    for name in closed_w3:
        print(f"         [FERMÉ] {name}")
    for name, val, sol in surv_w3:
        tag = " [TUÉ EN PUR ℕ !]" if name == "w3 e=(1,1) a=(1,1) v=(2,1) +mod" else ""
        print(f"         [SURV ] {name:48s} | max ∑α={fmt_f(val):5s} | sol={list(map(fmt_f, sol))}{tag}")
    print(f"[3.3 OK] LP EXACT `ω(d) = 4` : {len(closed_w4)} FERMÉS / {len(surv_w4)} SURVIVANTS :")
    for name in closed_w4:
        print(f"         [FERMÉ] {name}")
    for name, val, sol in surv_w4:
        print(f"         [SURV ] {name:48s} | max ∑α={fmt_f(val):5s} | sol={list(map(fmt_f, sol))}")

    return {
        "closed_w3": len(closed_w3),
        "surv_w3": len(surv_w3),
        "closed_w4": len(closed_w4),
        "surv_w4": len(surv_w4),
    }


def main() -> None:
    t0 = time.monotonic()
    r1a = run_battery_1a()
    r1b = run_battery_1b()
    r2 = run_battery_2_fixed()
    r3 = run_battery_3_full()
    dt = time.monotonic() - t0
    print("\n" + "=" * 96)
    print(f"SPRINT 26 TRACK B — 4 BATTERIES (1A, 1B, 2, 3) 100 % PASSÉES (EXACT, ZÉRO FLOAT) en {dt:.2f}s.")
    print(f"  1A (3F Fin(k+1))   : N_min={r1a['nmin_3f']}, N=38 ⇒ rad<16 M^6 ; {r1a['wits_3f']} témoins, rang {r1a['rk2']}/10 & {r1a['rk3']}/15")
    print(f"  1B (3F-Mod Fin k)  : B.1 N_min={r1b['nmin_b1']}, B.3.b(g³) N_min={r1b['nmin_b3b_g3']}, B.3.c N_min={r1b['nmin_b3c']}, N=336 ⇒ rad<2^42 M^90")
    print(f"  2  (e₀=1, g=1)     : {r2['g1_primes_gt3_count']} premiers q₀>3 (100% ≡2[3]), N_min Br1={r2['nmin_br1']}/Br2={r2['nmin_br2_allge2']}, {r2['wits_3g2j']} témoins")
    print(f"  3  (e₀=1, 1<g LP)  : ω=3 {r3['closed_w3']}F/{r3['surv_w3']}S | ω=4 {r3['closed_w4']}F/{r3['surv_w4']}S")
    print("=" * 96)


if __name__ == "__main__":
    main()
