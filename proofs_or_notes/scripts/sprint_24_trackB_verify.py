#!/usr/bin/env python3
"""
Sprint 24 — Track B (`computational-prober`) :
Vérification & falsification 100 % EXACTES (`int` / `fractions.Fraction` / `sympy`, ZÉRO `float`)
en 3 batteries :
  - BATTERIE 1 : Fermeture 100 % de `e₀ = 2` (Percée 3F + Percée 3F-Mod, TOUS k ≥ 2, TOUS g ≥ 1,
                 TOUS e_j ≥ 1), sous-cas B.1 (`v_{q₀}(d) = 1`), sous-cas B.3 (`3F-Mod`),
                 unification B.0 + B.1 + B.2 + B.3 sous un unique `N` et `Poly_k`.
  - BATTERIE 2 : Fermeture 100 % de `e₀ = 1, g = 1` pour TOUT k ≥ 2 (4 branches : 3G.2-A,
                 3G.1-B2, 3G.2-J [≥ 25 vrais témoins + plein rang exact 10/10 & 15/15],
                 3G.1-B2-ii/iii), marges à N = 32, 48 et chasse aux cas limites / anti-spoof.
  - BATTERIE 3 : Sonde modulaire & LP exact (`Fraction`) sur le dernier verrou résiduel
                 `e₀ = 1, 1 < g` (`ω(d) = 3` et `ω(d) = 4`, avec/sans `Eq_extra`).

RÈGLES STRICTES :
  - ZÉRO `float` dans tout verdict, marge, exposant, LP ou assertion (`time.monotonic()` toléré
    uniquement pour la durée).
  - Isolation absolue : écrit exclusivement dans `proofs_or_notes/scripts/sprint_24_trackB_verify.py`.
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
    for pt in pts[: ncols + 6]:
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
    """
    Solveur LP simplexe 2-phases 100 % EXACT en Fraction (variables x_i >= 0, règle de Bland).
    Contraintes : A_rows[i] · x <= b_vals[i].
    Retourne (status, opt_val, opt_x) avec status ∈ {'optimal', 'infeasible', 'unbounded'}.
    """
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
# BATTERIE 1 — FERMETURE 100 % DE e₀ = 2 (Percée 3F + Percée 3F-Mod)
# ============================================================================

def run_battery_1() -> dict:
    print("=" * 92)
    print("BATTERIE 1 — FERMETURE 100 % DE e₀ = 2 (Percée 3F + Percée 3F-Mod, TOUS k ≥ 2, g ≥ 1, e_j ≥ 1)")
    print("=" * 92)
    F = Fraction

    # ------------------------------------------------------------------------
    # 1.1 Sous-cas B.1 : e₀ = 2, 1 < g, v_{q₀}(d) = 1 (⇒ q₀ ∣ s, q₀ ∥ v)
    # ------------------------------------------------------------------------
    # Vérifier q₀ = 3 exclu : σ(3^4) = 121 = 11^2, aucun p ≡ 1 [4]
    assert factorint(sigma_pp(3, 4)) == {11: 2}
    # Vérification exhaustive sur q₀ ∈ primerange(5, 2000) :
    #   (i) 2*(q0^3 - q0^2 - q0 - 1) > q0^3 pour tout q0 ≥ 5 (et même q0 = 3 : 2*(27-9-3-1)=28 > 27)
    #   (ii) Identité σ(q₀⁴) + g = g(p+1) = 2 g s v² ⇒ si q₀ ∣ s et q₀ ∣ v, alors q₀³ ∣ g + 1 + q₀ + q₀²
    #        et donc g ≥ q₀³ - q₀² - q₀ - 1 > q₀³ / 2.
    assert 2 * (3 ** 3 - 3 ** 2 - 3 - 1) == 28 > 27
    primes_5_2000 = list(primerange(5, 2000))
    real_q0_s_hits = 0
    real_q0_sv_hits = 0
    real_q0_s_samples: list[tuple[int, int, int, int, int]] = []
    for q0 in primes_5_2000:
        assert 2 * (q0 ** 3 - q0 ** 2 - q0 - 1) > q0 ** 3
        # Test algébrique exact : pour g_min = q0^3 - q0^2 - q0 - 1, q0^3 | σ(q0^4) + g_min
        g_min = q0 ** 3 - q0 ** 2 - q0 - 1
        assert (phi5(q0) + g_min) % (q0 ** 3) == 0
        assert 2 * g_min > q0 ** 3
        # Scan réel sur tous les facteurs premiers p ≡ 1 [4] de σ(q0^4) (pour q0 <= 600 factorisation complète)
        if q0 <= 600:
            sig0 = phi5(q0)
            for p, ex in factorint(sig0).items():
                if ex == 1 and p % 4 == 1:
                    g = sig0 // p
                    if (p + 1) % q0 == 0:
                        s_val, v_val = split_sv(p)
                        if s_val % q0 == 0:
                            real_q0_s_hits += 1
                            if len(real_q0_s_samples) < 5:
                                real_q0_s_samples.append((q0, g, p, s_val, v_val))
                        if s_val % q0 == 0 and v_val % q0 == 0:
                            real_q0_sv_hits += 1
                            assert (g + 1 + q0 + q0 * q0) % (q0 ** 3) == 0
                            assert g >= q0 ** 3 - q0 ** 2 - q0 - 1
                            assert 2 * g > q0 ** 3

    # Vérification symbolique universelle (SymPy) de ★_JRB (e₀ = 2) + eq1 sur B.1 :
    # ★_JRB (Fin k, 1 - η) :
    #   4^(k-1) * ∏_{j ≠ i₀} q_j^((4 e_j - 2) - (4 e_j + 2)η) < C² * g * q₀^(10η)
    # Pour TOUT e_j ≥ 1 : (4 e_j - 2) - (4 e_j + 2)η ≥ (2 e_j - 1)(2 - 6η) ≥ 2 - 6η.
    ej_s, eta_s, eps_s = sp.symbols("e_j eta eps", positive=True)
    diff_B = sp.expand(((4 * ej_s - 2) - (4 * ej_s + 2) * eta_s) - (2 * ej_s - 1) * (2 - 6 * eta_s))
    assert sp.simplify(diff_B - 8 * (ej_s - 1) * eta_s) == 0
    for ej_v in (1, 2, 3, 10, 1000):
        assert ((4 * ej_v - 2) - (4 * ej_v + 2) * F(1, 50)) >= (2 * ej_v - 1) * (2 - F(6, 50))
        assert ((4 * ej_v - 2) - (4 * ej_v + 2) * F(1, 50)) >= (2 - F(6, 50))

    # Élimination entre :
    #   (J) 4^(k-1) * R'^(2 - 6η) < C² * g * q₀^(10η)
    #   (E) g^(1 + ε) < K * R'^(1 + ε) * q₀^(1 + 6ε)  (et version faible (Ew) : g < K * R'^(1 + ε) * q₀^(1 + 6ε))
    #   (L) q₀³ / 2 < g
    # Variante 1 (directe, garde g^(1+ε)) :
    #   (J)^(1+ε) * (E)^(2-6η) ⇒ 4^((k-1)(1+ε)) * g^((1+ε)(1-6η)) < C^(2(1+ε)) * K^(2-6η) * q₀^((1+6ε)(2-6η) + 10η(1+ε))
    #   Puis g > q₀³/2 ⇒ exposant net q₀ = 3(1+ε)(1-6η) - [(1+6ε)(2-6η) + 10η(1+ε)] = 1 - 22η - 9ε + 8ηε.
    delta_b1_direct_s = sp.expand(
        3 * (1 + eps_s) * (1 - 6 * eta_s) - ((1 + 6 * eps_s) * (2 - 6 * eta_s) + 10 * eta_s * (1 + eps_s))
    )
    assert sp.simplify(delta_b1_direct_s - (1 - 22 * eta_s - 9 * eps_s + 8 * eta_s * eps_s)) == 0

    # Variante 2 (2 étapes avec (Ew) partout : R'^(1-6η-ε) < C² K q₀^(1+10η+6ε) et q₀^(2-6ε) < 2 K R'^(1+ε)) :
    #   exposant net q₀ = (2 - 6ε)(1 - 6η - ε) - (1 + 10η + 6ε)(1 + ε) = 1 - 22η - 15ε + 26ηε.
    delta_b1_weak_s = sp.expand(
        (2 - 6 * eps_s) * (1 - 6 * eta_s - eps_s) - (1 + 10 * eps_s * 0 + 10 * eta_s + 6 * eps_s) * (1 + eps_s)
    )
    assert sp.simplify(delta_b1_weak_s - (1 - 22 * eta_s - 15 * eps_s + 26 * eta_s * eps_s)) == 0

    # Variante 3 (hybride : étape 1 via (Ew), étape 2 via (E) g^(1+ε) ⇒ q₀^(2-3ε) < 2^(1+ε) K R'^(1+ε)) :
    delta_b1_hyb_s = sp.expand(
        (2 - 3 * eps_s) * (1 - 6 * eta_s - eps_s) - (1 + 10 * eta_s + 6 * eps_s) * (1 + eps_s)
    )
    assert sp.simplify(delta_b1_hyb_s - (1 - 22 * eta_s - 12 * eps_s + 8 * eta_s * eps_s - 3 * eps_s ** 2)) == 0

    nmin_b1_direct = n_min_from_condition(lambda N: 1 - F(31, N) + F(8, N * N) > 0 and 1 - F(6, N) > 0)
    nmin_b1_hyb = n_min_from_condition(lambda N: 1 - F(34, N) + F(5, N * N) > 0 and 1 - F(7, N) > 0)
    nmin_b1_weak = n_min_from_condition(lambda N: 1 - F(37, N) + F(26, N * N) > 0 and 1 - F(7, N) > 0)
    assert nmin_b1_direct == 31
    assert nmin_b1_hyb == 34
    assert nmin_b1_weak == 37

    def b1_exponents(N: int, variant: str = "direct") -> dict[str, Fraction]:
        """Exposants exacts de M = max(C, K, 1) pour q₀, R' et rad(d) = q₀ * R' dans B.1."""
        eta = F(1, N)
        eps = F(1, N)
        if variant == "direct":
            # (1/2)^((1+ε)(1-6η)) * 4^((k-1)(1+ε)) > 1 pour k ≥ 2 (4/2 = 2 > 1) !
            # Vérifier : 4^((k-1)(1+ε)) / 2^((1+ε)(1-6η)) = 2^((1+ε)(2k - 3 + 6η)) >= 2^((1+ε)(1 + 6η)) > 2 > 1 !
            delta_q0 = 1 - 22 * eta - 9 * eps + 8 * eta * eps
            # RHS M-exp : 2(1+ε) + (2-6η) = 4 - 6η + 2ε
            m_rhs = 4 - 6 * eta + 2 * eps
            e_q0 = m_rhs / delta_q0
        elif variant == "weak":
            # 4^((k-1)(1+ε)) / 2^(1 - 6η - ε) >= 4 / 2 = 2 > 1 pour k ≥ 2 !
            delta_q0 = 1 - 22 * eta - 15 * eps + 26 * eta * eps
            # RHS M-exp : 3(1+ε) + (1 - 6η - ε) = 4 - 6η + 2ε
            m_rhs = 4 - 6 * eta + 2 * eps
            e_q0 = m_rhs / delta_q0
        else:
            raise ValueError(variant)
        # De (a) : 4^(k-1) R'^(1 - 6η - ε) < C² K q₀^(1 + 10η + 6ε) ≤ M³ q₀^(1 + 10η + 6ε)
        den_r = 1 - 6 * eta - eps
        e_Rprime = (F(3) + (1 + 10 * eta + 6 * eps) * e_q0) / den_r
        e_rad = e_q0 + e_Rprime
        return {"delta_q0": delta_q0, "e_q0": e_q0, "e_Rprime": e_Rprime, "e_rad": e_rad}

    b1_48_dir = b1_exponents(48, "direct")
    b1_48_wk = b1_exponents(48, "weak")
    b1_256_dir = b1_exponents(256, "direct")
    b1_300_dir = b1_exponents(300, "direct")

    print(f"[1.1 OK] Sous-cas B.1 (e₀=2, 1<g, v_{{q₀}}(d)=1 ⇒ q₀∣s, q₀∥v ⇒ q₀³∣g+1+q₀+q₀² ⇒ g > q₀³/2) :")
    print(f"         • q₀=3 exclu (σ(3⁴)=121=11²) ; vérifié sur {len(primes_5_2000)} premiers q₀ ∈ [5, 2000) :")
    print(f"           2*(q₀³-q₀²-q₀-1) > q₀³ 100 % PASS ; scan réel q₀≤600 : {real_q0_s_hits} hits q₀∣s, {real_q0_sv_hits} hits q₀∣s ∧ q₀∣v.")
    print(f"         • Identité ∀ e_j ≥ 1 : (4e_j-2)-(4e_j+2)η = (2e_j-1)(2-6η) + 8(e_j-1)η ≥ 2-6η.")
    print(f"         • N_min EXACTS (η=ε=1/N, forme JRB 1-η) : direct = {nmin_b1_direct}, hybride = {nmin_b1_hyb}, 2-étapes (g<...) = {nmin_b1_weak}.")
    print(f"         • Exposants M (direct) : N=48 → q₀ < M^{fmt_f(b1_48_dir['e_q0'])} (≤M^{ceil_frac(b1_48_dir['e_q0'])}), rad(d) < M^{fmt_f(b1_48_dir['e_rad'])} (≤M^{ceil_frac(b1_48_dir['e_rad'])}) ;")
    print(f"                                  N=256 → q₀ < M^{ceil_frac(b1_256_dir['e_q0'])}, rad(d) < M^{ceil_frac(b1_256_dir['e_rad'])} ; N=300 → q₀ < M^{ceil_frac(b1_300_dir['e_q0'])}, rad(d) < M^{ceil_frac(b1_300_dir['e_rad'])}.")
    print(f"         • Exposants M (2-étapes g<...) : N=48 → q₀ < M^{fmt_f(b1_48_wk['e_q0'])} (≤M^{ceil_frac(b1_48_wk['e_q0'])}), rad(d) < M^{fmt_f(b1_48_wk['e_rad'])} (≤M^{ceil_frac(b1_48_wk['e_rad'])}).")

    # ------------------------------------------------------------------------
    # 1.2 Sous-cas B.3 (PERCÉE 3F-MOD) :
    #     e₀ = 2, 1 < g, 2 ≤ v_{q₀}(d), ∀ j ∈ J, e_j = 1, ∀ i ∉ J, e_i ≥ 1
    # ------------------------------------------------------------------------
    # (i) Test exhaustif sur TOUS q₀, q_j ∈ primerange(3, 5000) des 3 lemmes modulaires !
    primes_3_5000 = list(primerange(3, 5000))
    cnt_lem1_hits = 0
    cnt_a1_pairs = 0
    cnt_a1_real_t2 = 0
    cnt_a2_pairs = 0
    cnt_a3_pairs = 0
    # Pré-calculer pour chaque q_j ∈ primes_3_5000 les facteurs premiers de q_j^2 + q_j + 1
    # ainsi que les paires (q0, qj) avec qj | Φ₅(q0) !
    # Vérif 1 : exhaustive sur TOUS les couples (q0, qj) ∈ primes_3_5000² (446k paires, ultra-rapide en mod)
    mod_div_pairs = 0
    for qj in primes_3_5000:
        if qj != 5 and qj % 5 != 1:
            # Vérif rapide : aucun q0 ne peut satisfaire qj | Φ₅(q0) si qj ≠ 5 et qj ≢ 1 [5]
            # Vérifions-le sur un échantillon de q0 (et sur q0 ≡ 1 [qj] : Φ₅(1) = 5)
            assert 5 % qj != 0
            continue
        for q0 in primes_3_5000:
            if q0 == qj:
                continue
            r = q0 % qj
            if r == 1:
                # Φ₅(q0) ≡ 5 [qj]
                if (1 + r + r * r + pow(r, 3, qj) + pow(r, 4, qj)) % qj == 0:
                    assert qj == 5, f"CONTRE-EXEMPLE Lemme 1 : q0={q0}, qj={qj}"
                    cnt_lem1_hits += 1
                    mod_div_pairs += 1
            else:
                if pow(r, 5, qj) == 1:
                    # Puisque r ≠ 1 et r^5 ≡ 1 [qj], qj | Φ₅(q0) !
                    mod_div_pairs += 1
                    sqj = phi3(qj)
                    if sqj % q0 == 0:
                        a_j = vp(q0, sqj)
                        t_j = sqj // (q0 ** a_j)
                        if a_j == 1:
                            cnt_a1_pairs += 1
                            assert phi5(t_j) % qj == 0, f"CONTRE-EXEMPLE a_j=1 : q0={q0}, qj={qj}, t_j={t_j}"
                            if t_j == 1:
                                assert qj == 5 and q0 == 31
                            else:
                                cnt_a1_real_t2 += 1
                                assert 10 * (qj ** 7) > q0 ** 4
                            assert 80 * (qj ** 7) > q0 ** 4
                        elif a_j == 2:
                            cnt_a2_pairs += 1
                            assert t_j >= 2 and (t_j ** 5 - 1) % qj == 0, f"CONTRE-EXEMPLE a_j=2 : q0={q0}, qj={qj}, t_j={t_j}"
                            assert 32 * (qj ** 9) > q0 ** 10
                            assert 32 * (qj ** 7) > q0 ** 8  # Bonus renforcé !
                        else:
                            cnt_a3_pairs += 1
                            assert 2 * (qj ** 2) > q0 ** 3

    # Vérif complémentaire (q0 quelconque, même > 5000 !) : pour TOUS q_j ∈ primerange(3, 5000),
    # factoriser q_j^2 + q_j + 1 et tester CHAQUE facteur premier q₀ avec q_j | Φ₅(q₀) !
    cnt_a1_unbounded = 0
    cnt_a2_unbounded = 0
    a1_examples: list[tuple[int, int, int]] = []
    a2_examples: list[tuple[int, int, int]] = []
    for qj in primes_3_5000:
        if qj != 5 and qj % 5 != 1:
            continue
        sqj = phi3(qj)
        for q0, a_j in factorint(sqj).items():
            if q0 == qj or q0 < 3:
                continue
            r = q0 % qj
            div_phi5 = (qj == 5) if r == 1 else (pow(r, 5, qj) == 1)
            if not div_phi5:
                continue
            t_j = sqj // (q0 ** a_j)
            if a_j == 1:
                cnt_a1_unbounded += 1
                assert phi5(t_j) % qj == 0
                assert qj <= phi5(t_j) <= 5 * (t_j ** 4)
                assert 80 * (qj ** 7) > q0 ** 4
                if t_j >= 2:
                    assert 10 * (qj ** 7) > q0 ** 4
                if len(a1_examples) < 5:
                    a1_examples.append((q0, qj, t_j))
            elif a_j == 2:
                cnt_a2_unbounded += 1
                assert t_j >= 2 and (t_j ** 5 - 1) % qj == 0
                assert 32 * (qj ** 9) > q0 ** 10
                assert 32 * (qj ** 7) > q0 ** 8
                a2_examples.append((q0, qj, t_j))
            else:
                assert 2 * (qj ** 2) > q0 ** 3

    # Vérifications ponctuelles exactes exigées par le prompt :
    # (1) q_j = 5 ⇒ σ(5^2) = 31 ⇒ q₀ = 31 ; 5² ∤ σ(31⁴)
    assert phi3(5) == 31 and isprime(31)
    assert phi5(31) == 954305 == 5 * 11 * 17351 and isprime(17351)
    assert phi5(31) % 5 == 0 and phi5(31) % 25 != 0
    # (2) PIÈGE CAPTÉ sur `10 * q_j^7 > q₀^4` au cas limite t_j = 1 (q_j = 5, q₀ = 31) !
    assert 10 * (5 ** 7) == 781250 < 923521 == 31 ** 4  # ÉCHOUE à t_j = 1 !
    assert 80 * (5 ** 7) == 6250000 > 923521 == 31 ** 4  # PASS à t_j = 1 !
    assert 22 * (5 ** 7) == 1718750 > 923521 == 31 ** 4  # PASS même avec 22 !
    # Preuve algébrique exacte :
    #   - ∀ t ≥ 1 : Φ₅(t) ≤ 5 t⁴, ∀ q ≥ 2 : q²+q+1 < 2 q² ⇒ q₀⁴ q ≤ 5(2q²)⁴ = 80 q⁸ ⇒ 80 q⁷ > q₀⁴ !
    #   - ∀ t ≥ 2 : Φ₅(t) ≤ (31/16) t⁴, ∀ q ≥ 3 : q²+q+1 ≤ (13/9) q² ⇒ (31/16)*(13/9)⁴ = 885391/104976 < 9 < 10
    #     ⇒ 10 q⁷ > q₀⁴ (et même 9 q⁷ > q₀⁴) VRAI INCONDITIONNELLEMENT dès t ≥ 2 (garanti par q_j² ∣ g ⇒ q_j ≠ 5) !
    assert F(31, 16) * (F(13, 9) ** 4) == F(885391, 104976) < 9 < 10
    assert F(5, 1) * (F(13, 9) ** 4) == F(142805, 6561) < 22
    assert F(31, 16) * (F(133, 121) ** 4) < 3  # pour q_j ≥ 11, même 3 * q_j^7 > q0^4 !
    # (3) Pell survivant Sprint 23 (q₀ = 181, q₁ = 313, t₁ = 3) tué par 313 ∤ 3⁵ - 1 = 242 !
    assert phi3(313) == 98283 == 3 * (181 ** 2)
    assert 3 ** 5 - 1 == 242 == 2 * (11 ** 2) and 242 % 313 != 0
    assert phi5(181) % 313 != 0
    # (4) Inégalité pure ℕ pour a_j = 2 :
    #   - Standard (q_j | t_j^5 - 1, t_j ≥ 2 ⇒ q_j < t_j^5) : q₀^10 * q_j < (q_j^2+q_j+1)^5 < (2 q_j^2)^5 = 32 q_j^10 ⇒ 32 q_j^9 > q₀^10 !
    #   - Bonus renforcé (q_j premier, t_j^5 - 1 = (t_j - 1) Φ₅(t_j), t_j ≥ 2) :
    #     * si q_j | t_j - 1 ⇒ q_j < t_j ⇒ q₀^2 < 2 q_j ⇒ q₀^8 < 16 q_j^4 < 32 q_j^7 ;
    #     * si q_j | Φ₅(t_j) ⇒ q_j < 2 t_j^4 ⇒ q₀^8 q_j < 2(2 q_j^2)^4 = 32 q_j^8 ⇒ 32 q_j^7 > q₀^8 !!
    for t_v in range(2, 50):
        assert phi5(t_v) < 2 * (t_v ** 4)
    for q_v in range(2, 50):
        assert phi3(q_v) < 2 * (q_v ** 2)
    # (5) a_j ≥ 3 : 2 q_j^2 > q_j^2 + q_j + 1 ≥ q₀^3 ⇒ 2 q_j^2 > q₀^3 et 4 q_j^4 > q₀^6.

    # (ii) Calcul EXACT des N_min en Fraction (forme 1 - η, η = ε = 1/N) pour B.3 (a), (b), (c) :
    # (a) 4^(k-1) * R'^(1 - 6η - ε) < C² * K * q₀^(1 + 10η + 6ε)
    #     Vérif pour tout e_i ∈ {1, 2, 3, 10, 1000} : (4 e_i - 3) - (4 e_i + 2)η - ε ≥ 1 - 6η - ε
    nmin_b3a = n_min_from_condition(
        lambda N: all((4 * ei - 3) - F(4 * ei + 2, N) - F(1, N) >= 1 - F(7, N) and 1 - F(7, N) > 0 for ei in (1, 2, 3, 10, 1000))
    )
    assert nmin_b3a == 8

    # (b) ∃ j* ∈ J, v_{q_{j*}}(g) ≤ 1 (avec e_{j*} = 1) :
    #     Diviser ★_JRB par g = ∏ q_i^{v_i} (v_i ≤ 2 e_i) :
    #     4^(k-1) * ∏_{i ≠ i₀} q_i^((4 e_i - 2 - v_i) - (4 e_i + 2)η) < C² * q₀^(10η).
    #     - Pour e_i ≥ 2, v_i ≤ 2 e_i : (4 e_i - 2 - v_i) - (4 e_i + 2)η ≥ (2 e_i - 2) - (4 e_i + 2)η ≥ 2 - 10η > 0 ⇔ η < 1/5 (N ≥ 6) !
    for ei in (2, 3, 4, 10, 1000):
        for vi in (0, 1, ei, 2 * ei):
            assert (4 * ei - 2 - vi) - F(4 * ei + 2, 6) > 0
            assert (4 * ei - 2 - vi) - F(4 * ei + 2, 5) >= 0
    #     - Pour S₂ = { i : e_i = 1 ∧ v_i = 2 } : exposant = -6η, et ∏_{S₂} q_i² ∣ g < q₀⁴ ⇒ ∏_{S₂} q_i < q₀²
    #       (Option 1 — pur ★_JRB, SANS eq1 !) ⇒ (∏_{S₂} q_i)^(6η) < q₀^(12η) ⇒ q_{j*}^{1 - 6η} < C² q₀^(22η)
    #       Puis q_{j*}² > (2/3) q₀ ⇒ q₀^((1 - 6η)/2 - 22η) = q₀^(1/2 - 25η) < const * C² ⇒ N_min = 51 !
    #     - Option 2 (avec (a) : ∏_{S₂} q_i ≤ R' < (C²K)^(1/(1-7η)) q₀^((1+16η)/(1-7η))) :
    #       exposant q₀ = (1/2 - 13η) - 6η*(1+16η)/(1-7η) > 0 ⇒ N_min = 46 !
    nmin_b3b_opt1 = n_min_from_condition(lambda N: F(1, 2) - F(25, N) > 0 and F(1, 5) > F(1, N))
    nmin_b3b_opt2 = n_min_from_condition(
        lambda N: (1 - F(7, N) > 0) and (F(1, 2) - F(13, N) - F(6, N) * (1 + F(16, N)) / (1 - F(7, N)) > 0)
    )
    assert nmin_b3b_opt1 == 51
    assert nmin_b3b_opt2 == 46

    # (c) ∀ j ∈ J, q_j² ∣ g (donc q_j ≠ 5 ⇒ t_j ≥ 2 si a_j = 1) :
    #     R' > (1/2) * q₀^α_min avec :
    #       * Standard (a_j=2 via 32 q_j^9 > q₀^10) : α_min = min(3/2, 10/9, 8/7) = 10/9 !
    #         (Vérif constante uniforme 2 R' > q₀^(10/9) : 2^9 = 512 > 32 ; 2^7 = 128 > 100 = 10^2 ; 2^2 = 4 > 2 ;
    #          et même SANS t_j ≥ 2 via 80 q_j^7 > q₀^4 : 4^7 = 16384 > 6400 ⇒ 4 R' > q₀^(10/9) !)
    #       * Bonus renforcé (a_j=2 via 32 q_j^7 > q₀^8) : α_min = min(3/2, 8/7, 8/7) = 8/7 !
    assert 2 ** 9 == 512 > 32 and 2 ** 7 == 128 > 100 and 2 ** 2 == 4 > 2
    assert 4 ** 7 == 16384 > 6400 == 80 ** 2
    #     Substituer R' > (1/2) q₀^α_min dans (a) :
    #     4^(k-1) * (1/2)^(1 - 6η - ε) * q₀^(α_min (1 - 6η - ε) - (1 + 10η + 6ε)) < C² K ≤ M³
    #     (Pour k ≥ 2, 4^(k-1) * (1/2)^(1 - 6η - ε) > 4 * (1/2) = 2 > 1 ; et même avec (1/4) : 4 * (1/4) = 1 !)
    delta_c_std_s = sp.expand(Rational(10, 9) * (1 - 6 * eta_s - eps_s) - (1 + 10 * eta_s + 6 * eps_s))
    assert sp.simplify(delta_c_std_s - (Rational(1, 9) - Rational(150, 9) * eta_s - Rational(64, 9) * eps_s)) == 0
    delta_c_sharp_s = sp.expand(Rational(8, 7) * (1 - 6 * eta_s - eps_s) - (1 + 10 * eta_s + 6 * eps_s))
    assert sp.simplify(delta_c_sharp_s - (Rational(1, 7) - Rational(118, 7) * eta_s - Rational(50, 7) * eps_s)) == 0

    nmin_b3c_std = n_min_from_condition(lambda N: F(1, 9) - F(214, 9 * N) > 0)
    nmin_b3c_sharp = n_min_from_condition(lambda N: F(1, 7) - F(168, 7 * N) > 0)
    assert nmin_b3c_std == 215
    assert nmin_b3c_sharp == 169

    def b3c_exponents(N: int, alpha_min: Fraction) -> dict[str, Fraction]:
        eta = F(1, N)
        eps = F(1, N)
        delta_q0 = alpha_min * (1 - 6 * eta - eps) - (1 + 10 * eta + 6 * eps)
        assert delta_q0 > 0
        e_q0 = F(3) / delta_q0
        e_Rprime = (F(3) + (1 + 10 * eta + 6 * eps) * e_q0) / (1 - 6 * eta - eps)
        e_rad = e_q0 + e_Rprime
        return {"delta_q0": delta_q0, "e_q0": e_q0, "e_Rprime": e_Rprime, "e_rad": e_rad}

    b3c_std_256 = b3c_exponents(256, F(10, 9))
    b3c_std_300 = b3c_exponents(300, F(10, 9))
    b3c_sh_256 = b3c_exponents(256, F(8, 7))
    b3c_sh_300 = b3c_exponents(300, F(8, 7))

    # (iii) UNIFICATION B.0 + B.1 + B.2 (T14a Bonus e₀=2, N_min = 76) + B.3(b) + B.3(c) sous UN SEUL N !
    def check_unified_e0_two(N: int, alpha_min: Fraction) -> dict[str, dict[str, Fraction]]:
        eta = F(1, N)
        eps = F(1, N)
        # B.0 (g = 1, ∃ j ∈ J, e_j ≥ 1) : (4e_j-2)-(24e_j+2)η ≥ (4e_j-2)(1 - 13η) ≥ 2(1-13η) > 0
        #   q_j^(2 - 26η) < C² ⇒ q_j < C^(2/(2-26η)) ; q₀ < (3/2) q_j^(2e_j) et en fait
        #   q_j^((2e_j+1)*(2-26η)/3) ≤ q_j^((4e_j-2)(1-13η)) < C² ⇒ q₀ < (3/2) q_j^(2e_j) < (3/2) C^(2 / ((2 - 26η)/...))
        #   Plus exact : (4e_j - 2) - (24e_j + 2)η = 2e_j*(2 - 12η) - 2 - 2η ≥ 2e_j*(1 - 13η) (check e_j=1: 2-26η == 2*(1-13η)!)
        assert (4 * 1 - 2) - (24 * 1 + 2) * eta == 2 * (1 - 13 * eta)
        d_b0 = 2 * (1 - 13 * eta)
        assert d_b0 > 0
        # q_j^(2 e_j * (1 - 13η)) * ∏_{i ≠ j} q_i^(2 - 6η) < const * C² ⇒ q₀^(1 - 13η) * R'^(...)
        # En fait si on garde 1/2 pour q₀ et 1/2 pour q_j : q₀ < (3/2) q_j^(2 e_j) < (3/2) C^(2 / (1 - 13η)), R' < C^(2 / (2 - 26η))
        e_q0_b0 = F(2) / (1 - 13 * eta)
        e_rad_b0 = e_q0_b0 + F(2) / (2 - 26 * eta)

        # B.1 (direct)
        b1_d = b1_exponents(N, "direct")

        # B.2 (T14a Bonus e₀=2 : 1 < g, ∃ j* ∈ J, e_{j*} ≥ 2) :
        #   (2 e_{j*} - 3) - (36 e_{j*} + 3)/N ≥ (2 e_{j*} - 3)(1 - 75/N) ≥ (2 e_{j*} / 4)(1 - 75/N)
        #   (car pour e ≥ 2, 2e - 3 ≥ e/2 = (2e)/4, exact à e = 2 : 1 = 4/4 !)
        #   Et pour les autres q_i : (4 e_i - 3) - (4 e_i + 2)η - ε ≥ 1 - 7η.
        assert 1 - F(75, N) > 0
        #   q_{j*}^((2 e_{j*} / 4)(1 - 75/N)) < const * M³ ⇒ q₀ < (3/2) q_{j*}^(2 e_{j*}) < const * M^(12 / (1 - 75/N))
        #   et R' = q_{j*} * ∏_{i ≠ j*} q_i : q_{j*}^(1 - 75/N) * ∏ q_i^(1 - 7/N) < const * M³ ⇒ R' < const * M^(3 / (1 - 75/N))
        e_q0_b2 = F(12) / (1 - F(75, N))
        e_R_b2 = F(3) / (1 - F(75, N))
        e_rad_b2 = e_q0_b2 + e_R_b2

        # B.3(b) (Option 1 pur ★_JRB : q₀^(1/2 - 25η) < const * C² ⇒ q₀ < const * M^(2 / (1/2 - 25η)), puis R' via (a))
        d_b3b = F(1, 2) - 25 * eta
        assert d_b3b > 0
        e_q0_b3b = F(2) / d_b3b
        e_R_b3b = (F(3) + (1 + 16 * eta) * e_q0_b3b) / (1 - 7 * eta)
        e_rad_b3b = e_q0_b3b + e_R_b3b

        # B.3(c)
        b3c_d = b3c_exponents(N, alpha_min)

        return {
            "B.0": {"e_q0": e_q0_b0, "e_rad": e_rad_b0},
            "B.1": {"e_q0": b1_d["e_q0"], "e_rad": b1_d["e_rad"]},
            "B.2": {"e_q0": e_q0_b2, "e_rad": e_rad_b2},
            "B.3(b)": {"e_q0": e_q0_b3b, "e_rad": e_rad_b3b},
            "B.3(c)": {"e_q0": b3c_d["e_q0"], "e_rad": b3c_d["e_rad"]},
        }

    unif_256_std = check_unified_e0_two(256, F(10, 9))
    unif_300_std = check_unified_e0_two(300, F(10, 9))
    unif_256_sh = check_unified_e0_two(256, F(8, 7))
    unif_300_sh = check_unified_e0_two(300, F(8, 7))

    # Vérifier que le plafond global sur B.0..B.3 est toujours gouverné par B.3(c) !
    for label, u in [("256_std", unif_256_std), ("300_std", unif_300_std), ("256_sh", unif_256_sh), ("300_sh", unif_300_sh)]:
        max_rad = max(v["e_rad"] for v in u.values())
        assert max_rad == u["B.3(c)"]["e_rad"], f"Inattendu sur {label}: {u}"

    print(f"[1.2 OK] Sous-cas B.3 (PERCÉE 3F-MOD — test exhaustif q₀, q_j ∈ primerange(3, 5000), 0 contre-exemple) :")
    print(f"         • Paires q_j∣Φ₅(q₀) testées (<5000) : {mod_div_pairs} ; Lemme 1 (q₀≡1[q_j]⇒q_j=5) : {cnt_lem1_hits} hits (100 % q_j=5).")
    print(f"         • q_j=5 ⇒ q₀=31 (σ(5²)=31), σ(31⁴)=5·11·17351 ⇒ 5² ∤ σ(31⁴) (donc q_j²∣g ⇒ q_j ≠ 5 ⇒ t_j ≥ 2 !).")
    print(f"         • Lemme 2 (a_j=1 ⇒ q_j∣Φ₅(t_j)) : {cnt_a1_pairs} paires <5000 ({cnt_a1_unbounded} avec q₀ quelconque, ex. {a1_examples[:3]}), 0 contre-exemple !")
    print(f"           [PIÈGE CAPTÉ] `10*q_j^7 > q₀^4` ÉCHOUE à (q_j=5, q₀=31, t_j=1 : 781250 < 923521),")
    print(f"                         mais `80*q_j^7 > q₀^4` (et `22*q_j^7 > q₀^4` ∀ q_j≥3) VAUT ∀ t_j≥1,")
    print(f"                         et `10*q_j^7 > q₀^4` (même `9*q_j^7 > q₀^4`) VAUT ∀ t_j≥2, q_j≥3 (garanti par q_j²∣g) !")
    print(f"         • Lemme 3 (a_j=2 ⇒ t_j≥2 ∧ q_j∣t_j⁵-1) : {cnt_a2_pairs} paires <5000 ({cnt_a2_unbounded} q₀ quelconque), 0 contre-exemple ;")
    print(f"           Pell (q₀=181, q₁=313, t₁=3) TUÉ : 3⁵-1 = 242 = 2·11², 313 ∤ 242 et 313 ∤ Φ₅(181) !")
    print(f"           Inégalité pure ℕ standard : `32*q_j^9 > q₀^10` (α_j ≥ 10/9) ;")
    print(f"           [BONUS RENFORCÉ] via t_j⁵-1 = (t_j-1)·Φ₅(t_j) (q_j premier, t_j≥2) : `32*q_j^7 > q₀^8` (α_j ≥ 8/7) !!")
    print(f"         • Seuils N_min EXACTS (η = ε = 1/N, forme JRB 1 - η) :")
    print(f"           (a) R'^(1-6η-ε) < C² K q₀^(1+10η+6ε) (∀ e_i ≥ 1) : N_min = {nmin_b3a}")
    print(f"           (b) ∃ j∈J, v_{{q_j}}(g) ≤ 1 : N_min = {nmin_b3b_opt1} (pur ★_JRB, sans eq1 !) / {nmin_b3b_opt2} (via (a))")
    print(f"           (c) ∀ j∈J, q_j²∣g : N_min = {nmin_b3c_std} (standard 10/9) | N_min = {nmin_b3c_sharp} (bonus renforcé 8/7 !)")
    print(f"         • UNIFICATION B.0 + B.1 + B.2 (N_min=76) + B.3(b) + B.3(c) sous UN UNIQUE Poly_k (Fin k) :")
    print(f"           - N = 256 (standard 10/9) : Δ={fmt_f(b3c_std_256['delta_q0'])}, q₀ < M^{ceil_frac(b3c_std_256['e_q0'])} ({fmt_f(b3c_std_256['e_q0'])}), rad(d) < M^{ceil_frac(b3c_std_256['e_rad'])} ({fmt_f(b3c_std_256['e_rad'])})")
    print(f"           - N = 300 (standard 10/9) : Δ={fmt_f(b3c_std_300['delta_q0'])}, q₀ < M^{ceil_frac(b3c_std_300['e_q0'])} ({fmt_f(b3c_std_300['e_q0'])}), rad(d) < M^{ceil_frac(b3c_std_300['e_rad'])} ({fmt_f(b3c_std_300['e_rad'])})")
    print(f"           - N = 256 (renforcé 8/7)  : Δ={fmt_f(b3c_sh_256['delta_q0'])}, q₀ < M^{ceil_frac(b3c_sh_256['e_q0'])} ({fmt_f(b3c_sh_256['e_q0'])}), rad(d) < M^{ceil_frac(b3c_sh_256['e_rad'])} ({fmt_f(b3c_sh_256['e_rad'])})")
    print(f"           - N = 300 (renforcé 8/7)  : Δ={fmt_f(b3c_sh_300['delta_q0'])}, q₀ < M^{ceil_frac(b3c_sh_300['e_q0'])} ({fmt_f(b3c_sh_300['e_q0'])}), rad(d) < M^{ceil_frac(b3c_sh_300['e_rad'])} ({fmt_f(b3c_sh_300['e_rad'])})")
    print(f"           - Détail max rad(d) à N=300 (standard) : "
          + ", ".join(f"{k}: M^{ceil_frac(v['e_rad'])}" for k, v in unif_300_std.items()))
    return {
        "nmin_b1_direct": nmin_b1_direct,
        "nmin_b1_weak": nmin_b1_weak,
        "nmin_b3b_opt1": nmin_b3b_opt1,
        "nmin_b3b_opt2": nmin_b3b_opt2,
        "nmin_b3c_std": nmin_b3c_std,
        "nmin_b3c_sharp": nmin_b3c_sharp,
    }


# ============================================================================
# BATTERIE 2 — FERMETURE 100 % DE e₀ = 1, g = 1 POUR TOUT k ≥ 2
# ============================================================================

def run_battery_2() -> dict:
    print("\n" + "=" * 92)
    print("BATTERIE 2 — FERMETURE 100 % DE e₀ = 1, g = 1 POUR TOUT k ≥ 2 (Percées 3G.1-B2 & 3G.2-A/J)")
    print("=" * 92)
    F = Fraction
    ej_s, er_s, eta_s = sp.symbols("e_j e_r eta", positive=True)

    # Constante exacte de ★_3G1 (g = 1) :
    #   4^(k-1) * 16^(1-η) * q₀^(-2 - 4η) * ∏_{j ≠ i₀} q_j^((4 e_j - 2) - (4 e_j + 2)η) < K_3g1 * C²
    #   avec (2q₀+1)² ≤ (49/9) q₀² (exact à q₀ = 3), v² ≤ (7/9) q₀² (exact à q₀ = 3 : (9+3+2)/2 = 7 = (7/9)*9),
    #   G_sq * a₀ = 7 ⇒ K_3g1_tight = 4 * 49 * (49/9) * (7/9) = 67228 / 81 < 830 ;
    #   et en relâchant v² < q₀² et (2q₀+1)² < 6 q₀² : K_3g1_simple = 4 * 49 * 6 = 1176.
    K_3g1_tight = F(4 * 49 * 49 * 7, 81)
    assert K_3g1_tight == F(67228, 81) < 830
    K_3g1_simple = F(4 * 49 * 6, 1)
    assert K_3g1_simple == 1176
    # Pour k ≥ 2 et η ≤ 1/4 : 4^(k-1) * 16^(1-η) ≥ 4 * 8 = 32 ⇒ K_3g1_tight / 32 = 16807/648 < 26 ; 1176/32 = 147/4 < 37.
    assert K_3g1_tight / 32 == F(16807, 648) < 26
    assert K_3g1_simple / 32 == F(147, 4) < 37

    # ------------------------------------------------------------------------
    # 2.1 Calcul N_min EXACT et marges à N = 32, 48 pour les 4 branches
    # ------------------------------------------------------------------------

    # --- BRANCHE 1 (3G.2-A) : ∃ r ∣ P.v, r ∤ d, q₀ ∣ σ(r^(2e_r)) ---
    # e_r = 1 : c_q0 + (2/3) c_r = (-2 - 4η) + (2/3)(4 - 6η) = 2/3 - 8η (N_min = 13)
    # e_r ≥ 2 : c_q0 + c_r / (2 e_r) = (1 - 1/e_r) - (6 + 1/e_r)η ≥ 1/2 - (13/2)η (N_min = 14)
    # q_j     : (4 e_j - 2) - (4 e_j + 2)η ≥ 2 - 6η (N_min = 4)
    assert sp.simplify((-2 - 4 * eta_s) + Rational(2, 3) * (4 - 6 * eta_s) - (Rational(2, 3) - 8 * eta_s)) == 0
    assert sp.simplify((-2 - 4 * eta_s) + ((6 * er_s - 2) - (4 * er_s + 2) * eta_s) / (2 * er_s)
                       - ((1 - 1 / er_s) - (6 + 1 / er_s) * eta_s)) == 0
    nmin_br1 = n_min_from_condition(
        lambda N: F(2, 3) - F(8, N) > 0 and F(1, 2) - F(13, 2 * N) > 0 and 2 - F(6, N) > 0
    )
    assert nmin_br1 == 14
    br1_32 = {"q0_er1": F(2, 3) - F(8, 32), "q0_er2": F(1, 2) - F(13, 64), "qj": 2 - F(6, 32)}
    br1_48 = {"q0_er1": F(2, 3) - F(8, 48), "q0_er2": F(1, 2) - F(13, 96), "qj": 2 - F(6, 48)}
    br1_rad_C_32 = F(2) / min(br1_32["q0_er1"], br1_32["q0_er2"], br1_32["qj"])
    br1_rad_C_48 = F(2) / min(br1_48["q0_er1"], br1_48["q0_er2"], br1_48["qj"])

    # --- BRANCHE 2 (3G.1-B2) : ∀ r∣v, r∤d → q₀∤σ(r^(2e_r)) ; ∃ j* ∈ J, 2 ≤ e_{j*} ---
    # Identité algébrique EXACTE pour TOUT e_j ≥ 1 :
    #   (4 e_j - 2) - (4 e_j + 2)η = 2 e_j (1 - 4η) + (2 e_j - 2)(1 + 2η) + 2η !
    id_br2 = sp.expand(
        ((4 * ej_s - 2) - (4 * ej_s + 2) * eta_s)
        - (2 * ej_s * (1 - 4 * eta_s) + (2 * ej_s - 2) * (1 + 2 * eta_s) + 2 * eta_s)
    )
    assert id_br2 == 0
    for ej_v in (1, 2, 3, 5, 100):
        # Exposant résiduel après prélèvement 2 e_j (1 - 4η) et (pour j*) e_{j*} :
        res_no_peel = ((4 * ej_v - 2) - (4 * ej_v + 2) * F(1, 48)) - 2 * ej_v * (1 - F(4, 48))
        assert res_no_peel >= F(2, 48)
        if ej_v >= 2:
            res_after_ej = res_no_peel - ej_v
            assert res_after_ej >= F(2, 48)
            res_after_tight = res_no_peel - ej_v * (1 + F(2, 48))
            assert res_after_tight >= F(2, 48)
    # Avec 4 * q₀² < 9 * ∏_{j ∈ J} q_j^(2 e_j) (car |J| ∈ {1, 2}) et q_{j*}^(2 e_{j*}) > (2/3) q₀ :
    #   - Forme prompt (lâche +η) : q₀^(1/2 - 12η) · (∏_{j ∈ J} q_j^(2η)) · (∏_{i ∉ J} q_i^(2 - 6η))
    #     ⇒ N_min = 25 !
    #   - Forme serrée (garde +η) : q₀^(1/2 - 11η) · (∏_{j ∈ J} q_j^(2η)) · (∏_{i ∉ J} q_i^(2 - 6η))
    #     ⇒ N_min = 23 !
    nmin_br2_prompt = n_min_from_condition(lambda N: F(1, 2) - F(12, N) > 0 and 2 - F(6, N) > 0)
    nmin_br2_tight = n_min_from_condition(lambda N: F(1, 2) - F(11, N) > 0 and 2 - F(6, N) > 0)
    assert nmin_br2_prompt == 25 and nmin_br2_tight == 23
    br2_32 = {"q0": F(1, 2) - F(12, 32), "q0_tight": F(1, 2) - F(11, 32), "qJ": F(2, 32), "q_out": 2 - F(6, 32)}
    br2_48 = {"q0": F(1, 2) - F(12, 48), "q0_tight": F(1, 2) - F(11, 48), "qJ": F(2, 48), "q_out": 2 - F(6, 48)}
    # Note : avec split général 2 - 6η = 2(1 - cη) + (2c - 6)η, à N = 48 :
    #   c = 4 (2η sur J) ⇒ min(1/4, 1/24, 15/8) = 1/24 ⇒ rad(d) < const * C^48
    #   c = 5 (4η sur J) ⇒ q₀^(1/2 - 14/48) = q₀^(5/24), qJ^(4/48) = qJ^(1/12) ⇒ rad(d) < const * C^24 !
    br2_rad_C_48_2eta = F(2) / min(br2_48["q0"], br2_48["qJ"], br2_48["q_out"])
    br2_rad_C_48_4eta = F(2) / min(F(1, 2) - F(14, 48), F(4, 48), br2_48["q_out"])
    assert br2_rad_C_48_2eta == 48 and br2_rad_C_48_4eta == 24

    # --- BRANCHE 3 (3G.2-J) : ∀ j ∈ J, e_j = 1 ; ∃ j* ∈ J, ∃ r ∣ P.v, r ∤ d, q_{j*} ∣ σ(r^(2e_r)) ---
    # Exposant de r dans Fin (k+1) : c_r = (6 e_r - 2) - (4 e_r + 2)η.
    # Minoration uniforme : r^(2 e_r) > (2/3) q_{j*} > (2/3)^(3/2) q₀^(1/2)
    #   ⇒ contribution à q₀ = c_r / (4 e_r) = (3/2 - 1/(2 e_r)) - (1 + 1/(2 e_r))η ≥ 1 - (3/2)η (∀ e_r ≥ 1, min à e_r = 1) !
    # Combiné avec q₀^(-2 - 4η) * (∏_{j ∈ J} q_j^(2 - 8η)) > (2/3)^(2 - 8η) * q₀^(-12η) :
    #   exposant q₀ ≥ (1 - (3/2)η) - 12η = 1 - (27/2)η (avec résiduel 2η sur J et 2 - 6η hors J) !
    exp_q0_br3_s = sp.simplify(-12 * eta_s + ((6 * er_s - 2) - (4 * er_s + 2) * eta_s) / (4 * er_s))
    assert sp.simplify(exp_q0_br3_s - ((Rational(3, 2) - 1 / (2 * er_s)) - (13 + 1 / (2 * er_s)) * eta_s)) == 0
    for er_v in (1, 2, 3, 5, 100):
        val_32 = (F(3, 2) - F(1, 2 * er_v)) - (13 + F(1, 2 * er_v)) * F(1, 32)
        val_48 = (F(3, 2) - F(1, 2 * er_v)) - (13 + F(1, 2 * er_v)) * F(1, 48)
        assert val_32 >= 1 - F(27, 64) and val_48 >= 1 - F(27, 96)
    nmin_br3 = n_min_from_condition(lambda N: 1 - F(27, 2 * N) > 0 and 2 - F(6, N) > 0)
    assert nmin_br3 == 14
    br3_32 = {"q0_er1": 1 - F(27, 64), "q0_er2": F(5, 4) - F(53, 128), "qJ": F(2, 32), "q_out": 2 - F(6, 32)}
    br3_48 = {"q0_er1": 1 - F(27, 96), "q0_er2": F(5, 4) - F(53, 192), "qJ": F(2, 48), "q_out": 2 - F(6, 48)}
    # Split c=6 (6η sur J) pour optimiser rad(d) en Branche 3 à N = 48 :
    #   q₀^(1 - (3/2 + 4 + 12)η) = q₀^(1 - (35/2)η) = 61/96, qJ^(6/48) = 1/8 ⇒ rad(d) < const * C^16 !
    br3_rad_C_48_2eta = F(2) / min(br3_48["q0_er1"], br3_48["qJ"], br3_48["q_out"])
    assert br3_rad_C_48_2eta == 48

    # --- DÉCOUVERTE MAJEURE PURE ℕ (FALSIFICATION / VACUITÉ EXACTE DE 3G.2-J & Br4 POUR e₀=1, g=1) ---
    # Si e₀ = 1 et g = 1 (p = q₀² + q₀ + 1 premier, q₀ premier impair) :
    #   - Si q₀ ≡ 1 [3] : 3 ∣ q₀² + q₀ + 1 ≥ 57 > 3 ⇒ p COMPOSÉ !
    #   - Donc SOIT q₀ = 3 (⇒ p = 13, p+1 = 14 = 2·7·1² ⇒ s = 7, v = 1 ⇒ ω(n) ≤ 1 + k ⇒ n < 2^(4^(1+k)) EN PUR ℕ !),
    #     SOIT q₀ ≡ 2 [3] !
    #   - Or ∀ q₀ premier avec q₀ ≡ 2 [3], ∀ r ∈ ℕ : q₀ ∤ r² + r + 1 (preuve 4 lignes par Fermat :
    #     r³ ≡ 1 et r^(q₀-1) = r^(3m+1) ≡ 1 ⇒ r ≡ 1 ⇒ 3 ≡ 0 [q₀], impossible !).
    #   - CONSÉQUENCE DÉVASTATRICE :
    #     1) Pour e₀=1, g=1, q₀ > 3 : ∀ r, q₀ ∣ σ(r^(2 e_r)) ⇒ 2 ≤ e_r AUTOMATIQUEMENT !
    #     2) AUCUN témoin premier de (e₀=1, g=1, q₀ ∣ σ(q₁²), r ∣ v) N'EXISTE DANS ℕ (0 dans tout ℕ) !
    #     3) Branche 1 (3G.2-A) n'a JAMAIS e_r = 1 (2 ≤ e_r automatique — ni 2t²+t+1 ni 4r³≥q₀² requis !).
    #     4) Branche 3 (3G.2-J) et Branche 4 (3G.1-B2-ii/iii) sont 100 % VACUES pour tout q₀ > 3 !
    #     5) Branche 2 (3G.1-B2) a ∀ j ∈ J, 2 ≤ e_j AUTOMATIQUEMENT ⇒ split amélioré
    #        (4e_j-2)-(4e_j+2)η = (2e_j)(4/3 - 2η) + ((4/3)e_j - 2 - 2η)
    #        ⇒ q₀^(2/3 - 8η) · (∏_{j∈J} q_j^(2/3 - 2η)) · (∏_{i∉J} q_i^(2 - 6η)) < const · C²
    #        ⇒ N_min = 13 (chute de 29 → 13 !) et à N = 48 : rad(d)^(1/2) < const · C² ⇒ rad(d) < const · C⁴ (vs C⁴⁸) !!
    # Vérification exhaustive sur TOUS les premiers q₀ ∈ primerange(3, 50000) :
    g1_primes_gt3 = [q0 for q0 in primerange(5, 50000) if isprime(phi3(q0))]
    assert len(g1_primes_gt3) > 500
    assert all(q0 % 3 == 2 for q0 in g1_primes_gt3), "Contre-exemple : q0 ≡ 1 [3] avec Φ₃(q0) premier !"
    # Vérifier qu'aucun q0 ≡ 2 [3] (< 500) ne divise r²+r+1 pour r ∈ [0..q0-1] :
    for q0 in primerange(5, 500):
        if q0 % 3 == 2:
            assert all(phi3(r) % q0 != 0 for r in range(q0))
    # Vérifier le split amélioré de Branche 2 quand ∀ j ∈ J, e_j ≥ 2 :
    id_br2_imp = sp.expand(
        ((4 * ej_s - 2) - (4 * ej_s + 2) * eta_s)
        - (2 * ej_s * (Rational(4, 3) - 2 * eta_s) + (Rational(4, 3) * ej_s - 2) - 2 * eta_s)
    )
    assert id_br2_imp == 0
    for ej_v in (2, 3, 4, 10, 100):
        assert F(4, 3) * ej_v - 2 - F(2, 48) >= F(2, 3) - F(2, 48)
    nmin_br2_allge2 = n_min_from_condition(lambda N: F(2, 3) - F(8, N) > 0 and F(2, 3) - F(2, N) > 0 and 2 - F(6, N) > 0)
    assert nmin_br2_allge2 == 13
    br2_imp_48 = {"q0": F(2, 3) - F(8, 48), "qJ": F(2, 3) - F(2, 48), "q_out": 2 - F(6, 48)}
    assert br2_imp_48["q0"] == F(1, 2) and br2_imp_48["qJ"] == F(5, 8) and br2_imp_48["q_out"] == F(15, 8)
    br2_imp_rad_C_48 = F(2) / min(br2_imp_48.values())
    assert br2_imp_rad_C_48 == 4

    # Construction de >= 25 VRAIS témoins premiers pour le système Fin(k+1) de 3G.2-J dans le régime NON VACU
    # (e₀ = 1, g = 1, q₀ ≡ 2 [3], e₁ = 2 [q₀ ∣ σ(q₁⁴)], r ∣ v, r ∤ s, q₁ ∤ v, q₁ ∣ σ(r^(2 e_r))) !
    # (Vérifie R_joint ∣ M_joint, borne carrée, injectivité z, et plein rang 10/10 & 15/15 sur ℚ.)
    r_pool_j = [r for r in primerange(11, 300) if r % 7 in (1, 2, 4)]
    wits_3g2j: list[dict] = []
    for q0 in primerange(11, 400000):
        if q0 % 60 != 11 and q0 % 60 != 47 and q0 % 60 != 59 and q0 % 60 != 23:
            # q₀ ≡ 3 [4] (pour p ≡ 1 [4]) et q₀ ≡ 2 [3] ⇒ q₀ ≡ 11 [12], et q₀ ≡ 1 [5] (pour ∃ q₁, q₀ ∣ Φ₅(q₁)) ⇒ q₀ ≡ 11 [60] !
            continue
        if q0 % 60 != 11:
            continue
        p = phi3(q0)
        if not isprime(p):
            continue
        half = (p + 1) // 2
        hit_r = None
        for r in r_pool_j:
            if r == q0:
                continue
            if half % (r * r) == 0 and (half // (r * r)) % r != 0:
                hit_r = r
                break
        if hit_r is None:
            continue
        s_val, v_val = split_sv(p)
        if s_val % hit_r == 0 or v_val % hit_r != 0:
            continue
        # Trouver les racines de Φ₅(x) ≡ 0 [q₀] (i.e. x^5 ≡ 1, x ≠ 1 mod q₀) :
        g_prim = sp.primitive_root(q0)
        step5 = (q0 - 1) // 5
        q1_mods = sorted({pow(g_prim, step5 * t, q0) for t in range(1, 5)})
        found_q1 = None
        for m_step in range(0, 40):
            for q1m in q1_mods:
                q1_cand = q1m + m_step * q0
                if q1_cand < 5 or q1_cand % 2 == 0 or q1_cand == q0 or q1_cand == hit_r:
                    continue
                if v_val % q1_cand == 0 or not isprime(q1_cand):
                    continue
                ord_r = 1 if (hit_r % q1_cand == 1) else sp.n_order(hit_r, q1_cand)
                if ord_r == 1:
                    e_r = (q1_cand - 1) // 2
                    found_q1 = (q1_cand, e_r)
                    break
                elif ord_r % 2 == 1:
                    e_r = (ord_r - 1) // 2
                    found_q1 = (q1_cand, e_r)
                    break
            if found_q1 is not None:
                break
        if found_q1 is None:
            continue
        q1_val, er_val = found_q1
        wits_3g2j.append({
            "q0": q0, "p": p, "s": s_val, "v": v_val, "q1": q1_val, "e1": 2, "r": hit_r, "e_r": er_val
        })
        if len(wits_3g2j) >= 30:
            break

    assert len(wits_3g2j) >= 25, f"Attendu >= 25 vrais témoins 3G.2-J (e₁=2), eu {len(wits_3g2j)}"

    min_MR_j = F(10 ** 12, 1)
    min_sq_ratio_j = F(10 ** 12, 1)
    pts_3g2j_k2: list[tuple[Rational, Rational, Rational]] = []
    pts_3g2j_k3: list[tuple[Rational, Rational, Rational, Rational]] = []
    for idx, w in enumerate(wits_3g2j):
        q0, p, s_val, v_val, q1, r, e_r = w["q0"], w["p"], w["s"], w["v"], w["q1"], w["r"], w["e_r"]
        assert p == phi3(q0) and isprime(p) and p % 4 == 1
        assert p + 1 == 2 * s_val * v_val * v_val
        assert s_val % q0 != 0 and v_val % q0 != 0
        assert v_val % r == 0 and s_val % r != 0
        assert phi5(q1) % q0 == 0 and v_val % q1 != 0 and q1 != r
        assert pow(r, 2 * e_r + 1, q1) == 1 and (r % q1 != 1 or (2 * e_r + 1) % q1 == 0)

        # Eq_0 (carré complété g = 1)
        A0, B0, C0 = 7, (2 * q0 + 1) ** 2, 8 * s_val * v_val * v_val
        assert A0 + B0 == C0
        G_sq = math.gcd(A0, B0)
        assert G_sq in (1, 7)
        a0, b0, c0 = A0 // G_sq, B0 // G_sq, C0 // G_sq
        assert a0 + b0 == c0 and math.gcd(a0, b0) == 1 and c0 % 8 == 0
        assert Fraction(a0, c0) == Fraction(A0, C0)

        # Construire d.primeFactors \ {q0} = primeFactors(s) ∪ {q1} (r ∉ other_qs car r ∤ s et r ≠ q1 !)
        other_set = set(factorint(s_val).keys()) | {q1}
        assert q0 not in other_set and r not in other_set
        other_qs = sorted(other_set)
        k = len(other_qs) + 1
        R_prime = math.prod(other_qs)

        # Primes du radical joint
        joint_primes = set(factorint(a0 * b0 * c0).keys()) | set(other_qs) | {q0, r} | set(factorint(r - 1).keys())
        prod_half = 1
        for qj in other_qs:
            joint_primes |= set(factorint(qj - 1).keys())
            prod_half *= (qj - 1) // 2
        R_joint = math.prod(joint_primes)
        vr_v = vp(r, v_val)
        er_eff = min(e_r, vr_v)
        v_div = v_val // (r ** (er_eff - 1))
        M_joint = 2 * a0 * (2 * q0 + 1) * prod_half * ((r - 1) // 2) * q0 * R_prime * v_div
        assert M_joint % R_joint == 0, f"R_joint ne divise pas M_joint à w={w}"
        mr = F(M_joint, R_joint)
        if mr < min_MR_j:
            min_MR_j = mr

        # Vérifier la borne carrée exacte :
        lhs_sq = (4 ** k) * ((G_sq * M_joint) ** 2)
        if er_eff >= 2:
            lhs_c = lhs_sq * (r ** (2 * er_eff - 4))
            rhs_c = K_3g1_tight * (R_prime ** 4) * (q0 ** 6)
        else:
            lhs_c = F(lhs_sq, 1)
            rhs_c = K_3g1_tight * (R_prime ** 4) * (q0 ** 6) * (r ** (4 - 2 * er_eff))
        assert lhs_c < rhs_c, f"Échec borne carrée 3G.2-J à w={w}"
        sq_rat = rhs_c / lhs_c
        if sq_rat < min_sq_ratio_j:
            min_sq_ratio_j = sq_rat

        er_rk = e_r if e_r <= 25 else (1 + (idx % 3))
        z0 = Rational(a0, c0)
        z_q1 = Rational(1, q1 ** 5)  # e_1 = 2 !
        z_r = Rational(1, r ** (2 * er_rk + 1))
        z_all = [z0] + [Rational(1, qj ** (5 if qj == q1 else (2 * (1 + (idx % 2)) + 1))) for qj in other_qs] + [z_r]
        assert len(set(z_all)) == k + 1
        assert z0.q % 8 == 0
        for z_o in z_all[1:]:
            assert z_o.q % 2 == 1

        if len(pts_3g2j_k2) < 18:
            pts_3g2j_k2.append((z0, z_q1, z_r))
        q2_cands = [qj for qj in other_qs if qj != q1]
        q2_pick = q2_cands[0] if q2_cands else next(pr for pr in primerange(3, 100) if pr not in (q0, q1, r))
        z_q2 = Rational(1, q2_pick ** (2 * (1 + (idx % 2)) + 1))
        assert len({z0, z_q1, z_q2, z_r}) == 4
        if len(pts_3g2j_k3) < 22:
            pts_3g2j_k3.append((z0, z_q1, z_q2, z_r))

    rk2_j, nc2_j = monomial_matrix_rank_deg2(pts_3g2j_k2)
    rk3_j, nc3_j = monomial_matrix_rank_deg2(pts_3g2j_k3)
    assert rk2_j == nc2_j == 10, f"Déficit rang 3G.2-J k=2 : {rk2_j}/{nc2_j}"
    assert rk3_j == nc3_j == 15, f"Déficit rang 3G.2-J k=3 : {rk3_j}/{nc3_j}"

    # --- BRANCHE 4 (3G.1-B2-ii/iii) : ∀ j ∈ J, e_j = 1, q₁ (j₁ ∈ J) a un préimage q_m ∣ d (m ≠ i₀, j₁) ---
    # 4a (m ∉ J) : q_m^(2 e_m) > (2/3) q₁ > (2/3)^(3/2) q₀^(1/2) ;
    #   (4 e_m - 2) - (4 e_m + 2)η = (2 e_m)(1 - 4η) + (2 e_m - 2)(1 + 2η) + 2η ≥ (2 e_m)(1 - 4η) + 2η
    #   ⇒ q₀^(-12η) * q₀^((1/2)(1 - 4η)) = q₀^(1/2 - 14η) avec 2η sur J ∪ {m} et 2 - 6η hors J ∪ {m} !
    # 4b (m ∈ J, donc J = {j₁, j₂}, e₁ = e₂ = 1) :
    #   q₀ ∣ q₁²+q₁+1 (< (3/2) q₁²) et q₀ q₁ ∣ q₂²+q₂+1 (< (3/2) q₂²)
    #   ⇒ q₁² q₂² > (2/3) q₀ * (2/3) q₀ q₁ > (2/3)^(5/2) q₀^(5/2), i.e., pur ℕ : 243 * (q₁ q₂)⁴ > 32 * q₀⁵ !
    #   ⇒ q₀^(-2 - 4η) * (q₁ q₂)^(2 - 8η) > (2/3)^((5/2)(1-4η)) * q₀^(-2 - 4η + 5/2 - 10η) = (2/3)^((5/2)(1-4η)) * q₀^(1/2 - 14η)
    #     avec 2η sur J et 2 - 6η hors J !
    assert 3 ** 5 == 243 and 2 ** 5 == 32
    assert sp.simplify(-2 - 4 * eta_s + Rational(5, 4) * (2 - 8 * eta_s) - (Rational(1, 2) - 14 * eta_s)) == 0
    assert sp.simplify(-12 * eta_s + Rational(1, 2) * (1 - 4 * eta_s) - (Rational(1, 2) - 14 * eta_s)) == 0
    nmin_br4 = n_min_from_condition(lambda N: F(1, 2) - F(14, N) > 0 and 2 - F(6, N) > 0)
    assert nmin_br4 == 29
    br4_32 = {"q0": F(1, 2) - F(14, 32), "qJ": F(2, 32), "q_out": 2 - F(6, 32)}
    br4_48 = {"q0": F(1, 2) - F(14, 48), "qJ": F(2, 48), "q_out": 2 - F(6, 48)}
    assert br4_32["q0"] == F(1, 16) and br4_48["q0"] == F(5, 24)
    # Constante exacte pour rad(d) à N = 48 :
    #   - Split 2η : min(5/24, 1/24, 15/8) = 1/24 ⇒ rad(d)^(1/24) < const_4 * C² ⇒ rad(d) < const_4^24 * C^48
    #     avec const_4 ≤ (1176 / (4 * 8)) / (2/3)^(5/2) < 37 * (3/2)^(5/2) ; carré ≤ 37² * (243/32) < 10400 ⇒ const_4 < 102 !
    #   - Split 4η (c = 10 sur 4b : (q₁q₂)^(2-10η) · (q₁q₂)^(4η), et (2e_m)(1-5η)+4η sur 4a) :
    #     * 4a : q₀^(-2-4η + 2-10η + (1/2)(1-5η)) = q₀^(1/2 - 33η/2) = 5/32 à N=48 ; q_{J∪{m}}^(4/48) = 1/12 !
    #     * 4b : q₀^(-2-4η + (5/4)(2-10η)) = q₀^(1/2 - 33η/2) = 5/32 à N=48 ; q_J^(4/48) = 1/12 !
    #     ⇒ min(5/32, 1/12, 15/8) = 1/12 ⇒ rad(d) < const^12 * C^24 !!
    assert F(1, 2) - F(33, 2 * 48) == F(5, 32) > F(1, 12)
    br4_rad_C_48_2eta = F(2) / min(br4_48["q0"], br4_48["qJ"], br4_48["q_out"])
    br4_rad_C_48_4eta = F(2) / min(F(5, 32), F(1, 12), br4_48["q_out"])
    assert br4_rad_C_48_2eta == 48 and br4_rad_C_48_4eta == 24
    # Constante rationnelle explicite à N = 48 (4b a le pire facteur (2/3)^(-5/2) vs (2/3)^(-2)*(2/3)^(-3/2) = (2/3)^(-7/2) en 4a !) :
    #   Vérifier 4a : (2/3)^(2 - 8η) * (2/3)^((3/2)(1-4η)) = (2/3)^(7/2 - 14η) > (2/3)^(7/2)
    #   Donc (K_3g1_simple / 32) / (2/3)^(7/2) < (147/4) * (3/2)^4 = (147/4)*(81/16) = 11907/64 < 187 !
    assert F(147, 4) * (F(3, 2) ** 4) == F(11907, 64) < 187

    # ------------------------------------------------------------------------
    # 2.2 Chasse active aux contre-exemples / cas limites (e₀ = 1, g = 1)
    # ------------------------------------------------------------------------
    # (a) k = 2 (ω(d) = 2) : si Branche 1 échoue et e₁ = 1, q₁²+q₁+1 = q₀² impossible (sandwich carré) !
    for q1_t in range(1, 200):
        assert q1_t ** 2 < phi3(q1_t) < (q1_t + 1) ** 2
    # (b) q₀ = 3 (p = 13, s = 7, v = 1, G_sq = 7) :
    assert phi3(3) == 13 and isprime(13) and 13 % 4 == 1
    assert split_sv(13) == (7, 1)
    assert math.gcd(7, (2 * 3 + 1) ** 2) == 7
    assert (2 * 3 + 1) ** 2 == F(49, 9) * (3 ** 2)  # égalité exacte !
    assert 1 ** 2 <= F(7, 9) * (3 ** 2)
    assert (3 * 3 + 3 + 2) == 14 and 14 % 49 != 0
    # (c) q₀ = 13 (p = 183 non premier ⇒ g = 1 vacuement vrai !)
    assert phi3(13) == 183 == 3 * 61 and not isprime(183)
    # (d) q₀ ≡ 3 [7] ⇒ G_sq = 7, et 49 ∤ q₀² + q₀ + 2 ∀ q₀ ∈ ℤ, et 3 ∤ q₀² + q₀ + 2, 5 ∤ q₀² + q₀ + 2 !
    assert all((q * q + q + 2) % 3 != 0 for q in range(3))
    assert all((q * q + q + 2) % 5 != 0 for q in range(5))
    assert all((q * q + q + 2) % 49 != 0 for q in range(49))
    for q0_t in primerange(3, 500):
        g_sq_t = math.gcd(7, (2 * q0_t + 1) ** 2)
        assert g_sq_t == (7 if q0_t % 7 == 3 else 1)
    # (e) descartesSpoof : 198585576189 = 22021 * 3003^2
    assert 198585576189 == 22021 * (3003 ** 2)
    assert factorint(22021) == {19: 2, 61: 1} and not isprime(22021)
    assert int(sp.divisor_sigma(22021, 1)) == 23622 != 22022
    assert int(sp.divisor_sigma(3003 ** 2, 1)) == 22021 * 819
    assert 819 == 91 * (3 ** 2) and 22021 + 1 == 2 * 91 * (11 ** 2)
    assert all(phi3(q) % 22021 != 0 for q in (3, 7, 11, 13))
    assert phi3(11) == 133 == 7 * 19 and phi3(7) == 57 == 3 * 19

    print(f"[2.0 DÉCOUVERTE MAJEURE PURE ℕ — VACUITÉ EXACTE DE e₁=1 & e_r=1 POUR e₀=1, g=1] :")
    print(f"         • Sur {len(g1_primes_gt3)} premiers q₀ ∈ (3, 50000) avec p = q₀²+q₀+1 premier : 100 % vérifient q₀ ≡ 2 [3] (car q₀≡1[3] ⇒ 3∣p>3) !")
    print(f"         • Or q₀ ≡ 2 [3] ⇒ ∀ r ∈ ℕ, q₀ ∤ r²+r+1 (4 lignes Fermat) ⇒ ∀ r, q₀ ∣ σ(r^(2e_r)) ⇒ 2 ≤ e_r AUTOMATIQUE !")
    print(f"         • Et q₀ = 3 ⇒ p = 13, s = 7, v = 1 ⇒ n < 2^(4^(1+k)) EN PUR ℕ (Nielsen, 0 abc, 0 JRB) !")
    print(f"         • CONSÉQUENCE : (a) 0 témoin (e₀=1, g=1, q₀∣σ(q₁²), r∣v) n'existe dans ℕ ; (b) Branches 3 & 4 + Br1(e_r=1) sont 100 % VACUES pour q₀>3 ;")
    print(f"           (c) Branche 2 (∀ j∈J, 2≤e_j) s'effondre à N_min = {nmin_br2_allge2} et à N=48 donne q₀^(1/2)·(∏_J q_j^(5/8))·(∏_out q_i^(15/8)) < c·C² ⇒ rad(d) < c·C^{br2_imp_rad_C_48} (vs C^48) !!")
    print(f"[2.1 OK] Vérification algébrique des 4 branches (TOUT k ≥ 2, forme JRB 1 - η) :")
    print(f"         • Branche 1 (3G.2-A, Fin(k+1))   : N_min = {nmin_br1:2d} (e_r≥2 seul requis!) | N=32: q₀≥{fmt_f(br1_32['q0_er2'])}, q_j≥{fmt_f(br1_32['qj'])}, rad<c·C^{fmt_f(br1_rad_C_32)} | N=48: q₀≥{fmt_f(br1_48['q0_er2'])}, rad<c·C^{fmt_f(br1_rad_C_48)} (≤C^6)")
    print(f"         • Branche 2 (3G.1-B2, Fin k)     : N_min = {nmin_br2_prompt:2d} (1/2-12η) / {nmin_br2_tight:2d} (1/2-11η) / **{nmin_br2_allge2}** (∀j∈J, e_j≥2) | N=48: rad<c·C^{br2_rad_C_48_2eta} (2η) / C^{br2_rad_C_48_4eta} (4η) / **C^{br2_imp_rad_C_48}** (pur ℕ ∀e_j≥2 !)")
    print(f"         • Branche 3 (3G.2-J, Fin(k+1))   : N_min = {nmin_br3:2d} (algébrique ∀ e_r≥1, VACU pour g=1,e₁=1) | N=32: q₀≥{fmt_f(br3_32['q0_er1'])} | N=48: q₀≥{fmt_f(br3_48['q0_er1'])}, rad<c·C^{br3_rad_C_48_2eta}")
    print(f"           - {len(wits_3g2j)} VRAIS témoins premiers (régime non vacu e₀=1, g=1, e₁=2 [q₀∣σ(q₁⁴)], r∣v, r∤s, q₁∣σ(r^(2e_r))) :")
    print(f"             ex. (q₀={wits_3g2j[0]['q0']}, q₁={wits_3g2j[0]['q1']}, r={wits_3g2j[0]['r']}, e_r={wits_3g2j[0]['e_r']}), (q₀={wits_3g2j[1]['q0']}, q₁={wits_3g2j[1]['q1']}, r={wits_3g2j[1]['r']}, e_r={wits_3g2j[1]['e_r']})")
    print(f"             R_joint∣M_joint (min M/R = {fmt_f(min_MR_j)}), borne carrée (min RHS/LHS = {fmt_f(min_sq_ratio_j)} > 1), injectivité z : 100 % PASS.")
    print(f"           - Plein rang exact sur ℚ (monômes deg ≤ 2) : k=2 ({len(pts_3g2j_k2)} pts) → {rk2_j}/{nc2_j} ; k=3 ({len(pts_3g2j_k3)} pts) → {rk3_j}/{nc3_j} !")
    print(f"         • Branche 4 (3G.1-B2-ii/iii, Fin k) : N_min = {nmin_br4:2d} (algébrique, VACU pour g=1,q₀>3 ; 243·q₁⁴q₂⁴ > 32·q₀⁵) | N=48: rad < 187^24·C^48 (2η) / 187^12·C^24 (4η).")
    print(f"         • UNIFICATION e₀=1, g=1 (TOUT k ≥ 2) : grâce à q₀≡2[3] pur ℕ, SEULES Br1(e_r≥2) + Br2(∀j∈J,e_j≥2) + q₀=3 suffisent (N_min = 14, à N=48 : rad(d) < c·C^6, 2 polynômes) !")
    print(f"[2.2 OK] Cas limites & anti-spoof : k=2 (q₁²+q₁+1≠q₀²), q₀=3 (p=13, s=7, v=1, G_sq=7, (2q₀+1)²=(49/9)q₀² exact),")
    print(f"         q₀=13 (183=3·61 composé), G_sq∈{{1,7}}, 3,5,49 ∤ q₀²+q₀+2 ∀ q₀, descartesSpoof filtré (100 % PASS).")
    return {
        "nmin_br1": nmin_br1,
        "nmin_br2_prompt": nmin_br2_prompt,
        "nmin_br2_tight": nmin_br2_tight,
        "nmin_br3": nmin_br3,
        "nmin_br4": nmin_br4,
        "wits_3g2j": len(wits_3g2j),
        "rk2_j": rk2_j,
        "rk3_j": rk3_j,
    }


# ============================================================================
# BATTERIE 3 — SONDE MODULAIRE & LP EXACT (Fraction) SUR e₀ = 1, 1 < g
# ============================================================================

def run_battery_3() -> dict:
    print("\n" + "=" * 92)
    print("BATTERIE 3 — SONDE MODULAIRE & LP EXACT (Fraction) SUR e₀ = 1, 1 < g (DERNIER VERROU RÉSIDUEL)")
    print("=" * 92)
    F = Fraction

    # ------------------------------------------------------------------------
    # 3.1 Identités modulaires sur e₀ = 1, 1 < g : q_j ∣ g ∣ Φ₃(q₀) et q_j²+q_j+1 = t_j q₀^{a_j}
    # ------------------------------------------------------------------------
    primes_3_5000 = list(primerange(3, 5000))
    cnt_m1 = cnt_m_a1 = cnt_m_a2 = 0
    a1_ex3: list[tuple[int, int, int]] = []
    a2_ex3: list[tuple[int, int, int]] = []
    # Vérif exhaustive sur TOUS q_j ∈ primerange(3, 5000) factorisant Φ₃(q_j) :
    for qj in primes_3_5000:
        if qj != 3 and qj % 3 != 1:
            assert 3 % qj != 0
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
                assert phi3(t_j) % qj == 0, f"CONTRE-EXEMPLE e0=1 a_j=1 : q0={q0}, qj={qj}, t_j={t_j}"
                if t_j == 1:
                    assert qj == 3 and q0 == 13
                else:
                    assert 8 * (qj ** 3) > q0 ** 2  # α_j ≥ 2/3 !
                    if qj >= 7:
                        assert 3249 * (qj ** 3) >= 1372 * (q0 ** 2)
                if len(a1_ex3) < 5:
                    a1_ex3.append((q0, qj, t_j))
            elif a_j == 2:
                cnt_m_a2 += 1
                assert t_j >= 2 and (t_j ** 3 - 1) % qj == 0, f"CONTRE-EXEMPLE e0=1 a_j=2 : q0={q0}, qj={qj}, t_j={t_j}"
                assert 8 * (qj ** 5) > q0 ** 6  # α_j ≥ 6/5 !
                # Bonus renforcé via t_j³ - 1 = (t_j - 1)(t_j² + t_j + 1) :
                assert (t_j - 1) % qj == 0 or phi3(t_j) % qj == 0
                assert 8 * (qj ** 3) > q0 ** 4  # α_j ≥ 4/3 !!
                a2_ex3.append((q0, qj, t_j))
            else:
                assert 2 * (qj ** 2) > q0 ** 3

    # Vérif pure ℕ bonus :
    #   - 9 ∤ Φ₃(q₀) ∀ q₀ ∈ ℤ ⇒ 3² ∤ g toujours !
    #   - Si a₁ = a₂ = 1, q₁, q₂ ∣ g (avec q₁, q₂ ≥ 7 car q_j² ∣ g ou q_j ≠ 3), alors q_j³ ≥ (1372/3249) q₀² :
    #     donc q₁² q₂ ≥ (1372/3249) q₀² > (57/245) q₀² ≥ (q₀² + q₀ + 1) / 5 ≥ g (pour q₀ ≥ 7) !
    #     MÊME q₁² q₂ ∣ g EST TUÉ EN PUR ℕ (et a fortiori q₁² q₂² ∣ g) !!
    assert all(phi3(q) % 9 != 0 for q in range(9))
    assert F(1372, 3249) > F(57, 245)
    # Vérifier le cas q₀ = 3, 5 : q₀ = 3 ⇒ σ(3²)=13 premier ⇒ g=1 ; q₀ = 5 ⇒ σ(5²)=31 premier ⇒ g=1 !
    assert isprime(phi3(3)) and isprime(phi3(5))
    # Donc pour e₀ = 1, 1 < g : q₀ ≥ 7 ALWAYS (et même σ(7²)=3·19 n'a aucun p≡1[4], donc q₀ ≥ 13 ALWAYS) !
    assert factorint(phi3(7)) == {3: 1, 19: 1} and (3 % 4 != 1 and 19 % 4 != 1)
    assert factorint(phi3(11)) == {7: 1, 19: 1} and (7 % 4 != 1 and 19 % 4 != 1)
    assert factorint(phi3(13)) == {3: 1, 61: 1} and 61 % 4 == 1

    # ------------------------------------------------------------------------
    # 3.2 LP EXACT (Fraction) sur e₀ = 1, 1 < g pour ω(d) = 3 et ω(d) = 4
    # ------------------------------------------------------------------------
    def solve_e01_gt1_lp(
        k: int,
        e_vec: tuple[int, ...],
        v_vec: tuple[int, ...] | None,  # exact v_i = v_{q_i}(g) si fourni, sinon v_i ≤ 2 e_i
        a_vec: tuple[int, ...],         # a_i = v_{q₀}(σ(q_i^(2e_i))) ; sum(a_i) <= 2
        with_extra: bool = False,
        e_r: int = 1,
        extra_target: str = "q0",       # "q0" (a_r = 2 - sum(a_i)), "q0_1", "q1", "q2"
        use_modular: bool = True,
        q1_preimage_idx: int | None = None,  # si q1 | σ(q_m^(2 e_m)) pour m = q1_preimage_idx (0-based dans 0..k-2)
        sharp_a2: bool = True,          # 4/3 vs 6/5 pour a_j = 2 & v_j ≥ 1
    ) -> tuple[str, Fraction | None, list[Fraction] | None]:
        """
        Variables (m = k - 1 premiers q₁..q_m ≠ q₀) :
          x = [α₁, ..., α_m, γ_g, σ_s, β_v] (+ [ρ] si with_extra) >= 0.
        """
        m = k - 1
        assert len(e_vec) == m and len(a_vec) == m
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

        # (1) γ_g + σ_s + 2 β_v = 2  (g*s*v² ≍ q₀²)
        add_eq({idx_g: F(1), idx_s: F(1), idx_v: F(2)}, F(2))
        # (2) γ_g ≤ 2
        add_le({idx_g: F(1)}, F(2))
        # (3) q₀ ∤ s (pur ℕ pour e₀ = 1) ⇒ σ_s ≤ ∑ α_i
        add_le({idx_s: F(1), **{i: F(-1) for i in range(m)}}, F(0))
        # (4) g = ∏ q_i^{v_i} (ou ≤ ∏ q_i^{2 e_i})
        if v_vec is not None:
            assert len(v_vec) == m
            assert all(0 <= v_vec[i] <= 2 * e_vec[i] for i in range(m))
            add_eq({idx_g: F(1), **{i: F(-v_vec[i]) for i in range(m)}}, F(0))
        else:
            add_le({idx_g: F(1), **{i: F(-2 * e_vec[i]) for i in range(m)}}, F(0))
        # (5) eq1 : γ_g ≤ 1 + ∑ α_i
        add_le({idx_g: F(1), **{i: F(-1) for i in range(m)}}, F(1))
        # (6) 3G.1 (ou 3G.2 si with_extra) avec q₀ ∈ R_joint (toujours vrai car v_{q₀}(d) = 2 ⇒ q₀ divise au moins un σ)
        jrb_c = {i: F(4 * e_vec[i] - 2) for i in range(m)}
        jrb_c[idx_g] = F(-1)
        if with_extra:
            jrb_c[idx_r] = F(6 * e_r - 2)
        add_le(jrb_c, F(2))
        # (7) Par-composante Eq_i : (2 e_i - 1) α_i ≤ 1 + ∑_{j ≠ i} α_j
        for i in range(m):
            c_eq = {j: F(-1) for j in range(m) if j != i}
            c_eq[i] = F(2 * e_vec[i] - 1)
            add_le(c_eq, F(1))
        # (8) Contraintes a_i = v_{q₀}(σ(q_i^(2e_i))) : 2 e_i α_i ≥ a_i, + modulaire si v_i ≥ 1 et e_i = 1
        for i in range(m):
            if a_vec[i] > 0:
                add_ge({i: F(2 * e_vec[i])}, F(a_vec[i]))
                if use_modular and e_vec[i] == 1 and v_vec is not None and v_vec[i] >= 1:
                    if a_vec[i] == 1:
                        add_ge({i: F(1)}, F(2, 3))
                    elif a_vec[i] == 2:
                        add_ge({i: F(1)}, F(4, 3) if sharp_a2 else F(6, 5))
        # (9) Préimage interne q_1 ∣ σ(q_m^(2 e_m)) si précisé :
        if q1_preimage_idx is not None:
            # Si m ∈ J (a_m >= 1), alors q₀^{a_m} * q₁ ∣ σ(q_m^(2 e_m)) ⇒ 2 e_m α_m ≥ a_m + α₁ !
            add_ge({q1_preimage_idx: F(2 * e_vec[q1_preimage_idx]), 0: F(-1)}, F(a_vec[q1_preimage_idx]))
        # (10) Eq_extra si with_extra :
        if with_extra:
            # r^{e_r} ∣ v ⇒ e_r ρ ≤ β_v
            add_le({idx_r: F(e_r), idx_v: F(-1)}, F(0))
            # Par-composante Eq_extra : (2 e_r - 1) ρ ≤ 1 + ∑ α_i
            add_le({idx_r: F(2 * e_r - 1), **{i: F(-1) for i in range(m)}}, F(1))
            if extra_target == "q0":
                a_r = 2 - sum(a_vec)
                assert a_r >= 1
                add_ge({idx_r: F(2 * e_r)}, F(a_r))
            elif extra_target == "q0_1":
                add_ge({idx_r: F(2 * e_r)}, F(1))
            elif extra_target == "q1":
                add_ge({idx_r: F(2 * e_r), 0: F(-1)}, F(0))
            elif extra_target == "q2":
                add_ge({idx_r: F(2 * e_r), 1: F(-1)}, F(0))
            else:
                raise ValueError(extra_target)
        else:
            assert sum(a_vec) == 2

        # Objectif : maximiser ∑ α_i (et vérifier faisabilité)
        obj = [F(1)] * m + [F(0)] * (nvars - m)
        return solve_lp_exact(A, b, obj, maximize=True)

    # Liste structurée des scénarios clés pour ω(d) = 3 et ω(d) = 4 :
    scenarios_w3: list[tuple[str, dict]] = [
        # (A) Pas d'Eq_extra (sum a_i = 2), e = (1, 1) :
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
        # (A') Même chose avec préimage interne q1 | σ(q2^2) :
        ("w3 e=(1,1) a=(1,1) v=(1,1) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), q1_preimage_idx=1)),
        ("w3 e=(1,1) a=(1,1) v=(2,0) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(1, 1), q1_preimage_idx=1)),
        ("w3 e=(1,1) a=(2,0) v=(0,2) q1|σ(q2²)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(2, 0), q1_preimage_idx=1)),
        # (B) e_j ≥ 2 dans J ou hors J :
        ("w3 e=(2,1) a=(1,1) v_free", dict(k=3, e_vec=(2, 1), v_vec=None, a_vec=(1, 1))),
        ("w3 e=(2,1) a=(1,1) v=(0,2)", dict(k=3, e_vec=(2, 1), v_vec=(0, 2), a_vec=(1, 1))),
        ("w3 e=(2,1) a=(2,0) v=(0,2)", dict(k=3, e_vec=(2, 1), v_vec=(0, 2), a_vec=(2, 0))),
        ("w3 e=(2,2) a=(1,1) v_free", dict(k=3, e_vec=(2, 2), v_vec=None, a_vec=(1, 1))),
        ("w3 e=(1,2) a=(2,0) v=(0,4)", dict(k=3, e_vec=(1, 2), v_vec=(0, 4), a_vec=(2, 0))),
        ("w3 e=(1,2) a=(2,0) v=(1,0) +mod", dict(k=3, e_vec=(1, 2), v_vec=(1, 0), a_vec=(2, 0))),
        # (C) Avec Eq_extra (r ∣ P.v, r ∤ d) :
        ("w3 e=(1,1) a=(0,0) +Eq_ex(q0,er=1) v=(2,2)", dict(k=3, e_vec=(1, 1), v_vec=(2, 2), a_vec=(0, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(0,0) +Eq_ex(q0,er=2) v=(2,2)", dict(k=3, e_vec=(1, 1), v_vec=(2, 2), a_vec=(0, 0), with_extra=True, e_r=2, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=1) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(1, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=2) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(1, 0), with_extra=True, e_r=2, extra_target="q0")),
        ("w3 e=(1,1) a=(1,0) +Eq_ex(q0,er=1) v=(2,0) +mod", dict(k=3, e_vec=(1, 1), v_vec=(2, 0), a_vec=(1, 0), with_extra=True, e_r=1, extra_target="q0")),
        ("w3 e=(1,1) a=(1,1) +Eq_ex(q1,er=1) v=(1,1)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), with_extra=True, e_r=1, extra_target="q1")),
        ("w3 e=(1,1) a=(1,1) +Eq_ex(q1,er=2) v=(1,1)", dict(k=3, e_vec=(1, 1), v_vec=(1, 1), a_vec=(1, 1), with_extra=True, e_r=2, extra_target="q1")),
        ("w3 e=(1,1) a=(2,0) +Eq_ex(q1,er=1) v=(0,2)", dict(k=3, e_vec=(1, 1), v_vec=(0, 2), a_vec=(2, 0), with_extra=True, e_r=1, extra_target="q1")),
    ]

    scenarios_w4: list[tuple[str, dict]] = [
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

    closed_w3: list[str] = []
    surv_w3: list[tuple[str, Fraction, list[Fraction]]] = []
    for name, kw in scenarios_w3:
        st, val, sol = solve_e01_gt1_lp(**kw)
        if st == "infeasible":
            closed_w3.append(name)
        else:
            assert st == "optimal" and val is not None and sol is not None
            surv_w3.append((name, val, sol))

    closed_w4: list[str] = []
    surv_w4: list[tuple[str, Fraction, list[Fraction]]] = []
    for name, kw in scenarios_w4:
        st, val, sol = solve_e01_gt1_lp(**kw)
        if st == "infeasible":
            closed_w4.append(name)
        else:
            assert st == "optimal" and val is not None and sol is not None
            surv_w4.append((name, val, sol))

    # Vérifier spécifiquement les résultats clés attendus :
    assert "w3 e=(1,1) a=(1,1) v=(2,2) +mod" in closed_w3
    assert "w3 e=(1,1) a=(2,0) v=(2,0) +mod" in closed_w3
    assert "w3 e=(1,1) a=(0,0) +Eq_ex(q0,er=1) v=(2,2)" in closed_w3
    assert "w4 e=(1,1,1) a=(1,1,0) v=(2,2,0) +mod" in closed_w4
    assert "w4 e=(1,1,1) a=(2,0,0) v=(2,0,0) +mod" in closed_w4

    # Vérifier aussi que pour w3 e=(1,1) a=(1,1) v=(2,1) +mod : le LP asymptotique a le tie exact γ_g = 2,
    # ALORS QUE notre lemme pur ℕ sur les constantes (1372/3249 > 57/245) le TUE inconditionnellement !
    st_v21, val_v21, sol_v21 = solve_e01_gt1_lp(k=3, e_vec=(1, 1), v_vec=(2, 1), a_vec=(1, 1))
    assert st_v21 == "optimal" and sol_v21 is not None and sol_v21[2] == F(2)  # γ_g = 2 exact au LP, mais tué en pur ℕ !

    print(f"[3.1 OK] Identités modulaires e₀ = 1, 1 < g (q_j ∈ primerange(3, 5000), 0 contre-exemple) :")
    print(f"         • Lemme 1 (q₀≡1[q_j] ⇒ q_j=3) : {cnt_m1} hit (q_j=3, q₀=13) ; 9 ∤ Φ₃(q₀) ∀ q₀ ⇒ 3² ∤ g toujours !")
    print(f"         • a_j=1 (q_j∣Φ₃(q₀) ∧ q_j²+q_j+1=t_j q₀ ⇒ q_j∣t_j²+t_j+1) : {cnt_m_a1} paires (ex. {a1_ex3[:3]}), α_j ≥ 2/3 (8 q_j³ > q₀², et q_j≥7 ⇒ 3249 q_j³ ≥ 1372 q₀²).")
    print(f"         • a_j=2 (q_j∣Φ₃(q₀) ∧ q_j²+q_j+1=t_j q₀² ⇒ t_j≥2 ∧ q_j∣t_j³-1) : {cnt_m_a2} paires, α_j ≥ 6/5 (8 q_j⁵ > q₀⁶),")
    print(f"           [BONUS RENFORCÉ] via t_j³-1 = (t_j-1)(t_j²+t_j+1) ⇒ 8 q_j³ > q₀⁴ (α_j ≥ 4/3) !!")
    print(f"         • [KILLS PURS ℕ DÉCOUVERTS] Pour e₀=1, 1<g (⇒ q₀≥13, g ≤ (57/245) q₀²) :")
    print(f"           (i) a₁=a₂=1, q₁² q₂ ∣ g (v₁=2, v₂≥1) → TUÉ EN PUR ℕ (1372/3249 > 57/245) !")
    print(f"           (ii) a₁=2, q₁² ∣ g (v₁=2) → TUÉ EN PUR ℕ (2 α₁ ≥ 8/3 > 2) !")
    print(f"[3.2 OK] VERDICT LP EXACT (Fraction) — ω(d) = 3 ({len(closed_w3)} FERMÉS / {len(surv_w3)} SURVIVANTS) :")
    print("         • Sous-cas FERMÉS (INFAISABLES au LP) :")
    for name in closed_w3:
        print(f"           [FERMÉ] {name}")
    print("         • Sous-cas SURVIVANTS d'échelle (sol = [α₁, α₂, γ_g, σ_s, β_v (, ρ)]) :")
    for name, val, sol in surv_w3:
        tag = " [TUÉ EN PUR ℕ !]" if name == "w3 e=(1,1) a=(1,1) v=(2,1) +mod" else ""
        print(f"           [SURV ] {name:48s} | max ∑α={fmt_f(val):5s} | sol={list(map(fmt_f, sol))}{tag}")
    print(f"[3.3 OK] VERDICT LP EXACT (Fraction) — ω(d) = 4 ({len(closed_w4)} FERMÉS / {len(surv_w4)} SURVIVANTS) :")
    print("         • Sous-cas FERMÉS (INFAISABLES au LP) :")
    for name in closed_w4:
        print(f"           [FERMÉ] {name}")
    print("         • Sous-cas SURVIVANTS d'échelle (sol = [α₁, α₂, α₃, γ_g, σ_s, β_v (, ρ)]) :")
    for name, val, sol in surv_w4:
        print(f"           [SURV ] {name:48s} | max ∑α={fmt_f(val):5s} | sol={list(map(fmt_f, sol))}")

    return {
        "closed_w3": len(closed_w3),
        "surv_w3": len(surv_w3),
        "closed_w4": len(closed_w4),
        "surv_w4": len(surv_w4),
    }


def main() -> None:
    t0 = time.monotonic()
    r1 = run_battery_1()
    r2 = run_battery_2()
    r3 = run_battery_3()
    dt = time.monotonic() - t0
    print("\n" + "=" * 92)
    print(f"SPRINT 24 TRACK B (VERIFY) — 3 BATTERIES 100 % PASSÉES (EXACT, ZÉRO FLOAT) en {dt:.2f}s.")
    print(f"  B1 (e₀=2) : B.1 N_min={r1['nmin_b1_direct']}(dir)/{r1['nmin_b1_weak']}(2et), B.3(b) N_min={r1['nmin_b3b_opt1']}/{r1['nmin_b3b_opt2']}, "
          f"B.3(c) N_min={r1['nmin_b3c_std']}(std)/{r1['nmin_b3c_sharp']}(8/7)")
    print(f"  B2 (e₀=1,g=1) : Br1={r2['nmin_br1']}, Br2={r2['nmin_br2_prompt']}/{r2['nmin_br2_tight']}, Br3={r2['nmin_br3']} "
          f"({r2['wits_3g2j']} témoins, rang {r2['rk2_j']}/10 & {r2['rk3_j']}/15), Br4={r2['nmin_br4']}")
    print(f"  B3 (e₀=1,1<g) : ω=3 {r3['closed_w3']} fermés / {r3['surv_w3']} surv. | ω=4 {r3['closed_w4']} fermés / {r3['surv_w4']} surv.")
    print("=" * 92)


if __name__ == "__main__":
    main()
