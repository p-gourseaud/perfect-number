#!/usr/bin/env python3
"""
Sprint 35 (Cycle 61) — Track B (`T20`) :
Solveur FARKAS 100 % EXACT (oracle `highs` + vérification FARKAS / témoin primal en `Fraction` PURE, ZÉRO `float` dans les assertions)
pour tester la FERMETURE COMPLÈTE de `ω(d) = 4` (et explorer `ω(d) = 5`) en Verrou C `e₀ = 1, 1 < g` (Cas B) avec :
  1. Matrice de flot exacte (`d = g * ∏ σ(q_j^(2e_j)) * ∏ σ(r^(2e_r))`)
  2. Réciprocité Cyclotomique Générale pure `ℕ` (tout `e_j ≥ 1`, `a_j ∈ {1,2}`, `b_j ∈ {0, 1, 2+}`)
  3. Borne modulaire `q_j ∣ P.s * P.v` (`q_j ∣ q₀^2 + q₀ + 1 + g`) généralisée à tout `e_j ≥ 1` :
       - `a_j = 1 ∧ q_j ∣ s*v` ⇒ `2 ≤ γ_g + (4 e_j - 1) α_j`
       - `a_j = 2 ∧ q_j ∣ s*v` ⇒ `4 ≤ 2 γ_g + (4 e_j - 1) α_j`
  4. Zero-`q₀` per-component *abc* (`a_j = 0 ⇒ (2 e_j - 1) α_j ≤ ∑_{i ≠ j} α_i`, et `(2 e_r - 1) ρ_r ≤ ∑ α_i`)
  5. Percée `ALL-PURE-POWER-V_out` (`EffectiveABC` seul, TOUT `k`) :
       soit `n < 2^(4^(1 + k*(R_max+1)))`, soit `∃ r ∈ V_out, ∃ a ≠ b, q_a * q_b ∣ σ(r^(2 e_r))` (dans `Fin (k+1)` !).
"""

from __future__ import annotations

import itertools
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

from sprint_28_trackB_explore import fmt_f, solve_lp_exact

F = Fraction


def verify_farkas_exact(
    A: list[list[Fraction]],
    b: list[Fraction],
    y_float: np.ndarray,
) -> tuple[bool, list[Fraction] | None]:
    """Vérifie en Fraction EXACTE que y >= 0, y^T A >= 0, y^T b < 0 (certificat d'infeasibility de A x <= b, x >= 0)."""
    for denom in (1000, 100000, 10000000):
        y = [F(float(v)).limit_denominator(denom) if v > 1e-12 else F(0) for v in y_float]
        if any(v < 0 for v in y):
            continue
        rhs = sum((y[i] * b[i] for i in range(len(b))), F(0))
        if rhs >= 0:
            continue
        nvars = len(A[0])
        ok = True
        for j in range(nvars):
            col = sum((y[i] * A[i][j] for i in range(len(A))), F(0))
            if col < 0:
                ok = False
                break
        if ok:
            return True, y
    return False, None


def check_lp_exact_fast(
    A: list[list[Fraction]],
    b: list[Fraction],
    obj_max: list[Fraction] | None = None,
) -> tuple[str, Fraction | None, list[Fraction] | None]:
    """
    Retourne ("infeasible", None, farkas_y) [100 % CERTIFIÉ EN FRACTION]
    ou ("feasible", opt_val_exact, x_exact) [100 % CERTIFIÉ EN FRACTION].
    """
    m_rows = len(A)
    nvars = len(A[0])
    A_np = np.array([[float(v) for v in row] for row in A], dtype=float)
    b_np = np.array([float(v) for v in b], dtype=float)
    c_np = np.zeros(nvars, dtype=float) if obj_max is None else np.array([-float(v) for v in obj_max], dtype=float)

    res = linprog(c_np, A_ub=A_np, b_ub=b_np, bounds=(0, None), method="highs")
    if res.status == 2:
        # Infeasible -> find Farkas certificate y >= 0, A^T y >= 0, b^T y <= -1 (or min b^T y s.t. sum y = 1)
        A_dual = -A_np.T
        b_dual = np.zeros(nvars, dtype=float)
        A_eq_d = np.ones((1, m_rows), dtype=float)
        b_eq_d = np.array([1.0], dtype=float)
        res_d = linprog(b_np, A_ub=A_dual, b_ub=b_dual, A_eq=A_eq_d, b_eq=b_eq_d, bounds=(0, None), method="highs")
        if res_d.success and res_d.fun < -1e-9:
            ok, y_cert = verify_farkas_exact(A, b, res_d.x)
            if ok:
                return ("infeasible", None, y_cert)
    # Fallback to 100 % exact Fraction simplex (for feasible cases or tight boundary cases)
    c_ex = [F(0)] * nvars if obj_max is None else obj_max
    st, val, sol = solve_lp_exact(A, b, c_ex, maximize=True)
    return (st, val, sol)


def build_k_lp(
    e_vec: tuple[int, ...],
    a_vec: tuple[int, ...],
    b_modes: tuple[int, ...],     # -1 = unconstrained (for a_j=0), 0 = b_j=0, 1 = b_j=1, 2 = b_j>=2
    sv_modes: tuple[int, ...],    # -1 = unconstrained (for a_j=0), 0 = q_j ∤ s*v, 1 = q_j ∣ s*v
    extra_pair: tuple[int, int] | None = None,
    er: int = 1,
    use_zero_q0_abc: bool = True,
) -> tuple[list[list[Fraction]], list[Fraction], dict[str, object]] | None:
    m = len(e_vec)
    for j in range(m):
        if e_vec[j] == 1:
            if a_vec[j] == 2 and b_modes[j] >= 1:
                return None  # Pure-N reciprocity contradiction!
            if a_vec[j] == 1 and b_modes[j] >= 2:
                return None  # Pure-N reverse reciprocity contradiction!

    idx_alpha = list(range(0, m))
    idx_bg = list(range(m, 2 * m))
    idx_ss = list(range(2 * m, 3 * m))
    idx_bvin = list(range(3 * m, 4 * m))
    idx_bvout = 4 * m
    cur = 4 * m + 1

    idx_x: dict[tuple[int, int], int] = {}
    for j in range(m):
        for i in range(m):
            if j != i:
                idx_x[(j, i)] = cur
                cur += 1
    idx_yout = list(range(cur, cur + m))
    cur += m

    has_r = extra_pair is not None
    idx_rho = -1
    idx_yr: list[int] = []
    if has_r:
        idx_rho = cur
        cur += 1
        idx_yr = list(range(cur, cur + m))
        cur += m

    nvars = cur
    A: list[list[Fraction]] = []
    b: list[Fraction] = []

    def add_le(c: dict[int, Fraction], rhs: Fraction) -> None:
        row = [F(0)] * nvars
        for k, v in c.items():
            row[k] += v
        A.append(row)
        b.append(rhs)

    def add_ge(c: dict[int, Fraction], rhs: Fraction) -> None:
        add_le({k: -v for k, v in c.items()}, -rhs)

    def add_eq(c: dict[int, Fraction], rhs: Fraction) -> None:
        add_le(c, rhs)
        add_ge(c, rhs)

    # Eq0
    eq0 = {idx_bvout: F(2)}
    for j in range(m):
        eq0[idx_bg[j]] = F(1)
        eq0[idx_ss[j]] = F(1)
        eq0[idx_bvin[j]] = F(2)
    add_eq(eq0, F(2))

    # Componentwise bounds + b_modes + sv_modes + General Reciprocity + Modular s*v
    for j in range(m):
        add_le({idx_ss[j]: F(1), idx_alpha[j]: F(-1)}, F(0))
        add_le({idx_ss[j]: F(1), idx_bvin[j]: F(2), idx_alpha[j]: F(-(2 * e_vec[j] - 1))}, F(0))
        add_le({idx_bg[j]: F(1), idx_ss[j]: F(1), idx_bvin[j]: F(2), idx_alpha[j]: F(-2 * e_vec[j])}, F(0))

        bm = b_modes[j]
        if bm == 0:
            add_eq({idx_bg[j]: F(1)}, F(0))
        elif bm == 1:
            add_eq({idx_bg[j]: F(1), idx_alpha[j]: F(-1)}, F(0))
        elif bm == 2:
            add_ge({idx_bg[j]: F(1), idx_alpha[j]: F(-2)}, F(0))

        if a_vec[j] >= 1 and bm == 1:
            add_ge({idx_alpha[j]: F(4 * e_vec[j] - 1)}, F(2 * a_vec[j]))
        elif a_vec[j] >= 1 and bm == 2:
            add_ge({idx_alpha[j]: F(2 * e_vec[j] - 1)}, F(a_vec[j]))

        svm = sv_modes[j]
        if svm == 0:
            add_eq({idx_ss[j]: F(1)}, F(0))
            add_eq({idx_bvin[j]: F(1)}, F(0))
        elif svm == 1 and a_vec[j] >= 1:
            # q_j | s*v => q_j | q0^2+q0+1+g => a_j*2 <= a_j*γ_g + (4*e_j - 1)*α_j
            mod_c = {idx_alpha[j]: F(4 * e_vec[j] - 1)}
            for i in range(m):
                mod_c[idx_bg[i]] = F(a_vec[j])
            add_ge(mod_c, F(2 * a_vec[j]))

    # Eq1: γ_g <= 1 + ∑ α_j
    eq1 = {idx_bg[j]: F(1) for j in range(m)}
    for j in range(m):
        eq1[idx_alpha[j]] = F(-1)
    add_le(eq1, F(1))

    # JRB
    jrb = {}
    for j in range(m):
        jrb[idx_alpha[j]] = F(4 * e_vec[j] - 2)
        jrb[idx_bg[j]] = F(-1)
    if has_r:
        jrb[idx_rho] = F(6 * er - 2)
    add_le(jrb, F(2))

    # Per-component ABC (with zero-q0 when a_j == 0)
    for j in range(m):
        c_abc = {idx_alpha[j]: F(2 * e_vec[j] - 1)}
        for i in range(m):
            if i != j:
                c_abc[idx_alpha[i]] = F(-1)
        add_le(c_abc, F(1) if (a_vec[j] > 0 or not use_zero_q0_abc) else F(0))

    # Divisibility
    for j in range(m):
        if a_vec[j] > 0:
            add_ge({idx_alpha[j]: F(2 * e_vec[j])}, F(a_vec[j]))

    # Flow matrix
    for j in range(m):
        row_j = {idx_x[(j, i)]: F(1) for i in range(m) if i != j}
        row_j[idx_alpha[j]] = F(-2 * e_vec[j])
        add_eq(row_j, F(-a_vec[j]))
    row_out = {idx_yout[i]: F(1) for i in range(m)}
    row_out[idx_bvout] = F(-2)
    add_eq(row_out, F(0))
    for i in range(m):
        col_i = {
            idx_bg[i]: F(1),
            idx_yout[i]: F(1),
            idx_ss[i]: F(1),
            idx_bvin[i]: F(2),
            idx_alpha[i]: F(-2 * e_vec[i]),
        }
        for j in range(m):
            if j != i:
                col_i[idx_x[(j, i)]] = F(1)
        add_eq(col_i, F(0))

    if has_r:
        assert extra_pair is not None
        add_le({idx_rho: F(er), idx_bvout: F(-1)}, F(0))
        c_rabc = {idx_rho: F(2 * er - 1)}
        for i in range(m):
            c_rabc[idx_alpha[i]] = F(-1)
        add_le(c_rabc, F(0) if use_zero_q0_abc else F(1))
        row_r = {idx_yr[i]: F(1) for i in range(m)}
        row_r[idx_rho] = F(-2 * er)
        add_eq(row_r, F(0))
        for i in range(m):
            add_le({idx_yr[i]: F(1), idx_yout[i]: F(-1)}, F(0))
        t1, t2 = extra_pair
        add_ge({idx_yr[t1]: F(1), idx_alpha[t1]: F(-1)}, F(0))
        add_ge({idx_yr[t2]: F(1), idx_alpha[t2]: F(-1)}, F(0))

    meta = {"nvars": nvars, "idx_alpha": idx_alpha, "idx_bg": idx_bg, "idx_bvout": idx_bvout, "idx_ss": idx_ss}
    return A, b, meta


def test_dimension(k: int, test_es: list[tuple[int, ...]], ers: tuple[int, ...] = (1, 2), label: str = "") -> None:
    m = k - 1
    print("\n" + "=" * 100)
    print(f"{label} — ω(d) = {k}, e₀ = 1 (Cas B) : FARKAS 100 % EXACT (flot + réciprocité gén. + mod s*v + pair r)")
    print("=" * 100)
    # Generate all a_vecs of length m with sum = 2
    a_vecs: list[tuple[int, ...]] = []
    for i in range(m):
        v = [0] * m
        v[i] = 2
        a_vecs.append(tuple(v))
    for i in range(m):
        for j in range(i + 1, m):
            v = [0] * m
            v[i] = 1
            v[j] = 1
            a_vecs.append(tuple(v))
    pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]

    total_checked = 0
    total_surv = 0
    for e_vec in test_es:
        for er in ers:
            surv = []
            checked = 0
            for av in a_vecs:
                b_choices = [[0, 1, 2] if av[j] >= 1 else [-1] for j in range(m)]
                sv_choices = [[0, 1] if av[j] >= 1 else [-1] for j in range(m)]
                for pair in pairs:
                    for bm in itertools.product(*b_choices):
                        for svm in itertools.product(*sv_choices):
                            checked += 1
                            built = build_k_lp(e_vec, av, bm, svm, extra_pair=pair, er=er)
                            if built is None:
                                continue
                            A, b, meta = built
                            obj = [F(0)] * meta["nvars"]
                            for j in meta["idx_alpha"]:
                                obj[j] = F(1)
                            st, val, sol = check_lp_exact_fast(A, b, obj)
                            if st != "infeasible":
                                assert sol is not None
                                gg = sum((sol[j] for j in meta["idx_bg"]), F(0))
                                ss = sum((sol[j] for j in meta["idx_ss"]), F(0))
                                surv.append((av, pair, bm, svm, val, sol[:m], gg, ss, sol[meta["idx_bvout"]]))
            total_checked += checked
            total_surv += len(surv)
            status = "100 % FERMÉ (0 SURVIVANT !)" if not surv else f"{len(surv)} SURVIVANTS"
            print(f"  e={str(e_vec):15s} er={er} | {checked:4d} cas certifiés | {status}")
            for av, pair, bm, svm, val, alphas, gg, ss, bvout in surv[:4]:
                print(
                    f"      a={av} pair={pair} b={bm} sv={svm} | max∑α={fmt_f(val)} "
                    f"| α={list(map(fmt_f, alphas))} γ_g={fmt_f(gg)} σ_s={fmt_f(ss)} β_vout={fmt_f(bvout)}"
                )
    print(f"  --> BILAN ω(d)={k} : {total_checked} cas testés en Fraction EXACTE, {total_surv} survivants au total.")


def main() -> None:
    t0 = time.monotonic()
    # 1. Complete sweep of ω(d) = 4!
    w4_es = [
        (1, 1, 1),
        (2, 1, 1), (3, 1, 1), (4, 1, 1), (5, 1, 1), (10, 1, 1), (50, 1, 1),
        (2, 2, 1), (3, 2, 1), (4, 2, 1), (5, 2, 1), (10, 2, 1),
        (3, 3, 1), (4, 3, 1), (10, 3, 1), (4, 4, 1),
        (2, 2, 2), (3, 2, 2), (4, 2, 2), (10, 2, 2),
        (3, 3, 2), (4, 3, 2), (3, 3, 3), (4, 3, 3),
    ]
    test_dimension(4, w4_es, ers=(1, 2, 5), label="BATTERIE A — FERMETURE TOTALE ω(d) = 4")

    # 2. Scout of ω(d) = 5!
    w5_es = [
        (1, 1, 1, 1),
        (2, 1, 1, 1), (3, 1, 1, 1), (5, 1, 1, 1), (10, 1, 1, 1),
        (2, 2, 1, 1), (3, 2, 1, 1), (5, 2, 1, 1), (3, 3, 1, 1),
        (2, 2, 2, 1), (3, 2, 2, 1), (3, 3, 2, 1),
        (2, 2, 2, 2), (3, 2, 2, 2), (3, 3, 2, 2), (3, 3, 3, 3),
    ]
    test_dimension(5, w5_es, ers=(1, 2), label="BATTERIE B — SCOUT ω(d) = 5")
    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
