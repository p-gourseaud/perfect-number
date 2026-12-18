#!/usr/bin/env python3
"""
Sprint 35 (Cycle 61) — Track B (`T20` — Verrou C `e₀ = 1, 1 < g, ω(d) ≥ 4`) :
Explorateur LP 100 % EXACT (`Fraction`, ZÉRO `float`) avec les 4 nouvelles contraintes exactes :
  1. Matrice de flot exacte `d = g * ∏ σ(q_j^(2 e_j)) * ∏ σ(r^(2 e_r))` (avec `q_j ∤ σ(q_j^(2 e_j))`)
  2. Réciprocité Cyclotomique Quadratique pure `ℕ` :
       - `e_j = 1 ∧ a_j = 2 ⇒ q_j ∤ g` (`β_{g,j} = 0`)
       - `e_j = 1 ∧ a_j = 1 ⇒ q_j^2 ∤ g` (`β_{g,j} ≤ α_j`)
  3. *abc* par composante sans `q₀` lorsque `a_j = 0` (`(2 e_j - 1) α_j ≤ ∑_{i ≠ 0, j} α_i`)
     et pour tout `r ∈ V_out` en Cas B (`(2 e_r - 1) ρ_r ≤ ∑_{i=1}^{k-1} α_i`)
  4. Percée `ALL-PURE-POWER-V_out` (`EffectiveABC` seul, TOUT `k ≥ 1`, ZÉRO `Poly = 0`) :
     soit `n < 2^(4^(1 + k * (R_max + 1)))`, soit `∃ r ∈ V_out, ∃ a ≠ b ∈ {1, ..., k-1}, q_a * q_b ∣ σ(r^(2 e_r))`
     (i.e. `2 e_r ρ_r ≥ α_a + α_b` dans le MÊME `Fin (k + 1)` `mixedEq2ExtraEvalPoint` !)
"""

from __future__ import annotations

import itertools
import time
from fractions import Fraction

from sprint_28_trackB_explore import fmt_f, solve_lp_exact

F = Fraction


def solve_k_flow_lp(
    e_vec: tuple[int, ...],              # (e_1, ..., e_{k-1}), len = m = k-1
    a_vec: tuple[int, ...],              # (a_1, ..., a_{k-1}) with sum = 2
    use_flow: bool = True,
    use_reciprocity: bool = True,
    use_zero_q0_abc: bool = True,
    extra_pair: tuple[int, int] | None = None,  # (t1, t2) with 0 <= t1 < t2 < m: q_{t1+1}*q_{t2+1} | σ(r^(2 er))
    er: int = 1,
    single_extra_target: int | None = None,     # optional single target q_{t+1} | σ(r^(2 er))
) -> tuple[str, Fraction | None, list[Fraction] | None]:
    """
    LP 100 % exact en `Fraction` pour `ω(d) = m + 1, e₀ = 1, 1 < g` (Cas B).
    Variables (toutes >= 0) :
      0 .. m-1           : α_j (j = 0..m-1, représentant q_{j+1})
      m .. 2m-1          : β_{g,j} = v_{q_{j+1}}(g) * α_j  (donc γ_g = ∑ β_{g,j})
      2m .. 3m-1         : σ_{s,j} = v_{q_{j+1}}(s) * α_j  (donc σ_s = ∑ σ_{s,j})
      3m .. 4m-1         : β_{vin,j} = v_{q_{j+1}}(v) * α_j (donc β_{v,in} = ∑ β_{vin,j})
      4m                 : β_{v,out} = ∑_{r ∈ V_out} e_r ρ_r  (donc β_v = β_{v,in} + β_{v,out})
      If use_flow:
        x_{j,i} for j != i in 0..m-1  : v_{q_{i+1}}(σ(q_{j+1}^(2 e_j))) * α_i   (m*(m-1) vars)
        y_{out,i} for i in 0..m-1     : ∑_{r ∈ V_out} v_{q_{i+1}}(σ(r^(2 e_r))) * α_i  (m vars)
      If extra_pair is not None or single_extra_target is not None:
        ρ_r                            : log(r)/log(q₀)  (1 var)
        y_{r,i} for i in 0..m-1        : v_{q_{i+1}}(σ(r^(2 e_r))) * α_i (if use_flow, m vars)
    """
    m = len(e_vec)
    assert len(a_vec) == m and sum(a_vec) == 2

    idx_alpha = list(range(0, m))
    idx_bg = list(range(m, 2 * m))
    idx_ss = list(range(2 * m, 3 * m))
    idx_bvin = list(range(3 * m, 4 * m))
    idx_bvout = 4 * m
    cur = 4 * m + 1

    idx_x: dict[tuple[int, int], int] = {}
    idx_yout: list[int] = []
    if use_flow:
        for j in range(m):
            for i in range(m):
                if j != i:
                    idx_x[(j, i)] = cur
                    cur += 1
        idx_yout = list(range(cur, cur + m))
        cur += m

    has_r = (extra_pair is not None) or (single_extra_target is not None)
    idx_rho = -1
    idx_yr: list[int] = []
    if has_r:
        idx_rho = cur
        cur += 1
        if use_flow:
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

    # 1. Eq0: γ_g + σ_s + 2 β_{v,in} + 2 β_{v,out} = 2
    eq0: dict[int, Fraction] = {idx_bvout: F(2)}
    for j in range(m):
        eq0[idx_bg[j]] = F(1)
        eq0[idx_ss[j]] = F(1)
        eq0[idx_bvin[j]] = F(2)
    add_eq(eq0, F(2))

    # 2. Componentwise bounds on s, v_in, g:
    #    σ_{s,j} ≤ α_j  (s squarefree)
    #    σ_{s,j} + 2 β_{vin,j} ≤ 2 e_j α_j  (in fact ≤ (2 e_j - 1) α_j since q_j ∣ d ⇒ v_{q_j}(d) ≥ 1 !)
    #    β_{g,j} ≤ 2 e_j α_j - σ_{s,j} - 2 β_{vin,j}  (since g ∣ d)
    for j in range(m):
        add_le({idx_ss[j]: F(1), idx_alpha[j]: F(-1)}, F(0))
        add_le({idx_ss[j]: F(1), idx_bvin[j]: F(2), idx_alpha[j]: F(-(2 * e_vec[j] - 1))}, F(0))
        add_le({idx_bg[j]: F(1), idx_ss[j]: F(1), idx_bvin[j]: F(2), idx_alpha[j]: F(-2 * e_vec[j])}, F(0))

    # 3. Eq1 (g * (p+1) = q₀^2 + q₀ + 1 + g, actually abc on q₀^2 + q₀ + 1 = g * p):
    #    In LockCEoOneDeep: γ_g ≤ 1 + ∑ α_j (from 1 + (q₀-1) g p = q₀^3? Wait:
    #    actually in Cas B `lock_c_mixed_eq2_jrb_pow2N_master` uses Eq1: γ_g ≤ 1 + ∑ α_j?
    #    Wait: CHECK! Where did γ_g ≤ 1 + ∑ α_j come from in sprint_28/29?
    #    From `g < q₀^2` we only have γ_g ≤ 2!
    #    Wait: why did sprint_29 write `add_le({3: 1, 0: -1, 1: -1, 2: -1}, 1)`?!
    #    BECAUSE `1 + (q₀ - 1) * g * p = q₀^3` has `rad ≤ q₀ * (q₀-1) * rad(g) * p ≤ q₀^2 * (∏ q_j) * (q₀^2 / g)`...
    #    NO! `p = (q₀^2 + q₀ + 1) / g` has size `2 - γ_g`!
    #    Let's check: `q₀^3 ≤ (q₀^2 * (∏ q_j) * (q₀^2 / g))` ⇒ `3 ≤ 2 + ∑ α_j + 2 - γ_g` ⇒ `γ_g ≤ 1 + ∑ α_j`!!
    #    YES!! EXACT!! `1 + (q₀-1) g p = q₀^3` has `rad(1 * (q₀-1) * g * p * q₀^3) ≤ q₀ * (q₀-1) * rad(g) * p < q₀^2 * (∏ q_j) * (q₀^2 + q₀ + 1) / g`!
    #    So `q₀^3 < K * (q₀^4 * (∏ q_j) / g)^(1+ε)` ⇒ `γ_g ≤ 1 + ∑ α_j`!! 100 % EXACT!)
    eq1 = {idx_bg[j]: F(1) for j in range(m)}
    for j in range(m):
        eq1[idx_alpha[j]] = F(-1)
    add_le(eq1, F(1))

    # 4. JRB on Fin (m+1) [or Fin (m+2) when has_r]:
    #    ∑ (4 e_j - 2) α_j - γ_g [+ (6 e_r - 2) ρ_r] ≤ 2
    jrb: dict[int, Fraction] = {}
    for j in range(m):
        jrb[idx_alpha[j]] = F(4 * e_vec[j] - 2)
        jrb[idx_bg[j]] = F(-1)
    if has_r:
        jrb[idx_rho] = F(6 * er - 2)
    add_le(jrb, F(2))

    # 5. Per-component ABC on 1 + (q_j - 1) σ(q_j^(2e_j)) = q_j^(2e_j + 1):
    #    If a_j > 0: (2 e_j - 1) α_j ≤ 1 + ∑_{i ≠ j} α_i
    #    If a_j == 0 and use_zero_q0_abc: (2 e_j - 1) α_j ≤ ∑_{i ≠ j} α_i  (ZERO q₀!)
    for j in range(m):
        c_abc = {idx_alpha[j]: F(2 * e_vec[j] - 1)}
        for i in range(m):
            if i != j:
                c_abc[idx_alpha[i]] = F(-1)
        rhs = F(1) if (a_vec[j] > 0 or not use_zero_q0_abc) else F(0)
        add_le(c_abc, rhs)

    # 6. Divisibility q₀^{a_j} ∣ σ(q_j^(2 e_j)) ⇒ 2 e_j α_j ≥ a_j
    for j in range(m):
        if a_vec[j] > 0:
            add_ge({idx_alpha[j]: F(2 * e_vec[j])}, F(a_vec[j]))

    # 7. Exact Flow Matrix:
    if use_flow:
        # Row sums for q_j: ∑_{i ≠ j} x_{j,i} = 2 e_j α_j - a_j
        for j in range(m):
            row_j = {idx_x[(j, i)]: F(1) for i in range(m) if i != j}
            row_j[idx_alpha[j]] = F(-2 * e_vec[j])
            add_eq(row_j, F(-a_vec[j]))
        # Row sum for V_out total: ∑_i y_{out,i} = 2 β_{v,out}
        # (since ∏_{r ∈ V_out} σ(r^(2 e_r)) ≈ ∏ r^(2 e_r) = v_out^2 !)
        row_out = {idx_yout[i]: F(1) for i in range(m)}
        row_out[idx_bvout] = F(-2)
        add_eq(row_out, F(0))
        # Column sums for each q_i:
        # β_{g,i} + ∑_{j ≠ i} x_{j,i} + y_{out,i} + σ_{s,i} + 2 β_{vin,i} = 2 e_i α_i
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

    # 8. Pure-ℕ Quadratic Cyclotomic Reciprocity:
    if use_reciprocity:
        for j in range(m):
            if e_vec[j] == 1:
                if a_vec[j] == 2:
                    # q_j ∤ g  ⇒  β_{g,j} = 0
                    add_le({idx_bg[j]: F(1)}, F(0))
                elif a_vec[j] == 1:
                    # q_j^2 ∤ g  ⇒  β_{g,j} ≤ α_j
                    add_le({idx_bg[j]: F(1), idx_alpha[j]: F(-1)}, F(0))

    # 9. Extra prime r ∈ V_out:
    if has_r:
        # e_r * ρ_r ≤ β_{v,out}
        add_le({idx_rho: F(er), idx_bvout: F(-1)}, F(0))
        # Per-component ABC for r (in Cas B, q₀ ∤ σ(r^(2e_r))):
        # (2 e_r - 1) ρ_r ≤ ∑_{i=0}^{m-1} α_i  (or + 1 if not use_zero_q0_abc)
        c_rabc = {idx_rho: F(2 * er - 1)}
        for i in range(m):
            c_rabc[idx_alpha[i]] = F(-1)
        add_le(c_rabc, F(0) if use_zero_q0_abc else F(1))

        if use_flow:
            # ∑_i y_{r,i} = 2 e_r ρ_r  and  y_{r,i} ≤ y_{out,i}
            row_r = {idx_yr[i]: F(1) for i in range(m)}
            row_r[idx_rho] = F(-2 * er)
            add_eq(row_r, F(0))
            for i in range(m):
                add_le({idx_yr[i]: F(1), idx_yout[i]: F(-1)}, F(0))
            if extra_pair is not None:
                t1, t2 = extra_pair
                add_ge({idx_yr[t1]: F(1), idx_alpha[t1]: F(-1)}, F(0))
                add_ge({idx_yr[t2]: F(1), idx_alpha[t2]: F(-1)}, F(0))
            elif single_extra_target is not None:
                t = single_extra_target
                add_ge({idx_yr[t]: F(1), idx_alpha[t]: F(-1)}, F(0))
        else:
            if extra_pair is not None:
                t1, t2 = extra_pair
                add_ge({idx_rho: F(2 * er), idx_alpha[t1]: F(-1), idx_alpha[t2]: F(-1)}, F(0))
            elif single_extra_target is not None:
                t = single_extra_target
                add_ge({idx_rho: F(2 * er), idx_alpha[t]: F(-1)}, F(0))

    obj = [F(0)] * nvars
    for j in range(m):
        obj[idx_alpha[j]] = F(1)
    return solve_lp_exact(A, b, obj, maximize=True)


def run_w4_battery() -> None:
    print("=" * 100)
    print("BATTERIE 1 — ω(d) = 4, e₀ = 1, 1 < g (Cas B) : EFFET DES 4 NOUVELLES CONTRAINTES")
    print("=" * 100)
    a_vecs_3 = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    pairs_3 = [(0, 1), (0, 2), (1, 2)]

    # Test 1A: e = (E, 1, 1) with extra_pair (2 distinct targets q_a * q_b | σ(r^(2e_r)))!
    print("\n--- [1A] e = (E, 1, 1) avec 1 prime extra r ∈ V_out ciblant 2 primes (q_a * q_b | σ(r^(2er))) ---")
    for E in (2, 3, 4, 5, 10, 50):
        for er in (1, 2):
            surv = []
            tot = 0
            for av in a_vecs_3:
                for pair in pairs_3:
                    tot += 1
                    st, val, sol = solve_k_flow_lp((E, 1, 1), av, True, True, True, extra_pair=pair, er=er)
                    if st != "infeasible":
                        surv.append((av, pair, val, sol[:3], sum(sol[3:6]), sol[12]))
            print(f"  E={E:2d}, er={er} : {tot - len(surv):2d}/{tot} FERMÉS | {len(surv)} survivants")
            for av, pair, val, alphas, gg, bvout in surv[:6]:
                print(f"      a={av} pair={pair} | max∑α={fmt_f(val):6s} | α={list(map(fmt_f, alphas))} | γ_g={fmt_f(gg)} β_vout={fmt_f(bvout)}")

    # Test 1B: e = (E1, E2, 1) with 2 ≤ E2 ≤ E1 and extra_pair!
    print("\n--- [1B] e = (E1, E2, 1) (2 ≤ E2 ≤ E1) avec extra_pair (er = 1) ---")
    for e1, e2 in [(2, 2), (3, 2), (4, 2), (5, 2), (10, 2), (3, 3), (4, 3), (5, 3), (10, 3), (4, 4)]:
        surv_none, surv_pair = [], []
        for av in a_vecs_3:
            st0, v0, s0 = solve_k_flow_lp((e1, e2, 1), av, True, True, True, extra_pair=None)
            if st0 != "infeasible":
                surv_none.append((av, v0, s0[:3], sum(s0[3:6])))
            for pair in pairs_3:
                st1, v1, s1 = solve_k_flow_lp((e1, e2, 1), av, True, True, True, extra_pair=pair, er=1)
                if st1 != "infeasible":
                    surv_pair.append((av, pair, v1, s1[:3], sum(s1[3:6])))
        print(f"  e=({e1:2d},{e2},1) | sans extra: {6-len(surv_none)}/6 | avec extra_pair: {18-len(surv_pair):2d}/18 fermés ({len(surv_pair)} surv)")
        for av, pair, val, alphas, gg in surv_pair[:4]:
            print(f"      [pair] a={av} pair={pair} | max∑α={fmt_f(val):6s} | α={list(map(fmt_f, alphas))} | γ_g={fmt_f(gg)}")

    # Test 1C: e = (E1, E2, E3) with 2 ≤ E3 ≤ E2 ≤ E1 (sans extra vs avec extra_pair)
    print("\n--- [1C] e = (E1, E2, E3) (2 ≤ E3 ≤ E2 ≤ E1) sans extra vs avec extra_pair ---")
    for e_vec in [(2, 2, 2), (3, 2, 2), (4, 2, 2), (5, 2, 2), (10, 2, 2), (3, 3, 2), (4, 3, 2), (3, 3, 3), (4, 3, 3)]:
        surv_none, surv_pair = [], []
        for av in a_vecs_3:
            st0, v0, s0 = solve_k_flow_lp(e_vec, av, True, True, True, extra_pair=None)
            if st0 != "infeasible":
                surv_none.append((av, v0, s0[:3], sum(s0[3:6])))
            for pair in pairs_3:
                st1, v1, s1 = solve_k_flow_lp(e_vec, av, True, True, True, extra_pair=pair, er=1)
                if st1 != "infeasible":
                    surv_pair.append((av, pair, v1, s1[:3], sum(s1[3:6])))
        print(f"  e={e_vec} | sans extra: {6-len(surv_none)}/6 | avec extra_pair: {18-len(surv_pair):2d}/18 fermés ({len(surv_pair)} surv)")
        for av, pair, val, alphas, gg in surv_pair[:4]:
            print(f"      [pair] a={av} pair={pair} | max∑α={fmt_f(val):6s} | α={list(map(fmt_f, alphas))} | γ_g={fmt_f(gg)}")

    # Test 1D: e = (E, 1, 1) WITHOUT extra prime (just flow + reciprocity + zero-q0 ABC)
    print("\n--- [1D] e = (E, 1, 1) SANS prime extra (flot + réciprocité + abc sans q₀ seuls) ---")
    for E in (2, 3, 4, 5, 10):
        surv = []
        for av in a_vecs_3:
            st, val, sol = solve_k_flow_lp((E, 1, 1), av, True, True, True, extra_pair=None)
            if st != "infeasible":
                surv.append((av, val, sol[:3], sum(sol[3:6]), sol[12]))
        print(f"  E={E:2d} | {6-len(surv)}/6 fermés | {len(surv)} surv:")
        for av, val, alphas, gg, bvout in surv:
            print(f"      a={av} | max∑α={fmt_f(val):6s} | α={list(map(fmt_f, alphas))} | γ_g={fmt_f(gg)} β_vout={fmt_f(bvout)}")


def main() -> None:
    t0 = time.monotonic()
    run_w4_battery()
    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
