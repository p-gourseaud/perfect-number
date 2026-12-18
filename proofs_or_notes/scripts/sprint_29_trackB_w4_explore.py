#!/usr/bin/env python3
"""
Sprint 29 (Cycle 55) — Track B (`T17+`) :
Exploration LP EXACTE (`Fraction`, ZÉRO `float`) pour tester si le mécanisme
`2 primes extra r₁ ≠ r₂ ∈ V_out` (`Fin (k+2)` JRB) + `Step 7-8` (NL + Goormaghtigh + Nielsen)
ferme `ω(d) = 4, e₀ = 1` (et/ou quels sous-cas survivent) !
"""

from __future__ import annotations

import itertools
import time
from fractions import Fraction

from sprint_28_trackB_explore import fmt_f, solve_lp_exact

F = Fraction


def solve_w4_two_extra(
    e_vec: tuple[int, int, int],       # (e1, e2, e3)
    a_vec: tuple[int, int, int],       # (a1, a2, a3) with sum = 2
    t1: int,                           # index in {0,1,2} targeted by r1 (q_{t1+1} ∣ σ(r1^(2er1)))
    t2: int,                           # index in {0,1,2} targeted by r2 (q_{t2+1} ∣ σ(r2^(2er2)))
    er1: int = 1,
    er2: int = 1,
    extra_target_mode: str = "two_r",  # "none", "one_r", "two_r"
):
    """
    LP exact pour `ω(d) = 4, e₀ = 1, 1 < g`, Cas B (`a1+a2+a3 = 2`, aucun r ∈ V_out ne vise q₀).
    Variables:
      0:α1, 1:α2, 2:α3, 3:γ_g, 4:σ_s, 5:β_v, [6:ρ1], [7:ρ2]
    """
    nvars = 6 if extra_target_mode == "none" else (7 if extra_target_mode == "one_r" else 8)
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

    e1, e2, e3 = e_vec
    # Eq0: γ_g + σ_s + 2 β_v = 2
    add_eq({3: F(1), 4: F(1), 5: F(2)}, F(2))
    # σ_s ≤ α1 + α2 + α3
    add_le({4: F(1), 0: F(-1), 1: F(-1), 2: F(-1)}, F(0))
    # γ_g ≤ 2 e1 α1 + 2 e2 α2 + 2 e3 α3
    add_le({3: F(1), 0: F(-2 * e1), 1: F(-2 * e2), 2: F(-2 * e3)}, F(0))
    # Eq1: γ_g ≤ 1 + α1 + α2 + α3
    add_le({3: F(1), 0: F(-1), 1: F(-1), 2: F(-1)}, F(1))
    # JRB sur Fin (4 + n_extra):
    #   (4e1-2)α1 + (4e2-2)α2 + (4e3-2)α3 - γ_g + ∑ (6 e_r - 2) ρ_r ≤ 2
    #   WAIT: vérifier le coefficient EXACT de ρ dans JRB Fin (k+2) !
    #   Dans Eq2_extra (1 prime r): produit B = q₀^(2e₀+1) * P_rest * r^(2e_r+1) ;
    #   avec z_r = 1 / r^(2e_r+1), C_r = r^(2e_r+1), A_r = 1, B_r = (r-1)*σ(r^(2e_r)) ;
    #   rad(A_r * B_r * C_r) ≤ r * (r-1) * rad(d) ≤ r^2 * q₀ * R' ;
    #   En fait dans `lock_c_mixed_eq2_extra_jrb_pow2N_master`:
    #   le facteur `r` apparaît AUSSI dans `P.v` (terme C₀ = 2 g (q₀-1) s v^2), donc `rad(A₀B₀C₀)` contient `r` une seule fois
    #   tandis que `C₀` contient `r^(2 e_r)`, ce qui donne `r^(2 e_r)` en plus dans LHS / `r` dans rad → net `(4 e_r - 2) + 2 e_r = 6 e_r - 2` !
    #   Pour DEUX primes distincts r₁, r₂ ∣ P.v : les DEUX divisent `P.v` simultanément (`r₁^(2e_r1) * r₂^(2e_r2) ∣ P.v^2`) !
    #   Donc `r₁^(2e_r1) * r₂^(2e_r2)` se simplifie du radical de `C₀` !
    #   Vérifions le bilan EXACT :
    #     - Dans JRB(Fin(k+2), η): ∏_{i} C_i < C_J * rad(∏ A_i B_i C_i)^(1+η)
    #     - C₀ = 2 g (q₀-1) s v^2, rad(A₀B₀C₀) ≤ q₀ * g * R' * (v / (r₁^er1 r₂^er2)) * r₁ * r₂ ... wait:
    #       rad(C₀) ≤ 2 * (q₀-1) * R' * (v / (r₁^er1 r₂^er2)) * r₁ * r₂
    #       NO! Let's compute carefully!
    #       C₀ / rad(A₀B₀C₀) ≥ (C₀) / (A₀ * q₀ * 2 * (q₀-1) * R' * (v / (r₁^er1 r₂^er2)) * r₁ * r₂)
    #       Wait: in `LockCEoTwoComplete.lean`:
    #       C₀ = 2 g (q₀-1) s v^2 ≥ ...
    #       Actually `C₀ / (rad_of_eq0_part)` saves `v` (from `v^2 / v`), PLUS for r₁ ∣ v we have `r₁^er1 / r₁` saved TWICE?
    #       Let's check `LockCEoTwoComplete.lean` formula: at N, LHS has `r^((2N-2)*(2er+1) + 2N*er)`, RHS has `r^(4N)`.
    #       Dividing by 2N: LHS has `(2er+1) + er = 3 er + 1`, RHS has `2`, net = `3 er - 1` (in log q₀),
    #       and since `2N` divides `q₀^(2N*(2e₀+1) - N*(2e₀+6))` wait:
    #       In `LockCEoTwoComplete`:
    #         LHS: q₀^((2N-2)*3) * P_rest^(2N-2) * r^((2N-2)*(2er+1) + 2N*er)
    #         RHS: C^(2N) * g^N * R'^(4N) * q₀^(8N) * r^(4N)
    #       Divide exponents by N:
    #         q₀: 6 - 8 = -2 (so RHS = 2!)
    #         q_j: 2*(2e_j+1) - 4 = 4 e_j - 2!
    #         g: -1!
    #         r: 2*(2e_r+1) + 2 e_r - 4 = 6 e_r - 2!!
    #       YES!! Because `C₀` has `v^2`, `rad(C₀)` has `rad(v) ≤ (v / (r₁^er1 r₂^er2)) * r₁ * r₂`,
    #       so `C₀ / rad(A₀B₀C₀)` gains `v * r₁^(er1-1) * r₂^(er2-1)` (actually squaring gives `v^2 / rad(v)^2`, wait:
    #       in `LockCEoTwoComplete`, `A₀ * B₀ * C₀` has `C₀ = 2 g (q₀-1) s v^2`, `rad(v^2) = rad(v) ≤ (v / r^er) * r`,
    #       and `v ≤ (q₀^2 / (2 g s))^(1/2)` so `(C₀ / rad(v)) ~ (g s v^2) / (v / r^er * r) = g s v * r^(er - 1)`,
    #       squaring gives `g^2 s^2 v^2 * r^(2er - 2) = g s * (g s v^2) * r^(2er - 2)` → `r^(2er)` gain!!).
    #       For TWO distinct primes r₁, r₂ ∣ v: `rad(v) ≤ (v / (r₁^er1 * r₂^er2)) * r₁ * r₂`,
    #       SO BOTH r₁ AND r₂ SIMULTANEOUSLY GET `6 e_{r_i} - 2`!!
    jrb = {0: F(4 * e1 - 2), 1: F(4 * e2 - 2), 2: F(4 * e3 - 2), 3: F(-1)}
    if extra_target_mode in ("one_r", "two_r"):
        jrb[6] = F(6 * er1 - 2)
    if extra_target_mode == "two_r":
        jrb[7] = F(6 * er2 - 2)
    add_le(jrb, F(2))

    # Per-component Eq_1, Eq_2, Eq_3:
    add_le({0: F(2 * e1 - 1), 1: F(-1), 2: F(-1)}, F(1))
    add_le({1: F(2 * e2 - 1), 0: F(-1), 2: F(-1)}, F(1))
    add_le({2: F(2 * e3 - 1), 0: F(-1), 1: F(-1)}, F(1))

    # a_vec divisibility:
    for i in range(3):
        if a_vec[i] > 0:
            add_ge({i: F(2 * e_vec[i])}, F(a_vec[i]))

    # Extra primes r1, r2 ∣ P.v:
    if extra_target_mode == "one_r":
        add_le({6: F(er1), 5: F(-1)}, F(0))
        add_ge({6: F(2 * er1), t1: F(-1)}, F(0))
        add_le({6: F(2 * er1 - 1), 0: F(-1), 1: F(-1), 2: F(-1)}, F(1))
    elif extra_target_mode == "two_r":
        # r1^(er1) * r2^(er2) ∣ P.v ⇒ er1 * ρ1 + er2 * ρ2 ≤ β_v !!
        add_le({6: F(er1), 7: F(er2), 5: F(-1)}, F(0))
        add_ge({6: F(2 * er1), t1: F(-1)}, F(0))
        add_ge({7: F(2 * er2), t2: F(-1)}, F(0))
        add_le({6: F(2 * er1 - 1), 0: F(-1), 1: F(-1), 2: F(-1)}, F(1))
        add_le({7: F(2 * er2 - 1), 0: F(-1), 1: F(-1), 2: F(-1)}, F(1))

    obj = [F(1), F(1), F(1)] + [F(0)] * (nvars - 3)
    return solve_lp_exact(A, b, obj, maximize=True)


def main() -> None:
    t0 = time.monotonic()
    print("=" * 96)
    print("TEST LP EXACT `ω(d) = 4, e₀ = 1, e = (E, 1, 1)` AVEC 2 PRIMES EXTRA `r₁ ≠ r₂ ∈ V_out` (`Fin 6`)")
    print("=" * 96)
    for E in (3, 5, 10, 50):
        surv = []
        tot = 0
        for a_vec in [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]:
            for t1 in (1, 2):  # r1 vise q2 ou q3
                for t2 in (1, 2):  # r2 vise q2 ou q3
                    if t2 < t1:
                        continue
                    tot += 1
                    st, val, sol = solve_w4_two_extra((E, 1, 1), a_vec, t1, t2, 1, 1, "two_r")
                    if st != "infeasible":
                        surv.append((a_vec, t1, t2, val, sol))
        print(f"  E = {E:2d} (er1=er2=1) : {tot - len(surv):2d}/{tot} FERMÉS | {len(surv)} survivants")
        for a_vec, t1, t2, val, sol in surv[:8]:
            print(f"    a={a_vec} t=({t1+1},{t2+1}) | max∑α={fmt_f(val):6s} | sol={list(map(fmt_f, sol))}")

    print("\n" + "=" * 96)
    print("TEST LP EXACT `ω(d) = 4, e₀ = 1, e = (E1, E2, 1)` (2 ≤ E2 ≤ E1) AVEC 1 ou 2 PRIMES EXTRA")
    print("=" * 96)
    for e1, e2 in [(2, 2), (3, 2), (4, 2), (5, 2), (10, 2), (3, 3), (4, 3), (10, 3)]:
        surv0, surv1, surv2 = [], [], []
        for a_vec in [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]:
            st0, v0, s0 = solve_w4_two_extra((e1, e2, 1), a_vec, 2, 2, 1, 1, "none")
            if st0 != "infeasible":
                surv0.append((a_vec, v0))
            st1, v1, s1 = solve_w4_two_extra((e1, e2, 1), a_vec, 2, 2, 1, 1, "one_r")
            if st1 != "infeasible":
                surv1.append((a_vec, v1, s1))
            st2, v2, s2 = solve_w4_two_extra((e1, e2, 1), a_vec, 2, 2, 1, 1, "two_r")
            if st2 != "infeasible":
                surv2.append((a_vec, v2, s2))
        print(f"  e=({e1:2d},{e2},1) | none:{6-len(surv0)}/6 | 1r(q3):{6-len(surv1)}/6 | 2r(q3,q3):{6-len(surv2)}/6")
        if surv2:
            for a_vec, v2, s2 in surv2[:3]:
                print(f"      [2r surv] a={a_vec} max={fmt_f(v2)} sol={list(map(fmt_f, s2))}")

    print("\n" + "=" * 96)
    print("TEST LP EXACT `ω(d) = 4, e₀ = 1, e = (E1, E2, E3)` (2 ≤ E3 ≤ E2 ≤ E1) SANS EXTRA")
    print("=" * 96)
    for e1, e2, e3 in [(2, 2, 2), (3, 2, 2), (4, 2, 2), (7, 2, 2), (4, 3, 2), (3, 3, 3), (4, 3, 3), (10, 2, 2)]:
        surv = []
        for a_vec in [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)]:
            st, val, sol = solve_w4_two_extra((e1, e2, e3), a_vec, 2, 2, 1, 1, "none")
            if st != "infeasible":
                surv.append((a_vec, val, sol))
        print(f"  e=({e1:2d},{e2},{e3}) : {6 - len(surv)}/6 FERMÉS | {len(surv)} survivants : "
              + "; ".join(f"a={a} α=({fmt_f(s[0])},{fmt_f(s[1])},{fmt_f(s[2])})" for a, _, s in surv[:3]))

    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
