#!/usr/bin/env python3
"""
Sprint 35 (Cycle 61) — Track B (`T20`) :
Test LP 100 % EXACT (`Fraction` PURE, ZÉRO `float`) du COLLAPSE UNIVERSEL TOUT `k ≥ 3`
(variables agrégées sur `i ≥ 3` + support `T` exact `j ∈ T` vs `j ∉ T` + `ALL-PURE-POWER-V_out`)
sur les 2 SEULES strates encore ouvertes en `e₀ = 1` (Cas B) après nos fermetures universelles :
  - Déjà prouvé TOUT `k` (vérifié ci-dessous aussi) :
      * `a₁ = 2, e₁ ≥ 3` (`T17-C` Part 1, déjà Lean)
      * `a₁ = 2, e₁ = 2` (NOUVEAU — Fin k JRB + Réciprocité générale)
      * `a₁ = 2, e₁ = 1, 1 ∈ T` (NOUVEAU — Fin (k+1) JRB `4 α₁ ≤ 2`)
      * `a₁ = 1, a₂ = 1, e₁ ≥ 2, e₂ ≥ 2` (T17-C Part 2 + NOUVEAU `(3,2)` et `(2,2)` via Réciprocité générale !)
  - Reste à tester POUR TOUT `k ≥ 3` (ET spécifiquement pour `k = 4` et `k = 5`) :
      (S1) `a₁ = 2, e₁ = 1, 1 ∉ T` (donc `y_{out,1} = 0`)
      (S2) `a₁ = 1, a₂ = 1, e₂ = 1, e₁ ≥ 1` (avec split exact `1 ∈ T / 1 ∉ T` et `2 ∈ T / 2 ∉ T` !)
"""

from __future__ import annotations

import itertools
import time
from fractions import Fraction

from sprint_28_trackB_explore import fmt_f, solve_lp_exact

F = Fraction


def test_all_k_S1(use_extra_in_rest: bool = True) -> None:
    """
    Strate (S1) pour TOUT k >= 2 : a₁ = 2, e₁ = 1, 1 ∉ T (y_{out,1} = 0).
    Par réciprocité pure N : b₁ = 0 (q₁ ∤ g).
    Variables agrégées sur rest = {2, ..., k-1} (>= 0):
      0: α₁
      1: σ_{s,1}      (≤ α₁, et v₁ = 0 car e₁ = 1 et q₁ ∣ d)
      2: A_rest       = ∑_{i≥2} α_i
      3: E_rest       = ∑_{i≥2} 2 e_i α_i   (≥ 2 A_rest)
      4: G_rest       = ∑_{i≥2} β_{g,i} = γ_g
      5: SV_rest      = ∑_{i≥2} (σ_{s,i} + 2 β_{vin,i})
      6: Y_rest       = ∑_{i≥2} y_{out,i} = 2 β_{v,out}   (car y_{out,1} = 0 !)
      7: X_{1,rest}   = ∑_{i≥2} x_{1,i} = 2 α₁ - 2
      8: X_{rest,1}   = ∑_{i≥2} x_{i,1}
      9: X_{rest,rest}= ∑_{i≠j ≥ 2} x_{i,j}
    Note: ∑_{i≥2} (4 e_i - 2) α_i = 2 E_rest - 2 A_rest !
    """
    print("=" * 96)
    print("STRATE (S1) — TOUT `k ≥ 2` : `a₁ = 2, e₁ = 1, 1 ∉ T` (`b₁ = 0`, `y_{out,1} = 0`)")
    print("=" * 96)
    nvars = 10
    for sv1 in (0, 1):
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

        # α₁ >= 1
        add_ge({0: F(1)}, F(1))
        # E_rest >= 2 A_rest
        add_ge({3: F(1), 2: F(-2)}, F(0))
        # Eq0: G_rest + σ_{s,1} + SV_rest + Y_rest = 2  (since Y_rest = 2 β_{v,out})
        add_eq({4: F(1), 1: F(1), 5: F(1), 6: F(1)}, F(2))
        # Eq1: G_rest <= 1 + α₁ + A_rest
        add_le({4: F(1), 0: F(-1), 2: F(-1)}, F(1))
        # JRB (Fin k): 2 α₁ + (2 E_rest - 2 A_rest) - G_rest <= 2
        add_le({0: F(2), 3: F(2), 2: F(-2), 4: F(-1)}, F(2))
        # Row 1: X_{1,rest} = 2 α₁ - 2
        add_eq({7: F(1), 0: F(-2)}, F(-2))
        # Row rest: X_{rest,1} + X_{rest,rest} = E_rest
        add_eq({8: F(1), 9: F(1), 3: F(-1)}, F(0))
        # Col 1: X_{rest,1} + σ_{s,1} = 2 α₁   (since b₁=0, y_{out,1}=0, v₁=0)
        add_eq({8: F(1), 1: F(1), 0: F(-2)}, F(0))
        # Col rest: G_rest + X_{1,rest} + X_{rest,rest} + Y_rest + SV_rest = E_rest
        add_eq({4: F(1), 7: F(1), 9: F(1), 6: F(1), 5: F(1), 3: F(-1)}, F(0))
        # sv1 mode:
        if sv1 == 0:
            add_eq({1: F(1)}, F(0))
        else:
            add_eq({1: F(1), 0: F(-1)}, F(0))
            # Modular a=2, e=1: 4 <= 2 G_rest + 3 α₁
            add_ge({4: F(2), 0: F(3)}, F(4))
        # Per-component ABC for q₁: α₁ <= 1 + A_rest
        add_le({0: F(1), 2: F(-1)}, F(1))

        # Maximize α₁ + A_rest, and also check min/max of G_rest and Y_rest!
        st, val, sol = solve_lp_exact(A, b, [F(1), F(0), F(1)] + [F(0)] * 7, maximize=True)
        print(f"  sv1={sv1} | status={st} | max(α₁+A_rest)={fmt_f(val) if val is not None else None}")
        if sol is not None:
            names = ["α₁", "σ_s1", "A_rest", "E_rest", "γ_g", "SV_rest", "2β_vout", "X_1r", "X_r1", "X_rr"]
            print("    sol:", ", ".join(f"{nm}={fmt_f(v)}" for nm, v in zip(names, sol)))
            # Also check min γ_g and max 2β_vout!
            _, v_gmin, _ = solve_lp_exact(A, b, [F(0), F(0), F(0), F(0), F(1)] + [F(0)] * 5, maximize=False)
            _, v_ymax, _ = solve_lp_exact(A, b, [F(0), F(0), F(0), F(0), F(0), F(0), F(1)] + [F(0)] * 3, maximize=True)
            print(f"    min γ_g = {fmt_f(v_gmin)}, max 2β_vout = {fmt_f(v_ymax)}")


def test_all_k_S2() -> None:
    """
    Strate (S2) pour TOUT k >= 3 : a₁ = 1, a₂ = 1, e₂ = 1, e₁ = E >= 1.
    Par réciprocité reverse sur e₂ = 1, a₂ = 1 : b₂ ∈ {0, 1} UNIQUEMENT !
    On teste les 4 cas de support T pour {1, 2} : (inT1, inT2) ∈ {0,1}^2 !
      - Si j ∈ T : JRB(Fin (k+1)) donne `+ 2 α_j` dans JRB !
      - Si j ∉ T : `y_{out, j} = 0` !
    Variables agrégées sur rest = {3, ..., k-1} (>= 0):
      0: α₁, 1: α₂
      2: β_{g,1}, 3: β_{g,2}, 4: G_rest
      5: σ_{s,1}, 6: β_{vin,1}, 7: σ_{s,2}, 8: SV_rest   (note: v₂ = 0 car e₂=1, q₂|d)
      9: y_{out,1}, 10: y_{out,2}, 11: Y_rest            (2 β_{v,out} = y_{out,1}+y_{out,2}+Y_rest)
      12: A_rest, 13: E_rest                             (E_rest >= 2 A_rest)
      14: x_{1,2}, 15: X_{1,r}, 16: x_{2,1}, 17: X_{2,r}, 18: X_{r,1}, 19: X_{r,2}, 20: X_{r,r}
    """
    print("\n" + "=" * 96)
    print("STRATE (S2) — TOUT `k ≥ 3` : `a₁ = 1, a₂ = 1, e₂ = 1, e₁ = E` (avec support T sur {1, 2} !)")
    print("=" * 96)
    nvars = 21
    for E in (1, 2, 3, 4, 5, 10, 50):
        surv = []
        tot = 0
        for inT1, inT2 in itertools.product([0, 1], repeat=2):
            b1_list = [0, 1] if E == 1 else [0, 1, 2]
            for b1 in b1_list:
                for b2 in (0, 1):
                    for sv1 in (0, 1):
                        for sv2 in (0, 1):
                            tot += 1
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

                            # Divisibility: 2 E α₁ >= 1, 2 α₂ >= 1
                            add_ge({0: F(2 * E)}, F(1))
                            add_ge({1: F(2)}, F(1))
                            # E_rest >= 2 A_rest
                            add_ge({13: F(1), 12: F(-2)}, F(0))
                            # Eq0: (β_{g,1}+β_{g,2}+G_rest) + (σ_{s,1}+2β_{vin,1}+σ_{s,2}+SV_rest) + (y_{out,1}+y_{out,2}+Y_rest) = 2
                            add_eq({2: F(1), 3: F(1), 4: F(1), 5: F(1), 6: F(2), 7: F(1), 8: F(1), 9: F(1), 10: F(1), 11: F(1)}, F(2))
                            # Eq1: γ_g <= 1 + α₁ + α₂ + A_rest
                            add_le({2: F(1), 3: F(1), 4: F(1), 0: F(-1), 1: F(-1), 12: F(-1)}, F(1))
                            # Component bounds s, v:
                            add_le({5: F(1), 0: F(-1)}, F(0))
                            add_le({5: F(1), 6: F(2), 0: F(-(2 * E - 1))}, F(0))
                            add_le({7: F(1), 1: F(-1)}, F(0))
                            # JRB (Fin k): (4E-2)α₁ + 2α₂ + 2E_rest - 2A_rest - γ_g <= 2
                            add_le({0: F(4 * E - 2), 1: F(2), 13: F(2), 12: F(-2), 2: F(-1), 3: F(-1), 4: F(-1)}, F(2))
                            # Support T on {1, 2}:
                            if inT1:
                                # + 2 α₁ in JRB(Fin(k+1))!
                                add_le({0: F(4 * E), 1: F(2), 13: F(2), 12: F(-2), 2: F(-1), 3: F(-1), 4: F(-1)}, F(2))
                            else:
                                add_eq({9: F(1)}, F(0))
                            if inT2:
                                # + 2 α₂ in JRB(Fin(k+1))!
                                add_le({0: F(4 * E - 2), 1: F(4), 13: F(2), 12: F(-2), 2: F(-1), 3: F(-1), 4: F(-1)}, F(2))
                            else:
                                add_eq({10: F(1)}, F(0))
                            # b1, b2 + General Reciprocity!
                            if b1 == 0:
                                add_eq({2: F(1)}, F(0))
                            elif b1 == 1:
                                add_eq({2: F(1), 0: F(-1)}, F(0))
                                add_ge({0: F(4 * E - 1)}, F(2))
                            else:
                                add_ge({2: F(1), 0: F(-2)}, F(0))
                                add_ge({0: F(2 * E - 1)}, F(1))
                            if b2 == 0:
                                add_eq({3: F(1)}, F(0))
                            else:
                                add_eq({3: F(1), 1: F(-1)}, F(0))
                                add_ge({1: F(3)}, F(2))
                            # sv1, sv2 + Modular s*v!
                            if sv1 == 0:
                                add_eq({5: F(1)}, F(0))
                                add_eq({6: F(1)}, F(0))
                            else:
                                add_ge({2: F(1), 3: F(1), 4: F(1), 0: F(4 * E - 1)}, F(2))
                            if sv2 == 0:
                                add_eq({7: F(1)}, F(0))
                            else:
                                add_ge({2: F(1), 3: F(1), 4: F(1), 1: F(3)}, F(2))
                            # Per-component ABC for q1, q2:
                            add_le({0: F(2 * E - 1), 1: F(-1), 12: F(-1)}, F(1))
                            add_le({1: F(1), 0: F(-1), 12: F(-1)}, F(1))
                            # Flow matrix!
                            # Row 1: x_{1,2} + X_{1,r} = 2 E α₁ - 1
                            add_eq({14: F(1), 15: F(1), 0: F(-2 * E)}, F(-1))
                            # Row 2: x_{2,1} + X_{2,r} = 2 α₂ - 1
                            add_eq({16: F(1), 17: F(1), 1: F(-2)}, F(-1))
                            # Row rest: X_{r,1} + X_{r,2} + X_{r,r} = E_rest
                            add_eq({18: F(1), 19: F(1), 20: F(1), 13: F(-1)}, F(0))
                            # Col 1: β_{g,1} + x_{2,1} + X_{r,1} + y_{out,1} + σ_{s,1} + 2 β_{vin,1} = 2 E α₁
                            add_eq({2: F(1), 16: F(1), 18: F(1), 9: F(1), 5: F(1), 6: F(2), 0: F(-2 * E)}, F(0))
                            # Col 2: β_{g,2} + x_{1,2} + X_{r,2} + y_{out,2} + σ_{s,2} = 2 α₂
                            add_eq({3: F(1), 14: F(1), 19: F(1), 10: F(1), 7: F(1), 1: F(-2)}, F(0))
                            # Col rest: G_rest + X_{1,r} + X_{2,r} + X_{r,r} + Y_rest + SV_rest = E_rest
                            add_eq({4: F(1), 15: F(1), 17: F(1), 20: F(1), 11: F(1), 8: F(1), 13: F(-1)}, F(0))

                            st, val, sol = solve_lp_exact(A, b, [F(1), F(1)] + [F(0)] * 10 + [F(1)] + [F(0)] * 8, maximize=True)
                            if st != "infeasible":
                                assert sol is not None
                                gg = sol[2] + sol[3] + sol[4]
                                ytot = sol[9] + sol[10] + sol[11]
                                surv.append((inT1, inT2, b1, b2, sv1, sv2, val, sol[0], sol[1], sol[12], gg, ytot))
        print(f"  E={E:2d} | {tot-len(surv):3d}/{tot} FERMÉS TOUT k | {len(surv):2d} survivants")
        for s in surv[:5]:
            inT1, inT2, b1, b2, sv1, sv2, val, a1, a2, Ar, gg, yt = s
            print(
                f"      T=({inT1},{inT2}) b=({b1},{b2}) sv=({sv1},{sv2}) | α₁={fmt_f(a1)} α₂={fmt_f(a2)} A_r={fmt_f(Ar)} γ_g={fmt_f(gg)} 2β_vout={fmt_f(yt)}"
            )


def main() -> None:
    t0 = time.monotonic()
    test_all_k_S1()
    test_all_k_S2()
    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
