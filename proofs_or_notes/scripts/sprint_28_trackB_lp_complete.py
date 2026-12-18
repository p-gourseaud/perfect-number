#!/usr/bin/env python3
"""
Sprint 28 (Cycle 54) — Track B (`T17`) :
Cartographie LP EXACTE (`Fraction`, ZÉRO `float`) complète de `e₀ = 1, 1 < g` sur `ω(d) = 3`
(incluant les primes extra `r ∈ m.pf \ d.pf` ciblant `q₀`, `q₁` ou `q₂`, et la coupure `q₁, q₂ ≤ q₀`
de `LockCJointRadicalV2` [`α₁, α₂ ≤ 1`]) + balayage exact `(e₁, e₂)` pour trouver le seuil exact
où TOUT `e₁ ≥ E₀` ferme ou identifier les survivants exacts !
"""

from __future__ import annotations

import time
from fractions import Fraction

from sprint_28_trackB_explore import fmt_f, solve_lp_exact

F = Fraction


def solve_w3_with_optional_extra(
    e1: int,
    e2: int,
    a1: int,
    a2: int,
    v2_exact: int | None = None,
    s2_exact: int | None = None,
    extra_target: str | None = None,  # None, "q0", "q1", "q2"
    e_r: int = 1,
    q0_is_max: bool = True,           # α₁ ≤ 1, α₂ ≤ 1 (déjà prouvé en Volet B via Poly_plane !)
    v1_max_override: int | None = None,
):
    """
    LP exact pour `ω(d) = 3, e₀ = 1, 1 < g`, avec `extra_target ∈ {None, 'q0', 'q1', 'q2'}`.
    Note : lorsque `extra_target ∈ {'q1', 'q2'}` (donc `a1 + a2 = 2`), il y a un prime extra `r ∣ P.v`,
    MAIS `P.v` peut aussi contenir d'autres primes (donc on NE met PAS `β_v ≤ (e1-1) α1`!).
    """
    with_extra = extra_target is not None
    # Vars: 0:α1, 1:α2, 2:γ_g, 3:σ_s, 4:β_v, 5:g1, 6:g2, (7:ρ)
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
    # g1 ≤ v1_max * α1 ; g2 ≤ 2 e2 α2 (ou = v2 α2)
    v1_cap = v1_max_override if v1_max_override is not None else 2 * e1
    add_le({5: F(1), 0: F(-v1_cap)}, F(0))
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
    # q0_is_max (Poly_plane): α1 ≤ 1, α2 ≤ 1
    if q0_is_max:
        add_le({0: F(1)}, F(1))
        add_le({1: F(1)}, F(1))
    # a1, a2:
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
                if a2 == 1:
                    add_ge({2: F(1), 1: F(3)}, F(2))
                elif a2 == 2:
                    add_ge({2: F(2), 1: F(3)}, F(4))
    # Contrainte exacte `v_{q1}(g) + v_{q1}(s) ≤ v_{q1}(d) ≤ 2 e1` :
    #   si s2_exact == 0 alors σ_s = v_s(q1) * α1, donc g1 + σ_s ≤ 2 e1 α1 :
    if s2_exact == 0:
        add_le({5: F(1), 3: F(1), 0: F(-2 * e1)}, F(0))
    # Extra prime r ∣ P.v:
    if with_extra:
        add_le({7: F(e_r), 4: F(-1)}, F(0))
        add_le({7: F(2 * e_r - 1), 0: F(-1), 1: F(-1)}, F(1))
        if extra_target == "q0":
            extra_a = 2 - a1 - a2
            assert extra_a >= 1
            add_ge({7: F(2 * e_r)}, F(extra_a))
            if e_r == 1:
                if extra_a == 1:
                    add_ge({2: F(1), 7: F(3)}, F(2))
                elif extra_a == 2:
                    add_ge({2: F(2), 7: F(3)}, F(4))
        elif extra_target == "q1":
            add_ge({7: F(2 * e_r), 0: F(-1)}, F(0))
        elif extra_target == "q2":
            add_ge({7: F(2 * e_r), 1: F(-1)}, F(0))

    obj = [F(1), F(1)] + [F(0)] * (nvars - 2)
    return solve_lp_exact(A, b, obj, maximize=True)


def main() -> None:
    t0 = time.monotonic()
    print("=" * 96)
    print("A. ω(d) = 3, e₁ = E, e₂ = 1, a₁+a₂ = 2, SANS contrainte β_v (d'autres primes dans P.v possibles)")
    print("   AVEC q₀ = max (α₁, α₂ ≤ 1, déjà prouvé par Poly_plane) — test extra_target = None / q1 / q2")
    print("=" * 96)
    for target in (None, "q1", "q2"):
        print(f"\n--- extra_target = {target} (e_r = 1) ---")
        for E in (3, 4, 5, 10, 50):
            surv = []
            tot = 0
            for a1, a2 in [(2, 0), (1, 1), (0, 2)]:
                for v2 in (0, 1, 2):
                    for s2 in (0, 1):
                        if v2 == 2 and s2 == 1:
                            continue
                        tot += 1
                        st, val, sol = solve_w3_with_optional_extra(
                            E, 1, a1, a2, v2_exact=v2, s2_exact=s2,
                            extra_target=target, e_r=1, q0_is_max=True
                        )
                        if st != "infeasible":
                            surv.append((a1, a2, v2, s2, val, sol))
            print(f"  E = {E:2d} : {tot - len(surv):2d}/{tot} FERMÉS | {len(surv)} survivants")
            for a1, a2, v2, s2, val, sol in surv:
                print(f"         a=({a1},{a2}) v2={v2} s2={s2} | max(α1+α2)={fmt_f(val):6s} | sol={list(map(fmt_f, sol))}")

    print("\n" + "=" * 96)
    print("B. ω(d) = 3, 2 ≤ e₁, 2 ≤ e₂, a₁+a₂ = 2, SANS contrainte β_v, AVEC q₀ = max (α₁, α₂ ≤ 1)")
    print("=" * 96)
    for e2 in (2, 3, 4):
        surv_Es = []
        for e1 in range(e2, 16):
            surv = []
            for a1, a2 in [(2, 0), (1, 1), (0, 2)]:
                st, val, sol = solve_w3_with_optional_extra(
                    e1, e2, a1, a2, extra_target=None, q0_is_max=True
                )
                if st != "infeasible":
                    surv.append((a1, a2, val, sol))
            if surv:
                surv_Es.append((e1, surv))
        print(f"  e₂ = {e2} : survivants pour e₁ ∈ {[x[0] for x in surv_Es]} (fermé 100 % pour tout e₁ > {max([x[0] for x in surv_Es], default=e2-1)} !)")
        for e1, surv in surv_Es:
            print(f"    e=({e1},{e2}) : " + "; ".join(f"a=({a1},{a2}) α=({fmt_f(s[0])},{fmt_f(s[1])}) γ={fmt_f(s[2])} β={fmt_f(s[4])}" for a1, a2, _, s in surv))

    print("\n" + "=" * 96)
    print("C. VÉRIFICATION DU SEUIL DE FERMETURE POUR `e₁ ≥ E, e₂ ≥ 2` AVEC EXTRA `q₀` (`a₁+a₂ < 2`)")
    print("=" * 96)
    for e2 in (1, 2, 3):
        for e1 in (2, 3, 4, 5, 10):
            surv = 0
            for a1, a2 in [(1, 0), (0, 1), (0, 0)]:
                for er in (1, 2):
                    if e2 == 1:
                        for v2 in (0, 1, 2):
                            for s2 in (0, 1):
                                if v2 == 2 and s2 == 1:
                                    continue
                                st, _, _ = solve_w3_with_optional_extra(
                                    e1, e2, a1, a2, v2_exact=v2, s2_exact=s2,
                                    extra_target="q0", e_r=er, q0_is_max=True
                                )
                                if st != "infeasible":
                                    surv += 1
                    else:
                        st, _, _ = solve_w3_with_optional_extra(
                            e1, e2, a1, a2, extra_target="q0", e_r=er, q0_is_max=True
                        )
                        if st != "infeasible":
                            surv += 1
            if surv > 0 or (e1 in (2, 3, 4)):
                print(f"  e=({e1:2d},{e2}) +Eq_ex(q0) : {surv} survivants")

    print(f"\nTerminé en {time.monotonic() - t0:.2f}s.")


if __name__ == "__main__":
    main()
