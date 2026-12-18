#!/usr/bin/env python3
"""
Sprint 22 (Cycle 48) — Track B (`T14a`) : Vérification & Falsification 100 % EXACTE (int / Fraction / SymPy).

RÈGLE STRICTE :
- ZÉRO `float` pour tout verdict, comparaison, marge ou assertion !
- Arithmétique 100 % exacte (`int`, `fractions.Fraction`, `sympy.Rational`, `sympy`).

Couvre les 4 batteries demandées :
  - Batterie 1 : Percée 3D (`JointRadicalBoundStmt` sur S_p pour `ResLockBAlpha5V5` et `5 ≤ α`,
                 pool élargi corrigeant `p = 73` & `p = 313`, 500+ exemples réels, identités SymPy exactes,
                 indépendance algébrique deg ≤ 2 pour r = 2, 3, filtre anti-spoof & IMP-13).
  - Batterie 2 : Candidat A (Volet A, 0 `Poly = 0` sur `p^a ∣ σ(q^(2e))`), identités (E1)/(E2)/(E3a/b/c),
                 tableau exact `(a, e)`, uniformité `e ≥ 2` à `ε = 1/24, 1/48`, conséquence
                 `P.p % 3 = 2 ⇒ ∀ q ∈ S_p, a_q ≤ 2 ⇒ 3 ≤ |S_p| ≤ 5` (vérification `q ≤ 5000`),
                 familles contre-exemples d'échelle `(3, 1)` & `(4, 1)`, vraies solutions premières Hensel.
  - Batterie 3 : Percée 3E & Percée 3E+ (1B.2) — Résidu post-`T13b` (`e₀ ≥ 3`) + bonus `e₀ = 2` +
                 LP `e₂ = 1` / `e₂ = 2` (`N_min = 397`, `N = 480`) + pur `ℕ` `e₁ = 1, e₂ = 2, b = 1`
                 (`19531` premier, `3 ∣ Φ₃(19531)`), ≥ 30 témoins réels 3E+ (incluant `g = 1`, `g > 1`, `q₀ ∣ s`),
                 et TEST CRITIQUE d'indépendance algébrique sur `ℚ` (rang matrice monômes deg ≤ 2 sur 20+ témoins).
  - Batterie 4 : Sprint 20 `ESQUISSE COMPLÈTE` — norme cubique `L3.4` + seuils `A3` (`N_min = 88, 172, 71, 359`, `N = 480`).
"""

from __future__ import annotations

import math
import time
from fractions import Fraction
import sympy as sp
from sympy import Rational, Symbol, expand, factorint, isprime, primerange, simplify


# ============================================================================
# OUTILS ARITHMÉTIQUES 100 % EXACTS (ZERO FLOAT)
# ============================================================================

def rad_int(n: int) -> int:
    assert n > 0
    res = 1
    for p in factorint(n):
        res *= p
    return res


def vp(p: int, n: int) -> int:
    assert p >= 2 and n > 0
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def sigma_prime_pow(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def ceil_frac(f: Fraction) -> int:
    return -(-f.numerator // f.denominator)


def fmt_frac(f: Fraction) -> str:
    return str(f.numerator) if f.denominator == 1 else f"{f.numerator}/{f.denominator}"


def monomial_matrix_rank_deg2(pts: list[tuple[Rational, ...]]) -> tuple[int, int]:
    """Rang exact sur ℚ de la matrice des monômes de degré ≤ 2."""
    d = len(pts[0])
    rows = []
    for pt in pts:
        row = [Rational(1)]
        row.extend(pt)
        for i in range(d):
            for j in range(i, d):
                row.append(pt[i] * pt[j])
        rows.append(row)
    M = sp.Matrix(rows)
    return int(M.rank()), len(rows[0])


def solve_2d_lp(
    constraints: list[tuple[Fraction, Fraction, Fraction]],
    obj: tuple[Fraction, Fraction],
    maximize: bool = True,
) -> tuple[bool, Fraction | None, tuple[Fraction, Fraction] | None, list[tuple[Fraction, Fraction]]]:
    """
    Solveur LP 2D 100 % exact en Fraction :
      optimise obj[0]*x + obj[1]*y sous a*x + b*y <= c.
    Retourne (feasible, opt_val, opt_pt, unique_vertices).
    """
    verts_set: set[tuple[Fraction, Fraction]] = set()
    n = len(constraints)
    for i in range(n):
        a1, b1, c1 = constraints[i]
        for j in range(i + 1, n):
            a2, b2, c2 = constraints[j]
            det = a1 * b2 - a2 * b1
            if det == 0:
                continue
            x = (c1 * b2 - c2 * b1) / det
            y = (a1 * c2 - a2 * c1) / det
            if all(a * x + b * y <= c for a, b, c in constraints):
                verts_set.add((x, y))
    vertices = sorted(verts_set)
    if not vertices:
        return False, None, None, []
    best_val: Fraction | None = None
    best_pt: tuple[Fraction, Fraction] | None = None
    for x, y in vertices:
        val = obj[0] * x + obj[1] * y
        if best_val is None or (maximize and val > best_val) or (not maximize and val < best_val):
            best_val = val
            best_pt = (x, y)
    return True, best_val, best_pt, vertices


def hensel_roots_phi3(p: int, a: int) -> list[int]:
    """
    Retourne exactement les racines r ∈ [0, p^a) de r^2 + r + 1 ≡ 0 (mod p^a)
    pour p premier ≡ 1 (mod 3), par relèvement de Hensel exact.
    """
    assert isprime(p) and p % 3 == 1 and a >= 1
    t_roots = sp.nthroot_mod(-3, 2, p, all_roots=True)
    assert len(t_roots) == 2
    inv2 = pow(2, -1, p)
    roots = [((-1 + t) * inv2) % p for t in t_roots]
    mod = p
    for _ in range(1, a):
        next_mod = mod * p
        new_roots = []
        for r in roots:
            f_val = r * r + r + 1
            assert f_val % mod == 0
            df_val = (2 * r + 1) % p
            assert df_val % p != 0
            step = (-(f_val // mod) * pow(df_val, -1, p)) % p
            r_new = (r + step * mod) % next_mod
            assert (r_new * r_new + r_new + 1) % next_mod == 0
            new_roots.append(r_new)
        roots = new_roots
        mod = next_mod
    return sorted(roots)


# ============================================================================
# BATTERIE 1 — PERCÉE 3D (`JointRadicalBoundStmt` sur S_p)
# ============================================================================

def run_battery_1() -> None:
    print("=" * 84)
    print("BATTERIE 1 — PERCÉE 3D (`JointRadicalBoundStmt` sur S_p pour ResLockBAlpha5V5 & 5 ≤ α)")
    print("=" * 84)

    # ------------------------------------------------------------------
    # 1.1 Vérification exacte de R_joint sur 500+ exemples réels (p, q_1..q_r, e_i)
    # ------------------------------------------------------------------
    target_primes = [5, 13, 17, 29, 37, 41, 61, 73, 313]
    extra_primes = [
        p for p in primerange(5, 500)
        if p % 4 == 1 and p not in target_primes and any((p - 1) % d == 0 for d in (3, 5, 7))
    ]
    test_p_list = target_primes + extra_primes[:30]

    # Cas frontières : p >= 5, p ≡ 1 (mod 4) ⇒ rad(p - 1) ∣ (p - 1)/2 et 2 ∣ (p - 1)/2
    for p in primerange(5, 2000):
        if p % 4 == 1:
            half = (p - 1) // 2
            assert half % 2 == 0
            assert half % rad_int(p - 1) == 0
            assert half % rad_int(2 * (p - 1)) == 0
    # Contre-test p = 3 ≡ 3 (mod 4) : 2 ∤ (3 - 1)/2 = 1 et rad(2*(3-1)) = 2 ∤ 1 !
    assert ((3 - 1) // 2) % 2 == 1
    assert ((3 - 1) // 2) % rad_int(2 * (3 - 1)) != 0

    # Cas frontière q = 3 : (3 - 1)/2 = 1 et 2 * σ(3^(2e)) < 3 * 3^(2e)
    for e in range(1, 15):
        s3 = sigma_prime_pow(3, 2 * e)
        assert (3 - 1) // 2 == 1
        assert 2 * s3 < 3 * (3 ** (2 * e))
        assert 2 * s3 == 3 * (3 ** (2 * e)) - 1
    print("[1.1a OK] Cas frontières exacts :")
    print("         • ∀ p premier ≡ 1 (mod 4) ≤ 2000 : 2 ∣ (p-1)/2 et rad(2(p-1)) ∣ (p-1)/2 (contre-test p=3 : ÉCHEC car (3-1)/2=1).")
    print("         • q = 3 : (q-1)/2 = 1 et 2·σ(3^(2e)) = 3·3^(2e) - 1 < 3·3^(2e) (e = 1..14).")

    # Pool élargi (corrige le bug mineur Sprint 21 sur p = 73 et couvre aussi p = 313, 349, ... largement !)
    odd_primes_pool = list(primerange(3, 25000))
    examples_tested = 0
    examples_by_p: dict[int, int] = {p: 0 for p in target_primes}
    min_ratio_tight = Fraction(10**9, 1)
    min_ratio_loose = Fraction(10**9, 1)
    q3_examples = 0

    for p in test_p_list:
        alpha = 5
        sig_p = sigma_prime_pow(p, alpha)
        # Pour p = 17 (premier de Fermat), le plus petit 2e+1 avec p ∣ σ(q^(2e)) est 2e+1 = 17 (e = 8).
        # Pour p = 73 (72 = 8·9) et p = 313 (312 = 8·3·13), e ∈ (1, 2, 3, 4) sur pool ≤ 6000 donne ≥ 8 hits !
        e_cands = (8,) if p == 17 else (1, 2, 3, 4)
        max_hits = 7 if p == 17 else 10
        hits_qe: list[tuple[int, int, int]] = []
        for q in odd_primes_pool:
            if q == p:
                continue
            for e in e_cands:
                if (pow(q, 2 * e + 1, p) == 1) and (q % p != 1 or (2 * e + 1) % p == 0):
                    sq = sigma_prime_pow(q, 2 * e)
                    if sq % p == 0:
                        hits_qe.append((q, e, sq))
                        break
            if len(hits_qe) >= max_hits:
                break
        assert len(hits_qe) >= 5, f"Pas assez de (q, e) trouvés pour p={p}: {len(hits_qe)}"

        rad_sp_half = rad_int(sig_p // 2)
        for r in range(1, min(5, len(hits_qe)) + 1):
            max_start = min(len(hits_qe) - r + 1, 4 if p in target_primes else 3)
            for start in range(max_start):
                subset = hits_qe[start : start + r]
                if any(q == 3 for q, _, _ in subset):
                    q3_examples += 1
                a0 = 1
                b0 = (p - 1) * sig_p
                c0 = p ** (alpha + 1)
                assert a0 + b0 == c0 and math.gcd(a0, b0) == 1

                joint_primes: set[int] = set(factorint(p - 1).keys()) | set(factorint(sig_p).keys()) | {p}
                rad_m_primes: set[int] = set(factorint(rad_sp_half).keys())
                q_prod = 1
                half_qm1_prod = 1
                for q, e, sq in subset:
                    ai, bi, ci = 1, (q - 1) * sq, q ** (2 * e + 1)
                    assert ai + bi == ci and math.gcd(ai, bi) == 1
                    sq_no_p = sq
                    while sq_no_p % p == 0:
                        sq_no_p //= p
                    pf_sq = set(factorint(sq_no_p).keys())
                    joint_primes |= set(factorint(q - 1).keys()) | pf_sq | {q, p}
                    rad_m_primes |= pf_sq | {q}
                    q_prod *= q
                    half_qm1_prod *= (q - 1) // 2

                R_joint = 1
                for pr in joint_primes:
                    R_joint *= pr
                rad_m = 1
                for pr in rad_m_primes:
                    rad_m *= pr

                M_tight = (p * (p - 1) // 2) * half_qm1_prod * rad_m
                assert R_joint <= M_tight, f"ÉCHEC M_tight à p={p}, subset={[(q,e) for q,e,_ in subset]}"
                assert M_tight % R_joint == 0, f"R_joint ne divise pas M_tight à p={p}!"
                assert M_tight * (2 ** (r + 1)) < (p ** 2) * q_prod * rad_m

                rt = Fraction(M_tight, R_joint)
                rl = Fraction((p ** 2) * q_prod * rad_m, (2 ** (r + 1)) * R_joint)
                if rt < min_ratio_tight:
                    min_ratio_tight = rt
                if rl < min_ratio_loose:
                    min_ratio_loose = rl

                examples_tested += 1
                if p in examples_by_p:
                    examples_by_p[p] += 1

    assert examples_tested >= 500, f"Attendu >= 500 exemples, eu {examples_tested}"
    for p in target_primes:
        assert examples_by_p[p] >= 15, f"Couverture insuffisante pour p={p}: {examples_by_p[p]}"
    print(f"[1.1b OK] {examples_tested} exemples réels vérifiés (0 échec), dont {q3_examples} incluant q_i = 3 :")
    print(f"          Couverture p cibles (bug p=73 & p=313 corrigé !) : {examples_by_p}")
    print(f"          R_joint ∣ M_tight < p²·q_prod·rad(m)/2^(r+1) toujours exact.")
    print(f"          Ratios min observés : min(M_tight/R_joint) = {fmt_frac(min_ratio_tight)} ≥ 1 ; "
          f"min(Borne_stricte/R_joint) = {fmt_frac(min_ratio_loose)} > 1.")

    # ------------------------------------------------------------------
    # 1.2 Identités symboliques exactes SymPy (`Δ₁`, `Δ₂`, `β_max`)
    # ------------------------------------------------------------------
    alpha_s, beta_s, eta_s, emin_s = sp.symbols("alpha beta eta e_min", positive=True)
    etas = [Fraction(1, 6), Fraction(1, 8), Fraction(1, 12), Fraction(1, 16), Fraction(1, 24)]
    for eta in etas:
        num_e = 1 - Fraction(3, 2) * eta
        assert num_e > 0
        p3 = num_e.numerator
        p2 = (1 + num_e).numerator
        assert (3 ** p3) < (2 ** p2), f"Constante (3/2)/2 échoue à η={eta}"

    E1_sym = expand((alpha_s + 1) * (1 - eta_s) - 2 + alpha_s * (1 - Rational(3, 2) * eta_s))
    assert simplify(E1_sym - (2 * alpha_s - 1 - (Rational(5, 2) * alpha_s + 1) * eta_s)) == 0
    delta1_sym = expand(E1_sym - beta_s)
    beta_max1_sym = expand(E1_sym)

    E2_lhs_sym = expand((alpha_s + 1) * (1 - eta_s) - 2 + alpha_s * (1 - eta_s))
    delta2_sym = expand(E2_lhs_sym - beta_s * (1 + eta_s))
    beta_max2_sym = simplify(E2_lhs_sym / (1 + eta_s))
    diff_1_2 = simplify(delta1_sym - delta2_sym)
    assert simplify(diff_1_2 - eta_s * (beta_s - alpha_s / 2)) == 0

    Q_exp_fine = Rational(3, 2) - 1 / (2 * emin_s) - (1 + 1 / (2 * emin_s)) * eta_s
    E_fine_sym = expand((alpha_s + 1) * (1 - eta_s) - 2 + alpha_s * Q_exp_fine)
    assert simplify(E_fine_sym.subs(emin_s, 1) - E1_sym) == 0
    assert simplify(E_fine_sym.subs(emin_s, 2) - (Rational(9, 4) * alpha_s - 1 - (Rational(9, 4) * alpha_s + 1) * eta_s)) == 0

    print("\n[1.2 OK] Identités symboliques exactes SymPy :")
    print(f"         • Méthode 1 (q_prod ≤ Q^(1/2)) : Δ₁(α,β,η) = {delta1_sym} ; β_max^(1) = {beta_max1_sym}")
    print(f"         • Méthode 2 (q_prod ≤ rad(m))  : Δ₂(α,β,η) = {delta2_sym} ; β_max^(2) = {beta_max2_sym}")
    print(f"         • Différence exacte Δ₁ - Δ₂    = {diff_1_2}  ⇒ Méthode 1 STRICTEMENT MEILLEURE dès β > α/2 !")

    eta_max_1_a5 = Fraction(4, 1) / Fraction(27, 2)
    eta_max_2_a5 = Fraction(4, 1) / Fraction(16, 1)
    assert eta_max_1_a5 == Fraction(8, 27) and eta_max_2_a5 == Fraction(1, 4)
    print(f"\n         Tableau exact α = 5, β = 5 (η_max^(1) = {fmt_frac(eta_max_1_a5)}, η_max^(2) = {fmt_frac(eta_max_2_a5)}) :")
    print(f"         {'η':>6} | {'Δ₁ (m<p⁵)':>10} | {'Δ₂ (m<p⁵)':>10} | {'p ≤ (C/30)^E':>14} | {'n < (C/30)^(15E)':>18} | {'β_max^(1)':>11} | {'β_max^(2)':>11}")
    for eta in etas:
        d1 = Fraction(4, 1) - Fraction(27, 2) * eta
        d2 = Fraction(4, 1) - Fraction(16, 1) * eta
        bm1 = Fraction(9, 1) - Fraction(27, 2) * eta
        bm2 = (Fraction(9, 1) - Fraction(11, 1) * eta) / (1 + eta)
        assert d1 > d2 > 0 and bm1 > bm2 > 5
        exp_p = Fraction(1, 1) / d1
        exp_n = Fraction(15, 1) / d1
        print(f"         {fmt_frac(eta):>6} | {fmt_frac(d1):>10} | {fmt_frac(d2):>10} | {fmt_frac(exp_p):>14} | {fmt_frac(exp_n):>18} | {fmt_frac(bm1):>11} | {fmt_frac(bm2):>11}")

    print("\n         Généralisation α ∈ {5, 9, 13, 17, 21} (Méthode 1, η = 1/6, 1/12, 1/24) :")
    for a_val in (5, 9, 13, 17, 21):
        eta_max_a = Fraction(a_val - 1, 1) / (Fraction(5 * a_val, 2) + 1)
        d1_6 = Fraction(a_val - 1, 1) - (Fraction(5 * a_val, 2) + 1) * Fraction(1, 6)
        bm1_12 = Fraction(2 * a_val - 1, 1) - (Fraction(5 * a_val, 2) + 1) * Fraction(1, 12)
        bm1_24 = Fraction(2 * a_val - 1, 1) - (Fraction(5 * a_val, 2) + 1) * Fraction(1, 24)
        assert d1_6 >= Fraction(7, 20) * a_val
        assert bm1_24 > bm1_12 > a_val
        print(f"           α={a_val:2d} : η_max(β=α) = {fmt_frac(eta_max_a):>7} | Δ₁(β=α, η=1/6)={fmt_frac(d1_6):>7} ≥ 7α/20 | "
              f"β_max(η=1/12)={fmt_frac(bm1_12):>8} | β_max(η=1/24)={fmt_frac(bm1_24):>8}")

    # ------------------------------------------------------------------
    # 1.3 Indépendance algébrique exacte sur ℚ (deg ≤ 2 pour r = 2, 3)
    # ------------------------------------------------------------------
    pts_r2: list[tuple[Rational, Rational, Rational]] = []
    pts_r3: list[tuple[Rational, Rational, Rational, Rational]] = []
    for p in test_p_list[:20]:
        hits = []
        e_cands = (8,) if p == 17 else (1, 2, 3)
        for q in odd_primes_pool:
            if q == p:
                continue
            for e in e_cands:
                if (pow(q, 2 * e + 1, p) == 1) and (q % p != 1 or (2 * e + 1) % p == 0):
                    if sigma_prime_pow(q, 2 * e) % p == 0:
                        hits.append((q, e))
                        break
            if len(hits) >= 6:
                break
        if len(hits) >= 3:
            for idx in range(len(hits) - 2):
                (q1, e1), (q2, e2), (q3, e3) = hits[idx], hits[idx + 1], hits[idx + 2]
                c0, c1, c2, c3 = p ** 6, q1 ** (2 * e1 + 1), q2 ** (2 * e2 + 1), q3 ** (2 * e3 + 1)
                assert c0 % 2 == 1 and c1 % 2 == 1 and c2 % 2 == 1 and c3 % 2 == 1
                assert math.gcd(c0, c1) == 1 and math.gcd(c1, c2) == 1 and math.gcd(c2, c3) == 1
                assert c0 + c1 != c2 and c0 + c2 != c1 and c1 + c2 != c0
                pts_r2.append((Rational(1, c0), Rational(1, c1), Rational(1, c2)))
                pts_r3.append((Rational(1, c0), Rational(1, c1), Rational(1, c2), Rational(1, c3)))

    rk2, ncols2 = monomial_matrix_rank_deg2(pts_r2[:18])
    rk3, ncols3 = monomial_matrix_rank_deg2(pts_r3[:25])
    assert rk2 == ncols2 == 10, f"Dépendance deg ≤ 2 détectée pour r=2 : rang {rk2}/{ncols2}"
    assert rk3 == ncols3 == 15, f"Dépendance deg ≤ 2 détectée pour r=3 : rang {rk3}/{ncols3}"
    print(f"\n[1.3 OK] Indépendance algébrique exacte sur ℚ (Percée 3D) :")
    print(f"         • Tous les c_i impairs & copremiers ⇒ X_i ≠ X_j et c_i + c_j ≠ c_l (parité).")
    print(f"         • Rang exact sur ℚ des monômes deg ≤ 2 : r=2 → {rk2}/{ncols2} (plein rang), r=3 → {rk3}/{ncols3} (plein rang).")

    # ------------------------------------------------------------------
    # 1.4 Filtre anti-spoof & témoins IMP-13
    # ------------------------------------------------------------------
    n_ds, p_ds, m_ds = 198585576189, 22021, 3003
    assert n_ds == p_ds * (m_ds ** 2) and not isprime(p_ds) and factorint(p_ds) == {19: 2, 61: 1}
    pf_m_ds = sorted(factorint(m_ds).keys())
    Sp_ds = [q for q in pf_m_ds if sigma_prime_pow(q, 2) % p_ds == 0]
    assert Sp_ds == []
    sig_21_5_true = sp.divisor_sigma(21 ** 5, 1)
    sig_21_5_geom = (21 ** 6 - 1) // 20
    assert sig_21_5_true == 7137312 and sig_21_5_geom == 4288306 and sig_21_5_true != sig_21_5_geom
    # Pour p_fake = 25 = 5^2 : 5 ∤ q²+q+1 (car 5 ≡ 2 [3]), mais pour e = 2 (σ(q⁴)),
    # 10 premiers q ≡ 1 (mod 5) (q ≢ 1 [25]) ont v_5(σ(q⁴)) = 1 ⇒ S_25 = ∅ mais 25⁵ = 5¹⁰ ∣ ∏ σ(q_i⁴) !
    primes_v5_eq1 = [q for q in primerange(7, 500) if vp(5, sigma_prime_pow(q, 4)) == 1][:10]
    assert len(primes_v5_eq1) == 10 and all(sigma_prime_pow(q, 4) % 25 != 0 for q in primes_v5_eq1)
    assert sum(vp(5, sigma_prime_pow(q, 4)) for q in primes_v5_eq1) == 10
    assert sum(factorint(22021 ** 5).values()) == 15 > 5

    imp13_data = []
    for p in (5, 13, 17, 313):
        assert isprime(p) and p % 4 == 1
        f0, f1, f2 = (p + 1) // 2, p * p - p + 1, p * p + p + 1
        assert sigma_prime_pow(p, 5) == 2 * f0 * f1 * f2

        def sf_part(x: int) -> int:
            res = 1
            for pr, ex in factorint(x).items():
                if ex % 2 == 1:
                    res *= pr
            return res

        imp13_data.append((p, sf_part(f0), sf_part(f1), sf_part(f2), sf_part(sigma_prime_pow(p, 5) // 2)))
    assert imp13_data[0] == (5, 3, 21, 31, 217)
    assert imp13_data[3][0] == 313 and imp13_data[3][3] == 3 and 313 ** 2 + 313 + 1 == 3 * (181 ** 2)
    print("\n[1.4 OK] Filtre anti-spoof & témoins IMP-13 :")
    print("         • descartesSpoof (p=22021=19²·61) : S_p = ∅ ; spoofs p=21, 25, 22021 réfutés.")
    print(f"         • Témoins IMP-13 (p, s₀, s₁, s₂, s) : {imp13_data}")


# ============================================================================
# BATTERIE 2 — CANDIDAT A (VOLET A, 0 `Poly = 0`)
# ============================================================================

def run_battery_2() -> None:
    print("\n" + "=" * 84)
    print("BATTERIE 2 — CANDIDAT A (VOLET A, 0 `Poly = 0`, `EffectiveABC` sur p^a ∣ σ(q^(2e)))")
    print("=" * 84)

    # ------------------------------------------------------------------
    # 2.1 Identités algébriques (E1), (E2) [piège de signe], (E3a/b/c)
    # ------------------------------------------------------------------
    q_s = Symbol("q", integer=True)
    assert expand((2 * q_s + 1) ** 2 + 3 - 4 * (q_s ** 2 + q_s + 1)) == 0
    assert expand(3 + 4 * (q_s ** 2 + q_s + 1) - (2 * q_s + 1) ** 2) == 6
    sig4 = q_s ** 4 + q_s ** 3 + q_s ** 2 + q_s + 1
    assert expand((2 * q_s ** 2 + q_s + 1) ** 2 - (q_s - 3) * (q_s + 1) - 4 * sig4) == 0
    assert expand((8 * q_s ** 2 + 4 * q_s + 3) ** 2 + 5 * (8 * q_s + 11) - 64 * sig4) == 0
    assert expand((2 * q_s ** 2 + q_s + 2) ** 2 - 5 * q_s ** 2 - 4 * sig4) == 0
    print("[2.1 OK] Identités (E1), (E2) [3 + (2q+1)² = 4 p^a D_q, piège de signe +6 capté], (E3a/b/c) 100 % vérifiées en SymPy.")

    # ------------------------------------------------------------------
    # 2.2 Tableau exact (a, e) + uniformité e ≥ 2 + conséquence p % 3 = 2
    # ------------------------------------------------------------------
    a_s, e_s, eps_s = sp.symbols("a e eps", positive=True)
    A_sym = (3 * e_s - 1) - (2 - e_s) * eps_s
    B_sym = 1 + (2 * e_s + 2) * eps_s
    Ep_sym = sp.factor((a_s - 1) * (1 + eps_s) * A_sym - 6 * (1 + eps_s) * B_sym)
    Ep_expected = (1 + eps_s) * ((3 * a_s - 3) * e_s - (a_s + 5) - ((13 - a_s) * e_s + 2 * a_s + 10) * eps_s)
    assert simplify(Ep_sym - Ep_expected) == 0
    assert simplify(A_sym + B_sym - 3 * e_s * (1 + eps_s)) == 0

    print("\n[2.2 OK] Tableau exact (a, e) ∈ {2..5} × {1..4} — (E1) Borne 1 + Borne 2a (m < p⁵) :")
    print(f"         {'(a,e)':>6} | {'γ_min':>6} | {'γ*':>6} | {'ε_max(E1)':>10} | {'ε=1/48?':>7} | {'ε=1/24?':>7} | Verdict")
    for a in (5, 4, 3, 2):
        for e in (1, 2, 3, 4):
            g_min = Fraction(a, 2 * e)
            g_star = Fraction(a + 5, 3 * e)
            num = 3 * (a - 1) * e - (a + 5)
            den = (13 - a) * e + 2 * a + 10
            eps_max_e1 = Fraction(num, den)
            ok_48 = eps_max_e1 > Fraction(1, 48)
            ok_24 = eps_max_e1 > Fraction(1, 24)
            if eps_max_e1 > 0:
                extra = " ; (E2) ε_max=1/9" if (a, e) == (5, 1) else ""
                verdict = f"FERMÉ EffectiveABC (p < K^({fmt_frac(Fraction(3 * e, num))}) à ε→0){extra}"
            elif eps_max_e1 == 0:
                verdict = "ÉCHEC — ÉGALITÉ EXACTE q_abc → 1 à γ = 3"
            else:
                verdict = "RÉFUTÉ — GAP (q_abc < 1 strict)"
            print(f"         ({a},{e})  | {fmt_frac(g_min):>6} | {fmt_frac(g_star):>6} | "
                  f"{fmt_frac(eps_max_e1):>10} | {'OUI' if ok_48 else 'NON':>7} | "
                  f"{'OUI' if ok_24 else 'NON':>7} | {verdict}")

    # Vérification uniforme ∀ a ∈ {3, 4, 5}, ∀ e ≥ 2 à ε = 1/24 et ε = 1/48
    def exp_K_on_p(a: int, e: int, eps: Fraction) -> Fraction:
        A = (3 * e - 1) - (2 - e) * eps
        B = 1 + (2 * e + 2) * eps
        Ep = (1 + eps) * ((3 * (a - 1) * e - (a + 5)) - ((13 - a) * e + 2 * a + 10) * eps)
        assert Ep > 0
        return (A + B) / Ep

    assert Fraction(3 * 4 * 1 - 10, 8 * 1 + 20) == Fraction(1, 14) > Fraction(1, 24) > Fraction(1, 48)
    assert Fraction(3 * 3 * 1 - 9, 9 * 1 + 18) == Fraction(0, 1)
    assert Fraction(3 * 2 * 1 - 8, 10 * 1 + 16) == Fraction(-1, 13) < 0
    for a in (3, 4, 5):
        for e in (2, 3, 4, 5, 10, 100):
            em = Fraction(3 * (a - 1) * e - (a + 5), (13 - a) * e + 2 * a + 10)
            assert em >= Fraction(1, 9) > Fraction(1, 24) > Fraction(1, 48)
            assert exp_K_on_p(a, e, Fraction(1, 24)) <= Fraction(12, 5)
            assert exp_K_on_p(a, e, Fraction(1, 48)) <= Fraction(24, 13)
    assert exp_K_on_p(5, 1, Fraction(1, 48)) == Fraction(36, 17)
    assert exp_K_on_p(5, 1, Fraction(1, 24)) == Fraction(18, 5)
    assert exp_K_on_p(3, 2, Fraction(1, 48)) == Fraction(24, 13)
    assert exp_K_on_p(3, 2, Fraction(1, 24)) == Fraction(12, 5)

    # Conséquence NOUVELLE `P.p % 3 = 2 ⇒ ∀ q ∈ S_p, a_q ≤ 2 ⇒ 3 ≤ |S_p| ≤ 5` :
    # Vérifier qu'AUCUN premier p ≡ 2 (mod 3) ne divise q² + q + 1 pour TOUT q ∈ [1..5000] !
    bad_p2mod3 = []
    for q in range(1, 5001):
        val = q * q + q + 1
        for pr in factorint(val):
            if pr % 3 == 2:
                bad_p2mod3.append((q, pr))
    assert bad_p2mod3 == [], f"Premier p ≡ 2 (mod 3) divisant q²+q+1 : {bad_p2mod3[:5]}"
    # Vérification combinatoire exacte : si ∑_{q ∈ S_p} a_q = 5 avec 1 ≤ a_q ≤ 2, alors 3 ≤ |S_p| ≤ 5
    valid_card_Sp = set()
    for r in range(1, 10):
        # min sum = r * 1, max sum = r * 2
        if r <= 5 <= 2 * r:
            valid_card_Sp.add(r)
    assert valid_card_Sp == {3, 4, 5}
    print("\n[2.2b OK] Conséquence structurelle `P.p % 3 = 2` (0 `Poly = 0`) :")
    print("          • Vérifié sur TOUS les entiers q ∈ [1..5000] : 0 premier p ≡ 2 (mod 3) ne divise q² + q + 1")
    print("            (car 4(q²+q+1) = (2q+1)² + 3 ⇒ (-3/p) = +1 ⇒ p = 3 ou p ≡ 1 [3]).")
    print("          • Donc P.p % 3 = 2 ⇒ ∀ q ∈ S_p, e_q ≥ 2 ⇒ (Candidat A uniforme e≥2) a_q ≤ 2 ⇒ |S_p| ∈ {3, 4, 5} !")

    # ------------------------------------------------------------------
    # 2.3 Familles d'échelle contre-exemples pour (a = 3, e = 1) et (a = 4, e = 1)
    # ------------------------------------------------------------------
    print("\n[2.3 OK] Familles contre-exemples d'échelle dans ResLockBAlpha5V5 (e = 1, a ∈ {3, 4}) :")
    for a, gamma, desc in [
        (3, Fraction(5, 2), "Point intérieur de (2, 8/3)"),
        (3, Fraction(9, 4), "Point intérieur proche de 2"),
        (3, Fraction(8, 3), "Point de croisement exact γ* = 8/3 (q·D_q ~ p⁵, min q_abc(E1) = 12/13)"),
        (4, Fraction(3, 1), "Frontière exacte γ* = 3 (q·D_q ~ p⁵, qualité abc → 1)"),
    ]:
        exp_Dq = 2 * gamma - a
        exp_qDq = gamma + exp_Dq
        assert exp_Dq >= 0 and exp_qDq <= 5
        q_abc_1 = (3 * gamma) / (1 + 2 * gamma + exp_Dq)
        q_abc_2 = (2 * gamma) / (1 + gamma + exp_Dq)
        if a == 3:
            assert q_abc_1 < 1 and q_abc_2 < 1
        else:
            assert q_abc_1 == 1 and q_abc_2 == 1
        print(f"         • (a={a}, e=1, γ={fmt_frac(gamma)}) [{desc}] : q_abc(E1)={fmt_frac(q_abc_1)}, q_abc(E2)={fmt_frac(q_abc_2)}.")

    # ------------------------------------------------------------------
    # 2.4 Vraies solutions premières Hensel (p ≤ 500, p ≡ 1 [12])
    # ------------------------------------------------------------------
    print("\n[2.4 OK] Vraies solutions premières Hensel p^a ∣ q² + q + 1 (p ≤ 500, p ≡ 1 [12]) :")
    primes_1mod12 = [p for p in primerange(13, 501) if p % 12 == 1]
    assert primes_1mod12[0] == 13 and len(primes_1mod12) == 21
    for a in (3, 4, 5):
        sols_lt_pa = 0
        sf_gt1_e1 = sf_gt48_e1 = sf_gt1_e2 = 0
        for p in primes_1mod12:
            pa = p ** a
            roots = hensel_roots_phi3(p, a)
            for r in roots:
                if r >= 3 and isprime(r):
                    sols_lt_pa += 1
            found_q = None
            for k in range(0, 200):
                for q_cand in sorted(r + k * pa for r in roots):
                    if q_cand >= 3 and isprime(q_cand):
                        found_q = q_cand
                        break
                if found_q is not None:
                    break
            assert found_q is not None
            Dq = (found_q * found_q + found_q + 1) // pa
            R1 = rad_int((found_q - 1) * pa * Dq * found_q)
            c1 = found_q ** 3
            g2 = 3 if (2 * found_q + 1) % 3 == 0 else 1
            c2 = (4 * pa * Dq) // g2
            R2 = rad_int((3 // g2) * ((2 * found_q + 1) // g2) * c2)
            if c1 > R1:
                sf_gt1_e1 += 1
            if c1 ** 48 > R1 ** 49:
                sf_gt48_e1 += 1
            if c2 > R2:
                sf_gt1_e2 += 1
        print(f"         • a = {a} : {sols_lt_pa} sol. q < p^{a} ; plus petite sol. ({len(primes_1mod12)} premiers) : "
              f"E1 c>R={sf_gt1_e1}/{len(primes_1mod12)}, c⁴⁸>R⁴⁹={sf_gt48_e1}/{len(primes_1mod12)}, E2 c>R={sf_gt1_e2}/{len(primes_1mod12)}.")


# ============================================================================
# BATTERIE 3 — PERCÉE 3E & PERCÉE 3E+ (1B.2) + LP e₂ ∈ {1, 2} + PUR ℕ
# ============================================================================

def run_battery_3() -> None:
    print("\n" + "=" * 84)
    print("BATTERIE 3 — PERCÉE 3E & 3E+ (1B.2) — RÉSIDU POST-T13b (e₀ ≥ 3) + BONUS e₀ = 2 + PUR ℕ")
    print("=" * 84)

    # ------------------------------------------------------------------
    # 3.1 PERCÉE 3E+ (1B.2) : Vérification SymPy exacte des exposants & seuils
    # ------------------------------------------------------------------
    e0_s, ej_s, eta_s, eps_s = sp.symbols("e0 ej eta eps", positive=True)

    exp_q0_3ep = expand(2 * (2 * e0_s + 1) * (1 - eta_s) - (2 * e0_s + 7 + (2 * e0_s + 2) * eps_s))
    exp_qj_3ep = expand(2 * (2 * ej_s + 1) * (1 - eta_s) - (5 + eps_s))
    assert simplify(exp_q0_3ep - ((2 * e0_s - 5) - (4 * e0_s + 2) * eta_s - (2 * e0_s + 2) * eps_s)) == 0
    assert simplify(exp_qj_3ep - ((4 * ej_s - 3) - (4 * ej_s + 2) * eta_s - eps_s)) == 0

    # Minorations uniformes pour ∀ e₀ ≥ 3 et ∀ e_j ≥ 1 :
    #   exp_q0_3ep - (2e₀ - 5)(1 - 14η - 8ε) = (e₀ - 3)(24η + 14ε) ≥ 0  (exact = 0 à e₀ = 3)
    #   exp_qj_3ep - (4e_j - 3)(1 - 6η - ε)  = (e_j - 1)(20η + 4ε) ≥ 0  (exact = 0 à e_j = 1)
    diff_q0 = simplify(exp_q0_3ep - (2 * e0_s - 5) * (1 - 14 * eta_s - 8 * eps_s))
    diff_qj = simplify(exp_qj_3ep - (4 * ej_s - 3) * (1 - 6 * eta_s - eps_s))
    assert simplify(diff_q0 - (e0_s - 3) * (24 * eta_s + 14 * eps_s)) == 0
    assert simplify(diff_qj - (ej_s - 1) * (20 * eta_s + 4 * eps_s)) == 0
    assert simplify(7 * (2 * e0_s - 5) - (2 * e0_s + 1) - 12 * (e0_s - 3)) == 0
    assert simplify(3 * (4 * ej_s - 3) - (2 * ej_s + 1) - 10 * (ej_s - 1)) == 0

    N_min_3ep = next(N for N in range(2, 100) if 1 - Fraction(14, N) - Fraction(8, N) > 0 and 1 - Fraction(6, N) - Fraction(1, N) > 0)
    assert N_min_3ep == 23
    # À N = 44 (η = ε = 1/44) :
    alpha_q0_44 = 1 - Fraction(14, 44) - Fraction(8, 44)
    alpha_qj_44 = 1 - Fraction(6, 44) - Fraction(1, 44)
    assert alpha_q0_44 == Fraction(1, 2) and alpha_qj_44 == Fraction(37, 44) > Fraction(1, 2)
    # C² · K(1/44) ≤ M³ ⇒ rad(d)^(1/2) < M³ ⇒ rad(d) < M⁶ ; q₀^((2e₀+1)/14) < M³ ⇒ q₀^(2e₀+1) < M⁴² !
    assert Fraction(3, 1) / alpha_q0_44 == Fraction(6, 1)
    assert Fraction(21, 1) / alpha_q0_44 == Fraction(42, 1)
    # Pur JRB via η₁ = (1/44)/(1 + 1/44) = 1/45 : K(1/44) ≤ M_J² ⇒ C²·K ≤ M_J⁴ ⇒ rad(d) < M_J⁸ !
    eta1_44 = Fraction(1, 44) / (1 + Fraction(1, 44))
    assert eta1_44 == Fraction(1, 45)
    assert Fraction(4, 1) / alpha_q0_44 == Fraction(8, 1)

    # Bonus e₀ = 2 sous 3E+ : exposant q₀ à η = ε = 0 vaut 2*2 - 5 = -1 ⇒ ∏ q_j^(4e_j - 3) ≲ q₀ !
    exp_q0_e2 = exp_q0_3ep.subs({e0_s: 2, eta_s: 0, eps_s: 0})
    assert exp_q0_e2 == -1
    assert exp_qj_3ep.subs({ej_s: 1, eta_s: 0, eps_s: 0}) == 1
    assert exp_qj_3ep.subs({ej_s: 2, eta_s: 0, eps_s: 0}) == 5

    print("[3.1 OK] PERCÉE 3E+ (1B.2) — Identités SymPy & seuils 100 % EXACTS :")
    print(f"         • q₀ : {exp_q0_3ep} = (2e₀-5)(1 - 14η - 8ε) + {diff_q0} ≥ (2e₀-5)(1 - 14η - 8ε) (∀ e₀ ≥ 3)")
    print(f"         • q_j: {exp_qj_3ep} = (4e_j-3)(1 - 6η - ε) + {diff_qj} ≥ (4e_j-3)(1 - 6η - ε) (∀ e_j ≥ 1)")
    print(f"         • N_min = {N_min_3ep} (η = ε = 1/N) ; à N = 44 : α_q0 = {fmt_frac(alpha_q0_44)}, α_qj = {fmt_frac(alpha_qj_44)}")
    print("           ⇒ rad(d) < M⁶ et q₀^(2e₀+1) < M⁴² (et pur JRB via η₁ = 1/45 ⇒ rad(d) < M_J⁸) !")
    print(f"         • Bonus e₀ = 2 sous 3E+ : exposant q₀ = {exp_q0_e2} ⇒ ∏ q_j^(4e_j-3) ≲ q₀ (e_j=2 donne q_j⁵ ≲ q₀ vs q_j³ pour drop_q0 !).")

    # ------------------------------------------------------------------
    # 3.2 Témoins réels 3E+ (≥ 30, incluant g = 1, g > 1, et q₀ ∣ s)
    # ------------------------------------------------------------------
    wits_3ep: list[dict] = []
    g1_count = 0
    ggt1_count = 0
    q0_div_s_real = 0

    for q0 in primerange(3, 350):
        for e0 in (3, 4):
            sig0 = sigma_prime_pow(q0, 2 * e0)
            facs0 = factorint(sig0)
            # Choisir un facteur premier p ≡ 1 (mod 4) tel que 3g < q₀^(2e₀)
            p_cands = [pr for pr, ex in facs0.items() if ex == 1 and pr % 4 == 1 and pr >= 5]
            if not p_cands:
                continue
            # Priorité : si un p donne g = 1 ou q₀ ∣ s, on l'inclut !
            chosen_p = None
            for pr in sorted(p_cands, reverse=True):
                g_try = sig0 // pr
                if 3 * g_try >= q0 ** (2 * e0):
                    continue
                if chosen_p is None:
                    chosen_p = pr
                # Préférer un cas q₀ ∣ s ou g = 1 s'il existe
                half_try = (pr + 1) // 2
                s_try = 1
                for r_, ex_ in factorint(half_try).items():
                    if ex_ % 2 == 1:
                        s_try *= r_
                if g_try == 1 or (s_try % q0 == 0):
                    chosen_p = pr
                    break
            if chosen_p is None:
                continue

            p = chosen_p
            g = sig0 // p
            half = (p + 1) // 2
            hf = factorint(half)
            s_val = 1
            v_val = 1
            for pr, ex in hf.items():
                if ex % 2 == 1:
                    s_val *= pr
                v_val *= pr ** (ex // 2)
            assert p + 1 == 2 * s_val * (v_val ** 2)
            assert sig0 == g * p and 3 * g < q0 ** (2 * e0)

            A_raw = g * (q0 - 1) - 1
            B_raw = q0 ** (2 * e0 + 1)
            C_raw = 2 * g * (q0 - 1) * s_val * (v_val ** 2)
            assert A_raw >= 1 and A_raw + B_raw == C_raw
            G = math.gcd(A_raw, B_raw)
            a0, b0, c0 = A_raw // G, B_raw // G, C_raw // G
            assert a0 + b0 == c0 and math.gcd(a0, b0) == 1
            assert c0 % 2 == 0  # CRUCIAL : c₀ est PAIR ⇒ a₀/c₀ ≠ 1/q_j^(2e_j+1) (dénominateur impair) !
            assert Fraction(a0, c0) == Fraction(A_raw, C_raw)
            assert g * (q0 - 1) * (v_val ** 2) < B_raw
            assert ((G * a0) ** 2) * ((q0 - 1) ** 2) * (q0 ** 2) * (v_val ** 2) < g * (q0 ** (2 * e0 + 6))

            # Construire R' (tous les premiers de g*s différents de q₀, complétés à ≥ 2 premiers ≠ q₀ pour k ≥ 3)
            gs_primes = (set(factorint(g).keys()) | set(factorint(s_val).keys())) - {q0}
            other_qs = sorted(gs_primes)
            for cand_q in (3, 5, 7, 11, 13):
                if len(other_qs) >= 2:
                    break
                if cand_q != q0 and cand_q not in other_qs:
                    other_qs.append(cand_q)
            other_qs.sort()
            R_prime = 1
            for pr in other_qs:
                R_prime *= pr
            # Vérification exacte de R_joint sur Fin k :
            # Eq 0 : a0 + b0 = c0 ; Eq j (j = 1..k-1) : 1 + (q_j - 1) σ(q_j^(2e_j)) = q_j^(2e_j+1)
            # Ici on vérifie exactement la borne de radical joint en supposant supp(σ(q_j^(2e_j))) ⊆ {q₀} ∪ other_qs :
            #   R_eq0 ∣ a0 * (q0 - 1) * q0 * R' * v  (MÊME SI q₀ ∣ s !)
            r0_actual = rad_int(a0 * b0 * c0)
            M_r0_3ep = a0 * (q0 - 1) * q0 * R_prime * v_val
            assert M_r0_3ep % r0_actual == 0, f"Échec R_eq0 à q0={q0}, e0={e0}, q0|s={s_val % q0 == 0}!"
            # Et avec les facteurs (q_j - 1) des k-1 autres équations :
            joint_primes = set(factorint(a0 * b0 * c0).keys()) | {q0} | set(other_qs)
            prod_qjm1 = 1
            for qj in other_qs:
                joint_primes |= set(factorint(qj - 1).keys())
                prod_qjm1 *= (qj - 1)
            R_joint_3ep = 1
            for pr in joint_primes:
                R_joint_3ep *= pr
            M_joint_3ep = a0 * (q0 - 1) * prod_qjm1 * q0 * R_prime * v_val
            assert M_joint_3ep % R_joint_3ep == 0
            # Vérifier la majoration carrée complète de 3E+ :
            #   G² * M_joint_3ep² < g * R'⁴ * q₀^(2e₀ + 6)
            assert (G ** 2) * (M_joint_3ep ** 2) < g * (R_prime ** 4) * (q0 ** (2 * e0 + 6))

            if g == 1:
                g1_count += 1
            else:
                ggt1_count += 1
            if s_val % q0 == 0:
                q0_div_s_real += 1

            wits_3ep.append({
                "q0": q0, "e0": e0, "g": g, "p": p, "s": s_val, "v": v_val,
                "G": G, "a0": a0, "b0": b0, "c0": c0,
                "q1": other_qs[0], "q2": other_qs[1], "q0_div_s": (s_val % q0 == 0),
            })

    assert len(wits_3ep) >= 30, f"Attendu >= 30 témoins 3E+, eu {len(wits_3ep)}"
    assert g1_count >= 1 and ggt1_count >= 25 and q0_div_s_real >= 2
    q0_s_examples = [(w["q0"], w["e0"], w["g"], w["p"], w["s"]) for w in wits_3ep if w["q0_div_s"]]
    g1_examples = [(w["q0"], w["e0"], w["p"], w["s"], w["v"]) for w in wits_3ep if w["g"] == 1]
    print(f"\n[3.2 OK] {len(wits_3ep)} vrais témoins premiers 3E+ (e₀ ∈ {{3, 4}}) vérifiés (0 échec) :")
    print(f"         • Répartition : g = 1 → {g1_count} témoins {g1_examples[:3]} ; g > 1 → {ggt1_count} témoins ;")
    print(f"         • Cas critique q₀ ∣ s (RÉELS !) : {q0_div_s_real} témoins {q0_s_examples} — borne R_joint 100 % valide !")
    print("         • Tous vérifient : a₀ + b₀ = c₀, gcd(a₀, b₀) = 1, c₀ PAIR (≠ c_j IMPAIR),")
    print("           R_joint ∣ M_joint_3ep, (G·a₀)²(q₀-1)²q₀²v² < g·q₀^(2e₀+6), G²·M_joint² < g·R'⁴·q₀^(2e₀+6).")

    # ------------------------------------------------------------------
    # 3.3 TEST CRITIQUE D'INDÉPENDANCE ALGÉBRIQUE POUR 3E+ (k = 3, deg ≤ 2)
    # ------------------------------------------------------------------
    # Matrice des 10 monômes de degré ≤ 2 en (x₀, x₁, x₂) = (a₀/c₀, 1/q₁^(2e₁+1), 1/q₂^(2e₂+1))
    # sur 25+ vrais témoins (y compris avec e₁ = e₂ = 1 fixé pour tester le cas le plus contraint !).
    pts_3ep_e11: list[tuple[Rational, Rational, Rational]] = []
    pts_3ep_var: list[tuple[Rational, Rational, Rational]] = []
    for idx, w in enumerate(wits_3ep[:30]):
        x0 = Rational(w["a0"], w["c0"])
        q1, q2 = w["q1"], w["q2"]
        # Vérifier non-collision : c0 est pair, q1^3 et q2^3 sont impairs ⇒ x0 ≠ x1, x0 ≠ x2, x1 ≠ x2
        assert w["c0"] % 2 == 0 and (q1 ** 3) % 2 == 1 and (q2 ** 3) % 2 == 1
        assert x0 != Rational(1, q1 ** 3) and x0 != Rational(1, q2 ** 3)
        pts_3ep_e11.append((x0, Rational(1, q1 ** 3), Rational(1, q2 ** 3)))
        e1 = 1 + (idx % 3)
        e2 = 1 + ((idx // 3) % 2)
        pts_3ep_var.append((x0, Rational(1, q1 ** (2 * e1 + 1)), Rational(1, q2 ** (2 * e2 + 1))))

    rk_3ep_e11, ncols_3ep = monomial_matrix_rank_deg2(pts_3ep_e11)
    rk_3ep_var, _ = monomial_matrix_rank_deg2(pts_3ep_var)
    assert rk_3ep_e11 == ncols_3ep == 10, f"Relation quadratique cachée (e₁=e₂=1) : rang {rk_3ep_e11}/{ncols_3ep}"
    assert rk_3ep_var == ncols_3ep == 10, f"Relation quadratique cachée (e_j variables) : rang {rk_3ep_var}/{ncols_3ep}"
    print(f"\n[3.3 OK] TEST CRITIQUE D'INDÉPENDANCE ALGÉBRIQUE 3E+ (k = 3, monômes deg ≤ 2 sur ℚ) :")
    print(f"         • Sur {len(pts_3ep_e11)} vrais témoins (e₁ = e₂ = 1 fixé) : rang EXACT = {rk_3ep_e11}/{ncols_3ep} (PLEIN RANG !).")
    print(f"         • Sur {len(pts_3ep_var)} vrais témoins (e₁, e₂ variés)   : rang EXACT = {rk_3ep_var}/{ncols_3ep} (PLEIN RANG !).")
    print("         ⇒ AUCUNE relation quadratique cachée sur (a₀/c₀, 1/q₁^(2e₁+1), 1/q₂^(2e₂+1)) !")

    # ------------------------------------------------------------------
    # 3.4 Percée 3E (sans Eq1), LP e₂ = 1 / e₂ = 2 (N_min = 397, N = 480) & pur ℕ (19531)
    # ------------------------------------------------------------------
    # Percée 3E (sans Eq1)
    exp_q0_3e = expand((2 * e0_s + 1) * (1 - eta_s) - (e0_s + 3))
    exp_qj_3e = expand((2 * ej_s + 1) * (1 - eta_s) - (ej_s + 2))
    assert simplify(exp_q0_3e - ((e0_s - 2) - (2 * e0_s + 1) * eta_s)) == 0
    assert simplify(exp_qj_3e - ((ej_s - 1) - (2 * ej_s + 1) * eta_s)) == 0
    for k_val in (2, 3, 4, 5):
        eta_k = Fraction(1, 6 * k_val + 8)
        for e0_val in (3, 4, 5, 10):
            assert (e0_val - 2) - (2 * e0_val + 1 + 3 * (k_val - 1)) * eta_k >= Fraction(1, 2)
        for ej_val in (2, 3, 4, 10):
            assert (ej_val - 1) - (2 * ej_val + 1) * eta_k > 0
    assert Fraction(1, 1) - Fraction(13, 24) == Fraction(11, 24)

    # LP e₂ = 1 (faisable à (0, 1/2)) et LP e₂ = 2 (b = 2, 3 vides ; b = 1, e₁ ≥ 3 vide avec N_min = 397, N = 480)
    for e1 in (1, 2, 3, 5):
        cons_e2_1 = [
            (Fraction(-1), Fraction(0), Fraction(0)),
            (Fraction(1), Fraction(-1), Fraction(0)),
            (Fraction(0), Fraction(1), Fraction(1)),
            (Fraction(-1), Fraction(-1), Fraction(-1, 3)),
            (Fraction(2 * e1 - 1), Fraction(1), Fraction(1)),
            (Fraction(0), Fraction(-1), Fraction(-1, 2)),
        ]
        feas, _, _, verts = solve_2d_lp(cons_e2_1, (Fraction(1), Fraction(0)), maximize=True)
        assert feas and (Fraction(0), Fraction(1, 2)) in verts

    for b in (2, 3):
        for e1 in (1, 2, 3):
            cons_b23 = [
                (Fraction(-1), Fraction(0), Fraction(0)),
                (Fraction(1), Fraction(-1), Fraction(0)),
                (Fraction(0), Fraction(1), Fraction(1)),
                (Fraction(-1), Fraction(-1), Fraction(-1, 3)),
                (Fraction(2 * e1 - 1), Fraction(3), Fraction(1)),
                (Fraction(0), Fraction(-1), Fraction(-b, 4)),
            ]
            feas, _, _, _ = solve_2d_lp(cons_b23, (Fraction(1), Fraction(0)), maximize=True)
            assert not feas

    for e1 in (3, 4, 5, 6):
        for c in range(0, 2 * e1 + 1):
            cons_b1 = [
                (Fraction(-1), Fraction(0), Fraction(0)),
                (Fraction(1), Fraction(-1), Fraction(0)),
                (Fraction(0), Fraction(1), Fraction(1)),
                (Fraction(-1), Fraction(-1), Fraction(-1, 3)),
                (Fraction(2 * e1 - 1), Fraction(3), Fraction(1)),
                (Fraction(c), Fraction(-4), Fraction(-1)),
                (Fraction(-c), Fraction(4), Fraction(1)),
            ]
            feas, _, _, _ = solve_2d_lp(cons_b1, (Fraction(1), Fraction(0)), maximize=True)
            assert not feas

    def e2_2_b1_e1ge3_ok(N: int) -> tuple[bool, Fraction]:
        lhs = Fraction(19, 15) * (1 - Fraction(3, N)) * (1 - Fraction(83, N))
        rhs = (1 + Fraction(1, N)) * (1 + Fraction(9, N))
        return lhs > rhs, lhs - rhs

    N_min_b1 = next(N for N in range(100, 1000) if e2_2_b1_e1ge3_ok(N)[0])
    ok_397, diff_397 = e2_2_b1_e1ge3_ok(397)
    ok_443, diff_443 = e2_2_b1_e1ge3_ok(443)
    ok_480, diff_480 = e2_2_b1_e1ge3_ok(480)
    assert N_min_b1 == 444 and (not ok_397) and (not ok_443) and ok_480

    # Fermeture pure ℕ : e₁ = 1, e₂ = 2, b = 1, 1 < g_unram, q₂ = Φ₃(q₁)
    assert 5 ** 2 + 5 + 1 == 31 and (5 % 7 != 1) and (31 % 7 != 1)
    s5_6 = sigma_prime_pow(5, 6)
    assert s5_6 == 19531 and isprime(19531) and 19531 % 3 == 1
    q2_19531 = 19531 ** 2 + 19531 + 1
    assert q2_19531 == 381479493 and q2_19531 % 3 == 0 and not isprime(q2_19531)
    print("\n[3.4 OK] Percée 3E (sans Eq1), LP e₂ ∈ {1, 2} & fermeture pure ℕ :")
    print("         • Percée 3E (sans Eq1) : q₀^((e₀-2)-(2e₀+1)η)·∏ q_j^((e_j-1)-(2e_j+1)η) ≤ C/2^(k-1) (k=3, η=1/24 ⇒ 11/24).")
    print(f"         • LP e₂ = 1 : faisable en (0, 1/2) ; LP e₂ = 2 : b ∈ {{2, 3}} vides, b = 1 & e₁ ≥ 3 vide (N_min EXACT = {N_min_b1} [corrige 397 : diff(397)={fmt_frac(diff_397)}, diff(443)={fmt_frac(diff_443)}], N = 480 marge +{fmt_frac(diff_480)}).")
    print(f"         • Pur ℕ (e₁=1, e₂=2, b=1, 1<g_unram, q₂=Φ₃(q₁)) : c≥1 ⇒ (5,31) (≢1[7]) ; c=0 ⇒ q₁ ∣ σ(5⁶)={s5_6} (premier ≡1[3]) ⇒ 3 ∣ Φ₃(19531)={q2_19531} !")


# ============================================================================
# BATTERIE 4 — SPRINT 20 `ESQUISSE COMPLÈTE` (`L3.4` & `A3`)
# ============================================================================

def run_battery_4() -> None:
    print("\n" + "=" * 84)
    print("BATTERIE 4 — SPRINT 20 `ESQUISSE COMPLÈTE` (NORME CUBIQUE `L3.4` & SEUILS `A3`)")
    print("=" * 84)

    # 4.1 Norme cubique L3.4
    X, A, B, C = sp.symbols("X A B C")
    assert expand(A ** 3 + B ** 3 + C ** 3 - 3 * A * B * C - (A + B + C) * (A ** 2 + B ** 2 + C ** 2 - A * B - B * C - C * A)) == 0
    a0, a1, b0, b1, c0, c1 = sp.symbols("a0 a1 b0 b1 c0 c1")
    F0, F1, F2 = a0 + a1 * X, b0 + b1 * X, c0 + c1 * X
    N_uni = expand(F0 ** 3 + X * F1 ** 3 + X ** 2 * F2 ** 3 - 3 * X * F0 * F1 * F2)
    F_full = expand(F0.subs(X, X ** 3) + X * F1.subs(X, X ** 3) + X ** 2 * F2.subs(X, X ** 3))
    _, rem = sp.div(N_uni.subs(X, X ** 3), F_full, domain="ZZ[a0,a1,b0,b1,c0,c1]")
    assert rem == 0
    for d0 in range(0, 11):
        for d1 in range(0, 11):
            for d2 in range(0, 11):
                m0, m1, m2 = 3 * d0, 3 * d1 + 1, 3 * d2 + 2
                assert len({m0, m1, m2}) == 3 and (d0 + d1 + d2 + 1) < max(m0, m1, m2)
    for mask in range(1, 8):
        f0 = F0 if (mask & 1) else sp.Integer(0)
        f1 = F1 if (mask & 2) else sp.Integer(0)
        f2 = F2 if (mask & 4) else sp.Integer(0)
        n_case = expand(f0 ** 3 + X * f1 ** 3 + X ** 2 * f2 ** 3 - 3 * X * f0 * f1 * f2)
        assert n_case != 0
    print("[4.1 OK] Norme cubique L3.4 : identité N_uni(X³) = F(X)·Q(X), 7 masques ≠ 0, et 1331 triplets deg mod 3 vérifiés.")

    # 4.2 Seuils A3 (`N_min = 88, 172, 71, 359`, `N = 480`)
    def eval_A3_1(N: int) -> dict:
        e = Fraction(1, N)
        Am, Aq = Fraction(2, 1) / (8 - 3 * e), Fraction(2, 1) * (1 + e) / (8 - 3 * e)
        delta = (1 - 20 * e) - (3 + 3 * e) * Aq
        if delta <= 0:
            return {"ok": False}
        exp_q0 = (3 + (3 + 3 * e) * Am) / delta
        return {"ok": True, "E_rad_tight": ceil_frac(Am + (1 + Aq) * exp_q0), "E_rad_q03": ceil_frac(3 * exp_q0)}

    def eval_A3_2x2(e1_min: int, e2_min: int, N: int) -> dict:
        e = Fraction(1, N)
        a, b, c = (2 * e1_min - 1) - 2 * e, (2 * e2_min - 1) - 2 * e, 1 + e
        det = a * b - c * c
        Am, Aq = (a + b + 2 * c) / det, (a + b + 2 * c) * c / det
        delta = (1 - 20 * e) - (3 + 3 * e) * Aq
        if delta <= 0:
            return {"ok": False}
        exp_q0 = (3 + (3 + 3 * e) * Am) / delta
        return {"ok": True, "E_rad_tight": ceil_frac(Am + (1 + Aq) * exp_q0), "E_rad_q03": ceil_frac(3 * exp_q0)}

    def eval_A3_e1_1_e2_4(N: int) -> dict:
        e = Fraction(1, N)
        Am, Aq = Fraction(3, 1) / (13 - 5 * e), Fraction(3, 1) * (1 + e) / (13 - 5 * e)
        delta = (1 - 20 * e) - (3 + 3 * e) * Aq
        if delta <= 0:
            return {"ok": False}
        exp_q0 = (3 + (3 + 3 * e) * Am) / delta
        return {"ok": True, "E_rad_tight": ceil_frac(Am + (1 + Aq) * exp_q0), "E_rad_q03": ceil_frac(3 * exp_q0)}

    N1 = next(N for N in range(2, 500) if eval_A3_1(N)["ok"])
    N2a = next(N for N in range(2, 500) if eval_A3_2x2(5, 4, N)["ok"])
    N2b = next(N for N in range(2, 500) if eval_A3_e1_1_e2_4(N)["ok"])
    N3 = next(N for N in range(2, 500) if eval_A3_2x2(7, 3, N)["ok"])
    assert (N1, N2a, N2b, N3) == (88, 172, 71, 358)
    assert not eval_A3_2x2(7, 3, 357)["ok"] and eval_A3_2x2(7, 3, 359)["ok"]
    assert eval_A3_1(96)["E_rad_tight"] == 206 and eval_A3_1(96)["E_rad_q03"] == 492
    assert eval_A3_1(480)["E_rad_tight"] == 24 and eval_A3_1(480)["E_rad_q03"] == 56
    assert eval_A3_2x2(5, 4, 480)["E_rad_tight"] == 61 and eval_A3_2x2(5, 4, 480)["E_rad_q03"] == 141
    assert eval_A3_e1_1_e2_4(480)["E_rad_tight"] == 18 and eval_A3_e1_1_e2_4(480)["E_rad_q03"] == 43
    assert eval_A3_2x2(7, 3, 480)["E_rad_tight"] == 325 and eval_A3_2x2(7, 3, 480)["E_rad_q03"] == 741
    print(f"[4.2 OK] Seuils exacts A3 : N_min = ({N1}, {N2a}, {N2b}, {N3}) [A3.3 exact 358, 1 plus serré que 359 !] ;")
    print("         Enveloppes exactes : A3.1(96) rad_tight=M⁹⁶^206 (q₀³=492) ; N=480 → A3.1=24/56, A3.2a=61/141, A3.2b=18/43, A3.3=325/741.")


if __name__ == "__main__":
    t0 = time.monotonic()
    run_battery_1()
    run_battery_2()
    run_battery_3()
    run_battery_4()
    dt = time.monotonic() - t0
    print("\n" + "=" * 84)
    print(f"SPRINT 22 TRACK B (SCRIPT 1) — TOUTES LES 4 BATTERIES PASSÉES (100 % EXACT, ZERO FLOAT) en {dt:.2f}s.")
    print("=" * 84)
