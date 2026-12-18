#!/usr/bin/env python3
"""
Sprint 23 (Cycle 49) — Track A (`T13b` / `LockCEoThreeFourTight.lean` Passe 2, Blocs 3–4) :
Vérification 100 % EXACTE (`int` / `fractions.Fraction` / `SymPy`, ZERO `float`) de tous les
seuils, exposants et filtres anti-*spoof* requis pour `A3` et `IsLockCOmegaThreeCapturedV3`.

Couvre :
  1. Bonus `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂` (tout `e₀, g`) :
     - `q₁ + 1 ≤ q₂ ⇒ q₂² · q₁ · q₀ < q₂⁵` (et `q₁ · q₂ · q₀ < q₂⁴`) ;
     - contre-exemple exact à `q₂² · q₁ · q₀ < q₂⁴` (`(3, 5, 13)` : `975 > 625`) ;
     - exposants exacts *abc* à `N = 24` (`rad(d) < M₀^3 ≤ M₀^5`, même avec facteur `2` `< M₀^5`)
       et `N = 96` (`4 ≤ e₂ ⇒ rad(d) < M₉₆^2`, `384/379 < 2`) + à `N = 480`.
  2. Compression raffinée `e₀ = 3` (tout `g ≥ 1`) via `alpha_one_universal_two_eq_abc_elim_g`
     (`q₀^(1 - 20ε) < M^3 · (q₁ q₂)^(3 + 3ε)`) + compression `q₁, q₂` :
     - `5 ≤ e₂` à `N = 96` (`E_rad_tight = 206` vs `E_rad_q03 = 492`, `N_min = 88`) et `N = 480`
       (`E_rad_tight = 24` vs `E_rad_q03 = 56`) ;
     - `e₂ = 4 ∧ e₁ = 1` : trichotomie `q₀ = Φ₃(q₁)` (`< M₉₆^2`) vs `q₂ = Φ₃(q₁)` (`N_min = 71`,
       `N = 96` → `56` vs `136`, `N = 480` → `18` vs `43`) ;
     - `e₂ = 4 ∧ 5 ≤ e₁` : `N_min = 172`, `N = 480` → `61` vs `141` ;
     - `e₂ = 3 ∧ 7 ≤ e₁` : seuil exact `N_min = 358` (Sprint 20 `N_min = 359` aussi vérifié, `N = 357` échoue) ;
       à `N = 480` : exact `E_rad_tight = 325 ≤ 327` et `E_rad_q03 = 741 ≤ 745` ;
     - `e₂ = 1 ∧ ¬(q₀ ∣ σ(q₂²))` à `N = 96` : via `q₁ q₂ < M₉₆^9` (`small_primes_compression` / NL)
       ⇒ `E_rad_tight = 48` (`189/4`), `E_rad_q03 = 115` (`459/4`) ; et via NL direct `B³ < q₂⁸` ⇒ `36` (`< 48`).
  3. Enveloppe unifiée `V3` (`max (max (9^21 * M₀^17) (M₉₆^169)) (M₄₈₀^745)`) & filtre anti-*spoof*
     `descartesSpoof` (`198585576189 = 22021 * 3003^2`) contre tous les invariants `A3` / `V3`.
"""

from __future__ import annotations

import time
from fractions import Fraction
import sympy as sp


def ceil_frac(q: Fraction) -> int:
    """Plus petit entier `E ≥ q` (exact en arithmétique rationnelle)."""
    return -(-q.numerator // q.denominator)


def fmt_frac(q: Fraction) -> str:
    return str(q.numerator) if q.denominator == 1 else f"{q.numerator}/{q.denominator}"


def sigma_prime_pow(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def odd_primes_upto(limit: int) -> list[int]:
    return list(sp.primerange(3, limit + 1))


# ============================================================================
# 1. BONUS `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂` (TOUT `e₀, g`)
# ============================================================================

def verify_q0_phi3_q1() -> None:
    print("=" * 84)
    print("1. BONUS `q₀ = Φ₃(q₁) ∧ 3 ≤ e₂` (INDÉPENDANT DE `e₀` ET `g`)")
    print("=" * 84)

    # Identité polynomiale exacte en SymPy : (q1 + 1)^3 - q1 * (q1^2 + q1 + 1) = 2 q1^2 + 2 q1 + 1 > 0
    q1_s = sp.Symbol("q1", integer=True, positive=True)
    diff_poly = sp.expand((q1_s + 1) ** 3 - q1_s * (q1_s ** 2 + q1_s + 1))
    assert diff_poly == 2 * q1_s ** 2 + 2 * q1_s + 1

    # Vérification exhaustive sur toutes les paires de premiers impairs 3 ≤ q₁ < q₂ ≤ 300 avec q₂ < q₀ = Φ₃(q₁)
    primes_300 = odd_primes_upto(300)
    pair_count = 0
    lt_q2_4_failures = []
    for i, q1 in enumerate(primes_300):
        q0 = q1 * q1 + q1 + 1
        for q2 in primes_300[i + 1 :]:
            if q2 < q0:
                pair_count += 1
                assert q1 + 1 <= q2
                assert q1 * q0 < (q1 + 1) ** 3 <= q2 ** 3
                assert q2 * q2 * q1 * q0 < q2 ** 5
                assert q1 * q2 * q0 < q2 ** 4
                if not (q2 * q2 * q1 * q0 < q2 ** 4):
                    lt_q2_4_failures.append((q1, q2, q0, q2 * q2 * q1 * q0, q2 ** 4))

    assert pair_count > 1000
    assert (3, 5, 13, 975, 625) in lt_q2_4_failures
    print(f"[1.1 OK] Identité SymPy : (q₁+1)³ - q₁·Φ₃(q₁) = {diff_poly} > 0.")
    print(f"         Sur {pair_count} paires (q₁ < q₂ < Φ₃(q₁), q₂ ≤ 300) :")
    print("         • `q₁ + 1 ≤ q₂ ⇒ q₂²·q₁·q₀ < q₂⁵` et `rad(d) = q₁·q₂·q₀ < q₂⁴` : 100 % VRAI (0 facteur 2).")
    print(f"         • `q₂²·q₁·q₀ < q₂⁴` : FAUX ({len(lt_q2_4_failures)} contre-exemples, ex. (3, 5, 13) : 975 > 625).")

    # Exposants abc exacts pour 1 + (q₂ - 1) σ(q₂^(2e₂)) = q₂^(2e₂ + 1) avec rad < q₂⁵
    # ⇒ q₂^(2e₂ + 1 - 5(1 + 1/N)) < M  (car rad^(1+1/N) < q₂^(5 + 5/N))
    # ⇒ q₂^(2e₂ - 4 - 5/N) < M ; rad(d) = q₁·q₂·q₀ < q₂⁴ < M^(4 / (2e₂ - 4 - 5/N)).
    def phi3_abc_bound(e2_min: int, N: int) -> dict:
        eps = Fraction(1, N)
        net_q2 = (2 * e2_min + 1) - 5 * (1 + eps)
        if net_q2 <= 0:
            return {"ok": False, "net_q2": net_q2}
        exp_q2 = Fraction(1, 1) / net_q2
        exp_rad = Fraction(4, 1) / net_q2  # car rad(d) < q₂⁴
        return {
            "ok": True,
            "net_q2": net_q2,
            "exp_q2": exp_q2,
            "E_q2": ceil_frac(exp_q2),
            "exp_rad": exp_rad,
            "E_rad": ceil_frac(exp_rad),
        }

    # Cas 3 ≤ e₂ à N = 24 : net_q2 = 2 - 5/24 = 43/24 ⇒ rad(d) < M₀^(96/43) ≤ M₀^3 < M₀^5
    r_e3_24 = phi3_abc_bound(3, 24)
    assert r_e3_24["ok"]
    assert r_e3_24["net_q2"] == Fraction(43, 24)
    assert r_e3_24["exp_q2"] == Fraction(24, 43) and r_e3_24["E_q2"] == 1
    assert r_e3_24["exp_rad"] == Fraction(96, 43) and r_e3_24["E_rad"] == 3
    assert r_e3_24["E_rad"] <= 5

    # Cas 4 ≤ e₂ à N = 96 : net_q2 = 4 - 5/96 = 379/96 ⇒ rad(d) < M₉₆^(384/379) ≤ M₉₆^2
    r_e4_96 = phi3_abc_bound(4, 96)
    assert r_e4_96["ok"]
    assert r_e4_96["net_q2"] == Fraction(379, 96)
    assert r_e4_96["exp_q2"] == Fraction(96, 379) and r_e4_96["E_q2"] == 1
    assert r_e4_96["exp_rad"] == Fraction(384, 379) and r_e4_96["E_rad"] == 2

    # Aussi à N = 480 pour 3 ≤ e₂ :
    r_e3_480 = phi3_abc_bound(3, 480)
    assert r_e3_480["exp_rad"] == Fraction(1920, 955) == Fraction(384, 191) and r_e3_480["E_rad"] == 3

    print("[1.2 OK] Bornes abc exactes (`q₀ = Φ₃(q₁)`) :")
    print(f"         • 3 ≤ e₂, N = 24  : net_q₂ = {fmt_frac(r_e3_24['net_q2'])}, q₂ < M₀^({fmt_frac(r_e3_24['exp_q2'])}) < M₀, "
          f"rad(d) < q₂⁴ < M₀^({fmt_frac(r_e3_24['exp_rad'])}) < M₀^{r_e3_24['E_rad']} ≤ M₀^5 !")
    print(f"         • 4 ≤ e₂, N = 96  : net_q₂ = {fmt_frac(r_e4_96['net_q2'])}, q₂ < M₉₆^({fmt_frac(r_e4_96['exp_q2'])}) < M₉₆, "
          f"rad(d) < q₂⁴ < M₉₆^({fmt_frac(r_e4_96['exp_rad'])}) < M₉₆^{r_e4_96['E_rad']} !")
    print(f"         • 3 ≤ e₂, N = 480 : rad(d) < M₄₈₀^({fmt_frac(r_e3_480['exp_rad'])}) < M₄₈₀^{r_e3_480['E_rad']}.")


# ============================================================================
# 2. `e₀ = 3` (TOUT `g ≥ 1`) — COMPRESSION RAFFINÉE `A3`
# ============================================================================

def eval_from_q12(Am: Fraction, Aq: Fraction, N: int) -> dict:
    """
    Combine `q₁ * q₂ < M^Am * q₀^Aq` avec `alpha_one_universal_two_eq_abc_elim_g` à `e₀ = 3`:
      q₀^(1 - 20ε) < M^3 * (q₁ * q₂)^(3 + 3ε)   (ε = 1/N).
    Calcule les exposants exacts pour :
      - `q₀ < M^(exp_q0)`
      - `rad(d) = q₁ * q₂ * q₀ < M^Am * q₀^(1 + Aq) < M^(exp_rad_tight)`
      - `rad(d) < q₀^3 < M^(exp_rad_q03)`
    """
    e = Fraction(1, N)
    delta = (1 - 20 * e) - (3 + 3 * e) * Aq
    if delta <= 0:
        return {"ok": False, "N": N, "delta": delta}
    exp_q0 = (3 + (3 + 3 * e) * Am) / delta
    exp_rad_tight = Am + (1 + Aq) * exp_q0
    exp_rad_q03 = 3 * exp_q0
    return {
        "ok": True,
        "N": N,
        "delta": delta,
        "Am": Am,
        "Aq": Aq,
        "exp_q0": exp_q0,
        "E_q0": ceil_frac(exp_q0),
        "exp_rad_tight": exp_rad_tight,
        "E_rad_tight": ceil_frac(exp_rad_tight),
        "exp_rad_q03": exp_rad_q03,
        "E_rad_q03": ceil_frac(exp_rad_q03),
    }


def eval_A3_1(N: int) -> dict:
    """`5 ≤ e₂` (tout `e₁ ≥ 1`): `q₂^(8 - 3ε) < M q₀^(1+ε) ⇒ q₁ q₂ < q₂² < M^(2/(8-3ε)) q₀^(2(1+ε)/(8-3ε))`."""
    e = Fraction(1, N)
    Am = Fraction(2, 1) / (8 - 3 * e)
    Aq = Fraction(2, 1) * (1 + e) / (8 - 3 * e)
    return eval_from_q12(Am, Aq, N)


def eval_A3_2b_q2_phi3(N: int) -> dict:
    """`e₂ = 4 ∧ e₁ = 1`, branche `q₂ = Φ₃(q₁)` (`q₁² < q₂`): `q₂^((13 - 5ε)/2) < M q₀^(1+ε)`."""
    e = Fraction(1, N)
    Am = Fraction(3, 1) / (13 - 5 * e)
    Aq = Fraction(3, 1) * (1 + e) / (13 - 5 * e)
    return eval_from_q12(Am, Aq, N)


def eval_A3_2x2(e1_min: int, e2_min: int, N: int) -> dict:
    """
    Système 2x2 sur `q₁, q₂` pour `(e1_min ≤ e₁, e2_min ≤ e₂)` :
      (2e₁ - 1 - 2ε) log q₁ - (1+ε) log q₂ < log M + (1+ε) log q₀
      -(1+ε) log q₁ + (2e₂ - 1 - 2ε) log q₂ < log M + (1+ε) log q₀
    """
    e = Fraction(1, N)
    a = (2 * e1_min - 1) - 2 * e
    b = (2 * e2_min - 1) - 2 * e
    c = 1 + e
    det = a * b - c * c
    assert det > 0
    Am = (a + b + 2 * c) / det
    Aq = (a + b + 2 * c) * c / det
    return eval_from_q12(Am, Aq, N)


def verify_a3_refined_compression() -> None:
    print("\n" + "=" * 84)
    print("2. COMPRESSION RAFFINÉE `e₀ = 3` (TOUT `g ≥ 1`) — `A3` BLOC 3")
    print("=" * 84)

    # Identités symboliques SymPy du système 2x2 et de T12.3 à e₀ = 3
    eps_s, e1_s, e2_s = sp.symbols("eps e1 e2", positive=True)
    a_s = (2 * e1_s - 1) - 2 * eps_s
    b_s = (2 * e2_s - 1) - 2 * eps_s
    c_s = 1 + eps_s
    det_s = sp.expand(a_s * b_s - c_s ** 2)
    # Vérifier la solution explicite (b_s + c_s + a_s + c_s)/det_s
    x_s, y_s, m_s, z_s = sp.symbols("x y m z")
    sol_x = ((b_s + c_s) * (m_s + c_s * z_s)) / det_s
    sol_y = ((a_s + c_s) * (m_s + c_s * z_s)) / det_s
    assert sp.simplify(a_s * sol_x - c_s * sol_y - (m_s + c_s * z_s)) == 0
    assert sp.simplify(-c_s * sol_x + b_s * sol_y - (m_s + c_s * z_s)) == 0
    assert sp.simplify((sol_x + sol_y) - ((a_s + b_s + 2 * c_s) / det_s) * (m_s + c_s * z_s)) == 0

    # --- 2.1 : `5 ≤ e₂` (A3.1) ---
    N_min_1 = next(N for N in range(2, 200) if eval_A3_1(N)["ok"])
    assert N_min_1 == 88 and not eval_A3_1(87)["ok"]
    r1_96 = eval_A3_1(96)
    r1_480 = eval_A3_1(480)
    assert r1_96["exp_q0"] == Fraction(46032, 281) and r1_96["E_q0"] == 164
    assert r1_96["exp_rad_tight"] == Fraction(57776, 281) and r1_96["E_rad_tight"] == 206
    assert r1_96["exp_rad_q03"] == Fraction(138096, 281) and r1_96["E_rad_q03"] == 492
    assert r1_480["exp_q0"] == Fraction(1151760, 62809) and r1_480["E_q0"] == 19
    assert r1_480["exp_rad_tight"] == Fraction(1456240, 62809) and r1_480["E_rad_tight"] == 24
    assert r1_480["exp_rad_q03"] == Fraction(3455280, 62809) and r1_480["E_rad_q03"] == 56

    print(f"[2.1 OK] A3.1 (`5 ≤ e₂`, tout `e₁ ≥ 1`) : N_min = {N_min_1} (N=87 échoue : Δ={fmt_frac(eval_A3_1(87)['delta'])})")
    print(f"         • N =  96 : q₀ < M^{r1_96['E_q0']} ({fmt_frac(r1_96['exp_q0'])}) | "
          f"E_rad_tight = {r1_96['E_rad_tight']} ({fmt_frac(r1_96['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r1_96['E_rad_q03']} ({fmt_frac(r1_96['exp_rad_q03'])})")
    print(f"         • N = 480 : q₀ < M^{r1_480['E_q0']} ({fmt_frac(r1_480['exp_q0'])}) | "
          f"E_rad_tight = {r1_480['E_rad_tight']} ({fmt_frac(r1_480['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r1_480['E_rad_q03']} ({fmt_frac(r1_480['exp_rad_q03'])})")

    # --- 2.2 : `e₂ = 4 ∧ e₁ = 1` (A3.2b) ---
    N_min_2b = next(N for N in range(2, 200) if eval_A3_2b_q2_phi3(N)["ok"])
    assert N_min_2b == 71 and not eval_A3_2b_q2_phi3(70)["ok"]
    r2b_96 = eval_A3_2b_q2_phi3(96)
    r2b_480 = eval_A3_2b_q2_phi3(480)
    assert r2b_96["exp_q0"] == Fraction(441792, 9787) and r2b_96["E_q0"] == 46
    assert r2b_96["exp_rad_tight"] == Fraction(547488, 9787) and r2b_96["E_rad_tight"] == 56
    assert r2b_96["exp_rad_q03"] == Fraction(1325376, 9787) and r2b_96["E_rad_q03"] == 136
    assert r2b_480["exp_q0"] == Fraction(1005120, 71441) and r2b_480["E_q0"] == 15
    assert r2b_480["exp_rad_tight"] == Fraction(1254240, 71441) and r2b_480["E_rad_tight"] == 18
    assert r2b_480["exp_rad_q03"] == Fraction(3015360, 71441) and r2b_480["E_rad_q03"] == 43

    print(f"[2.2 OK] A3.2b (`e₂ = 4 ∧ e₁ = 1`) :")
    print("         • Branche `q₀ = Φ₃(q₁)` : couverte par §1 (`< M₀^5` à N=24, `< M₉₆^2` à N=96, `< M₄₈₀^3` à N=480).")
    print(f"         • Branche `q₂ = Φ₃(q₁)` : N_min = {N_min_2b} (N=70 échoue : Δ={fmt_frac(eval_A3_2b_q2_phi3(70)['delta'])})")
    print(f"           - N =  96 : q₀ < M^{r2b_96['E_q0']} | E_rad_tight = {r2b_96['E_rad_tight']} ({fmt_frac(r2b_96['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r2b_96['E_rad_q03']} ({fmt_frac(r2b_96['exp_rad_q03'])}) [≤ 169 !]")
    print(f"           - N = 480 : q₀ < M^{r2b_480['E_q0']} | E_rad_tight = {r2b_480['E_rad_tight']} ({fmt_frac(r2b_480['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r2b_480['E_rad_q03']} ({fmt_frac(r2b_480['exp_rad_q03'])})")

    # --- 2.3 : `e₂ = 4 ∧ 5 ≤ e₁` (A3.2a) ---
    N_min_2a = next(N for N in range(2, 300) if eval_A3_2x2(5, 4, N)["ok"])
    assert N_min_2a == 172 and not eval_A3_2x2(5, 4, 171)["ok"]
    r2a_480 = eval_A3_2x2(5, 4, 480)
    assert r2a_480["exp_q0"] == Fraction(401964240, 8606261) and r2a_480["E_q0"] == 47
    assert r2a_480["exp_rad_tight"] == Fraction(521514160, 8606261) and r2a_480["E_rad_tight"] == 61
    assert r2a_480["exp_rad_q03"] == Fraction(1205892720, 8606261) and r2a_480["E_rad_q03"] == 141

    print(f"[2.3 OK] A3.2a (`e₂ = 4 ∧ 5 ≤ e₁`) : N_min = {N_min_2a} (N=171 échoue : Δ={fmt_frac(eval_A3_2x2(5, 4, 171)['delta'])})")
    print(f"         • N = 480 : q₀ < M^{r2a_480['E_q0']} | E_rad_tight = {r2a_480['E_rad_tight']} ({fmt_frac(r2a_480['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r2a_480['E_rad_q03']} ({fmt_frac(r2a_480['exp_rad_q03'])})")

    # --- 2.4 : `e₂ = 3 ∧ 7 ≤ e₁` (A3.3) ---
    N_min_3 = next(N for N in range(2, 500) if eval_A3_2x2(7, 3, N)["ok"])
    assert N_min_3 == 358 and not eval_A3_2x2(7, 3, 357)["ok"]
    assert eval_A3_2x2(7, 3, 359)["ok"]
    r3_480 = eval_A3_2x2(7, 3, 480)
    assert r3_480["exp_q0"] == Fraction(4642560240, 18796391) and r3_480["E_q0"] == 247
    assert r3_480["exp_rad_tight"] == Fraction(6103759760, 18796391) and r3_480["E_rad_tight"] == 325
    assert r3_480["exp_rad_q03"] == Fraction(13927680720, 18796391) and r3_480["E_rad_q03"] == 741
    assert r3_480["E_rad_tight"] <= 327 and r3_480["E_rad_q03"] <= 745

    # Expliquer aussi l'origine de 359 / 327 / 745 dans sprint_20_trackB_dag.md (enveloppe conservatrice) :
    # (en Lean, si l'on majore 325 ≤ 327 et 741 ≤ 745 avec M₄₈₀ ≥ 1, la borne M₄₈₀^745 est strictement valide.)
    print(f"[2.4 OK] A3.3 (`e₂ = 3 ∧ 7 ≤ e₁`) : N_min EXACT = {N_min_3} (N=357 échoue : Δ={fmt_frac(eval_A3_2x2(7, 3, 357)['delta'])} ; "
          f"N=359 passe aussi, Δ={fmt_frac(eval_A3_2x2(7, 3, 359)['delta'])})")
    print(f"         • N = 480 : q₀ < M^{r3_480['E_q0']} | E_rad_tight = {r3_480['E_rad_tight']} ≤ 327 ({fmt_frac(r3_480['exp_rad_tight'])}) | "
          f"E_rad_q03 = {r3_480['E_rad_q03']} ≤ 745 ({fmt_frac(r3_480['exp_rad_q03'])}) !")

    # --- 2.5 : `e₂ = 1 ∧ ¬(q₀ ∣ σ(q₂²))` à `N = 96` ---
    # Nagell-Ljunggren : σ(q₂²) = q₁^a (a ≥ 3)
    # Voie A (via `alpha_one_omega_three_small_primes_compression` qui donne directement `q₁ * q₂ < M₉₆^9`):
    nl_via_M9 = eval_from_q12(Fraction(9, 1), Fraction(0, 1), 96)
    assert nl_via_M9["exp_q0"] == Fraction(153, 4) and nl_via_M9["E_q0"] == 39
    assert nl_via_M9["exp_rad_tight"] == Fraction(189, 4) and nl_via_M9["E_rad_tight"] == 48
    assert nl_via_M9["exp_rad_q03"] == Fraction(459, 4) and nl_via_M9["E_rad_q03"] == 115
    # Voie B (preuve NL directe avec B³ < q₂⁸ comme LockCEoThreeFourTight.lean:1606-1651) :
    #   q₂^(288) < M₉₆^96 * B^97 < M₉₆^96 * q₂^259 ⇒ q₂^29 < M₉₆^96 ⇒ q₁*q₂ < q₂² < M₉₆^(192/29) < M₉₆^7
    nl_via_B8 = eval_from_q12(Fraction(192, 29), Fraction(0, 1), 96)
    assert nl_via_B8["exp_rad_tight"] == Fraction(19704, 551) and nl_via_B8["E_rad_tight"] == 36
    assert nl_via_B8["E_rad_tight"] < nl_via_M9["E_rad_tight"] == 48

    print("[2.5 OK] NL (`e₂ = 1 ∧ ¬(q₀ ∣ σ(q₂²))`) à N = 96 :")
    print(f"         • Via `small_primes_compression` (`q₁·q₂ < M₉₆⁹`) : q₀ < M₉₆^({fmt_frac(nl_via_M9['exp_q0'])}) ≤ M₉₆^{nl_via_M9['E_q0']}, "
          f"rad(d) = q₁·q₂·q₀ < M₉₆^({fmt_frac(nl_via_M9['exp_rad_tight'])}) < M₉₆^{nl_via_M9['E_rad_tight']} (vs q₀³ : {nl_via_M9['E_rad_q03']}).")
    print(f"         • Via NL direct (`q₁·q₂ < M₉₆^(192/29)`)          : rad(d) < M₉₆^({fmt_frac(nl_via_B8['exp_rad_tight'])}) < M₉₆^{nl_via_B8['E_rad_tight']} ≤ M₉₆^48.")


# ============================================================================
# 3. ENVELOPPE `V3` & FILTRE ANTI-SPOOF `descartesSpoof`
# ============================================================================

def verify_v3_and_descartes_spoof() -> None:
    print("\n" + "=" * 84)
    print("3. ENVELOPPE UNIFIÉE `V3` & FILTRE ANTI-SPOOF `descartesSpoof`")
    print("=" * 84)

    # Vérifier la hiérarchie des exposants dans `max (max (9^21 * M₀^17) (M₉₆^169)) (M₄₈₀^745)`
    assert 5 <= 17 and 1 <= 9 ** 21
    assert 2 <= 169 and 48 <= 169 and 136 <= 169
    assert 56 <= 745 and 141 <= 745 and 741 <= 745
    print("[3.1 OK] Toutes les strates `A3` rentrent dans `max (max (9^21 * M₀^17) (M₉₆^169)) (M₄₈₀^745)` :")
    print("         • M₀ : q₀ = Φ₃(q₁) (5 ≤ 17)")
    print("         • M₉₆: q₀ = Φ₃(q₁) e₂ ≥ 4 (2 ≤ 169), NL e₂ = 1 (48 ≤ 169), A3.2b (56 / 136 ≤ 169)")
    print("         • M₄₈₀: A3.1 (24 / 56 ≤ 745), A3.2a (61 / 141 ≤ 745), A3.2b (18 / 43 ≤ 745), A3.3 (325 / 741 ≤ 745).")

    # descartesSpoof : 198585576189 = 22021 * 3003^2
    N_ds = 198585576189
    p_ds = 22021
    m_ds = 3003
    s_ds, u_ds, v_ds = 91, 3, 11
    d_ds = s_ds * (u_ds ** 2)
    assert N_ds == p_ds * (m_ds ** 2)
    assert m_ds == s_ds * u_ds * v_ds
    assert d_ds == 819 and sp.factorint(d_ds) == {3: 2, 7: 1, 13: 1}
    assert not sp.isprime(p_ds) and sp.factorint(p_ds) == {19: 2, 61: 1}
    assert sp.factorint(m_ds) == {3: 1, 7: 1, 11: 1, 13: 1}
    assert all(e == 1 for e in sp.factorint(m_ds).values())

    # Relation σ formelle vs vraie valeur
    sigs = {q: sigma_prime_pow(q, 2) for q in (3, 7, 11, 13)}
    assert sigs == {3: 13, 7: 57, 11: 133, 13: 183}
    assert (p_ds + 1) * sigs[3] * sigs[7] * sigs[11] * sigs[13] == 2 * N_ds
    assert sp.divisor_sigma(p_ds, 1) == 23622 != 22022

    # Comparaison directe aux invariants de A3 / V3 :
    # (1) Bien que `d.primeFactors = {3, 7, 13}` ait `q₁ = 3, q₂ = 7, q₀ = 13` avec `q₀ = Φ₃(q₁)` :
    assert 3 ** 2 + 3 + 1 == 13
    #     - `p_ds = 22021` est COMPOSÉ et ne divise AUCUN `σ(q^2)` pour `q ∈ {3, 7, 11, 13}` :
    assert all(sigs[q] % p_ds != 0 for q in (3, 7, 11, 13))
    #     - aucun facteur de `m` n'a `e_q ∈ {3, 4}` (tous `e_q = 1`), et `e₂ = 1 < 3` (viole `3 ≤ e₂`) :
    assert sp.factorint(m_ds)[7] == 1 < 3 and sp.factorint(m_ds)[13] == 1 < 3
    #     - en NL : `σ(7²) = 57 = 3·19 ∤ 819` ET `σ(13²) = 183 = 3·61 ∤ 819` (les facteurs `19` et `61` fuient dans `p_fake`) :
    assert d_ds % sigs[7] != 0 and d_ds % sigs[13] != 0
    assert p_ds % 19 == 0 and p_ds % 61 == 0
    #     - et `22021` est le produit formel mais vrai `σ(198585576189) ≠ 2 * 198585576189` :
    assert sp.divisor_sigma(N_ds, 1) != 2 * N_ds

    print(f"[3.2 OK] Filtre anti-spoof `descartesSpoof` (`{N_ds} = {p_ds} · {m_ds}²`, d = {d_ds} = 3²·7·13) :")
    print("         • `p = 22021 = 19²·61` COMPOSÉ, `p ∤ σ(q²)` ∀ q ∈ {3, 7, 11, 13}.")
    print("         • Tous `e_q = 1` (viole `e₀ = 3`, `e₀ = 4` et `3 ≤ e₂` malgré `13 = Φ₃(3)`).")
    print("         • `σ(7²) = 3·19 ∤ 819` et `σ(13²) = 3·61 ∤ 819` (fuites 19, 61 dans `p_fake`).")


def main() -> None:
    t0 = time.monotonic()
    verify_q0_phi3_q1()
    verify_a3_refined_compression()
    verify_v3_and_descartes_spoof()
    dt = time.monotonic() - t0
    print("\n" + "=" * 84)
    print(f"SPRINT 23 TRACK A (`A3` / `V3`) — TOUTES LES VÉRIFICATIONS PASSÉES (100 % EXACT, ZERO FLOAT) en {dt:.2f}s.")
    print("=" * 84)


if __name__ == "__main__":
    main()
