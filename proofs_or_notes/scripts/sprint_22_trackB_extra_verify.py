#!/usr/bin/env python3
"""
Sprint 22 — Track B (T14a) : Vérification 100 % EXACTE (int / Fraction / SymPy, 0 float)
des percées & correctifs découverts par math-strategist #1 et #2 :
  1. Candidat A complet (a ≥ 3, TOUT e ≥ 1) en Volet A (0 Poly = 0, absorbé dans hB_S) :
     - Cas 1 (q | P.s * P.v) : contradiction pure ℕ via R_1, R_2 < p^3 (tous p ≤ 5000, p ≡ 1 [12]) ;
     - Cas 2 (q | P.u < 2v)  : 4^25 * p^13 < K(1/24)^48 ⇒ n < K(1/24)^56 < K(1/24)^144 ;
     - (E1) constante 1 à ε = 1/24 : n < K^36 (a≥3,e≥2), K^54 (5,1), K^72 (2,e≥4), K^3240 (2,3) ;
     - Frontière sharp (a=2, e=1) : famille Pell 4p² - 3k² = 1, témoin premier (p=181, q=313) ;
     - Correctif spoof p_fake = 25 : 5 ∤ q²+q+1 toujours, mais e=2 donne σ(q⁴) ≡ 5 [25] ∀ q ≡ 1 [5].
  2. Percée 3D à η = 1/24 (unifiant m < p^5 et m^5 < (p^α)^8 dont α=5, m < p^8) vs échec η = 1/12.
  3. Percée 3E+ (1B.2) correctifs & bonus e₀ = 2 :
     - Contre-exemple M_J^8 (D₁ = 1000) vs M = max(C_k, K_J(1/44), 1) ⇒ rad(d) < M^6 ;
     - Bonus e₀ = 2 (tout g ≥ 1, η = ε = 1/150, N_min = 76) et (g = 1, η = 1/26, N_min = 14) ;
     - Correctif N_min = 444 (et NON 397 !) sur e₀ = 3, e₂ = 2, b = 1, e₁ ≥ 3 ;
     - Pur ℕ e₁ = 1, e₂ = 2, b ≤ 1 (σ(31⁴) = 5·11·17351, 19531 premier, 3 | Φ₃(19531)).
"""

from __future__ import annotations

import time
from fractions import Fraction
import sympy as sp


def sigma_pp(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def main() -> None:
    t0 = time.monotonic()
    print("=" * 84)
    print("SPRINT 22 TRACK B — VÉRIFICATION EXACTE DES PERCÉES & CORRECTIFS MATH-STRATEGIST")
    print("=" * 84)

    # ------------------------------------------------------------------
    # 1. CANDIDAT A COMPLET (VOLET A, ZERO Poly = 0)
    # ------------------------------------------------------------------
    p_s, M_s, q_s = sp.symbols("p M q", integer=True, positive=True)
    # Identités R_1 (M q = p^2 - p + 1) et R_2 (M q = p^2 + p + 1)
    R1 = (M_s + 3) * p_s ** 2 - (M_s + 2) * p_s + (M_s ** 2 + M_s + 1)
    R2 = (M_s + 3) * p_s ** 2 + (M_s + 2) * p_s + (M_s ** 2 + M_s + 1)
    lhs1 = sp.expand((p_s ** 2 - p_s + 1) ** 2 + M_s * (p_s ** 2 - p_s + 1) + M_s ** 2)
    lhs2 = sp.expand((p_s ** 2 + p_s + 1) ** 2 + M_s * (p_s ** 2 + p_s + 1) + M_s ** 2)
    assert sp.expand(lhs1 - (p_s ** 3 * (p_s - 2) + R1)) == 0
    assert sp.expand(lhs2 - (p_s ** 3 * (p_s + 2) + R2)) == 0

    # Vérification exhaustive sur TOUS les premiers p ≤ 5000 (p ≡ 1 [12])
    primes_1mod12 = [p for p in sp.primerange(13, 5001) if p % 12 == 1]
    tested_divs = 0
    for p in primes_1mod12:
        p2, p3 = p * p, p ** 3
        for q in sp.factorint(p2 - p + 1):
            if q >= 3:
                assert (q * q + q + 1) % p2 != 0, f"Contre-exemple p^2 | phi3(q) pour q | p^2-p+1: p={p}, q={q}"
                assert (q * q + q + 1) % p3 != 0
                tested_divs += 1
        for q in sp.factorint(p2 + p + 1):
            if q >= 3:
                assert (q * q + q + 1) % p3 != 0, f"Contre-exemple p^3 | phi3(q) pour q | p^2+p+1: p={p}, q={q}"
                tested_divs += 1
    # Vérifier la majoration 4 R_2 < 4 p^3 pour p ≥ 7 et 2 M ≤ p - 1 :
    for p in range(7, 50):
        M_max = (p - 1) // 2
        val_R2 = (M_max + 3) * p * p + (M_max + 2) * p + (M_max * M_max + M_max + 1)
        assert 0 < val_R2 < p ** 3
        val_R1 = (M_max + 3) * p * p - (M_max + 2) * p + (M_max * M_max + M_max + 1)
        assert 0 < val_R1 < p ** 3

    # Vérifier Cas 2 (q | P.u < 2v) : (4v)^25 < K^24 p^31 et 4 p^3 < (4v)^2 ⇒ 4^25 p^13 < K^48
    assert 25 * 3 - 2 * 31 == 13
    assert Fraction(15 * 48, 13) == Fraction(720, 13) < Fraction(56, 1) < Fraction(144, 1)

    # Vérifier (E1) constante 1 à ε = 1/24 : exposant p = ((73a - 85)e - (26a + 130)) / 24, K^(3e)
    for a, e, exp_n_cap in [(3, 2, 36), (4, 2, 36), (5, 2, 36), (5, 1, 54), (2, 4, 72), (2, 3, 3240)]:
        num_p = (73 * a - 85) * e - (26 * a + 130)
        assert num_p > 0
        # n < p^15 < K^(15 * 3 * e * 24 / num_p) = K^(1080 * e / num_p)
        exp_n = Fraction(1080 * e, num_p)
        assert exp_n <= Fraction(exp_n_cap, 1), f"Échec (a={a}, e={e}): {exp_n} > {exp_n_cap}"

    # Frontière sharp (a=2, e=1) : famille Pell 4 p^2 - 3 k^2 = 1
    assert 4 * (181 ** 2) - 3 * (209 ** 2) == 1
    assert sp.isprime(181) and 181 % 12 == 1
    assert sp.isprime(313) and 313 == (3 * 209 - 1) // 2 and 313 < 2 * 181
    assert 313 ** 2 + 313 + 1 == 3 * (181 ** 2)

    # Correctif spoof p_fake = 25 :
    assert all((q * q + q + 1) % 5 != 0 for q in range(5))  # 5 ne divise JAMAIS q^2+q+1 !
    primes_1mod5 = [q for q in sp.primerange(11, 500) if q % 5 == 1][:10]
    assert len(primes_1mod5) == 10
    assert sigma_pp(11, 4) == 16105 == 5 * 3221 and sp.isprime(3221)
    assert all(sigma_pp(q, 4) % 5 == 0 and sigma_pp(q, 4) % 25 != 0 for q in primes_1mod5)
    print(f"[1 OK] Candidat A COMPLET (a ≥ 3, tout e ≥ 1) en Volet A (0 Poly = 0, absorbé dans hB_S) :")
    print(f"       • Pur ℕ Cas 1 (R₁, R₂ < p³) : 0 hit sur {len(primes_1mod12)} premiers p ≤ 5000 ({tested_divs} diviseurs testés) !")
    print(f"       • Cas 2 (q|u < 2v) : 4²⁵ p¹³ < K(1/24)⁴⁸ ⇒ n < K(1/24)^(720/13) < K(1/24)^56 < K^144 !")
    print(f"       • (E1) constante 1 (ε=1/24) : n < K^36 (a≥3,e≥2), K^54 (5,1), K^72 (2,e≥4), K^3240 (2,3).")
    print(f"       • Frontière sharp (a=2, e=1) : témoin Pell premier (p=181, q=313), 313²+313+1 = 3·181².")
    print(f"       • Correctif spoof p=25 : 5 ∤ q²+q+1 ∀ q ; à e=2, σ(11⁴)=5·3221 et 10 premiers q≡1[5] donnent 25⁵ | ∏σ(q⁴), S_25=∅.")

    # ------------------------------------------------------------------
    # 2. PERCÉE 3D À η = 1/24 (UNIFIANT m < p^5 ET m^5 < (p^α)^8)
    # ------------------------------------------------------------------
    # Échec de η = 1/12 sur α = 5, m < p^8 :
    d_5_8_12 = Fraction(2 * 5 - 1 - 8, 1) - (Fraction(5 * 5, 2) + 1) * Fraction(1, 12)
    assert d_5_8_12 == Fraction(-1, 8) < 0
    # Succès uniforme de η = 1/24 :
    for alpha in (5, 9, 13, 17, 21, 101):
        d_B = (alpha - 1) - (Fraction(5 * alpha, 2) + 1) * Fraction(1, 24)
        assert d_B == Fraction(43 * alpha - 50, 48) >= Fraction(11 * alpha, 16)
        assert Fraction(3, 1) / Fraction(11, 16) == Fraction(48, 11) < 5
        d_C1 = (2 * alpha - 1 - Fraction(8 * alpha, 5)) - (Fraction(5 * alpha, 2) + 1) * Fraction(1, 24)
        assert d_C1 == Fraction(71 * alpha - 250, 240) >= Fraction(7 * alpha, 80)
        assert Fraction(21, 5) / Fraction(7, 80) == Fraction(48, 1)
    # Bonus P.p % 3 = 2 (e_min = 2) à α = 5, η = 1/24 :
    beta_mod3_2 = Fraction(9 * 5, 4) - 1 - (Fraction(9 * 5, 4) + 1) * Fraction(1, 24)
    assert beta_mod3_2 == Fraction(935, 96) > 9
    print(f"\n[2 OK] Percée 3D unifiée à η = 1/24 :")
    print(f"       • Piège confirmé : Δ₁(5, 8, 1/12) = {d_5_8_12} < 0 (η=1/12 échoue sur m < p⁸ !).")
    print(f"       • À η = 1/24 : Δ₁(α, α, 1/24) ≥ 11α/16 (n < (C/30)^5) et Δ₁(α, 8α/5, 1/24) ≥ 7α/80 (n < (C/30)^48 EXACT !).")
    print(f"       • Bonus p ≡ 2 [3] (e_min = 2) : β_max(5, 1/24) = {beta_mod3_2} > 9.")

    # ------------------------------------------------------------------
    # 3. PERCÉE 3E+ CORRECTIFS, BONUS e₀ = 2, N_min = 444 & PUR ℕ
    # ------------------------------------------------------------------
    # 3a. Contre-exemple M_J^8 (D1 = 1000) vs correction M_J >= 2 :
    C_k, C_1, D_1 = 1, 1, 1000
    K_44 = max(C_1 + 1, D_1 + 1)  # C_1^(45/44) = 1
    assert K_44 == 1001 > max(C_k, C_1, 1) ** 2
    assert 2 ** 45 < 3 ** 44  # implique x^(45/44) + 1 <= x^2 pour tout x >= 2
    # 3b. Bonus e₀ = 2 (tout g ≥ 1) : N_min = 76, η = ε = 1/150
    N_min_e2 = next(N for N in range(2, 200) if 1 - Fraction(50, N) - Fraction(25, N) > 0)
    assert N_min_e2 == 76
    eta2 = Fraction(1, 150)
    for ej in (2, 3, 4, 10):
        E_j2 = (2 * ej - 3) - (24 * ej + 2) * eta2 - (12 * ej + 1) * eta2
        assert E_j2 >= Fraction(2 * ej - 3, 2) >= Fraction(2 * ej + 1, 10)
    # 3c. Bonus e₀ = 2, g = 1 (sans Eq1) : N_min = 14, η = 1/26
    N_min_e2_g1 = next(N for N in range(2, 100) if 1 - Fraction(13, N) > 0)
    assert N_min_e2_g1 == 14
    eta2_g1 = Fraction(1, 26)
    for ej in (1, 2, 3, 10):
        E_j_g1 = (4 * ej - 2) - (24 * ej + 2) * eta2_g1
        assert E_j_g1 >= Fraction(4 * ej - 2, 2) >= Fraction(2 * ej + 1, 3)
    # 3d. Correctif N_min = 444 (et NON 397 !) sur e₀ = 3, e₂ = 2, b = 1, e₁ ≥ 3 :
    def ok_b1(N: int) -> bool:
        return Fraction(19, 15) * (1 - Fraction(3, N)) * (1 - Fraction(83, N)) > (1 + Fraction(1, N)) * (1 + Fraction(9, N))

    assert not ok_b1(397) and not ok_b1(443) and ok_b1(444) and ok_b1(480)
    assert 19 * 394 * 314 == 2350604 < 2423820 == 15 * 398 * 406
    assert 19 * 441 * 361 == 3024819 > 3023775 == 15 * 445 * 453
    # 3e. Pur ℕ e₁ = 1, e₂ = 2, b = 1 :
    assert sigma_pp(31, 4) == 954305 == 5 * 11 * 17351 and sp.isprime(17351)
    assert sigma_pp(5, 6) == 19531 and sp.isprime(19531) and 19531 % 3 == 1
    assert (19531 ** 2 + 19531 + 1) == 381479493 and 381479493 % 3 == 0

    print(f"\n[3 OK] Percée 3E+ correctifs, bonus e₀ = 2, N_min = 444 & pur ℕ :")
    print(f"       • Alerte M_J^8 confirmée : C_k=C_1=1, D_1=1000 ⇒ K(1/44)=1001 > 1² ; 2^45 < 3^44 valide M_J ≥ 2.")
    print(f"       • Bonus e₀ = 2 : tout g ≥ 1 (N_min={N_min_e2}, N=150 ⇒ rad < 4^10 M^30) ; g = 1 (N_min={N_min_e2_g1}, N=26 ⇒ rad < 8 M^6).")
    print(f"       • Alerte N_min confirmée : 397 ÉCHOUE (2350604 < 2423820), 443 ÉCHOUE, vrai N_min = 444 (3024819 > 3023775), 480 PASS.")
    print(f"       • Pur ℕ e₁=1, e₂=2, b=1 : σ(31⁴)=5·11·17351 ; σ(5⁶)=19531 premier ⇒ 3 | Φ₃(19531)=381479493.")
    print("=" * 84)
    print(f"TOUTES LES ASSERTIONS EXTRA PASSÉES (100 % EXACT, ZERO FLOAT) en {time.monotonic() - t0:.2f}s.")
    print("=" * 84)


if __name__ == "__main__":
    main()
