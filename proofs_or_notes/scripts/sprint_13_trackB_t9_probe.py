#!/usr/bin/env python3
"""
Sprint 13 — Track B — Sondes computationnelles et chasse aux contre-exemples pour T9
(`LockCOmegaGeThreeDeep.lean` : Verrou C strate `3 <= omega(d)`, pont Nielsen, strate `omega(d) = 3`).

Arithmétique 100 % exacte (`int`, `fractions.Fraction`, `sympy`), zéro `float`.
Exécution :
    PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_13_trackB_t9_probe.py
"""

from fractions import Fraction
from itertools import combinations
import sympy as sp


def sigma_prime_pow(q: int, exp: int) -> int:
    """Exact sigma_1(q^exp) = (q^(exp+1) - 1) // (q - 1)."""
    return (pow(q, exp + 1) - 1) // (q - 1)


def sigma_int(n: int) -> int:
    """Exact sigma_1(n) from sympy.factorint."""
    fac = sp.factorint(n)
    res = 1
    for p, e in fac.items():
        res *= sigma_prime_pow(p, e)
    return res


def omega_int(n: int) -> int:
    return len(sp.factorint(n))


def radical_int(n: int) -> int:
    res = 1
    for p in sp.factorint(n):
        res *= p
    return res


def v_p(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def is_smooth(n: int, allowed: set[int]) -> bool:
    for p in allowed:
        while n % p == 0:
            n //= p
    return n == 1


def section(title: str) -> None:
    print("\n" + "=" * 80)
    print(title)
    print("=" * 80)


# ==============================================================================
# TEST 1 : Minoration sharp de rad(m0) et m0 sous kuhnel_omega_ge_six + 105 ∤ n
# ==============================================================================
def test_1_rad_m0_and_m0() -> None:
    section("TEST 1 — Minoration sharp de rad(m0) et m0 (4 <= omega(m0), 105 nmid n)")

    odd_primes_lt50 = [p for p in sp.primerange(3, 50)]
    tuples_4 = []
    for quad in combinations(odd_primes_lt50, 4):
        if {3, 5, 7}.issubset(quad):
            continue
        prod = quad[0] * quad[1] * quad[2] * quad[3]
        tuples_4.append((prod, quad))
    tuples_4.sort()

    print(f"Nombre de 4-uplets premiers impairs < 50 sans {{3,5,7}} : {len(tuples_4)}")
    print("Top 8 plus petits rad(m0) :")
    for prod, quad in tuples_4[:8]:
        print(f"  {quad} -> rad = {prod}")
    assert tuples_4[0] == (2145, (3, 5, 11, 13)), "Unexpected min rad(m0)!"
    print("[OK] min rad(m0) = 3 * 5 * 11 * 13 = 2145 (unique minimiseur).")

    # Identité m / rad(m) = q0^(e0 - 1) * (m0 / rad(m0))
    print("\n--- Identité k = m / rad(m) = q0^(e0 - 1) * (m0 / rad(m0)) ---")
    # Test systématique sur un échantillon de (q0, e0, m0)
    for q0 in [3, 5, 7, 11, 13, 17, 19]:
        for e0 in [1, 2, 3, 4]:
            # Construire m0 copremier à q0
            for m0_base in [2145, 3003, 5005, 3 * 5 * 13 * 17]:
                if m0_base % q0 == 0:
                    continue
                for mult in [1, 3, 5, 9, 15, 21, 25]:
                    if mult % q0 == 0:
                        continue
                    # assurer primeFactors(mult) subset primeFactors(m0_base)
                    if not set(sp.factorint(mult)).issubset(set(sp.factorint(m0_base))):
                        continue
                    m0 = m0_base * mult
                    m = (q0 ** e0) * m0
                    lhs = m // radical_int(m)
                    rhs = (q0 ** (e0 - 1)) * (m0 // radical_int(m0))
                    assert lhs == rhs
                    if e0 == 1:
                        assert (15 * radical_int(m) <= m) == (15 * radical_int(m0) <= m0)
    print("[OK] Identité exacte vérifiée : pour e0 = 1, 15*rad(m) <= m <=> 15*rad(m0) <= m0 (AUCUN contre-exemple).")

    # Cas e0 = 1 : min m0 par divisibilité de m0 par 3 et 5
    print("\n--- Cas e0 = 1 (k = m0 / rad(m0) >= 15, impair, non premier par Brauer) ---")
    def min_k_from_allowed(allowed_primes: set[int], require_composite: bool = True) -> int:
        # Plus petit k >= 15 impair (et composite si require_composite) dont tous les facteurs premiers sont dans allowed_primes
        # Pour borne globale, on prend les plus petits premiers possibles dans allowed_primes
        k = 15
        while True:
            if k % 2 == 1 and (not require_composite or not sp.isprime(k)):
                if set(sp.factorint(k)).issubset(allowed_primes):
                    return k
            k += 2

    # Sous-cas e0 = 1 :
    # (a) 3 | m0 et 5 | m0 (donc 7 nmid m0) : rad(m0) >= 2145, k >= 15 (3*5 atteint)
    print(f"  (a) 3|m0, 5|m0 (7∤m0) : min rad = 2145, min k = 15 (3*5), min m0 = {15 * 2145}")
    # (b) 3 | m0 et 5 nmid m0 : rad(m0) >= 3*7*11*13 = 3003, 5 nmid k -> min k composite = 21 (3*7)
    #     Attention : 5 nmid m0 ne force pas 7 | m0, mais si 7 nmid m0, rad >= 3*11*13*17 = 7293, 15*7293 = 109395 > 63063.
    print(f"  (b) 3|m0, 5∤m0        : min rad = 3003, min k (sans 5, comp.) = 21 (3*7), min m0 = {21 * 3003} (sans Brauer: 15*3003={15*3003})")
    # (c) 3 nmid m0 (possible même si 3 | n lorsque q0 = 3 !) : rad(m0) >= 5*7*11*13 = 5005, 3 nmid k -> min k composite = 25 (5^2)
    print(f"  (c) 3∤m0 (ex. q0 = 3) : min rad = 5005, min k (sans 3, comp.) = 25 (5^2), min m0 = {25 * 5005} (sans Brauer: 15*5005={15*5005})")
    print(f"  ==> GLOBAL e0 = 1 : min m0 = 32175 = 3^2 * 5^2 * 11 * 13 (atteint avec q0 >= 17 ou q0 = 7? Attention 105∤n => q0 != 7 !)")
    print(f"      NOTE : si rad(m0) = 3*5*11*13 = 2145, alors 105∤n interdit q0 = 7, donc q0 >= 17 !")

    # Cas e0 >= 2 : compatibilité de m0 = 2145 et min m0 par (q0, e0)
    print("\n--- Cas e0 >= 2 : compatibilité de m0 = 2145 & min m0 par (q0, e0) ---")
    print("  Critères testés : (A) 15*rad(m) <= m seul ; (B) + Brauer (¬Prime k) ; (C) + Hagis-McDaniel (k=q^2 => 3|n, q%3=1, q∉{7,13})")
    for q0 in [3, 5, 7, 11, 13, 17, 19]:
        # plus petit rad(m0) copremier à q0 et sans {3,5,7} et ne créant pas {3,5,7} avec q0 !
        # ATTENTION : 105 nmid n signifie {3,5,7} NOT subset ({q0} union primeFactors(m0)) !
        best_rads = []
        for prod, quad in tuples_4:
            if q0 in quad:
                continue
            if {3, 5, 7}.issubset(set(quad) | {q0}):
                continue
            best_rads.append((prod, quad))
        min_rad, min_quad = best_rads[0]
        for e0 in [2, 3, 4]:
            qpow = q0 ** (e0 - 1)
            # chercher le plus petit km0 = m0/rad(m0) impair tel que k = qpow * km0 >= 15
            # et primeFactors(km0) subset min_quad (pour le min absolu, tester les 10 premiers best_rads)
            best_A = None
            best_B = None
            best_C = None
            for rad0, quad0 in best_rads[:20]:
                # tester km0 dans les entiers impairs smooth sur quad0 jusqu'à 35
                cands_km0 = [1]
                for p in quad0:
                    new = []
                    for x in cands_km0:
                        v = x
                        while v <= 35:
                            new.append(v)
                            v *= p
                    cands_km0 = new
                cands_km0 = sorted(set(cands_km0))
                for km0 in cands_km0:
                    k = qpow * km0
                    if k < 15:
                        continue
                    m0_val = rad0 * km0
                    if best_A is None or m0_val < best_A[0]:
                        best_A = (m0_val, k, rad0, km0, quad0)
                    # Brauer : ¬ Prime k
                    if sp.isprime(k):
                        continue
                    if best_B is None or m0_val < best_B[0]:
                        best_B = (m0_val, k, rad0, km0, quad0)
                    # Hagis-McDaniel : if k = r^2 prime square, then 3 | n and r % 3 == 1 and r not in {7, 13}
                    kfac = sp.factorint(k)
                    hm_ok = True
                    if len(kfac) == 1:
                        (rp, re), = kfac.items()
                        if re == 2:
                            has3 = (3 == q0) or (3 in quad0)
                            if not (has3 and rp % 3 == 1 and rp not in (7, 13)):
                                hm_ok = False
                    if hm_ok and (best_C is None or m0_val < best_C[0]):
                        best_C = (m0_val, k, rad0, km0, quad0)
            print(
                f"  q0={q0:2d}, e0={e0} (q0^(e0-1)={qpow:4d}): "
                f"A: m0={best_A[0]:5d} (k={best_A[1]:4d}, km0={best_A[3]:2d}) | "
                f"B(+Brauer): m0={best_B[0]:5d} (k={best_B[1]:4d}, km0={best_B[3]:2d}) | "
                f"C(+HM): m0={best_C[0]:5d} (k={best_C[1]:4d}, km0={best_C[3]:2d})"
            )

    print("\n--- PIÈGE DÉTECTÉ SUR m0 = 2145 & 105∤n ---")
    print("  1) Si q0 = 7 : 3*5*11*13 = 2145 est INTERDIT par 105∤n car {q0,3,5} = {3,5,7} ∣ n !")
    print("     Donc pour q0 = 7, min rad(m0) = 3*11*13*17 = 7293 (ou 5*11*13*17 = 12155) !")
    print("  2) Pour e0 = 2 et q0 >= 17 : m0 = 2145 donne k = q0 (PREMIER) => INTERDIT par no_odd_perfect_brauer !")
    print("     Donc pour e0 = 2 (TOUT q0), m0 ne peut JAMAIS être sans facteur carré : 3*rad(m0) <= m0,")
    print("     et min m0 = 3 * 2145 = 6435 (atteint à q0 = 17, m0 = 3^2*5*11*13 = 6435, k = 51) !")
    print("  3) Pour e0 = 3, q0 = 17 : m0 = 2145 donne k = 17^2, mais 17 % 3 = 2 != 1 => INTERDIT par Hagis-McDaniel !")
    print("     En revanche q0 = 19, e0 = 3, m0 = 2145 donne k = 19^2 (19%3=1, 19∉{7,13}, 3|n) => COMPATIBLE !")
    print("  4) Pour e0 >= 4, q0 >= 17 : m0 = 2145 donne k = q0^(e0-1) (cube+) => COMPATIBLE !")

    # Vérification g = 1 et sigma(m0^2)
    print("\n--- Minoration de P.index = sigma(m0^2) lorsque g = 1 ---")
    s2145 = sigma_int(2145 ** 2)
    s32175 = sigma_int(32175 ** 2)
    print(f"  2145^2   = {2145**2}")
    print(f"  sigma(2145^2)  = {s2145} = {sp.factorint(s2145)}")
    print(f"  32175^2  = {32175**2}")
    print(f"  sigma(32175^2) = {s32175} = {sp.factorint(s32175)}")
    assert 4601025 == 2145 ** 2 < s2145
    assert 32175 ** 2 < s32175

    # Minimum global exact de sigma(m0^2) sur TOUS les m0 impairs avec omega(m0) >= 4 et 105 nmid m0
    # Puisque sigma(m0^2) > m0^2, si m0 >= 3132 alors m0^2 >= 9809424 > 9808617 = sigma(2145^2).
    assert 3132 ** 2 > s2145
    min_sig = None
    for m0 in range(1, 3133, 2):
        if m0 % 105 == 0:
            continue
        if omega_int(m0) >= 4:
            sv = sigma_int(m0 * m0)
            if min_sig is None or sv < min_sig[0]:
                min_sig = (sv, m0)
    print(f"  Minimum GLOBAL EXACT de sigma(m0^2) sur tous m0 impairs (omega>=4, 105∤m0) : sigma({min_sig[1]}^2) = {min_sig[0]}")
    assert min_sig == (s2145, 2145)


# ==============================================================================
# TEST 2 : Minoration sharp de rad(d) pour 3 <= omega(d) et élimination {3,5,11}
# ==============================================================================
def test_2_rad_d_and_3_5_11() -> None:
    section("TEST 2 — Minoration sharp de rad(d) (3 <= omega(d), 105 ∤ d) & cas {3, 5, 11}")

    odd_primes_lt50 = [p for p in sp.primerange(3, 50)]
    triples = []
    for tri in combinations(odd_primes_lt50, 3):
        if set(tri) == {3, 5, 7}:
            continue
        triples.append((tri[0] * tri[1] * tri[2], max(tri), tri))
    triples.sort()
    print("Top 8 plus petits rad(d) (3 <= omega(d), 105∤d) :")
    for prod, mx, tri in triples[:8]:
        has_1mod3 = any(p % 3 == 1 for p in tri)
        print(f"  {tri} -> rad = {prod:4d}, max = {mx:2d}, contient premier ≡1(3) ? {has_1mod3}")
    assert triples[0] == (165, 11, (3, 5, 11))
    assert min(mx for _, mx, _ in triples) == 11
    print("[OK] min max(d.primeFactors) = 11 et min rad(d) = 3 * 5 * 11 = 165.")

    # Vérifier obstruction 3 | sigma(r^(2e)) pour {3,5,11}-friable
    print("\n--- Obstruction 3 | sigma(r^(2e)) quand sigma(r^(2e)) est {3,5,11}-friable ---")
    for r in range(0, 165):
        v = 1 + r + r * r
        assert v % 5 != 0, f"5 | 1+r+r^2 at r={r}"
        assert v % 11 != 0, f"11 | 1+r+r^2 at r={r}"
        if r % 3 == 1:
            assert v % 9 == 3, f"9 | 1+r+r^2 at r={r}"
    print("[OK] Prouvé sur tous résidus mod 165 : 5 ∤ (1+r+r^2), 11 ∤ (1+r+r^2), et r≡1(3) => v_3(1+r+r^2) = 1.")
    print("     CONSÉQUENCE EXACTE : pour TOUT premier impair r et e >= 1,")
    print("     si sigma(r^(2e)) est {3,5,11}-friable alors 3 ∤ sigma(r^(2e)) !")
    print("     ==> Pour g = 1, d.primeFactors = {3, 5, 11} est INCONDITIONNELLEMENT IMPOSSIBLE")
    print("         (car 3 | d = sigma(m0^2) implique ∃ r ∈ m0.primeFactors, 3 | sigma(r^(2e_r)), impossible) !")
    print("     ==> Plus généralement : pour g = 1 et 3 | d, d DOIT contenir un premier q ≡ 1 (mod 3) !")
    print("         Donc pour g = 1 et 3 <= omega(d), le prochain min rad(d) est 3*5*13 = 195 !")

    # Tester sigma(r^(2e)) pour r ∈ [3..200] premier impair, 1 <= e <= 20
    print("\n--- Recherche de sigma(r^(2e)) {3, 5, 11}-friable pour r premier impair <= 200, 1 <= e <= 20 ---")
    hits = []
    for r in sp.primerange(3, 201):
        for e in range(1, 21):
            val = sigma_prime_pow(r, 2 * e)
            if is_smooth(val, {3, 5, 11}):
                hits.append((r, e, val, sp.factorint(val)))
    print(f"Nombre de solutions trouvées : {len(hits)}")
    for r, e, val, fac in hits:
        print(f"  r={r}, e={e}: sigma({r}^{2*e}) = {val} = {fac}")

    # Détail sur r ∈ {3, 5, 11} pour e <= 20
    print("\n--- Factorisations de sigma(r^(2e)) pour r ∈ {3, 5, 11}, e = 1..6 ---")
    for r in [3, 5, 11]:
        for e in range(1, 7):
            val = sigma_prime_pow(r, 2 * e)
            print(f"  sigma({r:2d}^{2*e:2d}) = {sp.factorint(val)}")

    # Vérification additionnelle : r^4 + r^3 + r^2 + r + 1 = 5 * 11^(2j) pour j = 1..40
    print("\n--- Test de l'équation résiduelle phi_5(r) = 5 * 11^(2j) pour 1 <= j <= 40 ---")
    phi5_hits = []
    for j in range(1, 41):
        target = 5 * (11 ** (2 * j))
        # racine 4e entière approchée par dichotomie exacte (zéro float!)
        lo, hi = 1, 11 ** j
        while lo < hi:
            mid = (lo + hi) // 2
            val = mid ** 4 + mid ** 3 + mid ** 2 + mid + 1
            if val < target:
                lo = mid + 1
            else:
                hi = mid
        if lo ** 4 + lo ** 3 + lo ** 2 + lo + 1 == target:
            phi5_hits.append((j, lo))
    print(f"Solutions de phi_5(r) = 5 * 11^(2j) pour 1 <= j <= 40 : {phi5_hits}")


# ==============================================================================
# TEST 3 : Lemme universel e0 = 1 -> ¬(q0 | g + 1) & dichotomie e0 >= 2
# ==============================================================================
def test_3_q0_dvd_g_plus_one() -> None:
    section("TEST 3 — Lemme universel e0 = 1 -> ¬(q0 | g + 1) & recherche e0 = 2")

    # 3a) Vérification algébrique & exhaustive pour e0 = 1, q0 <= 500
    ce_e1 = []
    for q0 in sp.primerange(3, 501):
        val = q0 * q0 + q0 + 1
        assert (2 * q0 - 1) ** 2 > val
        # tester TOUS les diviseurs g de val (même sans primalité de p = val // g !)
        for g in sp.divisors(val):
            p = val // g
            if (g + 1) % (2 * q0) == 0 and (p + 1) % (2 * q0) == 0:
                ce_e1.append((q0, g, p))
            # même seulement q0 | g + 1 et g impair et p impair :
            if (g + 1) % q0 == 0:
                # vérifier que p+1 est aussi divisible par q0 (car p*g ≡ 1 mod q0)
                assert (p + 1) % q0 == 0
                ce_e1.append((q0, g, p))
    print(f"e0 = 1, tous q0 premiers impairs <= 500 (tous diviseurs g | q0^2+q0+1) : {len(ce_e1)} contre-exemples.")
    assert len(ce_e1) == 0
    print("[OK] (2*q0 - 1)^2 = 4*q0^2 - 4*q0 + 1 > q0^2 + q0 + 1 pour tout q0 >= 2 => e0 = 1 -> ¬(q0 | g+1) PROUVÉ.")

    # 3b) Recherche pour e0 = 2 : sigma(q0^4) = g * p, 2*q0 | g + 1, 2*q0 | p + 1
    print("\n--- Recherche e0 = 2 : sigma(q0^4) = g * p avec 2*q0 | g+1 et 2*q0 | p+1 ---")
    sols_prime_mod4_200 = []
    sols_prime_any_200 = []
    sols_comp_200 = []
    sols_prime_mod4_1000 = []
    sols_prime_any_1000 = []

    for q0 in sp.primerange(3, 1001):
        val = sigma_prime_pow(q0, 4)
        divs = sp.divisors(val)
        for g in divs:
            if g == 1 or g == val:
                continue
            if (g + 1) % (2 * q0) != 0:
                continue
            p = val // g
            assert (p + 1) % (2 * q0) == 0
            p_is_prime = sp.isprime(p)
            p_mod4_1 = (p % 4 == 1)
            if q0 <= 200:
                sols_comp_200.append((q0, g, p, p_is_prime, p % 4))
                if p_is_prime:
                    sols_prime_any_200.append((q0, g, p, p % 4))
                    if p_mod4_1:
                        sols_prime_mod4_200.append((q0, g, p))
            if p_is_prime:
                sols_prime_any_1000.append((q0, g, p, p % 4))
                if p_mod4_1:
                    sols_prime_mod4_1000.append((q0, g, p))

    print(f"q0 <= 200 : solutions composites (g, p) avec 2*q0 | g+1 : {len(sols_comp_200)}")
    for item in sols_comp_200[:15]:
        print(f"  q0={item[0]}, g={item[1]} ({sp.factorint(item[1])}), p={item[2]} (prime={item[3]}, p%4={item[4]})")
    print(f"q0 <= 200 : solutions avec p PREMIER (tout p%4) : {len(sols_prime_any_200)}")
    for item in sols_prime_any_200[:15]:
        print(f"  q0={item[0]}, g={item[1]} ({sp.factorint(item[1])}), p={item[2]} (p%4={item[3]})")
    print(f"q0 <= 200 : solutions avec p PREMIER et p ≡ 1 (mod 4) : {len(sols_prime_mod4_200)}")
    for item in sols_prime_mod4_200[:15]:
        print(f"  q0={item[0]}, g={item[1]} ({sp.factorint(item[1])}), p={item[2]}")

    print(f"\nExtension q0 <= 1000 : p PREMIER (tout p%4) = {len(sols_prime_any_1000)}, p PREMIER et p≡1(4) = {len(sols_prime_mod4_1000)}")
    for item in sols_prime_mod4_1000[:10]:
        q0, g, p = item
        print(f"  WITNESS e0=2 (p prime, p≡1 mod 4, 2*q0 | g+1) : q0={q0}, g={g} ({sp.factorint(g)}), p={p}, (g+1)/(2q0)={(g+1)//(2*q0)}, (p+1)/(2q0)={(p+1)//(2*q0)}")

    # Bonus : vérifier jusqu'à q0 <= 10000 (p premier ≡ 1 mod 4, p premier tout mod 4, et même g,p composites ≡ 1 mod 4)
    print("\n  Extension rapide à q0 <= 10000 (tous q0 premiers impairs)...")
    ext_p1_prime = []
    ext_p3_prime = []
    ext_comp_mod4_1 = []
    for q0 in sp.primerange(3, 10001):
        val = sigma_prime_pow(q0, 4)
        fac = sp.factorint(val)
        if len(fac) == 1 and next(iter(fac.values())) == 1:
            continue  # val premier -> pas de factorisation non triviale
        # Tester tous les diviseurs propres g
        for g in sp.divisors(val):
            if g == 1 or g == val:
                continue
            if (g + 1) % (2 * q0) != 0:
                continue
            p = val // g
            if p % 4 == 1 and g % 4 == 1:
                if sp.isprime(p):
                    ext_p1_prime.append((q0, g, p))
                else:
                    ext_comp_mod4_1.append((q0, g, p))
            elif sp.isprime(p):
                ext_p3_prime.append((q0, g, p))
    print(f"  q0 <= 10000 : p PREMIER ≡ 1 (mod 4)           : {len(ext_p1_prime)}")
    for q0, g, p in ext_p1_prime[:15]:
        print(f"    WITNESS p≡1(4) PREMIER : q0={q0}, g={g} ({sp.factorint(g)}), p={p}, a={(g+1)//(2*q0)}, b={(p+1)//(2*q0)}")
    print(f"  q0 <= 10000 : p COMPOSITE ≡ 1 (mod 4)         : {len(ext_comp_mod4_1)}")
    for q0, g, p in ext_comp_mod4_1[:10]:
        print(f"    WITNESS composite ≡1(4): q0={q0}, g={g} ({sp.factorint(g)}), p={p} ({sp.factorint(p)})")
    print(f"  q0 <= 10000 : p PREMIER ≡ 3 (mod 4)           : {len(ext_p3_prime)}")
    for q0, g, p in ext_p3_prime[:10]:
        print(f"    WITNESS p≡3(4) PREMIER : q0={q0}, g={g} ({sp.factorint(g)}), p={p}, a={(g+1)//(2*q0)}, b={(p+1)//(2*q0)}")

    # Test ciblé Pell / quadratique pour e0 = 2, p ≡ 1 mod 4, g ≡ 1 mod 4 (a, b impairs) :
    #   2(a+b) = k*q0 - 1, 4ab = q0^2 + q0 + 1 + k, Delta = (k*q0-1)^2 - 4*(q0^2+q0+1+k) = (2(a-b))^2.
    #   Chercher pour tout k impair <= 201 et q0 premier <= 50000 !
    print("\n  Recherche ciblée e0 = 2 (a, b impairs => g ≡ p ≡ 1 mod 4) via Delta = (k*q0-1)^2 - 4*(q0^2+q0+1+k) :")
    pell_hits_prime = []
    pell_hits_comp = []
    primes_50k = list(sp.primerange(3, 50001))
    for k in range(3, 202, 2):
        # Condition mod 4 nécessaire : q0^2 + q0 + 1 + k ≡ 0 (mod 4)
        # Condition mod 8 nécessaire pour a, b impairs (4ab ≡ 4 mod 8) :
        #   q0 ≡ 1(4) => k ≡ q0 (mod 8) ; q0 ≡ 3(4) => k ≡ 5*q0 (mod 8)
        for q0 in primes_50k:
            q8 = q0 % 8
            k8 = k % 8
            if q0 % 4 == 1:
                if k8 != q8:
                    continue
            else:
                if k8 != (5 * q8) % 8:
                    continue
            delta = (k * q0 - 1) ** 2 - 4 * (q0 * q0 + q0 + 1 + k)
            if delta < 0:
                continue
            w = sp.integer_nthroot(delta, 2)
            if w[1]:
                s = k * q0 - 1
                diff = w[0]
                if (s + diff) % 4 == 0 and (s - diff) % 4 == 0:
                    b = (s + diff) // 4
                    a = (s - diff) // 4
                    if a >= 1 and b >= 1 and a % 2 == 1 and b % 2 == 1:
                        g = 2 * a * q0 - 1
                        p = 2 * b * q0 - 1
                        assert g * p == sigma_prime_pow(q0, 4)
                        assert g % 4 == 1 and p % 4 == 1
                        if sp.isprime(p) or sp.isprime(g):
                            pell_hits_prime.append((k, q0, g, p, a, b, sp.isprime(g), sp.isprime(p)))
                        else:
                            pell_hits_comp.append((k, q0, g, p, a, b))
    print(f"  Solutions (k <= 201, q0 <= 50000 premier) avec g ou p PREMIER ≡ 1(4) : {len(pell_hits_prime)}")
    for item in pell_hits_prime[:10]:
        k, q0, g, p, a, b, gp, pp = item
        print(f"    CONTRE-EXEMPLE/WITNESS : k={k}, q0={q0}, g={g} (prime={gp}), p={p} (prime={pp}), a={a}, b={b}")
    print(f"  Solutions (k <= 201, q0 <= 50000 premier) composites g, p ≡ 1(4)     : {len(pell_hits_comp)}")
    for item in pell_hits_comp[:10]:
        k, q0, g, p, a, b = item
        print(f"    WITNESS composite : k={k}, q0={q0}, g={g} ({sp.factorint(g)}), p={p} ({sp.factorint(p)}), a={a}, b={b}")

    # Vérification Vieta jumping (x_{n+1} = 9*x_n - 1 - x_{n-1}) : preuve qu'aucune obstruction
    # de taille/congruence (sans primalité de p) n'interdit q0 | g+1 pour e0 = 2 et g ≡ p ≡ 1 (mod 4) !
    print("\n  --- Témoins Vieta jumping (c = 9) pour e0 = 2, q0 PREMIER, g ≡ p ≡ 1 (mod 4), 2*q0 | g+1 & p+1 ---")
    for label, x0, x1 in [("chain (1, 6)", 1, 6), ("chain (1, 2)", 1, 2)]:
        xs = [x0, x1]
        for _ in range(25):
            xs.append(9 * xs[-1] - 1 - xs[-2])
        for i in range(1, len(xs) - 1):
            x, y = xs[i], xs[i + 1]
            if (x % 2) == (y % 2):
                continue
            q0, two_a = (y, x) if x % 2 == 0 else (x, y)
            a = two_a // 2
            if q0 >= 3 and a % 2 == 1 and sp.isprime(q0):
                g = two_a * q0 - 1
                val = sigma_prime_pow(q0, 4)
                assert val % g == 0
                p = val // g
                assert (p + 1) % (2 * q0) == 0 and g % 4 == 1 and p % 4 == 1
                print(
                    f"    [{label}, i={i}] q0={q0} (PRIME!), a={a}, g%4={g%4}, p%4={p%4}, "
                    f"2*q0|g+1 & 2*q0|p+1, g_prime={sp.isprime(g)}, p_prime={sp.isprime(p)}"
                )
                break


# ==============================================================================
# TEST 4 : Décomposition LTE g = g_ram * g_unram (CHASSE AUX CONTRE-EXEMPLES)
# ==============================================================================
def eval_cyclotomic(d: int, q: int) -> int:
    """Évaluation entière exacte de Phi_d(q) par inversion de Möbius."""
    num = 1
    den = 1
    for k in sp.divisors(d):
        mu = sp.mobius(d // k)
        if mu == 1:
            num *= (q ** k - 1)
        elif mu == -1:
            den *= (q ** k - 1)
    assert num % den == 0
    return num // den


def test_4_lte_decomposition() -> None:
    section("TEST 4 — Décomposition LTE sur sigma(q0^(2e0)) : chasse aux contre-exemples")

    odd_primes_le100 = list(sp.primerange(3, 101))
    small_primes_trial = list(sp.primerange(3, 10001))
    ce_candA_mod1 = []      # r | 2e0+1 mais q0 % r != 1
    ce_candA_val = []       # r | 2e0+1 mais v_r(sigma) != v_r(2e0+1)
    ce_candA_else = []      # ¬(r | 2e0+1) mais ¬(7 <= r et ∃ ℓ | 2e0+1, r % (2ℓ) = 1)
    ce_candB_ram = []       # q0 % r == 1 mais ¬(r | 2e0+1 et v_r(sigma) == v_r(2e0+1))
    ce_candB_unram = []     # q0 % r != 1 mais ¬(7 <= r et ∃ ℓ | 2e0+1, r % (2ℓ) = 1)

    total_pairs = 0
    total_m_primes_checked = 0
    total_all_primes_checked = 0
    unfactored_large_phi = 0

    for q0 in odd_primes_le100:
        for e0 in range(1, 31):
            total_pairs += 1
            m = 2 * e0 + 1
            m_fac = sp.factorint(m)
            m_primes = list(m_fac.keys())
            val = sigma_prime_pow(q0, 2 * e0)

            # 1) Test EXACT et 100 % EXHAUSTIF sur TOUS les r | 2e0 + 1 (O(1), aucune factorisation lourde)
            for r, vm in m_fac.items():
                if val % r == 0:
                    total_m_primes_checked += 1
                    er = v_p(val, r)
                    if q0 % r != 1:
                        ce_candA_mod1.append((q0, e0, m, r, er, vm, q0 % r))
                    if er != vm:
                        ce_candA_val.append((q0, e0, m, r, er, vm, q0 % r))
                    if q0 % r == 1:
                        if er != vm:
                            ce_candB_ram.append((q0, e0, m, r, er, vm))
                    else:
                        ok_unram = (r >= 7) and any((r - 1) % (2 * ell) == 0 for ell in m_primes)
                        if not ok_unram:
                            ce_candB_unram.append((q0, e0, m, r, er))

            # 2) Décomposition cyclotomique exacte Phi_d(q0) pour factoriser tous les facteurs <= 10^26
            for d in sp.divisors(m):
                if d == 1:
                    continue
                phi_val = eval_cyclotomic(d, q0)
                if phi_val < 10 ** 26 or sp.isprime(phi_val):
                    fac = {phi_val: 1} if sp.isprime(phi_val) else sp.factorint(phi_val)
                    primes_found = list(fac.keys())
                else:
                    unfactored_large_phi += 1
                    primes_found = []
                    rem = phi_val
                    for sp_p in small_primes_trial:
                        if rem % sp_p == 0:
                            primes_found.append(sp_p)
                            while rem % sp_p == 0:
                                rem //= sp_p
                    if rem > 1 and sp.isprime(rem):
                        primes_found.append(rem)
                for r in primes_found:
                    total_all_primes_checked += 1
                    er = v_p(val, r)
                    if m % r != 0:
                        ok_else = (r >= 7) and any((r - 1) % (2 * ell) == 0 for ell in m_primes)
                        if not ok_else:
                            ce_candA_else.append((q0, e0, m, r, er))
                    if q0 % r == 1:
                        if not (m % r == 0 and er == v_p(m, r)):
                            ce_candB_ram.append((q0, e0, m, r, er, v_p(m, r)))
                    else:
                        ok_unram = (r >= 7) and any((r - 1) % (2 * ell) == 0 for ell in m_primes)
                        if not ok_unram:
                            ce_candB_unram.append((q0, e0, m, r, er))

    print(f"Grille testée : {len(odd_primes_le100)} premiers q0 <= 100 x 30 valeurs e0 = {total_pairs} paires.")
    print(f"  Facteurs r | gcd(sigma, 2e0+1) vérifiés 100 % exhaustivement : {total_m_primes_checked}")
    print(f"  Facteurs premiers complets vérifiés via Phi_d(q0)            : {total_all_primes_checked} (grands Phi_d > 10^26 partiellement sondés <= 10^4 : {unfactored_large_phi})")
    print(f"\n[CANDIDAT A — coupe sur `r | 2e0 + 1`] :")
    print(f"  Contre-exemples à `r | 2e0 + 1 -> q0 % r = 1`           : {len(ce_candA_mod1)}")
    print(f"  Contre-exemples à `r | 2e0 + 1 -> v_r(sigma) = v_r(m)`  : {len(ce_candA_val)}")
    print(f"  Contre-exemples à `¬(r | 2e0 + 1) -> 7<=r ∧ ∃ℓ, r%(2ℓ)=1`: {len(ce_candA_else)}")

    ce_candA_mod1.sort(key=lambda t: (t[2], t[0], t[3]))
    print("  10 plus petits contre-exemples (triés par 2e0+1, q0, r) :")
    for q0, e0, m, r, er, vm, qmod in ce_candA_mod1[:10]:
        print(f"    q0={q0:2d}, e0={e0:2d} (2e0+1={m:2d}), r={r:2d}: q0%r={qmod} != 1, v_r(sigma)={er} != v_r(2e0+1)={vm} (donc r^{er} ∤ {m}!)")

    print(f"\n[CANDIDAT B CORRIGÉ — coupe LTE exacte sur `q0 % r = 1`] :")
    print(f"  Contre-exemples branche `q0 % r = 1 -> r | 2e0+1 ∧ v_r(sigma) = v_r(2e0+1)` : {len(ce_candB_ram)}")
    print(f"  Contre-exemples branche `q0 % r != 1 -> 7<=r ∧ ∃ℓ|2e0+1, r%(2ℓ)=1`          : {len(ce_candB_unram)}")
    assert len(ce_candB_ram) == 0 and len(ce_candB_unram) == 0
    print("[OK] La décomposition CORRIGÉE par `q0 % r = 1` passe 100 % sans contre-exemple (et garantit g_ram | 2e0 + 1) !")


# ==============================================================================
# TEST 5 : Exposants abc exacts en Fraction pour omega(d) = k & q0 = max(d.pf)
# ==============================================================================
def test_5_abc_exponents() -> None:
    section("TEST 5 — Exposants abc exacts en Fraction (omega(d) = k, q0 = max(d.pf))")

    # Rappel inégalité maître (ResidualLocksTight.lean, alpha_one_generator_cofactor_abc_bounds) :
    #   q0^(4*e0 + 2) < K(eps)^2 * (g^3 * s)^(1 + eps) * q0^((2*e0 + 6)*(1 + eps))

    # 5a) g = 1, k = 3, e0 >= 4, eps = 1/24
    print("--- 5a) g = 1, k = 3, e0 >= 4, eps = 1/24 ---")
    eps = Fraction(1, 24)
    # P.s < q0^2 (car g=1 => q0 ∤ s, s | q1*q2 < q0^2)
    for e0 in [4, 5, 6, 10]:
        exp_q0 = Fraction(4 * e0 + 2) - Fraction(2 * e0 + 6 + 2) * (1 + eps)
        assert exp_q0 == Fraction(46 * e0 - 152, 24)
        print(f"  e0={e0:2d}: exp(q0) = {exp_q0} = ({46*e0 - 152})/24")
    # À e0 >= 4 : 46*e0 - 152 >= 32 -> q0^32 < K(1/24)^48 -> q0^96 < K(1/24)^144 -> rad(d)^32 < q0^96 < K(1/24)^144
    assert 46 * 4 - 152 == 32
    assert 32 * 3 == 96 and 48 * 3 == 144
    assert Fraction(144, 32) == Fraction(9, 2) < 5
    assert 144 <= 5 * 32
    print("[OK] e0 >= 4 : q0^32 < K(1/24)^48 => rad(d)^32 < q0^96 < K(1/24)^144 <= M0^160 = (M0^5)^32 => rad(d) < M0^5 (M0 >= 1).")
    print("     (Même mieux : rad(d)^2 < K(1/24)^9 < M0^9 !)")

    # 5b) g = 1, k = 3, e0 = 3
    print("\n--- 5b) g = 1, k = 3, e0 = 3 ---")
    e0 = 3
    lhs_exp = Fraction(4 * e0 + 2)
    rhs_exp_q02 = Fraction(2 * e0 + 6 + 2)
    rhs_exp_q01 = Fraction(2 * e0 + 6 + 1)
    print(f"  P.s = q1*q2 (< q0^2) : LHS = {lhs_exp}, RHS(eps=0) = {rhs_exp_q02} -> MUR EXACT {lhs_exp} = {rhs_exp_q02} !")
    assert lhs_exp == rhs_exp_q02 == 14
    exp_s_lt_q0 = lhs_exp - rhs_exp_q01 * (1 + Fraction(1, 24))
    assert exp_s_lt_q0 == Fraction(11, 24)
    assert 46 * 3 - 127 == 11
    print(f"  P.s < q0 (eps=1/24)  : exp(q0) = {exp_s_lt_q0} = 11/24 > 0 -> q0^11 < K(1/24)^48, rad(d)^11 < K(1/24)^144 => rad(d) < M0^14 (144 <= 154).")

    # 5c) g = 1, k >= 2 arbitraire, 2*e0 >= k + 4, eps = 1 / (2*k + 10)
    print("\n--- 5c) g = 1, 2 <= k <= 30, 2*e0 >= k + 4, eps = 1 / (2*k + 10) ---")
    min_exp_seen = None
    for k in range(2, 31):
        eps_k = Fraction(1, 2 * k + 10)
        # Vérifier le mur à 2*e0 = k + 3 (si k impair, entier e0 = (k+3)/2)
        if (k + 3) % 2 == 0:
            e_wall = (k + 3) // 2
            assert (4 * e_wall + 2) - (2 * e_wall + k + 5) == 0
        e_min = (k + 5) // 2  # plus petit entier e0 tel que 2*e0 >= k + 4
        assert 2 * e_min >= k + 4 and 2 * (e_min - 1) < k + 4
        for e0 in range(e_min, e_min + 15):
            # P.s < q0^(k-1) -> P.s * q0^(2e0 + 6) < q0^(2e0 + k + 5)
            delta = Fraction(4 * e0 + 2) - Fraction(2 * e0 + k + 5) * (1 + eps_k)
            assert delta > 0, f"Failed at k={k}, e0={e0}: delta={delta}"
            if e0 == e_min:
                expected = Fraction(1, 2 * k + 10) if k % 2 == 0 else Fraction(1, 1)
                assert delta == expected, f"k={k}, e_min={e_min}, delta={delta}, expected={expected}"
                if min_exp_seen is None or delta < min_exp_seen[0]:
                    min_exp_seen = (delta, k, e0)
    print(f"[OK] Vérifié en Fraction exacte pour TOUS 2 <= k <= 30 et 2*e0 >= k + 4 :")
    print(f"     k pair  -> min delta = 1 / (2k + 10) > 0 (atteint à e0 = (k + 4)/2)")
    print(f"     k impair -> min delta = 1 > 0            (atteint à e0 = (k + 5)/2)")
    print(f"     Plus petite marge sur k <= 30 : delta = {min_exp_seen[0]} à (k={min_exp_seen[1]}, e0={min_exp_seen[2]}).")
    print(f"     Mur exact à eps = 0 : 2*e0 = k + 3 donne delta(0) = 0.")

    # 5d) 1 < g ramifié (g | 2e0 + 1), k = 3, q0 = q3
    print("\n--- 5d) 1 < g ramifié (g | 2e0 + 1, donc g <= 2e0 + 1), k = 3, q0 = q3 ---")
    # Rappel : q0^(4e0 + 2) < K(eps)^2 * ((2e0 + 1)^3 * P.s)^(1 + eps) * q0^((2e0 + 6)*(1 + eps))
    for label, s_exp in [("Cas général P.s < q0^3", 3), ("Cas ¬(q0 | P.s) : P.s < q0^2", 2)]:
        print(f"\n  >> {label} (P.s * q0^(2e0+6) < q0^(2e0 + {6 + s_exp})) :")
        # À eps = 0 : (4e0 + 2) - (2e0 + 6 + s_exp) = 2e0 - (4 + s_exp)
        e_thresh_0 = (4 + s_exp) // 2 + 1
        print(f"     À eps = 0 : exp(q0) = 2*e0 - {4 + s_exp} > 0 <=> e0 >= {e_thresh_0}")
        for den in [24, 12, 6]:
            eps_d = Fraction(1, den)
            # En multipliant par den :
            # A*e0 - B = den*(4e0 + 2) - (den + 1)*(2e0 + 6 + s_exp)
            #          = (2*den - 2)*e0 - ((den + 1)*(6 + s_exp) - 2*den)
            A = 2 * den - 2
            B = (den + 1) * (6 + s_exp) - 2 * den
            E = 3 * (den + 1)  # exposant de (2e0 + 1)
            D = 2 * den        # exposant de K(1/den)
            e_pos = B // A + 1
            print(f"     eps = 1/{den:2d} : q0^({A}*e0 - {B}) < K(1/{den})^{D} * (2*e0 + 1)^{E}  [exp > 0 dès e0 >= {e_pos}]")
            # Pour chaque q_min in {3, 11}, et chaque e_start in [max(e_pos, 4), max(e_pos, 5)] :
            # Calculer :
            # 1) À partir de quel e0 a-t-on (2e0 + 1)^E <= q_min^(A*e0 - B - target_rem) ?
            # 2) Quelle constante C exacte absorbe (2e0 + 1)^E <= C * q_min^(A_abs * e0) pour e0 >= e_start ?
            for q_min in [3, 11]:
                # Vérifier quand (2e0 + 1)^E <= q_min^(A*e0 - B - 1) (donc q0^1 < K^D sans aucune constante C !)
                e_no_const = None
                for e0 in range(e_pos, 200):
                    rem = A * e0 - B
                    if rem >= 1 and (2 * e0 + 1) ** E <= q_min ** (rem - 1):
                        # Vérifier que ça reste vrai pour e0..300
                        if all((2 * t + 1) ** E <= q_min ** (A * t - B - 1) for t in range(e0, 300)):
                            e_no_const = e0
                            break
                # Aussi tester absorption pure sur (2e0 + 1)^3 vs q_min^(c * e0) (en gardant q0^((A - (den+1)*c)*e0 - B))
                # Prendre le surplus disponible : A_avail = A - 1 (ou moitié) ; calculons la valeur exacte max de (2e0+1)^E / q_min^(A*e0 - B - d_keep)
                # pour e0 >= e_pos (avec d_keep = A*e_pos - B pour garder q0^d_keep < C * K^D !)
                d_keep = A * e_pos - B
                # Pour e0 >= e_pos : q0^d_keep * q0^(A*(e0 - e_pos)) < K^D * (2e0 + 1)^E
                # Donc q0^d_keep < K^D * max_{e0 >= e_pos} [ (2e0 + 1)^E / q_min^(A*(e0 - e_pos)) ] !
                best_ratio = Fraction(0)
                best_e = e_pos
                for e0 in range(e_pos, 150):
                    ratio = Fraction((2 * e0 + 1) ** E, q_min ** (A * (e0 - e_pos)))
                    if ratio > best_ratio:
                        best_ratio = ratio
                        best_e = e0
                # Vérifier décroissance stricte après e0 = 50
                assert Fraction((2 * 101 + 1) ** E, q_min ** (A * (101 - e_pos))) < Fraction((2 * 100 + 1) ** E, q_min ** (A * (100 - e_pos)))
                C_ceil = (best_ratio.numerator + best_ratio.denominator - 1) // best_ratio.denominator
                # Aussi pour e_start = max(e_pos, 5) :
                e_st5 = max(e_pos, 5)
                d_keep5 = A * e_st5 - B
                best_ratio5 = Fraction(0)
                best_e5 = e_st5
                for e0 in range(e_st5, 150):
                    ratio = Fraction((2 * e0 + 1) ** E, q_min ** (A * (e0 - e_st5)))
                    if ratio > best_ratio5:
                        best_ratio5 = ratio
                        best_e5 = e0
                C_ceil5 = (best_ratio5.numerator + best_ratio5.denominator - 1) // best_ratio5.denominator
                print(
                    f"       q_min={q_min:2d}: sans constante (q0^1<K^D) dès e0>={e_no_const} | "
                    f"uniforme e0>={e_pos} (garde q0^{d_keep}): max à e0={best_e}, C_ceil={C_ceil} (~10^{len(str(C_ceil))-1}) | "
                    f"e0>={e_st5} (garde q0^{d_keep5}): max à e0={best_e5}, C_ceil={C_ceil5}"
                )

    # Tables élémentaires propres pour Lean : (2*e0 + 1)^3 <= C * q_min^(c * e0)
    print("\n--- Bornes élémentaires (2*e0 + 1)^3 <= C * q_min^(r * e0) pour Lean (100% ℕ) ---")
    for q_min in [3, 11]:
        for e_start in [4, 5]:
            for num, den in [(1, 1), (3, 2), (2, 1), (46, 25)]:
                # Vérifier ((2*e0 + 1)^3)^den <= C_pow * q_min^(num * e0) ou (2*e0 + 1)^3 <= C * q_min^(floor ou exact)
                # Ici calculons max_{e0 >= e_start} (2*e0+1)^(3*den) / q_min^(num*e0)
                mx = Fraction(0)
                mx_e = e_start
                for e0 in range(e_start, 200):
                    val = Fraction((2 * e0 + 1) ** (3 * den), q_min ** (num * e0))
                    if val > mx:
                        mx = val
                        mx_e = e0
                C_int = (mx.numerator + mx.denominator - 1) // mx.denominator
                # Vérifier aussi à partir de quel e0 on a (2e0 + 1)^(3*den) <= q_min^(num * e0) (C = 1)
                e_c1 = None
                for e0 in range(e_start, 200):
                    if all((2 * t + 1) ** (3 * den) <= q_min ** (num * t) for t in range(e0, 250)):
                        e_c1 = e0
                        break
                print(
                    f"  q_min={q_min:2d}, e0>={e_start}, c={num}/{den}: "
                    f"(2e0+1)^{3*den} <= C * {q_min}^({num}*e0) avec C_min={C_int} (max à e0={mx_e}), C=1 dès e0>={e_c1}"
                )


# ==============================================================================
# TEST 6 : Pont Nielsen 3^omega(v) <= v, hResC_alpha_ge5 & filtre descartesSpoof
# ==============================================================================
def test_6_nielsen_and_descartes_spoof() -> None:
    section("TEST 6 — Pont Nielsen 3^omega(v) <= v & filtre anti-spoof sur descartesSpoof")

    # 6a) 3^omega(v) <= v pour tous impairs 1 <= v <= 10000
    eq_cases = []
    min_slack = None
    for v in range(1, 10001, 2):
        w = omega_int(v)
        lhs = 3 ** w
        assert lhs <= v, f"Counterexample at v={v}: 3^{w} = {lhs} > {v}"
        if lhs == v:
            eq_cases.append((v, w))
        slack = v - lhs
        if min_slack is None or slack < min_slack[0]:
            min_slack = (slack, v, w)
    print(f"[OK] 3 ^ omega(v) <= v vérifié pour TOUS les 5000 impairs 1 <= v <= 10000.")
    print(f"     Cas d'égalité exacte : {eq_cases} (et pour v=2 pair : 3^1 = 3 > 2, donc Odd indispensable !)")
    print(f"     Preuve universelle ℕ : ∀ q ∈ v.primeFactors, 3 <= q => 3^omega(v) <= rad(v) <= v.")

    # 6b) Test sur descartesSpoof
    print("\n--- Audit complet de TOUS les candidats T9 sur descartesSpoof ---")
    p_spoof = 22021
    m_spoof = 3003
    N_spoof = p_spoof * (m_spoof ** 2)
    s_spoof = 91
    u_spoof = 3
    v_spoof = 11
    d_spoof = s_spoof * (u_spoof ** 2)

    assert N_spoof == 198585576189
    assert m_spoof == s_spoof * u_spoof * v_spoof
    assert d_spoof == 819
    assert p_spoof + 1 == 2 * s_spoof * (v_spoof ** 2)
    assert sigma_int(m_spoof ** 2) == p_spoof * d_spoof

    print(f"  N = {N_spoof} = {p_spoof} * {m_spoof}^2")
    print(f"  p_spoof = {p_spoof} = {sp.factorint(p_spoof)} (NON PREMIER !)")
    print(f"  m = {m_spoof} = {sp.factorint(m_spoof)}, rad(m) = {radical_int(m_spoof)}, omega(m) = {omega_int(m_spoof)}")
    print(f"  d = {d_spoof} = {sp.factorint(d_spoof)}, rad(d) = {radical_int(d_spoof)}, omega(d) = {omega_int(d_spoof)}")
    print(f"  s = {s_spoof} = {sp.factorint(s_spoof)}, u = {u_spoof}, v = {v_spoof}, omega(v) = {omega_int(v_spoof)}")
    print(f"  sigma(m^2) = {sigma_int(m_spoof**2)} == p_spoof * d = {p_spoof * d_spoof}")
    print(f"  vrai omega(N) = {omega_int(N_spoof)} (formel = 5 si 22021 premier)")

    checks = [
        ("Odd d ∧ 3 <= omega(d) ∧ ¬(105 | d)",
         d_spoof % 2 == 1 and omega_int(d_spoof) >= 3 and d_spoof % 105 != 0,
         "VRAI sur spoof (hypothèse pure ℕ)"),
        ("11 <= max(d.primeFactors) ∧ 165 <= rad(d)",
         max(sp.factorint(d_spoof)) >= 11 and radical_int(d_spoof) >= 165,
         f"VRAI sur spoof (max={max(sp.factorint(d_spoof))}, rad={radical_int(d_spoof)}) — OK car lemme purement ℕ sur d"),
        ("3 ^ omega(v) <= v",
         3 ** omega_int(v_spoof) <= v_spoof,
         f"VRAI sur spoof (3^1 = 3 <= 11) — OK car lemme purement ℕ sur Odd v"),
        ("omega(N) <= 1 + omega(d) + omega(v) [VRAI N]",
         omega_int(N_spoof) <= 1 + omega_int(d_spoof) + omega_int(v_spoof),
         f"FAUX sur vrai N ({omega_int(N_spoof)} > 1 + {omega_int(d_spoof)} + {omega_int(v_spoof)} = 5) — BLOQUÉ par ¬Prime 22021 !"),
        ("omega(N) >= 6 [formel]",
         False,
         "FAUX formellement (omega_formel = 5 < 6, omega(m) = 4 < 5) — BLOQUÉ par kuhnel_omega_ge_six !"),
        ("15 * rad(m) <= m",
         15 * radical_int(m_spoof) <= m_spoof,
         f"FAUX sur spoof (15*{radical_int(m_spoof)}={15*radical_int(m_spoof)} > {m_spoof}) — BLOQUÉ par fifteen_mul_radical_m_le !"),
        ("984555 <= m",
         984555 <= m_spoof,
         f"FAUX sur spoof ({m_spoof} < 984555) — BLOQUÉ par m_ge_984555 !"),
        ("1969111 <= d (pour p < m)",
         1969111 <= d_spoof,
         f"FAUX sur spoof ({d_spoof} < 1969111 et d'ailleurs p_spoof=22021 > m=3003) !"),
        ("10^17 <= N",
         10 ** 17 <= N_spoof,
         f"FAUX sur spoof ({N_spoof} < 10^17) — BLOQUÉ par no_odd_perfect_below_10_pow_17 !"),
        ("∃ q0 | m, p_spoof | sigma(q0^(2*e0))",
         any(sigma_prime_pow(q, 2 * e) % p_spoof == 0 for q, e in sp.factorint(m_spoof).items()),
         "FAUX sur spoof (22021 = 19^2*61 réparti entre sigma(7^2)=3*19, sigma(11^2)=7*19, sigma(13^2)=3*61) !"),
        ("hResC_alpha_ge5 : 5 <= alpha",
         False,
         "HORS CHAMP (alpha_spoof = 1 < 5) !"),
    ]
    for name, val, msg in checks:
        print(f"  - {name:46s} : {str(val):5s} | {msg}")

    # Vérification bornes hResC_alpha_ge5 : couplage alpha >= 5, s <= S -> v borné -> omega(v) borné -> Nielsen
    print("\n--- Vérification symbolique pont Nielsen sur hResC_alpha_ge5 (5 <= alpha, p^alpha < m) ---")
    # Rappel ResidualLocksTight.lean :
    #   alpha >= 5 => X^(3/5 - 9*eps/5) < K(eps)^2 * s^(1 + eps)  et  (2*v)^4 < max(K(1/24), 1)^4 * X
    # Avec eps = 1/6 : X^(3/5 - 9/30) = X^(3/10) < K(1/6)^2 * s^(7/6)
    # => X^9 < K(1/6)^60 * s^35
    # Et 16*v^4 < M^4 * X => (2*v)^36 < M^36 * X^9 < M^36 * K(1/6)^60 * s^35 !
    exp_X = Fraction(3, 5) - Fraction(9, 5) * Fraction(1, 6)
    assert exp_X == Fraction(3, 10)
    assert exp_X * 30 == 9
    assert (1 + Fraction(1, 6)) * 30 == 35
    print(f"  À eps = 1/6 : X^({exp_X}) < K(1/6)^2 * s^(7/6) => X^9 < K(1/6)^60 * s^35")
    print("  Couplé à (2*v)^4 < M^4 * X (M = max(K(1/24), 1)) :")
    print("    (2*v)^36 < M^36 * K(1/6)^60 * s^35")
    print("  Et via 3^omega(v) <= v => (3^omega(v))^36 < (1/2^36) * M^36 * K(1/6)^60 * s^35")
    print("  => Si s <= S ET omega(d) <= K_d (sans même borner rad(d) !), alors omega(v) est borné,")
    print("     donc omega(n) <= 1 + omega(d) + omega(v) est borné, donc n < 2^(4^omega(n)) (Nielsen) est FINI !")
    print("  (Vérification exposants : 3/10 * 30 = 9, 7/6 * 30 = 35, 4 * 9 = 36 — 100% EXACTS !)")


if __name__ == "__main__":
    test_1_rad_m0_and_m0()
    test_2_rad_d_and_3_5_11()
    test_3_q0_dvd_g_plus_one()
    test_4_lte_decomposition()
    test_5_abc_exponents()
    test_6_nielsen_and_descartes_spoof()
    print("\n" + "=" * 80)
    print("FIN DES 6 SUITES DE TESTS EXACTES T9.")
    print("=" * 80)
