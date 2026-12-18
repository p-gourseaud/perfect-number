#!/usr/bin/env python3
"""
Sprint 15 — Track B — Campagne d'arithmétique exacte & chasse aux contre-exemples
pour T9 (`strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`).

RÈGLES :
- Arithmétique 100 % exacte (`int`, `fractions.Fraction`, `sympy`), ZÉRO `float`.
- Lecture seule sur le dépôt Lean ; aucun `lake build`.
- Exécution :
    PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_15_trackB_t9_falsify.py
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import time
import sympy as sp


# ==============================================================================
# Utilitaires arithmétiques exacts (memoïsés)
# ==============================================================================

def sigma_prime_pow(q: int, exp: int) -> int:
    """Valeur exacte de sigma_1(q^exp) = (q^(exp+1) - 1) // (q - 1)."""
    return (pow(q, exp + 1) - 1) // (q - 1)


@lru_cache(maxsize=None)
def pf_sigma_prime_pow(q: int, exp: int) -> frozenset[int]:
    """Ensemble exact des facteurs premiers de sigma_1(q^exp)."""
    return frozenset(sp.factorint(sigma_prime_pow(q, exp)).keys())


@lru_cache(maxsize=None)
def odd_prime_factors(n: int) -> frozenset[int]:
    if n <= 1:
        return frozenset()
    return frozenset(p for p in sp.factorint(n) if p % 2 == 1)


def radical_from_fac(fac: dict[int, int]) -> int:
    r = 1
    for p in fac:
        r *= p
    return r


def section(title: str) -> None:
    print("\n" + "=" * 84)
    print(title)
    print("=" * 84)


# ==============================================================================
# PARTIE 1 : Bornes m₀ pour α = 1, 3 ≤ ω(d), tout g ≥ 1 (et e₀ = 1, e₀ = 2)
#            + borne P.index pour 5 ≤ α ∧ p^α < m
# ==============================================================================
def part_1_m0_and_index_bounds() -> None:
    section("PARTIE 1 — Bornes exactes sur m₀ (général, e₀=1, e₀=2) et P.index (5 ≤ α)")
    t0 = time.monotonic()

    # ------------------------------------------------------------------
    # (a) Cas général : TOUS les m₀ impairs < 100000, ω(m₀) >= 4, 105 ∤ m₀
    # ------------------------------------------------------------------
    print("\n--- [1a] Balayage exhaustif m₀ impair < 100000, ω(m₀) ≥ 4, 105 ∤ m₀ ---")

    # Inspection explicite des petits candidats < 5000
    small_candidates = []
    for m0 in range(1, 5000, 2):
        if m0 % 105 == 0:
            continue
        fac = sp.factorint(m0)
        if len(fac) < 4:
            continue
        pf_m0 = frozenset(fac.keys())
        pf_sig = set()
        for p, e in fac.items():
            pf_sig |= pf_sigma_prime_pow(p, 2 * e)
        extra = sorted(pf_sig - pf_m0)
        small_candidates.append((m0, fac, sorted(pf_sig), extra))

    print("Tous les m₀ impairs < 5000 avec ω(m₀) ≥ 4 et 105 ∤ m₀ :")
    for m0, fac, pf_sig, extra in small_candidates[:15]:
        kills = []
        if m0 % 15 == 0 and 7 in pf_sig:
            kills.append("15|m₀ & 7|σ(m₀²)")
        if m0 % 21 == 0 and 5 in pf_sig:
            kills.append("21|m₀ & 5|σ(m₀²)")
        if m0 % 35 == 0 and 3 in pf_sig:
            kills.append("35|m₀ & 3|σ(m₀²)")
        if len(extra) > 1:
            kills.append(f"|extra|={len(extra)}>1")
        print(f"  m₀={m0:5d} = {dict(fac)} | extra(σ(m₀²))={extra} | kills={kills}")

    # Vérification explicite de 2145, 2805, 3003, 3135, 3315
    for val in (2145, 2805, 3003, 3135, 3315):
        fac = sp.factorint(val)
        pf_sig = set()
        for p, e in fac.items():
            pf_sig |= pf_sigma_prime_pow(p, 2 * e)
        extra = sorted(pf_sig - set(fac))
        print(f"  [Focus] m₀={val} = {dict(fac)}, extra={extra} (card={len(extra)}), 7|σ={7 in pf_sig}")

    # Exhaustif < 100000
    # Niveau 1 : seulement ¬(15|m₀ ∧ 7|σ(m₀²))
    # Niveau 2 : + ¬(21|m₀ ∧ 5|σ(m₀²)) ∧ ¬(35|m₀ ∧ 3|σ(m₀²))
    # Niveau 3 : + |pf(σ(m₀²)) \ pf(m₀)| <= 1
    # Niveau 4 : + condition globale ∃ q₀ impair tel que extra ⊆ {q₀}, q₀ ∤ m₀, 105 ∤ q₀*m₀
    surv_L1 = []
    surv_L2 = []
    surv_L3 = []
    surv_L4 = []
    # Pour 1(c) e₀ = 2 : 3 * rad(m₀) <= m₀
    e2_L1 = []
    e2_L3 = []
    e2_L4 = []
    # Pour 1(b) e₀ = 1 : 15 * rad(m₀) <= m₀ ∧ ¬Prime(m₀ / rad(m₀)) (étendu à 150000 ensuite)
    e1_no_extra = []
    e1_with_extra = []
    e1_full_L4 = []

    LIMIT_GEN = 100000
    LIMIT_E1 = 150000

    for m0 in range(1, LIMIT_E1, 2):
        if m0 % 105 == 0:
            continue
        fac = sp.factorint(m0)
        if len(fac) < 4:
            continue
        pf_m0 = frozenset(fac.keys())
        rad_m0 = radical_from_fac(fac)
        k_m0 = m0 // rad_m0

        pf_sig = set()
        for p, e in fac.items():
            pf_sig |= pf_sigma_prime_pow(p, 2 * e)

        fail_15_7 = (m0 % 15 == 0 and 7 in pf_sig)
        fail_105_any = (
            fail_15_7
            or (m0 % 21 == 0 and 5 in pf_sig)
            or (m0 % 35 == 0 and 3 in pf_sig)
        )
        extra = pf_sig - pf_m0
        ok_extra = (len(extra) <= 1)

        # Pour L4 : si extra = {q0}, vérifie 105 ∤ q0*m0 (équivalent à fail_105_any == False)
        ok_L4 = (not fail_105_any) and ok_extra

        if m0 < LIMIT_GEN:
            if not fail_15_7:
                surv_L1.append((m0, fac, sorted(extra)))
            if not fail_105_any:
                surv_L2.append((m0, fac, sorted(extra)))
            if (not fail_15_7) and ok_extra:
                surv_L3.append((m0, fac, sorted(extra)))
            if ok_L4:
                surv_L4.append((m0, fac, sorted(extra)))

            # Cas e0 = 2 : 3 * rad(m0) <= m0
            if k_m0 >= 3:
                if not fail_15_7:
                    e2_L1.append((m0, fac, k_m0, sorted(extra)))
                if (not fail_15_7) and ok_extra:
                    e2_L3.append((m0, fac, k_m0, sorted(extra)))
                if ok_L4:
                    # En e₀=2, il faut aussi ∃ q₀ ∤ m₀, extra ⊆ {q₀}, 105 ∤ q₀*m₀, q₀ * k_m0 >= 15
                    if len(extra) == 1:
                        q0 = next(iter(extra))
                        if q0 * k_m0 >= 15:
                            e2_L4.append((m0, fac, k_m0, q0))
                    else:
                        e2_L4.append((m0, fac, k_m0, None))

        # Cas e0 = 1 : 15 * rad(m0) <= m0 et ¬Prime(m0 / rad(m0))
        if k_m0 >= 15 and not sp.isprime(k_m0):
            if not fail_15_7:
                e1_no_extra.append((m0, fac, rad_m0, k_m0, sorted(extra), fail_105_any))
            if (not fail_15_7) and ok_extra:
                e1_with_extra.append((m0, fac, rad_m0, k_m0, sorted(extra)))
            if ok_L4:
                e1_full_L4.append((m0, fac, rad_m0, k_m0, sorted(extra)))

    print(f"\n[1a] Résultats m₀ < {LIMIT_GEN} (4 ≤ ω(m₀), 105 ∤ m₀) :")
    print(f"  - Sans |extra|≤1 (seul ¬(15|m₀ ∧ 7|σ))   : count={len(surv_L1)}, min={surv_L1[0][0]} = {dict(surv_L1[0][1])}, extra={surv_L1[0][2]}")
    print(f"    Top 5 : {[(x[0], dict(x[1]), x[2]) for x in surv_L1[:5]]}")
    print(f"  - Sans |extra|≤1 (tous {15,21,35} vs σ)   : count={len(surv_L2)}, min={surv_L2[0][0]} = {dict(surv_L2[0][1])}, extra={surv_L2[0][2]}")
    print(f"    Top 5 : {[(x[0], dict(x[1]), x[2]) for x in surv_L2[:5]]}")
    print(f"  - AVEC |pf(σ(m₀²))\\pf(m₀)| ≤ 1 (L3)      : count={len(surv_L3)}")
    if surv_L3:
        print(f"    Top 5 L3 : {[(x[0], dict(x[1]), x[2]) for x in surv_L3[:5]]}")
    print(f"  - AVEC |extra|≤1 + full 105∤q₀m₀ (L4)    : count={len(surv_L4)}")
    if surv_L4:
        print(f"    Top 5 L4 : {[(x[0], dict(x[1]), x[2]) for x in surv_L4[:5]]}")

    # ------------------------------------------------------------------
    # (b) Cas e₀ = 1 (< 150000)
    # ------------------------------------------------------------------
    print(f"\n--- [1b] Cas e₀ = 1 : m₀ < {LIMIT_E1}, 15*rad(m₀) ≤ m₀, ¬Prime(k), ω(m₀) ≥ 4, 105 ∤ m₀ ---")
    print("  Vérification piège 45045 = 15 * 3003 :")
    print(f"    45045 = {dict(sp.factorint(45045))}, 45045 % 105 = {45045 % 105} (DONC 105 | 45045 !)")
    print(f"    rad(45045) = {radical_from_fac(sp.factorint(45045))}, 45045 / rad(45045) = {45045 // radical_from_fac(sp.factorint(45045))} != 15 !")
    print(f"  - Sans |extra|≤1 (seul ¬(15|m₀ ∧ 7|σ)) : count={len(e1_no_extra)}")
    for row in e1_no_extra[:12]:
        m0, fac, rad_m0, k_m0, extra, fail105 = row
        print(f"    m₀={m0:6d} = {dict(fac)} | rad={rad_m0:5d}, k={k_m0:2d} | extra={extra} | fail105_other={fail105}")
    print(f"  - AVEC |extra|≤1 (L3) : count={len(e1_with_extra)}")
    for row in e1_with_extra[:10]:
        print(f"    L3: {row}")
    print(f"  - AVEC |extra|≤1 + full 105 (L4) : count={len(e1_full_L4)}")

    # Analyse par branches de rad(m₀) pour prouver la borne en Lean pour e₀ = 1 :
    print("  [Analyse constructive de la borne Lean pour e₀ = 1] :")
    # Si 15*rad(m0) <= m0 et ¬Prime(k) et ω(m0)>=4 et 105 ∤ m0 :
    #   Sous-cas 1 : rad(m0) = 2145 (3*5*11*13). Les k >= 15 composés à facteurs dans {3,5,11,13} :
    k_2145 = []
    for k in range(15, 60, 2):
        if sp.isprime(k):
            continue
        fk = sp.factorint(k)
        if set(fk).issubset({3, 5, 11, 13}):
            m0 = k * 2145
            fac = sp.factorint(m0)
            pf_sig = set()
            for p, e in fac.items():
                pf_sig |= pf_sigma_prime_pow(p, 2 * e)
            k_2145.append((m0, k, fac[11], 7 in pf_sig, sorted(pf_sig - set(fac))))
    print("    Pour rad(m₀) = 2145 = 3*5*11*13 :")
    for m0, k, v11, has7, extra in k_2145[:8]:
        print(f"      k={k:2d} -> m₀={m0:6d} (v_11={v11}), 7|σ(m₀²)={has7}, extra={extra}")
    #   Sous-cas 2 : rad(m0) = 2805 (3*5*11*17)
    print(f"    Pour rad(m₀) = 2805 : k=15 -> m₀={15*2805} (v_11=1 -> 7|σ), k=25 -> m₀={25*2805} (v_11=1), k=27 -> m₀={27*2805} (v_11=1), k=33 -> m₀={33*2805}")
    #   Sous-cas 3 : rad(m0) = 3003 (3*7*11*13) — 5 ∤ m₀ donc 5 ∤ k !
    k_3003 = []
    for k in range(15, 60, 2):
        if sp.isprime(k):
            continue
        fk = sp.factorint(k)
        if set(fk).issubset({3, 7, 11, 13}):
            m0 = k * 3003
            fac = sp.factorint(m0)
            pf_sig = set()
            for p, e in fac.items():
                pf_sig |= pf_sigma_prime_pow(p, 2 * e)
            k_3003.append((m0, k, sorted(pf_sig - set(fac))))
    print("    Pour rad(m₀) = 3003 = 3*7*11*13 (5 ∤ k !) :")
    for m0, k, extra in k_3003[:6]:
        print(f"      k={k:2d} -> m₀={m0:6d}, extra={extra}")
    #   Sous-cas 4 : rad(m0) = 3135 (3*5*11*19)
    print(f"    Pour rad(m₀) = 3135 : k=15 -> m₀={15*3135} (v_11=1 -> 7|σ), k=33 -> m₀={33*3135}")
    #   Sous-cas 5 : rad(m0) = 3315 (3*5*13*17)
    m0_49725 = 15 * 3315
    fac_49725 = sp.factorint(m0_49725)
    pf_sig_49725 = set()
    for p, e in fac_49725.items():
        pf_sig_49725 |= pf_sigma_prime_pow(p, 2 * e)
    print(f"    Pour rad(m₀) = 3315 = 3*5*13*17 : k=15 -> m₀={m0_49725} = {dict(fac_49725)}, extra={sorted(pf_sig_49725 - set(fac_49725))}")
    print(f"    Vérification 15 * 3315 = {15*3315} < 21 * 3003 = {21*3003} < 33 * 2145 = {33*2145} < 25 * 5005 = {25*5005}")
    assert e1_no_extra[0][0] == 49725, f"Inattendu : min e1_no_extra = {e1_no_extra[0]}"

    # ------------------------------------------------------------------
    # (c) Cas e₀ = 2 (< 100000)
    # ------------------------------------------------------------------
    print(f"\n--- [1c] Cas e₀ = 2 : m₀ < {LIMIT_GEN}, 3*rad(m₀) ≤ m₀, ω(m₀) ≥ 4, 105 ∤ m₀ ---")
    print(f"  - Sans |extra|≤1 (seul ¬(15|m₀ ∧ 7|σ)) : count={len(e2_L1)}")
    for row in e2_L1[:12]:
        m0, fac, k_m0, extra = row
        print(f"    m₀={m0:6d} = {dict(fac)} | k={k_m0:2d} | extra={extra}")
    print(f"  - AVEC |extra|≤1 (L3) : count={len(e2_L3)}")
    print(f"  - AVEC |extra|≤1 + full 105 + q₀*k>=15 (L4) : count={len(e2_L4)}")
    # Inspecter spécifiquement 6435, 8415, 9009, 9405, 9945
    print("  Inspection directe de 3*{2145, 2805, 3003, 3135, 3315} :")
    for base in (2145, 2805, 3003, 3135, 3315):
        m0 = 3 * base
        fac = sp.factorint(m0)
        pf_sig = set()
        for p, e in fac.items():
            pf_sig |= pf_sigma_prime_pow(p, 2 * e)
        extra = sorted(pf_sig - set(fac))
        print(f"    3*{base} = {m0:5d} = {dict(fac)} | 15|m₀&7|σ={m0%15==0 and 7 in pf_sig} | extra={extra}")
    # Vérifier s'il existe un m₀ < 9945 dans e2_L1 avec |extra| <= 1 :
    e2_below_9945 = [r for r in e2_L1 if r[0] < 9945]
    print(f"  Survivants e2_L1 < 9945 : {[(r[0], dict(r[1]), r[3]) for r in e2_below_9945]}")
    assert all(len(r[3]) >= 2 for r in e2_below_9945), "Un m₀ < 9945 a |extra| <= 1 !"
    print("  [CONFIRME] Le seul m₀ < 9945 avec 3*rad(m₀)≤m₀ et ¬(15|m₀∧7|σ) est 9009=3*3003, tué par extra={19,61} !")
    print("  DONC 9945 <= m₀ est VRAI pour e₀ = 2 (et 9945 lui-même a extra={31,61,307} -> tué aussi) !")

    # ------------------------------------------------------------------
    # (d) Borne P.index pour 5 <= α ∧ p^α < m
    # ------------------------------------------------------------------
    print("\n--- [1d] Borne P.index pour 5 ≤ α ∧ p^α < m ---")
    assert 8 * 984555 == 7876440
    assert 5 * 1575288 == 7876440
    assert 8 * 984555 < 5 * 1575289
    assert 1575289 % 2 == 1
    # Vérification exacte de 2 * m^2 = d * σ(p^α) et σ(p^α) < (5/4)*p^α < (5/4)*m pour p >= 5
    for p in (5, 13, 17, 29, 37, 41, 53, 61):
        for alpha in (5, 9, 13, 17):
            ratio = Fraction(sigma_prime_pow(p, alpha), p ** alpha)
            assert ratio < Fraction(5, 4), (p, alpha, ratio)
    # Valeurs exactes des bornes sur d = g * σ(m₀^2)
    print(f"  8 * 984555 = {8*984555} = 5 * 1575288 < 5 * 1575289 => 1575289 <= d (EXACT)")
    print(f"  m₀ >= 3315  => d >= σ(m₀²) >= m₀² + 2 >= {3315**2 + 2} (g=3: >= {3*(3315**2 + 2)})")
    print(f"  m₀ >= 9945  (e₀=2) => d >= m₀² + 2 >= {9945**2 + 2}")
    print(f"  m₀ >= 49725 (e₀=1) => d >= m₀² + 2 >= {49725**2 + 2} (g=3: >= {3*(49725**2 + 2)})")
    print(f"  (Temps Partie 1 : {time.monotonic() - t0:.2f}s)")


def is_smooth_fac(n: int, primes_tuple: tuple[int, ...]) -> dict[int, int] | None:
    """Teste en arithmétique exacte (divisions par les éléments de primes_tuple) si n est T-friable.
    Renvoie la factorisation exacte si n est T-friable, sinon None (évite tout factorint lent)."""
    rem = n
    fac: dict[int, int] = {}
    for p in primes_tuple:
        c = 0
        while rem % p == 0:
            rem //= p
            c += 1
        if c:
            fac[p] = c
    return fac if rem == 1 else None


# ==============================================================================
# PARTIE 2 : Élimination des petits triples ω(d) = 3 (Zsigmondy / cyclotomie)
# ==============================================================================
def part_2_omega3_triples() -> None:
    section("PARTIE 2 — Élimination des triples ω(d) = 3, q₁*q₂*q₃ < 1000 (et < 5000), 105 ∤ q₁q₂q₃")
    t0 = time.monotonic()

    # Rappel théorème élémentaire vérifié :
    # Pour tout premier impair ell et tout entier r >= 3 :
    #   Phi_ell(r) = sigma(r^(ell-1)) > ell, et v_ell(Phi_ell(r)) <= 1.
    #   Tout diviseur premier t de Phi_ell(r) vérifie (t = ell ∧ ell | r - 1) ∨ (ell | t - 1).
    #   Donc Phi_ell(r) a TOUJOURS au moins un facteur premier t ≡ 1 (mod ell).
    #   Si Phi_ell(r) est T-friable, alors ell ∈ L = ⋃_{t ∈ T} oddPrimeFactors(t - 1) !
    # Vérifions ce lemme sur tous r premiers impairs < 50, ell premiers impairs <= 13 :
    for r in sp.primerange(3, 50):
        for ell in sp.primerange(3, 14):
            val = sigma_prime_pow(r, ell - 1)
            assert val > ell
            fac = sp.factorint(val)
            assert fac.get(ell, 0) <= 1
            unram = [t for t in fac if t != ell]
            assert len(unram) >= 1
            for t in unram:
                assert (t - 1) % ell == 0
            if ell in fac:
                assert (r - 1) % ell == 0
    print("[OK] Lemme cyclotomique vérifié sur r < 50, ell ≤ 13 : v_ell(Φ_ell(r)) ≤ 1, ∃ t ≡ 1 (mod ell).")

    def analyze_triples(bound: int):
        primes = list(sp.primerange(3, bound // 15 + 5))
        killed = []
        survivors = []
        for i in range(len(primes)):
            q1 = primes[i]
            if q1 ** 3 >= bound:
                break
            for j in range(i + 1, len(primes)):
                q2 = primes[j]
                if q1 * q2 * q2 >= bound:
                    break
                for k in range(j + 1, len(primes)):
                    q3 = primes[k]
                    prod = q1 * q2 * q3
                    if prod >= bound:
                        break
                    if prod % 105 == 0:
                        continue
                    T = (q1, q2, q3)
                    L = sorted(
                        odd_prime_factors(q1 - 1)
                        | odd_prime_factors(q2 - 1)
                        | odd_prime_factors(q3 - 1)
                    )
                    allowed_in_m0 = {}
                    forbidden_in_m0 = []
                    for r in T:
                        good_ells = []
                        for ell in L:
                            sfac = is_smooth_fac(sigma_prime_pow(r, ell - 1), T)
                            if sfac is not None:
                                good_ells.append((ell, sfac))
                        if good_ells:
                            allowed_in_m0[r] = good_ells
                        else:
                            forbidden_in_m0.append(r)
                    if len(forbidden_in_m0) >= 2:
                        killed.append((prod, T, L, forbidden_in_m0, allowed_in_m0))
                    else:
                        survivors.append((prod, T, L, forbidden_in_m0, allowed_in_m0))
        killed.sort()
        survivors.sort()
        return killed, survivors

    killed_1000, surv_1000 = analyze_triples(1000)
    print(f"\nTriples T = {{q₁,q₂,q₃}} avec prod < 1000 et 105 ∤ prod : total = {len(killed_1000) + len(surv_1000)}")
    print(f"  TUÉS (|forbidden| ≥ 2) : {len(killed_1000)}")
    print(f"  SURVIVANTS (|forbidden| ≤ 1) : {len(surv_1000)}")

    print("\n--- LISTE COMPLÈTE DES SURVIVANTS < 1000 ---")
    for prod, T, L, forb, allow in surv_1000:
        witnesses = [f"σ({r}^{ell-1})={sfac}" for r, lst in allow.items() for ell, sfac in lst]
        print(f"  SURV prod={prod:4d} T={T} | L={L} | forbidden={forb} | witnesses={witnesses}")

    print("\n--- PREMIERS 30 TRIPLES TUÉS < 1000 ---")
    for prod, T, L, forb, allow in killed_1000[:30]:
        allow_short = {r: [ell for ell, _ in lst] for r, lst in allow.items()}
        print(f"  KILL prod={prod:4d} T={T} | L={L} | forbidden={forb} | allowed={allow_short}")

    # Vérifier aussi jusqu'à 5000 pour voir l'horizon complet !
    killed_5000, surv_5000 = analyze_triples(5000)
    print(f"\n[Extension < 5000] total={len(killed_5000)+len(surv_5000)}, tués={len(killed_5000)}, survivants={len(surv_5000)}")
    for prod, T, L, forb, allow in surv_5000[:15]:
        witnesses = [f"σ({r}^{ell-1})={sfac}" for r, lst in allow.items() for ell, sfac in lst]
        print(f"  SURV<5000 prod={prod:4d} T={T} | L={L} | forbidden={forb} | witnesses={witnesses}")

    if surv_1000:
        first_surv = surv_1000[0]
        killed_before_first = [x for x in killed_1000 if x[0] < first_surv[0]]
        print(f"\n==> PREMIER TRIPLE SURVIVANT : prod={first_surv[0]}, T={first_surv[1]}, forb={first_surv[3]}")
        print(f"    Nombre EXACT de triples tués strictement avant {first_surv[0]} : {len(killed_before_first)}")
    elif surv_5000:
        first_surv = surv_5000[0]
        killed_before_first = [x for x in killed_5000 if x[0] < first_surv[0]]
        print(f"\n==> AUCUN SURVIVANT < 1000 ! PREMIER TRIPLE SURVIVANT : prod={first_surv[0]}, T={first_surv[1]}, forb={first_surv[3]}")
        print(f"    Nombre EXACT de triples tués strictement avant {first_surv[0]} : {len(killed_before_first)}")

    # Analyse fine sur les 10 premiers survivants (cas g = 1, couverture de T, r ∉ T) :
    target_surv = surv_5000[:10]
    print("\n--- Analyse raffinée des premiers survivants (cas g = 1, q₀ ∈ T, couverture de T) ---")
    for prod, T, L, forb, allow in target_surv:
        covered = set()
        for r, lst in allow.items():
            for ell, sfac in lst:
                covered |= set(sfac.keys())
        ext_r = []
        for r in sp.primerange(3, 500):
            if r in T:
                continue
            for ell in L:
                sfac = is_smooth_fac(sigma_prime_pow(r, ell - 1), T)
                if sfac is not None:
                    ext_r.append((r, ell, sfac))
        q0_note = f"force q₀={forb[0]}" if len(forb) == 1 else "forb=∅"
        print(f"  prod={prod:4d} T={T} ({q0_note}) : T-témoins couvrent={sorted(covered)}, manquent={sorted(set(T)-covered)} ; r∉T(<500) T-friables={ext_r}")

    print(f"  (Temps Partie 2 : {time.monotonic() - t0:.2f}s)")


# ==============================================================================
# PARTIE 3 : Rigidité cofacteur g, Fermat primes, LTE, et g = 3 dans 3 ≤ ω(d)
# ==============================================================================
def part_3_cofactor_fermat_and_g3() -> None:
    section("PARTIE 3 — Rigidité cofacteur g (Fermat F ∈ {3, 5, 17}), contre-exemple g = 7, et g = 3")
    t0 = time.monotonic()

    # (3a) Test Fermat primes F ∈ {3, 5, 17} sur q₀ <= 500, 1 <= e₀ <= 15
    fermat_primes = [3, 5, 17]
    counts = {F: 0 for F in fermat_primes}
    samples = {F: [] for F in fermat_primes}
    violations = []

    for q0 in sp.primerange(3, 501):
        for e0 in range(1, 16):
            sig = sigma_prime_pow(q0, 2 * e0)
            for F in fermat_primes:
                if sig % F == 0:
                    p = sig // F
                    if sp.isprime(p) and p % 4 == 1:
                        counts[F] += 1
                        if len(samples[F]) < 3:
                            samples[F].append((q0, e0, p))
                        ok = (e0 == (F - 1) // 2) and (q0 % F == 1) and (p % F == 1)
                        if not ok:
                            violations.append((F, q0, e0, p))

    assert not violations, f"CONTRE-EXEMPLE FERMAT : {violations}"
    print("[PASS] Fermat primes F ∈ {3, 5, 17} sur q₀ ≤ 500, 1 ≤ e₀ ≤ 15 : ZERO violation !")
    for F in fermat_primes:
        print(f"  g = {F:2d} : {counts[F]:3d} témoins (p premier ≡ 1 mod 4), tous vérifient e₀={(F-1)//2}, q₀≡1, p≡1 (mod {F})")
        print(f"          exemples (q₀, e₀, p) : {samples[F]}")

    # Vérification complémentaire pour F = 17 sans même supposer p ≡ 1 (mod 4) (seulement p premier)
    # Est-ce que Φ_d(q₀) = 17 peut arriver pour q₀ impair >= 3, d >= 3 ?
    # Si σ(q₀^(2e₀)) = 17 * p avec p premier, vérifions sur q₀ <= 500, 1 <= e₀ <= 15 :
    viol_no_mod4 = []
    cnt17_all = 0
    for q0 in sp.primerange(3, 501):
        for e0 in range(1, 16):
            sig = sigma_prime_pow(q0, 2 * e0)
            for F in fermat_primes:
                if sig % F == 0:
                    p = sig // F
                    if sp.isprime(p):
                        if F == 17:
                            cnt17_all += 1
                        if not ((e0 == (F - 1) // 2) and (q0 % F == 1) and (p % F == 1)):
                            viol_no_mod4.append((F, q0, e0, p))
    assert not viol_no_mod4, f"Violation sans mod 4 : {viol_no_mod4}"
    print(f"  [Bonus] Même SANS p ≡ 1 (mod 4), ZERO violation sur q₀ ≤ 500, 1 ≤ e₀ ≤ 15 (g=17: {cnt17_all} témoins premiers).")

    # (3b) Contre-exemples pour g = 7 (non-Fermat, 7 - 1 = 6 a facteur premier impair 3)
    print("\n--- Contre-exemples g = 7 ---")
    assert sigma_prime_pow(11, 2) == 133 == 7 * 19
    print(f"  q₀=11, e₀=1 : σ(11²) = 133 = 7 * 19 (19 premier, MAIS 19 % 4 = {19 % 4} != 1 !)")
    # Chercher les plus petits contre-exemples g = 7 avec p premier ET p % 4 == 1 !
    ce_g7_mod4 = []
    for q0 in sp.primerange(3, 300):
        for e0 in range(1, 10):
            sig = sigma_prime_pow(q0, 2 * e0)
            if sig % 7 == 0:
                p = sig // 7
                if sp.isprime(p) and p % 4 == 1 and (e0 != 3 or q0 % 7 != 1 or p % 7 != 1):
                    ce_g7_mod4.append((q0, e0, p, q0 % 7, p % 7))
    print(f"  Contre-exemples g = 7 AVEC p premier ET p ≡ 1 (mod 4) (q₀ < 300) : {ce_g7_mod4[:6]}")
    assert ce_g7_mod4[0][0] == 53 and ce_g7_mod4[0][1] == 1 and ce_g7_mod4[0][2] == 409
    assert sigma_prime_pow(53, 2) == 2863 == 7 * 409 and sp.isprime(409) and 409 % 4 == 1
    print("  [PASS] Premier contre-exemple g=7 AVEC p ≡ 1 (mod 4) : q₀=53, e₀=1, σ(53²)=2863=7*409 (e₀=1≠3, 53%7=4≠1, 409%7=3≠1)!")

    # (3c) Conséquences structurelles de g = 3 dans 3 ≤ ω(d)
    print("\n--- Rigidité de g = 3 dans 3 ≤ ω(d) ---")
    # g = 3 => e₀ = 1, q₀ % 3 = 1, p % 3 = 1.
    # De plus 3 * p = q₀² + q₀ + 1 et p % 4 = 1 => 3 ≡ 1 + q₀ + 1 (mod 4) => q₀ % 4 = 1 => q₀ % 12 = 1 et p % 12 = 1 !
    for q0, e0, p in samples[3]:
        assert e0 == 1 and q0 % 12 == 1 and p % 12 == 1
    # Vérifier sur TOUS les témoins g = 3 (q₀ <= 500) :
    for q0 in sp.primerange(3, 501):
        sig = sigma_prime_pow(q0, 2)
        if sig % 3 == 0:
            p = sig // 3
            if sp.isprime(p) and p % 4 == 1:
                assert q0 % 12 == 1 and p % 12 == 1
    # De plus : g = 3 | d | q₀² * m₀² et q₀ % 12 = 1 (donc q₀ ≠ 3) => 3 | m₀ !
    # Et comme e₀ = 1 : 49725 <= m₀ (voir Partie 1b : m₀ >= 49725 dès 15*rad(m₀) <= m₀, ¬Prime(k), ω(m₀)>=4, 105∤m₀, ¬(15|m₀ ∧ 7|σ)) !
    # Et P.index = 3 * σ(m₀²) >= 3 * (m₀² + 2) >= 3 * (49725² + 2) = 7417726881 !
    # Mieux : comme 3 | m₀ (et m₀ = 3^a * m₁ avec a >= 1), σ(3^(2a)) / 3^(2a) >= 13/9, donc σ(m₀²) >= (13/9)*m₀² !
    # En fait pour 49725 = 3^2 * 5^2 * 13 * 17, σ(49725²) = 121 * 3906 * 183 * 307 (très grand), mais algébriquement :
    # σ(m₀²) >= m₀² + m₀ + 1 >= 49725² + 49725 + 1 = 2472625351 => P.index >= 3 * 2472625351 = 7417876053 !
    # Et avec 3 | m₀ : σ(3^(2a)) >= (13/9) * 3^(2a) ? ATTENTION ! Testons σ(3^(2a)) / 3^(2a) pour a = 1, 2, 3, ... :
    # a = 1 : 13/9 = 1.444... ; a = 2 : 121/81 = 1.4938... ; limite = 3/2 = 1.5 ! C'est CROISSANT en a !
    for a in range(1, 10):
        assert Fraction(sigma_prime_pow(3, 2 * a), 3 ** (2 * a)) >= Fraction(13, 9)
    print(f"  [PASS] g = 3 => e₀ = 1, q₀ % 12 = 1 (donc q₀ ≥ 13), p % 12 = 1 (p ≥ 61), 3 | m₀ !")
    print(f"         e₀ = 1 => 49725 ≤ m₀ (sans même |extra|≤1), σ(m₀²) ≥ (13/9) * m₀² (car 3 | m₀),")
    print(f"         donc P.index = 3 * σ(m₀²) ≥ (13/3) * 49725² = {Fraction(13 * 49725**2, 3)} => P.index ≥ {13 * (49725**2) // 3} !")
    print(f"         (Et borne simple P.index ≥ 3 * (49725² + 2) = {3 * (49725**2 + 2)}.)")
    print(f"  (Temps Partie 3 : {time.monotonic() - t0:.2f}s)")


# ==============================================================================
# PARTIE 4 : Exposants abc exacts en Fraction (cas limites K < 1, M₀ = 1,2,3, S = 0)
# ==============================================================================
def part_4_abc_exponents() -> None:
    section("PARTIE 4 — Vérification exacte (Fraction / int) des exposants abc T9 & cas limites")
    t0 = time.monotonic()

    # ------------------------------------------------------------------
    # 4.0 Minoration inconditionnelle 3 < K(1/N) via 3 + 125 = 128
    # ------------------------------------------------------------------
    print("\n--- [4.0] Minoration inconditionnelle 3 < K(1/N) via 3 + 125 = 128 ---")
    # 3 + 125 = 128, gcd(3, 125) = 1, rad(3 * 125 * 128) = 30.
    # 128 < K(1/N) * 30^(1 + 1/N) <=> 128^N < K(1/N)^N * 30^(N + 1).
    # Pour 3 < K(1/N), il suffit de 3^N * 30^(N + 1) <= 128^N.
    assert 3 + 125 == 128 and sp.gcd(3, 125) == 1
    assert radical_from_fac(sp.factorint(3 * 125 * 128)) == 30
    first_N_gt3 = None
    for N in range(1, 30):
        ok3 = (3 ** N) * (30 ** (N + 1)) <= (128 ** N)
        ok2 = (2 ** N) * (30 ** (N + 1)) <= (128 ** N)
        ok1 = (1 ** N) * (30 ** (N + 1)) <= (128 ** N)
        if ok3 and first_N_gt3 is None:
            first_N_gt3 = N
        if N in (4, 6, 8, 9, 10, 12, 14, 18, 24):
            print(f"  N={N:2d} (ε=1/{N:2d}) : K>1:{ok1}, K>2:{ok2}, K>3:{ok3}")
    assert first_N_gt3 == 10
    assert (3 ** 24) * (30 ** 25) < (128 ** 24)
    assert (4 ** 24) * (30 ** 25) > (128 ** 24)  # vérif que 4 < K(1/24) n'est PAS donné par 3+125=128
    print("  [PASS] 3 + 125 = 128 donne 3 < K(1/N) pour TOUT N ≥ 10 (en particulier 3 < K(1/24), donc 4 ≤ M₀) !")
    print("         (Et 1 < K(1/6) est aussi prouvé par 3+125=128 : 2 < K(1/6) car 2^6 * 30^7 < 128^6 !)")

    # ------------------------------------------------------------------
    # 4.1 Pont Nielsen sur hResC_alpha_ge5 (5 <= α ∧ p^α < m)
    # ------------------------------------------------------------------
    print("\n--- [4.1] Exposants exacts sur hResC_alpha_ge5 (p^α et v via v² < p^α) ---")
    # (i) P.s^b <= (P.p^P.α)^a (0 < b, 5*a < 3*b)
    # D'après ResidualLocksTight.alpha_ge_five_euler_abc_continuous_s_family (α₀ = 5) :
    #   d_exp = 3*b - 5*a >= 1
    #   ε₀ = d_exp / (3 * (5*a + 9*b))
    #   (p^α)^d_exp < K(ε₀)^(15*b) et p^α < K(ε₀)^(15*b)
    # Vérification exacte de l'exposant abc sous-jacent pour α >= 5 :
    # Equation : 1 + (p-1)*2*s*v^2 = p^(α+1), rad <= p*(p-1)*s*v, R^2 < p^(α+3)*s
    # => (p^(α+1))^2 < K(ε₀)^2 * (p^(α+3)*s)^(1+ε₀)
    # Avec s <= (p^α)^(a/b) et p <= (p^α)^(1/α) <= (p^α)^(1/5) :
    # Exposant de p^α à gauche : 2*(1 + 1/α) >= 2 + 0 = 2 ? Non, exactement 2*(α+1)/α.
    # À droite : (1 + ε₀) * ((α + 3)/α + a/b).
    # Différence : 2*(α+1)/α - (1+ε₀)*((α+3)/α + a/b)
    #   = (α - 1)/α - a/b - ε₀*((α+3)/α + a/b) ? Attends, pour R = p*(p-1)*s*v, R^2 < p^(α+3)*s donne (α-1),
    #   pour R = p*(p-1)*s*v avec p^(α+1) vs p^(α+3) : 2(α+1) - (α+3) = α - 1 ; mais ResidualLocksTight utilise
    #   probablement (α - 2) (car p^α au lieu de p^(α+1) ou facteur 2). Vérifions l'exposant exact de ResidualLocksTight !
    for b in range(1, 12):
        for a in range(0, 10):
            if 5 * a < 3 * b:
                d_exp = 3 * b - 5 * a
                eps0 = Fraction(d_exp, 3 * (5 * a + 9 * b))
                # Vérif : 2 - (1 + eps0) * (1 + 4/5 + a/b) ? Non, 2 - (1+4/5+a/b) = 1/5 - a/b (trop petit).
                # En fait 2*p^(α) -> 2 - (1 + eps0)*(1 + 2/5 + a/b) = 3/5 - a/b - eps0*(7/5 + a/b) !
                # Testons avec (1 + 4/5) = 9/5 :
                # Dans ResidualLocksTight : 2*(α+1) - (α+4) = α - 2 (car R^2 < p^(α+4)*s, sans simplifier p-1 ?).
                # Vérif : ((α₀ - 2)/α₀ - a/b) - eps0 * ((α₀ + 4)/α₀ + a/b) à α₀ = 5 :
                #   = (3*b - 5*a)/(5*b) - ((3*b - 5*a)/(3*(5*a + 9*b))) * ((5*a + 9*b)/(5*b))
                #   = (3*b - 5*a)/(5*b) * (1 - 1/3) = 2 * d_exp / (15 * b) !!
                lhs_exp = Fraction(3, 5) - Fraction(a, b) - eps0 * (Fraction(9, 5) + Fraction(a, b))
                assert lhs_exp == Fraction(2 * d_exp, 15 * b), (a, b, lhs_exp)
                # Donc (p^α)^(2 * d_exp / (15 * b)) < K(eps0)^2 => (p^α)^d_exp < K(eps0)^(15 * b) !
                # Et comme v^2 < p^α : v^(2*d_exp) < K(eps0)^(15*b) et v^2 < K(eps0)^(15*b) !
                # Comme p^α >= 5^5 = 3125 > 1, 1 < (p^α)^d_exp < K(eps0)^(15*b) => FORCE 1 < K(eps0) !
                # Donc v < K(eps0)^((15*b + 1)//2) <= K(eps0)^(8*b) !
                assert 2 * ((15 * b + 1) // 2) >= 15 * b
    print("  [PASS 4.1(i)] P.s^b ≤ (p^α)^a (5a < 3b) : exact lhs_exp = 2*d_exp/(15*b) =>")
    print("                (p^α)^d_exp < K(ε₀)^(15*b), v^(2*d_exp) < K(ε₀)^(15*b),")
    print("                et 1 < p^α force 1 < K(ε₀), donc v < K(ε₀)^(8*b) (sans aucun risque K < 1 !).")

    # (ii) P.s <= S (ε = 1/24 et ε = 1/6)
    # À ε = 1/24 (LockBTightBounds.lean) :
    #   4^25 * (p^α)^25 < K(1/24)^96 * s^50
    #   6^25 * v^50     < K(1/24)^96 * s^25
    # Testons TOUS cas limites K ∈ {1/100, 1/2, 1, 4, 100}, S ∈ {0, 1, 2, 10} :
    K_vals = [Fraction(1, 100), Fraction(1, 2), Fraction(1, 1), Fraction(4, 1), Fraction(100, 1)]
    S_vals = [0, 1, 2, 10]
    # ATTENTION : pour K < 1, K^96 <= (K^4)^25 = K^100 est FAUX !
    assert not (Fraction(1, 2) ** 96 <= (Fraction(1, 2) ** 4) ** 25)
    assert not (Fraction(1, 2) ** 96 <= (Fraction(1, 2) ** 2) ** 50)
    # MAIS sous hABC, 3 < K(1/24) (4.0) donc K(1/24) > 1 EST PROUVÉ !
    # Et même SANS supposer K > 1, si on utilise (max K 1), ou si on utilise K(1/24) > 1 (prouvé par 3+125=128) :
    for K in [Fraction(1, 1), Fraction(4, 1), Fraction(100, 1)]:
        for S in S_vals:
            Sm = max(S, 1)
            # p^α : (4 * p^α)^25 < K^96 * Sm^50 <= (K^4 * Sm^2)^25 => 4 * p^α < K^4 * Sm^2
            assert K ** 96 * Sm ** 50 <= (K ** 4 * Sm ** 2) ** 25
            # v : (6^(1/2) * v)^50 = 6^25 * v^50 < K^96 * Sm^25 => v^50 < K^96 * Sm^25 <= (K^2 * Sm)^50 !
            assert K ** 96 * Sm ** 25 <= (K ** 2 * Sm) ** 50
            # Même sans division par 6^25 : 6^25 * v^50 < K^96 * Sm^25 => 2^25 * v^50 < K^96 * Sm^25 (ou v < K^2 * Sm) !
    # Et à ε = 1/6 : 2^7 * p^(5α - 16) < K(1/6)^12 * s^7 (vérifions l'exposant à ε=1/6)
    # De 2*(α+1) - (7/6)*(α+3) = (5α - 9)/6, ou avec R^2 < (1/2) * p^(α+3)*s :
    # Dans LockBTightBounds : (p^(α+1))^2 < K(ε)^2 * (R^2)^(1+ε) avec 4*R^2 < p^(α+3)*s -> wait:
    # 24 * (2*(α+1)) - 25 * (α+3) = 48α + 48 - 25α - 75 = 23α - 27 ? Non, LockBTightBounds a 23α - 52 !
    # Pourquoi 52 ? 48α + 48 - 25*(α + 4) = 23α - 52 (R^2 < (1/2) * p^(α+4) * s) !
    # À ε = 1/6 : 6 * (2*(α+1)) - 7 * (α + 4) = 12α + 12 - 7α - 28 = 5α - 16 !
    # À α = 5 : 5*5 - 16 = 9 ; 5α - 16 >= (9/5)*α ? Vérif : 5*(5α - 16) = 25α - 80 >= 9α <=> 16α >= 80 <=> α >= 5 !
    for alpha in (5, 9, 13, 17, 21):
        assert 5 * (5 * alpha - 16) >= 9 * alpha
        assert 2 * (23 * alpha - 52) >= 25 * alpha
        assert 5 * (5 * alpha - 16) - 9 * alpha == 16 * (alpha - 5)
    # Donc à ε = 1/6 : (2^7 * p^(5α - 16))^5 < (K(1/6)^12 * s^7)^5 => (p^α)^9 < K(1/6)^60 * s^35
    # Et avec v^2 < p^α : v^18 < (p^α)^9 < K(1/6)^60 * s^35 (et même avec 3*s*v^2 < 2*p^α : v^18 < K(1/6)^60 * s^26 !)
    # ATTENTION : pour K(1/6) > 1 (prouvé par 3+125=128 : K(1/6) > 2) :
    #   K(1/6)^60 * Sm^35 <= (K(1/6)^7 * Sm^4)^9 (63 >= 60, 36 >= 35) -> p^α < K(1/6)^7 * Sm^4
    #   K(1/6)^60 * Sm^26 <= (K(1/6)^4 * Sm^2)^18 (72 >= 60, 36 >= 26) -> v < K(1/6)^4 * Sm^2 !
    # Pour K < 1 (si jamais on ne prouvait pas 1 < K), on garde l'inégalité en puissance entière (sans racine) ou max K 1 !
    print("  [PASS 4.1(ii)] P.s ≤ S :")
    print("    - ε=1/24 : (p^α)^25 < K^96 * Sm^50 et 6^25 * v^50 < K^96 * Sm^25.")
    print("      ATTENTION PIÈGE K < 1 : K^96 ≤ (K^4)^25 et K^96 ≤ (K^2)^50 ÉCHOUENT si K < 1 !")
    print("      SAUF QUE 3 < K(1/24) est prouvé inconditionnellement (3+125=128) => p^α < K(1/24)^4 * Sm^2 et v < K(1/24)^2 * Sm OK !")
    print("    - ε=1/6  : (p^α)^9 < K(1/6)^60 * Sm^35 et v^18 < K(1/6)^60 * Sm^26 ; avec 2 < K(1/6) (3+125=128), v < K(1/6)^4 * Sm^2.")

    # (iii) sA <= S (9 <= α) ∨ sB <= S (5 <= α) via alpha_ge_five_half_equations_abc_one_twentyfourth_bounds
    #   sB (5 <= α) : (p^α)^3 < 3^25 * K(1/24)^48 * sB^25 => v^6 < 3^25 * K(1/24)^48 * Sm^25
    #   sA (9 <= α) : (p^α)^4 < K(1/24)^48 * sA^25        => v^8 < K(1/24)^48 * Sm^25
    #   Vérif EVEN FOR K < 1 ! (exposants de K divisent 48 exactement : 48 = 6*8 = 8*6 !)
    for K in K_vals:
        for S in S_vals:
            Sm = max(S, 1)
            # sB :
            assert (3 ** 25) * (K ** 48) * (Sm ** 25) <= ((3 ** 9) * (K ** 16) * (Sm ** 9)) ** 3  # p^α < 3^9 * K^16 * Sm^9
            assert (3 ** 25) * (K ** 48) * (Sm ** 25) <= ((3 ** 5) * (K ** 8) * (Sm ** 5)) ** 6   # v < 3^5 * K^8 * Sm^5
            # sA (9 <= α) :
            assert (K ** 48) * (Sm ** 25) <= ((K ** 12) * (Sm ** 7)) ** 4                         # p^α < K^12 * Sm^7
            assert (K ** 48) * (Sm ** 25) <= ((K ** 6) * (Sm ** 4)) ** 8                          # v < K^6 * Sm^4
    # Vérification que sA échoue à α = 5 (k = 3) : 23*3 - 75 = -6 < 0 !
    assert 23 * 3 - 75 == -6 < 0
    assert 23 * 5 - 75 == 40 >= 4 * 9  # α = 9, k = 5 : 40 >= 36 OK !
    print("  [PASS 4.1(iii)] sB ≤ S (5 ≤ α) : p^α < 3^9*K^16*Sm^9, v < 3^5*K^8*Sm^5 (VALIDE MÊME SI K < 1 !).")
    print("                  sA ≤ S (9 ≤ α) : p^α < K^12*Sm^7,     v < K^6*Sm^4     (VALIDE MÊME SI K < 1 !).")
    print("                  [ALERTE] sA ≤ S REQUIERT 9 ≤ α (à α = 5, k = 3 donne 23k - 75 = -6 < 0 !).")

    # (iv) s₀ ≤ S ∨ s₁ ≤ S ∨ s₂ ≤ S (17 ≤ α ∧ 3 | (α+1)/2)
    #   s₀ : p^α < 3^25 * K(1/24)^48 * s₀^25       => v^2 < 3^25 * K^48 * Sm^25 <= (3^13 * K^24 * Sm^13)^2
    #   s₁ : (p^α)^4 < 2^25 * K(1/24)^48 * s₁^25   => v^8 < 2^25 * K^48 * Sm^25 <= (2^4 * K^6 * Sm^4)^8
    #   s₂ : 4^25*(p^α)^4 < K(1/24)^48 * s₂^25     => v^8 < K^48 * Sm^25        <= (K^6 * Sm^4)^8
    # Vérif EVEN FOR K < 1 !
    for K in K_vals:
        for S in S_vals:
            Sm = max(S, 1)
            assert (3 ** 25) * (K ** 48) * (Sm ** 25) <= ((3 ** 13) * (K ** 24) * (Sm ** 13)) ** 2
            assert (2 ** 25) * (K ** 48) * (Sm ** 25) <= ((2 ** 4) * (K ** 6) * (Sm ** 4)) ** 8
            assert (K ** 48) * (Sm ** 25) <= ((K ** 6) * (Sm ** 4)) ** 8
    print("  [PASS 4.1(iv)] 17 ≤ α ∧ 3 | (α+1)/2 : (VALIDE MÊME SI K < 1 !)")
    print("    - s₀ ≤ S : v < 3^13 * K^24 * Sm^13 ; s₁ ≤ S : v < 2^4 * K^6 * Sm^4 ; s₂ ≤ S : v < K^6 * Sm^4.")

    # ------------------------------------------------------------------
    # 4.2 Strate ω(d) = 3, q₀ = q₃ = max(d.pf), ε = 1/24
    # ------------------------------------------------------------------
    print("\n--- [4.2] Strate ω(d) = 3, q₀ = q₃ = max(d.pf), ε = 1/24 (M₀ : K(1/24) < M₀ => 4 ≤ M₀) ---")
    # Master inequality at ε = 1/24 :
    #   q₃^(46*e₀ - 102) < K(1/24)^48 * g^75 * P.s^25
    # (i) g = 1, 4 <= e₀ : ¬(q₃ | P.s) automatique (car 2*q₃ | g+1 = 2 impossible), donc P.s < q₃^2.
    #     q₃^(46*e₀ - 152) < K^48 ; à e₀ >= 4 : 46*4 - 152 = 32
    #     rad(d)^32 < q₃^(3*32) < M₀^(3*48) = M₀^144 <= M₀^160 = (M₀^5)^32 => rad(d) < M₀^5
    assert 46 * 4 - 152 == 32
    for M0 in (1, 2, 3, 4, 10):
        assert M0 ** 144 <= (M0 ** 5) ** 32
    print("  [PASS 4.2(i)]   g=1, e₀≥4 : q₃^32 < K^48 => rad(d) < M₀^5 (valide dès M₀ ≥ 1 !).")

    # (ii) g = 1, e₀ = 3, P.s < q₃ :
    #     q₃^(46*3 - 102 - 25) = q₃^11 < K^48
    #     rad(d)^11 < M₀^144 <= M₀^154 = (M₀^14)^11 => rad(d) < M₀^14
    assert 46 * 3 - 102 - 25 == 11
    for M0 in (1, 2, 3, 4, 10):
        assert M0 ** 144 <= (M0 ** 14) ** 11
    print("  [PASS 4.2(ii)]  g=1, e₀=3, P.s < q₃ : q₃^11 < K^48 => rad(d) < M₀^14 (valide dès M₀ ≥ 1 !).")

    # (iii) g | 2e₀ + 1, 4 <= e₀ — COMPARAISON FINE ¬(q₃ | P.s) vs TOUT P.s < q₃^3 !
    # Lemme d'absorption cubique : (x₀ + 2t)^3 <= x₀^3 * 3^t pour x₀ >= 5, t >= 0
    for x0 in (5, 7, 9, 11, 13):
        for t in range(0, 30):
            assert (x0 + 2 * t) ** 3 <= (x0 ** 3) * (3 ** t)

    # Sous-cas (iii-A) : P.s < q₃^3 (VALIDE MÊME SI q₃ | P.s !) et e₀ >= 4 :
    #   24*(4e₀+2) - 25*(2e₀+6) - 25*3 - 25*(e₀-4) = 21*e₀ - 77 ; à e₀=4 : 7 !
    for e0 in range(4, 30):
        exp_all = 24 * (4 * e0 + 2) - 25 * (2 * e0 + 6 + 3) - 25 * (e0 - 4)
        assert exp_all == 21 * e0 - 77 >= 7
    # rad(d)^7 < 9^225 * M₀^144 <= (9^33 * M₀^21)^7 (car 33*7 = 231 >= 225, 21*7 = 147 >= 144)
    assert 33 * 7 >= 225 and 21 * 7 >= 144
    # Absorption dans M₀ via 4 <= M₀ :
    # 9^33 vs 4^52, 4^53 :
    assert 9 ** 33 > 4 ** 52 and 9 ** 33 < 4 ** 53
    # Vérif directe sur rad^7 < 9^225 * M₀^144 :
    # 9^225 < 4^357 ?
    assert 9 ** 225 > 4 ** 356 and 9 ** 225 < 4 ** 357
    # Donc rad^7 < 4^357 * M₀^144 <= M₀^(357 + 144) = M₀^501 <= M₀^504 = (M₀^72)^7 !
    assert 357 + 144 == 501 <= 72 * 7
    assert 71 * 7 == 497 < 501
    # Vérif échec pour M₀ = 1, 2, 3 :
    for M0 in (1, 2, 3):
        assert not (9 ** 225 * M0 ** 144 <= (M0 ** 74) ** 7)
    for M0 in (4, 5, 10):
        assert 9 ** 225 * M0 ** 144 <= (M0 ** 72) ** 7 < (M0 ** 74) ** 7
    print("  [PASS 4.2(iii-général)] g | 2e₀+1, e₀ ≥ 4, TOUT P.s < q₃³ (INCLUT q₃ | P.s !) :")
    print("    q₃^(21e₀ - 77) < 9^75 * K^48 => q₃^7 < 9^75 * K^48 => rad(d) < 9^33 * M₀^21.")
    print("    Avec 4 ≤ M₀ : 9^33 < 4^53 => rad(d) < M₀^74 ; et directement 9^225 < 4^357 => rad(d) < M₀^72 !")
    print("    (ATTENTION : échoue si M₀ ∈ {1, 2, 3} ; 4 ≤ M₀ via 3+125=128 est OBLIGATOIRE !)")

    # Sous-cas (iii-B) : ¬(q₃ | P.s) (donc P.s < q₃^2 !) et e₀ >= 4 :
    #   24*(4e₀+2) - 25*(2e₀+6) - 25*2 - 25*(e₀-4) = 21*e₀ - 52 ; à e₀=4 : 32 !!
    for e0 in range(4, 30):
        exp_ndvd = 24 * (4 * e0 + 2) - 25 * (2 * e0 + 6 + 2) - 25 * (e0 - 4)
        assert exp_ndvd == 21 * e0 - 52 >= 32
    # rad(d)^32 < 9^225 * M₀^144 <= (9^8 * M₀^5)^32 (8*32=256>=225, 5*32=160>=144)
    assert 8 * 32 >= 225 and 5 * 32 >= 144
    # Avec 4 <= M₀ : 9^225 < 4^357 => rad^32 < M₀^(357+144) = M₀^501 <= M₀^512 = (M₀^16)^32 !
    assert 501 <= 16 * 32 and 15 * 32 == 480 < 501
    for M0 in (4, 5, 10):
        assert 9 ** 225 * M0 ** 144 <= (M0 ** 16) ** 32
    print("  [BONUS 4.2(iii-¬q₃|s)] SI ¬(q₃ | P.s) (P.s < q₃²) et e₀ ≥ 4 : exposant = 21e₀ - 52 ≥ 32 (pas 7 !)")
    print("    q₃^32 < 9^75 * K^48 => rad(d) < 9^8 * M₀^5, et avec 4 ≤ M₀ : rad(d) < M₀^16 !")

    # (iv) g | 2e₀ + 1, q₃ | P.s (P.s < q₃^3), 5 <= e₀ :
    #   (2e₀ + 1)^3 <= 11^3 * 3^(e₀ - 5) <= 11^3 * q₃^(e₀ - 5)
    #   24*(4e₀+2) - 25*(2e₀+9) - 25*(e₀-5) = 21*e₀ - 52 ; à e₀ = 5 : 53 > 0 !
    for e0 in range(5, 30):
        exp_iv = 24 * (4 * e0 + 2) - 25 * (2 * e0 + 9) - 25 * (e0 - 5)
        assert exp_iv == 21 * e0 - 52 >= 53
    # rad(d)^53 < 11^225 * M₀^144 <= (11^5 * M₀^3)^53 (5*53 = 265 >= 225, 3*53 = 159 >= 144)
    assert 5 * 53 >= 225 and 3 * 53 >= 144
    # Absorption dans M₀ via 4 <= M₀ :
    # 11^225 vs 4^389, 4^390 :
    assert 11 ** 225 > 4 ** 389 and 11 ** 225 < 4 ** 390
    assert 390 + 144 == 534 <= 11 * 53 and 10 * 53 == 530 < 534
    # Aussi via 11^5 < 4^9 :
    assert 11 ** 5 > 4 ** 8 and 11 ** 5 < 4 ** 9
    for M0 in (4, 5, 10):
        assert 11 ** 225 * M0 ** 144 <= (M0 ** 11) ** 53
        assert (11 ** 5) * (M0 ** 3) <= M0 ** 12
    print("  [PASS 4.2(iv)]  g | 2e₀+1, q₃ | P.s (P.s < q₃³), e₀ ≥ 5 : exposant = 21e₀ - 52 ≥ 53 !")
    print("    q₃^53 < 11^75 * K^48 => rad(d) < 11^5 * M₀^3 ; avec 4 ≤ M₀ : 11^225 < 4^390 => rad(d) < M₀^11 (ou M₀^12 via 11^5 < 4^9) !")
    print("    (NOTE : e₀ = 4 avec q₃ | P.s est DÉJÀ couvert par 4.2(iii-général) avec exposant 7 et rad(d) < M₀^72 !)")

    # ------------------------------------------------------------------
    # 4.3 Strate ω(d) = k arbitraire, q₀ = max(d.pf), g | 2e₀ + 1, ε = 1/(2k+12)
    # ------------------------------------------------------------------
    print("\n--- [4.3] Identité maître ω(d) = k arbitraire, q₀ = max(d.pf), ε = 1 / (2k + 12) ---")
    # Pour tout k >= 1, N = 2*k + 12, ε = Fraction(1, N) :
    #   (A) Général (P.s <= q₀^k, couvre q₀ | P.s ET ¬(q₀ | P.s)) avec 2*e₀ >= k + 5 :
    #       E₀ = (k + 6) // 2, r = 2*E₀ - (k + 5) ∈ {0, 1}, x₀ = 2*E₀ + 1 >= 7 >= 5.
    #       Exposant q₀ (en Fraction) : (4e₀ + 2) - (1 + 1/N)*(2e₀ + 6 + k + (e₀ - E₀))
    #       En entiers (* N) : 1 + (N - 1)*r + (N - 3)*(e₀ - E₀) >= 1 !
    #   (B) Général avec 2*e₀ >= k + 6 :
    #       E₀ = (k + 7) // 2, r' = 2*E₀ - (k + 6) ∈ {0, 1} => >= N + (N - 1)*r' + (N - 3)*(e₀ - E₀) >= 2k + 12 !
    #   (C) Si ¬(q₀ | P.s) (P.s <= q₀^(k-1)) avec 2*e₀ >= k + 4 (seuil abaissé !) :
    #       E₀ = (k + 5) // 2, r = 2*E₀ - (k + 4) ∈ {0, 1} => >= 3 + (N - 1)*r + (N - 3)*(e₀ - E₀) >= 3 !
    for k in range(1, 25):
        N = 2 * k + 12
        eps = Fraction(1, N)
        # Vérif 3 < K(1/N) via 3+125=128 pour tout k >= 1 (N >= 14 >= 10)
        assert (3 ** N) * (30 ** (N + 1)) < (128 ** N)

        # (A) s_exp = k, 2*e₀ >= k + 5
        E0_A = (k + 6) // 2
        r_A = 2 * E0_A - (k + 5)
        assert r_A in (0, 1) and 2 * E0_A + 1 >= 7
        for t in range(0, 15):
            e0 = E0_A + t
            diff_frac = Fraction(4 * e0 + 2) - (1 + eps) * Fraction(2 * e0 + 6 + k + t)
            exact_num = 1 + (N - 1) * r_A + (N - 3) * t
            assert diff_frac == Fraction(exact_num, N)
            assert exact_num >= 1

        # (B) s_exp = k, 2*e₀ >= k + 6
        E0_B = (k + 7) // 2
        r_B = 2 * E0_B - (k + 6)
        assert r_B in (0, 1) and 2 * E0_B + 1 >= 7
        for t in range(0, 15):
            e0 = E0_B + t
            diff_frac = Fraction(4 * e0 + 2) - (1 + eps) * Fraction(2 * e0 + 6 + k + t)
            exact_num = N + (N - 1) * r_B + (N - 3) * t
            assert diff_frac == Fraction(exact_num, N)
            assert exact_num >= 2 * k + 12

        # (C) s_exp = k - 1 (¬(q₀ | P.s)), 2*e₀ >= k + 4
        E0_C = (k + 5) // 2
        r_C = 2 * E0_C - (k + 4)
        assert r_C in (0, 1) and 2 * E0_C + 1 >= 7
        for t in range(0, 15):
            e0 = E0_C + t
            diff_frac = Fraction(4 * e0 + 2) - (1 + eps) * Fraction(2 * e0 + 6 + (k - 1) + t)
            exact_num = 3 + (N - 1) * r_C + (N - 3) * t
            assert diff_frac == Fraction(exact_num, N)
            assert exact_num >= 3

        # Vérif échec si on descend trop bas : s_exp = k et 2*e₀ = k + 4 (k pair)
        if k % 2 == 0:
            e0_low = (k + 4) // 2
            diff_low = Fraction(4 * e0_low + 2) - (1 + eps) * Fraction(2 * e0_low + 6 + k)
            assert diff_low == Fraction(-(2 * k + 10), N) < 0

    print("  [PASS 4.3] Identité maître vérifiée en Fraction exacte pour 1 ≤ k ≤ 24, 0 ≤ t ≤ 14 (N = 2k + 12) :")
    print("    - TOUT P.s ≤ q₀^k (inclut q₀|P.s) & 2e₀ ≥ k+5 : N*exp = 1 + (N-1)*r + (N-3)*t ≥ 1  [RAZOR-SHARP : échoue à 2e₀ = k+4 !]")
    print("    - TOUT P.s ≤ q₀^k                 & 2e₀ ≥ k+6 : N*exp = N + (N-1)*r' + (N-3)*t ≥ 2k+12")
    print("    - ¬(q₀|P.s) (P.s ≤ q₀^(k-1))      & 2e₀ ≥ k+4 : N*exp = 3 + (N-1)*r + (N-3)*t ≥ 3")
    print("    - De plus 3 < K(1/(2k+12)) tient inconditionnellement pour TOUT k ≥ 1 (car N ≥ 14 ≥ 10) !")
    print(f"  (Temps Partie 4 : {time.monotonic() - t0:.2f}s)")


# ==============================================================================
# PARTIE 5 : Filtre anti-spoof sur descartesSpoof
# ==============================================================================
def part_5_descartes_spoof_filter() -> None:
    section("PARTIE 5 — Filtre anti-spoof sur descartesSpoof (198585576189 = 22021 * 3003², d = 819)")

    N = 198585576189
    p_formal = 22021
    m_formal = 3003
    s_formal = 91     # 7 * 13
    u_formal = 3
    v_formal = 11
    d_formal = s_formal * (u_formal ** 2)  # 819

    assert N == p_formal * (m_formal ** 2)
    assert p_formal == 19 ** 2 * 61
    assert not sp.isprime(p_formal)
    assert m_formal == 3 * 7 * 11 * 13 == s_formal * u_formal * v_formal
    assert p_formal + 1 == 2 * s_formal * (v_formal ** 2) == 22022
    assert d_formal == 819 == 3 ** 2 * 7 * 13
    sig_m2 = (
        sigma_prime_pow(3, 2)
        * sigma_prime_pow(7, 2)
        * sigma_prime_pow(11, 2)
        * sigma_prime_pow(13, 2)
    )
    assert sig_m2 == p_formal * d_formal

    rad_d = radical_from_fac(sp.factorint(d_formal))
    rad_m = radical_from_fac(sp.factorint(m_formal))
    true_fac_N = sp.factorint(N)
    true_rad_N = radical_from_fac(true_fac_N)

    print(f"  descartesSpoof : N = {N} = {p_formal} * {m_formal}² = {dict(true_fac_N)}")
    print(f"    (s, u, v) = ({s_formal}, {u_formal}, {v_formal}), d = {d_formal} = {dict(sp.factorint(d_formal))}")
    print(f"    ω(d) = {len(sp.factorint(d_formal))}, rad(d) = {rad_d}, rad(m) = {rad_m}, true rad(N) = {true_rad_N}")

    checks = [
        ("p_formal premier (22021 = 19² * 61)", sp.isprime(p_formal)),
        ("générateur unique ∃ q | m, p_formal | σ(q²)", any(sigma_prime_pow(q, 2) % p_formal == 0 for q in (3, 7, 11, 13))),
        ("régime Lock C : p_formal < m_formal (22021 < 3003)", p_formal < m_formal),
        ("Kühnel formel : 6 ≤ ω_formal(N) (5 ≥ 6)", 5 >= 6),
        ("Kühnel vrai : 6 ≤ ω_true(N) (6 ≥ 6)", len(true_fac_N) >= 6),
        ("Steuerwald : 3 * rad(m) ≤ m (9009 ≤ 3003)", 3 * rad_m <= m_formal),
        ("Brauer+ : 15 * rad(m) ≤ m (45045 ≤ 3003)", 15 * rad_m <= m_formal),
        ("105 ∤ N (105 ∤ 198585576189)", N % 105 != 0),
        ("Borne T9 m₀ ≥ 3315 (sur m_formal = 3003)", m_formal >= 3315),
        ("Borne T9 m₀ ≥ 3315 (sur tout m_formal/q ≤ 1001)", (m_formal // 3) >= 3315),
        ("Borne T9 m₀ ≥ 9945 (e₀=2) et 49725 (e₀=1)", m_formal >= 9945),
        ("Borne T9 d ≥ 10989227 (α=1) et d ≥ 1575289 (α≥5)", d_formal >= 1575289),
        ("Borne T9 rad(d) ≥ 345 (rad(819) = 273)", rad_d >= 345),
        ("Triple {3, 7, 13} survit au filtre Zsigmondy T9", False),  # vérifié en Partie 2 : L={3}, forb={7,13}
        ("10^17 ≤ N", N >= 10 ** 17),
        ("m ≥ 984555", m_formal >= 984555),
    ]
    print("\n  Tableau PASS / ÉCHEC sur descartesSpoof :")
    for name, res in checks:
        status = "PASSE (satisfait par le spoof)" if res else "TUÉ (viole la propriété)"
        print(f"    - {name:52s} : {status}")

    # Vérification explicite du filtre Zsigmondy sur T = {3, 7, 13} :
    T_spoof = {3, 7, 13}
    L_spoof = sorted(odd_prime_factors(2) | odd_prime_factors(6) | odd_prime_factors(12))
    assert L_spoof == [3]
    assert pf_sigma_prime_pow(3, 2) == {13}       # 3 autorisé (σ(3²) = 13 ∈ T)
    assert pf_sigma_prime_pow(7, 2) == {3, 19}    # 7 interdit (19 ∉ T)
    assert pf_sigma_prime_pow(13, 2) == {3, 61}   # 13 interdit (61 ∉ T)
    print("\n  [EXACT] Sur T_spoof = {3, 7, 13} (rad = 273) : L = {3}, σ(7²)=3*19, σ(13²)=3*61 => {7, 13} interdits dans m₀ !")
    print("          (Et pour descartesSpoof, 19 et 61 sont justement les facteurs cachés de p_formal = 19²*61 !)")


if __name__ == "__main__":
    t_start = time.monotonic()
    part_1_m0_and_index_bounds()
    part_2_omega3_triples()
    part_3_cofactor_fermat_and_g3()
    part_4_abc_exponents()
    part_5_descartes_spoof_filter()
    print(f"\n=== FIN CAMPAGNE T9 FALSIFICATION ({time.monotonic() - t_start:.2f}s) — EXIT 0 ===")
