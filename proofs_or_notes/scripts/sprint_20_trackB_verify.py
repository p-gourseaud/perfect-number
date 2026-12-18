#!/usr/bin/env python3
"""
Sprint 20 — Track B (T13b) : Vérification 100 % exacte (int / Fraction / SymPy).
ZERO float dans les verdicts, marges ou assertions.
"""

from fractions import Fraction
from math import gcd
import time
import sympy as sp


def ceil_frac(q: Fraction) -> int:
    """Plafond exact d'un rationnel Fraction."""
    return -(-q.numerator // q.denominator)


def strict_upper_int(q: Fraction) -> int:
    """Plus petit entier E tel que q ≤ E (pour M^q ≤ M^E quand M ≥ 1, avec < strict en amont)."""
    return ceil_frac(q)


def odd_primes_upto(limit: int) -> list[int]:
    return [p for p in sp.primerange(3, limit + 1)]


def rad_int(n: int) -> int:
    res = 1
    for p in sp.factorint(n):
        res *= p
    return res


def sigma_prime_pow(q: int, a: int) -> int:
    return (q ** (a + 1) - 1) // (q - 1)


def test_A() -> None:
    print("=" * 78)
    print("TEST A — e₀ = 4 Cas B (e₁ = 1, e₂ = 2) sous EffectiveABC SEUL + e₀ = 3 (1, 4)")
    print("=" * 78)

    # A.1 : Trichotomie q₁^2 + q₁ + 1 ∈ {q₂, q₀} pour q₁ < q₂ < q₀ et σ(q₁^2) ∣ d
    primes_5000 = odd_primes_upto(5000)
    composite_count = 0
    prime_count = 0
    for q1 in primes_5000:
        val = q1 * q1 + q1 + 1
        # Borne algébrique exacte : (q1 + 1)^2 = q1^2 + 2 q1 + 1 > val
        assert (q1 + 1) ** 2 > val, f"Echec borne (q1+1)^2 > val à q1={q1}"
        # Pour q2 ≥ q1 + 2 (premiers impairs), q2^2 > val et q2 * q0 > val
        assert (q1 + 2) ** 2 > val
        if sp.isprime(val):
            prime_count += 1
        else:
            composite_count += 1
            facs = sp.factorint(val)
            min_p = min(facs.keys())
            assert min_p < q1, f"Contre-exemple composite sans facteur < q1 : q1={q1}, val={val}, facs={facs}"
    print(f"[A.1 OK] Trichotomie vérifiée sur {len(primes_5000)} premiers impairs q₁ ≤ 5000 : "
          f"{prime_count} premiers (→ q₁²+q₁+1 ∈ {{q₂, q₀}}), {composite_count} composites "
          f"(tous ont minFac < q₁, donc impossibles sur {{q₂, q₀}} avec q₁ < q₂ < q₀).")

    # A.2 : Branche q₀ = q₁^2 + q₁ + 1 avec q₁ ∣ q₀^2 + q₀ + 1 (c₁ ≥ 1)
    x = sp.Symbol("q1", integer=True)
    q0_sym = x**2 + x + 1
    phi3_q0_sym = sp.expand(q0_sym**2 + q0_sym + 1)
    expected_sym = sp.expand(x * (x**3 + 2 * x**2 + 4 * x + 3) + 3)
    assert phi3_q0_sym == expected_sym, f"Identité fausse : {phi3_q0_sym} != {expected_sym}"
    # Vérification exhaustive sur q1 ≤ 5000
    div_hits = []
    for q1 in primes_5000:
        q0 = q1 * q1 + q1 + 1
        val = q0 * q0 + q0 + 1
        assert val == q1 * (q1**3 + 2 * q1**2 + 4 * q1 + 3) + 3
        if val % q1 == 0:
            div_hits.append((q1, q0, val, sp.factorint(val)))
    assert div_hits == [(3, 13, 183, {3: 1, 61: 1})], f"Hits inattendus : {div_hits}"
    q1_hit, q0_hit, val_hit, facs_hit = div_hits[0]
    assert 61 in facs_hit and sp.isprime(61) and 61 > q0_hit
    print(f"[A.2 OK] Identité exacte SymPy : Φ₃(Φ₃(q₁)) = q₁·(q₁³ + 2q₁² + 4q₁ + 3) + 3.")
    print(f"         Unique solution q₁ ∣ Φ₃(q₀) (q₁ ≤ 5000 et ∀ q₁ premier impair) : "
          f"q₁ = {q1_hit}, q₀ = {q0_hit}, Φ₃(q₀) = {val_hit} = 3 × 61, 61 > 13 ⇒ CONTRADICTION !")
    print(f"         (Et si c₁ = 0 : Φ₃(q₀) = q₂^c₂ avec q₂ < q₀ ⇒ c₂ ≥ 3, Nagell–Ljunggren immédiat.)")

    # A.3 : Branche q₂ = q₁^2 + q₁ + 1 avec e₂ = 2 (et plus généralement e₂ ≥ 2)
    # De q₁² < q₂ et abc(q₂⁵) : q₂^(3 - 2ε) < M * (q₁ * q₀)^(1+ε) < M * q₂^((1+ε)/2) * q₀^(1+ε)
    # ⇒ q₂^((5 - 5ε)/2) < M * q₀^(1+ε)
    # ⇒ q₂ < M^(2 / (5(1-ε))) * q₀^(2(1+ε) / (5(1-ε)))
    # ⇒ q₁ * q₂ < q₂^(3/2) < M^(3 / (5(1-ε))) * q₀^(3(1+ε) / (5(1-ε)))
    eps = sp.Symbol("eps", positive=True)
    # Vérification symbolique des marges
    # (i) abc(Φ₃(q₀)) : q₀^(1 - 2ε) < M * (q₁ * q₂)^(1+ε)
    margin_i_sym = sp.together((1 - 2 * eps) - sp.Rational(3, 5) * (1 + eps) ** 2 / (1 - eps))
    assert sp.expand(sp.numer(margin_i_sym)) == sp.expand(2 - 21 * eps + 7 * eps**2)
    # (ii) T12.3 (e₀ = 4) : q₀^(3 - 24ε) < M^3 * (q₁ * q₂)^(3 + 3ε)
    margin_ii_sym = sp.together((3 - 24 * eps) - sp.Rational(9, 5) * (1 + eps) ** 2 / (1 - eps))
    assert sp.expand(sp.numer(margin_ii_sym)) == sp.expand(6 - 153 * eps + 111 * eps**2)
    print(f"[A.3] Marges symboliques exactes (q₂ = Φ₃(q₁), e₂ ≥ 2) :")
    print(f"      (i)  abc(Φ₃(q₀)) : Δ_i(ε)  = ({sp.expand(sp.numer(margin_i_sym))}) / ({sp.factor(sp.denom(margin_i_sym))})")
    print(f"      (ii) T12.3(e₀=4) : Δ_ii(ε) = ({sp.expand(sp.numer(margin_ii_sym))}) / ({sp.factor(sp.denom(margin_ii_sym))})")

    def eval_branch_q2(mode: str, N: int) -> dict:
        e = Fraction(1, N)
        # q₁ * q₂ < M^A_m * q₀^A_q
        A_m = Fraction(3, 5) / (1 - e)
        A_q = Fraction(3, 5) * (1 + e) / (1 - e)
        if mode == "phi3":
            # q₀^(1 - 2e) < M^1 * (q₁ * q₂)^(1 + e)
            lhs_q = 1 - 2 * e
            rhs_m0 = Fraction(1, 1)
            mult = 1 + e
        elif mode == "t12_3":
            # q₀^(3 - 24e) < M^3 * (q₁ * q₂)^(3 + 3e)
            lhs_q = 3 - 24 * e
            rhs_m0 = Fraction(3, 1)
            mult = 3 + 3 * e
        else:
            raise ValueError(mode)
        delta = lhs_q - mult * A_q
        m_num = rhs_m0 + mult * A_m
        if delta <= 0:
            return {"N": N, "ok": False, "delta": delta}
        exp_q0 = m_num / delta
        # rad(d) = (q₁ * q₂) * q₀ < M^A_m * q₀^(1 + A_q)
        exp_rad_tight = A_m + (1 + A_q) * exp_q0
        # rad(d) < q₀^3
        exp_rad_coarse = 3 * exp_q0
        return {
            "N": N,
            "ok": True,
            "delta": delta,
            "exp_q0": exp_q0,
            "E_q0": strict_upper_int(exp_q0),
            "exp_rad_tight": exp_rad_tight,
            "E_rad_tight": strict_upper_int(exp_rad_tight),
            "exp_rad_coarse": exp_rad_coarse,
            "E_rad_coarse": strict_upper_int(exp_rad_coarse),
        }

    for mode, label in [("phi3", "(i) abc(Φ₃(q₀))"), ("t12_3", "(ii) T12.3(e₀=4)")]:
        N_min = next(N for N in range(2, 200) if eval_branch_q2(mode, N)["ok"])
        print(f"      → {label} : N_min exact = {N_min}")
        for N in sorted(set([N_min, 24, 28, 96])):
            r = eval_branch_q2(mode, N)
            if not r["ok"]:
                print(f"        N={N:3d} : ÉCHEC (Δ = {r['delta']} ≤ 0)")
            else:
                print(f"        N={N:3d} : Δ={r['delta']} > 0 | q₀ < M^{r['E_q0']} (exact {r['exp_q0']}) | "
                      f"rad(d)_tight < M^{r['E_rad_tight']} (exact {r['exp_rad_tight']}) | "
                      f"rad(d)_q0^3 < M^{r['E_rad_coarse']} (exact {r['exp_rad_coarse']})")

    assert next(N for N in range(2, 200) if eval_branch_q2("phi3", N)["ok"]) == 11
    assert next(N for N in range(2, 200) if eval_branch_q2("t12_3", N)["ok"]) == 25
    assert not eval_branch_q2("t12_3", 24)["ok"]

    # A.4 : e₀ = 3, (e₁ = 1, e₂ = 4) branche q₀ = Φ₃(q₁)
    # Vérification exacte des inégalités sur tous les couples premiers impairs 3 ≤ q₁ < q₂ ≤ 200
    primes_200 = odd_primes_upto(200)
    pair_count = 0
    for i, q1 in enumerate(primes_200):
        q0 = q1 * q1 + q1 + 1
        for q2 in primes_200[i + 1:]:
            if q2 < q0:
                pair_count += 1
                assert q0 < q2 * q2, f"q0 < q2^2 faux à ({q1},{q2},{q0})"
                assert q1 * q0 < q2 ** 3, f"q1*q0 < q2^3 faux à ({q1},{q2},{q0})"
                assert q2 * q2 * q1 * q0 < q2 ** 5
                assert q2 * q2 * q1 * q0 < 2 * q2 ** 5
                assert q1 * q2 * q0 < q2 ** 4
    # Calcul exact à N = 96 (et N_min) pour abc(q₂^9)
    # Version 1 (énoncé prompt) : rad < 2 * q₂^5 ⇒ q₂^(4 - 5ε) < M * 2^(1+ε)
    # Version 2 (sans facteur 2, car q₁ < q₂ ⇒ q₁ + 1 ≤ q₂ ⇒ q₁(q₁²+q₁+1) < (q₁+1)³ ≤ q₂³) :
    #   rad < q₂^5 ⇒ q₂^(4 - 5ε) < M
    N96 = 96
    e96 = Fraction(1, N96)
    net96 = 4 - 5 * e96  # 379/96
    assert net96 == Fraction(379, 96)
    # Version 1 (avec 2^(1+ε)) : q₂ < (M * 2^(1+ε))^(96/379) = 2^(97/379) * M^(96/379)
    # Vérification rationnelle exacte de 2^(97/379) < 2, 2^(194/379) < 2, 2^(388/379) < 3 :
    assert 2 ** 97 < 2 ** 379  # 2^(97/379) < 2
    assert 2 ** (2 * 97) < 2 ** 379  # 2^(194/379) < 2 (pour q₀ < q₂^2)
    assert 2 ** (4 * 97) < 3 ** 379  # 2^(388/379) < 3 (pour rad(d) = q₁ q₂ q₀ < q₂^4)
    # Plus fort : 2^(388) < 21^379, ou même 2^388 < 3^379 : 2^388 ≈ 6.4e116, 3^379 ≈ 6.1e180 !
    # Même mieux : 2^97 < 2^379 ⇒ q₂ < 2 * M^(96/379) < 2 * M
    # Et si M = max(K(1/96), 1), 2 < 7 < K(1/96) ≤ M (via 1 + 2*3^7 = 5^4*7) !
    # Version 2 (sans facteur 2) :
    exp_q2_v2 = Fraction(1, 1) / net96       # 96/379
    exp_q0_v2 = Fraction(2, 1) / net96       # 192/379
    exp_rad_v2 = Fraction(4, 1) / net96      # 384/379
    assert exp_q2_v2 == Fraction(96, 379)
    assert exp_q0_v2 == Fraction(192, 379)
    assert exp_rad_v2 == Fraction(384, 379)
    print(f"[A.4 OK] e₀ = 3, (e₁ = 1, e₂ = 4), branche q₀ = Φ₃(q₁) ({pair_count} paires (q₁,q₂) ≤ 200 vérifiées) :")
    print(f"         • Formule prompt (rad < 2 q₂⁵) à N=96 : q₂^(379/96) < M · 2^(97/96) ⇒ "
          f"q₂ < 2 · M^(96/379) < 2·M, q₀ < 2 · M^(192/379) < 2·M, rad(d) < 3 · M^(384/379) < 3·M² (N_min = 2).")
    print(f"         • Amélioration gratuite (q₁ < q₂ ⇒ q₁·Φ₃(q₁) < (q₁+1)³ ≤ q₂³ ⇒ rad < q₂⁵, SANS facteur 2 !) :")
    print(f"           à N=96 : q₂ < M^(96/379) < M, q₀ < M^(192/379) < M, rad(d) < q₂⁴ < M^(384/379) < M² !")


def test_B() -> None:
    print("\n" + "=" * 78)
    print("TEST B — 2 e₀ + 1 = r * t composé (r, t ≥ 3) sous JointRadicalBoundStmt SEUL")
    print("=" * 78)

    primes_200 = odd_primes_upto(200)
    pairs_valid = [(3, 3), (3, 5), (5, 3), (3, 7), (5, 5)]
    eta = Fraction(1, 6)
    one_minus_eta = 1 - eta  # 5/6
    assert one_minus_eta == Fraction(5, 6)

    checks = 0
    gcd_examples = {}
    for r, t in pairs_valid:
        e0 = (r * t - 1) // 2
        assert 2 * e0 + 1 == r * t
        # Vérification des marges exactes en Fraction à η = 1/6
        # Cas 1 (A ∣ d) : exposant sur q₀ est r*(5/6) - 2 ≥ 3*(5/6) - 2 = 1/2
        m_c1_q0 = r * one_minus_eta - 2
        m_c1_rest = 3 * one_minus_eta - 2
        assert m_c1_q0 >= Fraction(1, 2) and m_c1_rest == Fraction(1, 2)
        # Cas 2 (B ∣ d) : exposant sur q₀ est r*t*(5/6) - (r + 1) ≥ 7/2 > 1/2
        m_c2_q0 = r * t * one_minus_eta - (r + 1)
        m_c2_rest = 3 * one_minus_eta - 2
        assert m_c2_q0 >= Fraction(7, 2) and m_c2_q0 > Fraction(1, 2)
        assert m_c2_rest == Fraction(1, 2)

        gcds_seen = set()
        for q0 in primes_200:
            A = sigma_prime_pow(q0, r - 1)
            B = sum(q0 ** (r * j) for j in range(t))
            sig = sigma_prime_pow(q0, r * t - 1)
            assert sig == A * B
            assert 1 + (q0 - 1) * A == q0 ** r
            assert 1 + (q0 ** r - 1) * B == q0 ** (r * t)
            assert gcd(1, (q0 - 1) * A) == 1
            assert gcd(1, (q0 ** r - 1) * B) == 1
            g_ab = gcd(A, B)
            assert t % g_ab == 0, f"gcd(A,B)={g_ab} ne divise pas t={t} à q0={q0}"
            gcds_seen.add(g_ab)
            checks += 1
        gcd_examples[(r, t)] = sorted(gcds_seen)
        print(f"  (r={r}, t={t}, e₀={e0:2d}) : Cas1 marges=({m_c1_q0}, {m_c1_rest}) ≥ 1/2 ; "
              f"Cas2 marges=({m_c2_q0}, {m_c2_rest}) ≥ (7/2, 1/2) ⇒ rad(d) ≤ C² | gcd(A,B) ∈ {gcd_examples[(r,t)]} ∣ {t}")

    print(f"[B.1 OK] {checks} couples (q₀, r, t) vérifiés exactement (tous q₀ premiers impairs ≤ 200).")

    # Test de r = 2 ou t = 2 (contre-exemples exacts confirmant r, t ≥ 3 optimal)
    print("[B.2] Test des cas frontières r = 2 ou t = 2 (η = 1/6) :")
    for r, t in [(2, 2), (2, 3), (3, 2), (2, 5), (5, 2)]:
        m_c1_q0 = r * one_minus_eta - 2
        m_c2_q0 = r * t * one_minus_eta - (r + 1)
        parity_ok = (r * t) % 2 == 1
        c1_ok = m_c1_q0 >= Fraction(1, 2)
        c2_ok = m_c2_q0 >= Fraction(1, 2)
        print(f"  (r={r}, t={t}) : r·t={r*t} ({'impair' if parity_ok else 'PAIR — exclu pour 2e₀+1'}), "
              f"Cas1 q₀-marge={m_c1_q0} ({'OK' if c1_ok else 'ÉCHEC!'}), "
              f"Cas2 q₀-marge={m_c2_q0} ({'OK' if c2_ok else 'ÉCHEC!'})")
        if r == 2:
            assert m_c1_q0 < 0, "r=2 doit échouer Cas 1 même pour tout η > 0 (2(1-η)-2 = -2η < 0)!"
        if (r, t) == (2, 2):
            assert not c1_ok and not c2_ok
    print("[B.2 OK] r = 2 échoue Cas 1 pour TOUT η > 0 (marge = -2η < 0) ; (2,2) échoue aussi Cas 2 à η = 1/6 (1/3 < 1/2).")
    print("         De plus 2 e₀ + 1 est impair ⇒ r, t ≥ 3 est EXACTEMENT optimal (e₀ = 4 ↔ r = 3, t = 3).")


def test_C() -> None:
    print("\n" + "=" * 78)
    print("TEST C — drop_q0 (Fin (k-1)) & e₀ = 3, e₂ ≥ 3 amélioré vs LockCJointRadicalTight")
    print("=" * 78)

    # C.1 : Vérification exacte de q₁*q₂ < B^(1/4) et q₁*q₂ < B^(3/11) sur petits premiers
    primes_100 = odd_primes_upto(100)
    cnt_c1, cnt_c2 = 0, 0
    for i, q1 in enumerate(primes_100):
        for q2 in primes_100[i + 1:]:
            # (e1 >= 2, e2 >= 3) : B >= q1^3 * q2^5 > (q1 * q2)^4
            assert (q1 * q2) ** 4 < (q1 ** 3) * (q2 ** 5)
            # (e1 = 1, e2 >= 4) : B >= q1^1 * q2^7 > (q1 * q2)^4
            assert (q1 * q2) ** 4 < q1 * (q2 ** 7)
            cnt_c1 += 1
        q2_phi = q1 * q1 + q1 + 1
        if sp.isprime(q2_phi):
            # (e1 = 1, e2 = 3, q2 = Φ₃(q1)) : B = q1 * q2^5, (q1 * q2)^11 < B^3
            B_phi = q1 * (q2_phi ** 5)
            assert (q1 * q2_phi) ** 11 < B_phi ** 3
            cnt_c2 += 1
    print(f"[C.1 OK] Inégalités exactes vérifiées ({cnt_c1} paires pour α=1/4, {cnt_c2} paires Φ₃ pour α=3/11) :")
    print("         • (e₁ ≥ 2, e₂ ≥ 3) ⇒ B ≥ q₁³ q₂⁵ > (q₁q₂)⁴ ; (e₁ = 1, e₂ ≥ 4) ⇒ B ≥ q₁ q₂⁷ > (q₁q₂)⁴.")
    print("         • (e₁ = 1, e₂ = 3, q₂ = Φ₃(q₁)) ⇒ q₁² < q₂ ⇒ (q₁q₂)¹¹ < q₁³ q₂¹⁵ = B³.")

    # Modèle unifié exact en Fraction à ε = η = 1/N pour e₀ = 3 :
    # T12.3 : q₀^(1 - 20ε) < M^3 * (q₁*q₂)^(3 + 3ε)
    # Hypothèse sur B : q₁*q₂ < B^alpha  (alpha ∈ {1/5, 1/4, 3/11})
    # Borne JRB : B^(1 - 3ε) ≤ M * q₀^(1 + c_q0 * ε)
    #   - Nouveau drop_q0 (Fin (k-1)) : c_q0 = 0
    #   - Ancien Fin 3 (LockCJointRadicalTight) : c_q0 = 7 (2*e0 + 1 = 7)
    def eval_e0_3(alpha: Fraction, c_q0: int, N: int) -> dict:
        e = Fraction(1, N)
        # B ≤ (M * q₀^(1 + c_q0*e))^(1 / (1 - 3e))
        # (q₁*q₂)^(3+3e) < B^(alpha*(3+3e)) ≤ M^(alpha*(3+3e)/(1-3e)) * q₀^(alpha*(3+3e)*(1+c_q0*e)/(1-3e))
        denom = 1 - 3 * e
        exp_M_from_B = alpha * (3 + 3 * e) / denom
        exp_q0_from_B = alpha * (3 + 3 * e) * (1 + c_q0 * e) / denom
        delta = (1 - 20 * e) - exp_q0_from_B
        if delta <= 0:
            return {"N": N, "ok": False, "delta": delta}
        exp_q0 = (3 + exp_M_from_B) / delta
        exp_B = (1 + (1 + c_q0 * e) * exp_q0) / denom
        # rad(d) = (q₁*q₂) * q₀ < B^alpha * q₀  (serré!)
        exp_rad_tight = alpha * exp_B + exp_q0
        # rad(d) ≤ B * q₀ (grossier, comme dans LockCJointRadicalTight)
        exp_rad_coarse = exp_B + exp_q0
        return {
            "N": N,
            "ok": True,
            "delta": delta,
            "exp_q0": exp_q0,
            "E_q0": strict_upper_int(exp_q0),
            "exp_B": exp_B,
            "E_B": strict_upper_int(exp_B),
            "exp_rad_tight": exp_rad_tight,
            "E_rad_tight": strict_upper_int(exp_rad_tight),
            "exp_rad_coarse": exp_rad_coarse,
            "E_rad_coarse": strict_upper_int(exp_rad_coarse),
        }

    regimes = [
        (Fraction(1, 5), "∀ j, e_j ≥ 3 (α = 1/5, référence LockCJointRadicalTight)", [96, 128]),
        (Fraction(1, 4), "(e₁≥2, e₂≥3) ou (e₁=1, e₂≥4) (α = 1/4)", [96, 128]),
        (Fraction(3, 11), "(e₁=1, e₂=3) & q₂ = Φ₃(q₁) (α = 3/11)", [160, 200]),
    ]

    for alpha, desc, Ns in regimes:
        N_min_new = next(N for N in range(10, 500) if eval_e0_3(alpha, 0, N)["ok"])
        N_min_old = next(N for N in range(10, 500) if eval_e0_3(alpha, 7, N)["ok"])
        print(f"\n[C.2] Régime {desc} :")
        print(f"      N_min exact : drop_q0 (Fin(k-1), +0η) = {N_min_new}  vs  ancien (Fin 3, +7η) = {N_min_old} "
              f"(gain ΔN = -{N_min_old - N_min_new})")
        for N in Ns:
            rn = eval_e0_3(alpha, 0, N)
            ro = eval_e0_3(alpha, 7, N)
            assert rn["ok"], f"drop_q0 échoue à N={N} pour {desc}!"
            s_new = (f"Δ={rn['delta']} | E_q0={rn['E_q0']} ({rn['exp_q0']}), "
                     f"E_B={rn['E_B']} ({rn['exp_B']}), "
                     f"E_rad_tight={rn['E_rad_tight']} ({rn['exp_rad_tight']}), "
                     f"E_rad_Bq0={rn['E_rad_coarse']}")
            if ro["ok"]:
                s_old = (f"Δ={ro['delta']} | E_q0={ro['E_q0']}, E_B={ro['E_B']}, "
                         f"E_rad_tight={ro['E_rad_tight']}, E_rad_Bq0={ro['E_rad_coarse']}")
            else:
                s_old = f"ÉCHEC (Δ={ro['delta']} ≤ 0)"
            print(f"      N={N:3d} : NEW [{s_new}]")
            print(f"             OLD [{s_old}]")

    # Assertions clés
    assert next(N for N in range(10, 500) if eval_e0_3(Fraction(1, 4), 0, N)["ok"]) == 93
    assert next(N for N in range(10, 500) if eval_e0_3(Fraction(1, 4), 7, N)["ok"]) == 115
    assert next(N for N in range(10, 500) if eval_e0_3(Fraction(3, 11), 0, N)["ok"]) == 129
    assert next(N for N in range(10, 500) if eval_e0_3(Fraction(3, 11), 7, N)["ok"]) == 161
    # Vérifier le gain sur α=1/5 à N=96 vs LockCJointRadicalTight
    # (dans LockCJointRadicalTight, l'arrondi intermédiaire q₀ < M^31 donnait E_B=36, E_rad=67 ;
    # en exact non arrondi : OLD E_q0=31, E_B=35, E_rad_Bq0=65 vs NEW E_q0=22, E_B=24, E_rad_tight=27 !)
    ro_ref = eval_e0_3(Fraction(1, 5), 7, 96)
    rn_ref = eval_e0_3(Fraction(1, 5), 0, 96)
    assert ro_ref["E_q0"] == 31 and ro_ref["E_B"] == 35 and ro_ref["E_rad_coarse"] == 65
    # Vérification de l'arrondi 2-étapes de LockCJointRadicalTight :
    exp_B_rounded_old = (1 + Fraction(31) * (1 + Fraction(7, 96))) / (1 - Fraction(3, 96))
    assert strict_upper_int(exp_B_rounded_old) == 36
    assert rn_ref["E_q0"] == 22 and rn_ref["E_B"] == 24 and rn_ref["E_rad_tight"] == 27
    # Vérification des entiers EXACTS à N = 96 pour α = 1/4 :
    rn_a4_96 = eval_e0_3(Fraction(1, 4), 0, 96)
    assert rn_a4_96["exp_q0"] == 402 and rn_a4_96["exp_B"] == 416 and rn_a4_96["exp_rad_tight"] == 506


def test_D() -> None:
    print("\n" + "=" * 78)
    print("TEST D — k = 1 (JRB → EffectiveABC), Sonde D (g = 7) & filtre anti-spoof")
    print("=" * 78)

    # D.1 : Bijectivité exacte (a, b, c) ↦ Fraction(a, c) pour tous triplets primitifs c ≤ 200
    seen = {}
    for c in range(2, 201):
        for a in range(1, c):
            b = c - a
            if gcd(a, b) == 1:
                assert gcd(a, c) == 1
                q = Fraction(a, c)
                assert q.numerator == a and q.denominator == c
                assert q not in seen, f"Collision {q} : {seen[q]} vs {(a, b, c)}"
                seen[q] = (a, b, c)
    print(f"[D.1 OK] Bijectivité exacte a/c vérifiée sur {len(seen)} triplets primitifs (c ≤ 200) : "
          f"q.num = a, q.den = c, q.den - q.num = b sans collision.")

    # D.2 : Identité 1 / (1 - ε / (1 + ε)) = 1 + ε
    eps_sym = sp.Symbol("eps", positive=True)
    eta_sym = eps_sym / (1 + eps_sym)
    assert sp.simplify(1 / (1 - eta_sym) - (1 + eps_sym)) == 0
    for eps_val in [Fraction(1, 1000), Fraction(1, 24), Fraction(1, 1), Fraction(5, 1), Fraction(100, 1)]:
        eta_val = eps_val / (1 + eps_val)
        assert Fraction(0) < eta_val < Fraction(1)
        assert Fraction(1) / (Fraction(1) - eta_val) == Fraction(1) + eps_val
    print("[D.2 OK] Identité exacte 1 / (1 - ε/(1+ε)) = 1 + ε vérifiée (SymPy + ε ∈ {1/1000, 1/24, 1, 5, 100}).")

    # D.3 : Vérification exacte de l'astuce Sonde D (g = 7 : 1 + 2 * 3^7 = 5^4 * 7 ⇒ 7 < K(1/N))
    a_d, b_d, c_d = 1, 2 * (3 ** 7), (5 ** 4) * 7
    assert a_d + b_d == c_d and c_d == 4375 and gcd(a_d, b_d) == 1
    r_d = rad_int(a_d * b_d * c_d)
    assert r_d == 210
    # 7 < K(1/N) suit de 4375 < K(1/N) * 210^(1 + 1/N) dès que 7 * 210^(1 + 1/N) ≤ 4375
    # ⇔ 7^N * 210^(N + 1) ≤ 4375^N ⇔ (4375 / (7 * 210))^N ≥ 210 ⇔ (125/42)^N ≥ 210
    N_min_7 = next(N for N in range(1, 30) if (7 ** N) * (210 ** (N + 1)) <= (4375 ** N))
    assert N_min_7 == 5
    assert (7 ** 28) * (210 ** 29) < (4375 ** 28)
    assert (7 ** 96) * (210 ** 97) < (4375 ** 96)
    # Exposants exacts pour e₀ = 3, g = 7, s₁ < q₀ :
    # q₀^(1 - 13/N) < M^(5 + 3/N) ; rad(d) = 7 * q_other * q₀ < 7 * q₀^2 < M * q₀^2
    for N, expected_E in [(28, 21), (96, 13)]:
        e = Fraction(1, N)
        exp_q0 = (5 + 3 * e) / (1 - 13 * e)
        exp_rad = 1 + 2 * exp_q0
        assert strict_upper_int(exp_rad) == expected_E, f"N={N}: {exp_rad} vs {expected_E}"
        print(f"  [Sonde D exact] N={N:2d} : 7 < K(1/{N}) (dès N ≥ {N_min_7}), "
              f"q₀ < M^({exp_q0}), rad(d) < M·q₀² < M^({exp_rad}) ≤ M^{expected_E} !")

    # D.4 : Filtre anti-spoof sur descartesSpoof (198585576189 = 3^2 * 7^2 * 11^2 * 13^2 * 22021)
    n_sp = 198585576189
    p_sp = 22021
    m_sp = 3 * 7 * 11 * 13
    s_sp, u_sp, v_sp = 91, 3, 11
    d_sp = s_sp * u_sp * u_sp
    assert n_sp == p_sp * (m_sp ** 2)
    assert m_sp == s_sp * u_sp * v_sp and m_sp == 3003
    assert p_sp + 1 == 2 * s_sp * (v_sp ** 2)
    assert d_sp == 819 and sp.factorint(d_sp) == {3: 2, 7: 1, 13: 1}
    assert not sp.isprime(p_sp) and sp.factorint(p_sp) == {19: 2, 61: 1}
    sig_m2 = 1
    sig_map = {}
    for q in [3, 7, 11, 13]:
        sq = sigma_prime_pow(q, 2)
        sig_map[q] = sq
        sig_m2 *= sq
    assert sig_m2 == p_sp * d_sp
    # Critère e₀ = 4 : aucun facteur de m n'a e_q = 4 (tous e_q = 1) et p n'est pas premier
    assert all(e == 1 for e in sp.factorint(m_sp).values())
    # Critère g = 7 : p ne divise aucun σ(q^2) (13, 57, 133, 183 < 22021)
    assert all(sig_map[q] % p_sp != 0 for q in [3, 7, 11, 13])
    # Critère drop_q0 : parmi d.pf = {3, 7, 13}, combien satisfont σ(q^2) ∣ d ?
    div_d = [q for q in [3, 7, 13] if d_sp % sig_map[q] == 0]
    not_div_d = [q for q in [3, 7, 13] if d_sp % sig_map[q] != 0]
    assert div_d == [3] and not_div_d == [7, 13]
    # Impossible de retirer UN seul q₀ de {3, 7, 13} pour que les 2 restants vérifient σ(q^2) ∣ d !
    assert len(not_div_d) == 2
    print(f"[D.4 OK] Filtre anti-spoof descartesSpoof = {n_sp} (p = {p_sp} = 19²·61 composite, d = {d_sp} = 3²·7·13) :")
    print(f"         • Tous e_q = 1 (ni e₀=4, ni e₀=3/g=7), p ∤ σ(q²) ∀ q ∈ {{3,7,11,13}}.")
    print(f"         • drop_q0 bloqué sur le spoof : σ(3²)=13 ∣ d, mais σ(7²)=57=3·19 ∤ d ET σ(13²)=183=3·61 ∤ d")
    print(f"           (2 facteurs fuient hors de d car p est composite ⇒ primalité de p essentielle !).")


if __name__ == "__main__":
    t0 = time.monotonic()
    test_A()
    test_B()
    test_C()
    test_D()
    dt = time.monotonic() - t0
    print("\n" + "=" * 78)
    print(f"TOUS LES TESTS A–D PASSÉS (100 % exact, zéro float) en {dt:.2f}s.")
    print("=" * 78)
