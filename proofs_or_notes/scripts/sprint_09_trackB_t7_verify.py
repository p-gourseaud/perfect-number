#!/usr/bin/env python3
"""
Sprint 09 (Track B) — Exact verification & counterexample hunting for T7
(`strategy/Strategy/Proofs/AssemblyStatusV3.lean`).

100% exact arithmetic (`int`, `fractions.Fraction`, `sympy`), ZERO `float` for verdicts.
"""

from fractions import Fraction
import sympy as sp


def radical(n: int) -> int:
    res = 1
    for p in sp.factorint(n):
        res *= p
    return res


def omega(n: int) -> int:
    return len(sp.factorint(n))


def big_omega(n: int) -> int:
    return sum(sp.factorint(n).values())


def sigma1(n: int) -> int:
    return int(sp.divisor_sigma(n, 1))


def section1_radical_hierarchy():
    print("=" * 78)
    print("VOLET 1.1 — HIERARCHIE EXACTE DES EXPOSANTS RADICAUX (T6 vs v2) & MERSENNE")
    print("=" * 78)

    exps = [
        ("1/2 (5<=alpha)", Fraction(1, 2)),
        ("7/12 (Zelinsky P3)", Fraction(7, 12)),
        ("3/5 (Zelinsky P2)", Fraction(3, 5)),
        ("5/8 (Branch H / C2)", Fraction(5, 8)),
        ("39/62 (T6 depth 2)", Fraction(39, 62)),
        ("19/30 (T6 depth 1)", Fraction(19, 30)),
        ("9/14 (Klurman v2)", Fraction(9, 14)),
        ("17/26 (Luca-Pomerance v2)", Fraction(17, 26)),
        ("2/3 (trivial)", Fraction(2, 3)),
    ]
    for i in range(len(exps) - 1):
        name1, f1 = exps[i]
        name2, f2 = exps[i + 1]
        assert f1 < f2, f"Order failure: {f1} vs {f2}"
        diff = f2 - f1
        print(f"  {name1:26s} = {str(f1):6s} < {name2:26s} = {str(f2):6s}  (gap = {diff})")

    # Exact cross-power implications for n >= 2:
    # (rad^a < n^b) => (rad^c < n^d) iff b/a < d/c, verified via integer exponent scaling
    pairs = [
        (8, 5, 62, 39),     # 5/8 -> 39/62: (rad^62)^4 = (rad^8)^31 < n^155 < n^156 = (n^39)^4
        (62, 39, 30, 19),   # 39/62 -> 19/30: (rad^30)^31 = (rad^62)^15 < n^585 < n^589 = (n^19)^31
        (30, 19, 14, 9),    # 19/30 -> 9/14: (rad^14)^15 = (rad^30)^7 < n^133 < n^135 = (n^9)^15
        (62, 39, 14, 9),    # 39/62 -> 9/14: (rad^14)^31 = (rad^62)^7 < n^273 < n^279 = (n^9)^31
        (14, 9, 26, 17),    # 9/14 -> 17/26: (rad^26)^7 = (rad^14)^13 < n^117 < n^119 = (n^17)^7
        (26, 17, 3, 2),     # 17/26 -> 2/3: (rad^3)^26 = (rad^26)^3 < n^51 < n^52 = (n^2)^26
    ]
    print("\n  Puissances croisees exactes (entiers):")
    for a, b, c, d in pairs:
        g = sp.gcd(a, c)
        m1 = c // g  # raise (rad^a < n^b) to m1
        m2 = a // g  # equals (rad^c)^m2
        assert a * m1 == c * m2
        lhs_n_exp = b * m1
        rhs_n_exp = d * m2
        assert lhs_n_exp < rhs_n_exp
        print(
            f"    rad^{a} < n^{b}  ==>  (rad^{c})^{m2} = (rad^{a})^{m1} < n^{lhs_n_exp} "
            f"< n^{rhs_n_exp} = (n^{d})^{m2}  (marge n^{rhs_n_exp - lhs_n_exp})"
        )

    # Exact constants check
    c_a5 = 968877
    c_a9 = 34453125
    c_no3 = 463203125
    assert c_a5 == 21**2 * 13**3
    assert c_a5 < 15**2 * 29**3
    assert c_a9 == 21**2 * 5**7
    assert c_a9 < 15**2 * 13**7
    assert c_no3 == 77**2 * 5**7
    assert c_no3 < 35**2 * 13**7
    assert 6125 == 5**3 * 7**2
    assert 15**5 == 759375 and (15**5) ** 2 == 225**5
    assert 225**6 == 129746337890625
    print("\n  Constantes exactes T6 vs v2:")
    print(f"    alpha >= 5 (T6): 968877 = 21^2 * 13^3 < 15^2 * 29^3 = {15**2 * 29**3} (vs v2: 6125, ratio = {Fraction(968877, 6125)})")
    print(f"    alpha >= 9 (T6): 34453125 = 21^2 * 5^7 < 15^2 * 13^7 = {15**2 * 13**7}")
    print(f"    3 nmid n   (T6): 463203125 = 77^2 * 5^7 < 35^2 * 13^7 = {35**2 * 13**7}")
    print(f"    Zelinsky P2: 15^5 = {15**5}, (15^5)^2 = 225^5 = {225**5}")
    print(f"    Zelinsky P3: 225^6 = {225**6}")

    # Even Mersenne perfect numbers k = 2, 3, 5, 7, 13, 17, 19, 31 (+ algebraic check k=6)
    print("\n  Parfaits pairs de Mersenne n = 2^(k-1) * (2^k - 1):")
    mersenne_ks = [2, 3, 5, 7, 13, 17, 19, 31]
    for k in mersenne_ks:
        M = (1 << k) - 1
        assert sp.isprime(M), f"2^{k}-1 not prime!"
        n = (1 << (k - 1)) * M
        rad_n = 2 * M
        assert radical(n) == rad_n
        # Test exact inequalities via reduced powers (avoid huge expansions when k=31? Python handles 2^1900 easily!)
        ok_62 = (rad_n**62 < n**39)
        ok_62_c = (rad_n**62 < (1 << 62) * (n**39))
        ok_30 = (rad_n**30 < n**19)
        ok_8 = (rad_n**8 < n**5)
        # Exact threshold check: rad^62 < n^39 iff M^23 < 2^(39*(k-1) - 62)
        exp2 = 39 * (k - 1) - 62
        if exp2 >= 0:
            ok_62_fast = (M**23 < (1 << exp2))
        else:
            ok_62_fast = False
        assert ok_62 == ok_62_fast
        assert ok_62_c, f"2^62 * n^39 failed at k={k}!"
        if k < 7:
            assert not ok_62, f"Unexpectedly passed rad^62 < n^39 at k={k}"
        else:
            assert ok_62, f"Failed rad^62 < n^39 at k={k}"
        print(
            f"    k={k:2d} (M_k={M if k<=19 else '2^31-1':>10}): "
            f"rad^62<n^39: {str(ok_62):5s} | rad^30<n^19: {str(ok_30):5s} | "
            f"rad^8<n^5: {str(ok_8):5s} | rad^62<2^62*n^39: {str(ok_62_c):5s} "
            f"(39(k-1)-62={exp2:4d} vs 23k={23*k:3d})"
        )
    # Check non-prime algebraic boundary k=6:
    k = 6
    M6 = (1 << 6) - 1
    assert M6**23 > (1 << (39 * (k - 1) - 62))
    print(f"    [Seuil exact k=6 (algebrique, M6=63): 63^23 > 2^{39*5-62}, donc k >= 7 est EXACTEMENT optimal]")
    print("  => [VERIFIE NUMERIQUEMENT]")


def section2_cross_bounds():
    print("\n" + "=" * 78)
    print("VOLET 1.2 — CONSEQUENCES ARITHMETIQUES CROISEES T1b + T2 + T3 + T4 + T6")
    print("=" * 78)

    # 1. bigOmega bounds under omega(n) >= 6
    assert 2 * 6 + 3 == 15
    assert 2 * 6 + 7 == 19
    assert 2 * 6 + 23 == 35
    assert 2 * 6 + 77 == 89
    print("  [1] bigOmega sous 6 <= omega(n):")
    print("      2*omega(n) + 3 >= 15 (vs 13) ; sous 5 <= alpha: 2*omega(n) + 7 >= 19 (vs 17).")

    # 2. Under m >= 984555 + alpha = 1 + p < m (2*m <= d, d odd)
    M_T2 = 984555
    D_MIN = 2 * M_T2 + 1
    assert D_MIN == 1969111 and D_MIN % 2 == 1
    # Check whether p < m AND m >= 984555 ALONE implies 1969111 * p < 2 * m^2:
    # For m = M_T2 + t (t >= 0) and p <= m - 1:
    # 2*m^2 - (2*M_T2 + 1)*(m - 1) = 2*t^2 + (2*M_T2 - 1)*t + (M_T2 + 1) > 0!
    m_edge = M_T2
    p_edge = M_T2 - 1
    lhs_edge = D_MIN * p_edge
    rhs_edge = 2 * m_edge**2
    assert lhs_edge < rhs_edge
    diff_edge = rhs_edge - lhs_edge
    assert diff_edge == M_T2 + 1

    # NOW check if p < m ALONE works for s = 1 where u >= 1405, d = u^2 >= 1974025!
    u_min = sp.integer_nthroot(D_MIN, 2)[0]
    if u_min * u_min < D_MIN:
        u_min += 1
    if u_min % 2 == 0:
        u_min += 1
    assert u_min == 1405
    assert 1403**2 == 1968409 < D_MIN < 1405**2 == 1974025
    d_s1_min = u_min**2
    # Test if d_s1_min * p < 2 * m^2 follows from p < m and m >= 984555 ALONE:
    # Counterexample: m = 984555, p = 984541 (prime ≡ 1 mod 4!)
    p_ce = 984541
    assert sp.isprime(p_ce) and p_ce % 4 == 1 and p_ce < M_T2
    assert d_s1_min * p_ce > 2 * M_T2**2
    print("\n  [2] Sous 984555 <= P.m, alpha = 1, P.p < P.m (2*P.m <= P.index, P.index impair):")
    print(f"      1969111 = 2*984555 + 1 <= P.index.")
    print(f"      - Test 'P.p < P.m + 984555 <= P.m ==> 1969111 * P.p < 2 * P.m^2' :")
    print(f"        OUI ! Au bord m = 984555, p = 984554 : 2*m^2 - 1969111*(m-1) = {diff_edge} = m + 1 > 0.")
    print(f"        Preuve directe en 1 ligne sans sigma_m_sq_lt_two_mul_m_sq, MAIS sigma_m_sq_lt_two_mul_m_sq")
    print(f"        (P.p * P.index < 2 * P.m^2, IndexABC) est STRICTEMENT PLUS FORT et INDISPENSABLE pour:")
    print(f"        (a) 1136867 * P.p < 2 * P.m^2 sans P.p < P.m (bande etroite m < p) ;")
    print(f"        (b) P.s = 1 ==> P.u >= 1405 (1403^2 = 1968409 < 1969111 < 1974025 = 1405^2) :")
    print(f"            CONTRE-EXEMPLE sans P.p*d < 2*m^2 : m = 984555, p = 984541 (premier == 1 mod 4) < m,")
    print(f"            1974025 * 984541 = {d_s1_min * p_ce} > {2 * M_T2**2} = 2 * 984555^2 !")
    print("        => [VERIFIE NUMERIQUEMENT] (et [REFUTE + CONTRE-EXEMPLE] pour la variante s=1 sans P.p*d < 2*m^2)")

    # 3. Under 10^17 <= n + alpha = 1 + p < m + g = 1
    N17 = 10**17
    # 3a) 3*n < 2*m0^6 => 2*m0^6 > 3*10^17
    print("\n  [3] Sous 10^17 <= n, alpha = 1, P.p < P.m, g = 1:")
    assert 2 * 728**6 < 3 * N17 < 2 * 729**6
    assert 2 * 738**6 > 3 * N17  # REFUTES 738^6 < 1.5*10^17 !
    # Smallest odd >= 729 with omega >= 3:
    m0_omega3_a = next(m for m in range(729, 800, 2) if omega(m) >= 3)
    assert m0_omega3_a == 735  # 3 * 5 * 7^2
    print(f"      (a) 3*n < 2*m0^6 (seuil 3*10^17) — [REFUTE + CONTRE-EXEMPLE pour le seuil 738/739 !]:")
    print(f"          2 * 728^6 = {2 * 728**6} < 3 * 10^17 = {3 * N17}")
    print(f"          2 * 729^6 = {2 * 729**6} > 3 * 10^17  ==> min entier EXACT m0 = 729 (impair, 729 = 3^6)")
    print(f"          CONTRE-EXEMPLE a '739 <= m0' : m0 = 729 (ou m0 = {m0_omega3_a} = 3*5*7^2, impair avec omega=3 < 739) !")
    print(f"          (2 * 738^6 = {2 * 738**6} > 3 * 10^17 ; 2 * 739^6 = {2 * 739**6})")

    # Compare with m0 lower bound from 1969111 <= d = sigma(m0^2) < 2*m0^2!
    assert 2 * 992**2 < D_MIN < 2 * 993**2
    assert 2 * 993**2 < d_s1_min < 2 * 994**2 < 2 * 995**2
    print(f"          BONNE NOUVELLE (comparaison) : avec 1969111 <= d = sigma(m0^2) < 2*m0^2 (via m >= 984555),")
    print(f"          2 * 992^2 = {2 * 992**2} < 1969111 < {2 * 993**2} = 2 * 993^2 ==> 993 <= m0 (STRICTEMENT PLUS FORT que 729 !)")
    print(f"          et si P.s = 1 (1974025 <= d < 2*m0^2) : 2 * 993^2 < 1974025 < 2 * 994^2, m0 impair ==> 995 <= m0.")

    # 3b) With P.s = 1: 27*n < 2*m0^6 => 2*m0^6 > 27*10^17
    assert 2 * 1051**6 < 27 * N17 < 2 * 1052**6 < 2 * 1053**6
    assert 2 * 1065**6 > 27 * N17  # REFUTES 1065^6 < 13.5*10^17 !
    m0_omega3_b = next(m for m in range(1053, 1100, 2) if omega(m) >= 3)
    assert m0_omega3_b == 1065  # 3 * 5 * 71
    print(f"      (b) Avec P.s = 1, 27*n < 2*m0^6 (seuil 27*10^17) — [REFUTE + CONTRE-EXEMPLE pour 1065/1066 !]:")
    print(f"          2 * 1051^6 = {2 * 1051**6} < 27 * 10^17 = {27 * N17}")
    print(f"          2 * 1052^6 = {2 * 1052**6} > 27 * 10^17  ==> min entier EXACT m0 = 1052 ;")
    print(f"          avec m0 impair ==> 1053 <= m0 (strictement > 995 !) ;")
    print(f"          CONTRE-EXEMPLE a '1066 <= m0' : m0 = 1053 (impair) et meme m0 = {m0_omega3_b} = 3*5*71 (impair, omega=3 < 1066) !")
    print(f"          (2 * 1065^6 = {2 * 1065**6} > 27 * 10^17 ; 2 * 1066^6 = {2 * 1066**6})")

    # 3c) Index lower bound from 10^17 <= n and 4*n < 5*d^3
    assert 5 * 430886**3 < 4 * N17 < 5 * 430887**3
    print(f"      (c) De 10^17 <= n et 4*n < 5*d^3 :")
    print(f"          5 * 430886^3 = {5 * 430886**3} < 4 * 10^17 = {4 * N17}")
    print(f"          5 * 430887^3 = {5 * 430887**3} > 4 * 10^17  ==> 430887 <= P.index (impair)")
    print(f"          (a comparer a 1136867 <= P.index via m >= 984555 : 430887 < 1136867,")
    print(f"           et via T2: 4 * 984555^2 = {4*984555**2} > {3*1136865**2 + 3*1136865} = 3*1136865^2 + 3*1136865)")
    assert 4 * 984555**2 > 3 * 1136865**2 + 3 * 1136865
    assert 4 * 984555**2 < 3 * 1136867**2 + 3 * 1136867

    # 3d) Lock A threshold K(2/11)^12
    N_V2 = 19538715893697
    assert 12**12 < N_V2 < 13**12
    assert 26**12 < N17 < 27**12
    assert 28561 == 13**4
    assert 28561**12 == 13**48
    assert 10**53 < 28561**12 < 10**54
    print(f"      (d) Seuil Lock A sur K(2/11) :")
    print(f"          12^12 = {12**12} < 19538715893697 < {13**12} = 13^12")
    print(f"          26^12 = {26**12} < 10^17          < {27**12} = 27^12")
    print(f"          (Rappel: bande etroite deja fermee inconditionnellement pour K(2/11) <= 28561 = 13^4,")
    print(f"           car 28561^12 = 13^48 = {28561**12} > 10^53)")
    print("  => [VERIFIE NUMERIQUEMENT]")


def section3_abc_exponents_and_traps():
    print("\n" + "=" * 78)
    print("VOLET 1.3 — CHAINES D'EXPOSANTS ABC (T3 + T4) & CHASSE AUX PIEGES K(1/24) < 1")
    print("=" * 78)

    # --- 3A: LockCStrataTight (omega_two_cofactor_one_ge_three_explicit_bound_lct) ---
    print("  [3A] Verification exhaustive des exposants de LockCStrataTight (l. 2313-2590):")
    # 1) P.s <= q0, e0 >= 3:
    # (4*e0 + 2)*24 - (2*e0 + 6)*25 - 25 = 46*e0 - 127
    for e0 in range(1, 20):
        exp_sle = (4 * e0 + 2) * 24 - (2 * e0 + 6) * 25 - 25
        assert exp_sle == 46 * e0 - 127
        exp_sq2 = (4 * e0 + 2) * 24 - (2 * e0 + 6) * 25
        assert exp_sq2 == 46 * e0 - 102
        if e0 <= 2:
            assert exp_sle < 0 and exp_sq2 < 0
        else:
            assert exp_sle >= 11 and exp_sle >= 2 * e0
            assert exp_sq2 >= 36
    print(f"      - P.s <= q0 : 46*e0 - 127 >= 11 et >= 2*e0 pour tout e0 >= 3 (negatif pour e0 <= 2).")
    assert Fraction(48, 11) < 5 and 48 <= 5 * 11
    print(f"        q0^11 < K(1/24)^48 < M0^48 <= (M0^5)^11  (48/11 = {Fraction(48,11)} < 5).")

    # 2) q0 = q1: per_component_abc_bound on q2 at eps = 1/24:
    # (2*e2 + 1)*24 - 2*25 = 48*e2 - 26 >= 22 for e2 >= 1
    for e2 in range(1, 20):
        assert (2 * e2 + 1) * 24 - 50 == 48 * e2 - 26 >= 22
    print(f"      - q0 = q1 (composante q2) : (2*e2+1)*24 - 50 = 48*e2 - 26 >= 22 pour tout e2 >= 1.")

    # 3) Case P.s = 1, q0 = q1:
    assert 24 + 5 * 25 == 149 <= 7 * 22 == 154
    assert Fraction(149, 22) < 7
    assert 5 + 7 == 12 <= 23
    print(f"      - Cas s = 1, q0 = q1 : q1 < M0^5, q2^22 < M0^(24+125) = M0^149 <= M0^154 = (M0^7)^22")
    print(f"        (149/22 = {Fraction(149,22)} < 7) ==> rad(d) = q1*q2 < M0^12 <= M0^23.")

    # 4) Case P.s = 1, q0 = q2 and Case P.s = q1, q0 = q2:
    assert 5 + 5 == 10 <= 23
    print(f"      - Cas (s = 1, q0 = q2) et (s = q1, q0 = q2) : q1 < q2 < M0^5 ==> rad(d) < M0^10 <= M0^23.")

    # 5) Case P.s = q2, q0 = q1 (e0 = 3 vs e0 >= 4):
    assert 46 * 3 - 102 == 36
    assert 36 * 22 == 792
    assert 48 * 22 == 1056
    assert 25 * 22 == 550
    assert 22 * 25 == 550
    assert 24 * 25 == 600
    assert 25 * 25 == 625
    assert 1056 + 600 == 1656
    assert 792 - 625 == 167 > 0
    assert Fraction(1656, 167) < 10 and 1656 <= 10 * 167 == 1670
    assert 24 + 10 * 25 == 274 <= 13 * 22 == 286
    assert Fraction(274, 22) == Fraction(137, 11) < 13
    assert 10 + 13 == 23
    print(f"      - Cas s = q2, q0 = q1, e0 = 3 (cas critique) :")
    print(f"        46*3 - 102 = 36 ; 36*22 = 792 > 625 = 25*25 ; 792 - 625 = 167 ;")
    print(f"        1656/167 = {Fraction(1656, 167)} (< 10, 1656 <= 1670) ==> q1 < M0^10 ;")
    print(f"        (24 + 250)/22 = {Fraction(274, 22)} (< 13, 274 <= 286) ==> q2 < M0^13 ;")
    print(f"        rad(d) = q1*q2 < M0^10 * M0^13 = M0^23.")

    # Compare e0 >= 4:
    exp_e4 = 46 * 4 - 102
    assert exp_e4 == 82
    assert 82 * 22 - 625 == 1179
    assert Fraction(1656, 1179) < 2
    assert Fraction(24 + 2 * 25, 22) < 4
    print(f"      - Cas s = q2, q0 = q1, e0 >= 4 : 46*4 - 102 = 82, 82*22 - 625 = 1179,")
    print(f"        1656/1179 = {Fraction(1656, 1179)} < 2 ==> q1 < M0^2, q2 < M0^4, rad(d) < M0^6 <= M0^23.")

    # 6) Check edge case e0 = 2, s = 1, q0 % 4 = 1 (and why e0 = 2 cannot use the abc bound):
    print("\n      - Verification du cas bord (e0 = 2, s = 1, q0 % 4 = 1, q0 = q1 ?):")
    # Check mod 8 for ALL odd q0 ≡ 1 (mod 4):
    for r in [1, 5]:
        s4 = (1 + r + r**2 + r**3 + r**4) % 8
        assert s4 == 5, f"Unexpected sigma(q^4) mod 8 = {s4}"
    # Check mod 8 for all odd v: 2 * s * v^2 ≡ 2 * s (mod 8)
    # If p ≡ 5 (mod 8), p + 1 ≡ 6 (mod 8) => 2*s ≡ 6 (mod 8) => s ≡ 3 (mod 4) => s != 1!
    for v_mod8 in [1, 3, 5, 7]:
        assert (v_mod8**2) % 8 == 1
        for s_mod4 in [1, 3]:
            if (2 * s_mod4 * v_mod8**2) % 8 == 6:
                assert s_mod4 == 3
    # Also check ALL e0 with P.s = 1 and q0 % 4 = 1:
    # P.s = 1 => p + 1 = 2*v^2 ≡ 2 (mod 16) => p ≡ 1 (mod 16) => p ≡ 1 (mod 8).
    # For q0 ≡ 1 or 5 (mod 8), sigma(q0^(2*e0)) ≡ 1 (mod 8) iff 4 | e0.
    # And 2*e0 + 1 must be prime (since p = sigma(q0^(2*e0)) is prime), so e0 != 4 (2*4+1=9), thus e0 >= 8!
    valid_e0_s1_q1 = []
    for e0 in range(1, 25):
        if sp.isprime(2 * e0 + 1):
            # check if sigma(q^(2e0)) ≡ 1 (mod 8) possible for q ≡ 1 or 5 (mod 8)
            for qm in [1, 5]:
                val = sum(pow(qm, i, 8) for i in range(2 * e0 + 1)) % 8
                if val == 1:
                    valid_e0_s1_q1.append((e0, qm))
    assert min(e for e, _ in valid_e0_s1_q1) == 8
    # And why e0 = 2 fails the abc bound for ALL eps > 0:
    # LHS exp = 4*e0 + 2 = 10, RHS exp = (2*e0 + 6)*(1 + eps) = 10*(1 + eps) > 10!
    assert (4 * 2 + 2) == (2 * 2 + 6) == 10
    print("        * (e0 = 2, s = 1, q0 % 4 = 1) est EXCLU : q0 == 1 (mod 4) ==> sigma(q0^4) == 5 (mod 8)")
    print("          ==> P.p == 5 (mod 8) ==> 2*P.s == 6 (mod 8) ==> P.s == 3 (mod 4) ==> P.s != 1 !")
    print(f"        * Plus generalement, P.s = 1 et q0 == 1 (mod 4) force 4 | e0 et (2*e0+1) premier ==> e0 >= 8")
    print(f"          (premiers (e0, q0%8) admissibles < 25 : {valid_e0_s1_q1[:6]}).")
    print("        * En revanche, (e0 = 2, s = q2 != 1, q0 = q1) reste HORS PORTEE de la borne abc de T3 :")
    print("          4*e0 + 2 = 10 <= 10*(1 + eps) pour tout eps > 0 (reste donc dans l'oracle residuel hResC_omega2).")

    # --- 3B: LockBTightBounds (hB_S) vs AssemblyStatusV2 (hB_sB, hB_sA) ---
    print("\n  [3B] Verification des exposants de LockBTightBounds (eps = 1/24) & chasse aux pieges:")
    # Verify ALL exponent inequalities for alpha = 4*t + 1 >= 5 (k = 2*t + 1)
    for t in range(1, 50):
        alpha = 4 * t + 1
        k = (alpha + 1) // 2
        assert 2 * k == alpha + 1 and k % 2 == 1
        # sB: 23*k - 50 >= 3*alpha, and 5*(23*k - 50) >= 19*alpha
        assert 23 * k - 50 >= 3 * alpha
        assert 5 * (23 * k - 50) >= 19 * alpha
        if alpha >= 9:
            assert 23 * k - 50 >= 7 * alpha
            # sA: 23*k - 75 >= 4*alpha
            assert 23 * k - 75 >= 4 * alpha
        if alpha >= 17:
            assert 23 * k - 50 >= 9 * alpha
            assert 23 * k - 75 >= 7 * alpha
            if k % 3 == 0:
                r = k // 3
                assert r >= 3 and r % 2 == 1 and alpha == 6 * r - 1
                # s0: 23*r - 50 >= alpha (and >= 2*alpha for alpha >= 29)
                assert 23 * r - 50 >= alpha
                if alpha >= 29:
                    assert 23 * r - 50 >= 2 * alpha
                # s1, s2: 44*r - 50 >= 4*alpha
                assert 44 * r - 50 >= 4 * alpha
    print("      - Toutes les inegalites d'exposants pour sB (alpha>=5), sA (alpha>=9), s0/s1/s2 (alpha>=17, 3|k)")
    print("        verifiees exactement pour alpha in {5, 9, ..., 197}.")
    print(f"        Cas serre sB (alpha=5, k=3): 5*(23*3 - 50) = 95 == 19*5 ; 23*3 - 50 = 19 >= 15 = 3*5.")
    print(f"        Cas serre s0 (alpha=17, r=3): 23*3 - 50 = 19 >= 17 = alpha (d'ou p^alpha < M et n < M^3 !).")

    # Check the 5 constants against M = 3^25 * K(1/24)^48 * (max S 1)^25:
    # sB: 3^25 * K^48 * sB^25 <= M
    # sA: 1    * K^48 * sA^25 <= M
    # s0: 3^25 * K^48 * s0^25 <= M
    # s1: 2^25 * K^48 * s1^25 <= M  (2^25 < 3^25)
    # s2: 1    * K^48 * s2^25 <= M  (and LHS has extra 4^25 >= 1)
    assert 1 <= 2**25 <= 3**25 and 1 <= 4**25

    # TRAP HUNT 1: Purely algebraic K(1/24) < 1 (WITHOUT using hABC on a concrete triple)
    print("\n  [3C] CHASSE AUX PIEGES sur K(1/24) < 1 et comparaison hB_S vs hB_sB / hB_sA :")
    K_tiny = Fraction(1, 10**10)
    M_tiny = Fraction(3**25) * (K_tiny**48) * Fraction(1**25)
    assert M_tiny < 1 and M_tiny**3 < M_tiny
    K_half = Fraction(1, 2)
    M_half = Fraction(3**25) * (K_half**48)
    assert M_half < 1 and M_half**3 < M_half
    print(f"      - PIEGE ALGEBRIQUE (sans exploiter hABC sur un triplet) : [REFUTE + CONTRE-EXEMPLE]")
    print(f"        Pour S = 1 et K(1/24) = 1/2 : M = 3^25 / 2^48 = {M_half} < 1, donc M^3 < M (M <= M^3 FAUX !).")
    print(f"        Pour S = 1 et K(1/24) = 10^-10 : M = 3^25 * 10^-480 << 1, 1 <= M FAUX et M <= M^3 FAUX !")
    print(f"        MAIS dans LockBTightBounds.lean (`s_factor_abc_lt_M_lbt`), on N'UTILISE JAMAIS `1 <= M` ni `M <= M^3` :")
    print(f"        on prouve `(p^alpha : R) < M` puis `n < (p^alpha)^3 < M^3 <= B` directement via `pow_lt_pow_left0` !")
    print(f"        (Et pour la finitude l. 2579, il prend `max M (M^3)`.)")

    # TRAP HUNT 2: Does EffectiveABCConjectureStmt K actually FORBID K(1/24) <= 1?
    # Triple (a, b, c) = (1, 8, 9): gcd(1, 8) = 1, rad(1*8*9) = rad(72) = 6.
    # hABC(1/24) => 9 < K(1/24) * 6^(25/24) => K(1/24)^24 > 9^24 / 6^25 = 3^23 / 2^25.
    ratio_1_24 = Fraction(9**24, 6**25)
    assert ratio_1_24 == Fraction(3**23, 2**25)
    assert ratio_1_24 > 2805
    # Also check for eps = 1/6, 1/8, 2/11:
    ratio_1_6 = Fraction(9**6, 6**7)
    ratio_1_8 = Fraction(9**8, 6**9)
    ratio_2_11 = Fraction(9**11, 6**13)
    assert ratio_1_6 > 1 and ratio_1_8 > 1 and ratio_2_11 > 1
    # Lower bound on M forced by hABC:
    M_min_hABC = Fraction(3**25) * (ratio_1_24**2)
    assert M_min_hABC == Fraction(3**71, 2**50)
    assert M_min_hABC > 6 * 10**18
    print(f"\n      - FAIT STRUCTUREL SOUS `EffectiveABCConjectureStmt K` : K(1/24) > 1 EST FORCE !")
    print(f"        Triplet copremier (1, 8, 9) (rad(72) = 6) :")
    print(f"          K(1/24)^24 > 9^24 / 6^25 = 3^23 / 2^25 = {ratio_1_24} (> 2805) ==> K(1/24) > 1 !")
    print(f"          De meme: K(1/6)^6 > 9^6/6^7 = {ratio_1_6} > 1 ; K(1/8)^8 > 9^8/6^9 = {ratio_1_8} > 1 ;")
    print(f"                   K(2/11)^11 > 9^11/6^13 = {ratio_2_11} > 1.")
    print(f"          Donc sous hABC, M = 3^25 * K(1/24)^48 * (max S 1)^25 > 3^71 / 2^50 > 6.67 * 10^18 >> 1,")
    print(f"          et donc `M < M^3` est en realite TOUJOURS VRAI sous hABC !")

    # TRAP HUNT 3: Comparing hB_S (LockBTightBounds) vs hB_sB / hB_sA (AssemblyStatusV2)!
    # Even for CONSTANT K(eps) = c >= 1 and S >= 1:
    # hB_S  = (3^25 * c^48 * S^25)^3 = 3^75  * c^144 * S^75
    # hB_sB = (3^42 * c^72 * S^42)^3 = 3^126 * c^216 * S^126  (since 2187 = 3^7, 2187^6 = 3^42)
    # hB_sA = (       c^80 * S^45)^3 =         c^240 * S^135
    assert 2187 == 3**7 and 2187**6 == 3**42
    c_test = Fraction(2, 1)
    S_test = 10
    val_hB_S = (3**25 * c_test**48 * S_test**25) ** 3
    val_hB_sB = (2187**6 * c_test**72 * S_test**42) ** 3
    val_hB_sA = (c_test**80 * S_test**45) ** 3
    assert val_hB_S < val_hB_sB
    assert val_hB_S < val_hB_sA
    # Check at c = 1, S = 1: hB_sA = 1 < hB_S = 3^75 < hB_sB = 3^126
    assert (1**80 * 1**45)**3 < (3**25)**3 < (2187**6)**3
    # And for non-monotone K: K(1/24) = 2, K(1/6) = 10^100, K(1/8) = 10^100 -> hB_S << hB_sB, hB_sA!
    print(f"\n      - PIEGE DE FUSION V3 (hB_S vs hB_sB / hB_sA) : [REFUTE + CONTRE-EXEMPLE]")
    print(f"        `hB_S` (3^75 * K(1/24)^144 * S^75) N'IMPLIQUE PAS `hB_sB` (3^126 * K(1/6)^216 * S^126)")
    print(f"        NI `hB_sA` (K(1/8)^240 * S^135) :")
    print(f"        (1) Meme pour K constante = 2 et S = 10 : hB_S < hB_sA et hB_S < hB_sB (hB_S est PLUS SERREE !).")
    print(f"        (2) `EffectiveABCConjectureStmt K` n'impose AUCUNE monotonie de K(eps) entre 1/24, 1/8 et 1/6.")
    print(f"        ==> RECOMMANDATION : AssemblyStatusV3 NE DOIT PAS deleguer a `AssemblyStatusV2.close_locks_bc_v2`")
    print(f"            avec `hB_S`, mais appeler directement `LockBTightBounds.no_odd_perfect_of_effective_abc_and_lock_b_tight`")
    print(f"            (ou reutiliser `alpha_ge_five_half_equations_abc_one_twentyfourth_bounds` +")
    print(f"            `alpha_ge_seventeen_mod_six_eq_five_individual_factor_abc_bounds`) !")


def section4_antispoof_and_witnesses():
    print("\n" + "=" * 78)
    print("VOLET 1.4 — BATTERIE ANTI-SPOOF (descartesSpoof) & TEMOINS LIMITES T3/T4")
    print("=" * 78)

    # Descartes spoof
    m_spoof = 3 * 7 * 11 * 13
    p_spoof = 22021
    N = p_spoof * m_spoof**2
    F = p_spoof * m_spoof
    assert m_spoof == 3003
    assert p_spoof == 19**2 * 61 and not sp.isprime(p_spoof)
    assert N == 198585576189
    assert F == 66129063
    rad_N = radical(N)
    assert rad_N == 3 * 7 * 11 * 13 * 19 * 61 == 3480477
    assert sigma1(m_spoof**2) % p_spoof == 0
    d_spoof = sigma1(m_spoof**2) // p_spoof
    assert d_spoof == 819 == 91 * 3**2
    assert (p_spoof + 1) // 2 == 91 * 11**2
    s_spoof = 91
    assert omega(N) == 6
    assert big_omega(N) == 11
    assert omega(d_spoof) == 3

    # Separation against ALL v3 + T1b + T2 bounds
    assert N < 19538715893697 < 10**17
    assert m_spoof < 57057 < 57915 < 984555  # 57057 = true square part 3*7*11*13*19
    assert d_spoof < 38611 < 66875 < 115831 < 430887 < 1136867 < 1969111
    assert s_spoof < 217
    assert radical(m_spoof) == 3003 and not (15 * radical(m_spoof) <= m_spoof)
    assert big_omega(N) < 13 < 15 == 2 * omega(N) + 3
    assert sigma1(N) != 2 * N  # not perfect
    assert 61**2 * 57057**2 < 225 * rad_N**2
    for q in [3, 7, 11, 13]:
        assert sigma1(q**2) % p_spoof != 0

    # Formal base product F violates ALL radical bounds of T6, whereas true rad(N) satisfies rad^8 < N^5 and rad^62 < N^39
    assert N**19 < F**30 and (2**30) * (N**19) < F**30
    assert N**39 < F**62 and (2**62) * (N**39) < F**62
    assert N**5 < F**8 and 81 * (N**5) < 8 * (F**8)
    assert N**3 < (15**5) * (F**5)
    assert N**7 < (225**6) * (F**12)
    assert N < 968877 * (F**2)
    assert rad_N**8 < N**5 and rad_N**62 < N**39 and rad_N**30 < N**19
    assert N < 968877 * (rad_N**2)  # expected since alpha=1, not >= 5

    print("  [descartesSpoof] Tous les invariants exacts certifies :")
    print(f"    N = {N} (< 19538715893697 < 10^17), F = {F}, rad(N) = {rad_N}")
    print(f"    m = {m_spoof} (vrai m = 57057 < 57915 < 984555), d = {d_spoof} (< 115831 < 1136867 < 1969111), s = {s_spoof} (< 217)")
    print(f"    omega(N) = 6 (passe T1b !), MAIS bigOmega(N) = 11 < 13 < 15 = 2*omega(N) + 3 (tue par Brauer/T1b !)")
    print(f"    F viole 19/30, 39/62, 2^62*N^39, 5/8, 81*N^5<8*F^8, 15^5*F^5, 225^6*F^12, 968877*F^2 ;")
    print(f"    vrai rad(N) satisfait rad(N)^8 < N^5 et rad(N)^62 < N^39, mais N < 968877*rad(N)^2.")

    # Boundary witnesses of T4 (p = 5, 17, 41, 89, 313)
    assert sigma1(5**5) == 2 * 217 * 3**2
    assert 21 * 31 == 651
    assert 217**25 < (2**25) * (13**63)
    assert (2**25) * (5**63) < 217**25

    assert sp.isprime(313) and 313 % 24 == 1 and 313**2 + 313 + 1 == 3 * 181**2
    assert sp.isprime(41) and 41 % 24 == 17 and (41 + 1) // 2 == 21 and 21 % 12 == 9
    assert sigma1(41**4) == 5 * 579281 and 579281 % 5 != 0
    assert sp.isprime(89) and 89 % 24 == 17 and (89 + 1) // 2 == 45 == 5 * 3**2 and 5 % 12 == 5
    assert sp.isprime(17) and 17 % 9 == 8 and (17**5 + 1) // 2 == 9 * 78881 and 78881 % 3 != 0

    print("\n  [Temoins frontieres T4 (p = 5, 17, 41, 89, 313)] Tous certifies exactement :")
    print("    p = 5   : sigma(5^5) = 2 * 217 * 3^2, 2^25 * 5^63 < 217^25 < 2^25 * 13^63")
    print("    p = 313 : 313 % 24 = 1, 313^2 + 313 + 1 = 3 * 181^2 (s2 = 3 !)")
    print("    p = 41  : 41 % 24 = 17, (41+1)/2 = 21 == 9 (mod 12), sigma(41^4) = 5 * 579281 (5 || sA)")
    print("    p = 89  : 89 % 24 = 17, (89+1)/2 = 45 = 5 * 3^2 (s0 = 5 == 5 mod 12)")
    print("    p = 17  : 17 % 9 = 8, (17^5 + 1)/2 = 9 * 78881 (v3 = 2, 3 nmid sB)")

    # Witnesses sigma(q^(2e)) of T3
    assert sigma1(5**4) == 11 * 71 == 5**4 + 5**3 + 5**2 + 5 + 1
    assert sigma1(7**2) == 57 == 3 * 19
    assert sigma1(11**4) == 5 * 3221 and sigma1(11**4) % 16 == 9
    assert sigma1(3**4) == 11**2
    # Check multiplicative order of 3 mod {7, 17, 19, 29, 31} and 5 mod {7, 13, 17, 23, 29} are all EVEN
    # (which is equivalent to: no odd power is ≡ 1 mod q!)
    for q in [7, 17, 19, 29, 31]:
        ord3 = sp.n_order(3, q)
        assert ord3 % 2 == 0, f"ord_q(3) odd for q={q}!"
    for q in [7, 13, 17, 23, 29]:
        ord5 = sp.n_order(5, q)
        assert ord5 % 2 == 0, f"ord_q(5) odd for q={q}!"
    print("\n  [Temoins T3 sigma(q^(2e)) et ordres multiplicatifs] Tous certifies exactement :")
    print("    sigma(5^4) = 11*71, sigma(7^2) = 57, sigma(11^4) = 5*3221 (== 9 mod 16), sigma(3^4) = 11^2.")
    print("    ord_q(3) pair pour q in {7,17,19,29,31} ; ord_q(5) pair pour q in {7,13,17,23,29}.")
    print("  => [VERIFIE NUMERIQUEMENT]")


if __name__ == "__main__":
    section1_radical_hierarchy()
    section2_cross_bounds()
    section3_abc_exponents_and_traps()
    section4_antispoof_and_witnesses()
    print("\n" + "=" * 78)
    print("RESUME GLOBAL SCRIPT : TOUTES LES ASSERTIONS EXACTES PASSENT (0 float).")
    print("=" * 78)
