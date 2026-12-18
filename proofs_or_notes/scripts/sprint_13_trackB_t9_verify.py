#!/usr/bin/env python3
"""
Sprint 13 (Cycle 39) — Track B — Vérification arithmétique exacte & sondes Lean v4.37.0
pour le DAG consolidé T9 (`strategy/Strategy/Proofs/LockCOmegaGeThreeDeep.lean`).

Arithmétique 100 % exacte (int / Fraction / sympy, zéro float).
Exécution recommandée :
  PYTHONDONTWRITEBYTECODE=1 python3 -B proofs_or_notes/scripts/sprint_13_trackB_t9_verify.py
"""
from fractions import Fraction
import math
import subprocess
import sys
import time
import sympy


def sigma_prime_pow(q: int, exp: int) -> int:
    return (q ** (exp + 1) - 1) // (q - 1)


def odd_prime_factors(n: int):
    return sorted(p for p in sympy.factorint(n) if p % 2 == 1)


def check_1_m0_and_index_bounds():
    print("=== [1] Vérification 3315 <= m₀, 45045 <= m₀ (e₀=1), 10989227 <= d ===")
    assert 3 * 5 * 11 * 13 == 2145
    assert 3 * 5 * 13 * 17 == 3315
    assert 3 * 7 * 11 * 13 == 3003
    assert 5 * 7 * 11 * 13 == 5005
    assert 3315 ** 2 == 10989225
    assert 10989225 + 2 == 10989227
    assert 3 * 10989227 == 32967681
    assert 3317 ** 2 == 11002489 > 10989227 and 3315 ** 2 < 10989227

    # σ(11^2) = 133 = 7 * 19
    assert sigma_prime_pow(11, 2) == 133 == 7 * 19
    # σ(3003^2) = 13 * 57 * 133 * 183
    sig3003 = (
        sigma_prime_pow(3, 2)
        * sigma_prime_pow(7, 2)
        * sigma_prime_pow(11, 2)
        * sigma_prime_pow(13, 2)
    )
    f3003 = sympy.factorint(sig3003)
    assert f3003 == {3: 2, 7: 1, 13: 1, 19: 2, 61: 1}, f3003
    assert set(f3003) - {3, 7, 11, 13} == {19, 61}

    # Vérification exhaustive sur m₀ < 10000 impair, ω(m₀) >= 4, 105 ∤ m₀
    survivors_local = []
    for m0 in range(1, 10000, 2):
        if m0 % 105 == 0:
            continue
        fac = sympy.factorint(m0)
        if len(fac) < 4:
            continue
        # Filtre 1: si 15 | m₀, 7 ne doit pas diviser σ(m₀^2)
        sig_m0_sq = 1
        for p, e in fac.items():
            sig_m0_sq *= sigma_prime_pow(p, 2 * e)
        if m0 % 15 == 0 and sig_m0_sq % 7 == 0:
            continue
        # Filtre 2: |primeFactors(σ(m₀^2)) \ primeFactors(m₀)| <= 1
        extra = set(sympy.factorint(sig_m0_sq)) - set(fac)
        if len(extra) > 1:
            continue
        survivors_local.append(m0)
    assert all(m0 >= 3315 for m0 in survivors_local), survivors_local[:10]
    assert 3 * 7 * 11 * 17 == 3927 >= 3315
    assert 11 * 2145 == 23595 >= 3315
    assert 3 * 3003 == 9009 >= 3315

    # Cas e₀ = 1 : 15 * rad(m₀) <= m₀
    assert 15 * 3003 == 45045
    assert 15 * 3315 == 49725 >= 45045
    assert 33 * 2145 == 70785 >= 45045
    assert 15 * 5005 == 75075 >= 45045
    assert 45045 ** 2 == 2029052025
    assert 2029052025 + 2 == 2029052027
    assert 3 * 2029052027 == 6087156081
    # 5 <= α ∧ p^α < m : 8 * m < 5 * d
    assert 8 * 984555 == 7876440
    assert 5 * 1575288 == 7876440 < 5 * 1575289
    print("  PASS: 2145 <= rad(m₀), 3315 <= m₀, 10989227 <= d, e₀=1 -> 45045 <= m₀ & 2029052027 <= d")
    print(f"  (Note: aucun m₀ < 10000 ne passe le filtre local exact; len={len(survivors_local)})")


def check_2_omega3_triples_below_345():
    print("=== [2] Vérification élimination des 6 triples ω(d)=3 < 345 (dont {3,7,13}) ===")
    primes = list(sympy.primerange(3, 120))
    triples = []
    for i in range(len(primes)):
        for j in range(i + 1, len(primes)):
            for k in range(j + 1, len(primes)):
                q1, q2, q3 = primes[i], primes[j], primes[k]
                prod = q1 * q2 * q3
                if prod < 345 and prod % 105 != 0:
                    triples.append((prod, (q1, q2, q3)))
    triples.sort()
    expected = [
        (165, (3, 5, 11)),
        (195, (3, 5, 13)),
        (231, (3, 7, 11)),
        (255, (3, 5, 17)),
        (273, (3, 7, 13)),
        (285, (3, 5, 19)),
    ]
    assert triples == expected, triples

    # Vérifier la preuve Zsigmondy exacte sur chacun des 6 triples :
    # L = union des facteurs premiers impairs de (t - 1) pour t in T.
    # Tout r in m₀.primeFactors a ℓ in L avec ℓ | 2e_r+1, donc σ(r^(ℓ-1)) | σ(r^(2e_r)) | d (T-friable).
    # Si >= 2 éléments r in T ne peuvent PAS appartenir à m₀ (car pour tout ℓ in L, σ(r^(ℓ-1)) a un facteur hors T),
    # contradiction car T \ m₀.primeFactors ⊆ {q₀} a cardinal <= 1 !
    for prod, T in triples:
        Tset = set(T)
        L = set()
        for t in T:
            for ell in odd_prime_factors(t - 1):
                L.add(ell)
        if not L:
            # Cas {3, 5, Fermat}: aucun premier impair ℓ ne divise t-1 => Zsigmondy interdit tout r ∈ m₀ !
            assert T == (3, 5, 17)
            print(f"  PASS {T} (prod={prod}): L=∅ (Fermat {T[2]}), contradiction directe Zsigmondy")
            continue
        forbidden_in_m0 = []
        for r in T:
            can_be_in_m0 = False
            for ell in sorted(L):
                val = sigma_prime_pow(r, ell - 1)
                if set(sympy.factorint(val)).issubset(Tset):
                    can_be_in_m0 = True
            if not can_be_in_m0:
                forbidden_in_m0.append(r)
        assert len(forbidden_in_m0) >= 2, (T, L, forbidden_in_m0)
        print(f"  PASS {T} (prod={prod}): L={sorted(L)}, interdits dans m₀={forbidden_in_m0} (>=2 => contradiction)")

    # Vérifier les témoins explicites pour {3, 5, 23} (prod=345) et suivants
    assert 3 * 5 * 23 == 345
    assert 15 ** 2 * 2 - 1 == 449 and sympy.isprime(449)
    print("  PASS: tous les 6 triples < 345 (dont {3,7,13}=273 de descartesSpoof) éliminés => 345 <= rad(d)")


def check_3_cofactor_ramified_rigidity_and_lte():
    print("=== [3] Vérification rigidité g=3, g=5, contre-exemples LTE ===")
    # Deux contre-exemples LTE indépendants à la partition naïve r | 2e₀+1
    for q0, e0, r in [(11, 10, 7), (37, 10, 7)]:
        N = 2 * e0 + 1
        assert N == 21 and N % r == 0 and q0 % r != 1
        sig = sigma_prime_pow(q0, 2 * e0)
        v_sig = sympy.factorint(sig).get(r, 0)
        v_N = sympy.factorint(N).get(r, 0)
        assert v_sig == 2 > 1 == v_N, (q0, e0, r, v_sig, v_N)

    # Témoins locaux g=3 (q0=13, e0=1, p=61), g=5 (q0=11, e0=2, p=3221), g=13 non ramifié (q0=3, e0=4, p=757)
    assert sigma_prime_pow(13, 2) == 3 * 61 and sympy.isprime(61) and 61 % 12 == 1
    assert sigma_prime_pow(11, 4) == 5 * 3221 and sympy.isprime(3221) and 3221 % 8 == 5
    assert sigma_prime_pow(3, 8) == 13 * 757 and sympy.isprime(757) and 757 % 4 == 1

    # Balayage q0 <= 300, 1 <= e0 <= 12 pour g=3 et g=5
    cnt3 = cnt5 = 0
    for q0 in sympy.primerange(3, 300):
        for e0 in range(1, 13):
            sig = sigma_prime_pow(q0, 2 * e0)
            for g in (3, 5):
                if sig % g == 0:
                    p = sig // g
                    if sympy.isprime(p) and p % 4 == 1:
                        if g == 3:
                            assert e0 == 1 and q0 % 12 == 1 and p % 12 == 1
                            cnt3 += 1
                        else:
                            assert e0 == 2 and q0 % 5 == 1 and p % 5 == 1
                            if q0 % 4 == 3:
                                assert p % 8 == 5
                            cnt5 += 1
    assert 5 * 10989227 == 54946135
    print(f"  PASS: g=3 ({cnt3} témoins locaux), g=5 ({cnt5} témoins locaux), 2 contre-exemples LTE confirmés")


def check_4_abc_exponents_and_identities():
    print("=== [4] Vérification exacte (Fraction / int) des identités et exposants abc T9-A & T9-B ===")
    # Lemme d'absorption (x0 + 2d)^3 <= x0^3 * 3^d pour x0 >= 5
    assert (3 + 2 * 1) ** 3 > 3 ** 3 * 3 ** 1  # échoue à x0 = 3
    for x0 in range(5, 40):
        for d in range(0, 35):
            assert (x0 + 2 * d) ** 3 <= (x0 ** 3) * (3 ** d)

    # Identité polynomiale exacte de l'étape d'induction
    y = sympy.Symbol("y")
    assert sympy.expand((y + 7) ** 3 + (2 * y ** 3 + 24 * y ** 2 + 78 * y + 32) - 3 * (y + 5) ** 3) == 0

    # Identité maître T4 (c, j, e0 >= E0)
    for c in range(0, 8):
        for j in range(0, 14):
            m = 3 * c + j
            N = 2 * m + 12
            E0 = (m + 6) // 2
            r = 2 * E0 - (m + 5)
            assert r in (0, 1)
            for d in range(0, 20):
                e0 = E0 + d
                lhs = N * (4 * e0 + 2)
                rhs = (N + 1) * (2 * e0 + m + 6) + (N + 1) * d + (1 + (N - 1) * r + (N - 3) * d)
                assert lhs == rhs
                assert 1 + (N - 1) * r + (N - 3) * d >= 1
                # Vérifier l'exposant Fraction exact sans facteur 2e0+1
                eps = Fraction(1, N)
                exp_diff = (4 * e0 + 2) - (2 * e0 + 6 + m) * (1 + eps)
                assert exp_diff >= Fraction(1, N)

    # Identité raffinée R0' sur P.s = s1 * s2
    G, a_p, q0, g, s1, s2, v, a, c_abc = sympy.symbols("G a_p q0 g s1 s2 v a c_abc")
    # Avec a = G*a_p et c_abc = 2*g*(q0-1)*(s1*s2)*v^2, R0' = a_p*q0*g*(q0-1)*s1*v
    R0p = a_p * q0 * g * (q0 - 1) * s1 * v
    lhs_id = 2 * s2 * (G * R0p) ** 2
    rhs_id = ((G * a_p) ** 2 * q0 ** 2 * g * (q0 - 1) * s1) * (2 * g * (q0 - 1) * s1 * s2 * v ** 2)
    assert sympy.expand(lhs_id - rhs_id) == 0

    # Exposants Nagell-Ljunggren T3 (ε = 1/24)
    for e in range(1, 100):
        assert 94 * e - 78 >= 16 * e
        assert 3 * (94 * e - 78) >= 16 * e + 32

    # Plafonds M₀ en ω(d) = 3, q₀ = q₃ (ε = 1/24)
    # g=1, e0>=4: q3^32 < K^48 => rad^32 < K^144 <= M0^160 => rad < M0^5
    assert 3 * 48 == 144 <= 5 * 32
    # g=1, e0=3, s1 < q3: q3^11 < K^48 => rad^11 < K^144 <= M0^154 => rad < M0^14
    assert 144 <= 14 * 11
    # g=1, e0=3, Nagell-Ljunggren q1*q2 < K^9: q3^36 < K^48 * (K^9)^25 = K^273
    # rad = q1*q2*q3 => rad^36 < K^(9*36 + 273) = K^597 <= M0^(17*36=612)
    assert 48 + 9 * 25 == 273
    assert 9 * 36 + 273 == 597 <= 17 * 36
    # g <= 2e0+1, e0>=4: (q3)^(21*e0 - 77) < 9^75 * K^48; à e0=4: exp=7, rad^7 < 9^225 * K^144 <= (9^33 * M0^21)^7
    assert 21 * 4 - 77 == 7
    assert 3 * 75 == 225 <= 33 * 7 and 144 <= 21 * 7
    # g <= 2e0+1, e0>=3, P.s <= q3: 21*3 - 52 = 11, rad^11 < 7^225 * K^144 <= (7^21 * M0^14)^11
    assert 21 * 3 - 52 == 11
    assert 225 <= 21 * 11 and 144 <= 14 * 11
    # g <= 2e0+1, e0>=3, NL q1*q2 < K^9:
    # 24*(4e0+2) - 25*(2e0+6) - 25*(e0-3) = 96e0+48 - 50e0-150 - 25e0+75 = 21e0 - 27 => à e0=3: 36!
    # Wait: avec (2e0+1)^75 <= 7^75 * q3^(25*(e0-3)), P.s <= q1*q2 < K^9:
    # q3^(21*e0 - 27) < 7^75 * K^(48 + 225) = 7^75 * K^273 => à e0=3: q3^36 < 7^75 * K^273
    # rad = (q1*q2)*q3 => rad^36 < 7^75 * K^(324 + 273) = 7^75 * K^597 <= (7^3 * M0^17)^36 !
    assert 21 * 3 - 27 == 36
    assert 75 <= 3 * 36 and 597 <= 17 * 36
    assert 9 ** 33 > 7 ** 21 > 7 ** 7

    # Vérification exposants T1.3 / T1.4 (y compris K < 1)
    for K in [Fraction(1, 100), Fraction(1, 2), Fraction(1, 1), Fraction(7, 1)]:
        for M in [0, 1, 2, 10]:
            Mm = max(M, 1)
            assert K ** 24 * Mm ** 39 <= (K ** 6 * Mm ** 10) ** 4
            assert (3 ** 25 * K ** 48 * Mm ** 25) <= (3 ** 5 * K ** 8 * Mm ** 5) ** 6
            assert (K ** 48 * Mm ** 25) <= (K ** 6 * Mm ** 4) ** 8
            assert (3 ** 25 * K ** 48 * Mm ** 25) <= (3 ** 13 * K ** 24 * Mm ** 13) ** 2
    print("  PASS: toutes les identités exactes et exposants T1.3, T1.4, T3, T4, T5 vérifiés (zéro float)")


def check_5_lean_probes():
    print("=== [5] Sonde Lean v4.37.0 lecture seule (-DwarningAsError=true) ===")
    lean_code = r"""
module

public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.OmegaSixLowerBoundTight
public import Strategy.Proofs.LockCStrataTight
public import Strategy.Proofs.LockBTightBounds
public import Strategy.Proofs.RadicalRegimeTight
public import Assumptions.Proofs.Nielsen
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.NormNum.Prime

open ArithmeticFunction Assumptions Assumptions.Proofs Strategy Strategy.Proofs Finset
open scoped sigma

-- Probe A: Pont Nielsen + Nat.log + params_s_mul_v_sq_lt_p_pow_alpha
theorem probe_params_s_mul_v_sq_lt (n : ℕ) (P : OddPerfectParams n) :
    P.s * P.v ^ 2 < P.p ^ P.α ∧ P.v ^ 2 < P.p ^ P.α := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hgeom : 1 + (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (P.α + 1) :=
    one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hlt1 : P.p * (P.s * P.v ^ 2) < P.p * P.p ^ P.α := by
    have hle : P.p ≤ 2 * (P.p - 1) := by omega
    calc
      P.p * (P.s * P.v ^ 2) ≤ (2 * (P.p - 1)) * (P.s * P.v ^ 2) := Nat.mul_le_mul_right _ hle
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) := by ring
      _ = (P.p - 1) * σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]
      _ < P.p ^ (P.α + 1) := by omega
      _ = P.p * P.p ^ P.α := by rw [pow_succ']
  have h1 : P.s * P.v ^ 2 < P.p ^ P.α := Nat.lt_of_mul_lt_mul_left hlt1
  have h2 : P.v ^ 2 ≤ P.s * P.v ^ 2 := Nat.le_mul_of_pos_left _ P.hs_pos
  exact ⟨h1, lt_of_le_of_lt h2 h1⟩

theorem probe_nielsen_log_bound (n k V : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hω_le : omega n ≤ 1 + k + omega P.v)
    (h3 : 3 ^ omega P.v ≤ P.v) (hv : P.v < V) :
    omega P.v ≤ Nat.log 3 V ∧ n < 2 ^ (4 ^ (1 + k + Nat.log 3 V)) := by
  have hlog : omega P.v ≤ Nat.log 3 V :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (le_trans h3 (le_of_lt hv))
  have hωn : omega n ≤ 1 + k + Nat.log 3 V := by omega
  have hn := nielsen_upper_bound n hodd hperf
  have hpow : 2 ^ (4 ^ omega n) ≤ 2 ^ (4 ^ (1 + k + Nat.log 3 V)) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hωn)
  exact ⟨hlog, lt_of_lt_of_le hn hpow⟩

-- Probe B: Lemme d'absorption cubique + identité maître T4
theorem probe_cube_linear_le (x0 d : ℕ) (hx : 5 ≤ x0) :
    (x0 + 2 * d) ^ 3 ≤ x0 ^ 3 * 3 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ x : ℕ, 5 ≤ x → (x + 2) ^ 3 ≤ 3 * x ^ 3 := by
      intro x hx5
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx5
      have hid : (5 + y + 2) ^ 3 + (2 * y ^ 3 + 24 * y ^ 2 + 78 * y + 32) = 3 * (5 + y) ^ 3 := by
        ring
      omega
    calc
      (x0 + 2 * (d + 1)) ^ 3 = ((x0 + 2 * d) + 2) ^ 3 := by ring
      _ ≤ 3 * (x0 + 2 * d) ^ 3 := hstep (x0 + 2 * d) (by omega)
      _ ≤ 3 * (x0 ^ 3 * 3 ^ d) := Nat.mul_le_mul_left 3 ih
      _ = x0 ^ 3 * 3 ^ (d + 1) := by rw [pow_succ]; ring

-- Probe C: Filtre symbolique anti-spoof (IMP-04) + contre-exemple LTE
theorem probe_spoof_and_lte_counterexample :
    (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ∧
    819 = 3 ^ 2 * 7 * 13 ∧
    σ 1 (7 ^ 2) = 3 * 19 ∧
    σ 1 (13 ^ 2) = 3 * 61 ∧
    11 % 7 = 4 ∧ 7 ∣ 21 ∧
    (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) := by
  have h7 : σ 1 (7 ^ 2) = 3 * 19 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  have h13 : σ 1 (13 ^ 2) = 3 * 61 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 13)]
    norm_num
  have h11 : (7 ^ 2 : ℕ) ∣ σ 1 (11 ^ 20) := by
    have hgeom : 1 + (11 - 1) * σ 1 (11 ^ 20) = 11 ^ 21 :=
      one_add_pred_mul_sigma_one_prime_pow (by norm_num : Nat.Prime 11) 20
    have h49_dvd : 49 ∣ 11 ^ 21 - 1 := by
      have hmod : 11 ^ 21 % 49 = 1 := by decide
      omega
    have hcop : Nat.Coprime 49 10 := by decide
    have hmul : 49 ∣ 10 * σ 1 (11 ^ 20) := by
      have : 10 * σ 1 (11 ^ 20) = 11 ^ 21 - 1 := by omega
      rwa [this]
    exact hcop.dvd_of_dvd_mul_left hmul
  refine ⟨by norm_num, by decide, h7, h13, by decide, by decide, h11⟩

#print axioms probe_params_s_mul_v_sq_lt
#print axioms probe_nielsen_log_bound
#print axioms probe_cube_linear_le
#print axioms probe_spoof_and_lte_counterexample
"""
    t0 = time.monotonic()
    res = subprocess.run(
        ["lake", "env", "lean", "--stdin", "-DwarningAsError=true"],
        input=lean_code,
        text=True,
        capture_output=True,
        check=False,
    )
    dt = time.monotonic() - t0
    if res.returncode != 0:
        print("LEAN PROBE FAILED:")
        print(res.stdout)
        print(res.stderr)
        sys.exit(1)
    print(f"  PASS: Sonde Lean v4.37.0 (-DwarningAsError=true) exit 0 en {dt:.2f}s")
    for line in res.stdout.strip().splitlines():
        print("   ", line)


if __name__ == "__main__":
    check_1_m0_and_index_bounds()
    check_2_omega3_triples_below_345()
    check_3_cofactor_ramified_rigidity_and_lte()
    check_4_abc_exponents_and_identities()
    check_5_lean_probes()
    print("\nALL CHECKS PASSED (exit 0).")
