module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.LockBAlphaFiveAndPadicTight
public import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.SuperNortonPastenCoupling
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerSharpBridge
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockBAlphaFiveJointRadical
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBProductMiracleAndVoletA
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.OneRestrainedQ0Three
import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.TopPrimesEngine
import Strategy.Proofs.UniversalFixedExponentAndPell7

/-!
# Nuclear Voie 5 — Baker (`C = 6/5`, `10^k`), Ochem–Rao (`10^2200`, `10^62`, `p > 10^60`, `Ω ≥ 2ω + 55`), and `EffectiveABC` Direct `→ False` Impossibilities

Formalized completely in Lean `v4.37.0` + pure Mathlib `v4.37.0` (zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance` [`IMP-06`], strictly anti-`IMP-12`):

- **Block 1**: Exact certified `bakerPrimeProdFactor` constants `(1/2, 1/2) ≤ 2`, `(1/3, 1/2) ≤ 6`,
  `(1/3, 1/3) ≤ 33`, `(1/6, 1/2) ≤ 811`, `(1/6, 2/5) ≤ 85000`, and the Oracle-3-repaired
  210-prime `(1/6, 1/4) ≤ 31 * 10 ^ 26` certificate, plus `baker_imp_effective_abc_eps_one`.
- **Block 2**: Dris narrow band killed by Ochem–Rao's `10 ^ 62` prime-power bound ALONE.
- **Block 3**: Deng `5/6` + Ochem–Rao `ω(n) ≥ 7` and `D₀ ⊔ V₀` split + all-`a` direct Baker across
  all 10 non-vacuous regimes.
- **Block 4**: Full Lock B nuclear expansion (`α = 9, 13, 17` at repaired `ε = 5/12`, `α = 5`
  three-factor product miracle, and parametric-`N` `P.p % 3 = 2`).
- **Block 5**: Non-vacuous `3 ∤ n` ALL-`q₀` Tier C, direct Baker `ω(n) ≤ 87`, canonical
  `P.s = 1 ∧ g = 1`, `15 ∤ n` parabolic window, and promoted 100% unconditional Lock C
  `q₀^2 - q₀ - 1 = q₂^(2*k) → False`.
- **Block 6**: Constant-1 sub-cubic top-prime impossibilities (keeping exact `1/D` root and
  repaired `3/10`), pure-Mathlib `ERH × Baker` & Super-Norton Tier C, and anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open Assumptions Assumptions.Proofs ArithmeticFunction Finset
open scoped sigma

/-! ### Block 0 — Private Certified Prime-Product & Primality Helpers (`_v5n`) -/

private def isSortedLt_v5n : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSortedLt_v5n (b :: t)

private theorem pairwise_lt_of_isSortedLt_v5n :
    ∀ L : List ℕ, isSortedLt_v5n L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isSortedLt_v5n, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isSortedLt_v5n (b :: t) h.2
    refine List.Pairwise.cons (fun x hx ↦ ?_) ih
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxt)

private theorem pairwise_lt_append_v5n {A B : List ℕ}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hcross : ∀ a ∈ A, ∀ b ∈ B, a < b) : (A ++ B).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨hA, hB, hcross⟩

private theorem pairwise_lt_bounds_v5n {A B : List ℕ} {M : ℕ}
    (hA : A.Pairwise (· < ·)) (hB : B.Pairwise (· < ·))
    (hA_le : A.all (fun x ↦ decide (x < M)) = true)
    (hB_ge : B.all (fun x ↦ decide (M ≤ x)) = true) : (A ++ B).Pairwise (· < ·) := by
  refine pairwise_lt_append_v5n hA hB fun a ha b hb ↦ ?_
  have h1 : a < M := decide_eq_true_eq.mp (List.all_eq_true.mp hA_le a ha)
  have h2 : M ≤ b := decide_eq_true_eq.mp (List.all_eq_true.mp hB_ge b hb)
  omega

private theorem nodup_of_pairwise_lt_v5n {L : List ℕ} (h : L.Pairwise (· < ·)) : L.Nodup :=
  h.imp fun {_ _} hlt ↦ ne_of_lt hlt

private theorem nodup_of_isSortedLt_v5n {L : List ℕ} (h : isSortedLt_v5n L = true) : L.Nodup :=
  nodup_of_pairwise_lt_v5n (pairwise_lt_of_isSortedLt_v5n L h)

private def isPrimeLe36_v5n (n : ℕ) : Bool :=
  decide (2 ≤ n) && ([2, 3, 5] : List ℕ).all fun d ↦ !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe36_v5n {n : ℕ} (hn : n ≤ 36) :
    n.Prime ↔ isPrimeLe36_v5n n = true := by
  simp only [isPrimeLe36_v5n, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hdn : d < n
    · right
      intro hmod
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
    · exact Or.inl hdn
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le6 : n.minFac ≤ 6 := by nlinarith
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hm_mem : n.minFac ∈ ([2, 3, 5] : List ℕ) := by
      have hm2 := hm_prime.two_le
      have hcases :
          n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 := by omega
      rcases hcases with h | h | h | h | h
      · simp [h]
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def primesLe36List_v5n : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

private def isPrimeLe1296_v5n (n : ℕ) : Bool :=
  decide (2 ≤ n) && primesLe36List_v5n.all fun d ↦ !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe1296_v5n {n : ℕ} (hn : n ≤ 1296) :
    n.Prime ↔ isPrimeLe1296_v5n n = true := by
  simp only [isPrimeLe1296_v5n, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hdn : d < n
    · right
      intro hmod
      have hd2 : 2 ≤ d := by
        simp only [primesLe36List_v5n, List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself <;> omega
    · exact Or.inl hdn
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le36 : n.minFac ≤ 36 := by nlinarith
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hlist36 : (List.range 37).filter isPrimeLe36_v5n = primesLe36List_v5n := by decide
    have hm_mem : n.minFac ∈ primesLe36List_v5n := by
      rw [← hlist36, List.mem_filter, List.mem_range]
      exact ⟨by omega, (prime_iff_isPrimeLe36_v5n hm_le36).mp hm_prime⟩
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private theorem filter_primes_Icc_of_list_v5n {X : ℕ} (hX : X ≤ 1296) {L : List ℕ}
    (hlist : (List.range (X + 1)).filter isPrimeLe1296_v5n = L) :
    (Finset.Icc 1 X).filter Nat.Prime = L.toFinset := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, ← hlist, List.mem_filter,
    List.mem_range]
  constructor
  · rintro ⟨⟨_, hnX⟩, hp⟩
    exact ⟨by omega, (prime_iff_isPrimeLe1296_v5n (by omega)).mp hp⟩
  · rintro ⟨hnX1, hbool⟩
    have hnX : n ≤ X := by omega
    have hp : n.Prime := (prime_iff_isPrimeLe1296_v5n (by omega)).mpr hbool
    exact ⟨⟨hp.one_le, hnX⟩, hp⟩

private theorem bakerPrimeProdFactor_le_of_nat_cert_v5n
    {t p q X K : ℕ} (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (hfloor : ⌊((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((p : ℝ) / (q : ℝ))))⌋₊ = X)
    (L : List ℕ) (hL_nodup : L.Nodup)
    (hfilter : (Finset.Icc 1 X).filter Nat.Prime = L.toFinset)
    (hcert : t ^ (q * L.length) ≤ K ^ q * L.prod ^ p) :
    bakerPrimeProdFactor (1 / (t : ℝ)) ((p : ℝ) / (q : ℝ)) ≤ (K : ℝ) := by
  set S : Finset ℕ := (Finset.Icc 1 X).filter Nat.Prime
  have hcard : S.card = L.length := by
    rw [hfilter, List.toFinset_card_of_nodup hL_nodup]
  have hprod : ∏ r ∈ S, r = L.prod := by
    rw [hfilter, List.prod_toFinset _ hL_nodup, List.map_id']
  have hprod_pos : (0 : ℝ) < ((∏ r ∈ S, r : ℕ) : ℝ) ^ p := by
    have h1 : 0 < ∏ r ∈ S, r := Finset.prod_pos fun r hr ↦ (Finset.mem_filter.mp hr).2.pos
    exact pow_pos (Nat.cast_pos.mpr h1) p
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hpowq :
      bakerPrimeProdFactor (1 / (t : ℝ)) ((p : ℝ) / (q : ℝ)) ^ q *
          ((∏ r ∈ S, r : ℕ) : ℝ) ^ p = ((t : ℝ) ^ q) ^ S.card := by
    dsimp only [bakerPrimeProdFactor]
    rw [hfloor]
    change (∏ r ∈ S, (1 / (t : ℝ))⁻¹ * (r : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q *
        ((∏ r ∈ S, r : ℕ) : ℝ) ^ p = _
    rw [← Finset.prod_pow, Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hcongr :
        ∏ r ∈ S,
            (((1 / (t : ℝ))⁻¹ * (r : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) ^ q * (r : ℝ) ^ p) =
          ∏ _r ∈ S, (t : ℝ) ^ q := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.pos
      have hinv : (1 / (t : ℝ))⁻¹ = (t : ℝ) := by field_simp [ht_pos.ne']
      rw [hinv, mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (-((p : ℝ) / (q : ℝ)))) q,
        ← Real.rpow_mul hr_pos.le]
      have hexp : -((p : ℝ) / (q : ℝ)) * (q : ℝ) = -((p : ℕ) : ℝ) := by
        field_simp [hq_pos.ne']
      rw [hexp, Real.rpow_neg hr_pos.le, Real.rpow_natCast, mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero p hr_pos.ne'), mul_one]
    rw [hcongr, Finset.prod_const]
  have hcert_r : ((t : ℝ) ^ q) ^ S.card ≤ (K : ℝ) ^ q * ((∏ r ∈ S, r : ℕ) : ℝ) ^ p := by
    have hcast : ((t ^ (q * L.length) : ℕ) : ℝ) ≤ ((K ^ q * L.prod ^ p : ℕ) : ℝ) := by
      exact_mod_cast hcert
    rw [hcard, hprod, ← pow_mul]
    simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
  have hpowq_le : bakerPrimeProdFactor (1 / (t : ℝ)) ((p : ℝ) / (q : ℝ)) ^ q ≤ (K : ℝ) ^ q := by
    have hmul :
        bakerPrimeProdFactor (1 / (t : ℝ)) ((p : ℝ) / (q : ℝ)) ^ q *
            ((∏ r ∈ S, r : ℕ) : ℝ) ^ p ≤
          (K : ℝ) ^ q * ((∏ r ∈ S, r : ℕ) : ℝ) ^ p := by
      rw [hpowq]
      exact hcert_r
    exact le_of_mul_le_mul_right hmul hprod_pos
  have hnn : 0 ≤ bakerPrimeProdFactor (1 / (t : ℝ)) ((p : ℝ) / (q : ℝ)) := by
    dsimp only [bakerPrimeProdFactor]
    exact Finset.prod_nonneg fun r _ ↦
      mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg r) _)
  exact le_of_pow_le_pow_left₀ hq.ne' (Nat.cast_nonneg K) hpowq_le

private theorem floor_inv_rpow_nat_v5n {t q : ℕ} (ht : 0 < t) (hq : 0 < q) :
    ⌊((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((1 : ℝ) / (q : ℝ))))⌋₊ = t ^ q := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hexp : -(1 / ((1 : ℝ) / (q : ℝ))) = -((q : ℕ) : ℝ) := by
    field_simp [hq_pos.ne']
  have hval : ((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((1 : ℝ) / (q : ℝ)))) = ((t ^ q : ℕ) : ℝ) := by
    rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow, inv_inv,
      Nat.cast_pow]
  rw [hval, Nat.floor_natCast]

private theorem baker_effective_of_cert_v5n
    {C ε₀ δ B : ℝ} (hC : 0 < C) (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hB : bakerPrimeProdFactor ε₀ δ ≤ B)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) < (B * C) * (radical (a * b * c) : ℝ) ^ (1 + (ε₀ + δ)) := by
  set M : ℕ := a * b * c
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
  have hR_pos : (0 : ℝ) < (radical M : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hM).2
  have hstep := hBaker ε₀ hε₀ a b c ha hb hab hcop
  have habs := baker_prime_prod_absorption hε₀ hδ hM
  have hR_add :
      (radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀) = (radical M : ℝ) ^ (1 + (ε₀ + δ)) := by
    rw [← Real.rpow_add hR_pos]
    congr 1; ring
  calc
    (c : ℝ) < C * ε₀ ^ (-(omega M : ℤ)) * (radical M : ℝ) ^ (1 + ε₀) := hstep
    _ ≤ C * (bakerPrimeProdFactor ε₀ δ * (radical M : ℝ) ^ δ) * (radical M : ℝ) ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
    _ = (bakerPrimeProdFactor ε₀ δ * C) * ((radical M : ℝ) ^ δ * (radical M : ℝ) ^ (1 + ε₀)) := by
        ring
    _ = (bakerPrimeProdFactor ε₀ δ * C) * (radical M : ℝ) ^ (1 + (ε₀ + δ)) := by rw [hR_add]
    _ ≤ (B * C) * (radical M : ℝ) ^ (1 + (ε₀ + δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hC.le) (by positivity)

/-! ### Block 1 — Exact Certified Baker Prime-Product Constants (`bakerPrimeProdFactor`) -/

/-- Exact 2-prime certificate: `bakerPrimeProdFactor (1 / 2) (1 / 2) ≤ 2` (`16 < 24`). -/
theorem baker_prime_prod_half_half_cert :
    bakerPrimeProdFactor (1 / 2) (1 / 2) ≤ 2 := by
  have hfl : ⌊((1 : ℝ) / ((2 : ℕ) : ℝ)) ^ (-(1 / (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))))⌋₊ = 4 := by
    rw [Nat.cast_one]
    exact (floor_inv_rpow_nat_v5n (t := 2) (q := 2) (by decide) (by decide)).trans (by decide)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    bakerPrimeProdFactor_le_of_nat_cert_v5n (t := 2) (p := 1) (q := 2) (X := 4) (K := 2)
      (by decide) (by decide) (by decide) hfl
      [2, 3] (by decide)
      (filter_primes_Icc_of_list_v5n (by decide) (by decide))
      (by decide)

/-- Instant `ε = 1` Baker corollary: `BakerExplicitABC` at `C > 0` yields `K(1) = 2 * C`. -/
theorem baker_imp_effective_abc_eps_one {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < (2 * C) * (radical (a * b * c) : ℝ) ^ 2 := by
  intro a b c ha hb hab hcop
  have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) baker_prime_prod_half_half_cert hBaker ha hb hab hcop
  have hexp : (1 : ℝ) + (1 / 2 + 1 / 2) = ((2 : ℕ) : ℝ) := by norm_num
  rwa [hexp, Real.rpow_natCast] at h

/-- Exact 4-prime certificate: `bakerPrimeProdFactor (1 / 3) (1 / 2) ≤ 6` (`6561 < 7560`). -/
theorem baker_prime_prod_third_half_cert :
    bakerPrimeProdFactor (1 / 3) (1 / 2) ≤ 6 := by
  have hfl : ⌊((1 : ℝ) / ((3 : ℕ) : ℝ)) ^ (-(1 / (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))))⌋₊ = 9 := by
    rw [Nat.cast_one]
    exact (floor_inv_rpow_nat_v5n (t := 3) (q := 2) (by decide) (by decide)).trans (by decide)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    bakerPrimeProdFactor_le_of_nat_cert_v5n (t := 3) (p := 1) (q := 2) (X := 9) (K := 6)
      (by decide) (by decide) (by decide) hfl
      [2, 3, 5, 7] (by decide)
      (filter_primes_Icc_of_list_v5n (by decide) (by decide))
      (by decide)

/-- Exact 9-prime certificate: `bakerPrimeProdFactor (1 / 3) (1 / 3) ≤ 33`. -/
theorem baker_prime_prod_third_third_cert :
    bakerPrimeProdFactor (1 / 3) (1 / 3) ≤ 33 := by
  have hfl : ⌊((1 : ℝ) / ((3 : ℕ) : ℝ)) ^ (-(1 / (((1 : ℕ) : ℝ) / ((3 : ℕ) : ℝ))))⌋₊ = 27 := by
    rw [Nat.cast_one]
    exact (floor_inv_rpow_nat_v5n (t := 3) (q := 3) (by decide) (by decide)).trans (by decide)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    bakerPrimeProdFactor_le_of_nat_cert_v5n (t := 3) (p := 1) (q := 3) (X := 27) (K := 33)
      (by decide) (by decide) (by decide) hfl
      [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide)
      (filter_primes_Icc_of_list_v5n (by decide) (by decide))
      (by
        have hlen : ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).length = 9 := rfl
        have hprod : ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ).prod = 223092870 := by
          simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [hlen, hprod]; norm_num)

/-- Exact 11-prime certificate: `bakerPrimeProdFactor (1 / 6) (1 / 2) ≤ 811`. -/
theorem baker_prime_prod_sixth_half_cert :
    bakerPrimeProdFactor (1 / 6) (1 / 2) ≤ 811 := by
  have hfl : ⌊((1 : ℝ) / ((6 : ℕ) : ℝ)) ^ (-(1 / (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ))))⌋₊ = 36 := by
    rw [Nat.cast_one]
    exact (floor_inv_rpow_nat_v5n (t := 6) (q := 2) (by decide) (by decide)).trans (by decide)
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    bakerPrimeProdFactor_le_of_nat_cert_v5n (t := 6) (p := 1) (q := 2) (X := 36) (K := 811)
      (by decide) (by decide) (by decide) hfl
      primesLe36List_v5n (by decide)
      (filter_primes_Icc_of_list_v5n (by decide) (by decide))
      (by
        have hlen : primesLe36List_v5n.length = 11 := rfl
        have hprod : primesLe36List_v5n.prod = 200560490130 := by
          dsimp only [primesLe36List_v5n]
          simp only [List.prod_cons, List.prod_nil, mul_one]
        rw [hlen, hprod]; norm_num)

private def primesLe88List_v5n : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

/-- Exact 23-prime certificate: `bakerPrimeProdFactor (1 / 6) (2 / 5) ≤ 85000`. -/
theorem baker_prime_prod_sixth_twofifths_cert :
    bakerPrimeProdFactor (1 / 6) (2 / 5) ≤ 85000 := by
  have hfloor88 : ⌊((1 : ℝ) / (6 : ℝ)) ^ (-(1 / ((2 : ℝ) / (5 : ℝ))))⌋₊ = 88 := by
    have hval : ((1 : ℝ) / (6 : ℝ)) ^ (-(1 / ((2 : ℝ) / (5 : ℝ)))) = (6 : ℝ) ^ (5 / 2 : ℝ) := by
      have hexp : -(1 / ((2 : ℝ) / (5 : ℝ))) = -(5 / 2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num), one_div, Real.inv_rpow (by norm_num), inv_inv]
    rw [hval, Nat.floor_eq_iff (by positivity)]
    have hsq : ((6 : ℝ) ^ (5 / 2 : ℝ)) ^ (2 : ℕ) = (6 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ (5 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
      have h5 : (5 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
      rw [h5, Real.rpow_natCast]
    constructor
    · refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      rw [hsq]; norm_num
    · refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [hsq]; norm_num
  have hprod88 : primesLe88List_v5n.prod = 7420738134810 * 35988942183055991959 := by
    let A₁ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    let A₂ : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83]
    have hsp : primesLe88List_v5n = A₁ ++ A₂ := rfl
    have h1 : A₁.prod = 7420738134810 := by
      dsimp only [A₁]; simp only [List.prod_cons, List.prod_nil, mul_one]
    have h2 : A₂.prod = 35988942183055991959 := by
      dsimp only [A₂]; simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [hsp, List.prod_append, h1, h2]
  simpa only [Nat.cast_ofNat] using
    bakerPrimeProdFactor_le_of_nat_cert_v5n (t := 6) (p := 2) (q := 5) (X := 88) (K := 85000)
      (by decide) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using hfloor88)
      primesLe88List_v5n (nodup_of_isSortedLt_v5n (by decide))
      (filter_primes_Icc_of_list_v5n (by decide) (by decide))
      (by
        have hlen : primesLe88List_v5n.length = 23 := rfl
        rw [hlen, hprod88]; norm_num)

private def primesChunk1_v5n : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
   71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157]

private def primesChunk2_v5n : List ℕ :=
  [163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239,
   241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317]

private def primesChunk3_v5n : List ℕ :=
  [331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419,
   421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479]

private def primesChunk4_v5n : List ℕ :=
  [487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
   593, 599, 601, 607, 613, 617, 619, 631]

private def primesChunk5_v5n : List ℕ :=
  [641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733,
   739, 743, 751, 757, 761, 769, 773, 787, 797]

private def primesChunk6_v5n : List ℕ :=
  [809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887,
   907, 911, 919, 929, 937, 941, 947, 953]

private def primesChunk7_v5n : List ℕ :=
  [967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051,
   1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117]

private def primesChunk8_v5n : List ℕ :=
  [1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231,
   1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291]

private def primesLe1296List_v5n : List ℕ :=
  primesChunk1_v5n ++ primesChunk2_v5n ++ primesChunk3_v5n ++ primesChunk4_v5n ++
    primesChunk5_v5n ++ primesChunk6_v5n ++ primesChunk7_v5n ++ primesChunk8_v5n

private theorem filter_range_1297_eq_v5n :
    (List.range 1297).filter isPrimeLe1296_v5n = primesLe1296List_v5n := by
  have h1 : (List.range' 0 160).filter isPrimeLe1296_v5n = primesChunk1_v5n := by decide
  have h2 : (List.range' 160 160).filter isPrimeLe1296_v5n = primesChunk2_v5n := by decide
  have h3 : (List.range' 320 160).filter isPrimeLe1296_v5n = primesChunk3_v5n := by decide
  have h4 : (List.range' 480 160).filter isPrimeLe1296_v5n = primesChunk4_v5n := by decide
  have h5 : (List.range' 640 160).filter isPrimeLe1296_v5n = primesChunk5_v5n := by decide
  have h6 : (List.range' 800 160).filter isPrimeLe1296_v5n = primesChunk6_v5n := by decide
  have h7 : (List.range' 960 160).filter isPrimeLe1296_v5n = primesChunk7_v5n := by decide
  have h8 : (List.range' 1120 177).filter isPrimeLe1296_v5n = primesChunk8_v5n := by decide
  have hsplit : List.range 1297 =
      List.range' 0 160 ++ List.range' 160 160 ++ List.range' 320 160 ++ List.range' 480 160 ++
        List.range' 640 160 ++ List.range' 800 160 ++ List.range' 960 160 ++
        List.range' 1120 177 := by
    have hstep : ∀ a b : ℕ, List.range' 0 a ++ List.range' a b = List.range' 0 (a + b) := fun a b ↦ by
      have h := List.range'_append (s := 0) (m := a) (n := b) (step := 1)
      rw [Nat.zero_add, one_mul] at h
      exact h
    rw [List.range_eq_range',
      hstep 160 160, show 160 + 160 = 320 by decide,
      hstep 320 160, show 320 + 160 = 480 by decide,
      hstep 480 160, show 480 + 160 = 640 by decide,
      hstep 640 160, show 640 + 160 = 800 by decide,
      hstep 800 160, show 800 + 160 = 960 by decide,
      hstep 960 160, show 960 + 160 = 1120 by decide,
      hstep 1120 177, show 1120 + 177 = 1297 by decide]
  rw [hsplit]
  simp only [List.filter_append, h1, h2, h3, h4, h5, h6, h7, h8, primesLe1296List_v5n]

private theorem filter_primes_Icc_1296_eq_v5n :
    (Finset.Icc 1 1296).filter Nat.Prime = primesLe1296List_v5n.toFinset :=
  filter_primes_Icc_of_list_v5n le_rfl filter_range_1297_eq_v5n

private theorem prod_primesLe1296_eq_v5n :
    primesLe1296List_v5n.prod =
      35375166993717494840635767087951744212057570647889977422429870 *
      547315766569789968503824184927570265342493053405961177834471783990411 *
      54041700008842769142668617967380753823947542404603317352716699254119 *
      1627260095866549224039747004575348261486554106678058252021768751 *
      275105937928556908544702572798142710606244995248437765612677532044507 *
      46941502924920688988095894052987784303443996840531739227748539501189 *
      2707594006949301603439930682338885651434841627975657947421179102975651697321 *
      85273071103959053329387106001553291829232075133933625911892352535356607 := by
  have h1 : primesChunk1_v5n.prod =
      35375166993717494840635767087951744212057570647889977422429870 := by
    dsimp only [primesChunk1_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h2 : primesChunk2_v5n.prod =
      547315766569789968503824184927570265342493053405961177834471783990411 := by
    dsimp only [primesChunk2_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h3 : primesChunk3_v5n.prod =
      54041700008842769142668617967380753823947542404603317352716699254119 := by
    dsimp only [primesChunk3_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h4 : primesChunk4_v5n.prod =
      1627260095866549224039747004575348261486554106678058252021768751 := by
    dsimp only [primesChunk4_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h5 : primesChunk5_v5n.prod =
      275105937928556908544702572798142710606244995248437765612677532044507 := by
    dsimp only [primesChunk5_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h6 : primesChunk6_v5n.prod =
      46941502924920688988095894052987784303443996840531739227748539501189 := by
    dsimp only [primesChunk6_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h7 : primesChunk7_v5n.prod =
      2707594006949301603439930682338885651434841627975657947421179102975651697321 := by
    dsimp only [primesChunk7_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h8 : primesChunk8_v5n.prod =
      85273071103959053329387106001553291829232075133933625911892352535356607 := by
    dsimp only [primesChunk8_v5n]; simp only [List.prod_cons, List.prod_nil, mul_one]
  dsimp only [primesLe1296List_v5n]
  simp only [List.prod_append, h1, h2, h3, h4, h5, h6, h7, h8]

private theorem pow6_840_lt_cert_1296_v5n :
    6 ^ 840 < (31 * 10 ^ 26) ^ 4 * primesLe1296List_v5n.prod := by
  rw [prod_primesLe1296_eq_v5n]
  have h840 : (6 : ℕ) ^ 840 = ((6 ^ 210) ^ 2) ^ 2 := by rw [← pow_mul, ← pow_mul]
  rw [h840]
  norm_num

private theorem nodup_primesLe1296_v5n : primesLe1296List_v5n.Nodup := by
  have hp1 : primesChunk1_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp2 : primesChunk2_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp3 : primesChunk3_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp4 : primesChunk4_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp5 : primesChunk5_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp6 : primesChunk6_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp7 : primesChunk7_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have hp8 : primesChunk8_v5n.Pairwise (· < ·) := pairwise_lt_of_isSortedLt_v5n _ (by decide)
  have h12 : (primesChunk1_v5n ++ primesChunk2_v5n).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 160) hp1 hp2 (by decide) (by decide)
  have h34 : (primesChunk3_v5n ++ primesChunk4_v5n).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 480) hp3 hp4 (by decide) (by decide)
  have h56 : (primesChunk5_v5n ++ primesChunk6_v5n).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 800) hp5 hp6 (by decide) (by decide)
  have h78 : (primesChunk7_v5n ++ primesChunk8_v5n).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 1120) hp7 hp8 (by decide) (by decide)
  have h14 : ((primesChunk1_v5n ++ primesChunk2_v5n) ++
      (primesChunk3_v5n ++ primesChunk4_v5n)).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 320) h12 h34
      (by rw [List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩)
      (by rw [List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩)
  have h58 : ((primesChunk5_v5n ++ primesChunk6_v5n) ++
      (primesChunk7_v5n ++ primesChunk8_v5n)).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 960) h56 h78
      (by rw [List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩)
      (by rw [List.all_append, Bool.and_eq_true]; exact ⟨by decide, by decide⟩)
  have h18 : (((primesChunk1_v5n ++ primesChunk2_v5n) ++
      (primesChunk3_v5n ++ primesChunk4_v5n)) ++
      ((primesChunk5_v5n ++ primesChunk6_v5n) ++
      (primesChunk7_v5n ++ primesChunk8_v5n))).Pairwise (· < ·) :=
    pairwise_lt_bounds_v5n (M := 640) h14 h58
      (by
        simp only [List.all_append, Bool.and_eq_true]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩)
      (by
        simp only [List.all_append, Bool.and_eq_true]
        exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩)
  have heq : primesLe1296List_v5n =
      ((primesChunk1_v5n ++ primesChunk2_v5n) ++ (primesChunk3_v5n ++ primesChunk4_v5n)) ++
      ((primesChunk5_v5n ++ primesChunk6_v5n) ++ (primesChunk7_v5n ++ primesChunk8_v5n)) := by
    dsimp only [primesLe1296List_v5n]
    simp only [List.append_assoc]
  rw [heq]
  exact nodup_of_pairwise_lt_v5n h18

/-- Oracle-3-repaired 210-prime (`≤ 1291`) certificate:
`bakerPrimeProdFactor (1 / 6) (1 / 4) ≤ 31 * 10 ^ 26` (`6^840 < (31 * 10^26)^4 * 1291#`). -/
theorem baker_prime_prod_sixth_quarter_cert :
    bakerPrimeProdFactor (1 / 6) (1 / 4) ≤ 31 * (10 : ℝ) ^ 26 := by
  have hfl : ⌊((1 : ℝ) / ((6 : ℕ) : ℝ)) ^ (-(1 / (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ))))⌋₊ = 1296 := by
    rw [Nat.cast_one]
    exact (floor_inv_rpow_nat_v5n (t := 6) (q := 4) (by decide) (by decide)).trans (by decide)
  have hlen : primesLe1296List_v5n.length = 210 := by
    dsimp only [primesLe1296List_v5n]
    simp only [List.length_append]
    have c1 : primesChunk1_v5n.length = 37 := rfl
    have c2 : primesChunk2_v5n.length = 29 := rfl
    have c3 : primesChunk3_v5n.length = 26 := rfl
    have c4 : primesChunk4_v5n.length = 23 := rfl
    have c5 : primesChunk5_v5n.length = 24 := rfl
    have c6 : primesChunk6_v5n.length = 23 := rfl
    have c7 : primesChunk7_v5n.length = 25 := rfl
    have c8 : primesChunk8_v5n.length = 23 := rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8]
  have hcert := bakerPrimeProdFactor_le_of_nat_cert_v5n
    (t := 6) (p := 1) (q := 4) (X := 1296) (K := 31 * 10 ^ 26)
    (by decide) (by decide) (by decide) hfl
    primesLe1296List_v5n nodup_primesLe1296_v5n
    filter_primes_Icc_1296_eq_v5n
    (by
      rw [hlen, show 4 * 210 = 840 by decide, pow_one]
      exact pow6_840_lt_cert_1296_v5n.le)
  simpa only [Nat.cast_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcert

/-! ### Block 2 — Dris Narrow Band Killed by Ochem–Rao `10^62` Prime-Power Bound ALONE -/

private theorem m_pos_v5n {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_v5n {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_prime_pow_pos_v5n {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

/-- **Block 2 (Theorem 2.1 — Dris Narrow Band Killed by Ochem–Rao `10^62` Prime-Power ALONE)**:
Under `BakerExplicitABC` at `C ≤ 100` (in particular Baker's `C = 6/5`), every Dris narrow-band
OPN (`P.α = 1`, `P.m < P.p`) violates Ochem–Rao's prime-power bound `∃ r ∈ n.primeFactors,
10 ^ 62 < r ^ (n.factorization r)` — ZERO `n > 10 ^ 1500` hypothesis needed! -/
theorem dris_narrow_band_baker_prime_power_62_impossible
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 100)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hPP62 : ∃ r ∈ n.primeFactors, 10 ^ 62 < r ^ (n.factorization r))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    False := by
  obtain ⟨hs1, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨q, hq_mem, hu_eq, he8, hfree, _, _, _⟩ :=
    dris_narrow_band_baker_abc_bounds C hC_pos hBaker n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q', hq'_mem, hq'7, _, _, _, hu'_eq, _, hp'_eq, h2v2',
    _, _, h3pow', _, _⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hqq' : q = q' := by
    have hqp := Nat.prime_of_mem_primeFactors hq_mem
    have hqp' := Nat.prime_of_mem_primeFactors hq'_mem
    have he1 : 1 ≤ P.m.factorization q :=
      (hqp.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
    have hd : q ∣ q' ^ P.m.factorization q' := by
      rw [← hu'_eq, hu_eq]; exact dvd_pow_self q (by omega)
    exact (Nat.prime_dvd_prime_iff_eq hqp hqp').mp (hqp.dvd_of_dvd_pow hd)
  subst hqq'
  set e : ℕ := P.m.factorization q
  set W : ℕ := narrowBandBakerOmega q e P.v
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_prime.one_le
  -- Step 1: Every prime power `r ^ (n.factorization r)` dividing `n` is `≤ P.p`, so `10 ^ 62 < P.p`.
  have hcop_qv : Nat.Coprime q P.v := by
    refine hq_prime.coprime_iff_not_dvd.mpr fun hqv ↦ ?_
    have hq_dvd_p1 : q ∣ P.p + 1 := by
      rw [← h2v2']; exact dvd_mul_of_dvd_right (dvd_pow hqv (by decide)) 2
    have hq_dvd_pm1 : q ∣ P.p - 1 := by
      rw [hp'_eq, sigma_one_prime_pow hq_prime,
        show 2 * e + 1 = (2 * e) + 1 by omega, Finset.sum_range_succ']
      simp only [pow_zero, Nat.add_sub_cancel]
      refine Finset.dvd_sum fun i _ ↦ ?_
      rw [pow_succ']
      exact dvd_mul_right q _
    have hp1_ge : 1 ≤ P.p := P.hp_prime.one_le
    have hq_dvd_2 : q ∣ 2 := by
      have h2 : (P.p + 1) - (P.p - 1) = 2 := by omega
      rw [← h2]; exact Nat.dvd_sub hq_dvd_p1 hq_dvd_pm1
    have := Nat.le_of_dvd (by decide) hq_dvd_2
    omega
  have hn_split : n = P.p * (q ^ (2 * e) * P.v ^ 2) := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one, hs1, hu_eq, one_mul, mul_pow, ← pow_mul, mul_comm e 2]
  have hpp_le_p : ∀ r ∈ n.primeFactors, r ^ (n.factorization r) ≤ P.p := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hfac_n : n.factorization r =
        P.p.factorization r + (q ^ (2 * e)).factorization r + (P.v ^ 2).factorization r := by
      rw [show n.factorization r = (P.p * (q ^ (2 * e) * P.v ^ 2)).factorization r from
            congrArg (fun x ↦ x.factorization r) hn_split,
        Nat.factorization_mul P.hp_prime.ne_zero
          (mul_ne_zero (pow_ne_zero _ hq_prime.ne_zero) (pow_ne_zero 2 P.hv_pos.ne')),
        add_apply,
        Nat.factorization_mul (pow_ne_zero _ hq_prime.ne_zero) (pow_ne_zero 2 P.hv_pos.ne'),
        add_apply, add_assoc]
    by_cases hrp : r = P.p
    · subst hrp
      have hp_ndvd_m : ¬ (P.p ∣ P.m) := P.hp_prime.coprime_iff_not_dvd.mp P.hcop
      have hm_eq : P.m = q ^ e * P.v := by
        dsimp only [OddPerfectParams.m]; rw [hs1, hu_eq, one_mul]
      have he_ne0 : e ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) he8)
      have hp_ne_q : P.p ≠ q := fun heq ↦
        hp_ndvd_m (hm_eq ▸ dvd_mul_of_dvd_left (heq ▸ dvd_pow_self q he_ne0) _)
      have hp_ndvd_v : ¬ (P.p ∣ P.v) := fun h ↦ hp_ndvd_m (hm_eq ▸ dvd_mul_of_dvd_right h _)
      rw [hfac_n, P.hp_prime.factorization_self,
        hq_prime.factorization_pow, Finsupp.single_eq_of_ne hp_ne_q,
        Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hp_ndvd_v, mul_zero, add_zero, add_zero, pow_one]
    · by_cases hrq : r = q
      · rw [hfac_n, hrq, P.hp_prime.factorization, Finsupp.single_eq_of_ne (hrq ▸ hrp), zero_add,
          hq_prime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (hq_prime.coprime_iff_not_dvd.mp hcop_qv),
          mul_zero, add_zero]
        rw [hp'_eq, sigma_one_prime_pow hq_prime, Finset.sum_range_succ]
        exact Nat.le_add_left _ _
      · rw [hfac_n, P.hp_prime.factorization, Finsupp.single_eq_of_ne hrp, zero_add,
          hq_prime.factorization_pow, Finsupp.single_eq_of_ne hrq, zero_add]
        have hdvd : r ^ ((P.v ^ 2).factorization r) ∣ P.v ^ 2 := Nat.ordProj_dvd (P.v ^ 2) r
        have hle_v2 : r ^ ((P.v ^ 2).factorization r) ≤ P.v ^ 2 :=
          Nat.le_of_dvd (pow_pos P.hv_pos 2) hdvd
        have hv2_lt_p : P.v ^ 2 ≤ P.p := by
          have hv1 : 1 ≤ P.v ^ 2 := pow_pos P.hv_pos 2
          omega
        exact le_trans hle_v2 hv2_lt_p
  obtain ⟨r₀, hr₀, hr₀_gt⟩ := hPP62
  have hp_gt_62 : 10 ^ 62 < P.p := lt_of_lt_of_le hr₀_gt (hpp_le_p r₀ hr₀)
  -- Also `6 * P.p < 7 * q ^ (2 * e)`, hence `6 * 10 ^ 62 < 7 * q ^ (2 * e)`.
  have h6p_lt : 6 * P.p < 7 * q ^ (2 * e) := by
    rw [hp'_eq]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 6 * q ≤ 7 * (q - 1) := by omega
    have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * q ^ (2 * e)) := by
      calc (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 6 * (q * q ^ (2 * e)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (6 * q) * q ^ (2 * e) := by ring
        _ ≤ (7 * (q - 1)) * q ^ (2 * e) := Nat.mul_le_mul_right _ hle
        _ = (q - 1) * (7 * q ^ (2 * e)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq2e_lb : (6 : ℝ) * (10 : ℝ) ^ 62 < 7 * (q : ℝ) ^ (2 * e) := by
    have hnat : 6 * 10 ^ 62 < 7 * q ^ (2 * e) := lt_trans (Nat.mul_lt_mul_of_pos_left hp_gt_62 (by decide)) h6p_lt
    have hcast : ((6 * 10 ^ 62 : ℕ) : ℝ) < ((7 * q ^ (2 * e) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  obtain ⟨_, _, hW_ub⟩ := narrowBandBakerOmega_bounds n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  change W ≤ 1 + omega (q - 2) + omega (q - 1) + omega P.v at hW_ub
  -- Case split on `q = 7`, `q = 11`, and `q ≥ 13`:
  by_cases hq7 : q = 7
  · -- Branch 1: `q = 7`, `ε = 1 / 3` (0 primes!)
    have hω5 : omega 5 = 1 := by
      unfold omega
      rw [Nat.Prime.primeFactors (by decide : Nat.Prime 5), Finset.card_singleton]
    have hω6 : omega 6 = 2 := by
      unfold omega
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
        Nat.Prime.primeFactors (by decide : Nat.Prime 2),
        Nat.Prime.primeFactors (by decide : Nat.Prime 3)]
      decide
    have hW4 : W ≤ 4 + omega P.v := by
      have h1 := hW_ub; rw [hq7] at h1
      rw [show 7 - 2 = 5 by decide, show 7 - 1 = 6 by decide, hω5, hω6] at h1
      omega
    have h3W : 3 ^ (3 * W) < 3 ^ 12 * 7 * 9 ^ e := by
      have h3v : 3 ^ (3 * omega P.v) < 9 ^ e * 7 := hq7 ▸ h3pow'
      calc 3 ^ (3 * W) ≤ 3 ^ (3 * (4 + omega P.v)) :=
            Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_le_mul_left 3 hW4)
        _ = 3 ^ 12 * 3 ^ (3 * omega P.v) := by rw [mul_add, pow_add]
        _ < 3 ^ 12 * (9 ^ e * 7) := Nat.mul_lt_mul_of_pos_left h3v (by positivity)
        _ = 3 ^ 12 * 7 * 9 ^ e := by ring
    have h13 := hfree (1 / 3) (by norm_num)
    have hinv3 : (1 / 3 : ℝ) ^ (-(W : ℤ)) = (3 : ℝ) ^ W := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    rw [hinv3, h43, hq7] at h13
    have hpow3 := pow_lt_pow_left₀ h13 (by positivity) (by decide : 3 ≠ 0)
    have hrpow3 : (((7 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (7 : ℝ) ^ (4 * e + 12) := by
      rw [← Real.rpow_natCast (((7 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) 3,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h4 : (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
      rw [h4, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
      congr 1; ring
    have h3W_r : ((3 : ℝ) ^ W) ^ 3 < (3 : ℝ) ^ 12 * 7 * (9 : ℝ) ^ e := by
      have hcast : ((3 ^ (3 * W) : ℕ) : ℝ) < ((3 ^ 12 * 7 * 9 ^ e : ℕ) : ℝ) := by exact_mod_cast h3W
      rw [← pow_mul, mul_comm W 3]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    rw [← pow_mul, mul_pow, mul_pow, hrpow3] at hpow3
    have h7_2e : (7 : ℝ) ^ (2 * e) < (7 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e := by
      have hcomb : (7 : ℝ) ^ (2 * e) * (7 : ℝ) ^ (4 * e + 3) <
          ((7 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * (7 : ℝ) ^ (4 * e + 3) := by
        calc (7 : ℝ) ^ (2 * e) * (7 : ℝ) ^ (4 * e + 3)
            = (7 : ℝ) ^ ((2 * e + 1) * 3) := by rw [← pow_add]; congr 1; ring
          _ < C ^ 3 * ((3 : ℝ) ^ W) ^ 3 * (7 : ℝ) ^ (4 * e + 12) := hpow3
          _ < C ^ 3 * ((3 : ℝ) ^ 12 * 7 * (9 : ℝ) ^ e) * (7 : ℝ) ^ (4 * e + 12) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3W_r (pow_pos hC_pos 3)) (by positivity)
          _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((7 : ℝ) * (7 : ℝ) ^ (4 * e + 12)) := by ring
          _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((7 : ℝ) ^ 10 * (7 : ℝ) ^ (4 * e + 3)) := by
              rw [← pow_succ', ← pow_add]; congr 2; ring
          _ = ((7 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * (7 : ℝ) ^ (4 * e + 3) := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h7_13e : (7 : ℝ) ^ (13 * e) < (10 : ℝ) ^ 310 := by
      have hpow15 := pow_lt_pow_left₀ h7_2e (by positivity) (by decide : 15 ≠ 0)
      have h915 : (9 : ℝ) ^ 15 ≤ (7 : ℝ) ^ 17 := by norm_num
      have h9e : ((9 : ℝ) ^ e) ^ 15 ≤ (7 : ℝ) ^ (17 * e) := by
        calc ((9 : ℝ) ^ e) ^ 15 = ((9 : ℝ) ^ 15) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ ((7 : ℝ) ^ 17) ^ e := pow_le_pow_left₀ (by positivity) h915 e
          _ = (7 : ℝ) ^ (17 * e) := by rw [← pow_mul]
      have hcomb : (7 : ℝ) ^ (13 * e) * (7 : ℝ) ^ (17 * e) <
          ((7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45) * (7 : ℝ) ^ (17 * e) := by
        calc (7 : ℝ) ^ (13 * e) * (7 : ℝ) ^ (17 * e)
            = ((7 : ℝ) ^ (2 * e)) ^ 15 := by rw [← pow_add, ← pow_mul]; congr 1; ring
          _ < ((7 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) ^ 15 := hpow15
          _ = ((7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45) * ((9 : ℝ) ^ e) ^ 15 := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ ((7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45) * (7 : ℝ) ^ (17 * e) :=
              mul_le_mul_of_nonneg_left h9e (by positivity)
      have h13 := lt_of_mul_lt_mul_right hcomb (by positivity)
      have hcoef : (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45 ≤ (10 : ℝ) ^ 310 := by
        have h715 : (7 : ℝ) ^ 15 ≤ (10 : ℝ) ^ 13 := by norm_num
        have h318 : (3 : ℝ) ^ 18 ≤ (10 : ℝ) ^ 9 := by norm_num
        have h1 : (7 : ℝ) ^ 150 ≤ (10 : ℝ) ^ 130 := by
          calc (7 : ℝ) ^ 150 = ((7 : ℝ) ^ 15) ^ 10 := by rw [← pow_mul]
            _ ≤ ((10 : ℝ) ^ 13) ^ 10 := pow_le_pow_left₀ (by positivity) h715 10
            _ = (10 : ℝ) ^ 130 := by rw [← pow_mul]
        have h2 : (3 : ℝ) ^ 180 ≤ (10 : ℝ) ^ 90 := by
          calc (3 : ℝ) ^ 180 = ((3 : ℝ) ^ 18) ^ 10 := by rw [← pow_mul]
            _ ≤ ((10 : ℝ) ^ 9) ^ 10 := pow_le_pow_left₀ (by positivity) h318 10
            _ = (10 : ℝ) ^ 90 := by rw [← pow_mul]
        have h3 : C ^ 45 ≤ (10 : ℝ) ^ 90 := by
          calc C ^ 45 ≤ ((10 : ℝ) ^ 2) ^ 45 := pow_le_pow_left₀ hC_pos.le (by linarith) 45
            _ = (10 : ℝ) ^ 90 := by rw [← pow_mul]
        calc (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45
            ≤ (10 : ℝ) ^ 130 * (10 : ℝ) ^ 90 * (10 : ℝ) ^ 90 :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ 310 := by rw [← pow_add, ← pow_add]
      exact lt_of_lt_of_le h13 hcoef
    rw [hq7] at hq2e_lb
    have hcontra_l : (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 < (7 : ℝ) ^ 13 * (10 : ℝ) ^ 620 := by
      calc (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 = (6 * (10 : ℝ) ^ 62) ^ 13 := by rw [mul_pow, ← pow_mul]
        _ < (7 * (7 : ℝ) ^ (2 * e)) ^ 13 := pow_lt_pow_left₀ hq2e_lb (by positivity) (by decide)
        _ = (7 : ℝ) ^ 13 * ((7 : ℝ) ^ (13 * e)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
        _ < (7 : ℝ) ^ 13 * ((10 : ℝ) ^ 310) ^ 2 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h7_13e (by positivity) (by decide)) (by positivity)
        _ = (7 : ℝ) ^ 13 * (10 : ℝ) ^ 620 := by rw [← pow_mul]
    have hcontra_r : (7 : ℝ) ^ 13 * (10 : ℝ) ^ 620 ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 := by
      have h713 : (7 : ℝ) ^ 13 ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 186 := by
        have h1 : (7 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 12 := by norm_num
        have h2 : (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 186 := pow_le_pow_right₀ (by norm_num) (by decide)
        have h3 : (1 : ℝ) ≤ (6 : ℝ) ^ 13 := one_le_pow₀ (by norm_num)
        calc (7 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 186 := le_trans h1 h2
          _ = 1 * (10 : ℝ) ^ 186 := (one_mul _).symm
          _ ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 186 := mul_le_mul_of_nonneg_right h3 (by positivity)
      calc (7 : ℝ) ^ 13 * (10 : ℝ) ^ 620
          ≤ ((6 : ℝ) ^ 13 * (10 : ℝ) ^ 186) * (10 : ℝ) ^ 620 :=
            mul_le_mul_of_nonneg_right h713 (by positivity)
        _ = (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 := by rw [mul_assoc, ← pow_add]
    exact not_lt_of_ge hcontra_r hcontra_l
  · by_cases hq11 : q = 11
    · -- Branch 2: `q = 11`, `ε = 1 / 3` (0 primes! `omega 9 + omega 10 = 3`, `9^12 ≤ 11^11`)
      have hω9 : omega 9 = 1 := by
        unfold omega
        rw [show (9 : ℕ) = 3 ^ 2 by decide, Nat.primeFactors_prime_pow (by decide) (by decide),
          Finset.card_singleton]
      have hω10 : omega 10 = 2 := by
        unfold omega
        rw [show (10 : ℕ) = 2 * 5 by decide, Nat.primeFactors_mul (by decide) (by decide),
          Nat.Prime.primeFactors (by decide : Nat.Prime 2),
          Nat.Prime.primeFactors (by decide : Nat.Prime 5)]
        decide
      have hW4 : W ≤ 4 + omega P.v := by
        have h1 := hW_ub; rw [hq11] at h1
        rw [show 11 - 2 = 9 by decide, show 11 - 1 = 10 by decide, hω9, hω10] at h1
        omega
      have h3W : 3 ^ (3 * W) < 3 ^ 12 * 11 * 9 ^ e := by
        have h3v : 3 ^ (3 * omega P.v) < 9 ^ e * 11 := hq11 ▸ h3pow'
        calc 3 ^ (3 * W) ≤ 3 ^ (3 * (4 + omega P.v)) :=
              Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.mul_le_mul_left 3 hW4)
          _ = 3 ^ 12 * 3 ^ (3 * omega P.v) := by rw [mul_add, pow_add]
          _ < 3 ^ 12 * (9 ^ e * 11) := Nat.mul_lt_mul_of_pos_left h3v (by positivity)
          _ = 3 ^ 12 * 11 * 9 ^ e := by ring
      have h13 := hfree (1 / 3) (by norm_num)
      have hinv3 : (1 / 3 : ℝ) ^ (-(W : ℤ)) = (3 : ℝ) ^ W := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
      rw [hinv3, h43, hq11] at h13
      have hpow3 := pow_lt_pow_left₀ h13 (by positivity) (by decide : 3 ≠ 0)
      have hrpow3 : (((11 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (11 : ℝ) ^ (4 * e + 12) := by
        rw [← Real.rpow_natCast (((11 ^ (e + 3) : ℕ) : ℝ) ^ (4 / 3 : ℝ)) 3,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        have h4 : (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
        rw [h4, Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
        congr 1; ring
      have h3W_r : ((3 : ℝ) ^ W) ^ 3 < (3 : ℝ) ^ 12 * 11 * (9 : ℝ) ^ e := by
        have hcast : ((3 ^ (3 * W) : ℕ) : ℝ) < ((3 ^ 12 * 11 * 9 ^ e : ℕ) : ℝ) := by exact_mod_cast h3W
        rw [← pow_mul, mul_comm W 3]
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      rw [← pow_mul, mul_pow, mul_pow, hrpow3] at hpow3
      have h11_2e : (11 : ℝ) ^ (2 * e) < (11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e := by
        have hcomb : (11 : ℝ) ^ (2 * e) * (11 : ℝ) ^ (4 * e + 3) <
            ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * (11 : ℝ) ^ (4 * e + 3) := by
          calc (11 : ℝ) ^ (2 * e) * (11 : ℝ) ^ (4 * e + 3)
              = (11 : ℝ) ^ ((2 * e + 1) * 3) := by rw [← pow_add]; congr 1; ring
            _ < C ^ 3 * ((3 : ℝ) ^ W) ^ 3 * (11 : ℝ) ^ (4 * e + 12) := hpow3
            _ < C ^ 3 * ((3 : ℝ) ^ 12 * 11 * (9 : ℝ) ^ e) * (11 : ℝ) ^ (4 * e + 12) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3W_r (pow_pos hC_pos 3)) (by positivity)
            _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((11 : ℝ) * (11 : ℝ) ^ (4 * e + 12)) := by ring
            _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((11 : ℝ) ^ 10 * (11 : ℝ) ^ (4 * e + 3)) := by
                rw [← pow_succ', ← pow_add]; congr 2; ring
            _ = ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * (11 : ℝ) ^ (4 * e + 3) := by ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have h11_13e : (11 : ℝ) ^ (13 * e) < (10 : ℝ) ^ 276 := by
        have hpow12 := pow_lt_pow_left₀ h11_2e (by positivity) (by decide : 12 ≠ 0)
        have h912 : (9 : ℝ) ^ 12 ≤ (11 : ℝ) ^ 11 := by norm_num
        have h9e : ((9 : ℝ) ^ e) ^ 12 ≤ (11 : ℝ) ^ (11 * e) := by
          calc ((9 : ℝ) ^ e) ^ 12 = ((9 : ℝ) ^ 12) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ ((11 : ℝ) ^ 11) ^ e := pow_le_pow_left₀ (by positivity) h912 e
            _ = (11 : ℝ) ^ (11 * e) := by rw [← pow_mul]
        have hcomb : (11 : ℝ) ^ (13 * e) * (11 : ℝ) ^ (11 * e) <
            ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3) ^ 12 * (11 : ℝ) ^ (11 * e) := by
          calc (11 : ℝ) ^ (13 * e) * (11 : ℝ) ^ (11 * e)
              = ((11 : ℝ) ^ (2 * e)) ^ 12 := by rw [← pow_add, ← pow_mul]; congr 1; ring
            _ < ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) ^ 12 := hpow12
            _ = ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3) ^ 12 * ((9 : ℝ) ^ e) ^ 12 := by rw [mul_pow]
            _ ≤ ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3) ^ 12 * (11 : ℝ) ^ (11 * e) :=
                mul_le_mul_of_nonneg_left h9e (by positivity)
        have h13 := lt_of_mul_lt_mul_right hcomb (by positivity)
        have hbase : (11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 ≤ (10 : ℝ) ^ 23 := by
          have hC3 : C ^ 3 ≤ (10 : ℝ) ^ 6 := by
            calc C ^ 3 ≤ ((10 : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ hC_pos.le (by linarith) 3
              _ = (10 : ℝ) ^ 6 := by rw [← pow_mul]
          have h11_3 : (11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 17 := by norm_num
          calc (11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 ≤ (10 : ℝ) ^ 17 * (10 : ℝ) ^ 6 :=
                mul_le_mul h11_3 hC3 (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 23 := by rw [← pow_add]
        calc (11 : ℝ) ^ (13 * e) < ((11 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3) ^ 12 := h13
          _ ≤ ((10 : ℝ) ^ 23) ^ 12 := pow_le_pow_left₀ (by positivity) hbase 12
          _ = (10 : ℝ) ^ 276 := by rw [← pow_mul]
      rw [hq11] at hq2e_lb
      have hcontra_l : (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 < (7 : ℝ) ^ 13 * (10 : ℝ) ^ 552 := by
        calc (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 = (6 * (10 : ℝ) ^ 62) ^ 13 := by rw [mul_pow, ← pow_mul]
          _ < (7 * (11 : ℝ) ^ (2 * e)) ^ 13 := pow_lt_pow_left₀ hq2e_lb (by positivity) (by decide)
          _ = (7 : ℝ) ^ 13 * ((11 : ℝ) ^ (13 * e)) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
          _ < (7 : ℝ) ^ 13 * ((10 : ℝ) ^ 276) ^ 2 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h11_13e (by positivity) (by decide)) (by positivity)
          _ = (7 : ℝ) ^ 13 * (10 : ℝ) ^ 552 := by rw [← pow_mul]
      have hcontra_r : (7 : ℝ) ^ 13 * (10 : ℝ) ^ 552 ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 := by
        have h713 : (7 : ℝ) ^ 13 ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 254 := by
          have h1 : (7 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 12 := by norm_num
          have h2 : (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 254 := pow_le_pow_right₀ (by norm_num) (by decide)
          have h3 : (1 : ℝ) ≤ (6 : ℝ) ^ 13 := one_le_pow₀ (by norm_num)
          calc (7 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 254 := le_trans h1 h2
            _ = 1 * (10 : ℝ) ^ 254 := (one_mul _).symm
            _ ≤ (6 : ℝ) ^ 13 * (10 : ℝ) ^ 254 := mul_le_mul_of_nonneg_right h3 (by positivity)
        calc (7 : ℝ) ^ 13 * (10 : ℝ) ^ 552
            ≤ ((6 : ℝ) ^ 13 * (10 : ℝ) ^ 254) * (10 : ℝ) ^ 552 :=
              mul_le_mul_of_nonneg_right h713 (by positivity)
          _ = (6 : ℝ) ^ 13 * (10 : ℝ) ^ 806 := by rw [mul_assoc, ← pow_add]
      exact not_lt_of_ge hcontra_r hcontra_l
    · -- Branch 3: `q ≥ 13`, `e ≥ 8`, `ε = 1 / 6` + 11-prime cert `811` + `6^11 ≤ 27^6` + `9^36 ≤ 13^31`
      have hq13 : 13 ≤ q := by
        have hne9 : q ≠ 9 := fun h ↦ absurd (h ▸ hq_prime) (by decide)
        rcases hq_odd with ⟨t, ht⟩; omega
      set N : ℕ := (q - 2) * (q - 1)
      have hN_pos : 0 < N := Nat.mul_pos (by omega) (by omega)
      have hcop_q21 : Nat.Coprime (q - 2) (q - 1) := by
        have h1 : q - 1 = (q - 2) + 1 := by omega
        rw [h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      have hωN : omega N = omega (q - 2) + omega (q - 1) := by
        unfold omega
        have hdisj : Disjoint (q - 2).primeFactors (q - 1).primeFactors := by
          refine Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_
          have hrp := Nat.prime_of_mem_primeFactors hr1
          have hrg : r ∣ Nat.gcd (q - 2) (q - 1) :=
            Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hr1) (Nat.dvd_of_mem_primeFactors hr2)
          rw [hcop_q21.gcd_eq_one] at hrg
          exact hrp.not_dvd_one hrg
        rw [Nat.primeFactors_mul (by omega) (by omega), Finset.card_union_of_disjoint hdisj]
      have hW_ub' : W ≤ 1 + omega N + omega P.v := by omega
      have hN_lt_q2 : N < q ^ 2 := by
        dsimp only [N]; rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
      have h6N_r : (6 : ℝ) ^ omega N ≤ 811 * (q : ℝ) := by
        have habs := baker_prime_prod_absorption (ε₀ := 1 / 6) (δ := 1 / 2)
          (by norm_num) (by norm_num) hN_pos.ne'
        have hinv6 : (1 / 6 : ℝ) ^ (-(omega N : ℤ)) = (6 : ℝ) ^ omega N := by
          rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
        rw [hinv6] at habs
        have hrad_le_q2 : (radical N : ℝ) ≤ (q : ℝ) ^ 2 := by
          have h1 : radical N ≤ q ^ 2 :=
            le_trans (Nat.le_of_dvd hN_pos (radical_dvd_self hN_pos.ne').1) hN_lt_q2.le
          exact_mod_cast h1
        have hrpow_q : (radical N : ℝ) ^ (1 / 2 : ℝ) ≤ (q : ℝ) := by
          calc (radical N : ℝ) ^ (1 / 2 : ℝ) ≤ ((q : ℝ) ^ 2) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_q2 (by norm_num)
            _ = (q : ℝ) := by
                rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg q)]
                norm_num
        exact le_trans habs (mul_le_mul baker_prime_prod_sixth_half_cert hrpow_q
          (by positivity) (by norm_num))
      have h6v_nat : 6 ^ (11 * omega P.v) < 9 ^ (6 * e) * q ^ 6 := by
        have h611 : 6 ^ 11 ≤ 27 ^ 6 := by norm_num
        have h27eq : 27 ^ omega P.v = 3 ^ (3 * omega P.v) := by
          have h33 : (27 : ℕ) = 3 ^ 3 := by decide
          rw [h33, ← pow_mul]
        calc 6 ^ (11 * omega P.v) = (6 ^ 11) ^ omega P.v := by rw [← pow_mul]
          _ ≤ (27 ^ 6) ^ omega P.v := Nat.pow_le_pow_left h611 _
          _ = (27 ^ omega P.v) ^ 6 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = (3 ^ (3 * omega P.v)) ^ 6 := by rw [h27eq]
          _ < (9 ^ e * q) ^ 6 := Nat.pow_lt_pow_left h3pow' (by decide)
          _ = 9 ^ (6 * e) * q ^ 6 := by rw [mul_pow, ← pow_mul, mul_comm e 6]
      have h6v_66 : ((6 : ℝ) ^ omega P.v) ^ 66 < (9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 36 := by
        have h1 : ((6 : ℝ) ^ omega P.v) ^ 11 < (9 : ℝ) ^ (6 * e) * (q : ℝ) ^ 6 := by
          have hcast : ((6 ^ (11 * omega P.v) : ℕ) : ℝ) < ((9 ^ (6 * e) * q ^ 6 : ℕ) : ℝ) := by
            exact_mod_cast h6v_nat
          rw [← pow_mul, mul_comm (omega P.v) 11]
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
        calc ((6 : ℝ) ^ omega P.v) ^ 66 = (((6 : ℝ) ^ omega P.v) ^ 11) ^ 6 := by
              rw [← pow_mul, ← pow_mul, ← pow_mul]
          _ < ((9 : ℝ) ^ (6 * e) * (q : ℝ) ^ 6) ^ 6 := pow_lt_pow_left₀ h1 (by positivity) (by decide)
          _ = (9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 36 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
      have h16 := hfree (1 / 6) (by norm_num)
      have hinv6 : (1 / 6 : ℝ) ^ (-(W : ℤ)) = (6 : ℝ) ^ W := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
      rw [hinv6, h76] at h16
      have hpow66 := pow_lt_pow_left₀ h16 (by positivity) (by decide : 66 ≠ 0)
      have hrpow66 : (((q ^ (e + 3) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) ^ (66 : ℕ) = (q : ℝ) ^ (77 * e + 231) := by
        rw [← Real.rpow_natCast (((q ^ (e + 3) : ℕ) : ℝ) ^ (7 / 6 : ℝ)) 66,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        have h77 : (7 / 6 : ℝ) * ((66 : ℕ) : ℝ) = ((77 : ℕ) : ℝ) := by norm_num
        rw [h77, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
        congr 1; ring
      rw [← pow_mul, mul_pow, mul_pow, hrpow66] at hpow66
      have h6W_66 : ((6 : ℝ) ^ W) ^ 66 < (6 * 811 : ℝ) ^ 66 * (9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 102 := by
        have hle1 : (6 : ℝ) ^ W ≤ (6 : ℝ) * (6 : ℝ) ^ omega N * (6 : ℝ) ^ omega P.v := by
          calc (6 : ℝ) ^ W ≤ (6 : ℝ) ^ (1 + omega N + omega P.v) :=
                pow_le_pow_right₀ (by norm_num) hW_ub'
            _ = (6 : ℝ) * (6 : ℝ) ^ omega N * (6 : ℝ) ^ omega P.v := by
                rw [pow_add, pow_add, pow_one]
        have hle66 : ((6 : ℝ) ^ W) ^ 66 ≤
            (6 : ℝ) ^ 66 * ((6 : ℝ) ^ omega N) ^ 66 * ((6 : ℝ) ^ omega P.v) ^ 66 := by
          calc ((6 : ℝ) ^ W) ^ 66 ≤ ((6 : ℝ) * (6 : ℝ) ^ omega N * (6 : ℝ) ^ omega P.v) ^ 66 :=
                pow_le_pow_left₀ (by positivity) hle1 66
            _ = (6 : ℝ) ^ 66 * ((6 : ℝ) ^ omega N) ^ 66 * ((6 : ℝ) ^ omega P.v) ^ 66 := by
                rw [mul_pow, mul_pow]
        have h6N66 : ((6 : ℝ) ^ omega N) ^ 66 ≤ (811 : ℝ) ^ 66 * (q : ℝ) ^ 66 := by
          calc ((6 : ℝ) ^ omega N) ^ 66 ≤ (811 * (q : ℝ)) ^ 66 :=
                pow_le_pow_left₀ (by positivity) h6N_r 66
            _ = (811 : ℝ) ^ 66 * (q : ℝ) ^ 66 := by rw [mul_pow]
        calc ((6 : ℝ) ^ W) ^ 66
            ≤ (6 : ℝ) ^ 66 * ((6 : ℝ) ^ omega N) ^ 66 * ((6 : ℝ) ^ omega P.v) ^ 66 := hle66
          _ ≤ (6 : ℝ) ^ 66 * ((811 : ℝ) ^ 66 * (q : ℝ) ^ 66) * ((6 : ℝ) ^ omega P.v) ^ 66 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h6N66 (by positivity)) (by positivity)
          _ < (6 : ℝ) ^ 66 * ((811 : ℝ) ^ 66 * (q : ℝ) ^ 66) * ((9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 36) :=
              mul_lt_mul_of_pos_left h6v_66 (by positivity)
          _ = (6 * 811 : ℝ) ^ 66 * (9 : ℝ) ^ (36 * e) * ((q : ℝ) ^ 66 * (q : ℝ) ^ 36) := by
              rw [mul_pow]; ring
          _ = (6 * 811 : ℝ) ^ 66 * (9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 102 := by rw [← pow_add]
      have h9_shift : (9 : ℝ) ^ (36 * e) ≤ (9 : ℝ) ^ 288 * (q : ℝ) ^ (31 * (e - 8)) := by
        have h936 : (9 : ℝ) ^ 36 ≤ (q : ℝ) ^ 31 := by
          have h1 : (9 : ℝ) ^ 36 ≤ (13 : ℝ) ^ 31 := by norm_num
          have h2 : (13 : ℝ) ^ 31 ≤ (q : ℝ) ^ 31 :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) 31
          exact le_trans h1 h2
        have hsplit : 36 * e = 288 + 36 * (e - 8) := by omega
        rw [hsplit, pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (9 : ℝ) ^ (36 * (e - 8)) = ((9 : ℝ) ^ 36) ^ (e - 8) := by rw [← pow_mul]
          _ ≤ ((q : ℝ) ^ 31) ^ (e - 8) := pow_le_pow_left₀ (by positivity) h936 _
          _ = (q : ℝ) ^ (31 * (e - 8)) := by rw [← pow_mul]
      have hq_24e : (q : ℝ) ^ (24 * e - 19) < (10 : ℝ) ^ 653 := by
        have hcoef : (6 * 811 * C) ^ 66 * (9 : ℝ) ^ 288 ≤ (10 : ℝ) ^ 653 := by
          have h1 : (6 * 811 : ℝ) * C ≤ 5 * (10 : ℝ) ^ 5 := by linarith
          have h566 : (5 : ℝ) ^ 66 ≤ (10 : ℝ) ^ 47 := by norm_num
          have hpart1 : (6 * 811 * C) ^ 66 ≤ (10 : ℝ) ^ 377 := by
            calc (6 * 811 * C) ^ 66 ≤ (5 * (10 : ℝ) ^ 5) ^ 66 := pow_le_pow_left₀ (by positivity) h1 66
              _ = (5 : ℝ) ^ 66 * (10 : ℝ) ^ 330 := by rw [mul_pow, ← pow_mul]
              _ ≤ (10 : ℝ) ^ 47 * (10 : ℝ) ^ 330 := mul_le_mul_of_nonneg_right h566 (by positivity)
              _ = (10 : ℝ) ^ 377 := by rw [← pow_add]
          have h9288 : (9 : ℝ) ^ 288 ≤ (10 : ℝ) ^ 276 := by
            have h9_36 : (9 : ℝ) ^ 36 ≤ 3 * (10 : ℝ) ^ 34 := by norm_num
            have h3_8 : (3 : ℝ) ^ 8 ≤ (10 : ℝ) ^ 4 := by norm_num
            calc (9 : ℝ) ^ 288 = ((9 : ℝ) ^ 36) ^ 8 := by rw [← pow_mul]
              _ ≤ (3 * (10 : ℝ) ^ 34) ^ 8 := pow_le_pow_left₀ (by positivity) h9_36 8
              _ = (3 : ℝ) ^ 8 * (10 : ℝ) ^ 272 := by rw [mul_pow, ← pow_mul]
              _ ≤ (10 : ℝ) ^ 4 * (10 : ℝ) ^ 272 := mul_le_mul_of_nonneg_right h3_8 (by positivity)
              _ = (10 : ℝ) ^ 276 := by rw [← pow_add]
          calc (6 * 811 * C) ^ 66 * (9 : ℝ) ^ 288 ≤ (10 : ℝ) ^ 377 * (10 : ℝ) ^ 276 :=
                mul_le_mul hpart1 h9288 (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 653 := by rw [← pow_add]
        have hexp_eq : (24 * e - 19) + (31 * (e - 8) + 77 * e + 333) = (2 * e + 1) * 66 := by omega
        have hcomb : (q : ℝ) ^ (24 * e - 19) * (q : ℝ) ^ (31 * (e - 8) + 77 * e + 333) <
            (10 : ℝ) ^ 653 * (q : ℝ) ^ (31 * (e - 8) + 77 * e + 333) := by
          calc (q : ℝ) ^ (24 * e - 19) * (q : ℝ) ^ (31 * (e - 8) + 77 * e + 333)
              = (q : ℝ) ^ ((2 * e + 1) * 66) := by rw [← pow_add, hexp_eq]
            _ < C ^ 66 * ((6 : ℝ) ^ W) ^ 66 * (q : ℝ) ^ (77 * e + 231) := hpow66
            _ < C ^ 66 * ((6 * 811 : ℝ) ^ 66 * (9 : ℝ) ^ (36 * e) * (q : ℝ) ^ 102) *
                  (q : ℝ) ^ (77 * e + 231) :=
                mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h6W_66 (pow_pos hC_pos 66)) (by positivity)
            _ = (6 * 811 * C) ^ 66 * (9 : ℝ) ^ (36 * e) *
                  ((q : ℝ) ^ 102 * (q : ℝ) ^ (77 * e + 231)) := by rw [mul_pow]; ring
            _ ≤ (6 * 811 * C) ^ 66 * ((9 : ℝ) ^ 288 * (q : ℝ) ^ (31 * (e - 8))) *
                  (q : ℝ) ^ (77 * e + 333) := by
                rw [← pow_add, show 102 + (77 * e + 231) = 77 * e + 333 by ring]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left h9_shift (by positivity)) (by positivity)
            _ = ((6 * 811 * C) ^ 66 * (9 : ℝ) ^ 288) * (q : ℝ) ^ (31 * (e - 8) + 77 * e + 333) := by
                conv_rhs => rw [add_assoc, pow_add]
                simp only [mul_assoc]
            _ ≤ (10 : ℝ) ^ 653 * (q : ℝ) ^ (31 * (e - 8) + 77 * e + 333) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hcontra_l : (6 : ℝ) ^ 173 * (10 : ℝ) ^ 10726 < (7 : ℝ) ^ 173 * (10 : ℝ) ^ 10448 := by
        calc (6 : ℝ) ^ 173 * (10 : ℝ) ^ 10726 = (6 * (10 : ℝ) ^ 62) ^ 173 := by
              rw [mul_pow, ← pow_mul]
          _ < (7 * (q : ℝ) ^ (2 * e)) ^ 173 := pow_lt_pow_left₀ hq2e_lb (by positivity) (by decide)
          _ = (7 : ℝ) ^ 173 * (q : ℝ) ^ (346 * e) := by rw [mul_pow, ← pow_mul]; congr 2; ring
          _ ≤ (7 : ℝ) ^ 173 * (q : ℝ) ^ (16 * (24 * e - 19)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq_ge1_r (by omega)) (by positivity)
          _ = (7 : ℝ) ^ 173 * ((q : ℝ) ^ (24 * e - 19)) ^ 16 := by rw [← pow_mul, mul_comm 16]
          _ < (7 : ℝ) ^ 173 * ((10 : ℝ) ^ 653) ^ 16 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_24e (by positivity) (by decide)) (by positivity)
          _ = (7 : ℝ) ^ 173 * (10 : ℝ) ^ 10448 := by rw [← pow_mul]
      have hcontra_r : (7 : ℝ) ^ 173 * (10 : ℝ) ^ 10448 ≤ (6 : ℝ) ^ 173 * (10 : ℝ) ^ 10726 := by
        have h7173 : (7 : ℝ) ^ 173 ≤ (6 : ℝ) ^ 173 * (10 : ℝ) ^ 278 := by
          have h1 : (7 : ℝ) ^ 173 ≤ (6 : ℝ) ^ 173 * (10 : ℝ) ^ 12 := by norm_num
          have h2 : (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 278 := pow_le_pow_right₀ (by norm_num) (by decide)
          exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        calc (7 : ℝ) ^ 173 * (10 : ℝ) ^ 10448
            ≤ ((6 : ℝ) ^ 173 * (10 : ℝ) ^ 278) * (10 : ℝ) ^ 10448 :=
              mul_le_mul_of_nonneg_right h7173 (by positivity)
          _ = (6 : ℝ) ^ 173 * (10 : ℝ) ^ 10726 := by rw [mul_assoc, ← pow_add]
      exact not_lt_of_ge hcontra_r hcontra_l

/-! ### Block 3 — Deng `5/6` (`ω ≥ 7`) & `D₀ ⊔ V₀` Split + All-`a` Direct Baker (`V5S-2A`, `V5S-2B`) -/

/-- **Block 3 (Theorem 3.1 — `V5S-2A`)**: Deng's `5/6` bound `n ^ 6 < 2 ^ (5 * 4 ^ ω(n))`
coupled with Ochem–Rao `10 ^ 1500 < n` immediately forces `7 ≤ omega n`. -/
theorem deng_five_sixths_ochem_rao_omega_ge_seven
    (hDeng : ∀ n : ℕ, Odd n → Nat.Perfect n → n ^ 6 < 2 ^ (5 * 4 ^ omega n))
    (hOR : OchemRaoLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    7 ≤ omega n := by
  by_contra hlt
  have hω6 : omega n ≤ 6 := by omega
  have hn_gt : 10 ^ 1500 < n := (hOR n hodd hperf).1
  have hn6_gt : 10 ^ 9000 < n ^ 6 := by
    calc 10 ^ 9000 = (10 ^ 1500) ^ 6 := by rw [← pow_mul]
      _ < n ^ 6 := Nat.pow_lt_pow_left hn_gt (by decide)
  have h2_20480 : 2 ^ 20480 < 10 ^ 9000 := by
    have h2_13 : 2 ^ 13 ≤ 10 ^ 4 := by decide
    have h1 : 2 ^ 20480 ≤ 2 ^ (13 * 1576) :=
      pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide : 20480 ≤ 13 * 1576)
    have h2 : 2 ^ (13 * 1576) ≤ 10 ^ (4 * 1576) := by
      rw [pow_mul, pow_mul]; exact pow_le_pow_left₀ (Nat.zero_le _) h2_13 1576
    have h3 : 10 ^ (4 * 1576) < 10 ^ 9000 :=
      pow_lt_pow_right₀ (by decide : (1 : ℕ) < 10) (by decide : 4 * 1576 < 9000)
    exact lt_of_le_of_lt (le_trans h1 h2) h3
  have hbound : n ^ 6 < 2 ^ 20480 := by
    have hexp : 5 * 4 ^ omega n ≤ 20480 :=
      le_trans (Nat.mul_le_mul_left 5 (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 4) hω6)) (by decide)
    exact lt_of_lt_of_le (hDeng n hodd hperf) (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) hexp)
  exact lt_asymm (lt_trans hbound h2_20480) hn6_gt

private theorem alpha_one_global_n_bounds_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    q₀ ∈ P.index.primeFactors ∧
    n < 4 * (radical P.index) ^ 2 * m₀ ^ 8 ∧
    (¬ (q₀ ∣ P.s * P.v ^ 2) → n < 4 * m₀ ^ 6) := by
  intro m₀
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5n hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _, _, _, _, _, _, hσm₀_lt, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hq₀_dvd_d : q₀ ∣ P.index :=
    (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
  have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq₀_pr, hq₀_dvd_d, hd_pos.ne'⟩
  have hq₀_le_R₀ : q₀ ≤ radical P.index :=
    Nat.le_of_dvd (radical_dvd_self hd_pos.ne').2 (Finset.dvd_prod_of_mem id hq₀_mem_d)
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hσq_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := sigma_prime_pow_pos_v5n hq₀_pr (2 * e₀)
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hd_eq_gσ : P.index = g * σ 1 (m₀ ^ 2) := by
    have hm2_eq : P.m ^ 2 = m₀ ^ 2 * q₀ ^ (2 * e₀) := by
      rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]
    have hσm2 : P.p * P.index = σ 1 (P.m ^ 2) := by
      have h := P.hsigma_m; rw [hα1, pow_one] at h
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; linarith
    have hcop_sq : Nat.Coprime (m₀ ^ 2) (q₀ ^ (2 * e₀)) := (hcop_q₀_m₀.symm.pow 2 (2 * e₀))
    have hmul : P.p * P.index = P.p * (g * σ 1 (m₀ ^ 2)) := by
      calc P.p * P.index = σ 1 (m₀ ^ 2 * q₀ ^ (2 * e₀)) := by rw [hσm2, hm2_eq]
        _ = σ 1 (m₀ ^ 2) * σ 1 (q₀ ^ (2 * e₀)) := isMultiplicative_sigma.map_mul_of_coprime hcop_sq
        _ = σ 1 (m₀ ^ 2) * (P.p * g) := by rw [hpg]
        _ = P.p * (g * σ 1 (m₀ ^ 2)) := by ring
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hmul
  have hm2_dh : P.m ^ 2 = P.index * (P.s * P.v ^ 2) := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]; ring
  set a : ℕ := (P.s * P.v ^ 2).factorization q₀
  set X : ℕ := (P.s * P.v ^ 2) / q₀ ^ a
  have hqa_dvd_h : q₀ ^ a ∣ P.s * P.v ^ 2 := Nat.ordProj_dvd (P.s * P.v ^ 2) q₀
  have hX_mul : q₀ ^ a * X = P.s * P.v ^ 2 := Nat.mul_div_cancel' hqa_dvd_h
  have hX_pos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h0 | hp
    · rw [h0, mul_zero] at hX_mul; omega
    · exact hp
  have hq_ndvd_X : ¬ (q₀ ∣ X) := by
    intro hdvd
    have hpow : q₀ ^ (a + 1) ∣ P.s * P.v ^ 2 := by
      rw [← hX_mul, pow_succ]; exact mul_dvd_mul_left (q₀ ^ a) hdvd
    have hle := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hpow
    omega
  have hq_ndvd_g : ¬ (q₀ ∣ g) := by
    intro hdvd
    have hq_dvd_σ : q₀ ∣ σ 1 (q₀ ^ (2 * e₀)) := dvd_trans hdvd ⟨P.p, by rw [mul_comm g P.p, hpg]⟩
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
    have hq_dvd_rhs : q₀ ∣ q₀ ^ (2 * e₀ + 1) := dvd_pow_self q₀ (by omega)
    have hq_dvd_1 : q₀ ∣ 1 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right hq_dvd_σ (q₀ - 1))).mp (hgeom ▸ hq_dvd_rhs)
    exact hq₀_pr.not_dvd_one hq_dvd_1
  have hgX_dvd_m₀2 : g * X ∣ m₀ ^ 2 := by
    have hcop_gX : Nat.Coprime (g * X) (q₀ ^ (2 * e₀)) :=
      ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_g).mul_right
        (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_X)).symm.pow_right (2 * e₀)
    have hdvd : g * X ∣ q₀ ^ (2 * e₀) * m₀ ^ 2 := by
      have hm2_eq : q₀ ^ (2 * e₀) * m₀ ^ 2 = P.m ^ 2 := by
        rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]; ring
      rw [hm2_eq, hm2_dh, hd_eq_gσ, ← hX_mul]
      exact ⟨σ 1 (m₀ ^ 2) * q₀ ^ a, by ring⟩
    exact hcop_gX.dvd_of_dvd_mul_left hdvd
  have hgX_le_m₀2 : g * X ≤ m₀ ^ 2 := Nat.le_of_dvd (pow_pos hm₀_pos 2) hgX_dvd_m₀2
  have hq2e_lt_gp : q₀ ^ (2 * e₀) < g * P.p := by
    rw [mul_comm g P.p, hpg, sigma_one_prime_pow hq₀_pr, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have ha_lt_2e : a < 2 * e₀ := by
    by_contra hge
    have hle : q₀ ^ (2 * e₀) ≤ q₀ ^ a := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    have h2q2e : 2 * q₀ ^ (2 * e₀) ≤ P.p + 1 := by
      calc 2 * q₀ ^ (2 * e₀) ≤ 2 * (q₀ ^ a * X) :=
            Nat.mul_le_mul_left 2 (le_trans hle (Nat.le_mul_of_pos_right _ hX_pos))
        _ = P.p + 1 := by rw [hX_mul, ← hp1]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq₀_pr (2 * e₀)
    have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := Nat.le_of_dvd hσq_pos ⟨g, hpg.symm⟩
    have h2p_lt : 2 * (q₀ - 1) * P.p < 2 * q₀ * q₀ ^ (2 * e₀) := by
      calc 2 * (q₀ - 1) * P.p ≤ 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * e₀))) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp_le_σ)
        _ < 2 * (q₀ * q₀ ^ (2 * e₀)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = 2 * q₀ * q₀ ^ (2 * e₀) := by ring
    have hq2e_ge9 : 9 ≤ q₀ ^ (2 * e₀) := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ q₀ ^ 2 := Nat.pow_le_pow_left hq₀_ge3 2
        _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    have hmul_lb : 2 * (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) ≤ 2 * (q₀ - 1) * (P.p + 1) :=
      Nat.mul_le_mul_left _ h2q2e
    have hcontra : 2 * q₀ * q₀ ^ (2 * e₀) + 2 * (q₀ - 1) ≤ 2 * (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
      have h1 : 2 * q₀ + 2 ≤ 4 * (q₀ - 1) := by omega
      have h2 : (2 * q₀ + 2) * q₀ ^ (2 * e₀) ≤ 4 * (q₀ - 1) * q₀ ^ (2 * e₀) :=
        Nat.mul_le_mul_right _ h1
      have h3 : 2 * (q₀ - 1) ≤ 2 * q₀ ^ (2 * e₀) := by
        have : q₀ ≤ q₀ ^ (2 * e₀) := by
          calc q₀ = q₀ ^ 1 := (pow_one q₀).symm
            _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
        omega
      linarith
    have hlt_rhs : 2 * (q₀ - 1) * (P.p + 1) < 2 * q₀ * q₀ ^ (2 * e₀) + 2 * (q₀ - 1) := by
      have hid : 2 * (q₀ - 1) * (P.p + 1) = 2 * (q₀ - 1) * P.p + 2 * (q₀ - 1) := by ring
      omega
    omega
  have hm2_q2e : P.m ^ 2 = q₀ ^ (2 * e₀) * m₀ ^ 2 := by
    rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]; ring
  have ha0_bound : ¬ (q₀ ∣ P.s * P.v ^ 2) → n < 4 * m₀ ^ 6 := by
    intro hndvd
    have ha0 : a = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    rw [ha0, pow_zero, one_mul] at hX_mul
    have hp_lt_2m₀2 : P.p < 2 * m₀ ^ 2 := by
      have hX_le : X ≤ m₀ ^ 2 := le_trans (Nat.le_mul_of_pos_left X hg_pos) hgX_le_m₀2
      omega
    have hq2e_lt_2m₀2 : q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 := by
      calc q₀ ^ (2 * e₀) < g * P.p := hq2e_lt_gp
        _ < g * (2 * X) := Nat.mul_lt_mul_of_pos_left (by omega) hg_pos
        _ = 2 * (g * X) := by ring
        _ ≤ 2 * m₀ ^ 2 := Nat.mul_le_mul_left 2 hgX_le_m₀2
    calc n = P.p * (q₀ ^ (2 * e₀) * m₀ ^ 2) := by
          conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one, hm2_q2e]
      _ < (2 * m₀ ^ 2) * ((2 * m₀ ^ 2) * m₀ ^ 2) :=
          Nat.mul_lt_mul_of_lt_of_lt hp_lt_2m₀2 (Nat.mul_lt_mul_of_pos_right hq2e_lt_2m₀2 (pow_pos hm₀_pos 2))
      _ = 4 * m₀ ^ 6 := by ring
  have hall_bound : n < 4 * (radical P.index) ^ 2 * m₀ ^ 8 := by
    have hqa_lt_R0g : q₀ ^ a < radical P.index * g := by
      rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
      · rw [ha0, pow_zero]
        have h1 : 3 ≤ radical P.index := le_trans hq₀_ge3 hq₀_le_R₀
        nlinarith
      · have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
          rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
        have hqg_ge2 : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg_pos
        have hsum : q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1) =
            2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by
          have hsub : 1 + ((q₀ - 1) * g - 1) = (q₀ - 1) * g := by omega
          calc q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1)
              = (1 + (q₀ - 1) * (P.p * g)) + ((q₀ - 1) * g - 1) := by rw [← hgeom]
            _ = (q₀ - 1) * g * P.p + (1 + ((q₀ - 1) * g - 1)) := by ring
            _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
            _ = (q₀ - 1) * g * (P.p + 1) := by ring
            _ = (q₀ - 1) * g * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
            _ = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by ring
        have hqa_dvd_A : q₀ ^ a ∣ q₀ ^ (2 * e₀ + 1) := pow_dvd_pow q₀ (by omega)
        have hqa_dvd_C : q₀ ^ a ∣ 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) :=
          dvd_mul_of_dvd_right hqa_dvd_h _
        have hqa_dvd_B : q₀ ^ a ∣ (q₀ - 1) * g - 1 :=
          (Nat.dvd_add_right hqa_dvd_A).mp (hsum ▸ hqa_dvd_C)
        have hqa_le_B : q₀ ^ a ≤ (q₀ - 1) * g - 1 := Nat.le_of_dvd (by omega) hqa_dvd_B
        have hB_lt : (q₀ - 1) * g - 1 < q₀ * g := by
          have : (q₀ - 1) * g ≤ q₀ * g := Nat.mul_le_mul_right g (Nat.sub_le q₀ 1)
          omega
        exact lt_of_lt_of_le (lt_of_le_of_lt hqa_le_B hB_lt) (Nat.mul_le_mul_right g hq₀_le_R₀)
    have hp_lt : P.p < 2 * radical P.index * m₀ ^ 2 := by
      have hp_lt_2h : P.p < 2 * (q₀ ^ a * X) := by rw [hX_mul]; omega
      calc P.p < 2 * (q₀ ^ a * X) := hp_lt_2h
        _ < 2 * ((radical P.index * g) * X) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hqa_lt_R0g hX_pos) (by decide)
        _ = 2 * radical P.index * (g * X) := by ring
        _ ≤ 2 * radical P.index * m₀ ^ 2 := Nat.mul_le_mul_left _ hgX_le_m₀2
    have hq2e_lt : q₀ ^ (2 * e₀) < 2 * radical P.index * m₀ ^ 4 := by
      have hg_le : g ≤ m₀ ^ 2 := le_trans (Nat.le_mul_of_pos_right g hX_pos) hgX_le_m₀2
      calc q₀ ^ (2 * e₀) < g * P.p := hq2e_lt_gp
        _ < g * (2 * radical P.index * m₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt hg_pos
        _ = 2 * radical P.index * (g * m₀ ^ 2) := by ring
        _ ≤ 2 * radical P.index * (m₀ ^ 2 * m₀ ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg_le)
        _ = 2 * radical P.index * m₀ ^ 4 := by ring
    calc n = P.p * (q₀ ^ (2 * e₀) * m₀ ^ 2) := by
          conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one, hm2_q2e]
      _ < (2 * radical P.index * m₀ ^ 2) * ((2 * radical P.index * m₀ ^ 4) * m₀ ^ 2) :=
          Nat.mul_lt_mul_of_lt_of_lt hp_lt
            (Nat.mul_lt_mul_of_pos_right hq2e_lt (pow_pos hm₀_pos 2))
      _ = 4 * (radical P.index) ^ 2 * m₀ ^ 8 := by ring
  exact ⟨hq₀_mem_d, hall_bound, ha0_bound⟩

private theorem per_prime_D0_bounds_v5n
    {C : ℝ} (hC_pos : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_D : q ∈ P.index.primeFactors.erase q₀) :
    let e_q := P.m.factorization q
    ((q : ℝ) ^ e_q) ^ 7 <
      (6 * C * (3 : ℝ) ^ omega P.index) ^ 6 * (radical P.index : ℝ) ^ 8 ∧
    ((q : ℝ) ^ e_q) ^ 17 <
      (1420 * C * (4 : ℝ) ^ omega P.index) ^ 12 * (radical P.index : ℝ) ^ 15 := by
  intro e_q
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq_D).1
  have hq_d : q ∈ P.index.primeFactors := Finset.mem_of_mem_erase hq_D
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_d
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_pr, hq_pr.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq_d) hd_dvd_m2), hm_pos.ne'⟩
  have heq_pos : 1 ≤ e_q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
  obtain ⟨q₁, hq₁, hp_dvd₁, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_eq : q₀ = q₁ := huniq.1 q₀ hq₀ hp_dvd
  subst hq₀_eq
  have hσq_dvd_d : σ 1 (q ^ (2 * e_q)) ∣ P.index := huniq.2.2.2.1 q hq_m hq_ne
  have hσq_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_prime_pow_pos_v5n hq_pr (2 * e_q)
  set b_q : ℕ := (q - 1) * σ 1 (q ^ (2 * e_q))
  set c_q : ℕ := q ^ (2 * e_q + 1)
  have hb_pos : 0 < b_q := Nat.mul_pos (by have := hq_pr.two_le; omega) hσq_pos
  have hsum_q : 1 + b_q = c_q := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
  set M_q : ℕ := 1 * b_q * c_q
  -- `q ∤ σ 1 (q ^ (2 * e_q))`
  have hq_ndvd_σ : ¬ (q ∣ σ 1 (q ^ (2 * e_q))) := fun hd ↦ by
    have hq_dvd_c : q ∣ c_q := dvd_pow_self q (by omega)
    have hq_dvd_1 : q ∣ 1 :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_right hd (q - 1))).mp (hsum_q ▸ hq_dvd_c)
    exact hq_pr.not_dvd_one hq_dvd_1
  -- `omega M_q ≤ omega P.index + omega (q - 1)` (NO `+ 1` since `q ∈ P.index.primeFactors`!)
  have hωM : omega M_q ≤ omega P.index + omega (q - 1) := by
    have hsub : M_q.primeFactors ⊆ P.index.primeFactors ∪ (q - 1).primeFactors := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      dsimp only [M_q] at hrd; rw [one_mul] at hrd
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hrp, hrq1, by have := hq_pr.two_le; omega⟩)
        · exact Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩)
      · rw [(Nat.prime_dvd_prime_iff_eq hrp hq_pr).mp (hrp.dvd_of_dvd_pow hrc)]
        exact Finset.mem_union_left _ hq_d
    unfold omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  -- `radical M_q ≤ q * radical P.index` (cancellation: `rad(σ) ∣ rad(d) / q`!)
  have hradM : radical M_q ≤ q * radical P.index := by
    have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
    have hq_dvd_rad : q ∣ radical P.index := Finset.dvd_prod_of_mem id hq_d
    set R' : ℕ := radical P.index / q
    have hqR' : q * R' = radical P.index := Nat.mul_div_cancel' hq_dvd_rad
    have hR'_pos : 0 < R' := by
      rcases Nat.eq_zero_or_pos R' with h0 | hp
      · rw [h0, mul_zero] at hqR'; omega
      · exact hp
    have hT_pos : 0 < q * (q - 1) * R' :=
      Nat.mul_pos (Nat.mul_pos hq_pr.pos (by have := hq_pr.two_le; omega)) hR'_pos
    have hle1 : radical M_q ≤ q * (q - 1) * R' := by
      refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      dsimp only [M_q] at hrd; rw [one_mul] at hrd
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) R'
        · have hr_ne_q : r ≠ q := fun heq ↦ hq_ndvd_σ (heq ▸ hrσ)
          have hr_dvd_rad : r ∣ q * R' := by
            rw [hqR']
            exact Finset.dvd_prod_of_mem id
              (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩)
          have hr_dvd_R' : r ∣ R' := ((Nat.coprime_primes hrp hq_pr).mpr hr_ne_q).dvd_of_dvd_mul_left hr_dvd_rad
          exact dvd_mul_of_dvd_right hr_dvd_R' _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrc) (q - 1)) R'
    calc radical M_q ≤ q * (q - 1) * R' := hle1
      _ = (q - 1) * (q * R') := by ring
      _ = (q - 1) * radical P.index := by rw [hqR']
      _ ≤ q * radical P.index := Nat.mul_le_mul_right _ (Nat.sub_le q 1)
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pr.one_le
  have hrad_r : (radical M_q : ℝ) ≤ (q : ℝ) * (radical P.index : ℝ) := by exact_mod_cast hradM
  have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
  constructor
  · -- Choice A: `(ε₀, δ) = (1 / 3, 1 / 2)`, `K = 6`
    have habc := hBaker (1 / 3) (by norm_num) 1 b_q c_q zero_lt_one hb_pos hsum_q (Nat.coprime_one_left _)
    have hinv3 : (1 / 3 : ℝ) ^ (-(omega M_q : ℤ)) = (3 : ℝ) ^ omega M_q := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h43 : (1 : ℝ) + 1 / 3 = 4 / 3 := by norm_num
    change (c_q : ℝ) < C * (1 / 3 : ℝ) ^ (-(omega M_q : ℤ)) * (radical M_q : ℝ) ^ (1 + 1 / 3 : ℝ) at habc
    rw [hinv3, h43] at habc
    have h3qm1 : (3 : ℝ) ^ omega (q - 1) ≤ 6 * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have habs := baker_prime_prod_absorption (ε₀ := 1 / 3) (δ := 1 / 2)
        (by norm_num) (by norm_num) hqm1_pos.ne'
      have hinv : (1 / 3 : ℝ) ^ (-(omega (q - 1) : ℤ)) = (3 : ℝ) ^ omega (q - 1) := by
        rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      rw [hinv] at habs
      have hrad_le_q : (radical (q - 1) : ℝ) ≤ (q : ℝ) := by
        have h1 : radical (q - 1) ≤ q :=
          le_trans (Nat.le_of_dvd hqm1_pos (radical_dvd_self hqm1_pos.ne').1) (Nat.sub_le q 1)
        exact_mod_cast h1
      exact le_trans habs (mul_le_mul baker_prime_prod_third_half_cert
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_q (by norm_num)) (by positivity) (by norm_num))
    have h3M : (3 : ℝ) ^ omega M_q ≤ (3 : ℝ) ^ omega P.index * (6 * (q : ℝ) ^ (1 / 2 : ℝ)) := by
      calc (3 : ℝ) ^ omega M_q ≤ (3 : ℝ) ^ (omega P.index + omega (q - 1)) :=
            pow_le_pow_right₀ (by norm_num) hωM
        _ = (3 : ℝ) ^ omega P.index * (3 : ℝ) ^ omega (q - 1) := by rw [pow_add]
        _ ≤ (3 : ℝ) ^ omega P.index * (6 * (q : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3qm1 (by positivity)
    have hpow6 := pow_lt_pow_left₀ habc (by positivity) (by decide : 6 ≠ 0)
    have h3M6 : ((3 : ℝ) ^ omega M_q) ^ 6 ≤ (6 * (3 : ℝ) ^ omega P.index) ^ 6 * (q : ℝ) ^ 3 := by
      have hq_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (6 : ℕ) = (q : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 6, ← Real.rpow_mul (Nat.cast_nonneg q)]
        have h3 : (1 / 2 : ℝ) * ((6 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
        rw [h3, Real.rpow_natCast]
      calc ((3 : ℝ) ^ omega M_q) ^ 6
          ≤ ((3 : ℝ) ^ omega P.index * (6 * (q : ℝ) ^ (1 / 2 : ℝ))) ^ 6 :=
            pow_le_pow_left₀ (by positivity) h3M 6
        _ = (6 * (3 : ℝ) ^ omega P.index) ^ 6 * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (6 : ℕ) := by
            rw [mul_pow, mul_pow, mul_pow]; ring
        _ = (6 * (3 : ℝ) ^ omega P.index) ^ 6 * (q : ℝ) ^ 3 := by rw [hq_sq]
    have hrpow6 : ((radical M_q : ℝ) ^ (4 / 3 : ℝ)) ^ (6 : ℕ) ≤
        (q : ℝ) ^ 8 * (radical P.index : ℝ) ^ 8 := by
      rw [← Real.rpow_natCast ((radical M_q : ℝ) ^ (4 / 3 : ℝ)) 6,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h8 : (4 / 3 : ℝ) * ((6 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
      rw [h8, Real.rpow_natCast]
      calc (radical M_q : ℝ) ^ 8 ≤ ((q : ℝ) * (radical P.index : ℝ)) ^ 8 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 8
        _ = (q : ℝ) ^ 8 * (radical P.index : ℝ) ^ 8 := by rw [mul_pow]
    have hcomb : ((q : ℝ) ^ e_q) ^ 7 * (q : ℝ) ^ 11 <
        ((6 * C * (3 : ℝ) ^ omega P.index) ^ 6 * (radical P.index : ℝ) ^ 8) * (q : ℝ) ^ 11 := by
      calc ((q : ℝ) ^ e_q) ^ 7 * (q : ℝ) ^ 11 = (q : ℝ) ^ (7 * e_q + 11) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (q : ℝ) ^ (12 * e_q + 6) := pow_le_pow_right₀ hq_ge1_r (by omega)
        _ = (c_q : ℝ) ^ 6 := by dsimp only [c_q]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
        _ < (C * (3 : ℝ) ^ omega M_q * (radical M_q : ℝ) ^ (4 / 3 : ℝ)) ^ 6 := hpow6
        _ = C ^ 6 * ((3 : ℝ) ^ omega M_q) ^ 6 * ((radical M_q : ℝ) ^ (4 / 3 : ℝ)) ^ 6 := by
            rw [mul_pow, mul_pow]
        _ ≤ C ^ 6 * ((6 * (3 : ℝ) ^ omega P.index) ^ 6 * (q : ℝ) ^ 3) *
              ((q : ℝ) ^ 8 * (radical P.index : ℝ) ^ 8) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h3M6 (by positivity)) hrpow6 (by positivity) (by positivity)
        _ = ((6 * C * (3 : ℝ) ^ omega P.index) ^ 6 * (radical P.index : ℝ) ^ 8) *
              ((q : ℝ) ^ 3 * (q : ℝ) ^ 8) := by rw [mul_pow, mul_pow, mul_pow]; ring
        _ = ((6 * C * (3 : ℝ) ^ omega P.index) ^ 6 * (radical P.index : ℝ) ^ 8) * (q : ℝ) ^ 11 := by
            rw [← pow_add]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  · -- Choice B: `(ε₀, δ) = (1 / 4, 1 / 3)`, `K = 1420` (reusing `pow_four_omega_cube_le_cert`)
    have habc := hBaker (1 / 4) (by norm_num) 1 b_q c_q zero_lt_one hb_pos hsum_q (Nat.coprime_one_left _)
    have hinv4 : (1 / 4 : ℝ) ^ (-(omega M_q : ℤ)) = (4 : ℝ) ^ omega M_q := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h54 : (1 : ℝ) + 1 / 4 = 5 / 4 := by norm_num
    change (c_q : ℝ) < C * (1 / 4 : ℝ) ^ (-(omega M_q : ℤ)) * (radical M_q : ℝ) ^ (1 + 1 / 4 : ℝ) at habc
    rw [hinv4, h54] at habc
    have h4M12 : 4 ^ (12 * omega M_q) ≤ (1420 * 4 ^ omega P.index) ^ 12 * q ^ 4 := by
      have hcert := Nat.pow_le_pow_left (pow_four_omega_cube_le_cert hqm1_pos) 4
      rw [← pow_mul, mul_pow, ← pow_mul, show 3 * omega (q - 1) * 4 = 12 * omega (q - 1) by ring] at hcert
      have hq1 : (q - 1) ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left (Nat.sub_le q 1) 4
      calc 4 ^ (12 * omega M_q) ≤ 4 ^ (12 * (omega P.index + omega (q - 1))) :=
            Nat.pow_le_pow_right (by decide : 0 < 4) (by omega)
        _ = 4 ^ (12 * omega P.index) * 4 ^ (12 * omega (q - 1)) := by rw [mul_add, pow_add]
        _ ≤ 4 ^ (12 * omega P.index) * (1420 ^ 12 * (q - 1) ^ 4) := Nat.mul_le_mul_left _ hcert
        _ ≤ 4 ^ (12 * omega P.index) * (1420 ^ 12 * q ^ 4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1)
        _ = (1420 * 4 ^ omega P.index) ^ 12 * q ^ 4 := by
            rw [mul_pow, ← pow_mul, mul_comm (omega P.index) 12]; ring
    have h4M12_r : ((4 : ℝ) ^ omega M_q) ^ 12 ≤ (1420 * (4 : ℝ) ^ omega P.index) ^ 12 * (q : ℝ) ^ 4 := by
      have hcast : ((4 ^ (12 * omega M_q) : ℕ) : ℝ) ≤
          (((1420 * 4 ^ omega P.index) ^ 12 * q ^ 4 : ℕ) : ℝ) := by exact_mod_cast h4M12
      rw [← pow_mul, mul_comm (omega M_q) 12]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hpow12 := pow_lt_pow_left₀ habc (by positivity) (by decide : 12 ≠ 0)
    have hrpow12 : ((radical M_q : ℝ) ^ (5 / 4 : ℝ)) ^ (12 : ℕ) ≤
        (q : ℝ) ^ 15 * (radical P.index : ℝ) ^ 15 := by
      rw [← Real.rpow_natCast ((radical M_q : ℝ) ^ (5 / 4 : ℝ)) 12,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h15 : (5 / 4 : ℝ) * ((12 : ℕ) : ℝ) = ((15 : ℕ) : ℝ) := by norm_num
      rw [h15, Real.rpow_natCast]
      calc (radical M_q : ℝ) ^ 15 ≤ ((q : ℝ) * (radical P.index : ℝ)) ^ 15 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 15
        _ = (q : ℝ) ^ 15 * (radical P.index : ℝ) ^ 15 := by rw [mul_pow]
    have hcomb : ((q : ℝ) ^ e_q) ^ 17 * (q : ℝ) ^ 19 <
        ((1420 * C * (4 : ℝ) ^ omega P.index) ^ 12 * (radical P.index : ℝ) ^ 15) * (q : ℝ) ^ 19 := by
      calc ((q : ℝ) ^ e_q) ^ 17 * (q : ℝ) ^ 19 = (q : ℝ) ^ (17 * e_q + 19) := by
            rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (q : ℝ) ^ (24 * e_q + 12) := pow_le_pow_right₀ hq_ge1_r (by omega)
        _ = (c_q : ℝ) ^ 12 := by dsimp only [c_q]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
        _ < (C * (4 : ℝ) ^ omega M_q * (radical M_q : ℝ) ^ (5 / 4 : ℝ)) ^ 12 := hpow12
        _ = C ^ 12 * ((4 : ℝ) ^ omega M_q) ^ 12 * ((radical M_q : ℝ) ^ (5 / 4 : ℝ)) ^ 12 := by
            rw [mul_pow, mul_pow]
        _ ≤ C ^ 12 * ((1420 * (4 : ℝ) ^ omega P.index) ^ 12 * (q : ℝ) ^ 4) *
              ((q : ℝ) ^ 15 * (radical P.index : ℝ) ^ 15) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h4M12_r (by positivity)) hrpow12 (by positivity) (by positivity)
        _ = ((1420 * C * (4 : ℝ) ^ omega P.index) ^ 12 * (radical P.index : ℝ) ^ 15) *
              ((q : ℝ) ^ 4 * (q : ℝ) ^ 15) := by rw [mul_pow, mul_pow, mul_pow]; ring
        _ = ((1420 * C * (4 : ℝ) ^ omega P.index) ^ 12 * (radical P.index : ℝ) ^ 15) * (q : ℝ) ^ 19 := by
            rw [← pow_add]
    exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem per_prime_V0_bound_v5n
    {C : ℝ} (hC_pos : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n q₀ q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_m : q ∈ P.m.primeFactors) (hq_ne : q ≠ q₀) :
    let e_q := P.m.factorization q
    ((q : ℝ) ^ e_q) ^ 8 <
      (85000 * C * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (radical P.index : ℝ) ^ 35 := by
  intro e_q
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
  have heq_pos : 1 ≤ e_q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
  obtain ⟨q₁, hq₁, hp_dvd₁, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_eq : q₀ = q₁ := huniq.1 q₀ hq₀ hp_dvd
  subst hq₀_eq
  have hσq_dvd_d : σ 1 (q ^ (2 * e_q)) ∣ P.index := huniq.2.2.2.1 q hq_m hq_ne
  have hσq_pos : 0 < σ 1 (q ^ (2 * e_q)) := sigma_prime_pow_pos_v5n hq_pr (2 * e_q)
  set b_q : ℕ := (q - 1) * σ 1 (q ^ (2 * e_q))
  set c_q : ℕ := q ^ (2 * e_q + 1)
  have hb_pos : 0 < b_q := Nat.mul_pos (by have := hq_pr.two_le; omega) hσq_pos
  have hsum_q : 1 + b_q = c_q := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
  set M_q : ℕ := 1 * b_q * c_q
  have hωM : omega M_q ≤ omega P.index + 1 + omega (q - 1) := by
    have hsub : M_q.primeFactors ⊆ insert q (P.index.primeFactors ∪ (q - 1).primeFactors) := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      dsimp only [M_q] at hrd; rw [one_mul] at hrd
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hrp, hrq1, by have := hq_pr.two_le; omega⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩))
      · rw [(Nat.prime_dvd_prime_iff_eq hrp hq_pr).mp (hrp.dvd_of_dvd_pow hrc)]
        exact Finset.mem_insert_self _ _
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le q (P.index.primeFactors ∪ (q - 1).primeFactors)
    have h3 := Finset.card_union_le P.index.primeFactors (q - 1).primeFactors
    unfold omega; omega
  have hradM : radical M_q ≤ q ^ 2 * radical P.index := by
    have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
    have hT_pos : 0 < q * (q - 1) * radical P.index :=
      Nat.mul_pos (Nat.mul_pos hq_pr.pos (by have := hq_pr.two_le; omega)) hrad_d_pos
    have hle1 : radical M_q ≤ q * (q - 1) * radical P.index := by
      refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      dsimp only [M_q] at hrd; rw [one_mul] at hrd
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) _
        · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id
            (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrc) (q - 1)) _
    calc radical M_q ≤ q * (q - 1) * radical P.index := hle1
      _ ≤ q * q * radical P.index := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (Nat.sub_le q 1))
      _ = q ^ 2 * radical P.index := by ring
  have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
  have h6qm1 : (6 : ℝ) ^ omega (q - 1) ≤ 85000 * (q : ℝ) ^ (2 / 5 : ℝ) := by
    have habs := baker_prime_prod_absorption (ε₀ := 1 / 6) (δ := 2 / 5)
      (by norm_num) (by norm_num) hqm1_pos.ne'
    have hinv : (1 / 6 : ℝ) ^ (-(omega (q - 1) : ℤ)) = (6 : ℝ) ^ omega (q - 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    rw [hinv] at habs
    have hrad_le_q : (radical (q - 1) : ℝ) ≤ (q : ℝ) := by
      have h1 : radical (q - 1) ≤ q :=
        le_trans (Nat.le_of_dvd hqm1_pos (radical_dvd_self hqm1_pos.ne').1) (Nat.sub_le q 1)
      exact_mod_cast h1
    exact le_trans habs (mul_le_mul baker_prime_prod_sixth_twofifths_cert
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_q (by norm_num)) (by positivity) (by norm_num))
  have h6M30 : ((6 : ℝ) ^ omega M_q) ^ 30 ≤
      (85000 * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (q : ℝ) ^ 12 := by
    have h6M : (6 : ℝ) ^ omega M_q ≤ (6 : ℝ) ^ (omega P.index + 1) * (85000 * (q : ℝ) ^ (2 / 5 : ℝ)) := by
      calc (6 : ℝ) ^ omega M_q ≤ (6 : ℝ) ^ (omega P.index + 1 + omega (q - 1)) :=
            pow_le_pow_right₀ (by norm_num) hωM
        _ = (6 : ℝ) ^ (omega P.index + 1) * (6 : ℝ) ^ omega (q - 1) := by rw [pow_add]
        _ ≤ (6 : ℝ) ^ (omega P.index + 1) * (85000 * (q : ℝ) ^ (2 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left h6qm1 (by positivity)
    have hq12 : ((q : ℝ) ^ (2 / 5 : ℝ)) ^ (30 : ℕ) = (q : ℝ) ^ 12 := by
      rw [← Real.rpow_natCast ((q : ℝ) ^ (2 / 5 : ℝ)) 30, ← Real.rpow_mul (Nat.cast_nonneg q)]
      have h12 : (2 / 5 : ℝ) * ((30 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
      rw [h12, Real.rpow_natCast]
    calc ((6 : ℝ) ^ omega M_q) ^ 30
        ≤ ((6 : ℝ) ^ (omega P.index + 1) * (85000 * (q : ℝ) ^ (2 / 5 : ℝ))) ^ 30 :=
          pow_le_pow_left₀ (by positivity) h6M 30
      _ = (85000 * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * ((q : ℝ) ^ (2 / 5 : ℝ)) ^ (30 : ℕ) := by
          rw [mul_pow, mul_pow, mul_pow]; ring
      _ = (85000 * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (q : ℝ) ^ 12 := by rw [hq12]
  have habc := hBaker (1 / 6) (by norm_num) 1 b_q c_q zero_lt_one hb_pos hsum_q (Nat.coprime_one_left _)
  have hinv6 : (1 / 6 : ℝ) ^ (-(omega M_q : ℤ)) = (6 : ℝ) ^ omega M_q := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
  have h76 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
  change (c_q : ℝ) < C * (1 / 6 : ℝ) ^ (-(omega M_q : ℤ)) * (radical M_q : ℝ) ^ (1 + 1 / 6 : ℝ) at habc
  rw [hinv6, h76] at habc
  have hpow30 := pow_lt_pow_left₀ habc (by positivity) (by decide : 30 ≠ 0)
  have hrad_r : (radical M_q : ℝ) ≤ (q : ℝ) ^ 2 * (radical P.index : ℝ) := by exact_mod_cast hradM
  have hrpow30 : ((radical M_q : ℝ) ^ (7 / 6 : ℝ)) ^ (30 : ℕ) ≤
      (q : ℝ) ^ 70 * (radical P.index : ℝ) ^ 35 := by
    rw [← Real.rpow_natCast ((radical M_q : ℝ) ^ (7 / 6 : ℝ)) 30,
      ← Real.rpow_mul (Nat.cast_nonneg _)]
    have h35 : (7 / 6 : ℝ) * ((30 : ℕ) : ℝ) = ((35 : ℕ) : ℝ) := by norm_num
    rw [h35, Real.rpow_natCast]
    calc (radical M_q : ℝ) ^ 35 ≤ ((q : ℝ) ^ 2 * (radical P.index : ℝ)) ^ 35 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 35
      _ = (q : ℝ) ^ 70 * (radical P.index : ℝ) ^ 35 := by rw [mul_pow, ← pow_mul]
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pr.one_le
  have hcomb : ((q : ℝ) ^ e_q) ^ 8 * (q : ℝ) ^ 82 <
      ((85000 * C * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (radical P.index : ℝ) ^ 35) * (q : ℝ) ^ 82 := by
    calc ((q : ℝ) ^ e_q) ^ 8 * (q : ℝ) ^ 82 = (q : ℝ) ^ (8 * e_q + 82) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (q : ℝ) ^ (60 * e_q + 30) := pow_le_pow_right₀ hq_ge1_r (by omega)
      _ = (c_q : ℝ) ^ 30 := by dsimp only [c_q]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
      _ < (C * (6 : ℝ) ^ omega M_q * (radical M_q : ℝ) ^ (7 / 6 : ℝ)) ^ 30 := hpow30
      _ = C ^ 30 * ((6 : ℝ) ^ omega M_q) ^ 30 * ((radical M_q : ℝ) ^ (7 / 6 : ℝ)) ^ 30 := by
          rw [mul_pow, mul_pow]
      _ ≤ C ^ 30 * ((85000 * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (q : ℝ) ^ 12) *
            ((q : ℝ) ^ 70 * (radical P.index : ℝ) ^ 35) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h6M30 (by positivity)) hrpow30 (by positivity) (by positivity)
      _ = ((85000 * C * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (radical P.index : ℝ) ^ 35) *
            ((q : ℝ) ^ 12 * (q : ℝ) ^ 70) := by rw [mul_pow, mul_pow, mul_pow]; ring
      _ = ((85000 * C * (6 : ℝ) ^ (omega P.index + 1)) ^ 30 * (radical P.index : ℝ) ^ 35) *
            (q : ℝ) ^ 82 := by rw [← pow_add]
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem rpow_lt_of_pow_lt_ten_pow_v5n {x : ℝ} {d e : ℕ} (hd : 0 < d)
    (h : x ^ d < (10 : ℝ) ^ e) : x < (10 : ℝ) ^ ((e : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hR : ((10 : ℝ) ^ ((e : ℝ) / (d : ℝ))) ^ d = (10 : ℝ) ^ e := by
    rw [← Real.rpow_natCast ((10 : ℝ) ^ _) d, ← Real.rpow_mul (by norm_num)]
    have hexp : ((e : ℝ) / (d : ℝ)) * (d : ℝ) = ((e : ℕ) : ℝ) := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_natCast]
  rw [← hR] at h
  exact lt_of_pow_lt_pow_left₀ d (by positivity) h

/-- **Block 3 (Theorem 3.2 — `V5S-2B`, ALL 10 Oracle-3 Verified Non-Vacuous Regimes)**:
`D₀ ⊔ V₀` split + all-`a` global bound `n < 4 * R₀ ^ 2 * m₀ ^ 8` (`n < 4 * m₀ ^ 6` for `a = 0`)
under Baker `C ≤ 6 / 5` and Ochem–Rao `10 ^ 2200 < n` kills ALL 10 non-vacuous regimes! -/
theorem direct_baker_D0_V0_split_all_a_impossible
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 6 / 5)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hp_lt : P.p < P.m) :
    let W := omega n
    let k_d := omega P.index
    let R₀ := radical P.index
    -- (i) ALL a ≥ 0 (ZERO a = 0 restriction! Uses n < 4 * R₀^2 * m₀^8):
    ((W ≤ 10 ∧ k_d = 2 ∧ R₀ ≤ 100) ∨
     (W ≤ 10 ∧ k_d = 3 ∧ R₀ ≤ 1000) ∨
     (W ≤ 13 ∧ k_d = 12 ∧ R₀ ≤ 10 ^ 16 ∧ P.m.primeFactors ⊆ P.index.primeFactors) ∨
    -- (ii) a = 0 (¬ q₀ ∣ P.s * P.v^2, uses n < 4 * m₀^6):
     ((∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧ ¬ (q₀ ∣ P.s * P.v ^ 2)) ∧
      ((W ≤ 10 ∧ k_d = 2 ∧ R₀ ≤ 10 ^ 5) ∨
       (W ≤ 10 ∧ k_d = 3 ∧ R₀ ≤ 10 ^ 6) ∨
       (W ≤ 10 ∧ k_d = 4 ∧ R₀ ≤ 10 ^ 7) ∨
       (W ≤ 11 ∧ k_d = 4 ∧ R₀ ≤ 10 ^ 5) ∨
       (W ≤ 12 ∧ k_d = 3 ∧ R₀ ≤ 500) ∨
       (W ≤ 13 ∧ k_d = 2 ∧ R₀ ≤ 85) ∨
       (W ≤ 15 ∧ k_d = 14 ∧ R₀ ≤ 10 ^ 20 ∧ P.m.primeFactors ⊆ P.index.primeFactors)))) →
    False := by
  have _ := hp_lt
  intro W k_d R₀ hcases
  obtain ⟨q₀, hq₀, hp_dvd, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  obtain ⟨hm₀_pos, _, _, hm₀_pf_eq, _, _, hm₀_fac_eq, _, _, _, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  obtain ⟨hq₀_mem_d, hn_all, hn_a0⟩ := alpha_one_global_n_bounds_v5n hodd hperf P hα1 hq₀ hp_dvd
  set m₀ : ℕ := nonGeneratorPart P q₀
  set D₀ : Finset ℕ := P.index.primeFactors.erase q₀
  set V₀ : Finset ℕ := m₀.primeFactors \ D₀
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hD₀_sub_m₀ : D₀ ⊆ m₀.primeFactors := by
    rw [hm₀_pf_eq]
    intro r hr
    rcases Finset.mem_erase.mp hr with ⟨hr_ne, hr_d⟩
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_d
    exact Finset.mem_erase.mpr ⟨hr_ne, Nat.mem_primeFactors.mpr
      ⟨hr_pr, hr_pr.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr_d) hd_dvd_m2), hm_pos.ne'⟩⟩
  have hD₀_card : D₀.card = k_d - 1 := by
    dsimp only [D₀, k_d, omega]; exact Finset.card_erase_of_mem hq₀_mem_d
  have hm₀_card_eq : m₀.primeFactors.card = W - 2 := by
    have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
    dsimp only [W, omega] at hω_eq ⊢
    rw [hm₀_pf_eq, Finset.card_erase_of_mem hq₀]
    omega
  have hV₀_card_le : V₀.card = W - 1 - k_d := by
    have h1 := Finset.card_sdiff_of_subset hD₀_sub_m₀
    have hk_pos : 1 ≤ k_d := by
      dsimp only [k_d, omega]
      exact Finset.card_pos.mpr ⟨q₀, hq₀_mem_d⟩
    have hD_le : D₀.card ≤ m₀.primeFactors.card := Finset.card_le_card hD₀_sub_m₀
    dsimp only [V₀]; omega
  have hV₀_empty_of_sub : P.m.primeFactors ⊆ P.index.primeFactors → V₀ = ∅ := by
    intro hsub
    rw [Finset.sdiff_eq_empty_iff_subset, hm₀_pf_eq]
    exact Finset.erase_subset_erase q₀ hsub
  have hm₀_split :
      (m₀ : ℝ) = (∏ q ∈ D₀, (q : ℝ) ^ P.m.factorization q) *
        (∏ q ∈ V₀, (q : ℝ) ^ P.m.factorization q) := by
    have hprod_m₀ : m₀ = ∏ q ∈ m₀.primeFactors, q ^ m₀.factorization q := by
      rw [← Nat.support_factorization m₀]
      exact (Nat.prod_factorization_pow_eq_self hm₀_pos.ne').symm
    have hunion : D₀ ∪ V₀ = m₀.primeFactors := Finset.union_sdiff_of_subset hD₀_sub_m₀
    have hdisj : Disjoint D₀ V₀ := Finset.disjoint_sdiff
    have hcongr : ∏ q ∈ m₀.primeFactors, (q : ℝ) ^ m₀.factorization q =
        ∏ q ∈ m₀.primeFactors, (q : ℝ) ^ P.m.factorization q :=
      Finset.prod_congr rfl fun q hq ↦ by rw [hm₀_fac_eq q hq]
    conv_lhs => rw [hprod_m₀]
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_pow]
    rw [hcongr, ← hunion, Finset.prod_union hdisj]
  have hm₀_rpow_bound :
      ∀ (dExp dDen vExp : ℕ) (nD nV : ℕ), 0 < dDen →
        D₀.card ≤ nD → V₀.card ≤ nV →
        (∀ q ∈ D₀, ((q : ℝ) ^ P.m.factorization q) ^ dDen < (10 : ℝ) ^ dExp) →
        (nV = 0 ∨ ∀ q ∈ V₀, ((q : ℝ) ^ P.m.factorization q) ^ 8 < (10 : ℝ) ^ vExp) →
        (m₀ : ℝ) ≤ (10 : ℝ) ^ ((nD : ℝ) * (dExp : ℝ) / (dDen : ℝ) + (nV : ℝ) * (vExp : ℝ) / 8) := by
    intro dExp dDen vExp nD nV hdDen hD_le hV_le hD_bd hV_bd
    have hD_prod : ∏ q ∈ D₀, (q : ℝ) ^ P.m.factorization q ≤
        (10 : ℝ) ^ ((nD : ℝ) * (dExp : ℝ) / (dDen : ℝ)) := by
      have h1 : ∏ q ∈ D₀, (q : ℝ) ^ P.m.factorization q ≤
          ∏ _q ∈ D₀, (10 : ℝ) ^ ((dExp : ℝ) / (dDen : ℝ)) :=
        Finset.prod_le_prod₀ (fun q _ ↦ by positivity) fun q hq ↦
          (rpow_lt_of_pow_lt_ten_pow_v5n hdDen (hD_bd q hq)).le
      rw [Finset.prod_const, ← Real.rpow_natCast ((10 : ℝ) ^ _) D₀.card,
        ← Real.rpow_mul (by norm_num)] at h1
      refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have hcard_r : (D₀.card : ℝ) ≤ (nD : ℝ) := by exact_mod_cast hD_le
      have hfrac_nn : 0 ≤ (dExp : ℝ) / (dDen : ℝ) := by positivity
      calc (dExp : ℝ) / (dDen : ℝ) * (D₀.card : ℝ)
          ≤ (dExp : ℝ) / (dDen : ℝ) * (nD : ℝ) := mul_le_mul_of_nonneg_left hcard_r hfrac_nn
        _ = (nD : ℝ) * (dExp : ℝ) / (dDen : ℝ) := by ring
    have hV_prod : ∏ q ∈ V₀, (q : ℝ) ^ P.m.factorization q ≤
        (10 : ℝ) ^ ((nV : ℝ) * (vExp : ℝ) / 8) := by
      rcases hV_bd with rfl | hV_all
      · have hV0 : V₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV_le)
        rw [hV0, Finset.prod_empty]; norm_num
      · have h1 : ∏ q ∈ V₀, (q : ℝ) ^ P.m.factorization q ≤
            ∏ _q ∈ V₀, (10 : ℝ) ^ ((vExp : ℝ) / 8) :=
          Finset.prod_le_prod₀ (fun q _ ↦ by positivity) fun q hq ↦
            (rpow_lt_of_pow_lt_ten_pow_v5n (by decide) (hV_all q hq)).le
        rw [Finset.prod_const, ← Real.rpow_natCast ((10 : ℝ) ^ _) V₀.card,
          ← Real.rpow_mul (by norm_num)] at h1
        refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
        have hcard_r : (V₀.card : ℝ) ≤ (nV : ℝ) := by exact_mod_cast hV_le
        have hfrac_nn : 0 ≤ (vExp : ℝ) / 8 := by positivity
        calc (vExp : ℝ) / 8 * (V₀.card : ℝ) ≤ (vExp : ℝ) / 8 * (nV : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_r hfrac_nn
          _ = (nV : ℝ) * (vExp : ℝ) / 8 := by ring
    rw [hm₀_split]
    calc (∏ q ∈ D₀, (q : ℝ) ^ P.m.factorization q) * (∏ q ∈ V₀, (q : ℝ) ^ P.m.factorization q)
        ≤ (10 : ℝ) ^ ((nD : ℝ) * (dExp : ℝ) / (dDen : ℝ)) *
            (10 : ℝ) ^ ((nV : ℝ) * (vExp : ℝ) / 8) :=
          mul_le_mul hD_prod hV_prod (by positivity) (by positivity)
      _ = (10 : ℝ) ^ ((nD : ℝ) * (dExp : ℝ) / (dDen : ℝ) + (nV : ℝ) * (vExp : ℝ) / 8) := by
          rw [← Real.rpow_add (by norm_num)]
  have hn_gt_r : (10 : ℝ) ^ (2200 : ℝ) < (n : ℝ) := by
    have h1 : (10 : ℝ) ^ (2200 : ℕ) < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hORu n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    rwa [← Real.rpow_natCast] at h1
  have hcontra_all : ∀ (rExp : ℕ) (eM : ℝ), R₀ ≤ 10 ^ rExp → (m₀ : ℝ) ≤ (10 : ℝ) ^ eM →
      1 + 2 * (rExp : ℝ) + 8 * eM ≤ 2200 → False := by
    intro rExp eM hR_le hm_le hexp
    have hn_r : (n : ℝ) < 4 * (R₀ : ℝ) ^ 2 * (m₀ : ℝ) ^ 8 := by
      have hcast : (n : ℝ) < ((4 * R₀ ^ 2 * m₀ ^ 8 : ℕ) : ℝ) := by exact_mod_cast hn_all
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hR_r : (R₀ : ℝ) ≤ (10 : ℝ) ^ (rExp : ℝ) := by
      have hcast : (R₀ : ℝ) ≤ ((10 ^ rExp : ℕ) : ℝ) := by exact_mod_cast hR_le
      simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using hcast
    have hn_lt : (n : ℝ) < (10 : ℝ) ^ (2200 : ℝ) := by
      calc (n : ℝ) < 4 * (R₀ : ℝ) ^ 2 * (m₀ : ℝ) ^ 8 := hn_r
        _ ≤ (10 : ℝ) ^ (1 : ℝ) * ((10 : ℝ) ^ (rExp : ℝ)) ^ (2 : ℕ) * ((10 : ℝ) ^ eM) ^ (8 : ℕ) := by
            have h4 : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
            exact mul_le_mul
              (mul_le_mul h4 (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_r 2) (by positivity) (by positivity))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 8) (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (1 + 2 * (rExp : ℝ) + 8 * eM) := by
            rw [← Real.rpow_natCast ((10 : ℝ) ^ (rExp : ℝ)) 2, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((10 : ℝ) ^ eM) 8, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (10 : ℝ) ^ (2200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact lt_asymm hn_lt hn_gt_r
  have hcontra_a0 : ∀ (eM : ℝ), ¬ (q₀ ∣ P.s * P.v ^ 2) → (m₀ : ℝ) ≤ (10 : ℝ) ^ eM →
      1 + 6 * eM ≤ 2200 → False := by
    intro eM ha0 hm_le hexp
    have hn_r : (n : ℝ) < 4 * (m₀ : ℝ) ^ 6 := by
      have hcast : (n : ℝ) < ((4 * m₀ ^ 6 : ℕ) : ℝ) := by exact_mod_cast hn_a0 ha0
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hn_lt : (n : ℝ) < (10 : ℝ) ^ (2200 : ℝ) := by
      calc (n : ℝ) < 4 * (m₀ : ℝ) ^ 6 := hn_r
        _ ≤ (10 : ℝ) ^ (1 : ℝ) * ((10 : ℝ) ^ eM) ^ (6 : ℕ) := by
            have h4 : (4 : ℝ) ≤ (10 : ℝ) ^ (1 : ℝ) := by norm_num
            exact mul_le_mul h4 (pow_le_pow_left₀ (Nat.cast_nonneg _) hm_le 6)
              (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (1 + 6 * eM) := by
            rw [← Real.rpow_natCast ((10 : ℝ) ^ eM) 6, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num)]
            congr 1; push_cast; ring
        _ ≤ (10 : ℝ) ^ (2200 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    exact lt_asymm hn_lt hn_gt_r
  -- Reusable D₀ (A/B) and V₀ numeric bridges:
  have hDA_bridge : ∀ (kd_v R_ub dExp : ℕ), k_d = kd_v → R₀ ≤ R_ub →
      ((36 : ℝ) / 5 * (3 : ℝ) ^ kd_v) ^ 6 * (R_ub : ℝ) ^ 8 ≤ (10 : ℝ) ^ dExp →
      ∀ q ∈ D₀, ((q : ℝ) ^ P.m.factorization q) ^ 7 < (10 : ℝ) ^ dExp := by
    intro kd_v R_ub dExp hkd hR hnum q hq
    have h1 := (per_prime_D0_bounds_v5n hC_pos hBaker hodd hperf P hα1 hq₀ hp_dvd hq).1
    have hC6 : 6 * C * (3 : ℝ) ^ omega P.index ≤ (36 : ℝ) / 5 * (3 : ℝ) ^ kd_v := by
      rw [show omega P.index = kd_v from hkd]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) kd_v]
    have hRr : (radical P.index : ℝ) ≤ (R_ub : ℝ) := by exact_mod_cast hR
    exact lt_of_lt_of_le h1 (le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hC6 6)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hRr 8) (by positivity) (by positivity)) hnum)
  have hDB_bridge : ∀ (kd_v R_ub dExp : ℕ), k_d = kd_v → R₀ ≤ R_ub →
      (1704 * (4 : ℝ) ^ kd_v) ^ 12 * (R_ub : ℝ) ^ 15 ≤ (10 : ℝ) ^ dExp →
      ∀ q ∈ D₀, ((q : ℝ) ^ P.m.factorization q) ^ 17 < (10 : ℝ) ^ dExp := by
    intro kd_v R_ub dExp hkd hR hnum q hq
    have h1 := (per_prime_D0_bounds_v5n hC_pos hBaker hodd hperf P hα1 hq₀ hp_dvd hq).2
    have hC4 : 1420 * C * (4 : ℝ) ^ omega P.index ≤ 1704 * (4 : ℝ) ^ kd_v := by
      rw [show omega P.index = kd_v from hkd]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) kd_v]
    have hRr : (radical P.index : ℝ) ≤ (R_ub : ℝ) := by exact_mod_cast hR
    exact lt_of_lt_of_le h1 (le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hC4 12)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hRr 15) (by positivity) (by positivity)) hnum)
  have hV_bridge : ∀ (kd_v R_ub vExp : ℕ), k_d = kd_v → R₀ ≤ R_ub →
      (102000 * (6 : ℝ) ^ (kd_v + 1)) ^ 30 * (R_ub : ℝ) ^ 35 ≤ (10 : ℝ) ^ vExp →
      ∀ q ∈ V₀, ((q : ℝ) ^ P.m.factorization q) ^ 8 < (10 : ℝ) ^ vExp := by
    intro kd_v R_ub vExp hkd hR hnum q hq
    have hq_er : q ∈ P.m.primeFactors.erase q₀ := hm₀_pf_eq ▸ (Finset.mem_sdiff.mp hq).1
    have h1 := per_prime_V0_bound_v5n hC_pos hBaker hodd hperf P hα1 hq₀ hp_dvd
      (Finset.mem_of_mem_erase hq_er) (Finset.mem_erase.mp hq_er).1
    have hC6 : 85000 * C * (6 : ℝ) ^ (omega P.index + 1) ≤ 102000 * (6 : ℝ) ^ (kd_v + 1) := by
      rw [show omega P.index = kd_v from hkd]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 6) (kd_v + 1)]
    have hRr : (radical P.index : ℝ) ≤ (R_ub : ℝ) := by exact_mod_cast hR
    exact lt_of_lt_of_le h1 (le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hC6 30)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hRr 35) (by positivity) (by positivity)) hnum)
  -- Helper for splitting `(102000 * 6 ^ k) ^ 30 * (b * 10 ^ r) ^ 35 ≤ 10 ^ e`:
  have hV_split : ∀ (k b r rem e : ℕ),
      (102 * (6 : ℝ) ^ k) ^ 30 * (b : ℝ) ^ 35 ≤ (10 : ℝ) ^ rem →
      rem + 90 + 35 * r = e →
      (102000 * (6 : ℝ) ^ k) ^ 30 * (((b * 10 ^ r : ℕ) : ℝ)) ^ 35 ≤ (10 : ℝ) ^ e := by
    intro k b r rem e hnum heq
    have hL : (102000 * (6 : ℝ) ^ k) ^ 30 * (((b * 10 ^ r : ℕ) : ℝ)) ^ 35 =
        ((102 * (6 : ℝ) ^ k) ^ 30 * (b : ℝ) ^ 35) * (10 : ℝ) ^ (90 + 35 * r) := by
      push_cast
      rw [show (102000 : ℝ) * (6 : ℝ) ^ k = (102 * (6 : ℝ) ^ k) * (10 : ℝ) ^ 3 by ring,
        mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]
      ring
    rw [hL, ← heq, pow_add, pow_add, pow_add]
    calc ((102 * (6 : ℝ) ^ k) ^ 30 * (b : ℝ) ^ 35) * ((10 : ℝ) ^ 90 * (10 : ℝ) ^ (35 * r))
        ≤ (10 : ℝ) ^ rem * ((10 : ℝ) ^ 90 * (10 : ℝ) ^ (35 * r)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (10 : ℝ) ^ rem * (10 : ℝ) ^ 90 * (10 : ℝ) ^ (35 * r) := by ring
  have hDB_split : ∀ (kd r rem e : ℕ),
      (1704 * (4 : ℝ) ^ kd) ^ 12 ≤ (10 : ℝ) ^ rem → rem + 15 * r = e →
      (1704 * (4 : ℝ) ^ kd) ^ 12 * (((10 ^ r : ℕ) : ℝ)) ^ 15 ≤ (10 : ℝ) ^ e := by
    intro kd r rem e hnum heq
    push_cast
    rw [← pow_mul, ← heq, pow_add, mul_comm r 15]
    exact mul_le_mul_of_nonneg_right hnum (by positivity)
  -- Dispatch ALL 10 Oracle-3 verified non-vacuous cases:
  rcases hcases with ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR, hsub⟩ | ⟨⟨q₁, hq₁, hp₁, ha0₁⟩, hsub_a0⟩
  · -- Case 1: ALL a, W ≤ 10, k_d = 2, R₀ ≤ 100
    have hm := hm₀_rpow_bound 27 7 291 1 7 (by decide) (by omega) (by omega)
      (hDA_bridge 2 100 27 hkd hR (by norm_num))
      (Or.inr (hV_bridge 2 (1 * 10 ^ 2) 291 hkd (by simpa using hR)
        (hV_split 3 1 2 131 291 (by norm_num) (by decide))))
    exact hcontra_all 2 _ hR hm (by norm_num)
  · -- Case 2: ALL a, W ≤ 10, k_d = 3, R₀ ≤ 1000
    have hm := hm₀_rpow_bound 38 7 349 2 6 (by decide) (by omega) (by omega)
      (hDA_bridge 3 1000 38 hkd hR (by norm_num))
      (Or.inr (hV_bridge 3 (1 * 10 ^ 3) 349 hkd (by simpa using hR)
        (hV_split 4 1 3 154 349 (by norm_num) (by decide))))
    exact hcontra_all 3 _ hR hm (by norm_num)
  · -- Case 3: ALL a, V₀ = ∅, W ≤ 13, k_d = 12, R₀ ≤ 10 ^ 16
    have hV0_card : V₀.card ≤ 0 := by rw [hV₀_empty_of_sub hsub, Finset.card_empty]
    have hm := hm₀_rpow_bound 366 17 0 11 0 (by decide) (by omega) hV0_card
      (hDB_bridge 12 (10 ^ 16) 366 hkd hR (hDB_split 12 16 126 366 (by norm_num) (by decide)))
      (Or.inl rfl)
    exact hcontra_all 16 _ hR hm (by norm_num)
  · -- Cases 4–10: `a = 0` (`¬ q₀ ∣ P.s * P.v ^ 2`)
    have hq_eq : q₁ = q₀ := huniq.1 q₁ hq₁ hp₁
    have ha0 : ¬ (q₀ ∣ P.s * P.v ^ 2) := hq_eq ▸ ha0₁
    rcases hsub_a0 with ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR⟩ |
        ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR⟩ | ⟨hW, hkd, hR, hsub⟩
    · -- Case 4: a = 0, W ≤ 10, k_d = 2, R₀ ≤ 10 ^ 5
      have hm := hm₀_rpow_bound 51 7 396 1 7 (by decide) (by omega) (by omega)
        (hDA_bridge 2 (10 ^ 5) 51 hkd hR (by norm_num))
        (Or.inr (hV_bridge 2 (1 * 10 ^ 5) 396 hkd (by simpa using hR)
          (hV_split 3 1 5 131 396 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 5: a = 0, W ≤ 10, k_d = 3, R₀ ≤ 10 ^ 6
      have hm := hm₀_rpow_bound 62 7 454 2 6 (by decide) (by omega) (by omega)
        (hDA_bridge 3 (10 ^ 6) 62 hkd hR (by norm_num))
        (Or.inr (hV_bridge 3 (1 * 10 ^ 6) 454 hkd (by simpa using hR)
          (hV_split 4 1 6 154 454 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 6: a = 0, W ≤ 10, k_d = 4, R₀ ≤ 10 ^ 7
      have hm := hm₀_rpow_bound 173 17 512 3 5 (by decide) (by omega) (by omega)
        (hDB_bridge 4 (10 ^ 7) 173 hkd hR (hDB_split 4 7 68 173 (by norm_num) (by decide)))
        (Or.inr (hV_bridge 4 (1 * 10 ^ 7) 512 hkd (by simpa using hR)
          (hV_split 5 1 7 177 512 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 7: a = 0, W ≤ 11, k_d = 4, R₀ ≤ 10 ^ 5
      have hm := hm₀_rpow_bound 57 7 442 3 6 (by decide) (by omega) (by omega)
        (hDA_bridge 4 (10 ^ 5) 57 hkd hR (by norm_num))
        (Or.inr (hV_bridge 4 (1 * 10 ^ 5) 442 hkd (by simpa using hR)
          (hV_split 5 1 5 177 442 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 8: a = 0, W ≤ 12, k_d = 3, R₀ ≤ 500
      have hm := hm₀_rpow_bound 36 7 339 2 8 (by decide) (by omega) (by omega)
        (hDA_bridge 3 500 36 hkd hR (by norm_num))
        (Or.inr (hV_bridge 3 (5 * 10 ^ 2) 339 hkd (by simpa using hR)
          (hV_split 4 5 2 179 339 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 9: a = 0, W ≤ 13, k_d = 2, R₀ ≤ 85
      have hm := hm₀_rpow_bound 27 7 288 1 10 (by decide) (by omega) (by omega)
        (hDA_bridge 2 85 27 hkd hR (by norm_num))
        (Or.inr (hV_bridge 2 (85 * 10 ^ 0) 288 hkd (by simpa using hR)
          (hV_split 3 85 0 198 288 (by norm_num) (by decide))))
      exact hcontra_a0 _ ha0 hm (by norm_num)
    · -- Case 10: a = 0, V₀ = ∅, W ≤ 15, k_d = 14, R₀ ≤ 10 ^ 20
      have hV0_card : V₀.card ≤ 0 := by rw [hV₀_empty_of_sub hsub, Finset.card_empty]
      have hm := hm₀_rpow_bound 440 17 0 13 0 (by decide) (by omega) hV0_card
        (hDB_bridge 14 (10 ^ 20) 440 hkd hR (hDB_split 14 20 140 440 (by norm_num) (by decide)))
        (Or.inl rfl)
      exact hcontra_a0 _ ha0 hm (by norm_num)

/-! ### Block 4 — Full Lock B Nuclear Expansion (`V5S-3A` Repaired, `V5S-3B`, `V5S-3C`) -/

private theorem lock_b_five_twelfths_baker_pow24_v5n
    {C : ℝ} (hC_pos : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α) :
    (P.p : ℝ) ^ (7 * P.α - 44) <
      ((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hs_pos_r : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
  have hv_pos_r : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
  set b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
  set c : ℕ := P.p ^ (P.α + 1)
  have hb_pos : 0 < b := Nat.mul_pos (by omega)
    (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have hsum : 1 + b = c := by
    dsimp only [b, c]; rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  have hrad_le : radical (1 * b * c) ≤ ((P.p - 1) / 2) * P.s * P.v * P.p := by
    have hT_pos : 0 < ((P.p - 1) / 2) * P.s * P.v * P.p :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hhalf_pos P.hs_pos) P.hv_pos) P.hp_prime.pos
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with hrb | hrc
    · rcases hrp.dvd_mul.mp hrb with hrpm1 | hr2sv2
      · have hpm1_eq : P.p - 1 = 2 * ((P.p - 1) / 2) := by have := P.hp4; omega
        rw [hpm1_eq] at hrpm1
        rcases hrp.dvd_mul.mp hrpm1 with hr2 | hrhalf
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_trans hr2 h2_dvd_half) P.s) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrhalf P.s) P.v) P.p
      · rcases hrp.dvd_mul.mp hr2sv2 with hr2s | hrv2
        · rcases hrp.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_trans hr2 h2_dvd_half) P.s) P.v) P.p
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v) P.p
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _) P.p
    · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrc) _
  have h8sv2_lt : 8 * P.s * P.v ^ 2 < 5 * P.p ^ P.α := by
    have hpred := pred_mul_sigma_one_prime_pow_lt P.hp_prime P.α
    rw [P.hsigma_p] at hpred
    have h4p_le : 4 * P.p ≤ 5 * (P.p - 1) := by omega
    have hmul : (P.p - 1) * (8 * P.s * P.v ^ 2) < (P.p - 1) * (5 * P.p ^ P.α) := by
      calc (P.p - 1) * (8 * P.s * P.v ^ 2) = 4 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by ring
        _ < 4 * (P.p * P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (4 * P.p) * P.p ^ P.α := by ring
        _ ≤ (5 * (P.p - 1)) * P.p ^ P.α := Nat.mul_le_mul_right _ h4p_le
        _ = (P.p - 1) * (5 * P.p ^ P.α) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hR_pos : (0 : ℝ) < (radical (1 * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self (mul_ne_zero (mul_ne_zero one_ne_zero hb_pos.ne') (by omega))).2
  have hR_sq_lt : (radical (1 * b * c) : ℝ) ^ 2 < (5 / 32 : ℝ) * (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4) := by
    have hR_lt : (radical (1 * b * c) : ℝ) < (P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2 := by
      have h1 : (radical (1 * b * c) : ℝ) ≤ (((P.p - 1) / 2 : ℕ) : ℝ) * (P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ) := by
        have hcast : ((radical (1 * b * c) : ℕ) : ℝ) ≤ ((((P.p - 1) / 2) * P.s * P.v * P.p : ℕ) : ℝ) := by
          exact_mod_cast hrad_le
        simpa only [Nat.cast_mul] using hcast
      have hhalf_lt : (((P.p - 1) / 2 : ℕ) : ℝ) < (P.p : ℝ) / 2 := by
        have hnat : 2 * ((P.p - 1) / 2) < P.p := by omega
        have hc : ((2 * ((P.p - 1) / 2) : ℕ) : ℝ) < (P.p : ℝ) := by exact_mod_cast hnat
        push_cast at hc; linarith
      calc (radical (1 * b * c) : ℝ)
          ≤ (((P.p - 1) / 2 : ℕ) : ℝ) * (P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ) := h1
        _ < ((P.p : ℝ) / 2) * (P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ) := by
            have hpos : (0 : ℝ) < (P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ) := by positivity
            have h2 := mul_lt_mul_of_pos_right hhalf_lt hpos
            linarith
        _ = (P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2 := by ring
    have hv2_lt : (P.v : ℝ) ^ 2 < (5 / (8 * (P.s : ℝ))) * (P.p : ℝ) ^ P.α := by
      have h8r : 8 * (P.s : ℝ) * (P.v : ℝ) ^ 2 < 5 * (P.p : ℝ) ^ P.α := by exact_mod_cast h8sv2_lt
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
      linarith
    calc (radical (1 * b * c) : ℝ) ^ 2
        < ((P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2) ^ 2 :=
          pow_lt_pow_left₀ hR_lt hR_pos.le (by decide)
      _ = (P.p : ℝ) ^ 4 * (P.s : ℝ) ^ 2 / 4 * (P.v : ℝ) ^ 2 := by ring
      _ < (P.p : ℝ) ^ 4 * (P.s : ℝ) ^ 2 / 4 * ((5 / (8 * (P.s : ℝ))) * (P.p : ℝ) ^ P.α) :=
          mul_lt_mul_of_pos_left hv2_lt (by positivity)
      _ = (5 / 32 : ℝ) * (P.s : ℝ) * ((P.p : ℝ) ^ P.α * (P.p : ℝ) ^ 4) := by
          field_simp [hs_pos_r.ne']; ring
      _ = (5 / 32 : ℝ) * (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4) := by rw [← pow_add]
  have habc := baker_effective_of_cert_v5n hC_pos (by norm_num : (0 : ℝ) < 1 / 6)
    (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_sixth_quarter_cert hBaker
    zero_lt_one hb_pos hsum (Nat.coprime_one_left _)
  have h1712 : (1 : ℝ) + (1 / 6 + 1 / 4) = 17 / 12 := by norm_num
  rw [h1712] at habc
  have hpow24 := pow_lt_pow_left₀ habc (by positivity) (by decide : 24 ≠ 0)
  have hR_24 : ((radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ)) ^ (24 : ℕ) =
      ((radical (1 * b * c) : ℝ) ^ 2) ^ 17 := by
    rw [← Real.rpow_natCast ((radical (1 * b * c) : ℝ) ^ (17 / 12 : ℝ)) 24,
      ← Real.rpow_mul hR_pos.le]
    have h34 : (17 / 12 : ℝ) * ((24 : ℕ) : ℝ) = ((34 : ℕ) : ℝ) := by norm_num
    rw [h34, Real.rpow_natCast, ← pow_mul]
  rw [mul_pow, hR_24] at hpow24
  have hcomb : (P.p : ℝ) ^ (7 * P.α - 44) * (P.p : ℝ) ^ (17 * P.α + 68) <
      (((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17) *
        (P.p : ℝ) ^ (17 * P.α + 68) := by
    have hL : (P.p : ℝ) ^ (7 * P.α - 44) * (P.p : ℝ) ^ (17 * P.α + 68) = (c : ℝ) ^ 24 := by
      dsimp only [c]; rw [Nat.cast_pow, ← pow_mul, ← pow_add]; congr 1; omega
    rw [hL]
    calc (c : ℝ) ^ 24 < (31 * (10 : ℝ) ^ 26 * C) ^ 24 * ((radical (1 * b * c) : ℝ) ^ 2) ^ 17 := hpow24
      _ < (31 * (10 : ℝ) ^ 26 * C) ^ 24 * ((5 / 32 : ℝ) * (P.s : ℝ) * (P.p : ℝ) ^ (P.α + 4)) ^ 17 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR_sq_lt (by positivity) (by decide)) (by positivity)
      _ = (((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17) *
            (P.p : ℝ) ^ (17 * P.α + 68) := by
          rw [mul_pow (31 * (10 : ℝ) ^ 26) C 24,
            mul_pow ((5 / 32 : ℝ) * (P.s : ℝ)) ((P.p : ℝ) ^ (P.α + 4)) 17,
            mul_pow (5 / 32 : ℝ) (P.s : ℝ) 17, ← pow_mul,
            show (P.α + 4) * 17 = 17 * P.α + 68 by ring]
          set X : ℝ := (31 * (10 : ℝ) ^ 26) ^ 24
          ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-- **Block 4 (Theorem 4.1 — `V5S-3A`, ALL 10 Oracle-3 Repaired Thresholds)**:
Uses the certified 210-prime `ε = 5 / 12` bound `BPF(1/6, 1/4) ≤ 31 * 10 ^ 26` to kill Lock B
across `α = 9, 13, 17` under `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem lock_b_alpha_ge_nine_baker_nuclear_impossible
    {C : ℝ} (hC_pos : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    -- Brand-new α = 9 (at BPF(1/6,1/4) ≤ 31*10^26 + existing BPF(1/4,1/4) = 20381853):
    ((P.α = 9 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 51) ∨
                 (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 37) ∨
                 (C ≤ 10 ^ 7 ∧ P.s ^ 2 ≤ P.p))) ∨
    -- Upgraded α = 13:
     (P.α = 13 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 116) ∨
                  (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 102) ∨
                  (C ≤ 10 ^ 2 ∧ P.s ≤ P.p ^ 2) ∨
                  (C ≤ 10 ^ 42 ∧ P.s ≤ P.p))) ∨
    -- Upgraded α = 17:
     (P.α = 17 ∧ ((C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 150) ∨
                  (C ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 136) ∨
                  (C ≤ 10 ^ 15 ∧ P.s ≤ P.p ^ 3)))) →
    False := by
  intro hcases
  have hp_3a_gt : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ (3 * P.α) := by
    have hn_gt : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have hn_lt : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : ((10 ^ 2200 : ℕ) : ℝ) < ((P.p ^ (3 * P.α) : ℕ) : ℝ) := by
      exact_mod_cast lt_trans hn_gt hn_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hbase_unit : (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 647 := by
    have h1 : (31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 23 := by norm_num
    have hrew : (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17 =
        ((31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17) * (10 : ℝ) ^ 624 := by
      rw [mul_pow, ← pow_mul, show 26 * 24 = 624 by decide,
        mul_assoc, mul_comm ((10 : ℝ) ^ 624), ← mul_assoc]
    calc (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17
        = ((31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17) * (10 : ℝ) ^ 624 := hrew
      _ ≤ (10 : ℝ) ^ 23 * (10 : ℝ) ^ 624 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (10 : ℝ) ^ 647 := by rw [← pow_add]
  have hbase_65 : (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 648 := by
    have h1 : (31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 24 := by norm_num
    have hrew : (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24 =
        ((31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24) * (10 : ℝ) ^ 624 := by
      rw [mul_pow, ← pow_mul, show 26 * 24 = 624 by decide]
      rw [mul_assoc ((31 : ℝ) ^ 24), mul_comm ((10 : ℝ) ^ 624), ← mul_assoc ((31 : ℝ) ^ 24),
        mul_assoc _ ((10 : ℝ) ^ 624), mul_comm ((10 : ℝ) ^ 624), ← mul_assoc]
    calc (31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24
        = ((31 : ℝ) ^ 24 * (5 / 32 : ℝ) ^ 17 * (6 / 5 : ℝ) ^ 24) * (10 : ℝ) ^ 624 := hrew
      _ ≤ (10 : ℝ) ^ 24 * (10 : ℝ) ^ 624 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (10 : ℝ) ^ 648 := by rw [← pow_add]
  have hkill_p : ∀ {Ep R : ℕ}, 0 < Ep → (P.p : ℝ) ^ Ep < (10 : ℝ) ^ R →
      3 * P.α * R ≤ 2200 * Ep → False := by
    intro Ep R hEp hp_lt harith
    have hL : (10 : ℝ) ^ (2200 * Ep) < (P.p : ℝ) ^ (3 * P.α * Ep) := by
      have h := pow_lt_pow_left₀ hp_3a_gt (by positivity) hEp.ne'
      rwa [← pow_mul, ← pow_mul] at h
    have hR : (P.p : ℝ) ^ (3 * P.α * Ep) < (10 : ℝ) ^ (3 * P.α * R) := by
      have hα_pos : 0 < 3 * P.α := by have := P.hα4; omega
      have h := pow_lt_pow_left₀ hp_lt (by positivity) hα_pos.ne'
      rw [← pow_mul, ← pow_mul, mul_comm Ep (3 * P.α), mul_comm R (3 * P.α)] at h
      exact h
    have hle : (10 : ℝ) ^ (3 * P.α * R) ≤ (10 : ℝ) ^ (2200 * Ep) :=
      pow_le_pow_right₀ (by norm_num) harith
    exact not_lt_of_ge hle (lt_trans hL hR)
  have hkill_bdd65 : ∀ (a0 kS : ℕ), P.α = a0 → 9 ≤ a0 → C ≤ 6 / 5 → P.s ≤ 10 ^ kS →
      3 * a0 * (648 + 17 * kS) ≤ 2200 * (7 * a0 - 44) → False := by
    intro a0 kS ha0 h9 hC65 hs hnum
    have hbd := lock_b_five_twelfths_baker_pow24_v5n hC_pos hBaker P (by omega)
    have hC24 : C ^ 24 ≤ (6 / 5 : ℝ) ^ 24 := pow_le_pow_left₀ hC_pos.le hC65 24
    have hs17 : (P.s : ℝ) ^ 17 ≤ (10 : ℝ) ^ (17 * kS) := by
      have hsr : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hs
      calc (P.s : ℝ) ^ 17 ≤ ((10 : ℝ) ^ kS) ^ 17 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsr 17
        _ = (10 : ℝ) ^ (17 * kS) := by rw [← pow_mul, mul_comm]
    have hp_lt : (P.p : ℝ) ^ (7 * P.α - 44) < (10 : ℝ) ^ (648 + 17 * kS) := by
      calc (P.p : ℝ) ^ (7 * P.α - 44)
          < ((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17 := hbd
        _ ≤ (((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * (6 / 5 : ℝ) ^ 24) * (10 : ℝ) ^ (17 * kS) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hC24 (by positivity)) hs17 (by positivity) (by positivity)
        _ ≤ (10 : ℝ) ^ 648 * (10 : ℝ) ^ (17 * kS) := mul_le_mul_of_nonneg_right hbase_65 (by positivity)
        _ = (10 : ℝ) ^ (648 + 17 * kS) := by rw [← pow_add]
    exact hkill_p (by omega) hp_lt (by rw [ha0]; exact hnum)
  have hkill_bdd : ∀ (a0 kC kS : ℕ), P.α = a0 → 9 ≤ a0 → C ≤ (10 : ℝ) ^ kC → P.s ≤ 10 ^ kS →
      3 * a0 * (647 + 24 * kC + 17 * kS) ≤ 2200 * (7 * a0 - 44) → False := by
    intro a0 kC kS ha0 h9 hCk hs hnum
    have hbd := lock_b_five_twelfths_baker_pow24_v5n hC_pos hBaker P (by omega)
    have hC24 : C ^ 24 ≤ (10 : ℝ) ^ (24 * kC) := by
      calc C ^ 24 ≤ ((10 : ℝ) ^ kC) ^ 24 := pow_le_pow_left₀ hC_pos.le hCk 24
        _ = (10 : ℝ) ^ (24 * kC) := by rw [← pow_mul, mul_comm]
    have hs17 : (P.s : ℝ) ^ 17 ≤ (10 : ℝ) ^ (17 * kS) := by
      have hsr : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hs
      calc (P.s : ℝ) ^ 17 ≤ ((10 : ℝ) ^ kS) ^ 17 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsr 17
        _ = (10 : ℝ) ^ (17 * kS) := by rw [← pow_mul, mul_comm]
    have hp_lt : (P.p : ℝ) ^ (7 * P.α - 44) < (10 : ℝ) ^ (647 + 24 * kC + 17 * kS) := by
      calc (P.p : ℝ) ^ (7 * P.α - 44)
          < ((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17 := hbd
        _ ≤ (10 : ℝ) ^ 647 * (10 : ℝ) ^ (24 * kC) * (10 : ℝ) ^ (17 * kS) :=
            mul_le_mul (mul_le_mul hbase_unit hC24 (by positivity) (by positivity))
              hs17 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (647 + 24 * kC + 17 * kS) := by rw [← pow_add, ← pow_add]
    exact hkill_p (by omega) hp_lt (by rw [ha0]; exact hnum)
  have hkill_sub : ∀ (a0 kC u v : ℕ), P.α = a0 → 9 ≤ a0 → 0 < v →
      17 * u < v * (7 * a0 - 44) → C ≤ (10 : ℝ) ^ kC → P.s ^ v ≤ P.p ^ u →
      3 * a0 * (v * (647 + 24 * kC)) ≤ 2200 * (v * (7 * a0 - 44) - 17 * u) → False := by
    intro a0 kC u v ha0 h9 hv hgap hCk hsp hnum
    rw [ha0] at hkill_p
    have hbd := lock_b_five_twelfths_baker_pow24_v5n hC_pos hBaker P (by omega)
    rw [ha0] at hbd
    have hC24 : C ^ 24 ≤ (10 : ℝ) ^ (24 * kC) := by
      calc C ^ 24 ≤ ((10 : ℝ) ^ kC) ^ 24 := pow_le_pow_left₀ hC_pos.le hCk 24
        _ = (10 : ℝ) ^ (24 * kC) := by rw [← pow_mul, mul_comm]
    have hp1 : (P.p : ℝ) ^ (7 * a0 - 44) < (10 : ℝ) ^ (647 + 24 * kC) * (P.s : ℝ) ^ 17 := by
      calc (P.p : ℝ) ^ (7 * a0 - 44)
          < ((31 * (10 : ℝ) ^ 26) ^ 24 * (5 / 32 : ℝ) ^ 17) * C ^ 24 * (P.s : ℝ) ^ 17 := hbd
        _ ≤ ((10 : ℝ) ^ 647 * (10 : ℝ) ^ (24 * kC)) * (P.s : ℝ) ^ 17 :=
            mul_le_mul_of_nonneg_right (mul_le_mul hbase_unit hC24 (by positivity) (by positivity))
              (by positivity)
        _ = (10 : ℝ) ^ (647 + 24 * kC) * (P.s : ℝ) ^ 17 := by rw [← pow_add]
    have hpowv := pow_lt_pow_left₀ hp1 (by positivity) hv.ne'
    have hsp_r : (P.s : ℝ) ^ v ≤ (P.p : ℝ) ^ u := by exact_mod_cast hsp
    have hcomb : (P.p : ℝ) ^ (v * (7 * a0 - 44) - 17 * u) * (P.p : ℝ) ^ (17 * u) <
        (10 : ℝ) ^ (v * (647 + 24 * kC)) * (P.p : ℝ) ^ (17 * u) := by
      have hL : (P.p : ℝ) ^ (v * (7 * a0 - 44) - 17 * u) * (P.p : ℝ) ^ (17 * u) =
          ((P.p : ℝ) ^ (7 * a0 - 44)) ^ v := by
        rw [← pow_add, ← pow_mul, mul_comm (7 * a0 - 44) v, Nat.sub_add_cancel (by omega)]
      rw [hL]
      calc ((P.p : ℝ) ^ (7 * a0 - 44)) ^ v
          < ((10 : ℝ) ^ (647 + 24 * kC) * (P.s : ℝ) ^ 17) ^ v := hpowv
        _ = (10 : ℝ) ^ (v * (647 + 24 * kC)) * ((P.s : ℝ) ^ v) ^ 17 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (647 + 24 * kC) v, mul_comm 17 v]
        _ ≤ (10 : ℝ) ^ (v * (647 + 24 * kC)) * ((P.p : ℝ) ^ u) ^ 17 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsp_r 17) (by positivity)
        _ = (10 : ℝ) ^ (v * (647 + 24 * kC)) * (P.p : ℝ) ^ (17 * u) := by
            rw [← pow_mul, mul_comm u 17]
    have hp_lt := lt_of_mul_lt_mul_right hcomb (by positivity)
    exact hkill_p (by omega) hp_lt hnum
  rcases hcases with ⟨h9, hsub9⟩ | ⟨h13, hsub13⟩ | ⟨h17, hsub17⟩
  · rcases hsub9 with ⟨hC, hs⟩ | ⟨hC, hs⟩ | ⟨hC, hs⟩
    · exact hkill_bdd65 9 51 h9 (by decide) hC hs (by decide)
    · exact hkill_bdd 9 10 37 h9 (by decide) hC hs (by decide)
    · exact hkill_sub 9 7 1 2 h9 (by decide) (by decide) (by decide) hC (by simpa using hs) (by decide)
  · rcases hsub13 with ⟨hC, hs⟩ | ⟨hC, hs⟩ | ⟨hC, hs⟩ | ⟨hC, hs⟩
    · exact hkill_bdd65 13 116 h13 (by decide) hC hs (by decide)
    · exact hkill_bdd 13 10 102 h13 (by decide) hC hs (by decide)
    · exact hkill_sub 13 2 2 1 h13 (by decide) (by decide) (by decide) hC (by simpa using hs) (by decide)
    · exact hkill_sub 13 42 1 1 h13 (by decide) (by decide) (by decide) hC (by simpa using hs) (by decide)
  · rcases hsub17 with ⟨hC, hs⟩ | ⟨hC, hs⟩ | ⟨hC, hs⟩
    · exact hkill_bdd65 17 150 h17 (by decide) hC hs (by decide)
    · exact hkill_bdd 17 10 136 h17 (by decide) hC hs (by decide)
    · exact hkill_sub 17 15 3 1 h17 (by decide) (by decide) (by decide) hC (by simpa using hs) (by decide)

private theorem alpha_five_three_factor_abc_miracle_v5n
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    (8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε) <
      K ε ^ 3 * (P.s : ℝ) ^ (1 + ε) := by
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, _, hF0, hF1, hF2, hB_eq, hsBy2, hPs, _, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  have hpair := alpha_mod_six_eq_five_pairwise_s1_s2_and_s0_s2_abc_bounds K hABC n P
    (by omega) (by rw [hα5])
  have hr1 : (P.α + 1) / 2 / 3 = 1 := by rw [hα5]
  have hQ1 : P.p ^ ((P.α + 1) / 2 / 3) = P.p := by rw [hr1, pow_one]
  have hb12 := (hpair.1 s₁ s₂ z₁ z₂ hs₁_pos hs₂_pos hz₁_pos hz₂_pos
    (by simpa only [hQ1] using hF1) (by simpa only [hQ1] using hF2)).1 ε hε
  have hb02 := (hpair.2 s₀ s₂ y₀ z₂ hs₀_pos hs₂_pos hy₀_pos hz₂_pos
    (by simpa only [hQ1] using hF0) (by simpa only [hQ1] using hF2)).1 ε hε
  rw [hr1] at hb12 hb02
  have hexp12 : (4 - 8 * ε) * ((1 : ℕ) : ℝ) - (2 + 2 * ε) = 2 - 10 * ε := by push_cast; ring
  have hexp02 : (3 - 9 * ε) * ((1 : ℕ) : ℝ) - (2 + 2 * ε) = 1 - 11 * ε := by push_cast; ring
  rw [hexp12] at hb12
  rw [hexp02] at hb02
  -- Third factor: `1 + P.p ^ 3 = 2 * sB * y ^ 2`
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  have habc_B := hABC_tri 1 (P.p ^ 3) (2 * sB * y ^ 2) zero_lt_one (pow_pos P.hp_prime.pos 3)
    (by omega) (Nat.coprime_one_left _)
  have hradB : radical (1 * P.p ^ 3 * (2 * sB * y ^ 2)) ≤ 2 * P.p * sB * y := by
    have hT_pos : 0 < 2 * P.p * sB * y :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) P.hp_prime.pos) hsB_pos) hy_pos
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rw [one_mul] at hrd
    rcases hrp.dvd_mul.mp hrd with hrp3 | hr2sy
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrp3) 2) sB) y
    · rcases hrp.dvd_mul.mp hr2sy with hr2s | hry2
      · rcases hrp.dvd_mul.mp hr2s with hr2 | hrs
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 P.p) sB) y
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) y
      · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hry2) _
  have hB_sq_eq : ((2 * P.p * sB * y : ℕ) : ℝ) ^ 2 =
      2 * (P.p : ℝ) ^ 2 * (sB : ℝ) * ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
    push_cast; ring
  have hC_pos : (0 : ℝ) < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by positivity
  have hC_gt_p3 : (P.p : ℝ) ^ 3 < ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
    have hnat : P.p ^ 3 < 2 * sB * y ^ 2 := by omega
    exact_mod_cast hnat
  have hbB : (P.p : ℝ) ^ (1 - 5 * ε) < (2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε) := by
    have h1 : ((2 * sB * y ^ 2 : ℕ) : ℝ) < K ε * ((2 * P.p * sB * y : ℕ) : ℝ) ^ (1 + ε) :=
      lt_of_lt_of_le habc_B (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hradB) (by linarith)) hK_pos.le)
    have hsq := pow_lt_pow_left₀ h1 hC_pos.le (by decide : 2 ≠ 0)
    have hRsq : (K ε * ((2 * P.p * sB * y : ℕ) : ℝ) ^ (1 + ε)) ^ 2 =
        K ε ^ 2 * (2 * (P.p : ℝ) ^ 2 * (sB : ℝ) * ((2 * sB * y ^ 2 : ℕ) : ℝ)) ^ (1 + ε) := by
      rw [mul_pow, ← Real.rpow_natCast (((2 * P.p * sB * y : ℕ) : ℝ) ^ (1 + ε)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (1 + ε),
        Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast, hB_sq_eq]
    rw [hRsq, Real.mul_rpow (by positivity) hC_pos.le,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg sB),
      Real.mul_rpow (by norm_num) (by positivity)] at hsq
    have hC2_split : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ 2 =
        ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
      rw [← Real.rpow_add hC_pos, show (1 - ε) + (1 + ε) = ((2 : ℕ) : ℝ) by ring, Real.rpow_natCast]
    rw [hC2_split] at hsq
    have hC_1me : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) <
        (2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (P.p : ℝ) ^ (2 + 2 * ε) * (sB : ℝ) ^ (1 + ε) := by
      have htmp : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε) <
          ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (P.p : ℝ) ^ (2 + 2 * ε) * (sB : ℝ) ^ (1 + ε)) *
            ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 + ε) := by
        have hp2_rpow : ((P.p : ℝ) ^ 2) ^ (1 + ε) = (P.p : ℝ) ^ (2 + 2 * ε) := by
          rw [← Real.rpow_natCast (P.p : ℝ) 2, ← Real.rpow_mul hp_pos.le]
          congr 1; push_cast; ring
        rw [hp2_rpow] at hsq
        linarith
      exact lt_of_mul_lt_mul_right htmp (by positivity)
    have hp_lt_C : (P.p : ℝ) ^ (1 - 5 * ε) * (P.p : ℝ) ^ (2 + 2 * ε) ≤
        ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) := by
      have h1 : (P.p : ℝ) ^ (3 * (1 - ε)) < ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) := by
        have := Real.rpow_lt_rpow (by positivity) hC_gt_p3 (by linarith : 0 < 1 - ε)
        rwa [← Real.rpow_natCast (P.p : ℝ) 3, ← Real.rpow_mul hp_pos.le,
          show ((3 : ℕ) : ℝ) * (1 - ε) = 3 * (1 - ε) by push_cast; ring] at this
      rw [← Real.rpow_add hp_pos, show (1 - 5 * ε) + (2 + 2 * ε) = 3 * (1 - ε) by ring]
      exact h1.le
    have hcomb : (P.p : ℝ) ^ (1 - 5 * ε) * (P.p : ℝ) ^ (2 + 2 * ε) <
        ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (2 + 2 * ε) := by
      calc (P.p : ℝ) ^ (1 - 5 * ε) * (P.p : ℝ) ^ (2 + 2 * ε)
          ≤ ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (1 - ε) := hp_lt_C
        _ < (2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (P.p : ℝ) ^ (2 + 2 * ε) * (sB : ℝ) ^ (1 + ε) := hC_1me
        _ = ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε)) * (P.p : ℝ) ^ (2 + 2 * ε) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Product of the three bounds & `sB * (s₁ * s₂) * (s₀ * s₂) ≤ 9 * P.s ^ 2`:
  obtain ⟨hg_dvd_3, hsB_g2, _, _, _⟩ :=
    alpha_five_pairwise_product_and_eisenstein_tight P hα5 hs₀_pos hs₁_pos hs₂_pos hsB_pos
      hy₀_pos hz₁_pos hz₂_pos hy_pos hs₀_sf hs₁_sf hs₂_sf hsB_sf hF0 hF1 hF2 hsBy2 hPs
  have hprod_le_9s2 : (sB : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) * ((s₀ * s₂ : ℕ) : ℝ) ≤ 9 * (P.s : ℝ) ^ 2 := by
    have hg_le3 : Nat.gcd s₀ s₁ ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd_3
    have hnat : sB * (s₁ * s₂) * (s₀ * s₂) ≤ 9 * P.s ^ 2 := by
      calc sB * (s₁ * s₂) * (s₀ * s₂) = sB * (s₀ * s₁) * s₂ ^ 2 := by ring
        _ = sB * (sB * (Nat.gcd s₀ s₁) ^ 2) * s₂ ^ 2 := by rw [hsB_g2]
        _ = (Nat.gcd s₀ s₁) ^ 2 * (s₂ * sB) ^ 2 := by ring
        _ = (Nat.gcd s₀ s₁) ^ 2 * P.s ^ 2 := by rw [← hPs]
        _ ≤ 3 ^ 2 * P.s ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg_le3 2)
        _ = 9 * P.s ^ 2 := by ring
    have hcast : ((sB * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ≤ ((9 * P.s ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hsq_lt :
      ((8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε)) ^ 2 <
        (K ε ^ 3 * (P.s : ℝ) ^ (1 + ε)) ^ 2 := by
    have hmul3 :
        ((16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 10 * ε)) *
          ((8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 11 * ε)) *
          (P.p : ℝ) ^ (1 - 5 * ε) <
        (K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          (K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε)) :=
      mul_lt_mul'' (mul_lt_mul'' hb12 hb02 (by positivity) (by positivity)) hbB
        (by positivity) (by positivity)
    have hLHS_eq :
        ((16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 10 * ε)) *
          ((8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 11 * ε)) *
          (P.p : ℝ) ^ (1 - 5 * ε) =
        (18 : ℝ) ^ (1 + ε) * ((8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε)) ^ 2 := by
      have hc : (16 : ℝ) ^ (1 + ε) * (8 : ℝ) ^ (1 + ε) =
          (18 : ℝ) ^ (1 + ε) * ((8 / 3 : ℝ) ^ (1 + ε)) ^ 2 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num),
          ← Real.rpow_natCast ((8 / 3 : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul (by norm_num),
          mul_comm (1 + ε), Real.rpow_mul (by norm_num), Real.rpow_natCast,
          ← Real.mul_rpow (by norm_num) (by norm_num)]
        congr 1; norm_num
      have hp_eq : (P.p : ℝ) ^ (2 - 10 * ε) * (P.p : ℝ) ^ (1 - 11 * ε) * (P.p : ℝ) ^ (1 - 5 * ε) =
          ((P.p : ℝ) ^ (2 - 13 * ε)) ^ 2 := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos,
          ← Real.rpow_natCast ((P.p : ℝ) ^ (2 - 13 * ε)) 2, ← Real.rpow_mul hp_pos.le]
        congr 1; push_cast; ring
      calc ((16 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 10 * ε)) *
            ((8 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (1 - 11 * ε)) * (P.p : ℝ) ^ (1 - 5 * ε)
          = ((16 : ℝ) ^ (1 + ε) * (8 : ℝ) ^ (1 + ε)) *
            ((P.p : ℝ) ^ (2 - 10 * ε) * (P.p : ℝ) ^ (1 - 11 * ε) * (P.p : ℝ) ^ (1 - 5 * ε)) := by ring
        _ = ((18 : ℝ) ^ (1 + ε) * ((8 / 3 : ℝ) ^ (1 + ε)) ^ 2) * ((P.p : ℝ) ^ (2 - 13 * ε)) ^ 2 := by
            rw [hc, hp_eq]
        _ = (18 : ℝ) ^ (1 + ε) * ((8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε)) ^ 2 := by
            rw [mul_pow]; ring
    have hRHS_le :
        (K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          (K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
          ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε)) ≤
        (18 : ℝ) ^ (1 + ε) * (K ε ^ 3 * (P.s : ℝ) ^ (1 + ε)) ^ 2 := by
      have hprod_rpow :
          (2 : ℝ) ^ (1 + ε) * ((sB : ℝ) ^ (1 + ε) * (((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε) *
            ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε))) ≤
          (18 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ (1 + ε)) ^ 2 := by
        have h1 : (sB : ℝ) ^ (1 + ε) * (((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε) *
            ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) =
            ((sB : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) * ((s₀ * s₂ : ℕ) : ℝ)) ^ (1 + ε) := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
            ← Real.mul_rpow (Nat.cast_nonneg _) (by positivity), mul_assoc]
        rw [h1]
        have h2 := Real.rpow_le_rpow (by positivity) hprod_le_9s2 (by linarith : 0 ≤ 1 + ε)
        calc (2 : ℝ) ^ (1 + ε) * ((sB : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) * ((s₀ * s₂ : ℕ) : ℝ)) ^ (1 + ε)
            ≤ (2 : ℝ) ^ (1 + ε) * (9 * (P.s : ℝ) ^ 2) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = ((2 : ℝ) ^ (1 + ε) * (9 : ℝ) ^ (1 + ε)) * ((P.s : ℝ) ^ 2) ^ (1 + ε) := by
              rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
          _ = (18 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ (1 + ε)) ^ 2 := by
              rw [← Real.mul_rpow (by norm_num) (by norm_num), show (2 : ℝ) * 9 = 18 by norm_num,
                ← Real.rpow_natCast (P.s : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
                mul_comm ((2 : ℕ) : ℝ), Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      calc (K ε ^ 2 * ((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
            (K ε ^ 2 * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)) *
            ((2 : ℝ) ^ (1 + ε) * K ε ^ 2 * (sB : ℝ) ^ (1 + ε))
          = (K ε ^ 3) ^ 2 * ((2 : ℝ) ^ (1 + ε) * ((sB : ℝ) ^ (1 + ε) *
              (((s₁ * s₂ : ℕ) : ℝ) ^ (1 + ε) * ((s₀ * s₂ : ℕ) : ℝ) ^ (1 + ε)))) := by ring
        _ ≤ (K ε ^ 3) ^ 2 * ((18 : ℝ) ^ (1 + ε) * ((P.s : ℝ) ^ (1 + ε)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_rpow (by positivity)
        _ = (18 : ℝ) ^ (1 + ε) * (K ε ^ 3 * (P.s : ℝ) ^ (1 + ε)) ^ 2 := by rw [mul_pow]; ring
    rw [hLHS_eq] at hmul3
    exact lt_of_mul_lt_mul_left (lt_of_lt_of_le hmul3 hRHS_le) (by positivity)
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt

/-- **Block 4 (Theorem 4.2 — `V5S-3B`, ALL 7/7 Oracle-3 Verified Regimes)**:
Three-factor product miracle `(8 / 3) ^ (1 + ε) * P.p ^ (2 - 13 * ε) < K ε ^ 3 * P.s ^ (1 + ε)`
at `P.α = 5` coupled with `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n < P.p ^ 15`). -/
theorem lock_b_alpha_five_three_factor_miracle_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) :
    ((K (1 / 48) ≤ 10 ^ 10 ∧ P.s ≤ 10 ^ 219) ∨
     (K (1 / 24) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 147) ∨
     (K (1 / 24) ≤ 10 ^ 50 ∧ P.s ≤ 10 ^ 61) ∨
     (K (1 / 12) ≤ 10 ^ 20 ∧ P.s ≤ 10 ^ 68) ∨
     (K (1 / 24) ≤ 10 ^ 20 ∧ P.s ≤ P.p) ∨
     (K (1 / 48) ≤ 10 ^ 34 ∧ P.s ≤ P.p) ∨
     (K (1 / 48) ≤ 10 ^ 22 ∧ P.s ^ 4 ≤ P.p ^ 5)) →
    False := by
  intro hcases
  have hp15_gt : (10 : ℝ) ^ (2200 : ℝ) < (P.p : ℝ) ^ (15 : ℝ) := by
    have hn_gt : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have hn_lt : n < P.p ^ 15 := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ = P.p ^ 5 * P.m ^ 2 := by rw [hα5]
        _ < P.p ^ 5 * (P.p ^ 5) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos 5)
        _ = P.p ^ 15 := by rw [← pow_mul, ← pow_add]
    have hcast : ((10 ^ 2200 : ℕ) : ℝ) < ((P.p ^ 15 : ℕ) : ℝ) := by
      exact_mod_cast lt_trans hn_gt hn_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using hcast
  have hp_gt_ten : (10 : ℝ) ^ ((2200 : ℝ) / 15) < (P.p : ℝ) := by
    have h := Real.rpow_lt_rpow (by positivity) hp15_gt (by norm_num : (0 : ℝ) < 1 / 15)
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg _)] at h
    have h1 : (15 : ℝ) * (1 / 15 : ℝ) = 1 := by norm_num
    rw [h1, Real.rpow_one, show (2200 : ℝ) * (1 / 15 : ℝ) = (2200 : ℝ) / 15 by ring] at h
    exact h
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hkill_bdd : ∀ (ε : ℝ) (kK kS : ℕ), 0 < ε → 0 < 2 - 13 * ε →
      K ε ≤ (10 : ℝ) ^ kK → P.s ≤ 10 ^ kS →
      3 * (kK : ℝ) + (1 + ε) * (kS : ℝ) ≤ (2 - 13 * ε) * (2200 / 15 : ℝ) → False := by
    intro ε kK kS hε hpos hK_le hs_le hnum
    have hK_pos : 0 < K ε := (hABC ε hε).1
    have hmir := alpha_five_three_factor_abc_miracle_v5n K hABC P hα5 hε (by linarith)
    have h83 : (1 : ℝ) ≤ (8 / 3 : ℝ) ^ (1 + ε) := Real.one_le_rpow (by norm_num) (by linarith)
    have hL : (10 : ℝ) ^ ((2 - 13 * ε) * (2200 / 15 : ℝ)) < (P.p : ℝ) ^ (2 - 13 * ε) := by
      have h := Real.rpow_lt_rpow (by positivity) hp_gt_ten hpos
      rw [← Real.rpow_mul (by norm_num), mul_comm ((2200 : ℝ) / 15)] at h
      exact h
    have hK3 : K ε ^ 3 ≤ (10 : ℝ) ^ (3 * (kK : ℝ)) := by
      calc K ε ^ 3 ≤ ((10 : ℝ) ^ kK) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
        _ = (10 : ℝ) ^ (3 * (kK : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hs_r : (P.s : ℝ) ^ (1 + ε) ≤ (10 : ℝ) ^ ((1 + ε) * (kS : ℝ)) := by
      have hsr : (P.s : ℝ) ≤ (10 : ℝ) ^ (kS : ℝ) := by
        have hc : (P.s : ℝ) ≤ ((10 ^ kS : ℕ) : ℝ) := by exact_mod_cast hs_le
        simpa only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using hc
      calc (P.s : ℝ) ^ (1 + ε) ≤ ((10 : ℝ) ^ (kS : ℝ)) ^ (1 + ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsr (by linarith)
        _ = (10 : ℝ) ^ ((1 + ε) * (kS : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num), mul_comm]
    have hR : (P.p : ℝ) ^ (2 - 13 * ε) < (10 : ℝ) ^ (3 * (kK : ℝ) + (1 + ε) * (kS : ℝ)) := by
      calc (P.p : ℝ) ^ (2 - 13 * ε) = 1 * (P.p : ℝ) ^ (2 - 13 * ε) := (one_mul _).symm
        _ ≤ (8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε) :=
            mul_le_mul_of_nonneg_right h83 (by positivity)
        _ < K ε ^ 3 * (P.s : ℝ) ^ (1 + ε) := hmir
        _ ≤ (10 : ℝ) ^ (3 * (kK : ℝ)) * (10 : ℝ) ^ ((1 + ε) * (kS : ℝ)) :=
            mul_le_mul hK3 hs_r (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (3 * (kK : ℝ) + (1 + ε) * (kS : ℝ)) := by rw [← Real.rpow_add (by norm_num)]
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hnum
    exact not_lt_of_ge hle (lt_trans hL hR)
  have hkill_sub : ∀ (ε θ : ℝ) (kK : ℕ), 0 < ε → ε < 1 → 0 < 2 - 13 * ε - (1 + ε) * θ →
      K ε ≤ (10 : ℝ) ^ kK → (P.s : ℝ) ≤ (P.p : ℝ) ^ θ →
      3 * (kK : ℝ) ≤ (2 - 13 * ε - (1 + ε) * θ) * (2200 / 15 : ℝ) → False := by
    intro ε θ kK hε hε1 hpos hK_le hsp hnum
    have hK_pos : 0 < K ε := (hABC ε hε).1
    have hmir := alpha_five_three_factor_abc_miracle_v5n K hABC P hα5 hε hε1
    have h83 : (1 : ℝ) ≤ (8 / 3 : ℝ) ^ (1 + ε) := Real.one_le_rpow (by norm_num) (by linarith)
    have hK3 : K ε ^ 3 ≤ (10 : ℝ) ^ (3 * (kK : ℝ)) := by
      calc K ε ^ 3 ≤ ((10 : ℝ) ^ kK) ^ 3 := pow_le_pow_left₀ hK_pos.le hK_le 3
        _ = (10 : ℝ) ^ (3 * (kK : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast]; congr 1; push_cast; ring
    have hs_rpow : (P.s : ℝ) ^ (1 + ε) ≤ (P.p : ℝ) ^ ((1 + ε) * θ) := by
      calc (P.s : ℝ) ^ (1 + ε) ≤ ((P.p : ℝ) ^ θ) ^ (1 + ε) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hsp (by linarith)
        _ = (P.p : ℝ) ^ ((1 + ε) * θ) := by rw [← Real.rpow_mul hp_pos.le, mul_comm]
    have hp_lt : (P.p : ℝ) ^ (2 - 13 * ε - (1 + ε) * θ) < (10 : ℝ) ^ (3 * (kK : ℝ)) := by
      have hcomb : (P.p : ℝ) ^ (2 - 13 * ε - (1 + ε) * θ) * (P.p : ℝ) ^ ((1 + ε) * θ) <
          (10 : ℝ) ^ (3 * (kK : ℝ)) * (P.p : ℝ) ^ ((1 + ε) * θ) := by
        rw [← Real.rpow_add hp_pos, sub_add_cancel]
        calc (P.p : ℝ) ^ (2 - 13 * ε) = 1 * (P.p : ℝ) ^ (2 - 13 * ε) := (one_mul _).symm
          _ ≤ (8 / 3 : ℝ) ^ (1 + ε) * (P.p : ℝ) ^ (2 - 13 * ε) :=
              mul_le_mul_of_nonneg_right h83 (by positivity)
          _ < K ε ^ 3 * (P.s : ℝ) ^ (1 + ε) := hmir
          _ ≤ (10 : ℝ) ^ (3 * (kK : ℝ)) * (P.p : ℝ) ^ ((1 + ε) * θ) :=
              mul_le_mul hK3 hs_rpow (by positivity) (by positivity)
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hL : (10 : ℝ) ^ ((2 - 13 * ε - (1 + ε) * θ) * (2200 / 15 : ℝ)) <
        (P.p : ℝ) ^ (2 - 13 * ε - (1 + ε) * θ) := by
      have h := Real.rpow_lt_rpow (by positivity) hp_gt_ten hpos
      rw [← Real.rpow_mul (by norm_num), mul_comm ((2200 : ℝ) / 15)] at h
      exact h
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10) hnum
    exact not_lt_of_ge hle (lt_trans hL hp_lt)
  rcases hcases with ⟨hK, hs⟩ | ⟨hK, hs⟩ | ⟨hK, hs⟩ | ⟨hK, hs⟩ | ⟨hK, hs⟩ | ⟨hK, hs⟩ | ⟨hK, hs⟩
  · exact hkill_bdd (1 / 48) 10 219 (by norm_num) (by norm_num) hK hs (by norm_num)
  · exact hkill_bdd (1 / 24) 20 147 (by norm_num) (by norm_num) hK hs (by norm_num)
  · exact hkill_bdd (1 / 24) 50 61 (by norm_num) (by norm_num) hK hs (by norm_num)
  · exact hkill_bdd (1 / 12) 20 68 (by norm_num) (by norm_num) hK hs (by norm_num)
  · exact hkill_sub (1 / 24) 1 20 (by norm_num) (by norm_num) (by norm_num) hK
      (by rw [Real.rpow_one]; exact_mod_cast hs) (by norm_num)
  · exact hkill_sub (1 / 48) 1 34 (by norm_num) (by norm_num) (by norm_num) hK
      (by rw [Real.rpow_one]; exact_mod_cast hs) (by norm_num)
  · have hsp : (P.s : ℝ) ≤ (P.p : ℝ) ^ (5 / 4 : ℝ) := by
      have h4 : (P.s : ℝ) ^ (4 : ℕ) ≤ ((P.p : ℝ) ^ (5 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((P.p : ℝ) ^ (5 / 4 : ℝ)) 4, ← Real.rpow_mul hp_pos.le,
          show (5 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hs
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
    exact hkill_sub (1 / 48) (5 / 4) 22 (by norm_num) (by norm_num) (by norm_num) hK hsp (by norm_num)

private theorem prod_pow_dvd_of_prime_pow_dvd_v5n (T : Finset ℕ) (f : ℕ → ℕ) {M : ℕ}
    (hT : ∀ q ∈ T, q.Prime) (hdvd : ∀ q ∈ T, q ^ f q ∣ M) :
    (∏ q ∈ T, q ^ f q) ∣ M := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hT a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hT q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ f a) (∏ q ∈ s, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : a ≠ q := fun heq ↦ ha (heq ▸ hq)
      exact ((Nat.coprime_primes ha_pr (hs_pr q hq)).mpr hne).pow (f a) (f q)
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hs_pr fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private theorem lock_b_p_mod3_eq2_pow_lt_vsq4_v5n
    {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    P.p ^ P.α < (4 * eulerVsq P) ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_v5n P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  have he_ge2 : ∀ q ∈ eulerPreimages P, 2 ≤ P.m.factorization q := by
    intro q hq
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    by_contra hlt
    have heq1 : P.m.factorization q = 1 := by omega
    have hdvd := (Finset.mem_filter.mp hq).2
    rw [heq1, mul_one, sigma_one_prime_pow hq_pr 2] at hdvd
    have hsum : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
    rw [hsum] at hdvd
    exact not_dvd_phi3_of_prime_mod_three_eq_two P.hp_prime hp32 q hdvd
  have hrad_fac : ∀ q ∈ P.m.primeFactors, (radical P.m).factorization q = 1 := by
    intro q hq
    unfold radical
    rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero]
    have hsum : ∑ r ∈ P.m.primeFactors, r.factorization q =
        ∑ r ∈ P.m.primeFactors, if q = r then 1 else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]; simp only [hq, ↓reduceIte]
  have hprod_dvd_km : (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
    refine prod_pow_dvd_of_prime_pow_dvd_v5n _ _
      (fun q hq ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_
    have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.mp hq).1
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_m.1
    have hmul : ((P.m / radical P.m) * radical P.m).factorization q =
        (P.m / radical P.m).factorization q + (radical P.m).factorization q := by
      rw [Nat.factorization_mul hkm_pos.ne' hrad_m.2.ne', add_apply]
    rw [hKm, hrad_fac q hqm] at hmul
    exact (hq_pr.pow_dvd_iff_le_factorization hkm_pos.ne').mpr (by omega)
  have hprod_sq_le : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
      (P.m / radical P.m) ^ 4 := by
    have hle1 : (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 ≤
        (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ^ 4 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have h2 := he_ge2 q hq
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right hq_pr.pos (by omega)
    exact le_trans hle1 (Nat.pow_le_pow_left (Nat.le_of_dvd hkm_pos hprod_dvd_km) 4)
  have hmir := (eulerPreimages_product_miracle_pure_nat P (eulerPreimages P)
    (Finset.filter_subset _ _)).2
  have hval_sum : eulerPreimagesValSum P (eulerPreimages P) = P.α :=
    (eulerPreimages_sum_factorization_and_card_bounds P).1
  rw [hval_sum] at hmir
  have h2km_lt := (radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt
  calc P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := hmir
    _ ≤ 2 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_left 2 hprod_sq_le
    _ ≤ 16 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    _ = (2 * (P.m / radical P.m)) ^ 4 := by ring
    _ < (4 * eulerVsq P) ^ 4 := Nat.pow_lt_pow_left h2km_lt (by decide)

/-- **Block 4 (Theorem 4.3 — `V5S-3C`, ALL 9/9 Oracle-3 Verified Regimes)**:
Parametric-`N` `EffectiveABC` annihilation of `P.p % 3 = 2` in Lock B across `α ≥ 5, 9, 13, 17`
under `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem lock_b_p_mod3_eq2_parametric_N_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) (hm_lt : P.m < P.p ^ P.α)
    (hp_mod : P.p % 3 = 2) :
    ((17 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 34 ∨ K (1 / 12) ≤ 10 ^ 87 ∨ K (1 / 24) ≤ 10 ^ 113)) ∨
     (13 ≤ P.α ∧ (K (1 / 6) ≤ 10 ^ 16 ∨ K (1 / 24) ≤ 10 ^ 99)) ∨
     (9 ≤ P.α ∧ (K (1 / 12) ≤ 10 ^ 42 ∨ K (1 / 24) ≤ 10 ^ 72)) ∨
     (K (1 / 48) ≤ 10 ^ 19 ∨ K (1 / 192) ≤ 10 ^ 32)) →
    False := by
  intro hcases
  have hpow := lock_b_p_mod3_eq2_pow_lt_vsq4_v5n P hm_lt hp_mod
  have hp_3a_gt : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ (3 * P.α) := by
    have hn_gt : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have hn_lt : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have hcast : ((10 ^ 2200 : ℕ) : ℝ) < ((P.p ^ (3 * P.α) : ℕ) : ℝ) := by
      exact_mod_cast lt_trans hn_gt hn_lt
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hkill_N : ∀ (N kK : ℕ), 4 ≤ N → 4 * N + 8 < (N - 3) * P.α →
      K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK →
      12 * P.α * N * kK ≤ 2200 * ((N - 3) * P.α - 4 * N - 8) → False := by
    intro N kK hN4 hgap hK_le hnum
    have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
    have hv := euler_eq_v_sq_upper_of_effective_abc K hABC P N (by omega)
    have hpow_r : (P.p : ℝ) ^ P.α < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpow
    set D : ℕ := (N - 3) * P.α - 4 * N - 8
    have hD_pos : 0 < D := by dsimp only [D]; omega
    have hcomb : (P.p : ℝ) ^ D * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) <
        K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) := by
      have hexp : D + (4 * N + 4 * P.α + 8) = (N + 1) * P.α := by
        dsimp only [D]
        have h1 : (N - 3) * P.α + 4 * P.α = (N + 1) * P.α := by
          zify [show 3 ≤ N by omega]; ring
        omega
      calc (P.p : ℝ) ^ D * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8)
          = ((P.p : ℝ) ^ P.α) ^ (N + 1) := by rw [← pow_add, hexp, ← pow_mul, mul_comm P.α]
        _ < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ (N + 1) :=
            pow_lt_pow_left₀ hpow_r (by positivity) (Nat.succ_ne_zero N)
        _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ (N + 1)) ^ 4 := by
            rw [← pow_mul, ← pow_mul, mul_comm 4 (N + 1)]
        _ < (K (1 / (N : ℝ)) ^ N * (P.p : ℝ) ^ (N + P.α + 2)) ^ 4 :=
            pow_lt_pow_left₀ hv (by positivity) (by decide)
        _ = K (1 / (N : ℝ)) ^ (4 * N) * (P.p : ℝ) ^ (4 * N + 4 * P.α + 8) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm N 4]
            congr 2; ring
    have hp_D : (P.p : ℝ) ^ D < K (1 / (N : ℝ)) ^ (4 * N) :=
      lt_of_mul_lt_mul_right hcomb (by positivity)
    have hL : (10 : ℝ) ^ (2200 * D) < (P.p : ℝ) ^ (3 * P.α * D) := by
      have h := pow_lt_pow_left₀ hp_3a_gt (by positivity) hD_pos.ne'
      rwa [← pow_mul, ← pow_mul] at h
    have hR : (P.p : ℝ) ^ (3 * P.α * D) < (10 : ℝ) ^ (12 * P.α * N * kK) := by
      have h3a_pos : 0 < 3 * P.α := by omega
      calc (P.p : ℝ) ^ (3 * P.α * D) = ((P.p : ℝ) ^ D) ^ (3 * P.α) := by
            rw [← pow_mul, mul_comm]
        _ < (K (1 / (N : ℝ)) ^ (4 * N)) ^ (3 * P.α) :=
            pow_lt_pow_left₀ hp_D (by positivity) h3a_pos.ne'
        _ ≤ (((10 : ℝ) ^ kK) ^ (4 * N)) ^ (3 * P.α) :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hK_pos.le hK_le (4 * N)) (3 * P.α)
        _ = (10 : ℝ) ^ (12 * P.α * N * kK) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hle : (10 : ℝ) ^ (12 * P.α * N * kK) ≤ (10 : ℝ) ^ (2200 * D) :=
      pow_le_pow_right₀ (by norm_num) hnum
    exact not_lt_of_ge hle (lt_trans hL hR)
  rcases hcases with ⟨h17, hsub⟩ | ⟨h13, hsub⟩ | ⟨h9, hsub⟩ | hsub
  · rcases hsub with hK | hK | hK
    · exact hkill_N 6 34 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
    · exact hkill_N 12 87 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
    · exact hkill_N 24 113 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
  · rcases hsub with hK | hK
    · exact hkill_N 6 16 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
    · exact hkill_N 24 99 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
  · rcases hsub with hK | hK
    · exact hkill_N 12 42 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
    · exact hkill_N 24 72 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
  · rcases hsub with hK | hK
    · exact hkill_N 48 19 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)
    · exact hkill_N 192 32 (by decide) (by omega) (by simpa only [Nat.cast_ofNat] using hK) (by omega)

/-! ### Block 5 — Non-Vacuous `3 ∤ n` ALL-`q₀` Tier C, Direct Baker `ω ≤ 87`, Canonical `P.s = 1 ∧ g = 1`, `15 ∤ n` Parabolic, & Promoted Unconditional Lock C -/

private theorem prime_dvd_finset_prod_v5n {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hfa | hs
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hs
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private theorem euler_prime_gt_10_60_v5n
    (hOR14 : OchemRao2014RadicalEulerPrimeStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hlt : n < (radical n) ^ 2) :
    10 ^ 60 < P.p := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨p', α', m', hp'_pr, hcop', _, hα'4, hn_eq', hp'_gt⟩ := hOR14 n hodd hperf hlt
  have hm'_ne : m' ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), mul_zero] at hn_eq'
    exact hperf.2.ne' hn_eq'
  have hp'_ndvd_m' : ¬ (p' ∣ m') := hp'_pr.coprime_iff_not_dvd.mp hcop'
  have hfac_p' : n.factorization p' = α' := by
    rw [hn_eq',
      Nat.factorization_mul (pow_ne_zero α' hp'_pr.ne_zero) (pow_ne_zero 2 hm'_ne),
      add_apply, hp'_pr.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp'_ndvd_m', mul_zero, add_zero]
  have hp'_eq : p' = P.p := by
    by_contra hneq
    have hfac_even : n.factorization p' = 2 * P.m.factorization p' := by
      have hn_p : n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
      rw [congrArg (fun x ↦ x.factorization p') hn_p,
        Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hneq, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  rwa [← hp'_eq]

private theorem tier_C_of_sq_dvd_h_and_K'_ge_two_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2) (hK'2 : 2 ≤ nonGeneratorExcess P q₀) :
    (radical n) ^ 2 < n := by
  by_contra hnot
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5n hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  set K' : ℕ := nonGeneratorExcess P q₀
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hcube : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1 hnot).2
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  have hqg_ge2 : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg_pos
  have hsum_eq : q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1) = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by
    have hsub : 1 + ((q₀ - 1) * g - 1) = (q₀ - 1) * g := by omega
    calc q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1)
        = (1 + (q₀ - 1) * (P.p * g)) + ((q₀ - 1) * g - 1) := by rw [← hgeom]
      _ = (q₀ - 1) * g * P.p + (1 + ((q₀ - 1) * g - 1)) := by ring
      _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
      _ = (q₀ - 1) * g * (P.p + 1) := by ring
      _ = (q₀ - 1) * g * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by ring
  have hq2_dvd_A : q₀ ^ 2 ∣ q₀ ^ (2 * e₀ + 1) := pow_dvd_pow q₀ (by omega)
  have hq2_dvd_C : q₀ ^ 2 ∣ 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := dvd_mul_of_dvd_right ha2 _
  have hq2_dvd_B : q₀ ^ 2 ∣ (q₀ - 1) * g - 1 :=
    (Nat.dvd_add_right hq2_dvd_A).mp (hsum_eq ▸ hq2_dvd_C)
  have hid : (q₀ + 1) * ((q₀ - 1) * g - 1) + (g + q₀ + 1) = q₀ ^ 2 * g := by
    zify [show 1 ≤ q₀ by omega, show 1 ≤ (q₀ - 1) * g by omega]
    ring
  have hq2_dvd_g : q₀ ^ 2 ∣ g + q₀ + 1 :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right hq2_dvd_B (q₀ + 1))).mp (hid ▸ dvd_mul_right _ g)
  have hg_ge : q₀ ^ 2 ≤ g + q₀ + 1 := Nat.le_of_dvd (by omega) hq2_dvd_g
  have h4_le : 4 * (q₀ - 1) * g ≤ (q₀ - 1) * g * K' ^ 2 := by
    have h4K : 4 ≤ K' ^ 2 := by nlinarith
    calc 4 * (q₀ - 1) * g = (q₀ - 1) * g * 4 := by ring
      _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_left _ h4K
  have hlt : 4 * (q₀ - 1) * g < q₀ ^ 3 := lt_of_le_of_lt h4_le hcube
  zify [show 1 ≤ q₀ by omega] at hg_ge hlt
  have hq3_z : (3 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀_ge3
  have hg_z : (q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1 ≤ (g : ℤ) := by linarith
  have h1 : 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1) ≤ 4 * ((q₀ : ℤ) - 1) * (g : ℤ) :=
    mul_le_mul_of_nonneg_left hg_z (by linarith)
  nlinarith

private theorem not_three_dvd_K'_ge_two_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    2 ≤ nonGeneratorExcess P q₀ := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  set K' : ℕ := nonGeneratorExcess P q₀
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_eq : K = q₀ ^ (P.m.factorization q₀ - 1) * K' :=
    (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  by_contra hlt2
  have hK'1 : K' = 1 := by omega
  have hsub :
      (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) ⊆ {q₀} := by
    intro r hr
    rw [Finset.mem_singleton]
    have hr_mem : r ∈ n.primeFactors := (Finset.mem_filter.mp hr).1
    have hr_ge4 : 4 ≤ n.factorization r := (Finset.mem_filter.mp hr).2.2
    have hr_ne_p : r ≠ P.p := by
      intro heq
      have hn1 : n = P.p ^ 1 * P.m ^ 2 := by
        have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1] at h
      have hfp : n.factorization P.p = 1 := by
        rw [congrArg (fun x ↦ x.factorization P.p) hn1,
          Nat.factorization_mul (pow_ne_zero 1 P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
          mul_zero, add_zero]
      rw [heq, hfp] at hr_ge4; omega
    have hr_m : r ∈ P.m.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1] at hr_mem
      exact (Finset.mem_insert.mp hr_mem).resolve_left hr_ne_p
    have hfr : n.factorization r = 2 * P.m.factorization r := by
      have hn1 : n = P.p ^ 1 * P.m ^ 2 := by
        have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1] at h
      rw [congrArg (fun x ↦ x.factorization r) hn1,
        Nat.factorization_mul (pow_ne_zero 1 P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hr_ne_p, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hrad_fr : (radical P.m).factorization r = 1 := by
      unfold radical
      rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
      have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
          ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq]
      simp only [hr_m, ↓reduceIte]
    have hK_fr : K.factorization r = P.m.factorization r - 1 := by
      have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
        rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
      rw [hKm, hrad_fr] at hmul; omega
    have hK_fr_pos : 1 ≤ K.factorization r := by omega
    by_contra hne
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    rw [hK_eq, hK'1, mul_one, hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hne] at hK_fr_pos
    omega
  have hcard1 :
      (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp only [Finset.card_singleton, le_refl])
  exact h3 (one_restrained_three_dvd n hperf hodd hcard1)

/-- Sharp all-`q₀` `3 ∤ n` Tier-C master triple: absorbs `g, s', P.v` simultaneously into
`M₁ * K'`, giving `q₀ ^ a * radical (A' * B' * C') < q₀ ^ (e₀ + 6)`, `n < 4 * q₀ ^ (6 * e₀ + 8)`,
and `omega (A' * B' * C') ≤ omega n + omega (B' * (q₀ - 1))` with `B' * (q₀ - 1) < q₀ ^ 4`! -/
private theorem not_three_dvd_tier_C_sharp_triple_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (htierC : n ≤ (radical n) ^ 2) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    5 ≤ q₀ ∧ 1 ≤ e₀ ∧ (a = 0 ∨ a = 1) ∧ n < 4 * q₀ ^ (6 * e₀ + 8) ∧
    ∃ A' B' C' : ℕ, 0 < A' ∧ 0 < B' ∧ A' + B' = C' ∧ Nat.Coprime A' B' ∧
      q₀ ^ (2 * e₀ + 1 - a) < C' ∧
      q₀ ^ a * radical (A' * B' * C') < q₀ ^ (e₀ + 6) ∧
      omega (A' * B' * C') ≤ omega n + omega (B' * (q₀ - 1)) ∧
      0 < B' * (q₀ - 1) ∧ B' * (q₀ - 1) < q₀ ^ 4 := by
  intro e₀ a
  have hnot_tierC : ¬ ((radical n) ^ 2 < n) := by omega
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5n hodd hq₀_dvd_n
  have hq₀_ne3 : q₀ ≠ 3 := fun h ↦ h3 (h ▸ hq₀_dvd_n)
  have hq₀_ge5 : 5 ≤ q₀ := by
    have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hK'2 : 2 ≤ nonGeneratorExcess P q₀ :=
    not_three_dvd_K'_ge_two_v5n hodd hperf h3 P hα1 hq₀ hp_dvd
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le1 : a ≤ 1 := by
    by_contra hgt
    have ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2 :=
      (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
    exact hnot_tierC (tier_C_of_sq_dvd_h_and_K'_ge_two_v5n hodd hperf P hα1 hq₀ hp_dvd ha2 hK'2)
  have ha_cases : a = 0 ∨ a = 1 := by omega
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  set K' : ℕ := nonGeneratorExcess P q₀
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hK'_pos : 0 < K' := by omega
  have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hK_eq : K = q₀ ^ (e₀ - 1) * K' := htier.2.1
  have hK'_lt_q₀ : K' < q₀ := (htier.2.2.2.1 hnot_tierC).1
  have hcube : (q₀ - 1) * (σ 1 (q₀ ^ (2 * e₀)) / P.p) * K' ^ 2 < q₀ ^ 3 :=
    (htier.2.2.2.1 hnot_tierC).2
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hK'_fac : ∀ ℓ ∈ P.m.primeFactors, ℓ ≠ q₀ → K'.factorization ℓ = P.m.factorization ℓ - 1 := by
    intro ℓ hℓ hℓ_ne
    have hrad_f : (radical P.m).factorization ℓ = 1 := by
      unfold radical
      rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
      have hsum : ∑ s ∈ P.m.primeFactors, s.factorization ℓ =
          ∑ s ∈ P.m.primeFactors, if ℓ = s then 1 else 0 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq]; simp only [hℓ, ↓reduceIte]
    have hK_f : K.factorization ℓ = P.m.factorization ℓ - 1 := by
      have hmul : (K * radical P.m).factorization ℓ = K.factorization ℓ + (radical P.m).factorization ℓ := by
        rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
      rw [hKm, hrad_f] at hmul; omega
    have hK_split : K.factorization ℓ = (q₀ ^ (e₀ - 1)).factorization ℓ + K'.factorization ℓ := by
      rw [hK_eq, Nat.factorization_mul (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne', add_apply]
    rw [hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hℓ_ne, zero_add] at hK_split; omega
  set S₁ : Finset ℕ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1)
  set M₁ : ℕ := ∏ r ∈ S₁, r
  set P₁ : ℕ := ∏ r ∈ S₁, σ 1 (r ^ 2)
  have hS₁_pr : ∀ r ∈ S₁, r.Prime := fun r hr ↦
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun r hr ↦ (hS₁_pr r hr).pos
  have hP₁_pos : 0 < P₁ := Finset.prod_pos fun r hr ↦ by
    rw [sigma_one_prime_pow (hS₁_pr r hr)]
    exact Finset.sum_pos (fun i _ ↦ pow_pos (hS₁_pr r hr).pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hM₁_sq_le_P₁ : M₁ ^ 2 ≤ P₁ := by
    dsimp only [M₁, P₁]
    rw [← Finset.prod_pow]
    refine Finset.prod_le_prod fun r hr ↦ ?_
    rw [sigma_one_prime_pow (hS₁_pr r hr)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; omega
  have hσm2 : P.p * P.index = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have h1 : P.p * P.index = σ 1 (P.m ^ 2) := by
      have h := P.hsigma_m; rw [hα1, pow_one] at h; dsimp only [OddPerfectParams.m, OddPerfectParams.index]
      linarith
    rw [h1, sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide : 2 ≠ 0)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hd_eq : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [← Finset.mul_prod_erase P.m.primeFactors _ hq₀, ← hpg, mul_assoc] at hσm2
    exact Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hσm2
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hg_dvd_m2 : g ∣ P.m ^ 2 := dvd_trans (hd_eq ▸ dvd_mul_right g _) hd_dvd_m2
  have hP₁_dvd_m2 : P₁ ∣ P.m ^ 2 := by
    have hP₁_eq : P₁ = ∏ r ∈ S₁, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2, mul_one]
    have hP₁_dvd_er : P₁ ∣ ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hP₁_eq]
      exact Finset.prod_dvd_prod_of_subset S₁ (P.m.primeFactors.erase q₀) _ (Finset.filter_subset _ _)
    exact dvd_trans (dvd_trans hP₁_dvd_er (hd_eq ▸ dvd_mul_left _ g)) hd_dvd_m2
  have hP₁_dvd_rhs : P₁ ∣ q₀ ^ (2 * e₀) * K' ^ 4 := by
    have hRHS_pos : 0 < q₀ ^ (2 * e₀) * K' ^ 4 :=
      Nat.mul_pos (pow_pos hq₀_pr.pos _) (pow_pos hK'_pos 4)
    refine (Nat.factorization_le_iff_dvd hP₁_pos.ne' hRHS_pos.ne').mp fun ℓ ↦ ?_
    by_cases hℓ_dvd : ℓ.Prime ∧ ℓ ∣ P₁
    · rcases hℓ_dvd with ⟨hℓ_pr, hℓ_P1⟩
      obtain ⟨r, hrS1, hℓ_σr⟩ := prime_dvd_finset_prod_v5n hℓ_pr S₁ _ hℓ_P1
      have hσr_eq : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow (hS₁_pr r hrS1)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [hσr_eq] at hℓ_σr
      have hℓ_m2 : ℓ ∣ P.m ^ 2 := dvd_trans hℓ_P1 hP₁_dvd_m2
      have hℓ_m : ℓ ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hℓ_pr, hℓ_pr.dvd_of_dvd_pow hℓ_m2⟩
      have hℓ_dvd_n : ℓ ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right hℓ_m2 _
      have hℓ_ne3 : ℓ ≠ 3 := fun h ↦ h3 (h ▸ hℓ_dvd_n)
      have hℓ_mod3 : ℓ % 3 = 1 := by
        have hne0 : ℓ % 3 ≠ 0 := fun h0 ↦ by
          rcases hℓ_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3' <;> omega
        have hne2 : ℓ % 3 ≠ 2 := fun h2 ↦ not_dvd_phi3_of_prime_mod_three_eq_two hℓ_pr h2 r hℓ_σr
        omega
      have hP1_le_m2 : P₁.factorization ℓ ≤ 2 * P.m.factorization ℓ := by
        have hle := (Nat.factorization_le_iff_dvd hP₁_pos.ne' (pow_ne_zero 2 hm_pos.ne')).mpr hP₁_dvd_m2 ℓ
        rwa [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
      rw [Nat.factorization_mul (pow_ne_zero _ hq₀_pr.ne_zero) (pow_ne_zero 4 hK'_pos.ne'),
        add_apply, hq₀_pr.factorization_pow, Nat.factorization_pow, smul_apply, smul_eq_mul]
      by_cases hℓ_q₀ : ℓ = q₀
      · subst hℓ_q₀; rw [Finsupp.single_eq_same]; omega
      · have hℓ_not_S1 : ℓ ∉ S₁ := by
          intro hℓS1
          have hσℓ_eq : σ 1 (ℓ ^ 2) = ℓ ^ 2 + ℓ + 1 := by
            rw [sigma_one_prime_pow hℓ_pr]
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
          have h3_dvd_σℓ : 3 ∣ σ 1 (ℓ ^ 2) := by
            rw [hσℓ_eq]
            have hℓ_eq : ℓ = 3 * (ℓ / 3) + 1 := by omega
            refine ⟨3 * (ℓ / 3) ^ 2 + 3 * (ℓ / 3) + 1, ?_⟩
            conv_lhs => rw [hℓ_eq]
            ring
          have hσℓ_dvd_n : σ 1 (ℓ ^ 2) ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_right (dvd_trans (Finset.dvd_prod_of_mem _ hℓS1) hP₁_dvd_m2) _
          exact h3 (dvd_trans h3_dvd_σℓ hσℓ_dvd_n)
        have hℓ_e2 : 2 ≤ P.m.factorization ℓ := by
          have h1 : 1 ≤ P.m.factorization ℓ :=
            (hℓ_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ_m)
          by_contra hlt2
          exact hℓ_not_S1 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ_q₀, hℓ_m⟩, by omega⟩)
        have hK'f := hK'_fac ℓ hℓ_m hℓ_q₀
        omega
    · rw [not_and_or] at hℓ_dvd
      rcases hℓ_dvd with hnp | hndvd
      · rw [Nat.factorization_eq_zero_of_not_prime P₁ hnp]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
  have hM₁_le : M₁ ≤ q₀ ^ e₀ * K' ^ 2 := by
    have hsq : M₁ ^ 2 ≤ (q₀ ^ e₀ * K' ^ 2) ^ 2 := by
      have hR : (q₀ ^ e₀ * K' ^ 2) ^ 2 = q₀ ^ (2 * e₀) * K' ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm e₀ 2]
      rw [hR]
      exact le_trans hM₁_sq_le_P₁
        (Nat.le_of_dvd (Nat.mul_pos (pow_pos hq₀_pr.pos _) (pow_pos hK'_pos 4)) hP₁_dvd_rhs)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hsq
  have hm_dvd : P.m ∣ q₀ ^ e₀ * M₁ * K' ^ 2 := by
    have hRHS_pos : 0 < q₀ ^ e₀ * M₁ * K' ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos _) hM₁_pos) (pow_pos hK'_pos 2)
    refine (Nat.factorization_le_iff_dvd hm_pos.ne' hRHS_pos.ne').mp fun ℓ ↦ ?_
    by_cases hℓ_m : ℓ ∈ P.m.primeFactors
    · have hℓ_pr : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ_m
      rw [Nat.factorization_mul (Nat.mul_pos (pow_pos hq₀_pr.pos _) hM₁_pos).ne' (pow_ne_zero 2 hK'_pos.ne'),
        add_apply, Nat.factorization_mul (pow_ne_zero _ hq₀_pr.ne_zero) hM₁_pos.ne', add_apply,
        hq₀_pr.factorization_pow, Nat.factorization_pow, smul_apply, smul_eq_mul]
      by_cases hℓ_q₀ : ℓ = q₀
      · subst hℓ_q₀; rw [Finsupp.single_eq_same]; omega
      · by_cases he1 : P.m.factorization ℓ = 1
        · have hℓS1 : ℓ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ_q₀, hℓ_m⟩, he1⟩
          have hℓ_M1 : 1 ≤ M₁.factorization ℓ :=
            (hℓ_pr.dvd_iff_one_le_factorization hM₁_pos.ne').mp (Finset.dvd_prod_of_mem _ hℓS1)
          omega
        · have h1 : 1 ≤ P.m.factorization ℓ :=
            (hℓ_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ_m)
          have hK'f := hK'_fac ℓ hℓ_m hℓ_q₀; omega
    · have hndvd : ¬ (ℓ ∣ P.m) ∨ ¬ ℓ.Prime := by
        by_contra hboth; push Not at hboth
        exact hℓ_m ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hboth.2, hboth.1⟩)
      rcases hndvd with hnd | hnp
      · rw [Nat.factorization_eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime P.m hnp]; exact Nat.zero_le _
  have hm_le : P.m ≤ q₀ ^ (2 * e₀) * K' ^ 4 := by
    calc P.m ≤ q₀ ^ e₀ * M₁ * K' ^ 2 :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos _) hM₁_pos) (pow_pos hK'_pos 2)) hm_dvd
      _ ≤ q₀ ^ e₀ * (q₀ ^ e₀ * K' ^ 2) * K' ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM₁_le)
      _ = (q₀ ^ e₀ * q₀ ^ e₀) * (K' ^ 2 * K' ^ 2) := by ring
      _ = q₀ ^ (2 * e₀) * K' ^ 4 := by rw [← pow_add, ← pow_add, show e₀ + e₀ = 2 * e₀ by ring]
  have h4q_le_5pred : 4 * q₀ ≤ 5 * (q₀ - 1) := by omega
  have h4K2_lt : 4 * K' ^ 2 < 5 * q₀ ^ 2 := by
    have hmul : (q₀ - 1) * (4 * K' ^ 2) < (q₀ - 1) * (5 * q₀ ^ 2) := by
      calc (q₀ - 1) * (4 * K' ^ 2) = 4 * ((q₀ - 1) * 1 * K' ^ 2) := by ring
        _ ≤ 4 * ((q₀ - 1) * g * K' ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_pos))
        _ < 4 * q₀ ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
        _ = (4 * q₀) * q₀ ^ 2 := by ring
        _ ≤ (5 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ h4q_le_5pred
        _ = (q₀ - 1) * (5 * q₀ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  have h4p_lt : 4 * P.p < 5 * q₀ ^ (2 * e₀) := by
    have hmul : (q₀ - 1) * (4 * P.p) < (q₀ - 1) * (5 * q₀ ^ (2 * e₀)) := by
      calc (q₀ - 1) * (4 * P.p) = 4 * ((q₀ - 1) * (P.p * 1)) := by ring
        _ ≤ 4 * ((q₀ - 1) * (P.p * g)) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left P.p hg_pos))
        _ < 4 * q₀ ^ (2 * e₀ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        _ = (4 * q₀) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
        _ ≤ (5 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ h4q_le_5pred
        _ = (q₀ - 1) * (5 * q₀ ^ (2 * e₀)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn_lt : n < 4 * q₀ ^ (6 * e₀ + 8) := by
    have hK'8_lt : 256 * K' ^ 8 < 625 * q₀ ^ 8 := by
      have hpow4 := Nat.pow_lt_pow_left h4K2_lt (by decide : 4 ≠ 0)
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hpow4; exact hpow4
    have hm2_le : P.m ^ 2 ≤ q₀ ^ (4 * e₀) * K' ^ 8 := by
      calc P.m ^ 2 ≤ (q₀ ^ (2 * e₀) * K' ^ 4) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = q₀ ^ (4 * e₀) * K' ^ 8 := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
    have h1024n : 1024 * n < 1024 * (4 * q₀ ^ (6 * e₀ + 8)) := by
      have hexp_eq : 2 * e₀ + 4 * e₀ + 8 = 6 * e₀ + 8 := by ring
      calc 1024 * n = 1024 * (P.p * P.m ^ 2) := by
            conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one]
        _ ≤ 1024 * (P.p * (q₀ ^ (4 * e₀) * K' ^ 8)) :=
            Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left P.p hm2_le)
        _ = (4 * P.p) * (256 * K' ^ 8) * q₀ ^ (4 * e₀) := by ring
        _ < (5 * q₀ ^ (2 * e₀)) * (625 * q₀ ^ 8) * q₀ ^ (4 * e₀) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h4p_lt hK'8_lt) (by positivity)
        _ = 3125 * (q₀ ^ (2 * e₀) * q₀ ^ (4 * e₀) * q₀ ^ 8) := by ring
        _ = 3125 * q₀ ^ (6 * e₀ + 8) := by rw [← pow_add, ← pow_add, hexp_eq]
        _ < 4096 * q₀ ^ (6 * e₀ + 8) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hq₀_pr.pos _)
        _ = 1024 * (4 * q₀ ^ (6 * e₀ + 8)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1024n
  -- Reduced coprime triple `A' + B' = C'`
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hqg_ge4 : 4 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 4 ≤ q₀ - 1) hg_pos
  set A₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set B₀ : ℕ := (q₀ - 1) * g - 1
  set C₀ : ℕ := 2 * (q₀ - 1) * g * (P.s * P.v ^ 2)
  have hsum₀ : A₀ + B₀ = C₀ := by
    have hsub : 1 + B₀ = (q₀ - 1) * g := by dsimp only [B₀]; omega
    calc A₀ + B₀ = (1 + (q₀ - 1) * (P.p * g)) + B₀ := by rw [← hgeom]
      _ = (q₀ - 1) * g * P.p + (1 + B₀) := by ring
      _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
      _ = (q₀ - 1) * g * (P.p + 1) := by ring
      _ = (q₀ - 1) * g * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
      _ = C₀ := by dsimp only [C₀]; ring
  have hfac_h : a = P.s.factorization q₀ + 2 * P.v.factorization q₀ := by
    dsimp only [a]
    rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hqa_dvd_s : q₀ ^ a ∣ P.s := by
    rcases ha_cases with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      exact (hq₀_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hqa_dvd_h : q₀ ^ a ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left hqa_dvd_s _
  have hqa_dvd_A : q₀ ^ a ∣ A₀ := pow_dvd_pow q₀ (by omega)
  have hqa_dvd_C : q₀ ^ a ∣ C₀ := dvd_mul_of_dvd_right hqa_dvd_h _
  have hqa_dvd_B : q₀ ^ a ∣ B₀ := (Nat.dvd_add_right hqa_dvd_A).mp (hsum₀ ▸ hqa_dvd_C)
  set s' : ℕ := P.s / q₀ ^ a
  have hs'_mul : q₀ ^ a * s' = P.s := Nat.mul_div_cancel' hqa_dvd_s
  have hs'_pos : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | hp
    · rw [h0, mul_zero] at hs'_mul; have := P.hs_pos; omega
    · exact hp
  set A' : ℕ := q₀ ^ (2 * e₀ + 1 - a)
  set B' : ℕ := B₀ / q₀ ^ a
  set C' : ℕ := 2 * (q₀ - 1) * g * (s' * P.v ^ 2)
  have hA'_mul : q₀ ^ a * A' = A₀ := by
    dsimp only [A', A₀]; rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hB'_mul : q₀ ^ a * B' = B₀ := Nat.mul_div_cancel' hqa_dvd_B
  have hC'_mul : q₀ ^ a * C' = C₀ := by
    dsimp only [C', C₀]
    calc q₀ ^ a * (2 * (q₀ - 1) * g * (s' * P.v ^ 2))
        = 2 * (q₀ - 1) * g * ((q₀ ^ a * s') * P.v ^ 2) := by ring
      _ = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by rw [hs'_mul]
  have hA'_pos : 0 < A' := pow_pos hq₀_pr.pos _
  have hB'_pos : 0 < B' := by
    have hB0_pos : 0 < B₀ := by dsimp only [B₀]; omega
    rcases Nat.eq_zero_or_pos B' with h0 | hp
    · rw [h0, mul_zero] at hB'_mul; omega
    · exact hp
  have hsum' : A' + B' = C' := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq₀_pr.pos a)
    rw [mul_add, hA'_mul, hB'_mul, hC'_mul]; exact hsum₀
  have hcop' : Nat.Coprime A' B' := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqB' ↦ ?_).pow_left _
    have hq_succ_B : q₀ ^ (a + 1) ∣ B₀ := by
      rw [← hB'_mul, pow_succ]; exact mul_dvd_mul_left (q₀ ^ a) hqB'
    have hq_succ_A : q₀ ^ (a + 1) ∣ A₀ := pow_dvd_pow q₀ (by omega)
    have hq_succ_C : q₀ ^ (a + 1) ∣ C₀ := hsum₀ ▸ dvd_add hq_succ_A hq_succ_B
    have hcop_2qg : Nat.Coprime (q₀ ^ (a + 1)) (2 * (q₀ - 1) * g) := by
      refine (Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_).pow_left _
      · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
      · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      · refine hq₀_pr.coprime_iff_not_dvd.mpr fun hqg ↦ ?_
        have hqσ : q₀ ∣ σ 1 (q₀ ^ (2 * e₀)) := hpg ▸ dvd_mul_of_dvd_right hqg P.p
        exact hq₀_pr.not_dvd_one
          ((coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqσ)
    have hq_succ_h : q₀ ^ (a + 1) ∣ P.s * P.v ^ 2 := hcop_2qg.dvd_of_dvd_mul_left hq_succ_C
    have hle := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hq_succ_h; omega
  have hC'_gt : q₀ ^ (2 * e₀ + 1 - a) < C' := by dsimp only [A'] at hsum'; omega
  -- Every prime factor of `g`, `s'`, or `P.v` divides `P.m` and is `≠ q₀`, hence divides `M₁ * K'`.
  have hpr_m_ne_dvd_MK : ∀ r : ℕ, r.Prime → r ∣ P.m → r ≠ q₀ → r ∣ M₁ * K' := by
    intro r hr_pr hr_m hr_ne
    have hr_mem : r ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_m⟩
    by_cases he1 : P.m.factorization r = 1
    · exact dvd_mul_of_dvd_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne, hr_mem⟩, he1⟩)) K'
    · have h1 : 1 ≤ P.m.factorization r := (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp hr_m
      have hK'f := hK'_fac r hr_mem hr_ne
      exact dvd_mul_of_dvd_right ((hr_pr.dvd_iff_one_le_factorization hK'_pos.ne').mpr (by omega)) M₁
  have hq₀_ndvd_g : ¬ (q₀ ∣ g) := fun hqg ↦
    hq₀_pr.not_dvd_one ((coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (hpg ▸ dvd_mul_of_dvd_right hqg P.p))
  have hq₀_ndvd_s' : ¬ (q₀ ∣ s') := by
    intro hqs'
    have h1 : 1 ≤ s'.factorization q₀ := (hq₀_pr.dvd_iff_one_le_factorization hs'_pos.ne').mp hqs'
    have hmul : P.s.factorization q₀ = a + s'.factorization q₀ := by
      rw [← hs'_mul, Nat.factorization_mul (pow_ne_zero a hq₀_pr.ne_zero) hs'_pos.ne',
        add_apply, hq₀_pr.factorization_pow, Finsupp.single_eq_same]
    omega
  have hq₀_ndvd_v : ¬ (q₀ ∣ P.v) := by
    intro hqv
    have h1 : 1 ≤ P.v.factorization q₀ := (hq₀_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mp hqv
    omega
  have h2_dvd_pred : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  -- Sharp radical bound: `radical (A' * B' * C') ≤ q₀ * B' * (q₀ - 1) * (M₁ * K')`
  have hrad_le : radical (A' * B' * C') ≤ q₀ * B' * (q₀ - 1) * (M₁ * K') := by
    have hT_pos : 0 < q₀ * B' * (q₀ - 1) * (M₁ * K') :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_pr.pos hB'_pos) (by omega)) (Nat.mul_pos hM₁_pos hK'_pos)
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp hrd with hrAB | hrC
    · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (hrp.dvd_of_dvd_pow hrA) B') (q₀ - 1)) (M₁ * K')
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrB q₀) (q₀ - 1)) (M₁ * K')
    · rcases hrp.dvd_mul.mp hrC with hr2qg | hrs'v2
      · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
        · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) (M₁ * K')
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred _) (M₁ * K')
        · exact dvd_mul_of_dvd_right (hpr_m_ne_dvd_MK r hrp
            (hrp.dvd_of_dvd_pow (dvd_trans hrg hg_dvd_m2)) (fun h ↦ hq₀_ndvd_g (h ▸ hrg))) _
      · rcases hrp.dvd_mul.mp hrs'v2 with hrs' | hrv2
        · have hrs_m : r ∣ P.m := by
            have hrs : r ∣ P.s := dvd_trans hrs' ⟨q₀ ^ a, by rw [mul_comm, ← hs'_mul]⟩
            dsimp only [OddPerfectParams.m]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v
          exact dvd_mul_of_dvd_right (hpr_m_ne_dvd_MK r hrp hrs_m (fun h ↦ hq₀_ndvd_s' (h ▸ hrs'))) _
        · have hrv : r ∣ P.v := hrp.dvd_of_dvd_pow hrv2
          have hrv_m : r ∣ P.m := by dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_right hrv _
          exact dvd_mul_of_dvd_right (hpr_m_ne_dvd_MK r hrp hrv_m (fun h ↦ hq₀_ndvd_v (h ▸ hrv))) _
  have hrad_sharp : q₀ ^ a * radical (A' * B' * C') < q₀ ^ (e₀ + 6) := by
    have hB0_lt : B₀ < (q₀ - 1) * g := by dsimp only [B₀]; omega
    have hMK_le : M₁ * K' ≤ q₀ ^ e₀ * K' ^ 3 := by
      calc M₁ * K' ≤ (q₀ ^ e₀ * K' ^ 2) * K' := Nat.mul_le_mul_right K' hM₁_le
        _ = q₀ ^ e₀ * K' ^ 3 := by ring
    calc q₀ ^ a * radical (A' * B' * C')
        ≤ q₀ ^ a * (q₀ * B' * (q₀ - 1) * (M₁ * K')) := Nat.mul_le_mul_left _ hrad_le
      _ = q₀ * (q₀ ^ a * B') * (q₀ - 1) * (M₁ * K') := by ring
      _ = q₀ * B₀ * (q₀ - 1) * (M₁ * K') := by rw [hB'_mul]
      _ < q₀ * ((q₀ - 1) * g) * (q₀ - 1) * (M₁ * K') :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hB0_lt hq₀_pr.pos) (by omega)) (Nat.mul_pos hM₁_pos hK'_pos)
      _ ≤ q₀ * ((q₀ - 1) * g) * (q₀ - 1) * (q₀ ^ e₀ * K' ^ 3) := Nat.mul_le_mul_left _ hMK_le
      _ = q₀ * (q₀ - 1) * ((q₀ - 1) * g * K' ^ 2) * K' * q₀ ^ e₀ := by ring
      _ ≤ q₀ * q₀ * q₀ ^ 3 * q₀ * q₀ ^ e₀ := by
          have h1 : q₀ * (q₀ - 1) ≤ q₀ * q₀ := Nat.mul_le_mul_left q₀ (by omega)
          have h2 : (q₀ - 1) * g * K' ^ 2 ≤ q₀ ^ 3 := hcube.le
          have h3' : K' ≤ q₀ := hK'_lt_q₀.le
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3')
      _ = q₀ ^ (e₀ + 6) := by
          rw [show e₀ + 6 = 1 + 1 + 3 + 1 + e₀ by ring, pow_add, pow_add, pow_add, pow_add, pow_one]
  -- Sharp `ω` bound: `(A' * B' * C').primeFactors ⊆ n.primeFactors ∪ (B' * (q₀ - 1)).primeFactors`
  have hBpred_pos : 0 < B' * (q₀ - 1) := Nat.mul_pos hB'_pos (by omega)
  have hBpred_lt : B' * (q₀ - 1) < q₀ ^ 4 := by
    have hB'_le_B0 : B' ≤ B₀ := by
      have h1 : 1 ≤ q₀ ^ a := Nat.one_le_pow a q₀ hq₀_pr.pos
      calc B' = 1 * B' := (one_mul B').symm
        _ ≤ q₀ ^ a * B' := Nat.mul_le_mul_right B' h1
        _ = B₀ := hB'_mul
    have hqg_lt : (q₀ - 1) * g < q₀ ^ 3 :=
      lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hK'_pos 2)) hcube
    calc B' * (q₀ - 1) ≤ B₀ * (q₀ - 1) := Nat.mul_le_mul_right _ hB'_le_B0
      _ < ((q₀ - 1) * g) * (q₀ - 1) := Nat.mul_lt_mul_of_pos_right (by dsimp only [B₀]; omega) (by omega)
      _ ≤ q₀ ^ 3 * q₀ := Nat.mul_le_mul hqg_lt.le (by omega)
      _ = q₀ ^ 4 := by ring
  have hω_le : omega (A' * B' * C') ≤ omega n + omega (B' * (q₀ - 1)) := by
    have hsub_pf : (A' * B' * C').primeFactors ⊆ n.primeFactors ∪ (B' * (q₀ - 1)).primeFactors := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      rw [Finset.mem_union]
      have hmem_n : r ∣ n → r ∈ n.primeFactors := fun h ↦
        (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hrp, h⟩
      have hmem_B : r ∣ B' * (q₀ - 1) → r ∈ (B' * (q₀ - 1)).primeFactors := fun h ↦
        (Nat.mem_primeFactors_of_ne_zero hBpred_pos.ne').mpr ⟨hrp, h⟩
      have hm_dvd_n : P.m ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
      rcases hrp.dvd_mul.mp hrd with hrAB | hrC
      · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
        · exact Or.inl (hmem_n (dvd_trans (hrp.dvd_of_dvd_pow hrA) hq₀_dvd_n))
        · exact Or.inr (hmem_B (dvd_mul_of_dvd_left hrB _))
      · rcases hrp.dvd_mul.mp hrC with hr2qg | hrs'v2
        · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
          · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
            · exact Or.inr (hmem_B (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _))
            · exact Or.inr (hmem_B (dvd_mul_of_dvd_right hrpred _))
          · exact Or.inl (hmem_n (dvd_trans (hrp.dvd_of_dvd_pow (dvd_trans hrg hg_dvd_m2)) hm_dvd_n))
        · rcases hrp.dvd_mul.mp hrs'v2 with hrs' | hrv2
          · have hrs : r ∣ P.s := dvd_trans hrs' ⟨q₀ ^ a, by rw [mul_comm, ← hs'_mul]⟩
            exact Or.inl (hmem_n (dvd_trans (by
              dsimp only [OddPerfectParams.m]
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v) hm_dvd_n))
          · have hrv : r ∣ P.v := hrp.dvd_of_dvd_pow hrv2
            exact Or.inl (hmem_n (dvd_trans (by
              dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_right hrv _) hm_dvd_n))
    unfold omega
    exact le_trans (Finset.card_le_card hsub_pf) (Finset.card_union_le _ _)
  exact ⟨hq₀_ge5, he₀_pos, ha_cases, hn_lt,
    ⟨A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, hω_le, hBpred_pos, hBpred_lt⟩⟩

private theorem abc_q0_pow_bound_v5n
    {q₀ e₀ a c₁ c₂ p d : ℕ} {A' B' C' : ℕ} {Kval : ℝ}
    (hq₀ : 2 ≤ q₀) (ha1 : a ≤ 1) (hp_lt_d : p < d) (hK : 0 < Kval)
    (hC_gt : q₀ ^ (2 * e₀ + 1 - a) < C')
    (hrad_lt : q₀ ^ a * radical (A' * B' * C') < q₀ ^ (e₀ + c₂))
    (hc1 : c₁ + 1 = c₂)
    (hgap : c₁ * d + c₂ * p < (d - p) * e₀)
    (habc : (C' : ℝ) < Kval * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :
    (q₀ : ℝ) ^ ((d - p) * e₀ - (c₁ * d + c₂ * p)) < Kval ^ d := by
  have hd_pos : 0 < d := by omega
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ q₀)
  have hqa_ge1 : (1 : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow a q₀ (by omega)
  have hqa_pos : (0 : ℝ) < ((q₀ ^ a : ℕ) : ℝ) := by linarith
  have hC_pos : 0 < C' := lt_trans (pow_pos (by omega) _) hC_gt
  have hrad_pos : (0 : ℝ) < (radical (A' * B' * C') : ℝ) := by
    exact Nat.cast_pos.mpr (by
      unfold radical
      exact Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hqC : (q₀ : ℝ) ^ (2 * e₀ + 1) < ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) := by
    have hnat : q₀ ^ (2 * e₀ + 1) < q₀ ^ a * C' := by
      have hexp : q₀ ^ (2 * e₀ + 1) = q₀ ^ a * q₀ ^ (2 * e₀ + 1 - a) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hexp]; exact Nat.mul_lt_mul_of_pos_left hC_gt (pow_pos (by omega) a)
    exact_mod_cast hnat
  have hrad_r : ((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) < (q₀ : ℝ) ^ (e₀ + c₂) := by
    exact_mod_cast hrad_lt
  have hqa_pow : ((q₀ ^ a : ℕ) : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) ^ (1 + (p : ℝ) / (d : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ 1 + (p : ℝ) / (d : ℝ) := by
      have : (0 : ℝ) ≤ (p : ℝ) / (d : ℝ) := by positivity
      linarith
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hqa_ge1 hexp1
  have hstep : (q₀ : ℝ) ^ (2 * e₀ + 1) < Kval * (q₀ : ℝ) ^ (((e₀ + c₂ : ℕ) : ℝ) * (1 + (p : ℝ) / (d : ℝ))) := by
    calc (q₀ : ℝ) ^ (2 * e₀ + 1)
        < ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) := hqC
      _ < ((q₀ ^ a : ℕ) : ℝ) * (Kval * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :=
          mul_lt_mul_of_pos_left habc hqa_pos
      _ = Kval * (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) := by ring
      _ ≤ Kval * (((q₀ ^ a : ℕ) : ℝ) ^ (1 + (p : ℝ) / (d : ℝ)) *
            (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqa_pow (by positivity)) hK.le
      _ = Kval * ((((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ)) ^ (1 + (p : ℝ) / (d : ℝ))) := by
          rw [← Real.mul_rpow hqa_pos.le hrad_pos.le]
      _ < Kval * (((q₀ : ℝ) ^ (e₀ + c₂)) ^ (1 + (p : ℝ) / (d : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hrad_r (by positivity)) hK
      _ = Kval * (q₀ : ℝ) ^ (((e₀ + c₂ : ℕ) : ℝ) * (1 + (p : ℝ) / (d : ℝ))) := by
          rw [← Real.rpow_natCast (q₀ : ℝ) (e₀ + c₂), ← Real.rpow_mul hq₀_pos.le]
  have hpow_d := pow_lt_pow_left₀ hstep (by positivity) hd_pos.ne'
  rw [← pow_mul, mul_pow, ← Real.rpow_natCast ((q₀ : ℝ) ^ _) d, ← Real.rpow_mul hq₀_pos.le] at hpow_d
  have hexp_r : (((e₀ + c₂ : ℕ) : ℝ) * (1 + (p : ℝ) / (d : ℝ))) * (d : ℝ) =
      (((e₀ + c₂) * (d + p) : ℕ) : ℝ) := by
    push_cast; field_simp [hd_pos_r.ne']
  rw [hexp_r, Real.rpow_natCast] at hpow_d
  set E : ℕ := (d - p) * e₀ - (c₁ * d + c₂ * p)
  have hexp_nat : E + (e₀ + c₂) * (d + p) = (2 * e₀ + 1) * d := by
    dsimp only [E]
    zify [show p ≤ d by omega, show c₁ * d + c₂ * p ≤ (d - p) * e₀ by omega]
    have hc1z : (c₁ : ℤ) + 1 = (c₂ : ℤ) := by exact_mod_cast hc1
    nlinarith
  rw [← hexp_nat, pow_add] at hpow_d
  exact lt_of_mul_lt_mul_right hpow_d (by positivity)

private theorem abc_q0_kill_n2200_v5n
    {q₀ e₀ e₀_min c₁ c₂ p d r s : ℕ} {Kval : ℝ}
    (hq₀ : 2 ≤ q₀) (he_ge : e₀_min ≤ e₀) (hp_lt_d : p < d) (hr : 0 < r) (hK : 0 < Kval)
    (hgap0 : c₁ * d + c₂ * p < (d - p) * e₀_min)
    (hn_gt : (10 : ℝ) ^ 2200 < 4 * (q₀ : ℝ) ^ (6 * e₀ + 8))
    (hq_bd : (q₀ : ℝ) ^ ((d - p) * e₀ - (c₁ * d + c₂ * p)) < Kval ^ d)
    (hKr : Kval ^ r ≤ (10 : ℝ) ^ s)
    (hnum : 33 * s * d * (6 * e₀_min + 8) ≤ 72580 * ((d - p) * e₀_min - (c₁ * d + c₂ * p)) * r) :
    False := by
  set E₀ : ℕ := (d - p) * e₀_min - (c₁ * d + c₂ * p)
  set E : ℕ := (d - p) * e₀ - (c₁ * d + c₂ * p)
  have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; omega
  have hmono : E₀ * (6 * e₀ + 8) ≤ (6 * e₀_min + 8) * E := by
    have hE_eq : E = E₀ + (d - p) * (e₀ - e₀_min) := by
      dsimp only [E, E₀]
      zify [show p ≤ d by omega, show e₀_min ≤ e₀ by omega,
        show c₁ * d + c₂ * p ≤ (d - p) * e₀_min by omega,
        show c₁ * d + c₂ * p ≤ (d - p) * e₀ by nlinarith]
      ring
    have hE₀_le : E₀ ≤ (d - p) * e₀_min := by dsimp only [E₀]; omega
    have h6_le : 6 * E₀ ≤ (6 * e₀_min + 8) * (d - p) := by nlinarith
    have hsplit : 6 * e₀ + 8 = (6 * e₀_min + 8) + 6 * (e₀ - e₀_min) := by omega
    have hmul : E₀ * (6 * (e₀ - e₀_min)) ≤ (6 * e₀_min + 8) * ((d - p) * (e₀ - e₀_min)) := by
      calc E₀ * (6 * (e₀ - e₀_min)) = (6 * E₀) * (e₀ - e₀_min) := by ring
        _ ≤ ((6 * e₀_min + 8) * (d - p)) * (e₀ - e₀_min) := Nat.mul_le_mul_right _ h6_le
        _ = (6 * e₀_min + 8) * ((d - p) * (e₀ - e₀_min)) := by ring
    calc E₀ * (6 * e₀ + 8)
        = E₀ * ((6 * e₀_min + 8) + 6 * (e₀ - e₀_min)) := by rw [hsplit]
      _ = (6 * e₀_min + 8) * E₀ + E₀ * (6 * (e₀ - e₀_min)) := by ring
      _ ≤ (6 * e₀_min + 8) * E₀ + (6 * e₀_min + 8) * ((d - p) * (e₀ - e₀_min)) :=
          Nat.add_le_add_left hmul _
      _ = (6 * e₀_min + 8) * (E₀ + (d - p) * (e₀ - e₀_min)) := (mul_add _ _ _).symm
      _ = (6 * e₀_min + 8) * E := by rw [← hE_eq]
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ q₀)
  have h4_33 : (4 : ℝ) ^ 33 ≤ (10 : ℝ) ^ 20 := by norm_num
  have hpow_ne : 33 * E₀ * r ≠ 0 := by positivity
  have hL : (10 : ℝ) ^ (72600 * E₀ * r) <
      (10 : ℝ) ^ (20 * E₀ * r + 33 * s * d * (6 * e₀_min + 8)) := by
    have hraise := pow_lt_pow_left₀ hn_gt (by positivity) hpow_ne
    rw [← pow_mul, mul_pow, ← pow_mul] at hraise
    have h4_bd : (4 : ℝ) ^ (33 * E₀ * r) ≤ (10 : ℝ) ^ (20 * E₀ * r) := by
      calc (4 : ℝ) ^ (33 * E₀ * r) = ((4 : ℝ) ^ 33) ^ (E₀ * r) := by rw [← pow_mul]; congr 1; ring
        _ ≤ ((10 : ℝ) ^ 20) ^ (E₀ * r) := pow_le_pow_left₀ (by positivity) h4_33 _
        _ = (10 : ℝ) ^ (20 * E₀ * r) := by rw [← pow_mul]; congr 1; ring
    have hq_raise : (q₀ : ℝ) ^ ((6 * e₀ + 8) * (33 * E₀ * r)) <
        (10 : ℝ) ^ (33 * s * d * (6 * e₀_min + 8)) := by
      have hexp_le : (6 * e₀ + 8) * (33 * E₀ * r) ≤ E * (33 * r * (6 * e₀_min + 8)) := by
        calc (6 * e₀ + 8) * (33 * E₀ * r) = (E₀ * (6 * e₀ + 8)) * (33 * r) := by ring
          _ ≤ ((6 * e₀_min + 8) * E) * (33 * r) := Nat.mul_le_mul_right _ hmono
          _ = E * (33 * r * (6 * e₀_min + 8)) := by ring
      have hpos_m : 33 * r * (6 * e₀_min + 8) ≠ 0 := by positivity
      calc (q₀ : ℝ) ^ ((6 * e₀ + 8) * (33 * E₀ * r))
          ≤ (q₀ : ℝ) ^ (E * (33 * r * (6 * e₀_min + 8))) := pow_le_pow_right₀ hq₀_ge1 hexp_le
        _ = ((q₀ : ℝ) ^ E) ^ (33 * r * (6 * e₀_min + 8)) := by rw [← pow_mul]
        _ < (Kval ^ d) ^ (33 * r * (6 * e₀_min + 8)) := pow_lt_pow_left₀ hq_bd (by positivity) hpos_m
        _ = (Kval ^ r) ^ (33 * d * (6 * e₀_min + 8)) := by
            rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ ((10 : ℝ) ^ s) ^ (33 * d * (6 * e₀_min + 8)) :=
            pow_le_pow_left₀ (by positivity) hKr _
        _ = (10 : ℝ) ^ (33 * s * d * (6 * e₀_min + 8)) := by rw [← pow_mul]; congr 1; ring
    calc (10 : ℝ) ^ (72600 * E₀ * r)
        = (10 : ℝ) ^ (2200 * (33 * E₀ * r)) := by congr 1; ring
      _ < (4 : ℝ) ^ (33 * E₀ * r) * (q₀ : ℝ) ^ ((6 * e₀ + 8) * (33 * E₀ * r)) := hraise
      _ ≤ (10 : ℝ) ^ (20 * E₀ * r) * (q₀ : ℝ) ^ ((6 * e₀ + 8) * (33 * E₀ * r)) :=
          mul_le_mul_of_nonneg_right h4_bd (by positivity)
      _ < (10 : ℝ) ^ (20 * E₀ * r) * (10 : ℝ) ^ (33 * s * d * (6 * e₀_min + 8)) :=
          mul_lt_mul_of_pos_left hq_raise (by positivity)
      _ = (10 : ℝ) ^ (20 * E₀ * r + 33 * s * d * (6 * e₀_min + 8)) := (pow_add _ _ _).symm
  have hle_exp : 20 * E₀ * r + 33 * s * d * (6 * e₀_min + 8) ≤ 72600 * E₀ * r := by
    have hnum' : 33 * s * d * (6 * e₀_min + 8) ≤ 72580 * E₀ * r := hnum
    have hsplit : 20 * E₀ * r + 72580 * E₀ * r = 72600 * E₀ * r := by ring
    omega
  have hle : (10 : ℝ) ^ (20 * E₀ * r + 33 * s * d * (6 * e₀_min + 8)) ≤
      (10 : ℝ) ^ (72600 * E₀ * r) :=
    pow_le_pow_right₀ (by norm_num) hle_exp
  exact not_lt_of_ge hle hL

private theorem abc_q0_kill_p60_v5n
    {q₀ e₀ e₀_min p d r s : ℕ} {Kval : ℝ}
    (hq₀ : 2 ≤ q₀) (he_ge : e₀_min ≤ e₀) (hp_lt_d : p < d) (hr : 0 < r) (hK : 0 < Kval)
    (hgap0 : 2 * d + 3 * p < (d - p) * e₀_min)
    (hp_gt : 2 * (10 : ℝ) ^ 60 < 3 * (q₀ : ℝ) ^ (2 * e₀))
    (hq_bd : (q₀ : ℝ) ^ ((d - p) * e₀ - (2 * d + 3 * p)) < Kval ^ d)
    (hKr : Kval ^ r ≤ (10 : ℝ) ^ s)
    (hnum : 34 * e₀_min * d * s ≤ 1017 * ((d - p) * e₀_min - (2 * d + 3 * p)) * r) :
    False := by
  set E₀ : ℕ := (d - p) * e₀_min - (2 * d + 3 * p)
  set E : ℕ := (d - p) * e₀ - (2 * d + 3 * p)
  have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; omega
  have hmono : E₀ * e₀ ≤ e₀_min * E := by
    have hE_eq : E = E₀ + (d - p) * (e₀ - e₀_min) := by
      dsimp only [E, E₀]
      zify [show p ≤ d by omega, show e₀_min ≤ e₀ by omega,
        show 2 * d + 3 * p ≤ (d - p) * e₀_min by omega,
        show 2 * d + 3 * p ≤ (d - p) * e₀ by nlinarith]
      ring
    have hE₀_le : E₀ ≤ (d - p) * e₀_min := by dsimp only [E₀]; omega
    have hsplit : e₀ = e₀_min + (e₀ - e₀_min) := by omega
    rw [hsplit, hE_eq, mul_add, mul_add]
    have hmul : E₀ * (e₀ - e₀_min) ≤ e₀_min * ((d - p) * (e₀ - e₀_min)) := by
      calc E₀ * (e₀ - e₀_min) ≤ ((d - p) * e₀_min) * (e₀ - e₀_min) := Nat.mul_le_mul_right _ hE₀_le
        _ = e₀_min * ((d - p) * (e₀ - e₀_min)) := by ring
    rw [mul_comm E₀ e₀_min]
    exact Nat.add_le_add_left hmul _
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ q₀)
  have h3_17 : (3 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 3 * (2 : ℝ) ^ 17 := by norm_num
  have hpow_ne : 17 * E₀ * r ≠ 0 := by positivity
  have hraise := pow_lt_pow_left₀ hp_gt (by positivity) hpow_ne
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hraise
  have h3_bd : (3 : ℝ) ^ (17 * E₀ * r) ≤ (10 : ℝ) ^ (3 * E₀ * r) * (2 : ℝ) ^ (17 * E₀ * r) := by
    calc (3 : ℝ) ^ (17 * E₀ * r) = ((3 : ℝ) ^ 17) ^ (E₀ * r) := by rw [← pow_mul]; congr 1; ring
      _ ≤ ((10 : ℝ) ^ 3 * (2 : ℝ) ^ 17) ^ (E₀ * r) := pow_le_pow_left₀ (by positivity) h3_17 _
      _ = (10 : ℝ) ^ (3 * E₀ * r) * (2 : ℝ) ^ (17 * E₀ * r) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2 <;> ring
  have hq_raise : (q₀ : ℝ) ^ (2 * e₀ * (17 * E₀ * r)) < (10 : ℝ) ^ (34 * e₀_min * d * s) := by
    have hexp_le : 2 * e₀ * (17 * E₀ * r) ≤ E * (34 * e₀_min * r) := by
      calc 2 * e₀ * (17 * E₀ * r) = (E₀ * e₀) * (34 * r) := by ring
        _ ≤ (e₀_min * E) * (34 * r) := Nat.mul_le_mul_right _ hmono
        _ = E * (34 * e₀_min * r) := by ring
    have he0_pos : 0 < e₀_min := by
      rcases Nat.eq_zero_or_pos e₀_min with h0 | hp
      · rw [h0, mul_zero] at hgap0; omega
      · exact hp
    have hpos_m : 34 * e₀_min * r ≠ 0 := by positivity
    calc (q₀ : ℝ) ^ (2 * e₀ * (17 * E₀ * r))
        ≤ (q₀ : ℝ) ^ (E * (34 * e₀_min * r)) := pow_le_pow_right₀ hq₀_ge1 hexp_le
      _ = ((q₀ : ℝ) ^ E) ^ (34 * e₀_min * r) := by rw [← pow_mul]
      _ < (Kval ^ d) ^ (34 * e₀_min * r) := pow_lt_pow_left₀ hq_bd (by positivity) hpos_m
      _ = (Kval ^ r) ^ (34 * e₀_min * d) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ ((10 : ℝ) ^ s) ^ (34 * e₀_min * d) := pow_le_pow_left₀ (by positivity) hKr _
      _ = (10 : ℝ) ^ (34 * e₀_min * d * s) := by rw [← pow_mul]; congr 1; ring
  have hcomb : (2 : ℝ) ^ (17 * E₀ * r) * (10 : ℝ) ^ (1020 * E₀ * r) <
      (2 : ℝ) ^ (17 * E₀ * r) * (10 : ℝ) ^ (3 * E₀ * r + 34 * e₀_min * d * s) := by
    calc (2 : ℝ) ^ (17 * E₀ * r) * (10 : ℝ) ^ (1020 * E₀ * r)
        = (2 : ℝ) ^ (17 * E₀ * r) * (10 : ℝ) ^ (60 * (17 * E₀ * r)) := by congr 2; ring
      _ < (3 : ℝ) ^ (17 * E₀ * r) * (q₀ : ℝ) ^ (2 * e₀ * (17 * E₀ * r)) := hraise
      _ ≤ ((10 : ℝ) ^ (3 * E₀ * r) * (2 : ℝ) ^ (17 * E₀ * r)) * (q₀ : ℝ) ^ (2 * e₀ * (17 * E₀ * r)) :=
          mul_le_mul_of_nonneg_right h3_bd (by positivity)
      _ < ((10 : ℝ) ^ (3 * E₀ * r) * (2 : ℝ) ^ (17 * E₀ * r)) * (10 : ℝ) ^ (34 * e₀_min * d * s) :=
          mul_lt_mul_of_pos_left hq_raise (by positivity)
      _ = (2 : ℝ) ^ (17 * E₀ * r) * ((10 : ℝ) ^ (3 * E₀ * r) * (10 : ℝ) ^ (34 * e₀_min * d * s)) := by
          ring
      _ = (2 : ℝ) ^ (17 * E₀ * r) * (10 : ℝ) ^ (3 * E₀ * r + 34 * e₀_min * d * s) := by
          rw [← pow_add]
  have hlt := lt_of_mul_lt_mul_left hcomb (by positivity)
  have hle_exp : 3 * E₀ * r + 34 * e₀_min * d * s ≤ 1020 * E₀ * r := by
    have hnum' : 34 * e₀_min * d * s ≤ 1017 * E₀ * r := hnum
    have hsplit : 3 * E₀ * r + 1017 * E₀ * r = 1020 * E₀ * r := by ring
    omega
  have hle : (10 : ℝ) ^ (3 * E₀ * r + 34 * e₀_min * d * s) ≤ (10 : ℝ) ^ (1020 * E₀ * r) :=
    pow_le_pow_right₀ (by norm_num) hle_exp
  exact not_lt_of_ge hle hlt

/-- **Block 5 (Theorem 5.1 — `V5S-4A`, 100% NON-VACUOUS ALL-`q₀` incl. `q₀ % 3 = 1`)**:
Absorbing `g, s', P.v` simultaneously into `M₁ * K'` yields `q₀ ^ a * rad(A'B'C') < q₀ ^ (e₀ + 6)`
across ALL `q₀` (`3 ∤ n`), giving 16 direct `→ False` impossibilities under Baker (`ε = 1/2`
certified `20381853` and Oracle-3 repaired `ε = 5/12` certified `31 * 10 ^ 26`) and `EffectiveABC`
coupled with `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem not_three_dvd_all_q0_tier_C_baker_and_abc_impossible
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    -- (i) Baker ε = 1/2 (20381853) & REPAIRED ε = 5/12 (31*10^26):
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ((17 ≤ e₀ ∧ C ≤ 480) ∨ (18 ≤ e₀ ∧ C ≤ 10 ^ 11) ∨ (20 ≤ e₀ ∧ C ≤ 10 ^ 27) ∨
       (23 ≤ e₀ ∧ C ≤ 10 ^ 45) ∨ (29 ≤ e₀ ∧ C ≤ 10 ^ 71) ∨
       (15 ≤ e₀ ∧ C ≤ 3) ∨ (16 ≤ e₀ ∧ C ≤ 10 ^ 11) ∨ (18 ≤ e₀ ∧ C ≤ 10 ^ 29)) → False) ∧
    -- (ii) EffectiveABC:
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
      ((6 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 24) ∨ (7 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 64) ∨
       (8 ≤ e₀ ∧ (K (1 / 6) ≤ 10 ^ 26 ∨ K (1 / 24) ≤ 10 ^ 94)) ∨
       (9 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 53) ∨ (12 ≤ e₀ ∧ K (1 / 3) ≤ 10 ^ 27) ∨
       (15 ≤ e₀ ∧ K (1 / 3) ≤ 10 ^ 67) ∨ (18 ≤ e₀ ∧ K (1 / 2) ≤ 10 ^ 18)) → False) := by
  intro e₀
  obtain ⟨hq₀_ge5, _, ha_cases, hn_lt,
    ⟨A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, _, _, _⟩⟩ :=
    not_three_dvd_tier_C_sharp_triple_v5n hodd hperf h3 P hα1 hq₀ hp_dvd htierC
  have ha_le1 : (P.s * P.v ^ 2).factorization q₀ ≤ 1 := by rcases ha_cases with h | h <;> omega
  have hn_gt_r : (10 : ℝ) ^ 2200 < 4 * (q₀ : ℝ) ^ (6 * e₀ + 8) := by
    have hnat : 10 ^ 2200 < 4 * q₀ ^ (6 * e₀ + 8) := lt_trans (hORu n hodd hperf).1 hn_lt
    have hcast : ((10 ^ 2200 : ℕ) : ℝ) < ((4 * q₀ ^ (6 * e₀ + 8) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  constructor
  · intro C hC hBaker hcases
    have habc_half : (C' : ℝ) < (20381853 * C) * (radical (A' * B' * C') : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ)) := by
      have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_quarter_quarter_cert.2 hBaker
        hA'_pos hB'_pos hsum' hcop'
      simpa only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] using h
    have habc_512 : (C' : ℝ) < (31 * 10 ^ 26 * C) *
        (radical (A' * B' * C') : ℝ) ^ (1 + (5 : ℝ) / (12 : ℝ)) := by
      have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 6)
        (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_sixth_quarter_cert hBaker
        hA'_pos hB'_pos hsum' hcop'
      simpa only [show (1 / 6 : ℝ) + 1 / 4 = 5 / 12 by norm_num] using h
    have hkill_half : ∀ (e₀_min r s : ℕ), e₀_min ≤ e₀ → 16 < e₀_min → 0 < r →
        (20381853 * C) ^ r ≤ (10 : ℝ) ^ s →
        33 * s * 2 * (6 * e₀_min + 8) ≤ 72580 * (e₀_min - 16) * r → False := by
      intro e₀_min r s he_ge h16 hr hKr hnum
      have hq_bd := abc_q0_pow_bound_v5n (Kval := 20381853 * C) (c₁ := 5) (c₂ := 6) (p := 1) (d := 2)
        (by omega) ha_le1 (by decide) (by positivity) hC'_gt hrad_sharp rfl (by omega)
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using habc_half)
      exact abc_q0_kill_n2200_v5n (c₁ := 5) (c₂ := 6) (p := 1) (d := 2) (e₀_min := e₀_min)
        (r := r) (s := s) (by omega) he_ge (by decide) hr (by positivity) (by omega) hn_gt_r
        hq_bd hKr (by simpa only [show (2 - 1) * e₀_min - (5 * 2 + 6 * 1) = e₀_min - 16 by omega] using hnum)
    have hkill_512 : ∀ (e₀_min r s : ℕ), e₀_min ≤ e₀ → 12 < e₀_min → 0 < r →
        (31 * 10 ^ 26 * C) ^ r ≤ (10 : ℝ) ^ s →
        33 * s * 12 * (6 * e₀_min + 8) ≤ 72580 * (7 * e₀_min - 90) * r → False := by
      intro e₀_min r s he_ge h12 hr hKr hnum
      have hq_bd := abc_q0_pow_bound_v5n (Kval := 31 * 10 ^ 26 * C) (c₁ := 5) (c₂ := 6) (p := 5) (d := 12)
        (by omega) ha_le1 (by decide) (by positivity) hC'_gt hrad_sharp rfl (by omega)
        (by simpa only [Nat.cast_ofNat] using habc_512)
      exact abc_q0_kill_n2200_v5n (c₁ := 5) (c₂ := 6) (p := 5) (d := 12) (e₀_min := e₀_min)
        (r := r) (s := s) (by omega) he_ge (by decide) hr (by positivity) (by omega) hn_gt_r
        hq_bd hKr (by simpa only [show (12 - 5) * e₀_min - (5 * 12 + 6 * 5) = 7 * e₀_min - 90 by omega] using hnum)
    have h203_3 : (20381853 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 22 := by norm_num
    have h31_2 : (31 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 3 := by norm_num
    have hKr_half_pow : ∀ kC : ℕ, C ≤ (10 : ℝ) ^ kC → (20381853 * C) ^ 3 ≤ (10 : ℝ) ^ (22 + 3 * kC) := by
      intro kC hCk
      calc (20381853 * C) ^ 3 = (20381853 : ℝ) ^ 3 * C ^ 3 := mul_pow _ _ 3
        _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ kC) ^ 3 :=
            mul_le_mul h203_3 (pow_le_pow_left₀ hC.le hCk 3) (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (22 + 3 * kC) := by rw [← pow_mul, ← pow_add, mul_comm kC 3]
    have hKr_512_pow : ∀ kC : ℕ, C ≤ (10 : ℝ) ^ kC →
        (31 * 10 ^ 26 * C) ^ 2 ≤ (10 : ℝ) ^ (55 + 2 * kC) := by
      intro kC hCk
      calc (31 * 10 ^ 26 * C) ^ 2 = (31 : ℝ) ^ 2 * ((10 : ℝ) ^ 26) ^ 2 * C ^ 2 := by ring
        _ ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ 52 * ((10 : ℝ) ^ kC) ^ 2 := by
            rw [← pow_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h31_2 (by positivity))
              (pow_le_pow_left₀ hC.le hCk 2) (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (55 + 2 * kC) := by rw [← pow_mul, ← pow_add, ← pow_add, mul_comm kC 2]
    rcases hcases with ⟨h17, hC480⟩ | ⟨h18, hC11⟩ | ⟨h20, hC27⟩ | ⟨h23, hC45⟩ | ⟨h29, hC71⟩ |
      ⟨h15, hC3⟩ | ⟨h16, hC11⟩ | ⟨h18, hC29⟩
    · have h10 : (20381853 * 480 : ℝ) ^ 10 ≤ 804 * (10 : ℝ) ^ 97 := by norm_num
      have h804 : (804 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 32 := by norm_num
      have hKr110 : (20381853 * C) ^ 110 ≤ (10 : ℝ) ^ 1099 := by
        calc (20381853 * C) ^ 110 ≤ (20381853 * 480 : ℝ) ^ 110 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 110
          _ = ((20381853 * 480 : ℝ) ^ 10) ^ 11 := by rw [← pow_mul]
          _ ≤ (804 * (10 : ℝ) ^ 97) ^ 11 := pow_le_pow_left₀ (by positivity) h10 11
          _ = (804 : ℝ) ^ 11 * ((10 : ℝ) ^ 97) ^ 11 := mul_pow _ _ 11
          _ ≤ (10 : ℝ) ^ 32 * (10 : ℝ) ^ 1067 := by
              rw [← pow_mul]
              exact mul_le_mul_of_nonneg_right h804 (by positivity)
          _ = (10 : ℝ) ^ 1099 := (pow_add _ _ _).symm
      exact hkill_half 17 110 1099 h17 (by decide) (by decide) hKr110 (by decide)
    · exact hkill_half 18 3 55 h18 (by decide) (by decide) (hKr_half_pow 11 hC11) (by decide)
    · exact hkill_half 20 3 103 h20 (by decide) (by decide) (hKr_half_pow 27 hC27) (by decide)
    · exact hkill_half 23 3 157 h23 (by decide) (by decide) (hKr_half_pow 45 hC45) (by decide)
    · exact hkill_half 29 3 235 h29 (by decide) (by decide) (hKr_half_pow 71 hC71) (by decide)
    · have h93 : (31 * 3 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 20 := by norm_num
      have hKr10 : (31 * 10 ^ 26 * C) ^ 10 ≤ (10 : ℝ) ^ 280 := by
        calc (31 * 10 ^ 26 * C) ^ 10 ≤ (31 * 10 ^ 26 * 3 : ℝ) ^ 10 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 10
          _ = (31 * 3 : ℝ) ^ 10 * ((10 : ℝ) ^ 26) ^ 10 := by ring
          _ ≤ (10 : ℝ) ^ 20 * (10 : ℝ) ^ 260 := by
              rw [← pow_mul]; exact mul_le_mul_of_nonneg_right h93 (by positivity)
          _ = (10 : ℝ) ^ 280 := (pow_add _ _ _).symm
      exact hkill_512 15 10 280 h15 (by decide) (by decide) hKr10 (by decide)
    · exact hkill_512 16 2 77 h16 (by decide) (by decide) (hKr_512_pow 11 hC11) (by decide)
    · exact hkill_512 18 2 113 h18 (by decide) (by decide) (hKr_512_pow 29 hC29) (by decide)
  · intro K hABC hcases
    have hkill_abc : ∀ (e₀_min d kK : ℕ), e₀_min ≤ e₀ → 1 < d → 5 * d + 6 < (d - 1) * e₀_min →
        K (1 / (d : ℝ)) ≤ (10 : ℝ) ^ kK →
        33 * kK * d * (6 * e₀_min + 8) ≤ 72580 * ((d - 1) * e₀_min - (5 * d + 6)) → False := by
      intro e₀_min d kK he_ge hd1 hgap hK_le hnum
      obtain ⟨hK_pos, htri⟩ := hABC (1 / (d : ℝ)) (by positivity)
      have habc := htri A' B' C' hA'_pos hB'_pos hsum' hcop'
      have hq_bd := abc_q0_pow_bound_v5n (c₁ := 5) (c₂ := 6) (p := 1) (d := d)
        (by omega) ha_le1 hd1 hK_pos hC'_gt hrad_sharp rfl (by nlinarith)
        (by simpa only [Nat.cast_one] using habc)
      exact abc_q0_kill_n2200_v5n (c₁ := 5) (c₂ := 6) (p := 1) (d := d) (e₀_min := e₀_min)
        (r := 1) (s := kK) (by omega) he_ge hd1 (by decide) hK_pos (by omega) hn_gt_r hq_bd
        (by simpa only [pow_one] using hK_le) (by simpa only [mul_one] using hnum)
    rcases hcases with ⟨h6, hK⟩ | ⟨h7, hK⟩ | ⟨h8, hK | hK⟩ | ⟨h9, hK⟩ | ⟨h12, hK⟩ |
      ⟨h15, hK⟩ | ⟨h18, hK⟩
    · exact hkill_abc 6 24 24 h6 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 7 24 64 h7 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 8 6 26 h8 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 8 24 94 h8 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 9 6 53 h9 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 12 3 27 h12 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 15 3 67 h15 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
    · exact hkill_abc 18 2 18 h18 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)

/-- **Block 5 (Theorem 5.2 — Direct Baker `ω(n) ≤ 87` on `3 ∤ n`, ALL `q₀` incl. `q₀ % 3 = 1`)**:
Using `omega (A' * B' * C') ≤ omega n + omega (B' * (q₀ - 1))` (`2 ∣ q₀ - 1`),
`pow_eight_omega_sq_le_cert`, and our sharp `q₀ ^ a * rad(A'B'C') < q₀ ^ (e₀ + 6)` bound,
kills all 5 regimes `(e₀ ≥ 30, ω ≤ 14)` through `(e₀ ≥ 100, ω ≤ 87)` directly at `C ≤ 6 / 5`. -/
theorem not_three_dvd_q0_mod3_eq1_direct_baker_omega_le_87_impossible
    {C : ℝ} (hC_pos : 0 < C) (hC_le : C ≤ 6 / 5)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    ((30 ≤ e₀ ∧ omega n ≤ 14) ∨ (35 ≤ e₀ ∧ omega n ≤ 29) ∨
     (40 ≤ e₀ ∧ omega n ≤ 40) ∨ (60 ≤ e₀ ∧ omega n ≤ 66) ∨
     (100 ≤ e₀ ∧ omega n ≤ 87)) → False := by
  intro e₀ hcases
  obtain ⟨hq₀_ge5, _, ha_cases, hn_lt,
    ⟨A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, hω_le, hBpred_pos, hBpred_lt⟩⟩ :=
    not_three_dvd_tier_C_sharp_triple_v5n hodd hperf h3 P hα1 hq₀ hp_dvd htierC
  set a : ℕ := (P.s * P.v ^ 2).factorization q₀
  have ha_le1 : a ≤ 1 := by rcases ha_cases with h | h <;> omega
  have he₀_30 : 30 ≤ e₀ := by rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hqa_ge1 : (1 : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow a q₀ (by omega)
  have hqa_pos : (0 : ℝ) < ((q₀ ^ a : ℕ) : ℝ) := by linarith
  have hABC_pos : 0 < A' * B' * C' := Nat.mul_pos (Nat.mul_pos hA'_pos hB'_pos) (by omega)
  have hrad_pos : (0 : ℝ) < (radical (A' * B' * C') : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self hABC_pos.ne').2
  -- Baker at `ε = 1 / 8`: `(C' : ℝ) < C * 8 ^ ω(A'B'C') * rad(A'B'C') ^ (9/8)`
  have habc := hBaker (1 / 8) (by norm_num) A' B' C' hA'_pos hB'_pos hsum' hcop'
  have h8_zpow : ((1 / 8 : ℝ) ^ (-(omega (A' * B' * C') : ℤ))) = (8 : ℝ) ^ omega (A' * B' * C') := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
  rw [h8_zpow] at habc
  have h8_ω : (8 : ℝ) ^ omega (A' * B' * C') ≤
      (8 : ℝ) ^ omega n * (8 : ℝ) ^ omega (B' * (q₀ - 1)) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hω_le
  have h8_M : (8 : ℝ) ^ omega (B' * (q₀ - 1)) < 52601 * (q₀ : ℝ) ^ 2 := by
    have hcert := pow_eight_omega_sq_le_cert hBpred_pos
    have hsq_nat : (8 ^ omega (B' * (q₀ - 1))) ^ 2 < (52601 * q₀ ^ 2) ^ 2 := by
      calc (8 ^ omega (B' * (q₀ - 1))) ^ 2
          = 8 ^ (2 * omega (B' * (q₀ - 1))) := by rw [← pow_mul, mul_comm _ 2]
        _ ≤ 52601 ^ 2 * (B' * (q₀ - 1)) := hcert
        _ < 52601 ^ 2 * q₀ ^ 4 := Nat.mul_lt_mul_of_pos_left hBpred_lt (by positivity)
        _ = (52601 * q₀ ^ 2) ^ 2 := by ring
    have hlt_nat : 8 ^ omega (B' * (q₀ - 1)) < 52601 * q₀ ^ 2 :=
      lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_nat
    exact_mod_cast hlt_nat
  have hC_M : C * (8 : ℝ) ^ omega n * 52601 ≤ (10 : ℝ) ^ (5 + omega n) := by
    have h5 : C * 52601 ≤ (10 : ℝ) ^ 5 := by linarith
    have h8_10 : (8 : ℝ) ^ omega n ≤ (10 : ℝ) ^ omega n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (omega n)
    calc C * (8 : ℝ) ^ omega n * 52601 = (C * 52601) * (8 : ℝ) ^ omega n := by ring
      _ ≤ (10 : ℝ) ^ 5 * (10 : ℝ) ^ omega n :=
          mul_le_mul h5 h8_10 (by positivity) (by positivity)
      _ = (10 : ℝ) ^ (5 + omega n) := (pow_add _ _ _).symm
  have hqC : (q₀ : ℝ) ^ (2 * e₀ + 1) < ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) := by
    have hnat : q₀ ^ (2 * e₀ + 1) < q₀ ^ a * C' := by
      have hexp : q₀ ^ (2 * e₀ + 1) = q₀ ^ a * q₀ ^ (2 * e₀ + 1 - a) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hexp]; exact Nat.mul_lt_mul_of_pos_left hC'_gt (pow_pos (by omega) a)
    exact_mod_cast hnat
  have hrad_r : ((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) < (q₀ : ℝ) ^ (e₀ + 6) := by
    exact_mod_cast hrad_sharp
  have hqa_pow : ((q₀ ^ a : ℕ) : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) ^ (1 + (1 / 8 : ℝ)) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hqa_ge1 (by norm_num : (1 : ℝ) ≤ 1 + (1 / 8 : ℝ))
  have hstep : (q₀ : ℝ) ^ (2 * e₀ + 1) <
      (10 : ℝ) ^ (5 + omega n) * (q₀ : ℝ) ^ 2 *
        (q₀ : ℝ) ^ (((e₀ + 6 : ℕ) : ℝ) * (1 + (1 / 8 : ℝ))) := by
    calc (q₀ : ℝ) ^ (2 * e₀ + 1)
        < ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) := hqC
      _ < ((q₀ ^ a : ℕ) : ℝ) * (C * (8 : ℝ) ^ omega (A' * B' * C') *
            (radical (A' * B' * C') : ℝ) ^ (1 + (1 / 8 : ℝ))) :=
          mul_lt_mul_of_pos_left habc hqa_pos
      _ ≤ ((q₀ ^ a : ℕ) : ℝ) * (C * ((8 : ℝ) ^ omega n * (8 : ℝ) ^ omega (B' * (q₀ - 1))) *
            (radical (A' * B' * C') : ℝ) ^ (1 + (1 / 8 : ℝ))) := by
          gcongr
      _ ≤ ((q₀ ^ a : ℕ) : ℝ) * (C * ((8 : ℝ) ^ omega n * (52601 * (q₀ : ℝ) ^ 2)) *
            (radical (A' * B' * C') : ℝ) ^ (1 + (1 / 8 : ℝ))) := by
          gcongr
      _ = (C * (8 : ℝ) ^ omega n * 52601) * (q₀ : ℝ) ^ 2 *
            (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) ^ (1 + (1 / 8 : ℝ))) := by ring
      _ ≤ (10 : ℝ) ^ (5 + omega n) * (q₀ : ℝ) ^ 2 *
            (((q₀ ^ a : ℕ) : ℝ) ^ (1 + (1 / 8 : ℝ)) *
              (radical (A' * B' * C') : ℝ) ^ (1 + (1 / 8 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hC_M (by positivity))
            (mul_le_mul_of_nonneg_right hqa_pow (by positivity)) (by positivity) (by positivity)
      _ = (10 : ℝ) ^ (5 + omega n) * (q₀ : ℝ) ^ 2 *
            ((((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ)) ^ (1 + (1 / 8 : ℝ))) := by
          rw [← Real.mul_rpow hqa_pos.le hrad_pos.le]
      _ < (10 : ℝ) ^ (5 + omega n) * (q₀ : ℝ) ^ 2 *
            (((q₀ : ℝ) ^ (e₀ + 6)) ^ (1 + (1 / 8 : ℝ))) :=
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (by positivity) hrad_r (by norm_num)) (by positivity)
      _ = (10 : ℝ) ^ (5 + omega n) * (q₀ : ℝ) ^ 2 *
            (q₀ : ℝ) ^ (((e₀ + 6 : ℕ) : ℝ) * (1 + (1 / 8 : ℝ))) := by
          rw [← Real.rpow_natCast (q₀ : ℝ) (e₀ + 6), ← Real.rpow_mul hq₀_pos.le]
  have hpow8 := pow_lt_pow_left₀ hstep (by positivity) (by decide : 8 ≠ 0)
  rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul,
    ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 8, ← Real.rpow_mul hq₀_pos.le] at hpow8
  have hexp8 : (((e₀ + 6 : ℕ) : ℝ) * (1 + (1 / 8 : ℝ))) * ((8 : ℕ) : ℝ) =
      ((9 * (e₀ + 6) : ℕ) : ℝ) := by push_cast; ring
  rw [hexp8, Real.rpow_natCast, mul_assoc, ← pow_add] at hpow8
  have hq_7e : (q₀ : ℝ) ^ (7 * e₀ - 62) < (10 : ℝ) ^ (8 * (5 + omega n)) := by
    have hexp_nat : (7 * e₀ - 62) + (2 * 8 + 9 * (e₀ + 6)) = (2 * e₀ + 1) * 8 := by omega
    rw [← hexp_nat, pow_add] at hpow8
    have hcomm : (10 : ℝ) ^ ((5 + omega n) * 8) * (q₀ : ℝ) ^ (2 * 8 + 9 * (e₀ + 6)) =
        (10 : ℝ) ^ (8 * (5 + omega n)) * (q₀ : ℝ) ^ (2 * 8 + 9 * (e₀ + 6)) := by
      congr 2; ring
    rw [hcomm] at hpow8
    exact lt_of_mul_lt_mul_right hpow8 (by positivity)
  have hq_lb : (10 : ℝ) ^ 2199 < (q₀ : ℝ) ^ (6 * e₀ + 8) := by
    have hnat : 10 ^ 2200 < 4 * q₀ ^ (6 * e₀ + 8) := lt_trans (hORu n hodd hperf).1 hn_lt
    have hnat2 : 10 * 10 ^ 2199 < 10 * q₀ ^ (6 * e₀ + 8) := by
      calc 10 * 10 ^ 2199 = 10 ^ 2200 := by rw [← pow_succ']
        _ < 4 * q₀ ^ (6 * e₀ + 8) := hnat
        _ ≤ 10 * q₀ ^ (6 * e₀ + 8) := Nat.mul_le_mul_right _ (by decide)
    have hlt_n := Nat.lt_of_mul_lt_mul_left hnat2
    have hcast : ((10 ^ 2199 : ℕ) : ℝ) < ((q₀ ^ (6 * e₀ + 8) : ℕ) : ℝ) := by exact_mod_cast hlt_n
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hE_pos : 0 < 7 * e₀ - 62 := by omega
  have hL : (10 : ℝ) ^ (2199 * (7 * e₀ - 62)) < (10 : ℝ) ^ (8 * (5 + omega n) * (6 * e₀ + 8)) := by
    calc (10 : ℝ) ^ (2199 * (7 * e₀ - 62))
        = ((10 : ℝ) ^ 2199) ^ (7 * e₀ - 62) := by rw [← pow_mul]
      _ < ((q₀ : ℝ) ^ (6 * e₀ + 8)) ^ (7 * e₀ - 62) :=
          pow_lt_pow_left₀ hq_lb (by positivity) hE_pos.ne'
      _ = ((q₀ : ℝ) ^ (7 * e₀ - 62)) ^ (6 * e₀ + 8) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
      _ < ((10 : ℝ) ^ (8 * (5 + omega n))) ^ (6 * e₀ + 8) :=
          pow_lt_pow_left₀ hq_7e (by positivity) (by omega)
      _ = (10 : ℝ) ^ (8 * (5 + omega n) * (6 * e₀ + 8)) := by rw [← pow_mul]
  have hlin_kill : ∀ e w e0 w0 : ℕ, 30 ≤ e0 → e0 ≤ e → w ≤ w0 →
      8 * (5 + w0) * (6 * e0 + 8) ≤ 2199 * (7 * e0 - 62) →
      48 * (5 + w0) ≤ 15393 →
      8 * (5 + w) * (6 * e + 8) ≤ 2199 * (7 * e - 62) := by
    intro e w e0 w0 h30 he hw hbase hslope
    have hstep1 : 8 * (5 + w) * (6 * e + 8) ≤ 8 * (5 + w0) * (6 * e + 8) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 (by omega))
    have hsplit_L : 8 * (5 + w0) * (6 * e + 8) =
        8 * (5 + w0) * (6 * e0 + 8) + 48 * (5 + w0) * (e - e0) := by
      zify [he]; ring
    have hsplit_R : 2199 * (7 * e - 62) = 2199 * (7 * e0 - 62) + 15393 * (e - e0) := by
      zify [he, show 62 ≤ 7 * e0 by omega, show 62 ≤ 7 * e by omega]; ring
    have hstep2 : 48 * (5 + w0) * (e - e0) ≤ 15393 * (e - e0) := Nat.mul_le_mul_right _ hslope
    omega
  have hnum : 8 * (5 + omega n) * (6 * e₀ + 8) ≤ 2199 * (7 * e₀ - 62) := by
    rcases hcases with ⟨he, hω⟩ | ⟨he, hω⟩ | ⟨he, hω⟩ | ⟨he, hω⟩ | ⟨he, hω⟩
    · exact hlin_kill e₀ (omega n) 30 14 (by decide) he hω (by decide) (by decide)
    · exact hlin_kill e₀ (omega n) 35 29 (by decide) he hω (by decide) (by decide)
    · exact hlin_kill e₀ (omega n) 40 40 (by decide) he hω (by decide) (by decide)
    · exact hlin_kill e₀ (omega n) 60 66 (by decide) he hω (by decide) (by decide)
    · exact hlin_kill e₀ (omega n) 100 87 (by decide) he hω (by decide) (by decide)
  exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hnum) hL

/-- **Block 5 (Theorem 5.3 — `V5S-4B`, Canonical `P.s = 1 ∧ g = 1` Tier C, ORACLE-3 REPAIRED)**:
Direct primitive triple `(q₀ - 2) + q₀ ^ (2 * e₀ + 1) = 2 * (q₀ - 1) * P.v ^ 2` with `P.v < q₀ ^ e₀`
gives `rad(ABC) < q₀ ^ (e₀ + 3)` and kills:
- (i) EVEN WITH `3 ∣ n` via `OchemRao2014RadicalEulerPrimeStmt` (`P.p > 10 ^ 60`);
- (ii) WITH `3 ∤ n` via `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), including the
  Oracle-3 repaired `7 ≤ e₀ ∧ C ≤ 10 ^ 9` threshold! -/
theorem canonical_s_one_g_one_tier_C_impossible
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hs1 : P.s = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_eq : P.p = σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    -- (i) EVEN WITH 3 ∣ n (via Ochem–Rao 2014b p > 10^60):
    (OchemRao2014RadicalEulerPrimeStmt → n < (radical n) ^ 2 →
      (∀ C : ℝ, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((16 ≤ e₀ ∧ C ≤ 12) ∨ (26 ≤ e₀ ∧ C ≤ 4000) ∨ (40 ≤ e₀ ∧ C ≤ 10 ^ 5)) → False) ∧
      (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
        ((6 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 18) ∨ (10 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 17)) → False)) ∧
    -- (ii) WITH 3 ∤ n (via Ochem–Rao 10^2200; e₀ ≥ 7 REPAIRED to C ≤ 10^9!):
    (¬ 3 ∣ n → n ≤ (radical n) ^ 2 → OchemRaoUpdatedLowerBoundStmt →
      (∀ C : ℝ, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((8 ≤ e₀ ∧ C ≤ 10 ^ 12) ∨ (9 ≤ e₀ ∧ C ≤ 10 ^ 28) ∨
         (11 ≤ e₀ ∧ C ≤ 10 ^ 52) ∨ (7 ≤ e₀ ∧ C ≤ 10 ^ 9)) → False) ∧
      (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
        ((3 ≤ e₀ ∧ (K (1 / 24) ≤ 10 ^ 63 ∨ K (1 / 12) ≤ 10 ^ 42)) ∨
         (4 ≤ e₀ ∧ K (1 / 6) ≤ 10 ^ 57)) → False)) := by
  intro e₀
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5n hodd hq₀_dvd_n
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hp1 : P.p + 1 = 2 * P.v ^ 2 := by
    have h := P.hsigma_p
    rw [hα1, hs1, mul_one, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hgeom : 1 + (q₀ - 1) * P.p = q₀ ^ (2 * e₀ + 1) := by
    rw [hp_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  set A : ℕ := q₀ - 2
  set B : ℕ := q₀ ^ (2 * e₀ + 1)
  set C₀ : ℕ := 2 * (q₀ - 1) * P.v ^ 2
  have hA_pos : 0 < A := by dsimp only [A]; omega
  have hB_pos : 0 < B := pow_pos hq₀_pr.pos _
  have hsum : A + B = C₀ := by
    have hsub : A + 1 = q₀ - 1 := by dsimp only [A]; omega
    calc A + B = A + (1 + (q₀ - 1) * P.p) := by rw [← hgeom]
      _ = (A + 1) + (q₀ - 1) * P.p := by ring
      _ = (q₀ - 1) + (q₀ - 1) * P.p := by rw [hsub]
      _ = (q₀ - 1) * (P.p + 1) := by ring
      _ = (q₀ - 1) * (2 * P.v ^ 2) := by rw [hp1]
      _ = C₀ := by dsimp only [C₀]; ring
  have hcop : Nat.Coprime A B := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ ?_).symm.pow_right _
    have := Nat.le_of_dvd hA_pos h
    dsimp only [A] at this; omega
  have hC₀_gt : q₀ ^ (2 * e₀ + 1 - 0) < C₀ := by
    rw [Nat.sub_zero]; dsimp only [A, B] at hsum; omega
  have hv_lt : P.v < q₀ ^ e₀ := by
    have hsq : P.v ^ 2 < (q₀ ^ e₀) ^ 2 := by
      have hmul : 2 * (q₀ - 1) * P.v ^ 2 < 2 * (q₀ - 1) * (q₀ ^ e₀) ^ 2 := by
        have hq2e_ge : 2 ≤ q₀ ^ (2 * e₀) := by
          have : 3 ^ 2 ≤ q₀ ^ (2 * e₀) :=
            le_trans (Nat.pow_le_pow_left hq₀_ge3 2) (Nat.pow_le_pow_right hq₀_pr.pos (by omega))
          omega
        have h2pred : 2 * (q₀ - 1) = q₀ + (q₀ - 2) := by omega
        calc 2 * (q₀ - 1) * P.v ^ 2 = (q₀ - 2) + q₀ ^ (2 * e₀ + 1) := hsum.symm
          _ < (q₀ - 2) * q₀ ^ (2 * e₀) + q₀ ^ (2 * e₀ + 1) := by
              have hlt1 : q₀ - 2 < (q₀ - 2) * q₀ ^ (2 * e₀) :=
                lt_mul_of_one_lt_right (by omega) (by omega)
              omega
          _ = (q₀ + (q₀ - 2)) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
          _ = 2 * (q₀ - 1) * (q₀ ^ e₀) ^ 2 := by rw [← h2pred, ← pow_mul, mul_comm e₀ 2]
      exact Nat.lt_of_mul_lt_mul_left hmul
    exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
  have hrad_lt : q₀ ^ 0 * radical (A * B * C₀) < q₀ ^ (e₀ + 3) := by
    rw [pow_zero, one_mul]
    have h2_dvd_pred : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hT_pos : 0 < (q₀ - 2) * q₀ * (q₀ - 1) * P.v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hq₀_pr.pos) (by omega)) P.hv_pos
    have hrad_le : radical (A * B * C₀) ≤ (q₀ - 2) * q₀ * (q₀ - 1) * P.v := by
      refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp hrd with hrAB | hrC
      · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrA q₀) (q₀ - 1)) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrB) _) (q₀ - 1)) P.v
      · rcases hrp.dvd_mul.mp hrC with hr2pred | hrv2
        · rcases hrp.dvd_mul.mp hr2pred with hr2 | hrpred
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred _) P.v
        · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _
    calc radical (A * B * C₀) ≤ (q₀ - 2) * q₀ * (q₀ - 1) * P.v := hrad_le
      _ < q₀ * q₀ * q₀ * q₀ ^ e₀ := by
          have h1 : (q₀ - 2) * q₀ * (q₀ - 1) ≤ q₀ * q₀ * q₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right q₀ (by omega)) (by omega)
          exact lt_of_le_of_lt (Nat.mul_le_mul_right P.v h1)
            (Nat.mul_lt_mul_of_pos_left hv_lt (by positivity))
      _ = q₀ ^ (e₀ + 3) := by
          rw [show e₀ + 3 = 1 + 1 + 1 + e₀ by ring, pow_add, pow_add, pow_add, pow_one]
  have h203_3 : (20381853 : ℝ) ^ 3 ≤ (10 : ℝ) ^ 22 := by norm_num
  have h31_2 : (31 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 3 := by norm_num
  constructor
  · -- Part (i): `3 ∣ n` allowed, via `OchemRao2014RadicalEulerPrimeStmt` (`10 ^ 60 < P.p`).
    intro hOR14 hn_lt_rad
    have hp_gt60 : 10 ^ 60 < P.p := euler_prime_gt_10_60_v5n hOR14 hodd hperf P hn_lt_rad
    have hp_q0_r : 2 * (10 : ℝ) ^ 60 < 3 * (q₀ : ℝ) ^ (2 * e₀) := by
      have h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * e₀) := by
        have hmul : (q₀ - 1) * (2 * P.p) < (q₀ - 1) * (3 * q₀ ^ (2 * e₀)) := by
          have h2q : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
          calc (q₀ - 1) * (2 * P.p) = 2 * ((q₀ - 1) * P.p) := by ring
            _ < 2 * q₀ ^ (2 * e₀ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            _ = (2 * q₀) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
            _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ h2q
            _ = (q₀ - 1) * (3 * q₀ ^ (2 * e₀)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hnat : 2 * 10 ^ 60 < 3 * q₀ ^ (2 * e₀) := lt_trans (Nat.mul_lt_mul_of_pos_left hp_gt60 (by decide)) h2p_lt
      have hcast : ((2 * 10 ^ 60 : ℕ) : ℝ) < ((3 * q₀ ^ (2 * e₀) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    constructor
    · intro C hC hBaker hcases
      have habc_half : (C₀ : ℝ) < (20381853 * C) * (radical (A * B * C₀) : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ)) := by
        have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_quarter_quarter_cert.2 hBaker
          hA_pos hB_pos hsum hcop
        simpa only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] using h
      have hkill_i : ∀ (e₀_min r s : ℕ), e₀_min ≤ e₀ → 7 < e₀_min → 0 < r →
          (20381853 * C) ^ r ≤ (10 : ℝ) ^ s →
          34 * e₀_min * 2 * s ≤ 1017 * (e₀_min - 7) * r → False := by
        intro e₀_min r s he_ge h7 hr hKr hnum
        have hq_bd := abc_q0_pow_bound_v5n (Kval := 20381853 * C) (a := 0) (c₁ := 2) (c₂ := 3)
          (p := 1) (d := 2) (by omega) (by decide) (by decide) (by positivity) hC₀_gt hrad_lt rfl
          (by omega) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using habc_half)
        exact abc_q0_kill_p60_v5n (p := 1) (d := 2) (e₀_min := e₀_min) (r := r) (s := s)
          (by omega) he_ge (by decide) hr (by positivity) (by omega) hp_q0_r hq_bd hKr
          (by simpa only [show (2 - 1) * e₀_min - (2 * 2 + 3 * 1) = e₀_min - 7 by omega] using hnum)
      rcases hcases with ⟨h16, hC12⟩ | ⟨h26, hC4000⟩ | ⟨h40, hC5⟩
      · have hKr : (20381853 * C) ^ 25 ≤ (10 : ℝ) ^ 210 := by
          calc (20381853 * C) ^ 25 ≤ (20381853 * 12 : ℝ) ^ 25 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 25
            _ ≤ (10 : ℝ) ^ 210 := by norm_num
        exact hkill_i 16 25 210 h16 (by decide) (by decide) hKr (by decide)
      · have hKr : (20381853 * C) ^ 12 ≤ (10 : ℝ) ^ 131 := by
          calc (20381853 * C) ^ 12 ≤ (20381853 * 4000 : ℝ) ^ 12 :=
                pow_le_pow_left₀ (by positivity) (by linarith) 12
            _ ≤ (10 : ℝ) ^ 131 := by norm_num
        exact hkill_i 26 12 131 h26 (by decide) (by decide) hKr (by decide)
      · have hKr : (20381853 * C) ^ 3 ≤ (10 : ℝ) ^ 37 := by
          calc (20381853 * C) ^ 3 = (20381853 : ℝ) ^ 3 * C ^ 3 := mul_pow _ _ 3
            _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ 5) ^ 3 :=
                mul_le_mul h203_3 (pow_le_pow_left₀ hC.le hC5 3) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 37 := by rw [← pow_mul, ← pow_add]
        exact hkill_i 40 3 37 h40 (by decide) (by decide) hKr (by decide)
    · intro K hABC hcases
      have hkill_i_abc : ∀ (e₀_min d kK : ℕ), e₀_min ≤ e₀ → 1 < d → 2 * d + 3 < (d - 1) * e₀_min →
          K (1 / (d : ℝ)) ≤ (10 : ℝ) ^ kK →
          34 * e₀_min * d * kK ≤ 1017 * ((d - 1) * e₀_min - (2 * d + 3)) → False := by
        intro e₀_min d kK he_ge hd1 hgap hK_le hnum
        obtain ⟨hK_pos, htri⟩ := hABC (1 / (d : ℝ)) (by positivity)
        have habc := htri A B C₀ hA_pos hB_pos hsum hcop
        have hq_bd := abc_q0_pow_bound_v5n (a := 0) (c₁ := 2) (c₂ := 3) (p := 1) (d := d)
          (by omega) (by decide) hd1 hK_pos hC₀_gt hrad_lt rfl (by nlinarith)
          (by simpa only [Nat.cast_one] using habc)
        exact abc_q0_kill_p60_v5n (p := 1) (d := d) (e₀_min := e₀_min) (r := 1) (s := kK)
          (by omega) he_ge hd1 (by decide) hK_pos (by omega) hp_q0_r hq_bd
          (by simpa only [pow_one] using hK_le) (by simpa only [mul_one] using hnum)
      rcases hcases with ⟨h6, hK⟩ | ⟨h10, hK⟩
      · exact hkill_i_abc 6 24 18 h6 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
      · exact hkill_i_abc 10 6 17 h10 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
  · -- Part (ii): `3 ∤ n`, via `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n < 4 * q₀ ^ (6 * e₀ + 8)`).
    intro h3 htierC hORu
    have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hp_eq ▸ dvd_rfl
    have hn_lt : n < 4 * q₀ ^ (6 * e₀ + 8) :=
      (not_three_dvd_tier_C_sharp_triple_v5n hodd hperf h3 P hα1 hq₀ hp_dvd htierC).2.2.2.1
    have hn_gt_r : (10 : ℝ) ^ 2200 < 4 * (q₀ : ℝ) ^ (6 * e₀ + 8) := by
      have hnat : 10 ^ 2200 < 4 * q₀ ^ (6 * e₀ + 8) := lt_trans (hORu n hodd hperf).1 hn_lt
      have hcast : ((10 ^ 2200 : ℕ) : ℝ) < ((4 * q₀ ^ (6 * e₀ + 8) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    constructor
    · intro C hC hBaker hcases
      have habc_half : (C₀ : ℝ) < (20381853 * C) * (radical (A * B * C₀) : ℝ) ^ (1 + (1 : ℝ) / (2 : ℝ)) := by
        have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_quarter_quarter_cert.2 hBaker
          hA_pos hB_pos hsum hcop
        simpa only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] using h
      have habc_512 : (C₀ : ℝ) < (31 * 10 ^ 26 * C) *
          (radical (A * B * C₀) : ℝ) ^ (1 + (5 : ℝ) / (12 : ℝ)) := by
        have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 6)
          (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_sixth_quarter_cert hBaker
          hA_pos hB_pos hsum hcop
        simpa only [show (1 / 6 : ℝ) + 1 / 4 = 5 / 12 by norm_num] using h
      have hkill_ii_half : ∀ (e₀_min kC : ℕ), e₀_min ≤ e₀ → 7 < e₀_min → C ≤ (10 : ℝ) ^ kC →
          33 * (22 + 3 * kC) * 2 * (6 * e₀_min + 8) ≤ 72580 * (e₀_min - 7) * 3 → False := by
        intro e₀_min kC he_ge h7 hCk hnum
        have hKr : (20381853 * C) ^ 3 ≤ (10 : ℝ) ^ (22 + 3 * kC) := by
          calc (20381853 * C) ^ 3 = (20381853 : ℝ) ^ 3 * C ^ 3 := mul_pow _ _ 3
            _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ kC) ^ 3 :=
                mul_le_mul h203_3 (pow_le_pow_left₀ hC.le hCk 3) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ (22 + 3 * kC) := by rw [← pow_mul, ← pow_add, mul_comm kC 3]
        have hq_bd := abc_q0_pow_bound_v5n (Kval := 20381853 * C) (a := 0) (c₁ := 2) (c₂ := 3)
          (p := 1) (d := 2) (by omega) (by decide) (by decide) (by positivity) hC₀_gt hrad_lt rfl
          (by omega) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using habc_half)
        exact abc_q0_kill_n2200_v5n (c₁ := 2) (c₂ := 3) (p := 1) (d := 2) (e₀_min := e₀_min)
          (r := 3) (s := 22 + 3 * kC) (by omega) he_ge (by decide) (by decide) (by positivity)
          (by omega) hn_gt_r hq_bd hKr
          (by simpa only [show (2 - 1) * e₀_min - (2 * 2 + 3 * 1) = e₀_min - 7 by omega] using hnum)
      rcases hcases with ⟨h8, hC12⟩ | ⟨h9, hC28⟩ | ⟨h11, hC52⟩ | ⟨h7, hC9⟩
      · exact hkill_ii_half 8 12 h8 (by decide) hC12 (by decide)
      · exact hkill_ii_half 9 28 h9 (by decide) hC28 (by decide)
      · exact hkill_ii_half 11 52 h11 (by decide) hC52 (by decide)
      · have hKr : (31 * 10 ^ 26 * C) ^ 2 ≤ (10 : ℝ) ^ 73 := by
          calc (31 * 10 ^ 26 * C) ^ 2 = (31 : ℝ) ^ 2 * ((10 : ℝ) ^ 26) ^ 2 * C ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 3 * (10 : ℝ) ^ 52 * ((10 : ℝ) ^ 9) ^ 2 := by
                rw [← pow_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_right h31_2 (by positivity))
                  (pow_le_pow_left₀ hC.le hC9 2) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 73 := by rw [← pow_mul, ← pow_add, ← pow_add]
        have hq_bd := abc_q0_pow_bound_v5n (Kval := 31 * 10 ^ 26 * C) (a := 0) (c₁ := 2) (c₂ := 3)
          (p := 5) (d := 12) (by omega) (by decide) (by decide) (by positivity) hC₀_gt hrad_lt rfl
          (by omega) (by simpa only [Nat.cast_ofNat] using habc_512)
        exact abc_q0_kill_n2200_v5n (c₁ := 2) (c₂ := 3) (p := 5) (d := 12) (e₀_min := 7)
          (r := 2) (s := 73) (by omega) h7 (by decide) (by decide) (by positivity)
          (by decide) hn_gt_r hq_bd hKr (by decide)
    · intro K hABC hcases
      have hkill_ii_abc : ∀ (e₀_min d kK : ℕ), e₀_min ≤ e₀ → 1 < d → 2 * d + 3 < (d - 1) * e₀_min →
          K (1 / (d : ℝ)) ≤ (10 : ℝ) ^ kK →
          33 * kK * d * (6 * e₀_min + 8) ≤ 72580 * ((d - 1) * e₀_min - (2 * d + 3)) → False := by
        intro e₀_min d kK he_ge hd1 hgap hK_le hnum
        obtain ⟨hK_pos, htri⟩ := hABC (1 / (d : ℝ)) (by positivity)
        have habc := htri A B C₀ hA_pos hB_pos hsum hcop
        have hq_bd := abc_q0_pow_bound_v5n (a := 0) (c₁ := 2) (c₂ := 3) (p := 1) (d := d)
          (by omega) (by decide) hd1 hK_pos hC₀_gt hrad_lt rfl (by nlinarith)
          (by simpa only [Nat.cast_one] using habc)
        exact abc_q0_kill_n2200_v5n (c₁ := 2) (c₂ := 3) (p := 1) (d := d) (e₀_min := e₀_min)
          (r := 1) (s := kK) (by omega) he_ge hd1 (by decide) hK_pos (by omega) hn_gt_r hq_bd
          (by simpa only [pow_one] using hK_le) (by simpa only [mul_one] using hnum)
      rcases hcases with ⟨h3', hK | hK⟩ | ⟨h4, hK⟩
      · exact hkill_ii_abc 3 24 63 h3' (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
      · exact hkill_ii_abc 3 12 42 h3' (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)
      · exact hkill_ii_abc 4 6 57 h4 (by decide) (by decide) (by simpa only [Nat.cast_ofNat] using hK) (by decide)

private theorem bigOmega_mul_v5n {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prod_primes_v5n (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q) = S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    unfold bigOmega; simp only [Nat.primeFactorsList_one, List.length_nil]
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs q hq).pos).ne'
    have hbo_a : bigOmega a = 1 := by
      unfold bigOmega
      simpa only [pow_one, List.length_replicate] using congrArg List.length (ha.primeFactorsList_pow 1)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      bigOmega_mul_v5n ha.ne_zero hs_ne, hbo_a, ih hs, add_comm]

/-- **Block 5 (Theorem 5.4 — `V5S-4C(i)` & Oracle-3 Repaired `V5S-4C(ii)`)**:
Zero-`abc` small `(q₀, e₀)` Tier-C exclusions under `OchemRao2014RadicalEulerPrimeStmt`
(`p > 10 ^ 60`), and exact repaired parabolic Euler-prime bounds `186 * 10 ^ 89 < P.p`
(`2 ≤ e₀ ≤ 27`) and `676 * 10 ^ 129 < P.p` (`3 ≤ e₀ ≤ 26`) for `15 ∤ n` under
`OchemRaoUpdatedLowerBoundStmt` (`2 * ω + 55 ≤ Ω ⇒ 28 ≤ Ω(K)`). -/
theorem zero_abc_small_q0_e0_and_fifteen_not_dvd_parabolic
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    (OchemRao2014RadicalEulerPrimeStmt → n < (radical n) ^ 2 →
      ((q₀ = 3 ∧ e₀ ≤ 62) ∨ (q₀ = 5 ∧ e₀ ≤ 42) ∨ (q₀ = 7 ∧ e₀ ≤ 35) ∨
       (e₀ = 2 ∧ q₀ ≤ 265 * 10 ^ 12) ∨ (e₀ = 3 ∧ q₀ ≤ 887 * 10 ^ 7)) → False) ∧
    (OchemRaoUpdatedLowerBoundStmt → ¬ 3 ∣ n → ¬ 5 ∣ n → n ≤ (radical n) ^ 2 →
      (2 ≤ e₀ → e₀ ≤ 27 → 186 * 10 ^ 89 < P.p) ∧
      (3 ≤ e₀ → e₀ ≤ 26 → 676 * 10 ^ 129 < P.p)) := by
  intro e₀
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := Nat.le_of_dvd hσ_pos hp_dvd
  have hgeom : 1 + (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ (2 * e₀ + 1) :=
    one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  constructor
  · intro hOR14 hn_lt hcases
    have hp_gt : 10 ^ 60 < P.p := euler_prime_gt_10_60_v5n hOR14 hodd hperf P hn_lt
    have hpred_p : (q₀ - 1) * 10 ^ 60 < q₀ ^ (2 * e₀ + 1) := by
      have h1 : (q₀ - 1) * 10 ^ 60 < (q₀ - 1) * P.p :=
        Nat.mul_lt_mul_of_pos_left hp_gt (by have := hq₀_pr.two_le; omega)
      have h2 : (q₀ - 1) * P.p ≤ (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_le_mul_left _ hp_le_σ
      omega
    rcases hcases with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨he2, hq_le⟩ | ⟨he3, hq_le⟩
    · have hle : 3 ^ (2 * e₀ + 1) ≤ 3 ^ 125 := Nat.pow_le_pow_right (by decide) (by omega)
      have hnum : 3 ^ 125 ≤ 2 * 10 ^ 60 := by norm_num
      omega
    · have hle : 5 ^ (2 * e₀ + 1) ≤ 5 ^ 85 := Nat.pow_le_pow_right (by decide) (by omega)
      have hnum : 5 ^ 85 ≤ 4 * 10 ^ 60 := by norm_num
      omega
    · have hle : 7 ^ (2 * e₀ + 1) ≤ 7 ^ 71 := Nat.pow_le_pow_right (by decide) (by omega)
      have hnum : 7 ^ 71 ≤ 6 * 10 ^ 60 := by norm_num
      omega
    · have hσ4 : σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
        rw [he2, sigma_one_prime_pow hq₀_pr]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hle : σ 1 (q₀ ^ (2 * e₀)) ≤ (265 * 10 ^ 12) ^ 4 + (265 * 10 ^ 12) ^ 3 +
          (265 * 10 ^ 12) ^ 2 + (265 * 10 ^ 12) + 1 := by
        rw [hσ4]
        gcongr
      have hnum : (265 * 10 ^ 12) ^ 4 + (265 * 10 ^ 12) ^ 3 +
          (265 * 10 ^ 12) ^ 2 + (265 * 10 ^ 12) + 1 ≤ 10 ^ 60 := by norm_num
      omega
    · have hσ6 : σ 1 (q₀ ^ (2 * e₀)) =
          q₀ ^ 6 + q₀ ^ 5 + q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
        rw [he3, sigma_one_prime_pow hq₀_pr]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      have hle : σ 1 (q₀ ^ (2 * e₀)) ≤ (887 * 10 ^ 7) ^ 6 + (887 * 10 ^ 7) ^ 5 +
          (887 * 10 ^ 7) ^ 4 + (887 * 10 ^ 7) ^ 3 + (887 * 10 ^ 7) ^ 2 + (887 * 10 ^ 7) + 1 := by
        rw [hσ6]
        gcongr
      have hnum : (887 * 10 ^ 7) ^ 6 + (887 * 10 ^ 7) ^ 5 +
          (887 * 10 ^ 7) ^ 4 + (887 * 10 ^ 7) ^ 3 + (887 * 10 ^ 7) ^ 2 + (887 * 10 ^ 7) + 1 ≤
          10 ^ 60 := by norm_num
      omega
  · intro hORu h3 h5 htierC
    have hnot : ¬ ((radical n) ^ 2 < n) := by omega
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    set K : ℕ := P.m / radical P.m
    have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hp
      · rw [h0, zero_mul] at hKm; omega
      · exact hp
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hbig_rad : bigOmega (radical P.m) = omega P.m :=
      bigOmega_prod_primes_v5n P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
    have hm_big : bigOmega P.m = bigOmega K + omega P.m := by
      conv_lhs => rw [← hKm]
      rw [bigOmega_mul_v5n hK_pos.ne' hrad_pos.ne', hbig_rad]
    have hm2_big : bigOmega (P.m ^ 2) = 2 * bigOmega P.m := by
      rw [sq, bigOmega_mul_v5n hm_pos.ne' hm_pos.ne']; ring
    have hbo_p : bigOmega P.p = 1 := by
      unfold bigOmega
      simpa only [pow_one, List.length_replicate] using
        congrArg List.length (P.hp_prime.primeFactorsList_pow 1)
    have hn_big : bigOmega n = 1 + 2 * bigOmega P.m := by
      conv_lhs => rw [P.hn_eq]
      rw [hα1, pow_one, bigOmega_mul_v5n P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), hbo_p, hm2_big]
    have hlin := (hORu n hodd hperf).2.2
    have hL28 : 28 ≤ bigOmega K := by omega
    have hm_gt1 : 1 < P.m := by
      have := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀)
      have := hq₀_pr.two_le; omega
    have hmf_pr : P.m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd_n : P.m.minFac ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.minFac_dvd P.m) (by decide)) _
    have hmf_odd : Odd P.m.minFac := odd_of_dvd_odd_v5n hodd hmf_dvd_n
    have hmf_ne3 : P.m.minFac ≠ 3 := fun h ↦ h3 (h ▸ hmf_dvd_n)
    have hmf_ne5 : P.m.minFac ≠ 5 := fun h ↦ h5 (h ▸ hmf_dvd_n)
    have hmf7 : 7 ≤ P.m.minFac := by
      have := hmf_pr.two_le; rcases hmf_odd with ⟨t, ht⟩; omega
    constructor
    · intro he2 he27
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd
        hL28 (by omega) hnot).2
      have hexp : 108 ≤ 2 * e₀ * (28 + 1 - e₀) := by
        have h1 : 0 ≤ ((e₀ : ℤ) - 2) * (27 - (e₀ : ℤ)) := by nlinarith
        zify [show e₀ ≤ 29 by omega]; nlinarith
      have hnum : 186 * 10 ^ 89 < 7 ^ 108 := by norm_num
      have hpow : 7 ^ 108 ≤ P.m.minFac ^ (2 * e₀ * (28 + 1 - e₀)) :=
        le_trans (Nat.pow_le_pow_left hmf7 108) (Nat.pow_le_pow_right (by omega) hexp)
      exact lt_of_lt_of_le hnum (le_trans hpow hpar.le) |> fun _ ↦ lt_of_lt_of_le hnum hpow |>.trans hpar
    · intro he3 he26
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd
        hL28 (by omega) hnot).2
      have hexp : 156 ≤ 2 * e₀ * (28 + 1 - e₀) := by
        have h1 : 0 ≤ ((e₀ : ℤ) - 3) * (26 - (e₀ : ℤ)) := by nlinarith
        zify [show e₀ ≤ 29 by omega]; nlinarith
      have hnum : 676 * 10 ^ 129 < 7 ^ 156 := by norm_num
      have hpow : 7 ^ 156 ≤ P.m.minFac ^ (2 * e₀ * (28 + 1 - e₀)) :=
        le_trans (Nat.pow_le_pow_left hmf7 156) (Nat.pow_le_pow_right (by omega) hexp)
      exact (lt_of_lt_of_le hnum hpow).trans hpar

/-- **Block 5 (Theorem 5.5 — Anti-`IMP-12` Promotion of `V5S-4C(iii)` to 100% UNCONDITIONAL)**:
ZERO `EffectiveABC`, ZERO Ochem–Rao! In Lock C `ω(d) = 3, e₀ = 3, e₂ = 2, a₂ = 0`, `q₀ ∣ P.v`
forces `g = q₀^2 - q₀ - 1`, which can NEVER equal any even power `q₂ ^ (2 * k)` for
`q₀ ≥ 5, q₂ ≥ 3, k ≥ 1` because `(2 * q₀ - 1 - 2 * q₂^k) * (2 * q₀ - 1 + 2 * q₂^k) = 5`! -/
theorem lock_c_omega3_e0_three_even_c2_q0_dvd_v_unconditional_impossible
    {q₀ q₂ k : ℕ} (hq₀ : 5 ≤ q₀) (hq₂ : 3 ≤ q₂) (hk : 1 ≤ k)
    (heq : q₀ ^ 2 - q₀ - 1 = q₂ ^ (2 * k)) :
    False := by
  have hsub1 : q₀ ≤ q₀ ^ 2 := by nlinarith
  have hsub2 : 1 ≤ q₀ ^ 2 - q₀ := by
    have : q₀ + 1 ≤ q₀ ^ 2 := by nlinarith
    omega
  have hz : (q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1 = ((q₂ : ℤ) ^ k) ^ 2 := by
    have hpow : q₂ ^ (2 * k) = (q₂ ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [hpow] at heq
    have hc : ((q₀ ^ 2 - q₀ - 1 : ℕ) : ℤ) = (((q₂ ^ k) ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq
    rw [Nat.cast_sub hsub2, Nat.cast_sub hsub1] at hc
    simpa only [Nat.cast_pow, Nat.cast_one] using hc
  set y : ℤ := (q₂ : ℤ) ^ k
  have hy3 : 3 ≤ y := by
    have hnat : 3 ≤ q₂ ^ k :=
      le_trans hq₂ (by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q₂) hk)
    change (3 : ℤ) ≤ (q₂ : ℤ) ^ k
    exact_mod_cast hnat
  have hfac : (2 * (q₀ : ℤ) - 1 - 2 * y) * (2 * (q₀ : ℤ) - 1 + 2 * y) = 5 := by
    have h1 : (2 * (q₀ : ℤ) - 1 - 2 * y) * (2 * (q₀ : ℤ) - 1 + 2 * y) =
        4 * ((q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1 - y ^ 2) + 5 := by ring
    rw [h1, hz]; ring
  have hsum_ge15 : 15 ≤ 2 * (q₀ : ℤ) - 1 + 2 * y := by omega
  rcases le_or_gt (2 * (q₀ : ℤ) - 1 - 2 * y) 0 with hle0 | hpos
  · have : (2 * (q₀ : ℤ) - 1 - 2 * y) * (2 * (q₀ : ℤ) - 1 + 2 * y) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle0 (by omega)
    omega
  · have hge1 : 1 ≤ 2 * (q₀ : ℤ) - 1 - 2 * y := by omega
    have : 15 ≤ (2 * (q₀ : ℤ) - 1 - 2 * y) * (2 * (q₀ : ℤ) - 1 + 2 * y) := by nlinarith
    omega

/-! ### Block 6 — Constant-1 Sub-Cubic Top-Prime Impossibilities (`V5S-4D`), Pure-Mathlib `ERH × Baker` & Super-Norton Tier C (`V5S-4E`), and Descartes Filter -/

private theorem nthLargestPrimeFactor_ne_euler_pow_four_lt_v5n
    {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hne : nthLargestPrimeFactor n 1 ≠ P.p) :
    (nthLargestPrimeFactor n 1) ^ 4 < n := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpf_eq : n.primeFactors = insert P.p P.m.primeFactors := (omega_and_radical_eq_of_params n P).1
  set P₁ := nthLargestPrimeFactor n 1
  have hP1_mem_n : P₁ ∈ n.primeFactors := by
    have hne_pf : n.primeFactors.Nonempty := ⟨P.p, hpf_eq ▸ Finset.mem_insert_self P.p _⟩
    set L := n.primeFactors.sort (· ≥ ·)
    have hlen : 0 < L.length := by
      rw [Finset.length_sort]; exact Finset.card_pos.mpr hne_pf
    cases hL : L with
    | nil => rw [hL] at hlen; simp only [List.length_nil, lt_self_iff_false] at hlen
    | cons a t =>
      have hP1_eq : P₁ = a := by
        dsimp only [P₁]; unfold nthLargestPrimeFactor
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
        change L.getD 0 0 = a
        rw [hL, List.getD_cons_zero]
      have haL : a ∈ L := hL ▸ List.mem_cons_self
      rw [hP1_eq]
      exact (Finset.mem_sort (· ≥ ·)).mp haL
  have hP1_m : P₁ ∈ P.m.primeFactors := by
    rw [hpf_eq] at hP1_mem_n
    exact (Finset.mem_insert.mp hP1_mem_n).resolve_left hne
  have hP1_pr : P₁.Prime := Nat.prime_of_mem_primeFactors hP1_m
  set e₁ : ℕ := P.m.factorization P₁
  have he₁_pos : 1 ≤ e₁ :=
    (hP1_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP1_m)
  have hpow_dvd_m2 : P₁ ^ (2 * e₁) ∣ P.m ^ 2 := by
    have h1 : P₁ ^ e₁ ∣ P.m := Nat.ordProj_dvd P.m P₁
    have h2 : (P₁ ^ e₁) ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd h1 2
    rwa [← pow_mul, mul_comm e₁ 2] at h2
  have hpow_dvd_n : P₁ ^ (2 * e₁) ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right hpow_dvd_m2 _
  have hσ_dvd_σm2 : σ 1 (P₁ ^ (2 * e₁)) ∣ σ 1 (P.m ^ 2) := by
    rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_pow P.m (by decide : 2 ≠ 0)]
    have hmem := Finset.dvd_prod_of_mem (fun q ↦ σ 1 (q ^ (P.m ^ 2).factorization q)) hP1_m
    have hfac : (P.m ^ 2).factorization P₁ = 2 * e₁ := by
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rwa [hfac] at hmem
  have hσm2_dvd_n : σ 1 (P.m ^ 2) ∣ n := by
    have h1 : σ 1 (P.m ^ 2) = P.p * P.index := by
      have h := P.hsigma_m; rw [hα1, pow_one] at h; dsimp only [OddPerfectParams.m, OddPerfectParams.index]
      linarith
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    conv_rhs => rw [P.hn_eq]
    rw [hα1, pow_one, h1]
    exact mul_dvd_mul_left P.p hd_dvd_m2
  have hσ_dvd_n : σ 1 (P₁ ^ (2 * e₁)) ∣ n := dvd_trans hσ_dvd_σm2 hσm2_dvd_n
  have hcop : Nat.Coprime (P₁ ^ (2 * e₁)) (σ 1 (P₁ ^ (2 * e₁))) :=
    (coprime_prime_sigma_one_prime_pow hP1_pr (2 * e₁)).pow_left _
  have hprod_dvd : P₁ ^ (2 * e₁) * σ 1 (P₁ ^ (2 * e₁)) ∣ n := hcop.mul_dvd_of_dvd_of_dvd hpow_dvd_n hσ_dvd_n
  have hle_n : P₁ ^ (2 * e₁) * σ 1 (P₁ ^ (2 * e₁)) ≤ n := Nat.le_of_dvd hperf.2 hprod_dvd
  have hge_pow : P₁ ^ 2 ≤ P₁ ^ (2 * e₁) := Nat.pow_le_pow_right hP1_pr.pos (by omega)
  have hσ_gt : P₁ ^ (2 * e₁) < σ 1 (P₁ ^ (2 * e₁)) := by
    rw [sigma_one_prime_pow hP1_pr, Finset.sum_range_succ]
    have h0 : 0 < ∑ i ∈ Finset.range (2 * e₁), P₁ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hP1_pr.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  calc P₁ ^ 4 = P₁ ^ 2 * P₁ ^ 2 := by ring
    _ ≤ P₁ ^ (2 * e₁) * P₁ ^ (2 * e₁) := Nat.mul_le_mul hge_pow hge_pow
    _ < P₁ ^ (2 * e₁) * σ 1 (P₁ ^ (2 * e₁)) := Nat.mul_lt_mul_of_pos_left hσ_gt (pow_pos hP1_pr.pos _)
    _ ≤ n := hle_n

private theorem euler_pow_ge_of_P1_pow_ge_v5n
    {n a b : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (ha : 0 < a) (h4 : b ≤ 4 * a) (hge : n ^ a ≤ (nthLargestPrimeFactor n 1) ^ b) :
    n ^ a ≤ P.p ^ b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · simpa only [pow_zero] using hge
  by_cases heq : nthLargestPrimeFactor n 1 = P.p
  · rwa [← heq]
  · exfalso
    have hlt := nthLargestPrimeFactor_ne_euler_pow_four_lt_v5n hperf P hα1 heq
    set P₁ := nthLargestPrimeFactor n 1
    have hP1_pos : 0 < P₁ := by
      rcases Nat.eq_zero_or_pos P₁ with h0 | hp
      · rw [h0, zero_pow hb_pos.ne'] at hge
        have : 0 < n ^ a := pow_pos hperf.2 a
        omega
      · exact hp
    have hL : P₁ ^ (4 * a) < n ^ a := by
      calc P₁ ^ (4 * a) = (P₁ ^ 4) ^ a := by rw [← pow_mul]
        _ < n ^ a := Nat.pow_lt_pow_left hlt ha.ne'
    have hR : P₁ ^ b ≤ P₁ ^ (4 * a) := Nat.pow_le_pow_right hP1_pos h4
    omega

/-- Tight Euler-generator `abc` master inequality dropping the redundant `2 * 2^ε` factor via
`2 ∣ q₀ - 1` (crucial for `q₀ ≤ 380` at `3/10` with our certified `BPF(1/6,1/4) ≤ 31*10^26`!):
`(P.p : ℝ) < (3 / 2) * Kval * k^ε * q₀^(2 + 3*ε) * (radical m')^(1 + ε)`. -/
private theorem abc_euler_gen_master_tight_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    {Kval ε : ℝ} (hK : 0 < Kval) (hε : 0 < ε)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < Kval * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    (P.p : ℝ) < (3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) ∧
    2 * k * P.p ^ 2 * m' ^ 2 < 3 * n ∧
    q₀ ^ (2 * e) < k * P.p ∧
    1 ≤ k ∧ 0 < m' := by
  intro e k m'
  obtain ⟨hq₀_pr, hq₀_odd, hq₀3, he1, hm_eq, hm'_pos, _, hσq_eq, hk1, _, hcop_qk,
    h2h, _, hd_eq, hm2_hd, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  set h := (P.p + 1) / 2
  set f := h.factorization q₀
  set h' := h / q₀ ^ f
  set b := 2 * e - f
  have hb1 : 1 ≤ b := hqb.1
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hf_lt : f < 2 * e := by dsimp only [b] at hb1; omega
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; omega
  have hqf_dvd_h : q₀ ^ f ∣ h := Nat.ordProj_dvd h q₀
  have hh_eq : h = q₀ ^ f * h' := (Nat.mul_div_cancel' hqf_dvd_h).symm
  have hh'_pos : 0 < h' := Nat.div_pos (Nat.le_of_dvd hh_pos hqf_dvd_h) (pow_pos hq₀_pr.pos f)
  have hcop_qh' : Nat.Coprime q₀ h' := by
    refine hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
    have hqf1 : q₀ ^ (f + 1) ∣ h := by
      rw [hh_eq, pow_succ]; exact mul_dvd_mul_left (q₀ ^ f) hdiv
    have hle : f + 1 ≤ h.factorization q₀ :=
      (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hqf1
    omega
  set t := σ 1 (m' ^ 2) / q₀ ^ b
  have hσm'_eq : σ 1 (m' ^ 2) = t * q₀ ^ b := (Nat.div_mul_cancel hqb_dvd).symm
  have hm'2_eq : m' ^ 2 = h' * k * t := by
    have hmul : q₀ ^ (2 * e) * m' ^ 2 = q₀ ^ (2 * e) * (h' * k * t) := by
      calc q₀ ^ (2 * e) * m' ^ 2 = P.m ^ 2 := by rw [hm_eq]; ring
        _ = h * (k * σ 1 (m' ^ 2)) := by rw [hm2_hd, hd_eq]
        _ = (q₀ ^ f * h') * (k * (t * q₀ ^ b)) := by rw [hh_eq, hσm'_eq]
        _ = (q₀ ^ f * q₀ ^ b) * (h' * k * t) := by ring
        _ = q₀ ^ (2 * e) * (h' * k * t) := by rw [← pow_add, show f + b = 2 * e by dsimp only [b]; omega]
    exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos (2 * e)) hmul
  set A := q₀ ^ (2 * e + 1 - f)
  set B := (k * (q₀ - 1) - 1) / q₀ ^ f
  set C := 2 * k * (q₀ - 1) * h'
  have hgeom : 1 + (q₀ - 1) * (k * P.p) = q₀ ^ (2 * e + 1) := by
    rw [← hσq_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e)
  have h2_le : 2 ≤ k * (q₀ - 1) := Nat.mul_le_mul hk1 (by omega : 2 ≤ q₀ - 1)
  change 2 * h = P.p + 1 at h2h
  have hsum_eq : q₀ ^ (2 * e + 1) + (k * (q₀ - 1) - 1) = q₀ ^ f * C := by
    have hsub : 1 + (k * (q₀ - 1) - 1) = k * (q₀ - 1) := by omega
    calc q₀ ^ (2 * e + 1) + (k * (q₀ - 1) - 1)
        = (1 + (q₀ - 1) * (k * P.p)) + (k * (q₀ - 1) - 1) := by rw [← hgeom]
      _ = k * (q₀ - 1) * P.p + (1 + (k * (q₀ - 1) - 1)) := by ring
      _ = k * (q₀ - 1) * P.p + k * (q₀ - 1) := by rw [hsub]
      _ = k * (q₀ - 1) * (P.p + 1) := by ring
      _ = k * (q₀ - 1) * (2 * (q₀ ^ f * h')) := by rw [← h2h, hh_eq]
      _ = q₀ ^ f * C := by dsimp only [C]; ring
  have hqf_dvd_sub : q₀ ^ f ∣ k * (q₀ - 1) - 1 := by
    have h1 : q₀ ^ f ∣ q₀ ^ (2 * e + 1) := Nat.pow_dvd_pow q₀ (by omega)
    exact (Nat.dvd_add_right h1).mp (hsum_eq.symm ▸ dvd_mul_right (q₀ ^ f) C)
  have hqf_B : q₀ ^ f * B = k * (q₀ - 1) - 1 := Nat.mul_div_cancel' hqf_dvd_sub
  have hA_pos : 0 < A := pow_pos hq₀_pr.pos _
  have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd (by omega) hqf_dvd_sub) (pow_pos hq₀_pr.pos f)
  have hAB_eq_C : A + B = C := by
    have hmul : q₀ ^ f * (A + B) = q₀ ^ f * C := by
      calc q₀ ^ f * (A + B) = q₀ ^ f * q₀ ^ (2 * e + 1 - f) + q₀ ^ f * B := by dsimp only [A]; ring
        _ = q₀ ^ (2 * e + 1) + (k * (q₀ - 1) - 1) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega), hqf_B]
        _ = q₀ ^ f * C := hsum_eq
    exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos f) hmul
  have hcop_qC : Nat.Coprime q₀ C := by
    have hcop2 : Nat.Coprime q₀ 2 := hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by decide) hd; omega
    have hcop_sub : Nat.Coprime q₀ (q₀ - 1) := hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd; omega
    dsimp only [C]
    exact ((hcop2.mul_right hcop_qk).mul_right hcop_sub).mul_right hcop_qh'
  have hcop_AB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd A B ∣ Nat.gcd A C :=
      Nat.dvd_gcd (Nat.gcd_dvd_left A B) (hAB_eq_C ▸ dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))
    rw [(hcop_qC.pow_left _).gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hC_lb : 2 * k * q₀ * P.p < 3 * (q₀ ^ f * C) := by
    have hqfC : q₀ ^ f * C = k * (q₀ - 1) * (P.p + 1) := by
      dsimp only [C]; rw [← h2h, hh_eq]; ring
    have h1 : k * (q₀ - 1) * P.p < q₀ ^ f * C := by
      rw [hqfC]; exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (Nat.mul_pos hk1 (by omega))
    calc 2 * k * q₀ * P.p = (2 * q₀) * (k * P.p) := by ring
      _ ≤ (3 * (q₀ - 1)) * (k * P.p) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (k * (q₀ - 1) * P.p) := by ring
      _ < 3 * (q₀ ^ f * C) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
  -- Tight radical bound (no factor `2`!): `2 ∣ q₀ - 1` and `k * h' ∣ m' ^ 2`.
  have hrad_m'_pos : 0 < radical m' := (radical_dvd_self hm'_pos.ne').2
  have h2_dvd_pred : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨u, hu⟩; exact ⟨u, by omega⟩
  have hrad_tight : q₀ ^ f * radical (A * B * C) < k * q₀ ^ 3 * radical m' := by
    have hT_pos : 0 < q₀ * B * (q₀ - 1) * radical m' :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_pr.pos hB_pos) (by omega)) hrad_m'_pos
    have hrad_ABC : radical (A * B * C) ≤ q₀ * B * (q₀ - 1) * radical m' := by
      refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      have hmem_radm' : r ∣ m' → r ∣ radical m' := fun hrm ↦ by
        unfold radical
        exact Finset.dvd_prod_of_mem _ ((Nat.mem_primeFactors_of_ne_zero hm'_pos.ne').mpr ⟨hrp, hrm⟩)
      rcases hrp.dvd_mul.mp hrd with hrAB | hrC
      · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (hrp.dvd_of_dvd_pow hrA) B) (q₀ - 1)) (radical m')
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrB q₀) (q₀ - 1)) (radical m')
      · rcases hrp.dvd_mul.mp hrC with hr2kq | hrh'
        · rcases hrp.dvd_mul.mp hr2kq with hr2k | hrpred
          · rcases hrp.dvd_mul.mp hr2k with hr2 | hrk
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) (radical m')
            · exact dvd_mul_of_dvd_right (hmem_radm' (hrp.dvd_of_dvd_pow (dvd_trans hrk
                ⟨h' * t, by rw [hm'2_eq]; ring⟩))) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred _) (radical m')
        · exact dvd_mul_of_dvd_right (hmem_radm' (hrp.dvd_of_dvd_pow (dvd_trans hrh'
            ⟨k * t, by rw [hm'2_eq]; ring⟩))) _
    have hsub_lt : (k * (q₀ - 1) - 1) * (q₀ - 1) < k * q₀ ^ 2 := by
      have h1 : k * (q₀ - 1) - 1 < k * q₀ := by
        have : k * (q₀ - 1) ≤ k * q₀ := Nat.mul_le_mul_left k (Nat.sub_le q₀ 1); omega
      calc (k * (q₀ - 1) - 1) * (q₀ - 1) < (k * q₀) * q₀ := Nat.mul_lt_mul_of_lt_of_lt h1 (by omega)
        _ = k * q₀ ^ 2 := by ring
    calc q₀ ^ f * radical (A * B * C)
        ≤ q₀ ^ f * (q₀ * B * (q₀ - 1) * radical m') := Nat.mul_le_mul_left _ hrad_ABC
      _ = q₀ * ((q₀ ^ f * B) * (q₀ - 1)) * radical m' := by ring
      _ = q₀ * ((k * (q₀ - 1) - 1) * (q₀ - 1)) * radical m' := by rw [hqf_B]
      _ < q₀ * (k * q₀ ^ 2) * radical m' :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsub_lt hq₀_pr.pos) hrad_m'_pos
      _ = k * q₀ ^ 3 * radical m' := by ring
  -- Convert single `abc` triple into tight master bound
  have htriple := habc A B C hA_pos hB_pos hAB_eq_C hcop_AB
  have hqf_pos : (0 : ℝ) < ((q₀ ^ f : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₀_pr.pos f
  have hqf_ge1 : (1 : ℝ) ≤ ((q₀ ^ f : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow f q₀ hq₀_pr.pos
  have hC_pos : 0 < C := by rw [← hAB_eq_C]; exact Nat.add_pos_left hA_pos B
  have hrad_pos : (0 : ℝ) < (radical (A * B * C) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self (Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) hC_pos).ne').2
  have hrad_m'_pos_r : (0 : ℝ) < (radical m' : ℝ) := Nat.cast_pos.mpr hrad_m'_pos
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hC_lb_r : (2 : ℝ) * (k : ℝ) * (q₀ : ℝ) * (P.p : ℝ) < 3 * (((q₀ ^ f : ℕ) : ℝ) * (C : ℝ)) := by
    have hc : ((2 * k * q₀ * P.p : ℕ) : ℝ) < ((3 * (q₀ ^ f * C) : ℕ) : ℝ) := Nat.cast_lt.mpr hC_lb
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
  have hrad_ub_r : ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) <
      (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ) := by
    have hc : ((q₀ ^ f * radical (A * B * C) : ℕ) : ℝ) < ((k * q₀ ^ 3 * radical m' : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hrad_tight
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hqf_le_pow : ((q₀ ^ f : ℕ) : ℝ) ≤ ((q₀ ^ f : ℕ) : ℝ) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hqf_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hprod_lt : ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε) <
      ((k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) := by
    calc ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε)
        ≤ ((q₀ ^ f : ℕ) : ℝ) ^ (1 + ε) * (radical (A * B * C) : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_right hqf_le_pow (Real.rpow_nonneg hrad_pos.le _)
      _ = (((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ)) ^ (1 + ε) :=
          (Real.mul_rpow hqf_pos.le hrad_pos.le).symm
      _ < ((k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) :=
          Real.rpow_lt_rpow (mul_pos hqf_pos hrad_pos).le hrad_ub_r (by linarith)
  have hexpand : ((k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) =
      ((k : ℝ) * (q₀ : ℝ)) * ((k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) := by
    rw [Real.mul_rpow (by positivity) hrad_m'_pos_r.le,
      Real.mul_rpow hk_pos_r.le (by positivity),
      Real.rpow_add hk_pos_r, Real.rpow_one,
      ← Real.rpow_natCast (q₀ : ℝ) 3, ← Real.rpow_mul hq₀_pos_r.le]
    have hq_exp : (q₀ : ℝ) * (q₀ : ℝ) ^ (2 + 3 * ε) = (q₀ : ℝ) ^ ((3 : ℕ) * (1 + ε)) := by
      have h1 : (q₀ : ℝ) ^ (1 + (2 + 3 * ε)) = (q₀ : ℝ) * (q₀ : ℝ) ^ (2 + 3 * ε) := by
        rw [Real.rpow_add hq₀_pos_r, Real.rpow_one]
      rw [← h1]; congr 1; push_cast; ring
    rw [← hq_exp]; ring
  have hp_tight : (P.p : ℝ) < (3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
    have hmain : (2 * (k : ℝ) * (q₀ : ℝ)) * (P.p : ℝ) <
        (2 * (k : ℝ) * (q₀ : ℝ)) * ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε *
          (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) := by
      calc (2 * (k : ℝ) * (q₀ : ℝ)) * (P.p : ℝ)
          < 3 * (((q₀ ^ f : ℕ) : ℝ) * (C : ℝ)) := by linarith
        _ < 3 * (((q₀ ^ f : ℕ) : ℝ) * (Kval * (radical (A * B * C) : ℝ) ^ (1 + ε))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htriple hqf_pos) (by norm_num)
        _ = 3 * Kval * (((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε)) := by ring
        _ < 3 * Kval * ((k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) :=
            mul_lt_mul_of_pos_left hprod_lt (by positivity)
        _ = (2 * (k : ℝ) * (q₀ : ℝ)) * ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε *
              (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) := by rw [hexpand]; ring
    exact lt_of_mul_lt_mul_left hmain (by positivity)
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n := by
    have h2kp : 2 * (k * P.p) < 3 * q₀ ^ (2 * e) := by
      have hmul : (q₀ - 1) * (2 * (k * P.p)) < (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by
        calc (q₀ - 1) * (2 * (k * P.p)) = 2 * ((q₀ - 1) * (k * P.p)) := by ring
          _ < 2 * q₀ ^ (2 * e + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
          _ = (2 * q₀) * q₀ ^ (2 * e) := by rw [pow_succ]; ring
          _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
          _ = (q₀ - 1) * (3 * q₀ ^ (2 * e)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    calc 2 * k * P.p ^ 2 * m' ^ 2 = (2 * (k * P.p)) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ (2 * e)) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2kp (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p ^ P.α * (q₀ ^ e * m') ^ 2) := by rw [hα1, pow_one]; ring
      _ = 3 * n := by rw [← hm_eq, ← P.hn_eq]
  have hq2e_lt : q₀ ^ (2 * e) < k * P.p := by
    rw [← hσq_eq, sigma_one_prime_pow hq₀_pr, Finset.sum_range_succ]
    have h0 : 0 < ∑ i ∈ Finset.range (2 * e), q₀ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    exact Nat.lt_add_of_pos_left h0
  exact ⟨hp_tight, h2kp2m'2, hq2e_lt, hk1, hm'_pos⟩

private theorem coprime_prod_prime_pow_v5n (S T : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint S T) (hS : ∀ q ∈ S, q.Prime) (hT : ∀ r ∈ T, r.Prime) :
    Nat.Coprime (∏ q ∈ S, q ^ f q) (∏ r ∈ T, r ^ g r) := by
  refine Nat.Coprime.prod_left fun q hq ↦ Nat.Coprime.prod_right fun r hr ↦ ?_
  have hne : q ≠ r := fun heq ↦ Finset.disjoint_left.mp hdisj hq (heq ▸ hr)
  exact ((Nat.coprime_primes (hS q hq) (hT r hr)).mpr hne).pow (f q) (g r)

private theorem sigma_one_prod_prime_pow_v5n (S : Finset ℕ) (f : ℕ → ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    σ 1 (∏ q ∈ S, q ^ f q) = ∏ q ∈ S, σ 1 (q ^ f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs_pr : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ f a) (∏ q ∈ s, q ^ f q) :=
      Nat.Coprime.prod_right fun q hq ↦
        ((Nat.coprime_primes ha_pr (hs_pr q hq)).mpr (fun h ↦ ha (h ▸ hq))).pow _ _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem mod3_eq2_rad_m'_v5n
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hmod2 : q₀ % 3 = 2)
    (h2kp2m'2 : 2 * (σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p) * P.p ^ 2 *
      (P.m / q₀ ^ P.m.factorization q₀) ^ 2 < 3 * n) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 ∧
    k * P.p ^ 3 < 5 * n := by
  intro e k m'
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨hq₀_pr, hq₀_odd, _, _, hm_eq, hm'_pos, hcop_qm', _, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  set f := ((P.p + 1) / 2).factorization q₀
  set b := 2 * e - f
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hq2p_lt : (q₀ - 2) * P.p < q₀ * q₀ ^ b := hqb.2.2.1
  have hq₀5 : 5 ≤ q₀ := by have := Nat.odd_iff.mp hq₀_odd; omega
  have hpart1 := (alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd hmod2).1
  set S := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'_fac_eq : ∀ r ∈ m'.primeFactors, r ∈ P.m.primeFactors ∧ r ≠ q₀ ∧
      P.m.factorization r = m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_ne : r ≠ q₀ := fun heq ↦ by
      have hq_dvd_m' : q₀ ∣ m' := by rwa [← heq]
      exact (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') hq_dvd_m'
    have hr_m : r ∈ P.m.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hr_pr, by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
    have hfac : P.m.factorization r = m'.factorization r := by
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero e hq₀_pr.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fac0, smul_zero, zero_add]
    exact ⟨hr_m, hr_ne, hfac⟩
  set M_hit := ∏ r ∈ S, r ^ m'.factorization r
  set M_other := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
  have hM_hit_pos : 0 < M_hit :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (hS_sub hr)).pos _
  have hM_other_pos : 0 < M_other :=
    Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  have hm'_split : m' = M_other * M_hit := by
    dsimp only [M_other, M_hit]
    rw [Finset.prod_sdiff hS_sub, ← Nat.support_factorization m']
    exact (Nat.prod_factorization_pow_eq_self hm'_pos.ne').symm
  have hcop_hit_other : Nat.Coprime M_hit M_other :=
    coprime_prod_prime_pow_v5n S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσ_dvd_lt : ∀ {x y z : ℕ}, z = x * y → Nat.Coprime x y → 0 < y →
      σ 1 (z ^ 2) < 2 * z ^ 2 → σ 1 (x ^ 2) < 2 * x ^ 2 := by
    intro x y z hz hcop hy hlt
    have hσy_ge : y ^ 2 ≤ σ 1 (y ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self _ (pow_pos hy 2).ne')
    have hmul : σ 1 (x ^ 2) * y ^ 2 < (2 * x ^ 2) * y ^ 2 := by
      calc σ 1 (x ^ 2) * y ^ 2 ≤ σ 1 (x ^ 2) * σ 1 (y ^ 2) := Nat.mul_le_mul_left _ hσy_ge
        _ = σ 1 (z ^ 2) := by
            rw [hz, mul_pow]; exact (isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)).symm
        _ < 2 * z ^ 2 := hlt
        _ = (2 * x ^ 2) * y ^ 2 := by rw [hz, mul_pow]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hσm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
    have h1 : σ 1 (P.m ^ 2) = P.p * P.index := by
      have h := P.hsigma_m; rw [hα1, pow_one] at h
      dsimp only [OddPerfectParams.m, OddPerfectParams.index]; linarith
    have h2 : 2 * P.s * P.v ^ 2 = P.p + 1 := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      linarith
    have h3 : P.index * (P.s * P.v ^ 2) = P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; ring
    have hmul : σ 1 (P.m ^ 2) = P.p * P.index := h1
    have hlt_p : P.p * P.index < (2 * P.s * P.v ^ 2) * P.index :=
      Nat.mul_lt_mul_of_pos_right (by omega)
        (by dsimp only [OddPerfectParams.index]; exact Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
    rw [hmul]; calc P.p * P.index < (2 * P.s * P.v ^ 2) * P.index := hlt_p
      _ = 2 * (P.index * (P.s * P.v ^ 2)) := by ring
      _ = 2 * P.m ^ 2 := by rw [h3]
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    hσ_dvd_lt (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left e).symm (pow_pos hq₀_pr.pos e) hσm2_lt
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    hσ_dvd_lt (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hqb_dvd_hit : q₀ ^ b ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_v5n _ _
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
        (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
    exact (hcop_q_other.pow_left b).dvd_of_dvd_mul_left (hsplit_σ ▸ hqb_dvd)
  have hqb_lt_2hit2 : q₀ ^ b < 2 * M_hit ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_pos hM_hit_pos 2).ne'⟩) hqb_dvd_hit) hσhit_lt
  have h3p_lt : 3 * P.p < 10 * M_hit ^ 2 := by
    have hmul : q₀ * (3 * P.p) < q₀ * (5 * q₀ ^ b) := by
      calc q₀ * (3 * P.p) = (3 * q₀) * P.p := by ring
        _ ≤ (5 * (q₀ - 2)) * P.p := Nat.mul_le_mul_right P.p (by omega)
        _ = 5 * ((q₀ - 2) * P.p) := by ring
        _ < 5 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q₀ * (5 * q₀ ^ b) := by ring
    exact lt_trans (Nat.lt_of_mul_lt_mul_left hmul)
      (by calc 5 * q₀ ^ b < 5 * (2 * M_hit ^ 2) := Nat.mul_lt_mul_of_pos_left hqb_lt_2hit2 (by decide)
        _ = 10 * M_hit ^ 2 := by ring)
  have hkp3_M_other : k * P.p ^ 3 * M_other ^ 2 < 5 * n := by
    have hmul : (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2) < (6 * M_hit ^ 2) * (5 * n) := by
      calc (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2)
          = (3 * P.p) * (2 * k * P.p ^ 2 * (M_other * M_hit) ^ 2) := by ring
        _ = (3 * P.p) * (2 * k * P.p ^ 2 * m' ^ 2) := by rw [← hm'_split]
        _ < (10 * M_hit ^ 2) * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3p_lt h2kp2m'2
        _ = (6 * M_hit ^ 2) * (5 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hkp3_5n : k * P.p ^ 3 < 5 * n :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hM_other_pos 2)) hkp3_M_other
  have hrad_hit_sq : (radical M_hit) ^ 2 ≤ M_hit := by
    have hpf_hit : M_hit.primeFactors ⊆ S := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS, hqr⟩ := prime_dvd_finset_prod_v5n hr_pr S _ (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hqS)
      exact ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)) ▸ hqS
    have hrad_le_prod : radical M_hit ≤ ∏ r ∈ S, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_hit fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hr)).one_le
    calc (radical M_hit) ^ 2 ≤ (∏ r ∈ S, r) ^ 2 := Nat.pow_le_pow_left hrad_le_prod 2
      _ = ∏ r ∈ S, r ^ 2 := (Finset.prod_pow S 2 _).symm
      _ ≤ ∏ r ∈ S, r ^ m'.factorization r := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_info := hm'_fac_eq r (hS_sub hr)
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
          have hq_dvd_r : q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
            rw [hr_info.2.2]; exact (Finset.mem_filter.mp hr).2
          have hge2 : 2 ≤ m'.factorization r := by
            rw [← hr_info.2.2]; exact hpart1 r hr_info.1 hr_info.2.1 hq_dvd_r
          exact Nat.pow_le_pow_right hr_pr.pos hge2
  have hrad4_le : (radical m') ^ 4 ≤ m' ^ 2 * M_other ^ 2 := by
    have hrad2_le : (radical m') ^ 2 ≤ m' * M_other := by
      have hrad_mul : radical m' ≤ radical M_other * radical M_hit := by
        rw [hm'_split]; exact radical_mul_le hM_other_pos.ne' hM_hit_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_other * radical M_hit) ^ 2 := Nat.pow_le_pow_left hrad_mul 2
        _ = (radical M_other) ^ 2 * (radical M_hit) ^ 2 := by ring
        _ ≤ M_other ^ 2 * M_hit :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_dvd hM_other_pos
              (radical_dvd_self hM_other_pos.ne').1) 2) hrad_hit_sq
        _ = (M_other * M_hit) * M_other := by ring
        _ = m' * M_other := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2_le 2
    simpa only [mul_pow, ← pow_mul] using h
  have hmain : 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    calc 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4
        ≤ 2 * k ^ 2 * P.p ^ 5 * (m' ^ 2 * M_other ^ 2) := Nat.mul_le_mul_left _ hrad4_le
      _ = (2 * k * P.p ^ 2 * m' ^ 2) * (k * P.p ^ 3 * M_other ^ 2) := by ring
      _ < (3 * n) * (5 * n) := Nat.mul_lt_mul_of_lt_of_lt h2kp2m'2 hkp3_M_other
      _ = 15 * n ^ 2 := by ring
  exact ⟨hmain, hkp3_5n⟩

private theorem rpow_contra_n2200_v5n
    {n a b r s : ℕ} {B : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hB : 0 < B)
    (hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ))
    (hlt : (n : ℝ) ^ ((a : ℝ) / (b : ℝ)) < B)
    (hBr : B ^ r ≤ (10 : ℝ) ^ s)
    (hnum : s * b ≤ 2200 * a * r) : False := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) hn_gt
  have hpow_br := pow_lt_pow_left₀ hlt (by positivity) (mul_ne_zero hb.ne' hr.ne')
  rw [← Real.rpow_natCast ((n : ℝ) ^ _) (b * r), ← Real.rpow_mul hn_pos.le] at hpow_br
  have hexp : ((a : ℝ) / (b : ℝ)) * ((b * r : ℕ) : ℝ) = ((a * r : ℕ) : ℝ) := by
    have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    push_cast; field_simp [hb_ne]
  rw [hexp, Real.rpow_natCast] at hpow_br
  have hL : (10 : ℝ) ^ (2200 * a * r) < (n : ℝ) ^ (a * r) := by
    have h := pow_lt_pow_left₀ hn_gt (by positivity) (mul_ne_zero ha.ne' hr.ne')
    rwa [← pow_mul, ← mul_assoc] at h
  have hR : B ^ (b * r) ≤ (10 : ℝ) ^ (s * b) := by
    calc B ^ (b * r) = (B ^ r) ^ b := by rw [← pow_mul, mul_comm]
      _ ≤ ((10 : ℝ) ^ s) ^ b := pow_le_pow_left₀ (by positivity) hBr b
      _ = (10 : ℝ) ^ (s * b) := by rw [← pow_mul]
  have hle : (10 : ℝ) ^ (s * b) ≤ (10 : ℝ) ^ (2200 * a * r) := pow_le_pow_right₀ (by norm_num) hnum
  exact not_lt_of_ge hle (lt_of_lt_of_le (lt_trans hL hpow_br) hR)

/-- **Block 6 (Theorem 6.1 — `V5S-4D`, Constant-1 Sub-Cubic Top-Prime Impossibilities)**:
Preserves the exact `1 / D` root on `K` directly from `abc_euler_gen_master_tight_v5n`, proves
`P₁ ≠ P.p ⇒ P₁ ^ 4 < n`, and kills ALL 11 non-vacuous regimes across Baker (`ε = 1/2` certified
`20381853` and Oracle-3 repaired `ε = 5/12` certified `31 * 10 ^ 26`) and `EffectiveABC` (`ε = 1/20`)
under `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`). -/
theorem sub_cubic_top_prime_constant_one_baker_and_abc_impossible
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let P₁ := nthLargestPrimeFactor n 1
    -- (i) BakerExplicitABC (ε = 1/2 certified 20381853 & REPAIRED ε = 5/12 31*10^26):
    (∀ C : ℝ, 0 < C →
      (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      ((10 ≤ e₀ ∧ n ^ 33 ≤ P₁ ^ 100 ∧ C ≤ 10 ^ 29) ∨
       (15 ≤ e₀ ∧ n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 10 ^ 19) ∨
       (q₀ ≤ 10 ^ 28 ∧ n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 6 / 5) ∨
       (q₀ = 7 ∧ ((n ^ 8 ≤ P₁ ^ 25 ∧ C ≤ 10 ^ 98) ∨
                  (n ^ 31 ≤ P₁ ^ 100 ∧ C ≤ 10 ^ 43) ∨
                  (n ^ 3 ≤ P₁ ^ 10 ∧ C ≤ 10 ^ 5))) ∨
       (q₀ ≤ 380 ∧ n ^ 3 ≤ P₁ ^ 10 ∧ C ≤ 6 / 5) ∨
       (q₀ % 3 = 2 ∧ ((4 ≤ e₀ ∧ n ^ 8 ≤ P.p ^ 25 ∧ C ≤ 10 ^ 38) ∨
                      (7 ≤ e₀ ∧ n ^ 3 ≤ P.p ^ 10 ∧ C ≤ 10 ^ 73)))) → False) ∧
    -- (ii) EffectiveABC:
    (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
      ((3 ≤ e₀ ∧ n ^ 33 ≤ P₁ ^ 100 ∧ K (1 / 20) ≤ 10 ^ 42) ∨
       (4 ≤ e₀ ∧ n ^ 8 ≤ P₁ ^ 25 ∧ K (1 / 20) ≤ 10 ^ 54)) → False) := by
  intro e₀ P₁
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr (hORu n hodd hperf).1
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
  -- General `e₀ ≥ e₀_min` helper keeping exact `1 / D` root (from `abc_euler_gen_master_tight_v5n`)
  have hgen_bound : ∀ {Kval ε : ℝ} {e₀_min : ℕ}, 0 < Kval → 0 < ε → ε ≤ 1 →
      0 < e₀_min → e₀_min ≤ e₀ → 2 + 3 * ε ≤ (e₀_min : ℝ) * (1 - ε) →
      (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < Kval * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      (P.p : ℝ) ^ (2 + ε - (2 + 3 * ε) / (2 * (e₀_min : ℝ))) <
        (9 / 4 : ℝ) * Kval * (n : ℝ) ^ ((1 + ε) / 2) := by
    intro Kval ε e₀_min hK hε hε1 he0_pos he_ge hcond habc
    obtain ⟨hmaster, h2kp2m'2, hq2e_lt, hk1, hm'_pos⟩ :=
      abc_euler_gen_master_tight_v5n hodd hperf P hα1 hq₀ hp_dvd hK hε habc
    set k := σ 1 (q₀ ^ (2 * e₀)) / P.p
    set m' := P.m / q₀ ^ e₀
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
    have he0_r_pos : (0 : ℝ) < (e₀_min : ℝ) := Nat.cast_pos.mpr he0_pos
    have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hm'_pos (radical_dvd_self hm'_pos.ne').1)
    have hm'2_lt : (k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) := by
      have hc : ((2 * k * P.p ^ 2 * m' ^ 2 : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2kp2m'2
      push_cast at hc; linarith
    have hkp2_pos : (0 : ℝ) < (k : ℝ) * (P.p : ℝ) ^ 2 := by positivity
    have hrad_pow_mul :
        (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
          ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
      have h1 : (radical m' : ℝ) ^ (1 + ε) ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
        have hm'_eq : ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) = (m' : ℝ) ^ (1 + ε) := by
          rw [← Real.rpow_natCast (m' : ℝ) 2, ← Real.rpow_mul hm'_pos_r.le]
          congr 1; push_cast; ring
        rw [hm'_eq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
      calc (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
          ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
        _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
            rw [← Real.mul_rpow (sq_nonneg _) hkp2_pos.le]; congr 1; ring
        _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
            Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
    have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
        (k : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) *
          (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) := by
      have hq2_nat : q₀ ^ (2 * e₀_min) < k * P.p :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hq₀_pr.pos (by omega)) hq2e_lt
      have hq2_r : (q₀ : ℝ) ^ (2 * (e₀_min : ℝ)) < (k : ℝ) * (P.p : ℝ) := by
        have hc : ((q₀ ^ (2 * e₀_min) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq2_nat
        simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq2_r
        (by positivity : (0 : ℝ) < (2 + 3 * ε) / (2 * (e₀_min : ℝ)))
      rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at hpow
      have hexp : 2 * (e₀_min : ℝ) * ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) = 2 + 3 * ε := by
        field_simp [he0_r_pos.ne']
      rwa [hexp] at hpow
    have hpref : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ (9 / 4 : ℝ) := by
      have h1 : (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_one] at h1; linarith
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
      rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
        ← Real.rpow_mul hp_pos.le]
      have h2 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
        have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; ring
      rw [h2]; calc (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε))
          = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) := by ring
        _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by rw [hp_add]
    have hk_exp_le : ε + (2 + 3 * ε) / (2 * (e₀_min : ℝ)) ≤ (1 + ε) / 2 := by
      rw [← sub_nonneg]
      have hrew : (1 + ε) / 2 - (ε + (2 + 3 * ε) / (2 * (e₀_min : ℝ))) =
          ((e₀_min : ℝ) * (1 - ε) - (2 + 3 * ε)) / (2 * (e₀_min : ℝ)) := by
        field_simp [he0_r_pos.ne']; ring
      rw [hrew]; exact div_nonneg (by linarith) (by positivity)
    have hk_le : (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * (e₀_min : ℝ))) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp_le
    set D : ℝ := 2 + ε - (2 + 3 * ε) / (2 * (e₀_min : ℝ))
    have hp_split : (P.p : ℝ) ^ (2 + ε) =
        (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [D]; ring
    have hstep : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) * (P.p : ℝ) ^ D <
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) *
          ((9 / 4 : ℝ) * Kval * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) * (P.p : ℝ) ^ D
          = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := by rw [hlhs_eq, hp_split]; ring
        _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
        _ = ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
        _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_left hrad_pow_mul (by positivity)
        _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * Kval * (n : ℝ) ^ ((1 + ε) / 2)) *
              (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
        _ < ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * Kval * (n : ℝ) ^ ((1 + ε) / 2)) *
              (k : ℝ) ^ ε * ((k : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) *
                (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ)))) :=
            mul_lt_mul_of_pos_left hq₀_lt (by positivity)
        _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval * (n : ℝ) ^ ((1 + ε) / 2) *
              (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * (e₀_min : ℝ))) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) := by
            rw [Real.rpow_add hk_pos]; ring
        _ ≤ (9 / 4 : ℝ) * Kval * (n : ℝ) ^ ((1 + ε) / 2) *
              (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) := by
            gcongr
        _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * (e₀_min : ℝ))) *
              ((9 / 4 : ℝ) * Kval * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep (by positivity)
  -- Fixed-`q₀ ≤ Q` helper from `abc_euler_gen_master_tight_v5n`
  have hfix_bound : ∀ {Kval ε : ℝ} {Q : ℕ}, 0 < Kval → 0 < ε → ε ≤ 1 → q₀ ≤ Q →
      (∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < Kval * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
      (P.p : ℝ) ^ (2 + ε) < (9 / 4 : ℝ) * Kval * (Q : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2) := by
    intro Kval ε Q hK hε hε1 hQ habc
    obtain ⟨hmaster, h2kp2m'2, _, hk1, hm'_pos⟩ :=
      abc_euler_gen_master_tight_v5n hodd hperf P hα1 hq₀ hp_dvd hK hε habc
    set k := σ 1 (q₀ ^ (2 * e₀)) / P.p
    set m' := P.m / q₀ ^ e₀
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
    have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_dvd hm'_pos (radical_dvd_self hm'_pos.ne').1)
    have hm'2_lt : (k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) := by
      have hc : ((2 * k * P.p ^ 2 * m' ^ 2 : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2kp2m'2
      push_cast at hc; linarith
    have hkp2_pos : (0 : ℝ) < (k : ℝ) * (P.p : ℝ) ^ 2 := by positivity
    have hrad_pow_mul :
        (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
          ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
      have h1 : (radical m' : ℝ) ^ (1 + ε) ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
        have hm'_eq : ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) = (m' : ℝ) ^ (1 + ε) := by
          rw [← Real.rpow_natCast (m' : ℝ) 2, ← Real.rpow_mul hm'_pos_r.le]
          congr 1; push_cast; ring
        rw [hm'_eq]; exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
      calc (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
          ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
        _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
            rw [← Real.mul_rpow (sq_nonneg _) hkp2_pos.le]; congr 1; ring
        _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
            Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
    have hpref : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ (9 / 4 : ℝ) := by
      have h1 : (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_one] at h1; linarith
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
      rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
        ← Real.rpow_mul hp_pos.le]
      have h2 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
        have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; ring
      rw [h2]; calc (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε))
          = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) := by ring
        _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by rw [hp_add]
    have hk_le : (k : ℝ) ^ ε ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
    have hq_le : (q₀ : ℝ) ^ (2 + 3 * ε) ≤ (Q : ℝ) ^ (2 + 3 * ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hQ) (by linarith)
    have hstep : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) <
        (k : ℝ) ^ ((1 + ε) / 2) * ((9 / 4 : ℝ) * Kval * (Q : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε)
          = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := hlhs_eq.symm
        _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
        _ = ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
        _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
            mul_lt_mul_of_pos_left hrad_pow_mul (by positivity)
        _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval * (k : ℝ) ^ ε *
              (q₀ : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
        _ ≤ (9 / 4 : ℝ) * Kval * (k : ℝ) ^ ((1 + ε) / 2) *
              (Q : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = (k : ℝ) ^ ((1 + ε) / 2) *
              ((9 / 4 : ℝ) * Kval * (Q : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep (by positivity)
  -- Convert `n ^ a ≤ P.p ^ b` + `P.p ^ D < B * n ^ E` into `n ^ (D * (a / b) - E) < B`
  have hcombine_p : ∀ {a b : ℕ} {D E B : ℝ}, 0 < b → 0 < D → 0 < B →
      n ^ a ≤ P.p ^ b → (P.p : ℝ) ^ D < B * (n : ℝ) ^ E →
      (n : ℝ) ^ (D * ((a : ℝ) / (b : ℝ)) - E) < B := by
    intro a b D E B hb hD hB hge hlt
    have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hpow_r : (n : ℝ) ^ (a : ℝ) ≤ (P.p : ℝ) ^ (b : ℝ) := by
      have hc : ((n ^ a : ℕ) : ℝ) ≤ ((P.p ^ b : ℕ) : ℝ) := Nat.cast_le.mpr hge
      simpa only [Nat.cast_pow, ← Real.rpow_natCast] using hc
    have hroot := Real.rpow_le_rpow (by positivity) hpow_r (by positivity : (0 : ℝ) ≤ D / (b : ℝ))
    rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hp_pos.le] at hroot
    have hL_eq : (a : ℝ) * (D / (b : ℝ)) = D * ((a : ℝ) / (b : ℝ)) := by ring
    have hR_eq : (b : ℝ) * (D / (b : ℝ)) = D := by field_simp [hb_r.ne']
    rw [hL_eq, hR_eq] at hroot
    have h1 : (n : ℝ) ^ (D * ((a : ℝ) / (b : ℝ))) < B * (n : ℝ) ^ E := lt_of_le_of_lt hroot hlt
    have hsplit : (n : ℝ) ^ (D * ((a : ℝ) / (b : ℝ))) =
        (n : ℝ) ^ (D * ((a : ℝ) / (b : ℝ)) - E) * (n : ℝ) ^ E := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at h1
    exact lt_of_mul_lt_mul_right h1 (Real.rpow_pos_of_pos hn_pos E).le
  constructor
  · -- Part (i): BakerExplicitABC
    intro C hC hBaker hcases
    have habc_half : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < (20381853 * C) * (radical (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ)) := by
      intro a b c ha hb hab hcop
      have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 4)
        (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_quarter_quarter_cert.2 hBaker ha hb hab hcop
      simpa only [show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num] using h
    have habc_512 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < (31 * 10 ^ 26 * C) * (radical (a * b * c) : ℝ) ^ (1 + (5 / 12 : ℝ)) := by
      intro a b c ha hb hab hcop
      have h := baker_effective_of_cert_v5n hC (by norm_num : (0 : ℝ) < 1 / 6)
        (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_sixth_quarter_cert hBaker ha hb hab hcop
      simpa only [show (1 / 6 : ℝ) + 1 / 4 = 5 / 12 by norm_num] using h
    rcases hcases with ⟨h10, hP1, hC29⟩ | ⟨h15, hP1, hC19⟩ | ⟨hq28, hP1, hC65⟩ |
      ⟨rfl, h7sub⟩ | ⟨hq380, hP1, hC65⟩ | ⟨hmod2, hmod_sub⟩
    · -- Case 1: `10 ≤ e₀, n^33 ≤ P₁^100, C ≤ 10^29`
      have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hgen_bound (Kval := 20381853 * C) (ε := 1 / 2) (e₀_min := 10)
        (by positivity) (by norm_num) (by norm_num) (by decide) h10 (by norm_num) habc_half
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 1 / 2 - (2 + 3 * (1 / 2)) / (2 * ((10 : ℕ) : ℝ))) *
          (((33 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) - (1 + 1 / 2) / 2 = ((69 : ℕ) : ℝ) / ((4000 : ℕ) : ℝ) := by
        norm_num
      rw [hexp] at hn_lt
      have hB_le : ((9 / 4 : ℝ) * (20381853 * C)) ^ 1 ≤ (10 : ℝ) ^ 37 := by
        rw [pow_one]
        have h1 : (9 / 4 : ℝ) * 20381853 ≤ (10 : ℝ) ^ 8 := by norm_num
        calc (9 / 4 : ℝ) * (20381853 * C) = ((9 / 4 : ℝ) * 20381853) * C := by ring
          _ ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ 29 := mul_le_mul h1 hC29 hC.le (by positivity)
          _ = (10 : ℝ) ^ 37 := (pow_add _ _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
    · -- Case 2: `15 ≤ e₀, n^8 ≤ P₁^25, C ≤ 10^19`
      have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hgen_bound (Kval := 20381853 * C) (ε := 1 / 2) (e₀_min := 15)
        (by positivity) (by norm_num) (by norm_num) (by decide) h15 (by norm_num) habc_half
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 1 / 2 - (2 + 3 * (1 / 2)) / (2 * ((15 : ℕ) : ℝ))) *
          (((8 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) - (1 + 1 / 2) / 2 = ((19 : ℕ) : ℝ) / ((1500 : ℕ) : ℝ) := by
        norm_num
      rw [hexp] at hn_lt
      have hB_le : ((9 / 4 : ℝ) * (20381853 * C)) ^ 1 ≤ (10 : ℝ) ^ 27 := by
        rw [pow_one]
        have h1 : (9 / 4 : ℝ) * 20381853 ≤ (10 : ℝ) ^ 8 := by norm_num
        calc (9 / 4 : ℝ) * (20381853 * C) = ((9 / 4 : ℝ) * 20381853) * C := by ring
          _ ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ 19 := mul_le_mul h1 hC19 hC.le (by positivity)
          _ = (10 : ℝ) ^ 27 := (pow_add _ _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
    · -- Case 3: `q₀ ≤ 10^28, n^8 ≤ P₁^25, C ≤ 6/5`
      have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hfix_bound (Kval := 20381853 * C) (ε := 1 / 2) (Q := 10 ^ 28)
        (by positivity) (by norm_num) (by norm_num) hq28 habc_half
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 1 / 2 : ℝ) * (((8 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) - (1 + 1 / 2) / 2 =
          ((1 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by norm_num
      rw [hexp] at hn_lt
      have hQ_rpow : (((10 ^ 28 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) = (10 : ℝ) ^ 98 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (10 : ℝ) 28,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10)]
        have h98 : ((28 : ℕ) : ℝ) * (2 + 3 * (1 / 2 : ℝ)) = ((98 : ℕ) : ℝ) := by norm_num
        rw [h98, Real.rpow_natCast]
      have hB_le : ((9 / 4 : ℝ) * (20381853 * C) * ((10 ^ 28 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 1 ≤
          (10 : ℝ) ^ 106 := by
        rw [pow_one, hQ_rpow]
        have h1 : (9 / 4 : ℝ) * (20381853 * C) ≤ (10 : ℝ) ^ 8 := by linarith
        calc (9 / 4 : ℝ) * (20381853 * C) * (10 : ℝ) ^ 98
            ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ 98 := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (10 : ℝ) ^ 106 := (pow_add _ _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
    · -- Case 4: `q₀ = 7` (3 subcases)
      have h7_72_sq : (((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 = (7 : ℝ) ^ 7 := by
        rw [Nat.cast_ofNat, ← Real.rpow_natCast ((7 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
        have : (2 + 3 * (1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      have h7_const : ((9 / 4 : ℝ) * 20381853 * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 ≤
          (10 : ℝ) ^ 22 := by
        rw [mul_pow, h7_72_sq]; norm_num
      rcases h7sub with ⟨hP1, hC98⟩ | ⟨hP1, hC43⟩ | ⟨hP1, hC5⟩
      · have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
        have hbd := hfix_bound (Kval := 20381853 * C) (ε := 1 / 2) (Q := 7)
          (by positivity) (by norm_num) (by norm_num) le_rfl habc_half
        have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
        have hexp : (2 + 1 / 2 : ℝ) * (((8 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) - (1 + 1 / 2) / 2 =
            ((1 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by norm_num
        rw [hexp] at hn_lt
        have hB2 : ((9 / 4 : ℝ) * (20381853 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 ≤
            (10 : ℝ) ^ 218 := by
          calc ((9 / 4 : ℝ) * (20381853 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2
              = ((9 / 4 : ℝ) * 20381853 * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 * C ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ 98) ^ 2 :=
                mul_le_mul h7_const (pow_le_pow_left₀ hC.le hC98 2) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 218 := by rw [← pow_mul, ← pow_add]
        exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB2 (by decide)
      · have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
        have hbd := hfix_bound (Kval := 20381853 * C) (ε := 1 / 2) (Q := 7)
          (by positivity) (by norm_num) (by norm_num) le_rfl habc_half
        have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
        have hexp : (2 + 1 / 2 : ℝ) * (((31 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) - (1 + 1 / 2) / 2 =
            ((1 : ℕ) : ℝ) / ((40 : ℕ) : ℝ) := by norm_num
        rw [hexp] at hn_lt
        have hB2 : ((9 / 4 : ℝ) * (20381853 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 ≤
            (10 : ℝ) ^ 108 := by
          calc ((9 / 4 : ℝ) * (20381853 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2
              = ((9 / 4 : ℝ) * 20381853 * ((7 : ℕ) : ℝ) ^ (2 + 3 * (1 / 2 : ℝ))) ^ 2 * C ^ 2 := by ring
            _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ 43) ^ 2 :=
                mul_le_mul h7_const (pow_le_pow_left₀ hC.le hC43 2) (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 108 := by rw [← pow_mul, ← pow_add]
        exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB2 (by decide)
      · have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
        have hbd := hfix_bound (Kval := 31 * 10 ^ 26 * C) (ε := 5 / 12) (Q := 7)
          (by positivity) (by norm_num) (by norm_num) le_rfl habc_512
        have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
        have hexp : (2 + 5 / 12 : ℝ) * (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) - (1 + 5 / 12) / 2 =
            ((1 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) := by norm_num
        rw [hexp] at hn_lt
        have h7_13 : (((7 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4 = (7 : ℝ) ^ 13 := by
          rw [Nat.cast_ofNat, ← Real.rpow_natCast ((7 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
          have : (2 + 3 * (5 / 12 : ℝ)) * ((4 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
          rw [this, Real.rpow_natCast]
        have hB4 : ((9 / 4 : ℝ) * (31 * 10 ^ 26 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4 ≤
            (10 : ℝ) ^ 146 := by
          have hnum : ((9 / 4 : ℝ) * 31) ^ 4 * (7 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 22 := by norm_num
          calc ((9 / 4 : ℝ) * (31 * 10 ^ 26 * C) * ((7 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4
              = (((9 / 4 : ℝ) * 31) ^ 4 * (((7 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4) *
                  (((10 : ℝ) ^ 26) ^ 4 * C ^ 4) := by ring
            _ = (((9 / 4 : ℝ) * 31) ^ 4 * (7 : ℝ) ^ 13) * ((10 : ℝ) ^ 104 * C ^ 4) := by
                rw [h7_13, ← pow_mul]
            _ ≤ (10 : ℝ) ^ 22 * ((10 : ℝ) ^ 104 * ((10 : ℝ) ^ 5) ^ 4) :=
                mul_le_mul hnum (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hC5 4) (by positivity))
                  (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 146 := by rw [← pow_mul, ← pow_add, ← pow_add]
        exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB4 (by decide)
    · -- Case 5: `q₀ ≤ 380, n^3 ≤ P₁^10, C ≤ 6/5` (uses tight no-`2` master bound!)
      have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hfix_bound (Kval := 31 * 10 ^ 26 * C) (ε := 5 / 12) (Q := 380)
        (by positivity) (by norm_num) (by norm_num) hq380 habc_512
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 5 / 12 : ℝ) * (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) - (1 + 5 / 12) / 2 =
          ((1 : ℕ) : ℝ) / ((60 : ℕ) : ℝ) := by norm_num
      rw [hexp] at hn_lt
      have h380_13 : (((380 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4 = (380 : ℝ) ^ 13 := by
        rw [Nat.cast_ofNat, ← Real.rpow_natCast ((380 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num)]
        have : (2 + 3 * (5 / 12 : ℝ)) * ((4 : ℕ) : ℝ) = ((13 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast]
      have hB4 : ((9 / 4 : ℝ) * (31 * 10 ^ 26 * C) * ((380 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4 ≤
          (10 : ℝ) ^ 146 := by
        have hnum : ((9 / 4 : ℝ) * (31 * (6 / 5 : ℝ))) ^ 4 * (380 : ℝ) ^ 13 ≤ (10 : ℝ) ^ 42 := by
          norm_num
        have hC_step : ((9 / 4 : ℝ) * (31 * C)) ^ 4 ≤ ((9 / 4 : ℝ) * (31 * (6 / 5 : ℝ))) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        calc ((9 / 4 : ℝ) * (31 * 10 ^ 26 * C) * ((380 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4
            = (((9 / 4 : ℝ) * (31 * C)) ^ 4 * (((380 : ℕ) : ℝ) ^ (2 + 3 * (5 / 12 : ℝ))) ^ 4) *
                ((10 : ℝ) ^ 26) ^ 4 := by ring
          _ ≤ (((9 / 4 : ℝ) * (31 * (6 / 5 : ℝ))) ^ 4 * (380 : ℝ) ^ 13) * (10 : ℝ) ^ 104 := by
              rw [h380_13, ← pow_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_step (by positivity))
                (by positivity)
          _ ≤ (10 : ℝ) ^ 42 * (10 : ℝ) ^ 104 := mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = (10 : ℝ) ^ 146 := (pow_add _ _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB4 (by decide)
    · -- Case 6: `q₀ % 3 = 2` (`e₀ ≥ 4 ∧ n^8 ≤ P.p^25 ∧ C ≤ 10^38` OR `e₀ ≥ 7 ∧ n^3 ≤ P.p^10 ∧ C ≤ 10^73`)
      obtain ⟨hmaster, h2kp2m'2, hq2e_lt, hk1, _⟩ :=
        abc_euler_gen_master_tight_v5n hodd hperf P hα1 hq₀ hp_dvd (by positivity) (by norm_num) habc_half
      obtain ⟨hmod_rad, hkp3_5n⟩ := mod3_eq2_rad_m'_v5n hodd hperf P hα1 hq₀ hp_dvd hmod2 h2kp2m'2
      set k := σ 1 (q₀ ^ (2 * e₀)) / P.p
      set m' := P.m / q₀ ^ e₀
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hrad4_lt : (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
        have hc : ((2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
          Nat.cast_lt.mpr hmod_rad
        push_cast at hc; linarith
      have hk2p5_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 := by positivity
      have hrad_mul : (radical m' : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ (3 / 8 : ℝ) <
          (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have h1 : (radical m' : ℝ) ^ (3 / 2 : ℝ) = ((radical m' : ℝ) ^ 4) ^ (3 / 8 : ℝ) := by
          rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
          congr 1; norm_num
        have hn34 : ((n : ℝ) ^ 2) ^ (3 / 8 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; congr 1; norm_num
        rw [h1, ← Real.mul_rpow (by positivity) hk2p5_pos.le, ← hn34,
          ← Real.mul_rpow (by norm_num) (sq_nonneg _)]
        have hcomm : (radical m' : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) =
            (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 := by ring
        rw [hcomm]; exact Real.rpow_lt_rpow (by positivity) hrad4_lt (by norm_num)
      have hlhs_mod : (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ (3 / 8 : ℝ) =
          (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
          ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le]
        have hk34 : ((2 : ℕ) : ℝ) * (3 / 8 : ℝ) = (3 / 4 : ℝ) := by norm_num
        have hp23 : (P.p : ℝ) * (P.p : ℝ) ^ (((5 : ℕ) : ℝ) * (3 / 8 : ℝ)) = (P.p : ℝ) ^ (23 / 8 : ℝ) := by
          have h1 : (P.p : ℝ) ^ (1 + ((5 : ℕ) : ℝ) * (3 / 8 : ℝ)) =
              (P.p : ℝ) * (P.p : ℝ) ^ (((5 : ℕ) : ℝ) * (3 / 8 : ℝ)) := by
            rw [Real.rpow_add hp_pos, Real.rpow_one]
          rw [← h1]; congr 1; norm_num
        rw [hk34]; calc (P.p : ℝ) * ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (((5 : ℕ) : ℝ) * (3 / 8 : ℝ)))
            = (k : ℝ) ^ (3 / 4 : ℝ) * ((P.p : ℝ) * (P.p : ℝ) ^ (((5 : ℕ) : ℝ) * (3 / 8 : ℝ))) := by ring
          _ = (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ) := by rw [hp23]
      have hcore_mod : (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ) <
          (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
            (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hmaster' : (P.p : ℝ) < (3 / 2 : ℝ) * (20381853 * C) * (k : ℝ) ^ (1 / 2 : ℝ) *
            (q₀ : ℝ) ^ (7 / 2 : ℝ) * (radical m' : ℝ) ^ (3 / 2 : ℝ) := by
          simpa only [show (2 + 3 * (1 / 2 : ℝ)) = 7 / 2 by norm_num,
            show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num] using hmaster
        calc (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ)
            = (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ (3 / 8 : ℝ) := hlhs_mod.symm
          _ < ((3 / 2 : ℝ) * (20381853 * C) * (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ) *
                (radical m' : ℝ) ^ (3 / 2 : ℝ)) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ (3 / 8 : ℝ) :=
              mul_lt_mul_of_pos_right hmaster' (Real.rpow_pos_of_pos hk2p5_pos _)
          _ = ((3 / 2 : ℝ) * (20381853 * C) * (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ)) *
                ((radical m' : ℝ) ^ (3 / 2 : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ (3 / 8 : ℝ)) := by ring
          _ < ((3 / 2 : ℝ) * (20381853 * C) * (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ)) *
                ((15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) :=
              mul_lt_mul_of_pos_left hrad_mul (by positivity)
          _ = (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by ring
      rcases hmod_sub with ⟨he4, hp25, hC38⟩ | ⟨he7, hp10, hC73⟩
      · -- Subcase 6a: `4 ≤ e₀, n^8 ≤ P.p^25, C ≤ 10^38`
        have hq72 : (q₀ : ℝ) ^ (7 / 2 : ℝ) < (k : ℝ) ^ (7 / 16 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ) := by
          have h8 : q₀ ^ 8 < k * P.p :=
            lt_of_le_of_lt (Nat.pow_le_pow_right hq₀_pr.pos (by omega)) hq2e_lt
          have h8r : (q₀ : ℝ) ^ (8 : ℝ) < (k : ℝ) * (P.p : ℝ) := by
            have hc : ((q₀ ^ 8 : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr h8
            simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
          have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) h8r (by norm_num : (0 : ℝ) < 7 / 16)
          rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at hpow
          simpa only [show (8 : ℝ) * (7 / 16 : ℝ) = 7 / 2 by norm_num] using hpow
        have hk316 : (k : ℝ) ^ (3 / 16 : ℝ) * (P.p : ℝ) ^ (9 / 16 : ℝ) <
            (5 : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) := by
          have h5r : (k : ℝ) * (P.p : ℝ) ^ 3 < 5 * (n : ℝ) := by
            have hc : ((k * P.p ^ 3 : ℕ) : ℝ) < ((5 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hkp3_5n
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
          have hpow := Real.rpow_lt_rpow (by positivity) h5r (by norm_num : (0 : ℝ) < 3 / 16)
          rw [Real.mul_rpow hk_pos.le (by positivity), ← Real.rpow_natCast (P.p : ℝ) 3,
            ← Real.rpow_mul hp_pos.le, Real.mul_rpow (by norm_num) hn_pos.le] at hpow
          simpa only [show ((3 : ℕ) : ℝ) * (3 / 16 : ℝ) = 9 / 16 by norm_num] using hpow
        have hpref5 : (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (5 : ℝ) ^ (3 / 16 : ℝ) ≤ 5 := by
          have hpow16 : ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (5 : ℝ) ^ (3 / 16 : ℝ)) ^ 16 ≤ 5 ^ 16 := by
            rw [mul_pow, mul_pow, ← Real.rpow_natCast ((15 / 2 : ℝ) ^ _) 16, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast ((5 : ℝ) ^ _) 16, ← Real.rpow_mul (by norm_num)]
            have h6 : (3 / 8 : ℝ) * ((16 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
            have h3 : (3 / 16 : ℝ) * ((16 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
            rw [h6, h3, Real.rpow_natCast, Real.rpow_natCast]; norm_num
          exact le_of_pow_le_pow_left₀ (by decide : 16 ≠ 0) (by norm_num) hpow16
        have hp3_lt : (P.p : ℝ) ^ (3 : ℝ) < 5 * (20381853 * C) * (n : ℝ) ^ (15 / 16 : ℝ) := by
          have hfac : 0 < (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ) := by positivity
          have hp_exp : (P.p : ℝ) ^ (23 / 8 : ℝ) * (P.p : ℝ) ^ (9 / 16 : ℝ) =
              (P.p : ℝ) ^ (7 / 16 : ℝ) * (P.p : ℝ) ^ (3 : ℝ) := by
            rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; norm_num
          have hk_exp : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (7 / 16 : ℝ) =
              (k : ℝ) ^ (3 / 4 : ℝ) * (k : ℝ) ^ (3 / 16 : ℝ) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; norm_num
          have hn_exp : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ) = (n : ℝ) ^ (15 / 16 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; norm_num
          have hstep : ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) * (P.p : ℝ) ^ (3 : ℝ) <
              ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                (5 * (20381853 * C) * (n : ℝ) ^ (15 / 16 : ℝ)) := by
            calc ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) * (P.p : ℝ) ^ (3 : ℝ)
                = ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ)) * (P.p : ℝ) ^ (9 / 16 : ℝ) := by
                  rw [mul_assoc, ← hp_exp]; ring
              _ < ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                    (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) *
                    (P.p : ℝ) ^ (9 / 16 : ℝ) :=
                  mul_lt_mul_of_pos_right hcore_mod (by positivity)
              _ < ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                    (k : ℝ) ^ (1 / 2 : ℝ) * ((k : ℝ) ^ (7 / 16 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                    (n : ℝ) ^ (3 / 4 : ℝ)) * (P.p : ℝ) ^ (9 / 16 : ℝ) := by
                  gcongr
              _ = ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ)) *
                    ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                    ((k : ℝ) ^ (3 / 16 : ℝ) * (P.p : ℝ) ^ (9 / 16 : ℝ)) := by
                  have := hk_exp; linear_combination
                    ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                      (P.p : ℝ) ^ (7 / 16 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (9 / 16 : ℝ)) * this
              _ < ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ)) *
                    ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                    ((5 : ℝ) ^ (3 / 16 : ℝ) * (n : ℝ) ^ (3 / 16 : ℝ)) :=
                  mul_lt_mul_of_pos_left hk316 (by positivity)
              _ = ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                    (((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (5 : ℝ) ^ (3 / 16 : ℝ)) *
                      (20381853 * C) * (n : ℝ) ^ (15 / 16 : ℝ)) := by
                  rw [← hn_exp]; ring
              _ ≤ ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (7 / 16 : ℝ)) *
                    (5 * (20381853 * C) * (n : ℝ) ^ (15 / 16 : ℝ)) := by gcongr
          exact lt_of_mul_lt_mul_left hstep hfac.le
        have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp25 hp3_lt
        have hexp : (3 : ℝ) * (((8 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) - 15 / 16 =
            ((9 : ℕ) : ℝ) / ((400 : ℕ) : ℝ) := by norm_num
        rw [hexp] at hn_lt
        have hB_le : (5 * (20381853 * C)) ^ 1 ≤ (10 : ℝ) ^ 47 := by
          rw [pow_one]
          have h1 : (5 : ℝ) * 20381853 ≤ (10 : ℝ) ^ 9 := by norm_num
          calc (5 : ℝ) * (20381853 * C) = ((5 : ℝ) * 20381853) * C := by ring
            _ ≤ (10 : ℝ) ^ 9 * (10 : ℝ) ^ 38 := mul_le_mul h1 hC38 hC.le (by positivity)
            _ = (10 : ℝ) ^ 47 := (pow_add _ _ _).symm
        exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
      · -- Subcase 6b: `7 ≤ e₀, n^3 ≤ P.p^10, C ≤ 10^73`
        have hq72 : (q₀ : ℝ) ^ (7 / 2 : ℝ) < (k : ℝ) ^ (1 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ) := by
          have h14 : q₀ ^ 14 < k * P.p :=
            lt_of_le_of_lt (Nat.pow_le_pow_right hq₀_pr.pos (by omega)) hq2e_lt
          have h14r : (q₀ : ℝ) ^ (14 : ℝ) < (k : ℝ) * (P.p : ℝ) := by
            have hc : ((q₀ ^ 14 : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr h14
            simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
          have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) h14r (by norm_num : (0 : ℝ) < 1 / 4)
          rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at hpow
          simpa only [show (14 : ℝ) * (1 / 4 : ℝ) = 7 / 2 by norm_num] using hpow
        have hpref4 : (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) ≤ 4 := by
          have hpow8 : ((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ)) ^ 8 ≤ 4 ^ 8 := by
            rw [mul_pow, ← Real.rpow_natCast ((15 / 2 : ℝ) ^ _) 8, ← Real.rpow_mul (by norm_num)]
            have h3 : (3 / 8 : ℝ) * ((8 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
            rw [h3, Real.rpow_natCast]; norm_num
          exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) (by norm_num) hpow8
        have hp21_lt : (P.p : ℝ) ^ (21 / 8 : ℝ) < 4 * (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          have hfac : 0 < (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ) := by positivity
          have hp_exp : (P.p : ℝ) ^ (23 / 8 : ℝ) = (P.p : ℝ) ^ (1 / 4 : ℝ) * (P.p : ℝ) ^ (21 / 8 : ℝ) := by
            rw [← Real.rpow_add hp_pos]; congr 1; norm_num
          have hk_exp : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 4 : ℝ) = (k : ℝ) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_add hk_pos]; congr 1; norm_num
          have hstep : ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) * (P.p : ℝ) ^ (21 / 8 : ℝ) <
              ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) *
                (4 * (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
            calc ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) * (P.p : ℝ) ^ (21 / 8 : ℝ)
                = (k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (23 / 8 : ℝ) := by rw [mul_assoc, ← hp_exp]
              _ < (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                    (k : ℝ) ^ (1 / 2 : ℝ) * (q₀ : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := hcore_mod
              _ < (3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ) * (20381853 * C) *
                    (k : ℝ) ^ (1 / 2 : ℝ) * ((k : ℝ) ^ (1 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) *
                    (n : ℝ) ^ (3 / 4 : ℝ) := by gcongr
              _ = ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) *
                    (((3 / 2 : ℝ) * (15 / 2 : ℝ) ^ (3 / 8 : ℝ)) *
                      (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ)) := by
                  rw [← hk_exp]; ring
              _ ≤ ((k : ℝ) ^ (3 / 4 : ℝ) * (P.p : ℝ) ^ (1 / 4 : ℝ)) *
                    (4 * (20381853 * C) * (n : ℝ) ^ (3 / 4 : ℝ)) := by gcongr
          exact lt_of_mul_lt_mul_left hstep hfac.le
        have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp10 hp21_lt
        have hexp : (21 / 8 : ℝ) * (((3 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) - 3 / 4 =
            ((3 : ℕ) : ℝ) / ((80 : ℕ) : ℝ) := by norm_num
        rw [hexp] at hn_lt
        have hB_le : (4 * (20381853 * C)) ^ 1 ≤ (10 : ℝ) ^ 81 := by
          rw [pow_one]
          have h1 : (4 : ℝ) * 20381853 ≤ (10 : ℝ) ^ 8 := by norm_num
          calc (4 : ℝ) * (20381853 * C) = ((4 : ℝ) * 20381853) * C := by ring
            _ ≤ (10 : ℝ) ^ 8 * (10 : ℝ) ^ 73 := mul_le_mul h1 hC73 hC.le (by positivity)
            _ = (10 : ℝ) ^ 81 := (pow_add _ _ _).symm
        exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
  · -- Part (ii): EffectiveABC (`ε = 1 / 20`)
    intro K hABC hcases
    obtain ⟨hK_pos, htri⟩ := hABC (1 / 20) (by norm_num)
    rcases hcases with ⟨h3, hP1, hK42⟩ | ⟨h4, hP1, hK54⟩
    · have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hgen_bound (Kval := K (1 / 20)) (ε := 1 / 20) (e₀_min := 3)
        hK_pos (by norm_num) (by norm_num) (by decide) h3 (by norm_num) htri
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 1 / 20 - (2 + 3 * (1 / 20)) / (2 * ((3 : ℕ) : ℝ))) *
          (((33 : ℕ) : ℝ) / ((100 : ℕ) : ℝ)) - (1 + 1 / 20) / 2 =
          ((133 : ℕ) : ℝ) / ((4000 : ℕ) : ℝ) := by norm_num
      rw [hexp] at hn_lt
      have hB_le : ((9 / 4 : ℝ) * K (1 / 20)) ^ 1 ≤ (10 : ℝ) ^ 43 := by
        rw [pow_one]
        calc (9 / 4 : ℝ) * K (1 / 20) ≤ (10 : ℝ) * (10 : ℝ) ^ 42 :=
              mul_le_mul (by norm_num) hK42 hK_pos.le (by norm_num)
          _ = (10 : ℝ) ^ 43 := (pow_succ' _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)
    · have hp_ge := euler_pow_ge_of_P1_pow_ge_v5n hperf P hα1 (by decide) (by decide) hP1
      have hbd := hgen_bound (Kval := K (1 / 20)) (ε := 1 / 20) (e₀_min := 4)
        hK_pos (by norm_num) (by norm_num) (by decide) h4 (by norm_num) htri
      have hn_lt := hcombine_p (by decide) (by norm_num) (by positivity) hp_ge hbd
      have hexp : (2 + 1 / 20 - (2 + 3 * (1 / 20)) / (2 * ((4 : ℕ) : ℝ))) *
          (((8 : ℕ) : ℝ) / ((25 : ℕ) : ℝ)) - (1 + 1 / 20) / 2 =
          ((9 : ℕ) : ℝ) / ((200 : ℕ) : ℝ) := by norm_num
      rw [hexp] at hn_lt
      have hB_le : ((9 / 4 : ℝ) * K (1 / 20)) ^ 1 ≤ (10 : ℝ) ^ 55 := by
        rw [pow_one]
        calc (9 / 4 : ℝ) * K (1 / 20) ≤ (10 : ℝ) * (10 : ℝ) ^ 54 :=
              mul_le_mul (by norm_num) hK54 hK_pos.le (by norm_num)
          _ = (10 : ℝ) ^ 55 := (pow_succ' _ _).symm
      exact rpow_contra_n2200_v5n (by decide) (by decide) (by decide) (by positivity) hn_gt hn_lt hB_le (by decide)

/-- **Block 6 (Theorem 6.2 — `V5S-4E`, Pure-Mathlib `ERH × Baker` & Super-Norton Tier C)**:
1. Feeds `baker_imp_effective_abc_eps_one` (`K(1) = 2 * C`) into
   `explicit_super_norton_grh_abc_spread_degree_trilemma` to yield a direct `→ False` under
   `ExplicitGRHThetaAPStmt` + `BakerExplicitABC` at the sharp cutoff
   `max (⌊2 * C⌋₊ + 1) (P_grh c (⌈D * M⌉₊ + 2) β A)`;
2. Plugs `β = 1 / 2` into `opn_radical_lt_rpow_of_norton_scale_and_poly_spread` to kill Tier C
   (`n ≤ (radical n) ^ 2`) directly under `SuperNortonHighExpCountStmt` with ZERO `abc`! -/
theorem erh_baker_spread_degree_and_super_norton_tier_C_impossible :
    (∀ {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ}, ExplicitGRHSuperNortonBridgeStmt P_grh →
       ∀ {c C A D β : ℝ}, 0 < c → 0 < C → 0 < A → 0 < D → β < 2 →
       ∀ (M : ℕ), 1 ≤ M → ExplicitGRHThetaAPStmt c →
       (∀ ε : ℝ, 0 < ε → ∀ a b c' : ℕ, 0 < a → 0 < b → a + b = c' → Nat.Coprime a b →
         (c' : ℝ) < C * ε ^ (-(omega (a * b * c') : ℤ)) * (radical (a * b * c') : ℝ) ^ (1 + ε)) →
       ∀ {n : ℕ}, Odd n → Nat.Perfect n →
       max (⌊2 * C⌋₊ + 1) (P_grh c (⌈D * (M : ℝ)⌉₊ + 2) β A) ≤ n.minFac →
       (omega n : ℝ) ≤ (n.minFac : ℝ) ^ A →
       (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D →
       ((n.primeFactors.filter fun q ↦
         M < omega (σ 1 (q ^ (n.factorization q)))).card : ℝ) ≤ (n.minFac : ℝ) ^ β → False) ∧
    (SuperNortonHighExpCountStmt → ∀ {C_ω D : ℝ}, 0 < C_ω → 0 < D →
      ∃ P₀ : ℕ, ∀ {n : ℕ}, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (omega n : ℝ) ≤ C_ω * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D →
        n ≤ (radical n) ^ 2 → False) := by
  constructor
  · intro P_grh hBridge c C A D β hc hC hA hD hβ M _ hθ hBaker n hodd hperf hmin hω hP1 hdeg
    let K : ℝ → ℝ := fun ε ↦ if ε = 1 then 2 * C else bakerSharpABCConst C ε
    have hABC : EffectiveABCConjectureStmt K := by
      intro ε hε
      by_cases h1 : ε = 1
      · subst h1
        refine ⟨by dsimp only [K]; simp only [↓reduceIte]; positivity, fun a b c' ha hb hab hcop ↦ ?_⟩
        dsimp only [K]; simp only [↓reduceIte]
        have h := baker_imp_effective_abc_eps_one hC hBaker a b c' ha hb hab hcop
        simpa only [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h
      · have hsharp := baker_explicit_abc_imp_effective_abc_sharp C hC hBaker ε hε
        simpa only [K, h1, ↓reduceIte] using hsharp
    have hthresh : grhABCSpreadDegreeThreshold P_grh c K M β A D =
        max (⌊2 * C⌋₊ + 1) (P_grh c (⌈D * (M : ℝ)⌉₊ + 2) β A) := by
      unfold grhABCSpreadDegreeThreshold grhABCComponentRadicalThreshold
      simp only [K, ↓reduceIte]
    have htri := explicit_super_norton_grh_abc_spread_degree_trilemma hBridge hc hθ hABC
      M hβ hA hD n hodd hperf (hthresh ▸ hmin)
    rcases htri with hω_gt | hP1_gt | hdeg_gt
    · exact not_lt_of_ge hω hω_gt
    · exact not_lt_of_ge hP1 hP1_gt
    · exact not_lt_of_ge hdeg hdeg_gt
  · intro hSN C_ω D hC_ω hD
    obtain ⟨P₀, hP₀⟩ := opn_radical_lt_rpow_of_norton_scale_and_poly_spread hSN hC_ω hD
      (by norm_num : (0 : ℝ) < 1 / 2)
    refine ⟨P₀, fun {n} hodd hperf hmin hω hP1 htierC ↦ ?_⟩
    have hrad_lt : (radical n : ℝ) < (n : ℝ) ^ (1 / 2 : ℝ) := hP₀ n hodd hperf hmin hω hP1
    have hsq := pow_lt_pow_left₀ hrad_lt (Nat.cast_nonneg _) (by decide : 2 ≠ 0)
    rw [← Real.rpow_natCast ((n : ℝ) ^ _) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at hsq
    have htier_r : (n : ℝ) ≤ (radical n : ℝ) ^ 2 := by
      have hc : (n : ℝ) ≤ (((radical n) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr htierC
      simpa only [Nat.cast_pow] using hc
    exact not_lt_of_ge htier_r hsq

/-- **Block 6 (Theorem 6.3 — Anti-Spoof & Exact 210-Prime Certificate Filter)**:
Verifies `descartesSpoof` (`198585576189`, `¬ Nat.Prime 22021`, `¬ Nat.Perfect`) alongside
the exact 210-prime certified inequality
`6 ^ 840 < (31 * 10 ^ 26) ^ 4 * ∏_{p ≤ 1296, p prime} p`. -/
theorem descartesSpoof_voie5_nuclear_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) ∧
    (6 ^ 840 < (31 * 10 ^ 26) ^ 4 * (((Finset.Icc 1 1296).filter Nat.Prime).prod id)) := by
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have hnot_pr : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨1159, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h1 | h2 <;> omega
  have hnot_perf : ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs :=
    descartesSpoof_true_radical_eq_and_not_perfect.2
  have hprod_eq : ((Finset.Icc 1 1296).filter Nat.Prime).prod id = primesLe1296List_v5n.prod := by
    rw [filter_primes_Icc_1296_eq_v5n]
    simpa only [List.map_id] using List.prod_toFinset id nodup_primesLe1296_v5n
  refine ⟨⟨hval, hnot_pr, hnot_perf⟩, ?_⟩
  rw [hprod_eq]
  exact pow6_840_lt_cert_1296_v5n

end Strategy.Proofs
end
