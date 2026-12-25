module

public import Assumptions.ExternalConjectures
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.Proofs.AssemblyStatus
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.SuperNortonPastenCoupling

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.DrisNarrowBandTight
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockBAlphaFiveCardThreeAndFourTight
import Strategy.Proofs.LockBGeneralAlphaDeep
import Strategy.Proofs.LockBProductMiracleAndVoletA
import Strategy.Proofs.LockBTightBounds
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.OneRestrainedQ0Three
import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
import Strategy.Proofs.RadicalRegimeH1ClassicABC
import Strategy.Proofs.RadicalWallHalfJointRadical
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.Voie5BakerSharpBridge
import Strategy.Proofs.Voie5OchemRaoWave2Hybrid

/-!
# Voie 5 — Baker-*abc* + Ochem–Rao Impossibilities & Conditional Tier C Closures

Formalization in Lean `v4.37.0` (100% proved, pure standard axioms, zero new global instances
[`IMP-06`], strictly anti-`IMP-12`):

- **Block 1**: Exact certified small-prime absorption lemmas `(4, 1/3)` (`1420`),
  `(5, 1/3)` (`294551`), and `(8, 1/2)` (`52601`).
- **Block 2**: Method 1C sharpened Dris Narrow Band Baker-*abc* + Ochem–Rao impossibility.
- **Block 3**: Lock B (`α ≥ 13, 17`) non-vacuous bounded & sub-power `P.s` Baker impossibility.
- **Block 4**: `3 ∤ n, q₀ ≡ 2 (mod 3), e₀ ≥ 18` Tier C Baker impossibility.
- **Block 5**: Non-vacuous direct Baker `rad(d) ≤ R₀, ω(n) ≤ W` (`a = 0`) impossibility.
- **Block 6**: `EffectiveABC` (`K(1/N)`) Ochem–Rao impossibility bundle for Lock B & `ResLockBAlpha5`.
- **Block 7**: Conditional Tier C closures (`3 ∤ n`, large `p₁`, bounded `ω`, and `H1`).
- **Block 8**: Pure-`ℕ` anti-spoof filter on `descartesSpoof`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Helpers (`_v5i`) -/

private theorem pow_omega_le_of_finset_v5i {B M K : ℕ} (hM : 0 < M) (S : Finset ℕ)
    (hS_pos : ∀ r ∈ S, 0 < r) (hS_le : ∀ r ∈ S, r ≤ B)
    (houtside : ∀ r ∈ M.primeFactors, r ∉ S → B ≤ r)
    (hcert : B ^ S.card ≤ K * ∏ r ∈ S, r) :
    B ^ omega M ≤ K * M := by
  set A : Finset ℕ := M.primeFactors ∩ S
  set D : Finset ℕ := M.primeFactors \ S
  have hdisj : Disjoint A D := Finset.disjoint_iff_inter_eq_empty.mpr (by
    ext x
    simp only [A, D, Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
    tauto)
  have hunion : A ∪ D = M.primeFactors := by
    ext x
    simp only [A, D, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have hA_sub : A ⊆ S := Finset.inter_subset_right
  have hcard : omega M = A.card + D.card := by
    unfold omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hrad : radical M = (∏ r ∈ A, r) * (∏ r ∈ D, r) := by
    unfold radical
    rw [← hunion, Finset.prod_union hdisj]
  have hS_prod : ∏ r ∈ S, r = (∏ r ∈ A, r) * (∏ r ∈ S \ A, r) := by
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hS_card : S.card = A.card + (S \ A).card := by
    rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hA_sub]
  have hprod_SA : ∏ r ∈ S \ A, r ≤ B ^ (S \ A).card := by
    calc
      ∏ r ∈ S \ A, r ≤ ∏ _r ∈ S \ A, B :=
        Finset.prod_le_prod fun r hr ↦ hS_le r (Finset.mem_sdiff.mp hr).1
      _ = B ^ (S \ A).card := Finset.prod_const B
  have hS_pos_prod : 0 < ∏ r ∈ S, r := Finset.prod_pos hS_pos
  have hA_bound : B ^ A.card ≤ K * ∏ r ∈ A, r := by
    have hmul : B ^ A.card * (∏ r ∈ S, r) ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by
      calc
        B ^ A.card * (∏ r ∈ S, r)
          = B ^ A.card * ((∏ r ∈ A, r) * (∏ r ∈ S \ A, r)) := by rw [hS_prod]
        _ ≤ B ^ A.card * ((∏ r ∈ A, r) * B ^ (S \ A).card) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod_SA)
        _ = (∏ r ∈ A, r) * (B ^ A.card * B ^ (S \ A).card) := by ring
        _ = (∏ r ∈ A, r) * B ^ S.card := by rw [← pow_add, ← hS_card]
        _ ≤ (∏ r ∈ A, r) * (K * ∏ r ∈ S, r) := Nat.mul_le_mul_left _ hcert
        _ = (K * ∏ r ∈ A, r) * (∏ r ∈ S, r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul hS_pos_prod
  have hD_bound : B ^ D.card ≤ ∏ r ∈ D, r := by
    calc
      B ^ D.card = ∏ _r ∈ D, B := (Finset.prod_const B).symm
      _ ≤ ∏ r ∈ D, r := Finset.prod_le_prod
          fun r hr ↦ houtside r (Finset.mem_sdiff.mp hr).1 (Finset.mem_sdiff.mp hr).2
  have hrad_le_M : radical M ≤ M := Nat.le_of_dvd hM (radical_dvd_self hM.ne').1
  calc
    B ^ omega M = B ^ A.card * B ^ D.card := by rw [hcard, pow_add]
    _ ≤ (K * ∏ r ∈ A, r) * (∏ r ∈ D, r) := Nat.mul_le_mul hA_bound hD_bound
    _ = K * radical M := by rw [hrad]; ring
    _ ≤ K * M := Nat.mul_le_mul_left K hrad_le_M

private def isPrimeLe128_v5i (n : ℕ) : Bool :=
  decide (2 ≤ n) && ([2, 3, 5, 7, 11] : List ℕ).all fun d ↦ !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe128_v5i {n : ℕ} (hn : n ≤ 128) :
    n.Prime ↔ isPrimeLe128_v5i n = true := by
  simp only [isPrimeLe128_v5i, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  constructor
  · intro hp
    refine ⟨hp.two_le, fun d hd ↦ ?_⟩
    by_cases hdn : d < n
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have hd2 : 2 ≤ d := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · exact Or.inl hdn
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hm_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hm_le11 : n.minFac ≤ 11 := by nlinarith
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hm_mem : n.minFac ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
      have hm2 := hm_prime.two_le
      have hcases :
          n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 ∨
          n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 ∨ n.minFac = 11 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h
      · rw [h]; decide
      · rw [h]; decide
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h]; decide
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h]; decide
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h]; decide
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private def primesLe64List_v5i : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def primesLe125List_v5i : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private theorem prod_primesLe64_eq_v5i :
    ∏ r ∈ primesLe64List_v5i.toFinset, r = 223092870 * 525737919635921 := by
  have hnodup : primesLe64List_v5i.Nodup := by decide
  rw [List.prod_toFinset _ hnodup, List.map_id']
  let A₁ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
  let A₂ : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61]
  have hsp : primesLe64List_v5i = A₁ ++ A₂ := rfl
  have h1 : A₁.prod = 223092870 := by
    dsimp only [A₁]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h2 : A₂.prod = 525737919635921 := by
    dsimp only [A₂]; simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [hsp, List.prod_append, h1, h2]

private theorem prod_primesLe125_eq_v5i :
    ∏ r ∈ primesLe125List_v5i.toFinset, r =
      223092870 * 525737919635921 * 269507126571683752447837 := by
  have hnodup : primesLe125List_v5i.Nodup := by decide
  rw [List.prod_toFinset _ hnodup, List.map_id']
  let A₁ : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
  let A₂ : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61]
  let A₃ : List ℕ := [67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
  have hsp : primesLe125List_v5i = A₁ ++ (A₂ ++ A₃) := rfl
  have h1 : A₁.prod = 223092870 := by
    dsimp only [A₁]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h2 : A₂.prod = 525737919635921 := by
    dsimp only [A₂]; simp only [List.prod_cons, List.prod_nil, mul_one]
  have h3 : A₃.prod = 269507126571683752447837 := by
    dsimp only [A₃]; simp only [List.prod_cons, List.prod_nil, mul_one]
  rw [hsp, List.prod_append, List.prod_append, h1, h2, h3]
  ring

private theorem baker_effective_half_v5i (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) < (20381853 * C) * (radical (a * b * c) : ℝ) ^ (3 / 2 : ℝ) := by
  set M : ℕ := a * b * c
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') (by omega)
  have hR_pos : (0 : ℝ) < (radical M : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hM).2
  have hstep := hBaker (1 / 4) (by norm_num) a b c ha hb hab hcop
  have habs := baker_prime_prod_absorption (ε₀ := 1 / 4) (δ := 1 / 4)
    (by norm_num) (by norm_num) hM
  have hcert := baker_prime_prod_quarter_quarter_cert.2
  have hR_add : (radical M : ℝ) ^ (1 / 4 : ℝ) * (radical M : ℝ) ^ (1 + 1 / 4 : ℝ) =
      (radical M : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hR_pos]
    congr 1
    norm_num
  calc
    (c : ℝ) < C * (1 / 4 : ℝ) ^ (-(omega M : ℤ)) * (radical M : ℝ) ^ (1 + 1 / 4 : ℝ) := hstep
    _ ≤ C * (bakerPrimeProdFactor (1 / 4) (1 / 4) * (radical M : ℝ) ^ (1 / 4 : ℝ)) *
          (radical M : ℝ) ^ (1 + 1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
    _ = (bakerPrimeProdFactor (1 / 4) (1 / 4) * C) *
          ((radical M : ℝ) ^ (1 / 4 : ℝ) * (radical M : ℝ) ^ (1 + 1 / 4 : ℝ)) := by ring
    _ = (bakerPrimeProdFactor (1 / 4) (1 / 4) * C) * (radical M : ℝ) ^ (3 / 2 : ℝ) := by
        rw [hR_add]
    _ ≤ (20381853 * C) * (radical M : ℝ) ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcert hC.le) (by positivity)

/-! ### Block 1 (ORACLE-2-FIXED Table 3.1B) — Certified Small-Prime Absorption Lemmas -/

/-- Certified 18-prime (`≤ 64`) absorption `(4, 1/3)`: `4 ^ (3 * ω(M)) ≤ 1420 ^ 3 * M`. -/
theorem pow_four_omega_cube_le_cert {M : ℕ} (hM : 0 < M) :
    4 ^ (3 * omega M) ≤ 1420 ^ 3 * M := by
  have hpow : 4 ^ (3 * omega M) = 64 ^ omega M := by
    rw [pow_mul]; rfl
  rw [hpow]
  have hlist64 : (List.range 64).filter isPrimeLe128_v5i = primesLe64List_v5i := by decide
  refine pow_omega_le_of_finset_v5i hM primesLe64List_v5i.toFinset (by decide) (by decide) ?_ ?_
  · intro r hr hnot
    by_contra hlt
    have hr64 : r < 64 := by omega
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hbool : isPrimeLe128_v5i r = true := (prime_iff_isPrimeLe128_v5i (by omega)).mp hr_prime
    have hmem : r ∈ primesLe64List_v5i := by
      rw [← hlist64, List.mem_filter, List.mem_range]
      exact ⟨hr64, hbool⟩
    exact hnot (List.mem_toFinset.mpr hmem)
  · have hcard : primesLe64List_v5i.toFinset.card = 18 := by decide
    rw [hcard, prod_primesLe64_eq_v5i]
    norm_num

/-- Certified 30-prime (`≤ 125`) tight absorption `(5, 1/3)`: `5 ^ (3 * ω(M)) ≤ 294551 ^ 3 * M`. -/
theorem pow_five_omega_cube_le_cert {M : ℕ} (hM : 0 < M) :
    5 ^ (3 * omega M) ≤ 294551 ^ 3 * M := by
  have hpow : 5 ^ (3 * omega M) = 125 ^ omega M := by
    rw [pow_mul]; rfl
  rw [hpow]
  have hlist125 : (List.range 125).filter isPrimeLe128_v5i = primesLe125List_v5i := by decide
  refine pow_omega_le_of_finset_v5i hM primesLe125List_v5i.toFinset (by decide) (by decide) ?_ ?_
  · intro r hr hnot
    by_contra hlt
    have hr125 : r < 125 := by omega
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hbool : isPrimeLe128_v5i r = true := (prime_iff_isPrimeLe128_v5i (by omega)).mp hr_prime
    have hmem : r ∈ primesLe125List_v5i := by
      rw [← hlist125, List.mem_filter, List.mem_range]
      exact ⟨hr125, hbool⟩
    exact hnot (List.mem_toFinset.mpr hmem)
  · have hcard : primesLe125List_v5i.toFinset.card = 30 := by decide
    rw [hcard, prod_primesLe125_eq_v5i]
    norm_num

/-- Certified 18-prime (`≤ 64`) corrected absorption `(8, 1/2)`: `8 ^ (2 * ω(M)) ≤ 52601 ^ 2 * M`. -/
theorem pow_eight_omega_sq_le_cert {M : ℕ} (hM : 0 < M) :
    8 ^ (2 * omega M) ≤ 52601 ^ 2 * M := by
  have hpow : 8 ^ (2 * omega M) = 64 ^ omega M := by
    rw [pow_mul]; rfl
  rw [hpow]
  have hlist64 : (List.range 64).filter isPrimeLe128_v5i = primesLe64List_v5i := by decide
  refine pow_omega_le_of_finset_v5i hM primesLe64List_v5i.toFinset (by decide) (by decide) ?_ ?_
  · intro r hr hnot
    by_contra hlt
    have hr64 : r < 64 := by omega
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hbool : isPrimeLe128_v5i r = true := (prime_iff_isPrimeLe128_v5i (by omega)).mp hr_prime
    have hmem : r ∈ primesLe64List_v5i := by
      rw [← hlist64, List.mem_filter, List.mem_range]
      exact ⟨hr64, hbool⟩
    exact hnot (List.mem_toFinset.mpr hmem)
  · have hcard : primesLe64List_v5i.toFinset.card = 18 := by decide
    rw [hcard, prod_primesLe64_eq_v5i]
    norm_num

/-! ### Block 2 (`F7-7A`, ORACLE-2-FIXED Method 1C) — Sharpened Dris Narrow Band Impossibility -/

private theorem narrow_band_n_lt_q_pow_6e_v5i {n q : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq_prime : q.Prime) (hq7 : 7 ≤ q) (he1 : 1 ≤ P.m.factorization q)
    (hs1 : P.s = 1) (hu_eq : P.u = q ^ P.m.factorization q)
    (hp_eq : P.p = σ 1 (q ^ (2 * P.m.factorization q))) (h2v2 : 2 * P.v ^ 2 = P.p + 1) :
    n < q ^ (6 * P.m.factorization q) := by
  set e : ℕ := P.m.factorization q
  set Q : ℕ := q ^ (2 * e)
  have hQ_pos : 0 < Q := pow_pos hq_prime.pos (2 * e)
  have hQ_ge7 : 7 ≤ Q := by
    calc 7 ≤ q := hq7
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * e) := Nat.pow_le_pow_right hq_prime.pos (by omega)
  have h6p_lt : 6 * P.p < 7 * Q := by
    rw [hp_eq]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq_prime (2 * e)
    have hle : 6 * q ≤ 7 * (q - 1) := by omega
    have hmul : (q - 1) * (6 * σ 1 (q ^ (2 * e))) < (q - 1) * (7 * Q) := by
      calc (q - 1) * (6 * σ 1 (q ^ (2 * e))) = 6 * ((q - 1) * σ 1 (q ^ (2 * e))) := by ring
        _ < 6 * (q * Q) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = (6 * q) * Q := by ring
        _ ≤ (7 * (q - 1)) * Q := Nat.mul_le_mul_right Q hle
        _ = (q - 1) * (7 * Q) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2n_eq : 2 * n = P.p * (P.p + 1) * Q := by
    have hm2 : P.m ^ 2 = Q * P.v ^ 2 := by
      dsimp only [OddPerfectParams.m, Q]
      rw [hs1, one_mul, hu_eq, mul_pow, ← pow_mul, mul_comm e 2]
    calc 2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]
      _ = P.p * (2 * P.v ^ 2) * Q := by rw [hα1, pow_one, hm2]; ring
      _ = P.p * (P.p + 1) * Q := by rw [h2v2]
  have h72n_lt : 72 * n < 72 * Q ^ 3 := by
    have h6p6_lt : 6 * P.p + 6 < 8 * Q := by omega
    have hprod := Nat.mul_lt_mul_of_lt_of_lt h6p_lt h6p6_lt
    calc 72 * n = 36 * (2 * n) := by ring
      _ = ((6 * P.p) * (6 * P.p + 6)) * Q := by rw [h2n_eq]; ring
      _ < ((7 * Q) * (8 * Q)) * Q := Nat.mul_lt_mul_of_pos_right hprod hQ_pos
      _ = 56 * Q ^ 3 := by ring
      _ < 72 * Q ^ 3 := Nat.mul_lt_mul_of_pos_right (by decide : 56 < 72) (pow_pos hQ_pos 3)
  have hn_Q3 : n < Q ^ 3 := Nat.lt_of_mul_lt_mul_left h72n_lt
  dsimp only [Q] at hn_Q3
  rwa [← pow_mul, show 2 * e * 3 = 6 * e by ring] at hn_Q3

private theorem narrow_band_method1C_core_v5i
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {kN kC : ℕ} (hk1 : 1320 + 270 * kC ≤ 13 * kN)
    (hk2 : 1065 + 90 * kC ≤ 5 * kN)
    (hk3 : 15840 + 1440 * kC ≤ 79 * kN)
    (hC_le : C ≤ (10 : ℝ) ^ kC)
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hn_gt : 10 ^ kN < n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hm_lt : P.m < P.p) : False := by
  obtain ⟨hs1, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  obtain ⟨q, hq_mem, hu_eq, he8, hfree, _, _, _⟩ :=
    dris_narrow_band_baker_abc_bounds C hC hBaker n hodd hperf P hα1 hm_lt
  obtain ⟨_, _, _, _, _, _, _, _, _, _, q', hq'_mem, hq'7, _, _, _, hu'_eq, _, hp'_eq, h2v2',
    _, _, h3pow', hbranch1, hbranch3⟩ := dris_narrow_band_unconditional_tight n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := by
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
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
  have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_prime.one_le
  obtain ⟨_, _, hW_ub⟩ := narrowBandBakerOmega_bounds n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  change W ≤ 1 + omega (q - 2) + omega (q - 1) + omega P.v at hW_ub
  have hn_lt_nat : n < q ^ (6 * e) :=
    narrow_band_n_lt_q_pow_6e_v5i P hα1 hq_prime hq'7 (by omega) hs1 hu_eq hp'_eq h2v2'
  have hn_lt_r : (n : ℝ) < (q : ℝ) ^ (6 * e) := by exact_mod_cast hn_lt_nat
  have hn_gt_r : (10 : ℝ) ^ kN < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hn_gt
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  by_cases hq7 : q = 7
  · -- Branch 1: `q = 7`, zero prime-product factor (`W ≤ 4 + ω(v)`), `ε = 1/3`, `9^15 ≤ 7^17`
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
      have h1 := hW_ub
      rw [hq7] at h1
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
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3W_r (pow_pos hC 3)) (by positivity)
          _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((7 : ℝ) * (7 : ℝ) ^ (4 * e + 12)) := by ring
          _ = ((3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * ((7 : ℝ) ^ 10 * (7 : ℝ) ^ (4 * e + 3)) := by
              rw [← pow_succ', ← pow_add]; congr 2; ring
          _ = ((7 : ℝ) ^ 10 * (3 : ℝ) ^ 12 * C ^ 3 * (9 : ℝ) ^ e) * (7 : ℝ) ^ (4 * e + 3) := by ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have h7_13e : (7 : ℝ) ^ (13 * e) < (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45 := by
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
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hcoef_220 : (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 ≤ (10 : ℝ) ^ 220 := by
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
      calc (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 ≤ (10 : ℝ) ^ 130 * (10 : ℝ) ^ 90 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 220 := by rw [← pow_add]
    have h7_13e_ten : (7 : ℝ) ^ (13 * e) < (10 : ℝ) ^ (220 + 45 * kC) := by
      have hC45 : C ^ 45 ≤ (10 : ℝ) ^ (45 * kC) := by
        calc C ^ 45 ≤ ((10 : ℝ) ^ kC) ^ 45 := pow_le_pow_left₀ hC.le hC_le 45
          _ = (10 : ℝ) ^ (45 * kC) := by rw [← pow_mul, mul_comm]
      calc (7 : ℝ) ^ (13 * e) < (7 : ℝ) ^ 150 * (3 : ℝ) ^ 180 * C ^ 45 := h7_13e
        _ ≤ (10 : ℝ) ^ 220 * (10 : ℝ) ^ (45 * kC) :=
            mul_le_mul hcoef_220 hC45 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (220 + 45 * kC) := by rw [← pow_add]
    have hn13_lt : (n : ℝ) ^ 13 < (10 : ℝ) ^ (13 * kN) := by
      rw [hq7] at hn_lt_r
      calc (n : ℝ) ^ 13 < ((7 : ℝ) ^ (6 * e)) ^ 13 :=
            pow_lt_pow_left₀ hn_lt_r (Nat.cast_nonneg _) (by decide)
        _ = ((7 : ℝ) ^ (13 * e)) ^ 6 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ < ((10 : ℝ) ^ (220 + 45 * kC)) ^ 6 := pow_lt_pow_left₀ h7_13e_ten (by positivity) (by decide)
        _ = (10 : ℝ) ^ (1320 + 270 * kC) := by rw [← pow_mul]; congr 1; ring
        _ ≤ (10 : ℝ) ^ (13 * kN) := pow_le_pow_right₀ (by norm_num) hk1
    have hn13_gt : (10 : ℝ) ^ (13 * kN) < (n : ℝ) ^ 13 := by
      calc (10 : ℝ) ^ (13 * kN) = ((10 : ℝ) ^ kN) ^ 13 := by rw [← pow_mul, mul_comm]
        _ < (n : ℝ) ^ 13 := pow_lt_pow_left₀ hn_gt_r (by positivity) (by decide)
    exact lt_asymm hn13_lt hn13_gt
  · -- Branch 2: `q ≥ 11`, `ε = 1/5` with 30-prime cert `294551` and `5^6 ≤ 3^9`
    have hq_odd : Odd q := hq_prime.odd_of_ne_two (by omega)
    have hq11 : 11 ≤ q := by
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
    have h5_30W : 5 ^ (30 * W) < (5 * 294551) ^ 30 * 9 ^ (15 * e) * q ^ 35 := by
      have h5N : 5 ^ (30 * omega N) ≤ 294551 ^ 30 * q ^ 20 := by
        have h1 := Nat.pow_le_pow_left (pow_five_omega_cube_le_cert hN_pos) 10
        rw [← pow_mul, mul_pow, ← pow_mul, show 3 * omega N * 10 = 30 * omega N by ring] at h1
        have hN10 : N ^ 10 ≤ q ^ 20 := by
          calc N ^ 10 ≤ (q ^ 2) ^ 10 := Nat.pow_le_pow_left hN_lt_q2.le 10
            _ = q ^ 20 := by rw [← pow_mul]
        exact le_trans h1 (Nat.mul_le_mul_left _ hN10)
      have h5v : 5 ^ (30 * omega P.v) < 9 ^ (15 * e) * q ^ 15 := by
        have h56 : 5 ^ 6 ≤ 27 ^ 3 := by norm_num
        have h27eq : 27 ^ omega P.v = 3 ^ (3 * omega P.v) := by
          have h33 : (27 : ℕ) = 3 ^ 3 := by decide
          rw [h33, ← pow_mul]
        calc 5 ^ (30 * omega P.v) = ((5 ^ 6) ^ omega P.v) ^ 5 := by
              rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ ≤ ((27 ^ 3) ^ omega P.v) ^ 5 := Nat.pow_le_pow_left (Nat.pow_le_pow_left h56 _) 5
          _ = (3 ^ (3 * omega P.v)) ^ 15 := by
              rw [← pow_mul, ← pow_mul, ← h27eq, ← pow_mul]; congr 1; ring
          _ < (9 ^ e * q) ^ 15 := Nat.pow_lt_pow_left h3pow' (by decide)
          _ = 9 ^ (15 * e) * q ^ 15 := by rw [mul_pow, ← pow_mul, mul_comm e 15]
      calc 5 ^ (30 * W) ≤ 5 ^ (30 * (1 + omega N + omega P.v)) :=
            Nat.pow_le_pow_right (by decide : 0 < 5) (Nat.mul_le_mul_left 30 hW_ub')
        _ = 5 ^ 30 * 5 ^ (30 * omega N) * 5 ^ (30 * omega P.v) := by
            rw [mul_add, mul_add, mul_one, pow_add, pow_add]
        _ ≤ 5 ^ 30 * (294551 ^ 30 * q ^ 20) * 5 ^ (30 * omega P.v) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h5N)
        _ < 5 ^ 30 * (294551 ^ 30 * q ^ 20) * (9 ^ (15 * e) * q ^ 15) :=
            Nat.mul_lt_mul_of_pos_left h5v (by positivity)
        _ = (5 * 294551) ^ 30 * 9 ^ (15 * e) * (q ^ 20 * q ^ 15) := by rw [mul_pow]; ring
        _ = (5 * 294551) ^ 30 * 9 ^ (15 * e) * q ^ 35 := by rw [← pow_add]
    have h15 := hfree (1 / 5) (by norm_num)
    have hinv5 : (1 / 5 : ℝ) ^ (-(W : ℤ)) = (5 : ℝ) ^ W := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h65 : (1 : ℝ) + 1 / 5 = 6 / 5 := by norm_num
    rw [hinv5, h65] at h15
    have hpow30 := pow_lt_pow_left₀ h15 (by positivity) (by decide : 30 ≠ 0)
    have hrpow30 : (((q ^ (e + 3) : ℕ) : ℝ) ^ (6 / 5 : ℝ)) ^ (30 : ℕ) = (q : ℝ) ^ (36 * e + 108) := by
      rw [← Real.rpow_natCast (((q ^ (e + 3) : ℕ) : ℝ) ^ (6 / 5 : ℝ)) 30,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h36 : (6 / 5 : ℝ) * ((30 : ℕ) : ℝ) = ((36 : ℕ) : ℝ) := by norm_num
      rw [h36, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
      congr 1; ring
    have h5_30W_r : ((5 : ℝ) ^ W) ^ 30 < (5 * 294551 : ℝ) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 35 := by
      have hcast : ((5 ^ (30 * W) : ℕ) : ℝ) < (((5 * 294551) ^ 30 * 9 ^ (15 * e) * q ^ 35 : ℕ) : ℝ) := by
        exact_mod_cast h5_30W
      rw [← pow_mul, mul_comm W 30]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    rw [← pow_mul, mul_pow, mul_pow, hrpow30] at hpow30
    have hbase_q : (q : ℝ) ^ (24 * e) < (5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 113 := by
      have hcomb : (q : ℝ) ^ (24 * e) * (q : ℝ) ^ (36 * e + 30) <
          ((5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 113) * (q : ℝ) ^ (36 * e + 30) := by
        calc (q : ℝ) ^ (24 * e) * (q : ℝ) ^ (36 * e + 30)
            = (q : ℝ) ^ ((2 * e + 1) * 30) := by rw [← pow_add]; congr 1; ring
          _ < C ^ 30 * ((5 : ℝ) ^ W) ^ 30 * (q : ℝ) ^ (36 * e + 108) := hpow30
          _ < C ^ 30 * ((5 * 294551 : ℝ) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 35) *
                (q : ℝ) ^ (36 * e + 108) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h5_30W_r (pow_pos hC 30)) (by positivity)
          _ = (5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * ((q : ℝ) ^ 35 * (q : ℝ) ^ (36 * e + 108)) := by
              rw [mul_pow]; ring
          _ = ((5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 113) * (q : ℝ) ^ (36 * e + 30) := by
              have hq_exp : (q : ℝ) ^ 35 * (q : ℝ) ^ (36 * e + 108) =
                  (q : ℝ) ^ 113 * (q : ℝ) ^ (36 * e + 30) := by
                rw [← pow_add, ← pow_add]; congr 1; ring
              rw [hq_exp]; ring
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    have hC30 : (5 * 294551 * C) ^ 30 ≤ (10 : ℝ) ^ (210 + 30 * kC) := by
      have h1 : (5 * 294551 : ℝ) * C ≤ (10 : ℝ) ^ (7 + kC) := by
        calc (5 * 294551 : ℝ) * C ≤ (10 : ℝ) ^ 7 * (10 : ℝ) ^ kC :=
              mul_le_mul (by norm_num) hC_le hC.le (by positivity)
          _ = (10 : ℝ) ^ (7 + kC) := by rw [← pow_add]
      calc (5 * 294551 * C) ^ 30 ≤ ((10 : ℝ) ^ (7 + kC)) ^ 30 := pow_le_pow_left₀ (by positivity) h1 30
        _ = (10 : ℝ) ^ (210 + 30 * kC) := by rw [← pow_mul]; congr 1; ring
    by_cases hq11_eq : q = 11
    · -- Subcase 2a: `q = 11`, `e ≥ 11`, `9^15 ≤ 11^14`
      have he11 : 11 ≤ e := (hbranch3 (by omega)).2.1
      have h915 : (9 : ℝ) ^ 15 ≤ (11 : ℝ) ^ 14 := by norm_num
      have h9_shift : (9 : ℝ) ^ (15 * e) ≤ (9 : ℝ) ^ 165 * (11 : ℝ) ^ (14 * (e - 11)) := by
        have hsplit : 15 * e = 165 + 15 * (e - 11) := by omega
        rw [hsplit, pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (9 : ℝ) ^ (15 * (e - 11)) = ((9 : ℝ) ^ 15) ^ (e - 11) := by rw [← pow_mul]
          _ ≤ ((11 : ℝ) ^ 14) ^ (e - 11) := pow_le_pow_left₀ (by positivity) h915 _
          _ = (11 : ℝ) ^ (14 * (e - 11)) := by rw [← pow_mul]
      rw [hq11_eq] at hbase_q hn_lt_r
      have h11_10e : (11 : ℝ) ^ (10 * e) < (10 : ℝ) ^ (355 + 30 * kC) := by
        have h9_165 : (9 : ℝ) ^ 165 ≤ (10 : ℝ) ^ 165 := pow_le_pow_left₀ (by norm_num) (by norm_num) 165
        have h2_19 : (5 * 294551 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 190 := by
          have h1 : (5 * 294551 : ℝ) ≤ 2 * (10 : ℝ) ^ 6 := by norm_num
          have h2 : (2 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 10 := by norm_num
          calc (5 * 294551 : ℝ) ^ 30 ≤ (2 * (10 : ℝ) ^ 6) ^ 30 := pow_le_pow_left₀ (by norm_num) h1 30
            _ = (2 : ℝ) ^ 30 * (10 : ℝ) ^ 180 := by rw [mul_pow, ← pow_mul]
            _ ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 180 := mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = (10 : ℝ) ^ 190 := by rw [← pow_add]
        have hC30' : (5 * 294551 * C) ^ 30 ≤ (10 : ℝ) ^ (190 + 30 * kC) := by
          have hCpow : C ^ 30 ≤ (10 : ℝ) ^ (30 * kC) := by
            calc C ^ 30 ≤ ((10 : ℝ) ^ kC) ^ 30 := pow_le_pow_left₀ hC.le hC_le 30
              _ = (10 : ℝ) ^ (30 * kC) := by rw [← pow_mul, mul_comm]
          rw [mul_pow]
          calc (5 * 294551 : ℝ) ^ 30 * C ^ 30 ≤ (10 : ℝ) ^ 190 * (10 : ℝ) ^ (30 * kC) :=
                mul_le_mul h2_19 hCpow (by positivity) (by positivity)
            _ = (10 : ℝ) ^ (190 + 30 * kC) := by rw [← pow_add]
        have hexp_ge : 10 * e + (14 * (e - 11) + 113) ≤ 24 * e := by omega
        have hcomb : (11 : ℝ) ^ (10 * e) * (11 : ℝ) ^ (14 * (e - 11) + 113) <
            (10 : ℝ) ^ (355 + 30 * kC) * (11 : ℝ) ^ (14 * (e - 11) + 113) := by
          calc (11 : ℝ) ^ (10 * e) * (11 : ℝ) ^ (14 * (e - 11) + 113)
              = (11 : ℝ) ^ (10 * e + (14 * (e - 11) + 113)) := (pow_add _ _ _).symm
            _ ≤ (11 : ℝ) ^ (24 * e) := pow_le_pow_right₀ (by norm_num) hexp_ge
            _ < (5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * (11 : ℝ) ^ 113 := hbase_q
            _ ≤ (5 * 294551 * C) ^ 30 * ((9 : ℝ) ^ 165 * (11 : ℝ) ^ (14 * (e - 11))) * (11 : ℝ) ^ 113 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9_shift (by positivity)) (by positivity)
            _ = ((5 * 294551 * C) ^ 30 * (9 : ℝ) ^ 165) * (11 : ℝ) ^ (14 * (e - 11) + 113) := by
                rw [pow_add]; ring
            _ ≤ ((10 : ℝ) ^ (190 + 30 * kC) * (10 : ℝ) ^ 165) * (11 : ℝ) ^ (14 * (e - 11) + 113) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hC30' h9_165 (by positivity) (by positivity)) (by positivity)
            _ = (10 : ℝ) ^ (355 + 30 * kC) * (11 : ℝ) ^ (14 * (e - 11) + 113) := by
                rw [← pow_add]; congr 2; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hn5_lt : (n : ℝ) ^ 5 < (10 : ℝ) ^ (5 * kN) := by
        calc (n : ℝ) ^ 5 < ((11 : ℝ) ^ (6 * e)) ^ 5 :=
              pow_lt_pow_left₀ hn_lt_r (Nat.cast_nonneg _) (by decide)
          _ = ((11 : ℝ) ^ (10 * e)) ^ 3 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ < ((10 : ℝ) ^ (355 + 30 * kC)) ^ 3 := pow_lt_pow_left₀ h11_10e (by positivity) (by decide)
          _ = (10 : ℝ) ^ (1065 + 90 * kC) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (10 : ℝ) ^ (5 * kN) := pow_le_pow_right₀ (by norm_num) hk2
      have hn5_gt : (10 : ℝ) ^ (5 * kN) < (n : ℝ) ^ 5 := by
        calc (10 : ℝ) ^ (5 * kN) = ((10 : ℝ) ^ kN) ^ 5 := by rw [← pow_mul, mul_comm]
          _ < (n : ℝ) ^ 5 := pow_lt_pow_left₀ hn_gt_r (by positivity) (by decide)
      exact lt_asymm hn5_lt hn5_gt
    · -- Subcase 2b: `q ≥ 13`, `e ≥ 8`, `9^15 ≤ 13^13 ≤ q^13`
      have hq13 : 13 ≤ q := by rcases hq_odd with ⟨t, ht⟩; omega
      have h915 : (9 : ℝ) ^ 15 ≤ (q : ℝ) ^ 13 := by
        have h1 : (9 : ℝ) ^ 15 ≤ (13 : ℝ) ^ 13 := by norm_num
        have h2 : (13 : ℝ) ^ 13 ≤ (q : ℝ) ^ 13 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) 13
        exact le_trans h1 h2
      have h9_shift : (9 : ℝ) ^ (15 * e) ≤ (9 : ℝ) ^ 120 * (q : ℝ) ^ (13 * (e - 8)) := by
        have hsplit : 15 * e = 120 + 15 * (e - 8) := by omega
        rw [hsplit, pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc (9 : ℝ) ^ (15 * (e - 8)) = ((9 : ℝ) ^ 15) ^ (e - 8) := by rw [← pow_mul]
          _ ≤ ((q : ℝ) ^ 13) ^ (e - 8) := pow_le_pow_left₀ (by positivity) h915 _
          _ = (q : ℝ) ^ (13 * (e - 8)) := by rw [← pow_mul]
      have hq_11e : (q : ℝ) ^ (11 * e - 9) < (10 : ℝ) ^ (330 + 30 * kC) := by
        have h9_120 : (9 : ℝ) ^ 120 ≤ (10 : ℝ) ^ 120 := pow_le_pow_left₀ (by norm_num) (by norm_num) 120
        have hexp_eq : (11 * e - 9) + (13 * (e - 8) + 113) = 24 * e := by omega
        have hcomb : (q : ℝ) ^ (11 * e - 9) * (q : ℝ) ^ (13 * (e - 8) + 113) <
            (10 : ℝ) ^ (330 + 30 * kC) * (q : ℝ) ^ (13 * (e - 8) + 113) := by
          calc (q : ℝ) ^ (11 * e - 9) * (q : ℝ) ^ (13 * (e - 8) + 113)
              = (q : ℝ) ^ (24 * e) := by rw [← pow_add, hexp_eq]
            _ < (5 * 294551 * C) ^ 30 * (9 : ℝ) ^ (15 * e) * (q : ℝ) ^ 113 := hbase_q
            _ ≤ (5 * 294551 * C) ^ 30 * ((9 : ℝ) ^ 120 * (q : ℝ) ^ (13 * (e - 8))) * (q : ℝ) ^ 113 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9_shift (by positivity)) (by positivity)
            _ = ((5 * 294551 * C) ^ 30 * (9 : ℝ) ^ 120) * (q : ℝ) ^ (13 * (e - 8) + 113) := by
                rw [pow_add]; ring
            _ ≤ ((10 : ℝ) ^ (210 + 30 * kC) * (10 : ℝ) ^ 120) * (q : ℝ) ^ (13 * (e - 8) + 113) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hC30 h9_120 (by positivity) (by positivity)) (by positivity)
            _ = (10 : ℝ) ^ (330 + 30 * kC) * (q : ℝ) ^ (13 * (e - 8) + 113) := by
                rw [← pow_add]; congr 2; ring
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
      have hn79_lt : (n : ℝ) ^ 79 < (10 : ℝ) ^ (79 * kN) := by
        calc (n : ℝ) ^ 79 < ((q : ℝ) ^ (6 * e)) ^ 79 :=
              pow_lt_pow_left₀ hn_lt_r (Nat.cast_nonneg _) (by decide)
          _ = (q : ℝ) ^ (79 * (6 * e)) := by rw [← pow_mul, mul_comm]
          _ ≤ (q : ℝ) ^ (48 * (11 * e - 9)) := pow_le_pow_right₀ hq_ge1_r (by omega)
          _ = ((q : ℝ) ^ (11 * e - 9)) ^ 48 := by rw [← pow_mul, mul_comm 48]
          _ < ((10 : ℝ) ^ (330 + 30 * kC)) ^ 48 := pow_lt_pow_left₀ hq_11e (by positivity) (by decide)
          _ = (10 : ℝ) ^ (15840 + 1440 * kC) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (10 : ℝ) ^ (79 * kN) := pow_le_pow_right₀ (by norm_num) hk3
      have hn79_gt : (10 : ℝ) ^ (79 * kN) < (n : ℝ) ^ 79 := by
        calc (10 : ℝ) ^ (79 * kN) = ((10 : ℝ) ^ kN) ^ 79 := by rw [← pow_mul, mul_comm]
          _ < (n : ℝ) ^ 79 := pow_lt_pow_left₀ hn_gt_r (by positivity) (by decide)
      exact lt_asymm hn79_lt hn79_gt

/-- **Method 1C Sharpened Dris Narrow Band Baker-*abc* Impossibility** (splits `q = 7`
[zero prime-product factor, `ε = 1/3`, `9^15 ≤ 7^17`] vs `q = 11, e ≥ 11` and `q ≥ 13, e ≥ 8`
[`ε = 1/5`, 30-prime cert `294551`]):
- `False` under Ochem–Rao `10^1500` for `C ≤ 10^67`;
- `False` under `OchemRaoUpdatedLowerBoundStmt` (`10^2200`) for `C ≤ 10^100`! -/
theorem dris_narrow_band_baker_method1C_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    (OchemRaoLowerBoundStmt → C ≤ (10 : ℝ) ^ 67 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → False) ∧
    (OchemRaoUpdatedLowerBoundStmt → C ≤ (10 : ℝ) ^ 100 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.α = 1 → P.m < P.p → False) :=
  ⟨fun hOR hC67 n hodd hperf P hα1 hm_lt ↦
      narrow_band_method1C_core_v5i C hC hBaker (by decide) (by decide) (by decide) hC67
        n hodd hperf (hOR n hodd hperf).1 P hα1 hm_lt,
    fun hOR hC100 n hodd hperf P hα1 hm_lt ↦
      narrow_band_method1C_core_v5i C hC hBaker (by decide) (by decide) (by decide) hC100
        n hodd hperf (hOR n hodd hperf).1 P hα1 hm_lt⟩

/-! ### Block 3 (`F7-7B`, ORACLE-2-FIXED) — Lock B (`α ≥ 13, 17`) Non-Vacuous Bounded & Sub-Power `P.s` Impossibility -/

/-- **Lock B (`α ≥ 13, 17`) Baker-*abc* Bound & Ochem–Rao Impossibility** (ZERO `ω(n)` bound!,
reuses existing 54-prime `baker_prime_prod_quarter_quarter_cert` `K(1/2) ≤ 20381853 * C`,
uses TRUE `2 * s * v^2 < (5/4) * p^α`, ONLY non-vacuous `P.s ≤ S₀` and `P.s ≤ P.p ^ θ` regimes!):
1. Universal parametric bound: `(P.p : ℝ) ^ ((P.α - 8 : ℝ) / 4) < 20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))`;
2. Uniform `13 ≤ P.α, P.s ≤ 10^71` & `17 ≤ P.α, P.s ≤ 10^107` (`C ≤ 10^10`, `10^2200`) → `False`;
3. Sub-power `P.α = 13 ∧ P.s ≤ P.p` (`C ≤ 10^21`), `P.α = 17 ∧ P.s ≤ P.p^2` (`C ≤ 10^25`),
   `P.α = 21 ∧ P.s ≤ P.p^3` (`C ≤ 10^28`), `P.α = 41 ∧ P.s ≤ P.p^8` (`C ≤ 10^33`) → `False`! -/
theorem lock_b_bounded_and_subpower_s_baker_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    (∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 9 ≤ P.α →
      (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) <
        20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) ∧
    (OchemRaoUpdatedLowerBoundStmt → C ≤ (10 : ℝ) ^ 10 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
        ((13 ≤ P.α → P.s ≤ 10 ^ 71 → False) ∧
         (17 ≤ P.α → P.s ≤ 10 ^ 107 → False))) ∧
    (OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
        ((P.α = 13 → P.s ≤ P.p → C ≤ (10 : ℝ) ^ 21 → False) ∧
         (P.α = 17 → P.s ≤ P.p ^ 2 → C ≤ (10 : ℝ) ^ 25 → False) ∧
         (P.α = 21 → P.s ≤ P.p ^ 3 → C ≤ (10 : ℝ) ^ 28 → False) ∧
         (P.α = 41 → P.s ≤ P.p ^ 8 → C ≤ (10 : ℝ) ^ 33 → False))) := by
  have hpart1 : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 9 ≤ P.α →
      (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) <
        20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) := by
    intro n _ _ P hα9
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hs_pos_r : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
    have hv_pos_r : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
    set b : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
    set c : ℕ := P.p ^ (P.α + 1)
    have hb_pos : 0 < b := Nat.mul_pos (by omega)
      (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
    have hsum : 1 + b = c := by
      dsimp only [b, c]
      rw [← P.hsigma_p]
      exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have hcop : Nat.Coprime 1 b := Nat.coprime_one_left b
    have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
    have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := by
      have := P.hp4
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hrad_le_nat : radical (1 * b * c) ≤ ((P.p - 1) / 2) * P.s * P.v * P.p := by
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
      have h4p_le : 4 * P.p ≤ 5 * (P.p - 1) := by omega
      have hmul : (P.p - 1) * (8 * P.s * P.v ^ 2) < (P.p - 1) * (5 * P.p ^ P.α) := by
        calc (P.p - 1) * (8 * P.s * P.v ^ 2) = 4 * b := by dsimp only [b]; ring
          _ < 4 * P.p ^ (P.α + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
          _ = (4 * P.p) * P.p ^ P.α := by rw [pow_succ]; ring
          _ ≤ (5 * (P.p - 1)) * P.p ^ P.α := Nat.mul_le_mul_right _ h4p_le
          _ = (P.p - 1) * (5 * P.p ^ P.α) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hR_pos : (0 : ℝ) < (radical (1 * b * c) : ℝ) := by
      have hpos : 0 < 1 * b * c := Nat.mul_pos (Nat.mul_pos zero_lt_one hb_pos) (pow_pos P.hp_prime.pos _)
      exact Nat.cast_pos.mpr (radical_dvd_self hpos.ne').2
    have hR_sq_lt : (radical (1 * b * c) : ℝ) ^ 2 <
        (5 * (P.s : ℝ) / 32) * (P.p : ℝ) ^ (P.α + 4) := by
      have hhalf_lt : ((P.p - 1) / 2 : ℕ) * 2 < P.p := by omega
      have hhalf_r : (((P.p - 1) / 2 : ℕ) : ℝ) < (P.p : ℝ) / 2 := by
        have h : (((P.p - 1) / 2 : ℕ) : ℝ) * 2 < (P.p : ℝ) := by exact_mod_cast hhalf_lt
        linarith
      have hR_lt : (radical (1 * b * c) : ℝ) < (P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2 := by
        have hcast : (radical (1 * b * c) : ℝ) ≤
            (((P.p - 1) / 2 : ℕ) : ℝ) * (P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ) := by
          exact_mod_cast hrad_le_nat
        have hmul : (((P.p - 1) / 2 : ℕ) : ℝ) * ((P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ)) <
            ((P.p : ℝ) / 2) * ((P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ)) :=
          mul_lt_mul_of_pos_right hhalf_r (by positivity)
        calc (radical (1 * b * c) : ℝ)
            ≤ (((P.p - 1) / 2 : ℕ) : ℝ) * ((P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ)) := by linarith
          _ < ((P.p : ℝ) / 2) * ((P.s : ℝ) * (P.v : ℝ) * (P.p : ℝ)) := hmul
          _ = (P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2 := by ring
      have h8sv2_r : 8 * (P.s : ℝ) * (P.v : ℝ) ^ 2 < 5 * (P.p : ℝ) ^ P.α := by
        exact_mod_cast h8sv2_lt
      have hv2_lt : (P.v : ℝ) ^ 2 < (5 / (8 * (P.s : ℝ))) * (P.p : ℝ) ^ P.α := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        linarith
      calc (radical (1 * b * c) : ℝ) ^ 2
          < ((P.p : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) / 2) ^ 2 :=
            pow_lt_pow_left₀ hR_lt hR_pos.le (by decide)
        _ = (P.p : ℝ) ^ 4 * (P.s : ℝ) ^ 2 / 4 * (P.v : ℝ) ^ 2 := by ring
        _ < (P.p : ℝ) ^ 4 * (P.s : ℝ) ^ 2 / 4 * ((5 / (8 * (P.s : ℝ))) * (P.p : ℝ) ^ P.α) :=
            mul_lt_mul_of_pos_left hv2_lt (by positivity)
        _ = (5 * (P.s : ℝ) / 32) * ((P.p : ℝ) ^ P.α * (P.p : ℝ) ^ 4) := by
            field_simp [hs_pos_r.ne']; ring
        _ = (5 * (P.s : ℝ) / 32) * (P.p : ℝ) ^ (P.α + 4) := by rw [← pow_add]
    have habc := baker_effective_half_v5i C hC hBaker zero_lt_one hb_pos hsum hcop
    have hR32_lt : (radical (1 * b * c) : ℝ) ^ (3 / 2 : ℝ) <
        ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) * (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) := by
      have hsq_rpow : (radical (1 * b * c) : ℝ) ^ (3 / 2 : ℝ) =
          ((radical (1 * b * c) : ℝ) ^ 2) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (radical (1 * b * c) : ℝ) 2, ← Real.rpow_mul hR_pos.le]
        congr 1; norm_num
      rw [hsq_rpow]
      calc ((radical (1 * b * c) : ℝ) ^ 2) ^ (3 / 4 : ℝ)
          < ((5 * (P.s : ℝ) / 32) * (P.p : ℝ) ^ (P.α + 4)) ^ (3 / 4 : ℝ) :=
            Real.rpow_lt_rpow (by positivity) hR_sq_lt (by norm_num)
        _ = ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) * ((P.p : ℝ) ^ (P.α + 4)) ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) * (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) := by
            rw [← Real.rpow_natCast (P.p : ℝ) (P.α + 4), ← Real.rpow_mul hp_pos_r.le]
            congr 2; push_cast; ring
    have hc_cast : (c : ℝ) = (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) *
        (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) := by
      dsimp only [c]
      rw [Nat.cast_pow, ← Real.rpow_natCast (P.p : ℝ) (P.α + 1), ← Real.rpow_add hp_pos_r]
      congr 1; push_cast; ring
    have hcomb : (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) * (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) <
        (20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) *
          (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) := by
      calc (P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4) * (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4)
          = (c : ℝ) := hc_cast.symm
        _ < (20381853 * C) * (radical (1 * b * c) : ℝ) ^ (3 / 2 : ℝ) := habc
        _ < (20381853 * C) *
              (((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) * (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4)) :=
            mul_lt_mul_of_pos_left hR32_lt (by positivity)
        _ = (20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) *
              (P.p : ℝ) ^ ((3 * (P.α : ℝ) + 12) / 4) := by ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  have hpow4_bound : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, 9 ≤ P.α →
      (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := by
    intro n hodd hperf P hα9
    have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have hs_pos_r : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
    have h1 := hpart1 n hodd hperf P hα9
    have h4 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 4 ≠ 0)
    have hL : ((P.p : ℝ) ^ (((P.α : ℝ) - 8) / 4)) ^ (4 : ℕ) = (P.p : ℝ) ^ (P.α - 8) := by
      rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 4, ← Real.rpow_mul hp_pos_r.le]
      have hexp : (((P.α : ℝ) - 8) / 4) * ((4 : ℕ) : ℝ) = ((P.α - 8 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hR : (20381853 * C * ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ))) ^ (4 : ℕ) =
        ((20381853 : ℝ) ^ 4 * 125 / 32768) * C ^ 4 * (P.s : ℝ) ^ 3 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((5 * (P.s : ℝ) / 32) ^ (3 / 4 : ℝ)) 4,
        ← Real.rpow_mul (by positivity)]
      have h3 : (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
      rw [h3, Real.rpow_natCast]
      ring
    have hcoef : (20381853 : ℝ) ^ 4 * 125 / 32768 ≤ (10 : ℝ) ^ 27 := by norm_num
    rw [hL, hR] at h4
    exact lt_of_lt_of_le h4 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity))
  have hn_lt_p3a : ∀ (n : ℕ) (P : OddPerfectParams n), P.m < P.p ^ P.α →
      (n : ℝ) < (P.p : ℝ) ^ (3 * P.α) := by
    intro n P hm_lt
    have hnat : n < P.p ^ (3 * P.α) := by
      calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
        _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide)) (pow_pos P.hp_prime.pos _)
        _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    exact_mod_cast hnat
  have hpart2 : OchemRaoUpdatedLowerBoundStmt → C ≤ (10 : ℝ) ^ 10 →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
        ((13 ≤ P.α → P.s ≤ 10 ^ 71 → False) ∧
         (17 ≤ P.α → P.s ≤ 10 ^ 107 → False)) := by
    intro hOR hC10 n hodd hperf P hm_lt
    have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
    constructor
    · intro hα13 hs71
      have hp_bd := hpow4_bound n hodd hperf P (by omega)
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ 71 := by exact_mod_cast hs71
      have hbase_lt : (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 280 := by
        have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 40 := by
          calc C ^ 4 ≤ ((10 : ℝ) ^ 10) ^ 4 := pow_le_pow_left₀ hC.le hC10 4
            _ = (10 : ℝ) ^ 40 := by rw [← pow_mul]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ 213 := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ 71) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ 213 := by rw [← pow_mul]
        have hrhs : (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ 280 := by
          calc (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3
              ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ 40 * (10 : ℝ) ^ 213 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                  (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 280 := by rw [← pow_add, ← pow_add]
        exact lt_of_lt_of_le hp_bd hrhs
      have hn5_lt : (n : ℝ) ^ 5 < (10 : ℝ) ^ 11000 := by
        calc (n : ℝ) ^ 5 < ((P.p : ℝ) ^ (3 * P.α)) ^ 5 :=
              pow_lt_pow_left₀ (hn_lt_p3a n P hm_lt) (Nat.cast_nonneg _) (by decide)
          _ = (P.p : ℝ) ^ (15 * P.α) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (P.p : ℝ) ^ (39 * (P.α - 8)) := pow_le_pow_right₀ hp_ge1 (by omega)
          _ = ((P.p : ℝ) ^ (P.α - 8)) ^ 39 := by rw [← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ 280) ^ 39 := pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
          _ = (10 : ℝ) ^ 10920 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 11000 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hn5_gt : (10 : ℝ) ^ 11000 < (n : ℝ) ^ 5 := by
        calc (10 : ℝ) ^ 11000 = ((10 : ℝ) ^ 2200) ^ 5 := by rw [← pow_mul]
          _ < (n : ℝ) ^ 5 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn5_lt hn5_gt
    · intro hα17 hs107
      have hp_bd := hpow4_bound n hodd hperf P (by omega)
      have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ 107 := by exact_mod_cast hs107
      have hbase_lt : (P.p : ℝ) ^ (P.α - 8) < (10 : ℝ) ^ 388 := by
        have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 40 := by
          calc C ^ 4 ≤ ((10 : ℝ) ^ 10) ^ 4 := pow_le_pow_left₀ hC.le hC10 4
            _ = (10 : ℝ) ^ 40 := by rw [← pow_mul]
        have hs3 : (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ 321 := by
          calc (P.s : ℝ) ^ 3 ≤ ((10 : ℝ) ^ 107) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
            _ = (10 : ℝ) ^ 321 := by rw [← pow_mul]
        have hrhs : (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 ≤ (10 : ℝ) ^ 388 := by
          calc (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3
              ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ 40 * (10 : ℝ) ^ 321 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                  (by positivity) (by positivity)
            _ = (10 : ℝ) ^ 388 := by rw [← pow_add, ← pow_add]
        exact lt_of_lt_of_le hp_bd hrhs
      have hn3_lt : (n : ℝ) ^ 3 < (10 : ℝ) ^ 6600 := by
        calc (n : ℝ) ^ 3 < ((P.p : ℝ) ^ (3 * P.α)) ^ 3 :=
              pow_lt_pow_left₀ (hn_lt_p3a n P hm_lt) (Nat.cast_nonneg _) (by decide)
          _ = (P.p : ℝ) ^ (9 * P.α) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (P.p : ℝ) ^ (17 * (P.α - 8)) := pow_le_pow_right₀ hp_ge1 (by omega)
          _ = ((P.p : ℝ) ^ (P.α - 8)) ^ 17 := by rw [← pow_mul, mul_comm]
          _ < ((10 : ℝ) ^ 388) ^ 17 := pow_lt_pow_left₀ hbase_lt (by positivity) (by decide)
          _ = (10 : ℝ) ^ 6596 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 6600 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hn3_gt : (10 : ℝ) ^ 6600 < (n : ℝ) ^ 3 := by
        calc (10 : ℝ) ^ 6600 = ((10 : ℝ) ^ 2200) ^ 3 := by rw [← pow_mul]
          _ < (n : ℝ) ^ 3 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn3_lt hn3_gt
  have hpart3 : OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n, P.m < P.p ^ P.α →
        ((P.α = 13 → P.s ≤ P.p → C ≤ (10 : ℝ) ^ 21 → False) ∧
         (P.α = 17 → P.s ≤ P.p ^ 2 → C ≤ (10 : ℝ) ^ 25 → False) ∧
         (P.α = 21 → P.s ≤ P.p ^ 3 → C ≤ (10 : ℝ) ^ 28 → False) ∧
         (P.α = 41 → P.s ≤ P.p ^ 8 → C ≤ (10 : ℝ) ^ 33 → False)) := by
    intro hOR n hodd hperf P hm_lt
    have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    have hsub : ∀ (α₀ θ kC : ℕ), P.α = α₀ → 9 ≤ α₀ → 3 * θ < α₀ - 8 →
        P.s ≤ P.p ^ θ → C ≤ (10 : ℝ) ^ kC →
        (P.p : ℝ) ^ (α₀ - 8 - 3 * θ) < (10 : ℝ) ^ (27 + 4 * kC) := by
      intro α₀ θ kC hαeq hα9 hgap hs_le hC_le
      have hp_bd := hpow4_bound n hodd hperf P (by omega)
      rw [hαeq] at hp_bd
      have hs_r : (P.s : ℝ) ≤ (P.p : ℝ) ^ θ := by exact_mod_cast hs_le
      have hs3 : (P.s : ℝ) ^ 3 ≤ (P.p : ℝ) ^ (3 * θ) := by
        calc (P.s : ℝ) ^ 3 ≤ ((P.p : ℝ) ^ θ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 3
          _ = (P.p : ℝ) ^ (3 * θ) := by rw [← pow_mul, mul_comm]
      have hC4 : C ^ 4 ≤ (10 : ℝ) ^ (4 * kC) := by
        calc C ^ 4 ≤ ((10 : ℝ) ^ kC) ^ 4 := pow_le_pow_left₀ hC.le hC_le 4
          _ = (10 : ℝ) ^ (4 * kC) := by rw [← pow_mul, mul_comm]
      have hsplit : (P.p : ℝ) ^ (α₀ - 8) =
          (P.p : ℝ) ^ (α₀ - 8 - 3 * θ) * (P.p : ℝ) ^ (3 * θ) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hmul : (P.p : ℝ) ^ (α₀ - 8 - 3 * θ) * (P.p : ℝ) ^ (3 * θ) <
          (10 : ℝ) ^ (27 + 4 * kC) * (P.p : ℝ) ^ (3 * θ) := by
        calc (P.p : ℝ) ^ (α₀ - 8 - 3 * θ) * (P.p : ℝ) ^ (3 * θ)
            = (P.p : ℝ) ^ (α₀ - 8) := hsplit.symm
          _ < (10 : ℝ) ^ 27 * C ^ 4 * (P.s : ℝ) ^ 3 := hp_bd
          _ ≤ (10 : ℝ) ^ 27 * (10 : ℝ) ^ (4 * kC) * (P.p : ℝ) ^ (3 * θ) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hC4 (by positivity)) hs3
                (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (27 + 4 * kC) * (P.p : ℝ) ^ (3 * θ) := by rw [← pow_add]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h13 hs hC21
      have hp2 : (P.p : ℝ) ^ 2 < (10 : ℝ) ^ 111 := by
        simpa only [show 13 - 8 - 3 * 1 = 2 by decide, show 27 + 4 * 21 = 111 by decide] using
          hsub 13 1 21 h13 (by decide) (by decide) (by simpa only [pow_one] using hs) hC21
      have hn2_lt : (n : ℝ) ^ 2 < (10 : ℝ) ^ 4400 := by
        have hlt := hn_lt_p3a n P hm_lt
        rw [h13] at hlt
        calc (n : ℝ) ^ 2 < ((P.p : ℝ) ^ (3 * 13)) ^ 2 :=
              pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 2) ^ 39 := by rw [← pow_mul, ← pow_mul]
          _ < ((10 : ℝ) ^ 111) ^ 39 := pow_lt_pow_left₀ hp2 (by positivity) (by decide)
          _ = (10 : ℝ) ^ 4329 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 4400 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hn2_gt : (10 : ℝ) ^ 4400 < (n : ℝ) ^ 2 := by
        calc (10 : ℝ) ^ 4400 = ((10 : ℝ) ^ 2200) ^ 2 := by rw [← pow_mul]
          _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn2_lt hn2_gt
    · intro h17 hs hC25
      have hp3 : (P.p : ℝ) ^ 3 < (10 : ℝ) ^ 127 := by
        simpa only [show 17 - 8 - 3 * 2 = 3 by decide, show 27 + 4 * 25 = 127 by decide] using
          hsub 17 2 25 h17 (by decide) (by decide) hs hC25
      have hn_lt : (n : ℝ) < (10 : ℝ) ^ 2200 := by
        have hlt := hn_lt_p3a n P hm_lt
        rw [h17] at hlt
        calc (n : ℝ) < (P.p : ℝ) ^ (3 * 17) := hlt
          _ = ((P.p : ℝ) ^ 3) ^ 17 := by rw [← pow_mul]
          _ < ((10 : ℝ) ^ 127) ^ 17 := pow_lt_pow_left₀ hp3 (by positivity) (by decide)
          _ = (10 : ℝ) ^ 2159 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by decide)
      exact lt_asymm hn_lt hn_gt
    · intro h21 hs hC28
      have hp4 : (P.p : ℝ) ^ 4 < (10 : ℝ) ^ 139 := by
        simpa only [show 21 - 8 - 3 * 3 = 4 by decide, show 27 + 4 * 28 = 139 by decide] using
          hsub 21 3 28 h21 (by decide) (by decide) hs hC28
      have hn4_lt : (n : ℝ) ^ 4 < (10 : ℝ) ^ 8800 := by
        have hlt := hn_lt_p3a n P hm_lt
        rw [h21] at hlt
        calc (n : ℝ) ^ 4 < ((P.p : ℝ) ^ (3 * 21)) ^ 4 :=
              pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 4) ^ 63 := by rw [← pow_mul, ← pow_mul]
          _ < ((10 : ℝ) ^ 139) ^ 63 := pow_lt_pow_left₀ hp4 (by positivity) (by decide)
          _ = (10 : ℝ) ^ 8757 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 8800 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hn4_gt : (10 : ℝ) ^ 8800 < (n : ℝ) ^ 4 := by
        calc (10 : ℝ) ^ 8800 = ((10 : ℝ) ^ 2200) ^ 4 := by rw [← pow_mul]
          _ < (n : ℝ) ^ 4 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn4_lt hn4_gt
    · intro h41 hs hC33
      have hp9 : (P.p : ℝ) ^ 9 < (10 : ℝ) ^ 159 := by
        simpa only [show 41 - 8 - 3 * 8 = 9 by decide, show 27 + 4 * 33 = 159 by decide] using
          hsub 41 8 33 h41 (by decide) (by decide) hs hC33
      have hn3_lt : (n : ℝ) ^ 3 < (10 : ℝ) ^ 6600 := by
        have hlt := hn_lt_p3a n P hm_lt
        rw [h41] at hlt
        calc (n : ℝ) ^ 3 < ((P.p : ℝ) ^ (3 * 41)) ^ 3 :=
              pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by decide)
          _ = ((P.p : ℝ) ^ 9) ^ 41 := by rw [← pow_mul, ← pow_mul]
          _ < ((10 : ℝ) ^ 159) ^ 41 := pow_lt_pow_left₀ hp9 (by positivity) (by decide)
          _ = (10 : ℝ) ^ 6519 := by rw [← pow_mul]
          _ ≤ (10 : ℝ) ^ 6600 := pow_le_pow_right₀ (by norm_num) (by decide)
      have hn3_gt : (10 : ℝ) ^ 6600 < (n : ℝ) ^ 3 := by
        calc (10 : ℝ) ^ 6600 = ((10 : ℝ) ^ 2200) ^ 3 := by rw [← pow_mul]
          _ < (n : ℝ) ^ 3 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
      exact lt_asymm hn3_lt hn3_gt
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Block 4 (`F7-7C`, ORACLE-2-FIXED) — `3 ∤ N, q₀ ≡ 2 (mod 3), e₀ ≥ 18` Tier C Baker Impossibility -/

private theorem odd_of_dvd_odd_v5i {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem m_pos_v5i {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem prime_dvd_finset_prod_v5i {α : Type*} {p : ℕ} (hp : p.Prime)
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

private theorem tier_C_of_sq_dvd_h_and_K'_ge_two_v5i
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2) (hK'2 : 2 ≤ nonGeneratorExcess P q₀) :
    (radical n) ^ 2 < n := by
  by_contra hnot
  have hm_pos : 0 < P.m := m_pos_v5i P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5i hodd hq₀_dvd_n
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

private theorem not_three_dvd_K'_ge_two_v5i
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    2 ≤ nonGeneratorExcess P q₀ := by
  have hm_pos : 0 < P.m := m_pos_v5i P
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
    have hr_ev : Even (n.factorization r) := (Finset.mem_filter.mp hr).2.1
    have hr_ge4 : 4 ≤ n.factorization r := (Finset.mem_filter.mp hr).2.2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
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
      rw [hKm, hrad_fr] at hmul
      omega
    have hK_fr_pos : 1 ≤ K.factorization r := by omega
    by_contra hne
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    rw [hK_eq, hK'1, mul_one, hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hne] at hK_fr_pos
    omega
  have hcard1 :
      (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1 :=
    le_trans (Finset.card_le_card hsub) (by simp only [Finset.card_singleton, le_refl])
  exact h3 (one_restrained_three_dvd n hperf hodd hcard1)

private theorem not_three_dvd_tier_C_master_triple_v5i
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hfail : n ≤ (radical n) ^ 2) :
    let e₀ := P.m.factorization q₀
    let a := (P.s * P.v ^ 2).factorization q₀
    let ind := if q₀ % 3 = 1 then 1 else 0
    5 ≤ q₀ ∧ 1 ≤ e₀ ∧ (a = 0 ∨ a = 1) ∧ q₀ ∣ P.index ∧
    n < 4 * q₀ ^ ((4 + 2 * ind) * e₀ + 8) ∧
    ∃ A' B' C' : ℕ, 0 < A' ∧ 0 < B' ∧ A' + B' = C' ∧ Nat.Coprime A' B' ∧
      q₀ ^ (2 * e₀ + 1 - a) < C' ∧
      q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 < q₀ ^ ((2 + ind) * e₀ + 12) := by
  intro e₀ a ind
  have hnot_tierC : ¬ ((radical n) ^ 2 < n) := by omega
  have hm_pos : 0 < P.m := m_pos_v5i P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5i hodd hq₀_dvd_n
  have hq₀_ne3 : q₀ ≠ 3 := fun h ↦ h3 (h ▸ hq₀_dvd_n)
  have hq₀_ge5 : 5 ≤ q₀ := by
    have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hq₀_mod3 : q₀ % 3 = 1 ∨ q₀ % 3 = 2 := by
    have h0 : q₀ % 3 ≠ 0 := fun h0 ↦ by
      rcases hq₀_pr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3' <;> omega
    omega
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hK'2 : 2 ≤ nonGeneratorExcess P q₀ :=
    not_three_dvd_K'_ge_two_v5i hodd hperf h3 P hα1 hq₀ hp_dvd
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le1 : a ≤ 1 := by
    by_contra hgt
    have ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2 :=
      (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
    exact hnot_tierC (tier_C_of_sq_dvd_h_and_K'_ge_two_v5i hodd hperf P hα1 hq₀ hp_dvd ha2 hK'2)
  have ha_cases : a = 0 ∨ a = 1 := by omega
  have hq₀_dvd_d : q₀ ∣ P.index :=
    (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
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
  -- Factorization of `K'` away from `q₀`
  have hK'_fac : ∀ ℓ ∈ P.m.primeFactors, ℓ ≠ q₀ → K'.factorization ℓ = P.m.factorization ℓ - 1 := by
    intro ℓ hℓ hℓ_ne
    have hrad_f : (radical P.m).factorization ℓ = 1 := by
      unfold radical
      rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
      have hsum : ∑ s ∈ P.m.primeFactors, s.factorization ℓ =
          ∑ s ∈ P.m.primeFactors, if ℓ = s then 1 else 0 :=
        Finset.sum_congr rfl fun s hs ↦ by
          rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
      rw [hsum, Finset.sum_ite_eq]
      simp only [hℓ, ↓reduceIte]
    have hK_f : K.factorization ℓ = P.m.factorization ℓ - 1 := by
      have hmul : (K * radical P.m).factorization ℓ = K.factorization ℓ + (radical P.m).factorization ℓ := by
        rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
      rw [hKm, hrad_f] at hmul; omega
    have hK_split : K.factorization ℓ = (q₀ ^ (e₀ - 1)).factorization ℓ + K'.factorization ℓ := by
      rw [hK_eq, Nat.factorization_mul (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne', add_apply]
    rw [hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hℓ_ne, zero_add] at hK_split
    omega
  -- Squarefree part `S₁` and `M₁` collapse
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
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    omega
  have hP₁_dvd_m2 : P₁ ∣ P.m ^ 2 := by
    have hσm2 : P.p * P.index = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
      have h1 : P.p * P.index = σ 1 (P.m ^ 2) := by
        have h := P.hsigma_m; rw [hα1, pow_one] at h; dsimp only [OddPerfectParams.m, OddPerfectParams.index]
        linarith
      rw [h1, sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
        Nat.primeFactors_pow P.m (by decide : 2 ≠ 0)]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase P.m.primeFactors _ hq₀, ← hpg, mul_assoc] at hσm2
    have hd_eq : P.index = g * ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) :=
      Nat.eq_of_mul_eq_mul_left P.hp_prime.pos hσm2
    have hP₁_eq : P₁ = ∏ r ∈ S₁, σ 1 (r ^ (2 * P.m.factorization r)) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2, mul_one]
    have hP₁_dvd_er : P₁ ∣ ∏ r ∈ P.m.primeFactors.erase q₀, σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hP₁_eq]
      exact Finset.prod_dvd_prod_of_subset S₁ (P.m.primeFactors.erase q₀) _ (Finset.filter_subset _ _)
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_trans (dvd_trans hP₁_dvd_er (hd_eq ▸ dvd_mul_left _ g)) hd_dvd_m2
  have hP₁_dvd_rhs : P₁ ∣ q₀ ^ (2 * e₀ * ind) * K' ^ 4 := by
    have hRHS_pos : 0 < q₀ ^ (2 * e₀ * ind) * K' ^ 4 :=
      Nat.mul_pos (pow_pos hq₀_pr.pos _) (pow_pos hK'_pos 4)
    refine (Nat.factorization_le_iff_dvd hP₁_pos.ne' hRHS_pos.ne').mp fun ℓ ↦ ?_
    by_cases hℓ_dvd : ℓ.Prime ∧ ℓ ∣ P₁
    · rcases hℓ_dvd with ⟨hℓ_pr, hℓ_P1⟩
      obtain ⟨r, hrS1, hℓ_σr⟩ := prime_dvd_finset_prod_v5i hℓ_pr S₁ _ hℓ_P1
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
      · subst hℓ_q₀
        have hind1 : ind = 1 := by dsimp only [ind]; simp only [hℓ_mod3, ↓reduceIte]
        rw [Finsupp.single_eq_same, hind1, mul_one]
        omega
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
          have heq1 : P.m.factorization ℓ = 1 := by omega
          exact hℓ_not_S1 (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ_q₀, hℓ_m⟩, heq1⟩)
        have hK'f := hK'_fac ℓ hℓ_m hℓ_q₀
        omega
    · rw [not_and_or] at hℓ_dvd
      rcases hℓ_dvd with hnp | hndvd
      · rw [Nat.factorization_eq_zero_of_not_prime P₁ hnp]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
  have hM₁_le : M₁ ≤ q₀ ^ (e₀ * ind) * K' ^ 2 := by
    have hsq : M₁ ^ 2 ≤ (q₀ ^ (e₀ * ind) * K' ^ 2) ^ 2 := by
      have hR : (q₀ ^ (e₀ * ind) * K' ^ 2) ^ 2 = q₀ ^ (2 * e₀ * ind) * K' ^ 4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
        congr 2
        ring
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
          have hK'f := hK'_fac ℓ hℓ_m hℓ_q₀
          omega
    · have hndvd : ¬ (ℓ ∣ P.m) ∨ ¬ ℓ.Prime := by
        by_contra hboth; push Not at hboth
        exact hℓ_m ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hboth.2, hboth.1⟩)
      rcases hndvd with hnd | hnp
      · rw [Nat.factorization_eq_zero_of_not_dvd hnd]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime P.m hnp]; exact Nat.zero_le _
  have hm_le : P.m ≤ q₀ ^ (e₀ + e₀ * ind) * K' ^ 4 := by
    calc P.m ≤ q₀ ^ e₀ * M₁ * K' ^ 2 :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos _) hM₁_pos) (pow_pos hK'_pos 2)) hm_dvd
      _ ≤ q₀ ^ e₀ * (q₀ ^ (e₀ * ind) * K' ^ 2) * K' ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM₁_le)
      _ = (q₀ ^ e₀ * q₀ ^ (e₀ * ind)) * (K' ^ 2 * K' ^ 2) := by ring
      _ = q₀ ^ (e₀ + e₀ * ind) * K' ^ 4 := by rw [← pow_add, ← pow_add]
  have h4q_le_5pred : 4 * q₀ ≤ 5 * (q₀ - 1) := by omega
  have h4gK2_lt : 4 * g * K' ^ 2 < 5 * q₀ ^ 2 := by
    have hmul : (q₀ - 1) * (4 * g * K' ^ 2) < (q₀ - 1) * (5 * q₀ ^ 2) := by
      calc (q₀ - 1) * (4 * g * K' ^ 2) = 4 * ((q₀ - 1) * g * K' ^ 2) := by ring
        _ < 4 * q₀ ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
        _ = (4 * q₀) * q₀ ^ 2 := by ring
        _ ≤ (5 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ h4q_le_5pred
        _ = (q₀ - 1) * (5 * q₀ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h4gp_lt : 4 * g * P.p < 5 * q₀ ^ (2 * e₀) := by
    have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
      rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
    have hmul : (q₀ - 1) * (4 * g * P.p) < (q₀ - 1) * (5 * q₀ ^ (2 * e₀)) := by
      calc (q₀ - 1) * (4 * g * P.p) = 4 * ((q₀ - 1) * (P.p * g)) := by ring
        _ < 4 * q₀ ^ (2 * e₀ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        _ = (4 * q₀) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
        _ ≤ (5 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ h4q_le_5pred
        _ = (q₀ - 1) * (5 * q₀ ^ (2 * e₀)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn_lt : n < 4 * q₀ ^ ((4 + 2 * ind) * e₀ + 8) := by
    have hK'8_lt : 256 * K' ^ 8 < 625 * q₀ ^ 8 := by
      have h4K2_lt : 4 * K' ^ 2 < 5 * q₀ ^ 2 := by
        calc 4 * K' ^ 2 = 4 * 1 * K' ^ 2 := by ring
          _ ≤ 4 * g * K' ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hg_pos)
          _ < 5 * q₀ ^ 2 := h4gK2_lt
      have hpow4 := Nat.pow_lt_pow_left h4K2_lt (by decide : 4 ≠ 0)
      rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul] at hpow4
      exact hpow4
    have h4p_lt : 4 * P.p < 5 * q₀ ^ (2 * e₀) := by
      calc 4 * P.p = 4 * 1 * P.p := by ring
        _ ≤ 4 * g * P.p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hg_pos)
        _ < 5 * q₀ ^ (2 * e₀) := h4gp_lt
    have hm2_le : P.m ^ 2 ≤ q₀ ^ (2 * (e₀ + e₀ * ind)) * K' ^ 8 := by
      calc P.m ^ 2 ≤ (q₀ ^ (e₀ + e₀ * ind) * K' ^ 4) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = q₀ ^ (2 * (e₀ + e₀ * ind)) * K' ^ 8 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (e₀ + e₀ * ind) 2]
    have h1024n : 1024 * n < 1024 * (4 * q₀ ^ ((4 + 2 * ind) * e₀ + 8)) := by
      have hexp_eq : 2 * e₀ + 2 * (e₀ + e₀ * ind) + 8 = (4 + 2 * ind) * e₀ + 8 := by ring
      calc 1024 * n = 1024 * (P.p * P.m ^ 2) := by
            conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one]
        _ ≤ 1024 * (P.p * (q₀ ^ (2 * (e₀ + e₀ * ind)) * K' ^ 8)) :=
            Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left P.p hm2_le)
        _ = (4 * P.p) * (256 * K' ^ 8) * q₀ ^ (2 * (e₀ + e₀ * ind)) := by ring
        _ < (5 * q₀ ^ (2 * e₀)) * (625 * q₀ ^ 8) * q₀ ^ (2 * (e₀ + e₀ * ind)) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h4p_lt hK'8_lt) (by positivity)
        _ = 3125 * (q₀ ^ (2 * e₀) * q₀ ^ (2 * (e₀ + e₀ * ind)) * q₀ ^ 8) := by ring
        _ = 3125 * q₀ ^ ((4 + 2 * ind) * e₀ + 8) := by rw [← pow_add, ← pow_add, hexp_eq]
        _ < 4096 * q₀ ^ ((4 + 2 * ind) * e₀ + 8) :=
            Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hq₀_pr.pos _)
        _ = 1024 * (4 * q₀ ^ ((4 + 2 * ind) * e₀ + 8)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1024n
  -- Build reduced Euler-H1 triple `A' + B' = C'`
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p
    rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
    linarith
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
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
  have hqa_dvd_s : q₀ ^ a ∣ P.s := by
    rcases ha_cases with ha0 | ha1
    · rw [ha0, pow_zero]; exact one_dvd _
    · rw [ha1, pow_one]
      have hfac_h : a = P.s.factorization q₀ + 2 * P.v.factorization q₀ := by
        dsimp only [a]
        rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact (hq₀_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
  have hqa_dvd_h : q₀ ^ a ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_left hqa_dvd_s _
  have hqa_dvd_A : q₀ ^ a ∣ A₀ := pow_dvd_pow q₀ (by omega)
  have hqa_dvd_C : q₀ ^ a ∣ C₀ := dvd_mul_of_dvd_right hqa_dvd_h _
  have hqa_dvd_B : q₀ ^ a ∣ B₀ := (Nat.dvd_add_right hqa_dvd_A).mp (hsum₀ ▸ hqa_dvd_C)
  set A' : ℕ := q₀ ^ (2 * e₀ + 1 - a)
  set B' : ℕ := B₀ / q₀ ^ a
  set C' : ℕ := 2 * (q₀ - 1) * g * ((P.s / q₀ ^ a) * P.v ^ 2)
  have hA'_mul : q₀ ^ a * A' = A₀ := by
    dsimp only [A', A₀]; rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hB'_mul : q₀ ^ a * B' = B₀ := Nat.mul_div_cancel' hqa_dvd_B
  have hC'_mul : q₀ ^ a * C' = C₀ := by
    dsimp only [C', C₀]
    calc q₀ ^ a * (2 * (q₀ - 1) * g * ((P.s / q₀ ^ a) * P.v ^ 2))
        = 2 * (q₀ - 1) * g * ((q₀ ^ a * (P.s / q₀ ^ a)) * P.v ^ 2) := by ring
      _ = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by rw [Nat.mul_div_cancel' hqa_dvd_s]
  have hA'_pos : 0 < A' := pow_pos hq₀_pr.pos _
  have hB'_pos : 0 < B' := by
    have hB0_pos : 0 < B₀ := by dsimp only [B₀]; omega
    rcases Nat.eq_zero_or_pos B' with h0 | hp
    · rw [h0, mul_zero] at hB'_mul; omega
    · exact hp
  have hsum' : A' + B' = C' := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq₀_pr.pos a)
    rw [mul_add, hA'_mul, hB'_mul, hC'_mul]
    exact hsum₀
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
        have hcop_qσ := coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)
        exact hq₀_pr.not_dvd_one (hcop_qσ.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqσ)
    have hq_succ_h : q₀ ^ (a + 1) ∣ P.s * P.v ^ 2 := hcop_2qg.dvd_of_dvd_mul_left hq_succ_C
    have hle := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hq_succ_h
    omega
  have hC'_gt : q₀ ^ (2 * e₀ + 1 - a) < C' := by dsimp only [A'] at hsum'; omega
  -- Radical bound `q₀ ^ (3 * a) * radical (A' * B' * C') ^ 2 < q₀ ^ ((2 + ind) * e₀ + 12)`
  set s' : ℕ := P.s / q₀ ^ a
  have hs'_mul : q₀ ^ a * s' = P.s := Nat.mul_div_cancel' hqa_dvd_s
  have hs'_pos : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | hp
    · rw [h0, mul_zero] at hs'_mul; have := P.hs_pos; omega
    · exact hp
  have hs'_dvd : s' ∣ M₁ * K' := by
    refine (Nat.factorization_le_iff_dvd hs'_pos.ne' (Nat.mul_pos hM₁_pos hK'_pos).ne').mp fun ℓ ↦ ?_
    by_cases hℓ_dvd : ℓ.Prime ∧ ℓ ∣ s'
    · rcases hℓ_dvd with ⟨hℓ_pr, hℓ_s'⟩
      have hℓ_s : ℓ ∣ P.s := dvd_trans hℓ_s' ⟨q₀ ^ a, by rw [mul_comm, ← hs'_mul]⟩
      have hs_fac1 : P.s.factorization ℓ ≤ 1 := by
        by_contra hgt
        have hsq : ℓ ^ 2 ∣ P.s := (hℓ_pr.pow_dvd_iff_le_factorization P.hs_pos.ne').mpr (by omega)
        exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (P.hs_squarefree ℓ (by simpa only [sq] using hsq)))
      have hs'_fac1 : s'.factorization ℓ ≤ 1 := by
        have hmul : P.s.factorization ℓ = (q₀ ^ a).factorization ℓ + s'.factorization ℓ := by
          rw [← hs'_mul, Nat.factorization_mul (pow_ne_zero a hq₀_pr.ne_zero) hs'_pos.ne', add_apply]
        omega
      have hℓ_ne_q₀ : ℓ ≠ q₀ := by
        intro heq
        rcases ha_cases with ha0 | ha1
        · have h1 : 1 ≤ P.s.factorization q₀ :=
            (hq₀_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mp (heq ▸ hℓ_s)
          have hfac_h : a = P.s.factorization q₀ + 2 * P.v.factorization q₀ := by
            dsimp only [a]
            rw [Nat.factorization_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'), add_apply,
              Nat.factorization_pow, smul_apply, smul_eq_mul]
          omega
        · have hmul : P.s.factorization q₀ = a + s'.factorization q₀ := by
            rw [← hs'_mul, Nat.factorization_mul (pow_ne_zero a hq₀_pr.ne_zero) hs'_pos.ne',
              add_apply, hq₀_pr.factorization_pow, Finsupp.single_eq_same]
          have h1 : 1 ≤ s'.factorization q₀ :=
            (hq₀_pr.dvd_iff_one_le_factorization hs'_pos.ne').mp (heq ▸ hℓ_s')
          have hs_q0 : P.s.factorization q₀ ≤ 1 := heq ▸ hs_fac1
          omega
      have hℓ_m : ℓ ∈ P.m.primeFactors := by
        refine (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hℓ_pr, ?_⟩
        dsimp only [OddPerfectParams.m]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hℓ_s P.u) P.v
      rw [Nat.factorization_mul hM₁_pos.ne' hK'_pos.ne', add_apply]
      by_cases he1 : P.m.factorization ℓ = 1
      · have hℓS1 : ℓ ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hℓ_ne_q₀, hℓ_m⟩, he1⟩
        have h1 : 1 ≤ M₁.factorization ℓ :=
          (hℓ_pr.dvd_iff_one_le_factorization hM₁_pos.ne').mp (Finset.dvd_prod_of_mem _ hℓS1)
        omega
      · have h1 : 1 ≤ P.m.factorization ℓ :=
          (hℓ_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ_m)
        have hK'f := hK'_fac ℓ hℓ_m hℓ_ne_q₀
        omega
    · rw [not_and_or] at hℓ_dvd
      rcases hℓ_dvd with hnp | hndvd
      · rw [Nat.factorization_eq_zero_of_not_prime s' hnp]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; exact Nat.zero_le _
  have hs'_le : s' ≤ q₀ ^ (e₀ * ind) * K' ^ 3 := by
    calc s' ≤ M₁ * K' := Nat.le_of_dvd (Nat.mul_pos hM₁_pos hK'_pos) hs'_dvd
      _ ≤ (q₀ ^ (e₀ * ind) * K' ^ 2) * K' := Nat.mul_le_mul_right K' hM₁_le
      _ = q₀ ^ (e₀ * ind) * K' ^ 3 := by ring
  have h2_dvd_pred : 2 ∣ q₀ - 1 := by
    rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hrad_le : radical (A' * B' * C') ≤ q₀ * B' * (q₀ - 1) * g * s' * P.v := by
    have hT_pos : 0 < q₀ * B' * (q₀ - 1) * g * s' * P.v :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_pr.pos hB'_pos)
        (by omega)) hg_pos) hs'_pos) P.hv_pos
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp hrd with hrAB | hrC
    · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrA) B') (q₀ - 1)) g) s') P.v
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hrB q₀) (q₀ - 1)) g) s') P.v
    · rcases hrp.dvd_mul.mp hrC with hr2qg | hrs'v2
      · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
        · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) g) s') P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right hrpred _) g) s') P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrg _) s') P.v
      · rcases hrp.dvd_mul.mp hrs'v2 with hrs' | hrv2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs' _) P.v
        · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _
  have hqg_lt_q3 : (q₀ - 1) * g < q₀ ^ 3 := by
    calc (q₀ - 1) * g = (q₀ - 1) * g * 1 := by ring
      _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_left _ (pow_pos hK'_pos 2)
      _ < q₀ ^ 3 := hcube
  have hqgh_lt : (q₀ - 1) * g * (P.s * P.v ^ 2) < q₀ ^ (2 * e₀ + 1) := by
    have h2 : 2 * ((q₀ - 1) * g * (P.s * P.v ^ 2)) = q₀ ^ (2 * e₀ + 1) + B₀ := by
      have : C₀ = A₀ + B₀ := hsum₀.symm
      dsimp only [C₀, A₀] at this; linarith
    have hB0_lt : B₀ < q₀ ^ (2 * e₀ + 1) := by
      have hle : q₀ ^ 3 ≤ q₀ ^ (2 * e₀ + 1) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
      dsimp only [B₀]; omega
    omega
  have hrad_final : q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 < q₀ ^ ((2 + ind) * e₀ + 12) := by
    have hmul_K : q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 * K' ^ 6 <
        q₀ ^ ((2 + ind) * e₀ + 12) * K' ^ 3 := by
      have h1 : q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 ≤
          q₀ ^ 2 * B₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s' := by
        have hsq := Nat.pow_le_pow_left hrad_le 2
        calc q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2
            ≤ q₀ ^ (3 * a) * (q₀ * B' * (q₀ - 1) * g * s' * P.v) ^ 2 :=
              Nat.mul_le_mul_left _ hsq
          _ = q₀ ^ 2 * (q₀ ^ a * B') ^ 2 * ((q₀ - 1) * g) ^ 2 * ((q₀ ^ a * s') * P.v ^ 2) * s' := by
              rw [show 3 * a = a + a + a by ring, pow_add, pow_add]; ring
          _ = q₀ ^ 2 * B₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s' := by
              rw [hB'_mul, hs'_mul]
      have hB0_sq : B₀ ^ 2 < ((q₀ - 1) * g) ^ 2 :=
        Nat.pow_lt_pow_left (by dsimp only [B₀]; omega) (by decide)
      have hcube3 : ((q₀ - 1) * g * K' ^ 2) ^ 3 < (q₀ ^ 3) ^ 3 :=
        Nat.pow_lt_pow_left hcube (by decide)
      have hexp_q : 2 + 9 + (2 * e₀ + 1) + e₀ * ind = (2 + ind) * e₀ + 12 := by ring
      calc q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 * K' ^ 6
          ≤ (q₀ ^ 2 * B₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s') * K' ^ 6 :=
            Nat.mul_le_mul_right _ h1
        _ < (q₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s') * K' ^ 6 := by
            have hlt_inner : B₀ ^ 2 * (q₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s' * K' ^ 6) <
                ((q₀ - 1) * g) ^ 2 * (q₀ ^ 2 * ((q₀ - 1) * g) ^ 2 * (P.s * P.v ^ 2) * s' * K' ^ 6) :=
              Nat.mul_lt_mul_of_pos_right hB0_sq (by positivity)
            linarith
        _ = q₀ ^ 2 * ((q₀ - 1) * g * K' ^ 2) ^ 3 * ((q₀ - 1) * g * (P.s * P.v ^ 2)) * s' := by ring
        _ ≤ q₀ ^ 2 * (q₀ ^ 3) ^ 3 * q₀ ^ (2 * e₀ + 1) * (q₀ ^ (e₀ * ind) * K' ^ 3) :=
            Nat.mul_le_mul
              (Nat.mul_le_mul (Nat.mul_le_mul_left _ hcube3.le) hqgh_lt.le) hs'_le
        _ = (q₀ ^ 2 * q₀ ^ 9 * q₀ ^ (2 * e₀ + 1) * q₀ ^ (e₀ * ind)) * K' ^ 3 := by
            rw [← pow_mul]; ring
        _ = q₀ ^ ((2 + ind) * e₀ + 12) * K' ^ 3 := by
            rw [← pow_add, ← pow_add, ← pow_add, hexp_q]
    have hK3_le_K6 : K' ^ 3 ≤ K' ^ 6 := Nat.pow_le_pow_right hK'_pos (by decide)
    have hmul3 : q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 * K' ^ 3 <
        q₀ ^ ((2 + ind) * e₀ + 12) * K' ^ 3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hK3_le_K6) hmul_K
    exact Nat.lt_of_mul_lt_mul_right hmul3
  exact ⟨hq₀_ge5, he₀_pos, ha_cases, hq₀_dvd_d, hn_lt,
    ⟨A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_final⟩⟩

/-- **ZERO-`ω(n)` Tier C Baker Impossibility for `3 ∤ n, q₀ % 3 = 2, e₀ ≥ 18`**
(reuses 54-prime `K(1/2) ≤ 20381853 * C`, uses TRUE `n < 4 * q₀^(4*e₀ + 8)` and discharges `a ≥ 2`
via unconditional `K' ≥ 3` + `one_restrained_three_dvd` for `K' = 1`!):
Under `OchemRaoUpdatedLowerBoundStmt` (`10^2200`): `False` for `e₀ ≥ 18` (`C ≤ 10^20`),
`e₀ ≥ 20` (`C ≤ 10^42`), and `e₀ ≥ 29` (`C ≤ 10^107`)! -/
theorem not_three_dvd_q0_mod3_eq2_tier_C_baker_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    (n q₀ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hmod2 : q₀ % 3 = 2)
    (hfail : n ≤ (radical n) ^ 2) :
    (18 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 20 → False) ∧
    (20 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 42 → False) ∧
    (29 ≤ P.m.factorization q₀ → C ≤ (10 : ℝ) ^ 107 → False) := by
  obtain ⟨hq₀_ge5, he₀_pos, ha_cases, _, hn_lt_nat,
    A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sq_lt⟩ :=
    not_three_dvd_tier_C_master_triple_v5i hodd hperf h3 P hα1 hq₀ hp_dvd hfail
  set e₀ : ℕ := P.m.factorization q₀
  set a : ℕ := (P.s * P.v ^ 2).factorization q₀
  have hind0 : (if q₀ % 3 = 1 then 1 else 0) = 0 := by simp only [hmod2]; decide
  rw [hind0] at hn_lt_nat hrad_sq_lt
  simp only [mul_zero, add_zero] at hn_lt_nat hrad_sq_lt
  have hq₀_ge1_r : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show 1 ≤ q₀ by omega)
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hn_lt_r : (n : ℝ) < 4 * (q₀ : ℝ) ^ (4 * e₀ + 8) := by
    have hcast : (n : ℝ) < ((4 * q₀ ^ (4 * e₀ + 8) : ℕ) : ℝ) := by exact_mod_cast hn_lt_nat
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hbase : ∀ (h18 : 18 ≤ e₀), (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 29 * C ^ 4 := by
    intro h18
    have habc := baker_effective_half_v5i C hC hBaker hA'_pos hB'_pos hsum' hcop'
    have hC'_r : (q₀ : ℝ) ^ (2 * e₀ + 1 - a) < (C' : ℝ) := by exact_mod_cast hC'_gt
    have hlt_C' := lt_trans hC'_r habc
    have hpow4 := pow_lt_pow_left₀ hlt_C' (by positivity) (by decide : 4 ≠ 0)
    have hR_pos : (0 : ℝ) < (radical (A' * B' * C') : ℝ) := by
      have hpos : 0 < A' * B' * C' := Nat.mul_pos (Nat.mul_pos hA'_pos hB'_pos) (by omega)
      exact Nat.cast_pos.mpr (radical_dvd_self hpos.ne').2
    have hR_rpow4 : ((radical (A' * B' * C') : ℝ) ^ (3 / 2 : ℝ)) ^ (4 : ℕ) =
        ((radical (A' * B' * C') : ℝ) ^ 2) ^ 3 := by
      rw [← Real.rpow_natCast ((radical (A' * B' * C') : ℝ) ^ (3 / 2 : ℝ)) 4,
        ← Real.rpow_mul hR_pos.le]
      have h6 : (3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
      rw [h6, Real.rpow_natCast, ← pow_mul]
    rw [← pow_mul, mul_pow, hR_rpow4] at hpow4
    have hrad_r : (q₀ : ℝ) ^ (3 * a) * (radical (A' * B' * C') : ℝ) ^ 2 <
        (q₀ : ℝ) ^ (2 * e₀ + 12) := by
      have hcast : ((q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 : ℕ) : ℝ) <
          ((q₀ ^ (2 * e₀ + 12) : ℕ) : ℝ) := by exact_mod_cast hrad_sq_lt
      simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
    have hrad_cube : ((q₀ : ℝ) ^ (3 * a) * (radical (A' * B' * C') : ℝ) ^ 2) ^ 3 <
        ((q₀ : ℝ) ^ (2 * e₀ + 12)) ^ 3 :=
      pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
    have hmul_q : (q₀ : ℝ) ^ (9 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 4) <
        (20381853 * C) ^ 4 * (q₀ : ℝ) ^ (6 * e₀ + 36) := by
      calc (q₀ : ℝ) ^ (9 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 4)
          < (q₀ : ℝ) ^ (9 * a) * ((20381853 * C) ^ 4 * ((radical (A' * B' * C') : ℝ) ^ 2) ^ 3) :=
            mul_lt_mul_of_pos_left hpow4 (by positivity)
        _ = (20381853 * C) ^ 4 * ((q₀ : ℝ) ^ (3 * a) * (radical (A' * B' * C') : ℝ) ^ 2) ^ 3 := by
            rw [mul_pow, ← pow_mul]; ring
        _ < (20381853 * C) ^ 4 * ((q₀ : ℝ) ^ (2 * e₀ + 12)) ^ 3 :=
            mul_lt_mul_of_pos_left hrad_cube (by positivity)
        _ = (20381853 * C) ^ 4 * (q₀ : ℝ) ^ (6 * e₀ + 36) := by
            rw [← pow_mul]; congr 2; ring
    have ha_le1 : a ≤ 1 := by rcases ha_cases with h0 | h1 <;> omega
    have hLHS_ge : (q₀ : ℝ) ^ (2 * e₀ - 32) * (q₀ : ℝ) ^ (6 * e₀ + 36) ≤
        (q₀ : ℝ) ^ (9 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 4) := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ hq₀_ge1_r (by omega)
    have hq_2038 : (q₀ : ℝ) ^ (2 * e₀ - 32) < (20381853 * C) ^ 4 :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hLHS_ge hmul_q) (by positivity)
    have hcoef : (20381853 : ℝ) ^ 4 ≤ 2 * (10 : ℝ) ^ 29 := by norm_num
    rw [mul_pow] at hq_2038
    exact lt_of_lt_of_le hq_2038 (mul_le_mul_of_nonneg_right hcoef (by positivity))
  refine ⟨?_, ?_, ?_⟩
  · intro h18 hC20
    have hq_bd : (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 109 := by
      have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 80 := by
        calc C ^ 4 ≤ ((10 : ℝ) ^ 20) ^ 4 := pow_le_pow_left₀ hC.le hC20 4
          _ = (10 : ℝ) ^ 80 := by rw [← pow_mul]
      calc (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 29 * C ^ 4 := hbase h18
        _ ≤ 2 * (10 : ℝ) ^ 29 * (10 : ℝ) ^ 80 := mul_le_mul_of_nonneg_left hC4 (by positivity)
        _ = 2 * (10 : ℝ) ^ 109 := by rw [mul_assoc, ← pow_add]
    have hn_le : (n : ℝ) < (10 : ℝ) ^ 2200 := by
      have h4_20 : (4 : ℝ) * (2 : ℝ) ^ 20 ≤ (10 : ℝ) ^ 20 := by norm_num
      calc (n : ℝ) < 4 * (q₀ : ℝ) ^ (4 * e₀ + 8) := hn_lt_r
        _ ≤ 4 * (q₀ : ℝ) ^ (20 * (2 * e₀ - 32)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₀_ge1_r (by omega)) (by norm_num)
        _ = 4 * ((q₀ : ℝ) ^ (2 * e₀ - 32)) ^ 20 := by rw [← pow_mul, mul_comm 20]
        _ < 4 * (2 * (10 : ℝ) ^ 109) ^ 20 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_bd (by positivity) (by decide)) (by norm_num)
        _ = (4 * (2 : ℝ) ^ 20) * (10 : ℝ) ^ 2180 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 20 * (10 : ℝ) ^ 2180 := mul_le_mul_of_nonneg_right h4_20 (by positivity)
        _ = (10 : ℝ) ^ 2200 := by rw [← pow_add]
    exact lt_asymm hn_le hn_gt
  · intro h20 hC42
    have hq_bd : (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 197 := by
      have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 168 := by
        calc C ^ 4 ≤ ((10 : ℝ) ^ 42) ^ 4 := pow_le_pow_left₀ hC.le hC42 4
          _ = (10 : ℝ) ^ 168 := by rw [← pow_mul]
      calc (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 29 * C ^ 4 := hbase (by omega)
        _ ≤ 2 * (10 : ℝ) ^ 29 * (10 : ℝ) ^ 168 := mul_le_mul_of_nonneg_left hC4 (by positivity)
        _ = 2 * (10 : ℝ) ^ 197 := by rw [mul_assoc, ← pow_add]
    have hn_le : (n : ℝ) < (10 : ℝ) ^ 2200 := by
      have h4_11 : (4 : ℝ) * (2 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 33 := by norm_num
      calc (n : ℝ) < 4 * (q₀ : ℝ) ^ (4 * e₀ + 8) := hn_lt_r
        _ ≤ 4 * (q₀ : ℝ) ^ (11 * (2 * e₀ - 32)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₀_ge1_r (by omega)) (by norm_num)
        _ = 4 * ((q₀ : ℝ) ^ (2 * e₀ - 32)) ^ 11 := by rw [← pow_mul, mul_comm 11]
        _ < 4 * (2 * (10 : ℝ) ^ 197) ^ 11 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_bd (by positivity) (by decide)) (by norm_num)
        _ = (4 * (2 : ℝ) ^ 11) * (10 : ℝ) ^ 2167 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 33 * (10 : ℝ) ^ 2167 := mul_le_mul_of_nonneg_right h4_11 (by positivity)
        _ = (10 : ℝ) ^ 2200 := by rw [← pow_add]
    exact lt_asymm hn_le hn_gt
  · intro h29 hC107
    have hq_bd : (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 457 := by
      have hC4 : C ^ 4 ≤ (10 : ℝ) ^ 428 := by
        calc C ^ 4 ≤ ((10 : ℝ) ^ 107) ^ 4 := pow_le_pow_left₀ hC.le hC107 4
          _ = (10 : ℝ) ^ 428 := by rw [← pow_mul]
      calc (q₀ : ℝ) ^ (2 * e₀ - 32) < 2 * (10 : ℝ) ^ 29 * C ^ 4 := hbase (by omega)
        _ ≤ 2 * (10 : ℝ) ^ 29 * (10 : ℝ) ^ 428 := mul_le_mul_of_nonneg_left hC4 (by positivity)
        _ = 2 * (10 : ℝ) ^ 457 := by rw [mul_assoc, ← pow_add]
    have hn13_lt : (n : ℝ) ^ 13 < (10 : ℝ) ^ 28600 := by
      have h2_88 : (4 : ℝ) ^ 13 * (2 : ℝ) ^ 62 ≤ (10 : ℝ) ^ 266 := by
        have h1 : (4 : ℝ) ^ 13 * (2 : ℝ) ^ 62 = (2 : ℝ) ^ 88 := by norm_num
        have h2 : (2 : ℝ) ^ 88 ≤ (10 : ℝ) ^ 30 := by
          calc (2 : ℝ) ^ 88 ≤ (2 : ℝ) ^ 90 := pow_le_pow_right₀ (by norm_num) (by decide)
            _ = ((2 : ℝ) ^ 3) ^ 30 := by rw [← pow_mul]
            _ ≤ (10 : ℝ) ^ 30 := pow_le_pow_left₀ (by positivity) (by norm_num) 30
        exact le_trans (h1.le.trans h2) (pow_le_pow_right₀ (by norm_num) (by decide))
      calc (n : ℝ) ^ 13 < (4 * (q₀ : ℝ) ^ (4 * e₀ + 8)) ^ 13 :=
            pow_lt_pow_left₀ hn_lt_r (Nat.cast_nonneg _) (by decide)
        _ = 4 ^ 13 * (q₀ : ℝ) ^ (13 * (4 * e₀ + 8)) := by rw [mul_pow, ← pow_mul, mul_comm _ 13]
        _ ≤ 4 ^ 13 * (q₀ : ℝ) ^ (62 * (2 * e₀ - 32)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₀_ge1_r (by omega)) (by positivity)
        _ = 4 ^ 13 * ((q₀ : ℝ) ^ (2 * e₀ - 32)) ^ 62 := by rw [← pow_mul, mul_comm 62]
        _ < 4 ^ 13 * (2 * (10 : ℝ) ^ 457) ^ 62 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_bd (by positivity) (by decide)) (by positivity)
        _ = (4 ^ 13 * (2 : ℝ) ^ 62) * (10 : ℝ) ^ 28334 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 266 * (10 : ℝ) ^ 28334 := mul_le_mul_of_nonneg_right h2_88 (by positivity)
        _ = (10 : ℝ) ^ 28600 := by rw [← pow_add]
    have hn13_gt : (10 : ℝ) ^ 28600 < (n : ℝ) ^ 13 := by
      calc (10 : ℝ) ^ 28600 = ((10 : ℝ) ^ 2200) ^ 13 := by rw [← pow_mul]
        _ < (n : ℝ) ^ 13 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
    exact lt_asymm hn13_lt hn13_gt

/-! ### Block 5 (`F7-7D`, ORACLE-2-FIXED) — Non-Vacuous Direct Baker `rad(d) ≤ R₀, ω(n) ≤ W` (`a = 0`) -/

private theorem direct_baker_rad_d_core_v5i
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n q₀ W : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha0 : ¬ (q₀ ∣ P.s * P.v ^ 2)) (hωW : omega n ≤ W) (hW2 : 2 ≤ W) :
    (n : ℝ) ^ 2 <
      64 * (((max C 1 * (5 : ℝ) ^ (1 + omega P.index) * 294551) ^ 15 *
        (radical P.index : ℝ) ^ 18)) ^ (3 * (W - 2)) := by
  have hm_pos : 0 < P.m := m_pos_v5i P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  set e₀ : ℕ := P.m.factorization q₀
  set m₀ : ℕ := nonGeneratorPart P q₀
  obtain ⟨q₁, hq₁, hp_dvd₁, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_eq : q₀ = q₁ := huniq.1 q₀ hq₀ hp_dvd
  subst hq₀_eq
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, hm₀_pf_eq, _, _, hm₀_fac_eq, _, _, hσm₀_lt, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hind_spec := alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hfac_q₀ : P.index.factorization q₀ = (σ 1 (m₀ ^ 2)).factorization q₀ := hind_spec.1
  -- Step 1: `a = 0` ⇒ `q₀ ^ (2 * e₀) ∣ σ 1 (m₀ ^ 2)` ⇒ `n < 8 * m₀ ^ 6`
  have hq_ndvd_s : ¬ (q₀ ∣ P.s) := fun h ↦ ha0 (dvd_mul_of_dvd_left h _)
  have hq_ndvd_v : ¬ (q₀ ∣ P.v) := fun h ↦ ha0 (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
  have hqe_dvd_u : q₀ ^ e₀ ∣ P.u := by
    have hqe_m : q₀ ^ e₀ ∣ P.s * P.u * P.v :=
      (hq₀_pr.pow_dvd_iff_le_factorization hm_pos.ne').mpr (le_refl e₀)
    have hcop_s : Nat.Coprime (q₀ ^ e₀) P.s := (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_s).pow_left e₀
    have hcop_v : Nat.Coprime (q₀ ^ e₀) P.v := (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_v).pow_left e₀
    exact hcop_s.dvd_of_dvd_mul_left (hcop_v.dvd_of_dvd_mul_right hqe_m)
  have hq2e_dvd_d : q₀ ^ (2 * e₀) ∣ P.index := by
    dsimp only [OddPerfectParams.index]
    have hd : q₀ ^ (2 * e₀) ∣ P.u ^ 2 := by
      simpa only [← pow_mul, mul_comm e₀ 2] using pow_dvd_pow_of_dvd hqe_dvd_u 2
    exact dvd_mul_of_dvd_right hd P.s
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hσm₀_pos : 0 < σ 1 (m₀ ^ 2) := lt_trans (pow_pos hm₀_pos 2)
    (alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.2.2.2.2.2.1
  have hq2e_le_σm₀ : q₀ ^ (2 * e₀) ≤ σ 1 (m₀ ^ 2) := by
    have hle_fac : 2 * e₀ ≤ P.index.factorization q₀ :=
      (hq₀_pr.pow_dvd_iff_le_factorization hd_pos.ne').mp hq2e_dvd_d
    have hdvd_σ : q₀ ^ (2 * e₀) ∣ σ 1 (m₀ ^ 2) :=
      (hq₀_pr.pow_dvd_iff_le_factorization hσm₀_pos.ne').mpr (hfac_q₀ ▸ hle_fac)
    exact Nat.le_of_dvd hσm₀_pos hdvd_σ
  have hq2e_lt : q₀ ^ (2 * e₀) < 2 * m₀ ^ 2 := lt_of_le_of_lt hq2e_le_σm₀ hσm₀_lt
  have h2p_lt : 2 * P.p < 3 * q₀ ^ (2 * e₀) := huniq.2.2.1
  have hn_lt_8m₀6 : n < 8 * m₀ ^ 6 := by
    have hm2_eq : P.m ^ 2 = q₀ ^ (2 * e₀) * m₀ ^ 2 := by
      rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]; ring
    have h2n_lt : 2 * n < 2 * (8 * m₀ ^ 6) := by
      calc 2 * n = (2 * P.p) * (q₀ ^ (2 * e₀) * m₀ ^ 2) := by
            conv_lhs => rw [P.hn_eq]
            rw [hα1, pow_one, hm2_eq]; ring
        _ < (3 * q₀ ^ (2 * e₀)) * (q₀ ^ (2 * e₀) * m₀ ^ 2) :=
            Nat.mul_lt_mul_of_pos_right h2p_lt (Nat.mul_pos (pow_pos hq₀_pr.pos _) (pow_pos hm₀_pos 2))
        _ = 3 * (q₀ ^ (2 * e₀) * q₀ ^ (2 * e₀)) * m₀ ^ 2 := by ring
        _ < 3 * ((2 * m₀ ^ 2) * (2 * m₀ ^ 2)) * m₀ ^ 2 :=
            Nat.mul_lt_mul_of_pos_right
              (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hq2e_lt hq2e_lt) (by decide))
              (pow_pos hm₀_pos 2)
        _ = 12 * m₀ ^ 6 := by ring
        _ < 16 * m₀ ^ 6 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hm₀_pos 6)
        _ = 2 * (8 * m₀ ^ 6) := by ring
    exact Nat.lt_of_mul_lt_mul_left h2n_lt
  -- Step 2: Direct Baker (`ε = 1/5`, 30-prime cert `294551`) per prime `q ∈ m₀.primeFactors`
  set C₁ : ℝ := max C 1
  set B : ℝ := (C₁ * (5 : ℝ) ^ (1 + omega P.index) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18
  have hB_ge1 : (1 : ℝ) ≤ B := by
    have hC1 : (1 : ℝ) ≤ C₁ := le_max_right C 1
    have hrad1 : (1 : ℝ) ≤ (radical P.index : ℝ) := Nat.one_le_cast.mpr (radical_dvd_self hd_pos.ne').2
    have h51 : (1 : ℝ) ≤ (5 : ℝ) ^ (1 + omega P.index) := one_le_pow₀ (by norm_num)
    have hbase1 : (1 : ℝ) ≤ C₁ * (5 : ℝ) ^ (1 + omega P.index) * 294551 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hbase1) (one_le_pow₀ hrad1)
  have hpf_m₀_sub : m₀.primeFactors ⊆ P.m.primeFactors.erase q₀ := by
    rw [show m₀.primeFactors = P.m.primeFactors.erase q₀ from hm₀_pf_eq]
  have hm₀_card : m₀.primeFactors.card ≤ W - 2 := by
    have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
    unfold omega at hωW hω_eq
    have h1 := Finset.card_le_card hpf_m₀_sub
    rw [Finset.card_erase_of_mem hq₀] at h1
    omega
  have hper_q : ∀ q ∈ m₀.primeFactors, ((q : ℝ) ^ (2 * m₀.factorization q)) ^ 2 ≤ B := by
    intro q hq
    have hq_er := hpf_m₀_sub hq
    have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq_er).1
    have hq_m : q ∈ P.m.primeFactors := Finset.mem_of_mem_erase hq_er
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
    rw [hm₀_fac_eq q hq]
    set eq_ : ℕ := P.m.factorization q
    have heq_pos : 1 ≤ eq_ :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
    have hσq_dvd_d : σ 1 (q ^ (2 * eq_)) ∣ P.index := huniq.2.2.2.1 q hq_m hq_ne
    have hσq_pos : 0 < σ 1 (q ^ (2 * eq_)) := by
      rw [sigma_one_prime_pow hq_pr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    set b_q : ℕ := (q - 1) * σ 1 (q ^ (2 * eq_))
    set c_q : ℕ := q ^ (2 * eq_ + 1)
    have hb_pos : 0 < b_q := Nat.mul_pos (by have := hq_pr.two_le; omega) hσq_pos
    have hsum_q : 1 + b_q = c_q := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * eq_)
    set M_q : ℕ := 1 * b_q * c_q
    have hωM : omega M_q ≤ 1 + omega (q - 1) + omega P.index := by
      have hsub : M_q.primeFactors ⊆ insert q ((q - 1).primeFactors ∪ P.index.primeFactors) := by
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := Nat.dvd_of_mem_primeFactors hr
        dsimp only [M_q] at hrd
        rw [one_mul] at hrd
        rcases hrp.dvd_mul.mp hrd with hrb | hrc
        · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              ((Nat.mem_primeFactors_of_ne_zero (by have := hq_pr.two_le; omega)).mpr ⟨hrp, hrq1⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              ((Nat.mem_primeFactors_of_ne_zero hd_pos.ne').mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d⟩))
        · rw [(Nat.prime_dvd_prime_iff_eq hrp hq_pr).mp (hrp.dvd_of_dvd_pow hrc)]
          exact Finset.mem_insert_self _ _
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le q ((q - 1).primeFactors ∪ P.index.primeFactors)
      have h3 := Finset.card_union_le (q - 1).primeFactors P.index.primeFactors
      unfold omega; omega
    have hradM : radical M_q ≤ q ^ 2 * radical P.index := by
      have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
      have hT_pos : 0 < q * (q - 1) * radical P.index :=
        Nat.mul_pos (Nat.mul_pos hq_pr.pos (by have := hq_pr.two_le; omega)) hrad_d_pos
      have h1 : radical M_q ≤ q * (q - 1) * radical P.index := by
        refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := Nat.dvd_of_mem_primeFactors hr
        dsimp only [M_q] at hrd
        rw [one_mul] at hrd
        rcases hrp.dvd_mul.mp hrd with hrb | hrc
        · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) _
          · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
              ((Nat.mem_primeFactors_of_ne_zero hd_pos.ne').mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d⟩)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrc) (q - 1)) _
      calc radical M_q ≤ q * (q - 1) * radical P.index := h1
        _ ≤ q * q * radical P.index := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q (Nat.sub_le q 1))
        _ = q ^ 2 * radical P.index := by ring
    have h5_15M : 5 ^ (15 * omega M_q) ≤ (5 ^ (1 + omega P.index) * 294551) ^ 15 * q ^ 5 := by
      have hcert := Nat.pow_le_pow_left (pow_five_omega_cube_le_cert (show 0 < q - 1 by have := hq_pr.two_le; omega)) 5
      rw [← pow_mul, mul_pow, ← pow_mul, show 3 * omega (q - 1) * 5 = 15 * omega (q - 1) by ring] at hcert
      have hq1_le : (q - 1) ^ 5 ≤ q ^ 5 := Nat.pow_le_pow_left (Nat.sub_le q 1) 5
      calc 5 ^ (15 * omega M_q) ≤ 5 ^ (15 * (1 + omega P.index + omega (q - 1))) :=
            Nat.pow_le_pow_right (by decide : 0 < 5) (by omega)
        _ = 5 ^ (15 * (1 + omega P.index)) * 5 ^ (15 * omega (q - 1)) := by rw [mul_add, pow_add]
        _ ≤ 5 ^ (15 * (1 + omega P.index)) * (294551 ^ 15 * (q - 1) ^ 5) :=
            Nat.mul_le_mul_left _ hcert
        _ ≤ 5 ^ (15 * (1 + omega P.index)) * (294551 ^ 15 * q ^ 5) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq1_le)
        _ = (5 ^ (1 + omega P.index) * 294551) ^ 15 * q ^ 5 := by
            rw [mul_pow, ← pow_mul, mul_comm (1 + omega P.index) 15]; ring
    have habc := hBaker (1 / 5) (by norm_num) 1 b_q c_q zero_lt_one hb_pos hsum_q (Nat.coprime_one_left _)
    have hinv5 : (1 / 5 : ℝ) ^ (-(omega M_q : ℤ)) = (5 : ℝ) ^ omega M_q := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
    have h65 : (1 : ℝ) + 1 / 5 = 6 / 5 := by norm_num
    change (c_q : ℝ) < C * (1 / 5 : ℝ) ^ (-(omega M_q : ℤ)) * (radical M_q : ℝ) ^ (1 + 1 / 5 : ℝ) at habc
    rw [hinv5, h65] at habc
    have hpow15 := pow_lt_pow_left₀ habc (by positivity) (by decide : 15 ≠ 0)
    have hrpow15 : ((radical M_q : ℝ) ^ (6 / 5 : ℝ)) ^ (15 : ℕ) ≤
        (q : ℝ) ^ 36 * (radical P.index : ℝ) ^ 18 := by
      rw [← Real.rpow_natCast ((radical M_q : ℝ) ^ (6 / 5 : ℝ)) 15,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
      have h18 : (6 / 5 : ℝ) * ((15 : ℕ) : ℝ) = ((18 : ℕ) : ℝ) := by norm_num
      rw [h18, Real.rpow_natCast]
      have hr : (radical M_q : ℝ) ≤ (q : ℝ) ^ 2 * (radical P.index : ℝ) := by exact_mod_cast hradM
      calc (radical M_q : ℝ) ^ 18 ≤ ((q : ℝ) ^ 2 * (radical P.index : ℝ)) ^ 18 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hr 18
        _ = (q : ℝ) ^ 36 * (radical P.index : ℝ) ^ 18 := by rw [mul_pow, ← pow_mul]
    have h5_15M_r : ((5 : ℝ) ^ omega M_q) ^ 15 ≤
        ((5 : ℝ) ^ (1 + omega P.index) * 294551) ^ 15 * (q : ℝ) ^ 5 := by
      have hcast : ((5 ^ (15 * omega M_q) : ℕ) : ℝ) ≤
          (((5 ^ (1 + omega P.index) * 294551) ^ 15 * q ^ 5 : ℕ) : ℝ) := by exact_mod_cast h5_15M
      rw [← pow_mul, mul_comm (omega M_q) 15]
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hq_ge1_r : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq_pr.one_le
    have hcomb : ((q : ℝ) ^ (2 * eq_)) ^ 2 * (q : ℝ) ^ 41 < B * (q : ℝ) ^ 41 := by
      have hC15 : C ^ 15 ≤ C₁ ^ 15 := pow_le_pow_left₀ hC.le (le_max_left C 1) 15
      calc ((q : ℝ) ^ (2 * eq_)) ^ 2 * (q : ℝ) ^ 41
          = (q : ℝ) ^ (4 * eq_ + 41) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        _ ≤ (q : ℝ) ^ (30 * eq_ + 15) := pow_le_pow_right₀ hq_ge1_r (by omega)
        _ = ((c_q : ℝ)) ^ 15 := by dsimp only [c_q]; rw [Nat.cast_pow, ← pow_mul]; congr 1; ring
        _ < (C * (5 : ℝ) ^ omega M_q * (radical M_q : ℝ) ^ (6 / 5 : ℝ)) ^ 15 := hpow15
        _ = C ^ 15 * ((5 : ℝ) ^ omega M_q) ^ 15 * ((radical M_q : ℝ) ^ (6 / 5 : ℝ)) ^ 15 := by
            rw [mul_pow, mul_pow]
        _ ≤ C₁ ^ 15 * (((5 : ℝ) ^ (1 + omega P.index) * 294551) ^ 15 * (q : ℝ) ^ 5) *
              ((q : ℝ) ^ 36 * (radical P.index : ℝ) ^ 18) :=
            mul_le_mul (mul_le_mul hC15 h5_15M_r (by positivity) (by positivity))
              hrpow15 (by positivity) (by positivity)
        _ = ((C₁ * (5 : ℝ) ^ (1 + omega P.index) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18) *
              ((q : ℝ) ^ 5 * (q : ℝ) ^ 36) := by rw [mul_pow, mul_pow]; ring
        _ = B * (q : ℝ) ^ 41 := by dsimp only [B]; rw [← pow_add]
    exact (lt_of_mul_lt_mul_right hcomb (by positivity)).le
  -- Step 3: Multiply over `m₀.primeFactors`
  have hm₀_pow4 : ((m₀ : ℝ) ^ 2) ^ 2 ≤ B ^ (W - 2) := by
    have hfac_prod : m₀ = ∏ q ∈ m₀.primeFactors, q ^ m₀.factorization q := by
      have h := (Nat.prod_factorization_pow_eq_self hm₀_pos.ne').symm
      rwa [Finsupp.prod, Nat.support_factorization] at h
    have hprod_eq : ((m₀ : ℝ) ^ 2) ^ 2 =
        ∏ q ∈ m₀.primeFactors, ((q : ℝ) ^ (2 * m₀.factorization q)) ^ 2 := by
      conv_lhs => rw [hfac_prod]
      rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [Nat.cast_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [hprod_eq]
    calc ∏ q ∈ m₀.primeFactors, ((q : ℝ) ^ (2 * m₀.factorization q)) ^ 2
        ≤ ∏ _q ∈ m₀.primeFactors, B := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hper_q
      _ = B ^ m₀.primeFactors.card := Finset.prod_const B
      _ ≤ B ^ (W - 2) := pow_le_pow_right₀ hB_ge1 hm₀_card
  have hn_r : (n : ℝ) < 8 * (m₀ : ℝ) ^ 6 := by exact_mod_cast hn_lt_8m₀6
  calc (n : ℝ) ^ 2 < (8 * (m₀ : ℝ) ^ 6) ^ 2 := pow_lt_pow_left₀ hn_r (Nat.cast_nonneg _) (by decide)
    _ = 64 * (((m₀ : ℝ) ^ 2) ^ 2) ^ 3 := by ring
    _ ≤ 64 * (B ^ (W - 2)) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm₀_pow4 3) (by norm_num)
    _ = 64 * B ^ (3 * (W - 2)) := by rw [← pow_mul, mul_comm (W - 2) 3]

/-- **Non-Vacuous Direct Baker `rad(d) ≤ R₀` with `ω(n) ≤ W` (`a = 0`, 30-prime cert `294551`)**:
Bypasses `exp(48 * √B₁)` completely via `n < 8 * m₀^6`! Keeps ONLY Oracle-2-certified non-vacuous
regimes below `10^2200`:
1. `(W = 10, ω(d) = 2, radical P.index ≤ 1000, C ≤ 11)` → `False`;
2. `(W = 10, ω(d) = 3, radical P.index ≤ 500, C ≤ 5)` → `False`;
3. `(W = 12, ω(d) = 2, radical P.index ≤ 21, C ≤ 4)` → `False`. -/
theorem direct_baker_rad_d_bounded_omega_impossible
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε →
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hOR : OchemRaoUpdatedLowerBoundStmt)
    (n q₀ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha0 : ¬ (q₀ ∣ P.s * P.v ^ 2)) :
    (omega n ≤ 10 → omega P.index = 2 → radical P.index ≤ 1000 → C ≤ 11 → False) ∧
    (omega n ≤ 10 → omega P.index = 3 → radical P.index ≤ 500 → C ≤ 5 → False) ∧
    (omega n ≤ 12 → omega P.index = 2 → radical P.index ≤ 21 → C ≤ 4 → False) := by
  have hn2_gt : (10 : ℝ) ^ 4400 < (n : ℝ) ^ 2 := by
    have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
      rwa [Nat.cast_pow, Nat.cast_ofNat] at h
    calc (10 : ℝ) ^ 4400 = ((10 : ℝ) ^ 2200) ^ 2 := by rw [← pow_mul]
      _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hn_gt (by positivity) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro hω10 hωd2 hrad1000 hC11
    have hcore := direct_baker_rad_d_core_v5i C hC hBaker hodd hperf P hα1 hq₀ hp_dvd ha0 hω10 (by decide)
    rw [hωd2] at hcore
    have hC1 : max C 1 ≤ 11 := max_le hC11 (by norm_num)
    have hrad_r : (radical P.index : ℝ) ≤ 1000 := by exact_mod_cast hrad1000
    have hbase : (max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18 ≤
        13 * (10 : ℝ) ^ 182 := by
      have h1 : max C 1 * (5 : ℝ) ^ (1 + 2) * 294551 ≤ 405007625 := by
        calc max C 1 * (5 : ℝ) ^ (1 + 2) * 294551
            ≤ 11 * (5 : ℝ) ^ (1 + 2) * 294551 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by norm_num)) (by norm_num)
          _ = 405007625 := by norm_num
      have h5 : (405007625 : ℝ) ^ 5 * (1000 : ℝ) ^ 6 ≤ 109 * (10 : ℝ) ^ 59 := by norm_num
      have h3 : (109 : ℝ) ^ 3 ≤ 13 * (10 : ℝ) ^ 5 := by norm_num
      calc (max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18
          ≤ (405007625 : ℝ) ^ 15 * (1000 : ℝ) ^ 18 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 15)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 18) (by positivity) (by positivity)
        _ = ((405007625 : ℝ) ^ 5 * (1000 : ℝ) ^ 6) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (109 * (10 : ℝ) ^ 59) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
        _ = (109 : ℝ) ^ 3 * (10 : ℝ) ^ 177 := by rw [mul_pow, ← pow_mul]
        _ ≤ (13 * (10 : ℝ) ^ 5) * (10 : ℝ) ^ 177 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 13 * (10 : ℝ) ^ 182 := by rw [mul_assoc, ← pow_add]
    have h64 : (64 : ℝ) * (13 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 32 := by norm_num
    have hle : (n : ℝ) ^ 2 < (10 : ℝ) ^ 4400 := by
      calc (n : ℝ) ^ 2 < 64 * ((max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 *
            (radical P.index : ℝ) ^ 18) ^ (3 * (10 - 2)) := hcore
        _ ≤ 64 * (13 * (10 : ℝ) ^ 182) ^ 24 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 24) (by norm_num)
        _ = (64 * (13 : ℝ) ^ 24) * (10 : ℝ) ^ 4368 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 32 * (10 : ℝ) ^ 4368 := mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = (10 : ℝ) ^ 4400 := by rw [← pow_add]
    exact lt_asymm hle hn2_gt
  · intro hω10 hωd3 hrad500 hC5
    have hcore := direct_baker_rad_d_core_v5i C hC hBaker hodd hperf P hα1 hq₀ hp_dvd ha0 hω10 (by decide)
    rw [hωd3] at hcore
    have hC1 : max C 1 ≤ 5 := max_le hC5 (by norm_num)
    have hrad_r : (radical P.index : ℝ) ≤ 500 := by exact_mod_cast hrad500
    have hbase : (max C 1 * (5 : ℝ) ^ (1 + 3) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18 ≤
        12 * (10 : ℝ) ^ 182 := by
      have h1 : max C 1 * (5 : ℝ) ^ (1 + 3) * 294551 ≤ 920471875 := by
        calc max C 1 * (5 : ℝ) ^ (1 + 3) * 294551
            ≤ 5 * (5 : ℝ) ^ (1 + 3) * 294551 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by norm_num)) (by norm_num)
          _ = 920471875 := by norm_num
      have h5 : (920471875 : ℝ) ^ 5 * (500 : ℝ) ^ 6 ≤ 104 * (10 : ℝ) ^ 59 := by norm_num
      have h3 : (104 : ℝ) ^ 3 ≤ 12 * (10 : ℝ) ^ 5 := by norm_num
      calc (max C 1 * (5 : ℝ) ^ (1 + 3) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18
          ≤ (920471875 : ℝ) ^ 15 * (500 : ℝ) ^ 18 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 15)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 18) (by positivity) (by positivity)
        _ = ((920471875 : ℝ) ^ 5 * (500 : ℝ) ^ 6) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (104 * (10 : ℝ) ^ 59) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
        _ = (104 : ℝ) ^ 3 * (10 : ℝ) ^ 177 := by rw [mul_pow, ← pow_mul]
        _ ≤ (12 * (10 : ℝ) ^ 5) * (10 : ℝ) ^ 177 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 12 * (10 : ℝ) ^ 182 := by rw [mul_assoc, ← pow_add]
    have h64 : (64 : ℝ) * (12 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 32 := by norm_num
    have hle : (n : ℝ) ^ 2 < (10 : ℝ) ^ 4400 := by
      calc (n : ℝ) ^ 2 < 64 * ((max C 1 * (5 : ℝ) ^ (1 + 3) * 294551) ^ 15 *
            (radical P.index : ℝ) ^ 18) ^ (3 * (10 - 2)) := hcore
        _ ≤ 64 * (12 * (10 : ℝ) ^ 182) ^ 24 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 24) (by norm_num)
        _ = (64 * (12 : ℝ) ^ 24) * (10 : ℝ) ^ 4368 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 32 * (10 : ℝ) ^ 4368 := mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = (10 : ℝ) ^ 4400 := by rw [← pow_add]
    exact lt_asymm hle hn2_gt
  · intro hω12 hωd2 hrad21 hC4
    have hcore := direct_baker_rad_d_core_v5i C hC hBaker hodd hperf P hα1 hq₀ hp_dvd ha0 hω12 (by decide)
    rw [hωd2] at hcore
    have hC1 : max C 1 ≤ 4 := max_le hC4 (by norm_num)
    have hrad_r : (radical P.index : ℝ) ≤ 21 := by exact_mod_cast hrad21
    have hbase : (max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18 ≤
        22 * (10 : ℝ) ^ 145 := by
      have h1 : max C 1 * (5 : ℝ) ^ (1 + 2) * 294551 ≤ 147275500 := by
        calc max C 1 * (5 : ℝ) ^ (1 + 2) * 294551
            ≤ 4 * (5 : ℝ) ^ (1 + 2) * 294551 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC1 (by norm_num)) (by norm_num)
          _ = 147275500 := by norm_num
      have h5 : (147275500 : ℝ) ^ 5 * (21 : ℝ) ^ 6 ≤ 595 * (10 : ℝ) ^ 46 := by norm_num
      have h3 : (595 : ℝ) ^ 3 ≤ 22 * (10 : ℝ) ^ 7 := by norm_num
      calc (max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 * (radical P.index : ℝ) ^ 18
          ≤ (147275500 : ℝ) ^ 15 * (21 : ℝ) ^ 18 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) h1 15)
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_r 18) (by positivity) (by positivity)
        _ = ((147275500 : ℝ) ^ 5 * (21 : ℝ) ^ 6) ^ 3 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (595 * (10 : ℝ) ^ 46) ^ 3 := pow_le_pow_left₀ (by positivity) h5 3
        _ = (595 : ℝ) ^ 3 * (10 : ℝ) ^ 138 := by rw [mul_pow, ← pow_mul]
        _ ≤ (22 * (10 : ℝ) ^ 7) * (10 : ℝ) ^ 138 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 22 * (10 : ℝ) ^ 145 := by rw [mul_assoc, ← pow_add]
    have h64 : (64 : ℝ) * (22 : ℝ) ^ 30 ≤ (10 : ℝ) ^ 50 := by norm_num
    have hle : (n : ℝ) ^ 2 < (10 : ℝ) ^ 4400 := by
      calc (n : ℝ) ^ 2 < 64 * ((max C 1 * (5 : ℝ) ^ (1 + 2) * 294551) ^ 15 *
            (radical P.index : ℝ) ^ 18) ^ (3 * (12 - 2)) := hcore
        _ ≤ 64 * (22 * (10 : ℝ) ^ 145) ^ 30 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase 30) (by norm_num)
        _ = (64 * (22 : ℝ) ^ 30) * (10 : ℝ) ^ 4350 := by rw [mul_pow, ← pow_mul, ← mul_assoc]
        _ ≤ (10 : ℝ) ^ 50 * (10 : ℝ) ^ 4350 := mul_le_mul_of_nonneg_right h64 (by positivity)
        _ = (10 : ℝ) ^ 4400 := by rw [← pow_add]
    exact lt_asymm hle hn2_gt

/-! ### Block 6 (`F7-Table3.2`, AIRTIGHT) — Explicit `EffectiveABC` (`K(1/N)`) Ochem–Rao Impossibilities -/

/-- **One-Line `EffectiveABC` + Ochem–Rao (`10^2200`) Annihilation Bundle**:
Turns the already-proved Lock B and `ResLockBAlpha5` bounds (`K(1/24), K(1/48), K(1/96)`) directly
into `False` theorems under Ochem–Rao whenever `K(1/N)` lies below the exact certified threshold! -/
theorem effective_abc_lock_b_and_reslockb5_impossible_of_ochem_rao
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (hOR : OchemRaoUpdatedLowerBoundStmt)
    {a b R S n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (ResLockBAlpha5 a b R S n P → (eulerPreimages P).card = 3 → K (1 / 96) ≤ (10 : ℝ) ^ 32 → False) ∧
    (ResLockBAlpha5 a b R S n P → P.p % 3 = 2 → (eulerPreimages P).card = 4 → K (1 / 96) ≤ (10 : ℝ) ^ 6 → False) ∧
    (ResLockBAlpha5 a b R S n P → Nat.Coprime (P.p - 1) 105 → K (1 / 96) ≤ (10 : ℝ) ^ 7 → False) ∧
    (P.m < P.p ^ P.α → 17 ≤ P.α → P.p % 3 = 2 → K (1 / 24) ≤ (10 : ℝ) ^ 18 → False) ∧
    (P.m < P.p ^ P.α → 13 ≤ P.α → P.p % 3 = 2 → K (1 / 48) ≤ (10 : ℝ) ^ 19 → False) ∧
    (P.m < P.p ^ P.α → 9 ≤ P.α → P.p % 3 = 2 → K (1 / 96) ≤ (10 : ℝ) ^ 1 → False) := by
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr (hOR n hodd hperf).1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at h
  have hK96_pos : 0 < K (1 / 96) := (hABC (1 / 96) (by norm_num)).1
  have hK48_pos : 0 < K (1 / 48) := (hABC (1 / 48) (by norm_num)).1
  have hK24_pos : 0 < K (1 / 24) := (hABC (1 / 24) (by norm_num)).1
  have hkill : ∀ {X : ℝ} {e k : ℕ}, 0 < X → (n : ℝ) < X ^ e → X ≤ (10 : ℝ) ^ k →
      e * k ≤ 2200 → False := by
    intro X e k hX hn_lt hX_le hek
    have hle : X ^ e ≤ (10 : ℝ) ^ 2200 := by
      calc X ^ e ≤ ((10 : ℝ) ^ k) ^ e := pow_le_pow_left₀ hX.le hX_le e
        _ = (10 : ℝ) ^ (k * e) := by rw [← pow_mul]
        _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by rw [mul_comm]; exact hek)
    exact not_lt_of_ge hle (lt_trans hn_gt hn_lt)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hB hcard3 hK_le
    exact hkill hK96_pos
      ((resLockBAlpha5_card3_all_p_closed_of_effective_abc K hABC hB).1 hcard3) hK_le (by decide)
  · intro hB hp32 hcard4 hK_le
    exact hkill hK96_pos
      ((resLockBAlpha5_mod3_eq2_card4_closed_of_effective_abc K hABC hB hp32).1 hcard4).2
      hK_le (by decide)
  · intro hB hcop105 hK_le
    have hndvd3 : ¬ (3 ∣ P.p - 1) := fun h3 ↦ by
      have hd : 3 ∣ Nat.gcd (P.p - 1) 105 := Nat.dvd_gcd h3 (by decide)
      rw [hcop105.gcd_eq_one] at hd; omega
    have hndvd5 : ¬ (5 ∣ P.p - 1) := fun h5 ↦ by
      have hd : 5 ∣ Nat.gcd (P.p - 1) 105 := Nat.dvd_gcd h5 (by decide)
      rw [hcop105.gcd_eq_one] at hd; omega
    have hndvd7 : ¬ (7 ∣ P.p - 1) := fun h7 ↦ by
      have hd : 7 ∣ Nat.gcd (P.p - 1) 105 := Nat.dvd_gcd h7 (by decide)
      rw [hcop105.gcd_eq_one] at hd; omega
    have hp32 : P.p % 3 = 2 := by
      have hp13 := hB.hp13
      have hne0 : P.p % 3 ≠ 0 := fun h0 ↦ by
        rcases P.hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1 | h3 <;> omega
      have hne1 : P.p % 3 ≠ 1 := fun h1 ↦ hndvd3 (Nat.dvd_of_mod_eq_zero (by omega))
      omega
    exact hkill hK96_pos
      (resLockBAlpha5_gcd105_eq1_closed_of_effective_abc K hABC hB hp32 hndvd5 hndvd7).2
      hK_le (by decide)
  · intro hm_lt hα17 hp32 hK_le
    exact hkill hK24_pos
      ((lock_b_p_mod_three_eq_two_complete_elimination_abc K hABC hodd hperf P hm_lt hp32).1 hα17)
      hK_le (by decide)
  · intro hm_lt hα13 hp32 hK_le
    exact hkill hK48_pos
      ((lock_b_p_mod_three_eq_two_complete_elimination_abc K hABC hodd hperf P hm_lt hp32).2.1 hα13).1
      hK_le (by decide)
  · intro hm_lt hα9 hp32 hK_le
    exact hkill hK96_pos
      ((lock_b_p_mod_three_eq_two_complete_elimination_abc K hABC hodd hperf P hm_lt hp32).2.2 hα9)
      hK_le (by decide)

/-! ### Block 7 (Front 5B Tier C — `F5B-1..4`, ALL ORACLE 1 FIXES APPLIED!) -/

private theorem euler_decomp_unique_v5i {n : ℕ} (P : OddPerfectParams n)
    {p α m : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p m) (hα4 : α % 4 = 1)
    (hn : n = p ^ α * m ^ 2) : p = P.p ∧ α = P.α ∧ m = P.m := by
  have hm_pos : 0 < P.m := m_pos_v5i P
  have hm'_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, zero_pow (by decide), mul_zero] at hn
      have hn_pos : 0 < n := by
        rw [P.hn_eq]; exact Nat.mul_pos (pow_pos P.hp_prime.pos _) (pow_pos hm_pos 2)
      omega
    · exact hpos
  have hp_ndvd_m : ¬ (p ∣ m) := hp.coprime_iff_not_dvd.mp hcop
  have hfac_p : n.factorization p = α := by
    rw [hn, Nat.factorization_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm'_pos.ne'),
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
  have hp_eq : p = P.p := by
    by_contra hne
    have hfac_even : n.factorization p = 2 * P.m.factorization p := by
      rw [congrArg (fun x ↦ x.factorization p) P.hn_eq,
        Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    omega
  subst hp_eq
  have hfac_P : n.factorization P.p = P.α := by
    rw [congrArg (fun x ↦ x.factorization P.p) P.hn_eq,
      Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
      mul_zero, add_zero]
  have hα_eq : α = P.α := by omega
  subst hα_eq
  have hm2_eq : m ^ 2 = P.m ^ 2 :=
    Nat.eq_of_mul_eq_mul_left (pow_pos P.hp_prime.pos P.α) (hn.symm.trans P.hn_eq)
  have hm_eq : m = P.m := by
    have h1 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hm2_eq.le
    have h2 := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) hm2_eq.ge
    omega
  exact ⟨rfl, rfl, hm_eq⟩

private theorem radical_sq_lt_of_p_lt_K_sq_v5i {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hlt : P.p < (P.m / radical P.m) ^ 2) : (radical n) ^ 2 < n := by
  have hm_pos : 0 < P.m := m_pos_v5i P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hcommon : 0 < P.p * (radical P.m) ^ 2 := Nat.mul_pos P.hp_prime.pos (pow_pos hrad_pos 2)
  calc (radical n) ^ 2 = P.p * (P.p * (radical P.m) ^ 2) := by rw [hrad_n]; ring
    _ < (P.m / radical P.m) ^ 2 * (P.p * (radical P.m) ^ 2) :=
        Nat.mul_lt_mul_of_pos_right hlt hcommon
    _ = P.p * ((P.m / radical P.m) * radical P.m) ^ 2 := by ring
    _ = P.p * P.m ^ 2 := by rw [hKm]
    _ = n := by conv_rhs => rw [P.hn_eq]; rw [hα1, pow_one]

/-- **`F5B-1` — Complete `3 ∤ N` Exact Tier C Closure**:
Under `ABCConjectureStmt + JointRadicalBoundStmt` (off fixed Block 4 hypersurfaces): every
sufficiently large OPN with `3 ∤ n` satisfies exact Tier C `(radical n) ^ 2 < n`!
(**ORACLE 1 FIX**: `n < 4 * q₀^(6*e₀ + 8)` at `g = 1` + `one_restrained_three_dvd` for `K' = 1`!) -/
theorem not_three_dvd_tier_C_of_abc_and_jrb
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ (3 ∣ n) → N₀ < n →
        ∀ (p α m : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
          n = p ^ α * m ^ 2 →
          (radical n) ^ 2 < n ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  obtain ⟨K, hK_pos, hK_abc⟩ := hABC (1 / 50) (by norm_num)
  obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, hJ_all⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ (1 / 70) (by norm_num)
  set K₁ : ℝ := max K 1
  set A₁ : ℝ := max A 1
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max ((1024 : ℝ) * K₁ ^ 7400) ((4 : ℝ) ^ 70 * A₁ ^ 4760))
  refine ⟨Rmax, Poly, N₀, hPoly_ne, fun n hodd hperf h3 hN0_lt p α m hp hcop hp4 hα4 hn_eq ↦ ?_⟩
  rcases hJ_all n hodd hperf p α m hp hcop hp4 hα4 hn_eq with ⟨hJ_r, _⟩ | hpoly
  · left
    by_contra hnot
    have hfail : n ≤ (radical n) ^ 2 := Nat.le_of_not_lt hnot
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨rfl, rfl, rfl⟩ := euler_decomp_unique_v5i P hp hcop hα4 hn_eq
    have hα1 : P.α = 1 :=
      (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop P.hα4
        P.hn_eq hfail).1
    obtain ⟨q₀, hq₀, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    obtain ⟨hq₀_ge5, he₀_pos, ha_cases, hq₀_dvd_d, hn_lt_nat,
      A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sq_lt⟩ :=
      not_three_dvd_tier_C_master_triple_v5i hodd hperf h3 P hα1 hq₀ hp_dvd hfail
    set e₀ : ℕ := P.m.factorization q₀
    set a : ℕ := (P.s * P.v ^ 2).factorization q₀
    set ind : ℕ := if q₀ % 3 = 1 then 1 else 0
    have hind_le1 : ind ≤ 1 := by dsimp only [ind]; split_ifs <;> omega
    have ha_le1 : a ≤ 1 := by rcases ha_cases with h0 | h1 <;> omega
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_ge1_r : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_pr.one_le
    have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hn_lt_6e8 : (n : ℝ) < 4 * (q₀ : ℝ) ^ (6 * e₀ + 8) := by
      have h1 : n < 4 * q₀ ^ (6 * e₀ + 8) := lt_of_lt_of_le hn_lt_nat
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right hq₀_pr.pos (by nlinarith)))
      have hcast : (n : ℝ) < ((4 * q₀ ^ (6 * e₀ + 8) : ℕ) : ℝ) := by exact_mod_cast h1
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hN0_r : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast hN0_lt
    by_cases he11 : 11 ≤ e₀
    · have habc := hK_abc A' B' C' hA'_pos hB'_pos hsum' hcop'
      have hC'_r : (q₀ : ℝ) ^ (2 * e₀ + 1 - a) < (C' : ℝ) := by exact_mod_cast hC'_gt
      have hlt_C' := lt_trans hC'_r habc
      have hpow100 := pow_lt_pow_left₀ hlt_C' (by positivity) (by decide : 100 ≠ 0)
      have hR_pos : (0 : ℝ) < (radical (A' * B' * C') : ℝ) := by
        have hpos : 0 < A' * B' * C' := Nat.mul_pos (Nat.mul_pos hA'_pos hB'_pos) (by omega)
        exact Nat.cast_pos.mpr (radical_dvd_self hpos.ne').2
      have hR_rpow100 : ((radical (A' * B' * C') : ℝ) ^ (1 + 1 / 50 : ℝ)) ^ (100 : ℕ) =
          ((radical (A' * B' * C') : ℝ) ^ 2) ^ 51 := by
        rw [← Real.rpow_natCast ((radical (A' * B' * C') : ℝ) ^ _) 100,
          ← Real.rpow_mul hR_pos.le]
        have h102 : (1 + 1 / 50 : ℝ) * ((100 : ℕ) : ℝ) = ((102 : ℕ) : ℝ) := by norm_num
        rw [h102, Real.rpow_natCast, ← pow_mul]
      rw [← pow_mul, mul_pow, hR_rpow100] at hpow100
      have hrad_3e12 : (q₀ : ℝ) ^ (3 * a) * (radical (A' * B' * C') : ℝ) ^ 2 <
          (q₀ : ℝ) ^ (3 * e₀ + 12) := by
        have h1 : q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 < q₀ ^ (3 * e₀ + 12) :=
          lt_of_lt_of_le hrad_sq_lt (Nat.pow_le_pow_right hq₀_pr.pos (by nlinarith))
        have hcast : ((q₀ ^ (3 * a) * (radical (A' * B' * C')) ^ 2 : ℕ) : ℝ) <
            ((q₀ ^ (3 * e₀ + 12) : ℕ) : ℝ) := by exact_mod_cast h1
        simpa only [Nat.cast_mul, Nat.cast_pow] using hcast
      have hrad51 := pow_lt_pow_left₀ hrad_3e12 (by positivity) (by decide : 51 ≠ 0)
      have hmul_q : (q₀ : ℝ) ^ (153 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 100) <
          K ^ 100 * (q₀ : ℝ) ^ (153 * e₀ + 612) := by
        calc (q₀ : ℝ) ^ (153 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 100)
            < (q₀ : ℝ) ^ (153 * a) * (K ^ 100 * ((radical (A' * B' * C') : ℝ) ^ 2) ^ 51) :=
              mul_lt_mul_of_pos_left hpow100 (by positivity)
          _ = K ^ 100 * ((q₀ : ℝ) ^ (3 * a) * (radical (A' * B' * C') : ℝ) ^ 2) ^ 51 := by
              rw [mul_pow, ← pow_mul]; ring
          _ < K ^ 100 * ((q₀ : ℝ) ^ (3 * e₀ + 12)) ^ 51 :=
              mul_lt_mul_of_pos_left hrad51 (by positivity)
          _ = K ^ 100 * (q₀ : ℝ) ^ (153 * e₀ + 612) := by
              rw [← pow_mul]; congr 2; ring
      have hLHS_ge : (q₀ : ℝ) ^ (47 * e₀ - 512) * (q₀ : ℝ) ^ (153 * e₀ + 612) ≤
          (q₀ : ℝ) ^ (153 * a) * (q₀ : ℝ) ^ ((2 * e₀ + 1 - a) * 100) := by
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hq₀_ge1_r (by omega)
      have hq_K : (q₀ : ℝ) ^ (47 * e₀ - 512) < K₁ ^ 100 := by
        have h1 := lt_of_mul_lt_mul_right (lt_of_le_of_lt hLHS_ge hmul_q) (by positivity)
        exact lt_of_lt_of_le h1 (pow_le_pow_left₀ hK_pos.le (le_max_left K 1) 100)
      have hn5_lt : (n : ℝ) ^ 5 < (1024 : ℝ) * K₁ ^ 7400 := by
        calc (n : ℝ) ^ 5 < (4 * (q₀ : ℝ) ^ (6 * e₀ + 8)) ^ 5 :=
              pow_lt_pow_left₀ hn_lt_6e8 hn_pos_r.le (by decide)
          _ = (1024 : ℝ) * (q₀ : ℝ) ^ (5 * (6 * e₀ + 8)) := by
              rw [mul_pow, ← pow_mul, mul_comm _ 5]; norm_num
          _ ≤ (1024 : ℝ) * (q₀ : ℝ) ^ (74 * (47 * e₀ - 512)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₀_ge1_r (by omega)) (by norm_num)
          _ = (1024 : ℝ) * ((q₀ : ℝ) ^ (47 * e₀ - 512)) ^ 74 := by rw [← pow_mul, mul_comm 74]
          _ < (1024 : ℝ) * (K₁ ^ 100) ^ 74 :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hq_K (by positivity) (by decide)) (by norm_num)
          _ = (1024 : ℝ) * K₁ ^ 7400 := by rw [← pow_mul]
      have hn_le_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := le_self_pow₀ hn_ge1_r (by decide)
      have hmax_le : (1024 : ℝ) * K₁ ^ 7400 < (N₀ : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) hN₀
      linarith
    · have he10 : e₀ ≤ 10 := by omega
      have hd_eq : σ 1 (P.m ^ 2) / P.p ^ P.α = P.index := by
        have h := P.hsigma_m
        change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
        rw [h, mul_assoc]
        exact Nat.mul_div_cancel_left P.index (pow_pos P.hp_prime.pos P.α)
      have hq₀_sub : (q₀ : ℝ) ≤ A₁ * (n : ℝ) ^ (1 / 70 : ℝ) := by
        have h1 := hJ_r q₀ hq₀_pr (hd_eq.symm ▸ hq₀_dvd_d)
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity))
      have hn_lt_68 : (n : ℝ) < 4 * (q₀ : ℝ) ^ 68 :=
        lt_of_lt_of_le hn_lt_6e8
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq₀_ge1_r (by omega)) (by norm_num))
      have hn70 : (n : ℝ) ^ 70 < (4 : ℝ) ^ 70 * A₁ ^ 4760 * (n : ℝ) ^ 68 := by
        have hq68 : (q₀ : ℝ) ^ 68 ≤ (A₁ * (n : ℝ) ^ (1 / 70 : ℝ)) ^ 68 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_sub 68
        have hlt1 : (n : ℝ) < 4 * (A₁ * (n : ℝ) ^ (1 / 70 : ℝ)) ^ 68 :=
          lt_of_lt_of_le hn_lt_68 (mul_le_mul_of_nonneg_left hq68 (by norm_num))
        have hpow70 := pow_lt_pow_left₀ hlt1 hn_pos_r.le (by decide : 70 ≠ 0)
        have hnr : (((n : ℝ) ^ (1 / 70 : ℝ)) ^ 68) ^ 70 = (n : ℝ) ^ 68 := by
          rw [← pow_mul, mul_comm 68 70, pow_mul,
            ← Real.rpow_natCast ((n : ℝ) ^ (1 / 70 : ℝ)) 70, ← Real.rpow_mul hn_pos_r.le]
          have h1 : (1 / 70 : ℝ) * ((70 : ℕ) : ℝ) = 1 := by norm_num
          rw [h1, Real.rpow_one]
        have hR : (4 * (A₁ * (n : ℝ) ^ (1 / 70 : ℝ)) ^ 68) ^ 70 =
            (4 : ℝ) ^ 70 * A₁ ^ 4760 * (n : ℝ) ^ 68 := by
          rw [mul_pow, mul_pow, mul_pow, ← pow_mul, hnr, mul_assoc]
        rwa [hR] at hpow70
      have hsplit : (n : ℝ) ^ 70 = (n : ℝ) ^ 2 * (n : ℝ) ^ 68 := by rw [← pow_add]
      rw [hsplit] at hn70
      have hn2 : (n : ℝ) ^ 2 < (4 : ℝ) ^ 70 * A₁ ^ 4760 :=
        lt_of_mul_lt_mul_right hn70 (by positivity)
      have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hn_ge1_r (by decide)
      have hmax_le : (4 : ℝ) ^ 70 * A₁ ^ 4760 < (N₀ : ℝ) :=
        lt_of_le_of_lt (le_max_right _ _) hN₀
      linarith
  · exact Or.inr hpoly

/-- **`F5B-2` — Large-`p₁` Tier C under Super-Norton & Explicit GRH (ZERO `abc`, ZERO `JRB`!)**:
1. Under `SuperNortonHighExpCountStmt`, for every `M > 0`, large `p₁` + `p ≤ exp(2 * M * p₁^2)` ⇒ `rad^2 < n`;
2. Under `ExplicitGRHThetaAPStmt c + ExplicitGRHSuperNortonBridgeStmt P_grh`, explicit lower bound on `p`
   whenever `n ≤ rad(n)^2`. -/
theorem large_minFac_tier_C_of_super_norton_and_grh :
    (SuperNortonHighExpCountStmt → ∀ M : ℝ, 0 < M →
      ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
        P₀ ≤ n.minFac → (P.p : ℝ) ≤ Real.exp (2 * M * (n.minFac : ℝ) ^ 2) →
        (radical n) ^ 2 < n) ∧
    (∀ {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ}, ExplicitGRHSuperNortonBridgeStmt P_grh →
      ∀ {c : ℝ}, 0 < c → ExplicitGRHThetaAPStmt c →
        ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
          max 18 (P_grh c 1 (3 / 2 : ℝ) (3 / 2 : ℝ)) ≤ n.minFac →
          (P.p : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) * Real.log (n.minFac : ℝ)) →
          (radical n) ^ 2 < n) := by
  constructor
  · intro hSN M hM
    set C : ℝ := (38 / 13 : ℝ) * M + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨P₁, hP₁⟩ := opn_squarefull_excess_dichotomy hSN hM hC_pos
    refine ⟨max P₁ 100, fun n P hodd hperf hmin hp_le ↦ ?_⟩
    by_cases hα1 : P.α = 1
    · have hp1_100 : 100 ≤ n.minFac := le_trans (le_max_right _ _) hmin
      have hp1_r : (100 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hp1_100
      have hp1_pos : (0 : ℝ) < (n.minFac : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by linarith)
      have hlog_lt : Real.log (n.minFac : ℝ) < (n.minFac : ℝ) := by
        have h := Real.log_le_sub_one_of_pos hp1_pos
        linarith
      rcases hP₁ n P hodd hperf (le_trans (le_max_left _ _) hmin) with hK_big | hω_big
      · have hm_pos : 0 < P.m := m_pos_v5i P
        obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
        set K : ℕ := P.m / radical P.m
        have hK_pos : 0 < K := by
          have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
          rcases Nat.eq_zero_or_pos K with h0 | hp
          · rw [h0, zero_mul] at hKm; omega
          · exact hp
        have hK_r : Real.exp (M * (n.minFac : ℝ) ^ 2) < (K : ℝ) := by
          have h := Real.exp_lt_exp.mpr hK_big
          rwa [Real.exp_log (Nat.cast_pos.mpr hK_pos)] at h
        have hK2_r : Real.exp (2 * M * (n.minFac : ℝ) ^ 2) < (K : ℝ) ^ 2 := by
          have hsq := pow_lt_pow_left₀ hK_r (Real.exp_pos _).le (by decide : 2 ≠ 0)
          rw [← Real.exp_natCast_mul] at hsq
          have heq : ((2 : ℕ) : ℝ) * (M * (n.minFac : ℝ) ^ 2) = 2 * M * (n.minFac : ℝ) ^ 2 := by
            push_cast; ring
          rwa [heq] at hsq
        have hp_lt_K2 : P.p < K ^ 2 := by
          have hr : (P.p : ℝ) < ((K ^ 2 : ℕ) : ℝ) := by
            simpa only [Nat.cast_pow] using lt_of_le_of_lt hp_le hK2_r
          exact_mod_cast hr
        exact radical_sq_lt_of_p_lt_K_sq_v5i P hα1 hp_lt_K2
      · have hω_gt_100 : (100 : ℝ) < (omega n : ℝ) := by
          have hC1 : (1 : ℝ) < C := by dsimp only [C]; linarith
          have hdiv : (100 : ℝ) < (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) := by
            rw [lt_div_iff₀ hlog_pos]
            nlinarith
          have hCdiv : (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) <
              C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) := by
            rw [div_lt_div_iff_of_pos_right hlog_pos]
            have hsq_pos : (0 : ℝ) < (n.minFac : ℝ) ^ 2 := sq_pos_of_pos hp1_pos
            nlinarith
          unfold omega
          linarith
        have hω77 : 77 < 13 * omega n := by
          have h100 : 100 < omega n := by exact_mod_cast hω_gt_100
          omega
        have hmul_log : 13 * C * (n.minFac : ℝ) ^ 2 < 13 * (omega n : ℝ) * Real.log (n.minFac : ℝ) := by
          have h1 : C * (n.minFac : ℝ) ^ 2 < (omega n : ℝ) * Real.log (n.minFac : ℝ) := by
            unfold omega
            exact (div_lt_iff₀ hlog_pos).mp hω_big
          linarith
        have h38 : 38 * M * (n.minFac : ℝ) ^ 2 <
            ((13 * omega n - 77 : ℕ) : ℝ) * Real.log (n.minFac : ℝ) := by
          have hcast : ((13 * omega n - 77 : ℕ) : ℝ) = 13 * (omega n : ℝ) - 77 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]
          have h13C : 13 * C * (n.minFac : ℝ) ^ 2 =
              38 * M * (n.minFac : ℝ) ^ 2 + 13 * (n.minFac : ℝ) ^ 2 := by
            dsimp only [C]; ring
          nlinarith
        have hp19_r : ((P.p ^ 19 : ℕ) : ℝ) < ((n.minFac ^ (13 * omega n - 77) : ℕ) : ℝ) := by
          have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
          have hlogp : Real.log (P.p : ℝ) ≤ 2 * M * (n.minFac : ℝ) ^ 2 := by
            have h := Real.log_le_log hp_pos_r hp_le
            rwa [Real.log_exp] at h
          have hlog_lt_p : Real.log ((P.p ^ 19 : ℕ) : ℝ) <
              Real.log ((n.minFac ^ (13 * omega n - 77) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow]
            push_cast at h38 ⊢
            linarith
          exact (Real.log_lt_log_iff (Nat.cast_pos.mpr (pow_pos P.hp_prime.pos 19))
            (Nat.cast_pos.mpr (pow_pos (by omega) _))).mp hlog_lt_p
        have hp19 : P.p ^ 19 < n.minFac ^ (13 * omega n - 77) := by exact_mod_cast hp19_r
        exact odd_perfect_radical_sq_lt_self_of_high_omega n hodd hperf P.p P.α P.m
          P.hp_prime P.hcop P.hα4 P.hn_eq hω77 hp19
    · by_contra hnot
      exact hα1 (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop
        P.hα4 P.hn_eq (Nat.le_of_not_lt hnot)).1
  · intro P_grh hBridge c hc hθ n P hodd hperf hmin hp_le
    by_cases hα1 : P.α = 1
    · have hp1_18 : 18 ≤ n.minFac := le_trans (le_max_left _ _) hmin
      have hp1_r : (18 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hp1_18
      have hp1_pos : (0 : ℝ) < (n.minFac : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by linarith)
      have hp1_32_gt : (22 : ℝ) < (n.minFac : ℝ) ^ (3 / 2 : ℝ) := by
        have hsq : ((22 : ℝ) ^ 2) < ((n.minFac : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast ((n.minFac : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hp1_pos.le]
          have h3 : (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
          rw [h3, Real.rpow_natCast]
          have h18_3 : (22 : ℝ) ^ 2 < (18 : ℝ) ^ 3 := by norm_num
          exact lt_of_lt_of_le h18_3 (pow_le_pow_left₀ (by norm_num) hp1_r 3)
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hdich := explicit_grh_omega_gt_rpow hBridge hc hθ 1 (le_refl 1)
        (by norm_num : (3 / 2 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)
        n hodd hperf (le_trans (le_max_right _ _) hmin)
      rcases hdich with hω_big | hH_big
      · have hω77 : 77 < 13 * omega n := by
          have h22 : (22 : ℝ) < (omega n : ℝ) := by unfold omega; linarith
          have h22n : 22 < omega n := by exact_mod_cast h22
          omega
        have hlog_lt_p : Real.log ((P.p ^ 19 : ℕ) : ℝ) <
            Real.log ((n.minFac ^ (13 * omega n - 77) : ℕ) : ℝ) := by
          have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
          have hlogp : Real.log (P.p : ℝ) ≤
              (1 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) * Real.log (n.minFac : ℝ) := by
            have h := Real.log_le_log hp_pos_r hp_le
            rwa [Real.log_exp] at h
          have hcast : ((13 * omega n - 77 : ℕ) : ℝ) = 13 * (omega n : ℝ) - 77 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, hcast]
          have hω_r : (n.minFac : ℝ) ^ (3 / 2 : ℝ) < (omega n : ℝ) := by unfold omega; exact hω_big
          have hcoef : (19 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) < 13 * (omega n : ℝ) - 77 := by
            linarith
          have hmul := mul_lt_mul_of_pos_right hcoef hlog_pos
          push_cast
          linarith
        have hp19_r : ((P.p ^ 19 : ℕ) : ℝ) < ((n.minFac ^ (13 * omega n - 77) : ℕ) : ℝ) :=
          (Real.log_lt_log_iff (Nat.cast_pos.mpr (pow_pos P.hp_prime.pos 19))
            (Nat.cast_pos.mpr (pow_pos (by omega) _))).mp hlog_lt_p
        have hp19 : P.p ^ 19 < n.minFac ^ (13 * omega n - 77) := by exact_mod_cast hp19_r
        exact odd_perfect_radical_sq_lt_self_of_high_omega n hodd hperf P.p P.α P.m
          P.hp_prime P.hcop P.hα4 P.hn_eq hω77 hp19
      · set H : Finset ℕ := n.primeFactors.filter (fun q ↦ 2 * 1 < n.factorization q)
        have hm_pos : 0 < P.m := m_pos_v5i P
        obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
        set K : ℕ := P.m / radical P.m
        have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
        have hK_pos : 0 < K := by
          rcases Nat.eq_zero_or_pos K with h0 | hp
          · rw [h0, zero_mul] at hKm; omega
          · exact hp
        have hH_sub : H ⊆ P.m.primeFactors := by
          intro q hq
          have hq_n : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
          have hq_gt2 : 2 < n.factorization q := by
            have := (Finset.mem_filter.mp hq).2; omega
          have hq_ne_p : q ≠ P.p := by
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
            rw [heq, hfp] at hq_gt2; omega
          rw [(omega_and_radical_eq_of_params n P).1] at hq_n
          exact (Finset.mem_insert.mp hq_n).resolve_left hq_ne_p
        have hprod_dvd_K : (∏ q ∈ H, q) ∣ K := by
          have hprod_pos : 0 < ∏ q ∈ H, q :=
            Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (hH_sub hq)).pos
          refine (Nat.factorization_le_iff_dvd hprod_pos.ne' hK_pos.ne').mp fun r ↦ ?_
          rw [Nat.factorization_prod_apply fun q hq ↦ (Nat.prime_of_mem_primeFactors (hH_sub hq)).ne_zero]
          have hsum : ∑ q ∈ H, q.factorization r = ∑ q ∈ H, if r = q then 1 else 0 :=
            Finset.sum_congr rfl fun q hq ↦ by
              rw [(Nat.prime_of_mem_primeFactors (hH_sub hq)).factorization, Finsupp.single_apply]
          rw [hsum, Finset.sum_ite_eq]
          split_ifs with hrH
          · have hr_m : r ∈ P.m.primeFactors := hH_sub hrH
            have hr_gt2 : 2 < n.factorization r := by
              have := (Finset.mem_filter.mp hrH).2; omega
            have hr_ne_p : r ≠ P.p := fun heq ↦
              (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hr_m)
            have hn1 : n = P.p ^ 1 * P.m ^ 2 := by
              have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h; rwa [hα1] at h
            have hfr : n.factorization r = 2 * P.m.factorization r := by
              rw [congrArg (fun x ↦ x.factorization r) hn1,
                Nat.factorization_mul (pow_ne_zero 1 P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
                add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hr_ne_p, zero_add,
                Nat.factorization_pow, smul_apply, smul_eq_mul]
            have hrad_fr : (radical P.m).factorization r = 1 := by
              unfold radical
              rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
              have hs : ∑ s ∈ P.m.primeFactors, s.factorization r =
                  ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
                Finset.sum_congr rfl fun s hs ↦ by
                  rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
              rw [hs, Finset.sum_ite_eq]; simp only [hr_m, ↓reduceIte]
            have hmul : (K * radical P.m).factorization r =
                K.factorization r + (radical P.m).factorization r := by
              rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
            rw [hKm, hrad_fr] at hmul; omega
          · exact Nat.zero_le _
        have hmf_pow_le_K : n.minFac ^ H.card ≤ K := by
          calc n.minFac ^ H.card = ∏ _q ∈ H, n.minFac := (Finset.prod_const _).symm
            _ ≤ ∏ q ∈ H, q := Finset.prod_le_prod fun q hq ↦
                Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors (hH_sub hq)).two_le
                  (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
            _ ≤ K := Nat.le_of_dvd hK_pos hprod_dvd_K
        have hp_lt_K2 : P.p < K ^ 2 := by
          have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
          have hlogp : Real.log (P.p : ℝ) ≤
              (1 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) * Real.log (n.minFac : ℝ) := by
            have h := Real.log_le_log hp_pos_r hp_le
            rwa [Real.log_exp] at h
          have hlogK : (H.card : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (K : ℝ) := by
            have hcast : ((n.minFac ^ H.card : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmf_pow_le_K
            have h := Real.log_le_log (by positivity) hcast
            rwa [Nat.cast_pow, Real.log_pow] at h
          have hlog_lt : Real.log (P.p : ℝ) < Real.log ((K ^ 2 : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Real.log_pow]
            have hH_r : (n.minFac : ℝ) ^ (3 / 2 : ℝ) < (H.card : ℝ) := hH_big
            have h1 : (1 / 2 : ℝ) * (n.minFac : ℝ) ^ (3 / 2 : ℝ) < 2 * (H.card : ℝ) := by
              have : (0 : ℝ) < (n.minFac : ℝ) ^ (3 / 2 : ℝ) := by positivity
              linarith
            have h2 := mul_lt_mul_of_pos_right h1 hlog_pos
            push_cast
            linarith
          have hr : (P.p : ℝ) < ((K ^ 2 : ℕ) : ℝ) :=
            (Real.log_lt_log_iff hp_pos_r (by positivity)).mp hlog_lt
          exact_mod_cast hr
        exact radical_sq_lt_of_p_lt_K_sq_v5i P hα1 hp_lt_K2
    · by_contra hnot
      exact hα1 (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop
        P.hα4 P.hn_eq (Nat.le_of_not_lt hnot)).1

private theorem bounded_omega_exp_le_v5i (W : ℕ) :
    24 * (W - 2) * (7 * (W - 1)) ≤ 3 * (60 * W ^ 2) := by
  have h1 : W - 2 ≤ W := Nat.sub_le W 2
  have h2 : W - 1 ≤ W := Nat.sub_le W 1
  calc 24 * (W - 2) * (7 * (W - 1)) = 168 * ((W - 2) * (W - 1)) := by ring
    _ ≤ 168 * (W * W) := Nat.mul_le_mul_left 168 (Nat.mul_le_mul h1 h2)
    _ ≤ 180 * (W * W) := Nat.mul_le_mul_right _ (by decide)
    _ = 3 * (60 * W ^ 2) := by ring

/-- **`F5B-3` — Complete Bounded-`ω` Exact Tier C under `ABC + JRB`** (ZERO `e₀` or `3 ∤ n` restriction!):
For every fixed `W ≥ 5`, every sufficiently large OPN with `omega n ≤ W` (off fixed Block 4
hypersurfaces at `δ = 1 / (60 * W^2)`) satisfies `(radical n) ^ 2 < n`! -/
theorem bounded_omega_tier_C_of_abc_and_jrb
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt) (W : ℕ) (hW : 5 ≤ W) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → omega n ≤ W → N₀ < n →
        ∀ (p α m : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
          n = p ^ α * m ^ 2 →
          (radical n) ^ 2 < n ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  have hW_pos_r : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  set δ : ℝ := 1 / (60 * (W : ℝ) ^ 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨K_abc, hK_abc_pos, hK_abc⟩ := hABC (1 / 6) (by norm_num)
  obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, hJ_all⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ δ hδ_pos
  set K₁ : ℝ := max K_abc 1
  set A₁ : ℝ := max A 1
  set B₁ : ℝ := (10 * A₁ ^ (24 * (W - 2))) ^ 2
  set B₂ : ℝ := (10 : ℝ) ^ 4 * (K₁ ^ 6 * A₁ ^ (7 * (W - 1))) ^ (24 * (W - 2))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (10 : ℝ) (max B₁ B₂))
  refine ⟨Rmax, Poly, N₀, hPoly_ne, fun n hodd hperf hωW hN0_lt p α m hp hcop hp4 hα4 hn_eq ↦ ?_⟩
  rcases hJ_all n hodd hperf p α m hp hcop hp4 hα4 hn_eq with ⟨hJ_r, _⟩ | hpoly
  · left
    by_contra hnot
    have hfail : n ≤ (radical n) ^ 2 := Nat.le_of_not_lt hnot
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨rfl, rfl, rfl⟩ := euler_decomp_unique_v5i P hp hcop hα4 hn_eq
    have hα1 : P.α = 1 :=
      (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop P.hα4
        P.hn_eq hfail).1
    obtain ⟨q₀, hq₀, hp_dvd, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
    have hm_pos : 0 < P.m := m_pos_v5i P
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    set m₀ : ℕ := nonGeneratorPart P q₀
    obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _, _, _, _, _, _, _, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hind_spec := alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hq₀_dvd_d : q₀ ∣ P.index := hind_spec.2.2.1
    have hn_lt_10m₀ : n < 10 * m₀ ^ 12 := hind_spec.2.2.2.2.2.2.2.1
    have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
    set K : ℕ := P.m / radical P.m
    set K' : ℕ := nonGeneratorExcess P q₀
    have hK_eq : K = q₀ ^ (P.m.factorization q₀ - 1) * K' := htier.2.1
    have hK'_lt_q₀ : K' < q₀ := (htier.2.2.2.1 hnot).1
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hpos
      · rw [h0, zero_mul] at hKm; omega
      · exact hpos
    have hK'_pos : 0 < K' := by
      rcases Nat.eq_zero_or_pos K' with h0 | hpos
      · rw [h0, mul_zero] at hK_eq; omega
      · exact hpos
    have hpf_m_card : P.m.primeFactors.card ≤ W - 1 := by
      have hω_eq := (omega_and_radical_eq_of_params n P).2.2.1
      unfold omega at hωW hω_eq
      omega
    have hpf_m₀_sub : m₀.primeFactors ⊆ P.m.primeFactors.erase q₀ := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_m₀ : q ∣ m₀ := Nat.dvd_of_mem_primeFactors hq
      have hq_ne_q₀ : q ≠ q₀ := fun heq ↦ by
        have hq₀_m₀ : q₀ ∣ m₀ := heq ▸ hq_m₀
        exact hq₀_pr.not_dvd_one (hcop_q₀_m₀.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hq₀_m₀)
      have hq_m : q ∣ P.m := hm₀_mul ▸ dvd_mul_of_dvd_left hq_m₀ _
      exact Finset.mem_erase.mpr ⟨hq_ne_q₀, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq_pr, hq_m⟩⟩
    have hpf_m₀_card : m₀.primeFactors.card ≤ W - 2 := by
      have h1 := Finset.card_le_card hpf_m₀_sub
      rw [Finset.card_erase_of_mem hq₀] at h1
      omega
    set R : ℕ := P.m.primeFactors.max' ⟨q₀, hq₀⟩
    have hR_mem : R ∈ P.m.primeFactors := Finset.max'_mem _ _
    have hR_pr : R.Prime := Nat.prime_of_mem_primeFactors hR_mem
    have hle_R : ∀ q ∈ P.m.primeFactors, q ≤ R := fun q hq ↦ Finset.le_max' _ q hq
    have hq₀_le_R : q₀ ≤ R := hle_R q₀ hq₀
    have hK'_fac : ∀ q ∈ P.m.primeFactors, q ≠ q₀ → K'.factorization q = P.m.factorization q - 1 := by
      intro q hq hq_ne
      have hrad_f : (radical P.m).factorization q = 1 := by
        unfold radical
        rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
        have hs : ∑ s ∈ P.m.primeFactors, s.factorization q =
            ∑ s ∈ P.m.primeFactors, if q = s then 1 else 0 :=
          Finset.sum_congr rfl fun s hs ↦ by
            rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
        rw [hs, Finset.sum_ite_eq]; simp only [hq, ↓reduceIte]
      have hK_f : K.factorization q = P.m.factorization q - 1 := by
        have hmul : (K * radical P.m).factorization q = K.factorization q + (radical P.m).factorization q := by
          rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
        rw [hKm, hrad_f] at hmul; omega
      have hK_split : K.factorization q = (q₀ ^ (P.m.factorization q₀ - 1)).factorization q + K'.factorization q := by
        rw [hK_eq, Nat.factorization_mul (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne', add_apply]
      rw [hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hq_ne, zero_add] at hK_split
      omega
    have hm₀_fac_eq : ∀ q ∈ m₀.primeFactors, m₀.factorization q = P.m.factorization q := by
      intro q hq
      have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp (hpf_m₀_sub hq)).1
      rw [← hm₀_mul, Nat.factorization_mul hm₀_pos.ne' (pow_ne_zero _ hq₀_pr.ne_zero),
        add_apply, hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hq_ne, add_zero]
    have hm₀_le_R : m₀ ≤ R ^ (2 * (W - 2)) := by
      have hfac_prod : m₀ = ∏ q ∈ m₀.primeFactors, q ^ m₀.factorization q := by
        have h := (Nat.prod_factorization_pow_eq_self hm₀_pos.ne').symm
        rwa [Finsupp.prod, Nat.support_factorization] at h
      have hterm_le : ∀ q ∈ m₀.primeFactors, q ^ m₀.factorization q ≤ R ^ 2 := by
        intro q hq
        have hq_er := hpf_m₀_sub hq
        have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq_er).1
        have hq_m : q ∈ P.m.primeFactors := Finset.mem_of_mem_erase hq_er
        have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_m
        rw [hm₀_fac_eq q hq]
        by_cases he1 : P.m.factorization q = 1
        · rw [he1, pow_one]
          calc q ≤ R := hle_R q hq_m
            _ ≤ R ^ 2 := by simpa only [pow_one] using Nat.pow_le_pow_right hR_pr.pos (by decide : 1 ≤ 2)
        · have h1 : 1 ≤ P.m.factorization q :=
            (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
          have hK'f := hK'_fac q hq_m hq_ne
          have hpow_dvd : q ^ (P.m.factorization q - 1) ∣ K' :=
            (hq_pr.pow_dvd_iff_le_factorization hK'_pos.ne').mpr (by omega)
          have hpow_le_R : q ^ (P.m.factorization q - 1) ≤ R :=
            le_trans (le_trans (Nat.le_of_dvd hK'_pos hpow_dvd) hK'_lt_q₀.le) hq₀_le_R
          calc q ^ P.m.factorization q ≤ q ^ (2 * (P.m.factorization q - 1)) :=
                Nat.pow_le_pow_right hq_pr.pos (by omega)
            _ = (q ^ (P.m.factorization q - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
            _ ≤ R ^ 2 := Nat.pow_le_pow_left hpow_le_R 2
      calc m₀ = ∏ q ∈ m₀.primeFactors, q ^ m₀.factorization q := hfac_prod
        _ ≤ ∏ _q ∈ m₀.primeFactors, R ^ 2 := Finset.prod_le_prod hterm_le
        _ = (R ^ 2) ^ m₀.primeFactors.card := Finset.prod_const _
        _ = R ^ (2 * m₀.primeFactors.card) := by rw [← pow_mul]
        _ ≤ R ^ (2 * (W - 2)) := Nat.pow_le_pow_right hR_pr.pos (by omega)
    have hn_lt_R : (n : ℝ) < 10 * (R : ℝ) ^ (24 * (W - 2)) := by
      have hnat : n < 10 * R ^ (24 * (W - 2)) := by
        calc n < 10 * m₀ ^ 12 := hn_lt_10m₀
          _ ≤ 10 * (R ^ (2 * (W - 2))) ^ 12 := Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hm₀_le_R 12)
          _ = 10 * R ^ (24 * (W - 2)) := by rw [← pow_mul]; congr 2; ring
      have hcast : (n : ℝ) < ((10 * R ^ (24 * (W - 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hd_eq : σ 1 (P.m ^ 2) / P.p ^ P.α = P.index := by
      have h := P.hsigma_m
      change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
      rw [h, mul_assoc]
      exact Nat.mul_div_cancel_left P.index (pow_pos P.hp_prime.pos P.α)
    have hN0_r : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast hN0_lt
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
    have hA₁_ge1 : (1 : ℝ) ≤ A₁ := le_max_right A 1
    have hK₁_ge1 : (1 : ℝ) ≤ K₁ := le_max_right K_abc 1
    by_cases hR_dvd_d : R ∣ P.index
    · have hR_sub : (R : ℝ) ≤ A₁ * (n : ℝ) ^ δ := by
        have h1 := hJ_r R hR_pr (hd_eq.symm ▸ hR_dvd_d)
        exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity))
      have hexp_half : ((24 * (W - 2) : ℕ) : ℝ) * δ ≤ (1 / 2 : ℝ) := by
        dsimp only [δ]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have hW_sub : ((W - 2 : ℕ) : ℝ) = (W : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hW_r : (5 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
        rw [Nat.cast_mul, Nat.cast_ofNat, hW_sub]
        nlinarith
      have hn_half : (n : ℝ) < 10 * A₁ ^ (24 * (W - 2)) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        calc (n : ℝ) < 10 * (R : ℝ) ^ (24 * (W - 2)) := hn_lt_R
          _ ≤ 10 * (A₁ * (n : ℝ) ^ δ) ^ (24 * (W - 2)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_sub _) (by norm_num)
          _ = 10 * A₁ ^ (24 * (W - 2)) * ((n : ℝ) ^ δ) ^ (24 * (W - 2)) := by rw [mul_pow]; ring
          _ = 10 * A₁ ^ (24 * (W - 2)) * (n : ℝ) ^ (((24 * (W - 2) : ℕ) : ℝ) * δ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ δ) _, ← Real.rpow_mul hn_pos_r.le, mul_comm δ]
          _ ≤ 10 * A₁ ^ (24 * (W - 2)) * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1_r hexp_half) (by positivity)
      have hn2 : (n : ℝ) ^ 2 < B₁ * (n : ℝ) := by
        have hsq := pow_lt_pow_left₀ hn_half hn_pos_r.le (by decide : 2 ≠ 0)
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos_r.le] at hsq
        have h1 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [h1, Real.rpow_one] at hsq
        exact hsq
      have hn_lt_B1 : (n : ℝ) < B₁ := by
        rw [sq] at hn2
        exact lt_of_mul_lt_mul_right hn2 hn_pos_r.le
      have hB1_lt : B₁ < (N₀ : ℝ) := lt_of_le_of_lt (le_trans (le_max_left B₁ B₂) (le_max_right _ _)) hN₀
      linarith
    · have hR_ne_q₀ : R ≠ q₀ := fun heq ↦ hR_dvd_d (heq ▸ hq₀_dvd_d)
      have hσR_dvd_d : σ 1 (R ^ (2 * P.m.factorization R)) ∣ P.index :=
        huniq.2.2.2.1 R hR_mem hR_ne_q₀
      set eR : ℕ := P.m.factorization R
      have heR_pos : 1 ≤ eR :=
        (hR_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hR_mem)
      have hσR_pos : 0 < σ 1 (R ^ (2 * eR)) := by
        rw [sigma_one_prime_pow hR_pr]
        exact Finset.sum_pos (fun i _ ↦ pow_pos hR_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      have hb_pos : 0 < (R - 1) * σ 1 (R ^ (2 * eR)) := Nat.mul_pos (by have := hR_pr.two_le; omega) hσR_pos
      have hsum_R : 1 + (R - 1) * σ 1 (R ^ (2 * eR)) = R ^ (2 * eR + 1) :=
        one_add_pred_mul_sigma_one_prime_pow hR_pr (2 * eR)
      have hrad_R_le : radical (1 * ((R - 1) * σ 1 (R ^ (2 * eR))) * R ^ (2 * eR + 1)) ≤
          R ^ 2 * radical P.index := by
        have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
        have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
        have hle1 : radical (1 * ((R - 1) * σ 1 (R ^ (2 * eR))) * R ^ (2 * eR + 1)) ≤
            R * (R - 1) * radical P.index := by
          have hT_pos : 0 < R * (R - 1) * radical P.index :=
            Nat.mul_pos (Nat.mul_pos hR_pr.pos (by have := hR_pr.two_le; omega)) hrad_d_pos
          refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrd := Nat.dvd_of_mem_primeFactors hr
          rw [one_mul] at hrd
          rcases hrp.dvd_mul.mp hrd with hrb | hrc
          · rcases hrp.dvd_mul.mp hrb with hrR1 | hrσ
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrR1 R) _
            · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
                ((Nat.mem_primeFactors_of_ne_zero hd_pos.ne').mpr ⟨hrp, dvd_trans hrσ hσR_dvd_d⟩)) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrc) (R - 1)) _
        calc radical (1 * ((R - 1) * σ 1 (R ^ (2 * eR))) * R ^ (2 * eR + 1))
            ≤ R * (R - 1) * radical P.index := hle1
          _ ≤ R * R * radical P.index := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left R (Nat.sub_le R 1))
          _ = R ^ 2 * radical P.index := by ring
      have habc_R := hK_abc 1 ((R - 1) * σ 1 (R ^ (2 * eR))) (R ^ (2 * eR + 1))
        zero_lt_one hb_pos hsum_R (Nat.coprime_one_left _)
      have hR4_lt : (R : ℝ) ^ 4 < K₁ ^ 6 * (radical P.index : ℝ) ^ 7 := by
        have hR3_le : (R : ℝ) ^ 3 ≤ ((R ^ (2 * eR + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow]; exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hR_pr.one_le) (by omega)
        have hrad_r : (radical (1 * ((R - 1) * σ 1 (R ^ (2 * eR))) * R ^ (2 * eR + 1)) : ℝ) ≤
            (R : ℝ) ^ 2 * (radical P.index : ℝ) := by exact_mod_cast hrad_R_le
        have hlt1 : (R : ℝ) ^ 3 < K₁ * ((R : ℝ) ^ 2 * (radical P.index : ℝ)) ^ (7 / 6 : ℝ) := by
          have h17 : (1 : ℝ) + 1 / 6 = 7 / 6 := by norm_num
          rw [h17] at habc_R
          calc (R : ℝ) ^ 3 ≤ ((R ^ (2 * eR + 1) : ℕ) : ℝ) := hR3_le
            _ < K_abc * (radical (1 * ((R - 1) * σ 1 (R ^ (2 * eR))) * R ^ (2 * eR + 1)) : ℝ) ^ (7 / 6 : ℝ) := habc_R
            _ ≤ K₁ * ((R : ℝ) ^ 2 * (radical P.index : ℝ)) ^ (7 / 6 : ℝ) :=
                mul_le_mul (le_max_left K_abc 1)
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num))
                  (by positivity) (by positivity)
        have hpow6 := pow_lt_pow_left₀ hlt1 (by positivity) (by decide : 6 ≠ 0)
        have hR18 : ((R : ℝ) ^ 3) ^ 6 = (R : ℝ) ^ 4 * (R : ℝ) ^ 14 := by rw [← pow_mul, ← pow_add]
        have hRHS6 : (K₁ * ((R : ℝ) ^ 2 * (radical P.index : ℝ)) ^ (7 / 6 : ℝ)) ^ 6 =
            (K₁ ^ 6 * (radical P.index : ℝ) ^ 7) * (R : ℝ) ^ 14 := by
          rw [mul_pow, ← Real.rpow_natCast (((R : ℝ) ^ 2 * (radical P.index : ℝ)) ^ (7 / 6 : ℝ)) 6,
            ← Real.rpow_mul (by positivity)]
          have h7 : (7 / 6 : ℝ) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
          rw [h7, Real.rpow_natCast, mul_pow, ← pow_mul]
          ring
        rw [hR18, hRHS6] at hpow6
        exact lt_of_mul_lt_mul_right hpow6 (by positivity)
      have hrad_d_le : (radical P.index : ℝ) ≤ (A₁ * (n : ℝ) ^ δ) ^ (W - 1) := by
        have hd_sub : P.index.primeFactors ⊆ P.m.primeFactors := by
          intro r hr
          have hrp := Nat.prime_of_mem_primeFactors hr
          have hrd := Nat.dvd_of_mem_primeFactors hr
          have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
            dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
          exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
            ⟨hrp, hrp.dvd_of_dvd_pow (dvd_trans hrd hd_dvd_m2)⟩
        have hd_card : P.index.primeFactors.card ≤ W - 1 :=
          le_trans (Finset.card_le_card hd_sub) hpf_m_card
        have hbase_ge1 : (1 : ℝ) ≤ A₁ * (n : ℝ) ^ δ :=
          one_le_mul_of_one_le_of_one_le hA₁_ge1 (Real.one_le_rpow hn_ge1_r hδ_pos.le)
        calc (radical P.index : ℝ) = ∏ r ∈ P.index.primeFactors, (r : ℝ) := by
              unfold radical; rw [Nat.cast_prod]
          _ ≤ ∏ _r ∈ P.index.primeFactors, (A₁ * (n : ℝ) ^ δ) :=
              Finset.prod_le_prod₀ (fun r _ ↦ Nat.cast_nonneg r) fun r hr ↦
                le_trans (hJ_r r (Nat.prime_of_mem_primeFactors hr) (hd_eq.symm ▸ Nat.dvd_of_mem_primeFactors hr))
                  (mul_le_mul_of_nonneg_right (le_max_left A 1) (by positivity))
          _ = (A₁ * (n : ℝ) ^ δ) ^ P.index.primeFactors.card := Finset.prod_const _
          _ ≤ (A₁ * (n : ℝ) ^ δ) ^ (W - 1) := pow_le_pow_right₀ hbase_ge1 hd_card
      have hR4_bound : (R : ℝ) ^ 4 < K₁ ^ 6 * A₁ ^ (7 * (W - 1)) * (n : ℝ) ^ (((7 * (W - 1) : ℕ) : ℝ) * δ) := by
        have h7 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_d_le 7
        rw [← pow_mul, mul_comm (W - 1) 7, mul_pow,
          ← Real.rpow_natCast ((n : ℝ) ^ δ) (7 * (W - 1)), ← Real.rpow_mul hn_pos_r.le, mul_comm δ] at h7
        exact lt_of_lt_of_le hR4_lt (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h7 (by positivity))
      have hexp_le3 : ((24 * (W - 2) * (7 * (W - 1)) : ℕ) : ℝ) * δ ≤ (3 : ℝ) := by
        dsimp only [δ]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have h1 : 24 * (W - 2) * (7 * (W - 1)) ≤ 3 * (60 * W ^ 2) := bounded_omega_exp_le_v5i W
        have hcast : ((24 * (W - 2) * (7 * (W - 1)) : ℕ) : ℝ) ≤ ((3 * (60 * W ^ 2) : ℕ) : ℝ) := by
          exact_mod_cast h1
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hcast
      have hn4_lt : (n : ℝ) ^ 4 < B₂ * (n : ℝ) ^ 3 := by
        have h4 := pow_lt_pow_left₀ hn_lt_R hn_pos_r.le (by decide : 4 ≠ 0)
        calc (n : ℝ) ^ 4 < (10 * (R : ℝ) ^ (24 * (W - 2))) ^ 4 := h4
          _ = (10 : ℝ) ^ 4 * ((R : ℝ) ^ 4) ^ (24 * (W - 2)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 4]
          _ < (10 : ℝ) ^ 4 *
                (K₁ ^ 6 * A₁ ^ (7 * (W - 1)) * (n : ℝ) ^ (((7 * (W - 1) : ℕ) : ℝ) * δ)) ^ (24 * (W - 2)) :=
              mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hR4_bound (by positivity) (by omega)) (by positivity)
          _ = B₂ * ((n : ℝ) ^ (((7 * (W - 1) : ℕ) : ℝ) * δ)) ^ (24 * (W - 2)) := by
              dsimp only [B₂]; rw [mul_pow]; ring
          _ = B₂ * (n : ℝ) ^ (((24 * (W - 2) * (7 * (W - 1)) : ℕ) : ℝ) * δ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _) _, ← Real.rpow_mul hn_pos_r.le]
              congr 2; push_cast; ring
          _ ≤ B₂ * (n : ℝ) ^ (3 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1_r hexp_le3) (by positivity)
          _ = B₂ * (n : ℝ) ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hsplit : (n : ℝ) ^ 4 = (n : ℝ) * (n : ℝ) ^ 3 := by rw [← pow_succ']
      rw [hsplit] at hn4_lt
      have hn_lt_B2 : (n : ℝ) < B₂ := lt_of_mul_lt_mul_right hn4_lt (by positivity)
      have hB2_lt : B₂ < (N₀ : ℝ) := lt_of_le_of_lt (le_trans (le_max_right B₁ B₂) (le_max_right _ _)) hN₀
      linarith
  · exact Or.inr hpoly

private theorem bigOmega_mul_v5i {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_pow_v5i {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prod_primes_v5i (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q) = S.card := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    unfold bigOmega
    simp only [Nat.primeFactorsList_one, List.length_nil]
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hs_ne : (∏ q ∈ s, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hs q hq).pos).ne'
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has,
      bigOmega_mul_v5i ha.ne_zero hs_ne,
      show bigOmega a = 1 by simpa only [pow_one] using bigOmega_prime_pow_v5i ha 1,
      ih hs, add_comm]

private theorem minFac_pow_bigOmega_le_of_dvd_v5i {n x : ℕ} (hx0 : x ≠ 0) (hxn : x ∣ n) :
    n.minFac ^ bigOmega x ≤ x := by
  unfold bigOmega
  have haux : ∀ L : List ℕ, (∀ q ∈ L, n.minFac ≤ q) → n.minFac ^ L.length ≤ L.prod := by
    intro L
    induction L with
    | nil => intro _; simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
    | cons q qs ih =>
      intro h
      simp only [List.length_cons, pow_succ', List.prod_cons]
      exact Nat.mul_le_mul (h q List.mem_cons_self)
        (ih fun r hr ↦ h r (List.mem_cons_of_mem q hr))
  calc n.minFac ^ x.primeFactorsList.length ≤ x.primeFactorsList.prod :=
        haux x.primeFactorsList fun r hr ↦
          Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hr).two_le
            (dvd_trans (Nat.dvd_of_mem_primeFactorsList hr) hxn)
    _ = x := Nat.prod_primeFactorsList hx0

private theorem h1_a0_elim_q0_v5i {e₀ : ℕ} (he₀5 : 5 ≤ e₀) {p q n K₁ δ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (hp3q : p ^ 3 * q ^ (2 * e₀ - 8) < 4 * K₁ ^ 2 * n ^ (1 + 12 * δ))
    (h2p : (2 / 3 : ℝ) * p < q ^ (2 * e₀)) :
    p ^ (4 * e₀ - 4) <
      ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) * n ^ ((e₀ : ℝ) * (1 + 12 * δ)) := by
  have hpow_e := pow_lt_pow_left₀ hp3q (by positivity) (by omega : e₀ ≠ 0)
  have hq_sub : ((2 / 3 : ℝ) * p) ^ (e₀ - 4) < (q ^ (2 * e₀ - 8)) ^ e₀ := by
    have heq_exp : (2 * e₀ - 8) * e₀ = (2 * e₀) * (e₀ - 4) := by
      zify [show 8 ≤ 2 * e₀ by omega, show 4 ≤ e₀ by omega]; ring
    rw [← pow_mul, heq_exp, pow_mul]
    exact pow_lt_pow_left₀ h2p (by positivity) (by omega)
  have hL_eq : (2 / 3 : ℝ) ^ (e₀ - 4) * p ^ (4 * e₀ - 4) =
      (p ^ 3) ^ e₀ * ((2 / 3 : ℝ) * p) ^ (e₀ - 4) := by
    rw [mul_pow, ← pow_mul, show 4 * e₀ - 4 = 3 * e₀ + (e₀ - 4) by omega, pow_add]
    ring
  have hR_eq : (4 * K₁ ^ 2 * n ^ (1 + 12 * δ)) ^ e₀ =
      (4 * K₁ ^ 2) ^ e₀ * n ^ ((e₀ : ℝ) * (1 + 12 * δ)) := by
    rw [mul_pow, ← Real.rpow_natCast (n ^ (1 + 12 * δ)) e₀,
      ← Real.rpow_mul hn.le, mul_comm (1 + 12 * δ)]
  have h1 : (2 / 3 : ℝ) ^ (e₀ - 4) * p ^ (4 * e₀ - 4) <
      (4 * K₁ ^ 2) ^ e₀ * n ^ ((e₀ : ℝ) * (1 + 12 * δ)) := by
    calc (2 / 3 : ℝ) ^ (e₀ - 4) * p ^ (4 * e₀ - 4)
        = (p ^ 3) ^ e₀ * ((2 / 3 : ℝ) * p) ^ (e₀ - 4) := hL_eq
      _ < (p ^ 3) ^ e₀ * (q ^ (2 * e₀ - 8)) ^ e₀ := mul_lt_mul_of_pos_left hq_sub (by positivity)
      _ = (p ^ 3 * q ^ (2 * e₀ - 8)) ^ e₀ := (mul_pow _ _ _).symm
      _ < (4 * K₁ ^ 2 * n ^ (1 + 12 * δ)) ^ e₀ := hpow_e
      _ = (4 * K₁ ^ 2) ^ e₀ * n ^ ((e₀ : ℝ) * (1 + 12 * δ)) := hR_eq
  have hinv : (3 / 2 : ℝ) ^ (e₀ - 4) * (2 / 3 : ℝ) ^ (e₀ - 4) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < (3 / 2 : ℝ) ^ (e₀ - 4))
  rw [← mul_assoc, hinv, one_mul, ← mul_assoc] at hmul
  exact hmul

private theorem h1_a0_final_contra_v5i {e₀ : ℕ} (he₀5 : 5 ≤ e₀) {p n K₁ η : ℝ}
    (hn : 0 < n)
    (hp4e_lt : p ^ (4 * e₀ - 4) <
      ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) *
        n ^ ((e₀ : ℝ) * (1 + 12 * ((4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ))))))
    (hp_ge : max 1 ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) *
        n ^ (1 / (4 - 4 / (e₀ : ℝ)) + η) ≤ p) :
    False := by
  have he₀_pos_r : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast (show 0 < e₀ by omega)
  have h4e4_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀5
    linarith
  set C : ℝ := max 1 ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀)
  have hC_ge1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hC_ge : (3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀ ≤ C ^ (4 * e₀ - 4) :=
    le_trans (le_max_right _ _) (le_self_pow₀ hC_ge1 (by omega))
  have hexp_eq : (1 / (4 - 4 / (e₀ : ℝ)) + η) * ((4 * e₀ - 4 : ℕ) : ℝ) =
      (e₀ : ℝ) * (1 + 12 * ((4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ)))) := by
    have h44 : ((4 * e₀ - 4 : ℕ) : ℝ) = 4 * (e₀ : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h4div : 4 - 4 / (e₀ : ℝ) = (4 * (e₀ : ℝ) - 4) / (e₀ : ℝ) := by
      field_simp [he₀_pos_r.ne']
    have he1_ne : (e₀ : ℝ) - 1 ≠ 0 := by linarith
    rw [h44, h4div]
    field_simp [he₀_pos_r.ne', h4e4_pos.ne', he1_ne]
  have hp4e_ge : ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) *
      n ^ ((e₀ : ℝ) * (1 + 12 * ((4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ))))) ≤
      p ^ (4 * e₀ - 4) := by
    have hpow := pow_le_pow_left₀ (by positivity) hp_ge (4 * e₀ - 4)
    calc ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) *
            n ^ ((e₀ : ℝ) * (1 + 12 * ((4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ)))))
        ≤ C ^ (4 * e₀ - 4) *
            n ^ ((e₀ : ℝ) * (1 + 12 * ((4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ))))) :=
          mul_le_mul_of_nonneg_right hC_ge (by positivity)
      _ = (C * n ^ (1 / (4 - 4 / (e₀ : ℝ)) + η)) ^ (4 * e₀ - 4) := by
          rw [mul_pow, ← Real.rpow_natCast (n ^ _) _, ← Real.rpow_mul hn.le, hexp_eq]
      _ ≤ p ^ (4 * e₀ - 4) := hpow
  exact not_le_of_gt hp4e_lt hp4e_ge

private theorem h1_tier_C_a1_doubled_parabolic_v5i
    (hOR : OchemRaoUpdatedLowerBoundStmt) (n q₀ : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he2 : 2 ≤ P.m.factorization q₀) (he28 : P.m.factorization q₀ ≤ 28)
    (ha1_dvd : q₀ ∣ P.s * P.v ^ 2) (hfail : n ≤ (radical n) ^ 2) :
    n.minFac ^ (2 * (29 - P.m.factorization q₀)) < q₀ ∧
    n.minFac ^ ((4 * P.m.factorization q₀ - 2) * (29 - P.m.factorization q₀)) < P.p := by
    have hnot : ¬ ((radical n) ^ 2 < n) := by omega
    have hm_pos : 0 < P.m := m_pos_v5i P
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5i hodd hq₀_dvd_n
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    set e₀ : ℕ := P.m.factorization q₀
    set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
    set K : ℕ := P.m / radical P.m
    set K' : ℕ := nonGeneratorExcess P q₀
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hK_pos : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h0 | hp
      · rw [h0, zero_mul] at hKm; omega
      · exact hp
    have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
    have hK_eq : K = q₀ ^ (e₀ - 1) * K' := htier.2.1
    have hcube : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := (htier.2.2.2.1 hnot).2
    have hK'_pos : 0 < K' := by
      rcases Nat.eq_zero_or_pos K' with h0 | hp
      · rw [h0, mul_zero] at hK_eq; omega
      · exact hp
    have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
    have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
      rw [sigma_one_prime_pow hq₀_pr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h0 | hp
      · rw [h0, mul_zero] at hpg; omega
      · exact hp
    have hσ_odd : Odd (σ 1 (q₀ ^ (2 * e₀))) := by
      have hσ_dvd_2n : σ 1 (q₀ ^ (2 * e₀)) ∣ P.p * P.index := by
        have hσm_eq : σ 1 (P.m ^ 2) = P.p * P.index := by
          have h := P.hsigma_m; rw [hα1, pow_one] at h
          dsimp only [OddPerfectParams.m, OddPerfectParams.index]; linarith
        rw [← hσm_eq, sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm_pos.ne'),
          Nat.primeFactors_pow P.m (by decide : 2 ≠ 0)]
        have hmem := Finset.dvd_prod_of_mem (fun r ↦ σ 1 (r ^ (P.m ^ 2).factorization r)) hq₀
        have hfac_eq : (P.m ^ 2).factorization q₀ = 2 * e₀ := by
          rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
        rwa [hfac_eq] at hmem
      have hpd_dvd_n : P.p * P.index ∣ n := by
        conv_rhs => rw [P.hn_eq]
        rw [hα1, pow_one]
        dsimp only [OddPerfectParams.index, OddPerfectParams.m]
        exact ⟨P.s * P.v ^ 2, by ring⟩
      exact odd_of_dvd_odd_v5i hodd (dvd_trans hσ_dvd_2n hpd_dvd_n)
    have hg_odd : Odd g := odd_of_dvd_odd_v5i hσ_odd ⟨P.p, by rw [mul_comm g P.p, hpg]⟩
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
    have hq_dvd_B : q₀ ∣ (q₀ - 1) * g - 1 :=
      (Nat.dvd_add_right (dvd_pow_self q₀ (by omega))).mp (hsum_eq ▸ dvd_mul_of_dvd_right ha1_dvd _)
    have hq_dvd_g1 : q₀ ∣ g + 1 := by
      have hid : ((q₀ - 1) * g - 1) + (g + 1) = q₀ * g := by
        zify [show 1 ≤ q₀ by omega, show 1 ≤ (q₀ - 1) * g by omega]; ring
      exact (Nat.dvd_add_right hq_dvd_B).mp (hid ▸ dvd_mul_right q₀ g)
    have h2_dvd_g1 : 2 ∣ g + 1 := by rcases hg_odd with ⟨t, ht⟩; exact ⟨t + 1, by omega⟩
    have h2q_dvd : 2 * q₀ ∣ g + 1 :=
      (Nat.coprime_two_left.mpr hq₀_odd).mul_dvd_of_dvd_of_dvd h2_dvd_g1 hq_dvd_g1
    have hg_ge : 2 * q₀ - 1 ≤ g := by have := Nat.le_of_dvd (by omega) h2q_dvd; omega
    have hK'_sq_lt_q₀ : K' ^ 2 < q₀ := by
      have hq2_le : q₀ ^ 2 ≤ (q₀ - 1) * (2 * q₀ - 1) := by
        zify [show 1 ≤ q₀ by omega, show 1 ≤ 2 * q₀ by omega]
        nlinarith [show (3 : ℤ) ≤ q₀ by exact_mod_cast hq₀_ge3]
      have hmul : q₀ ^ 2 * K' ^ 2 < q₀ ^ 2 * q₀ := by
        calc q₀ ^ 2 * K' ^ 2 ≤ (q₀ - 1) * (2 * q₀ - 1) * K' ^ 2 := Nat.mul_le_mul_right _ hq2_le
          _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_ge)
          _ < q₀ ^ 3 := hcube
          _ = q₀ ^ 2 * q₀ := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    -- `bigOmega K ≥ 28` from `OchemRaoUpdatedLowerBoundStmt`
    have hbo_id : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K := by
      have hbo_rad : bigOmega (radical P.m) = P.m.primeFactors.card :=
        bigOmega_prod_primes_v5i P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
      have hbo_m : bigOmega P.m = bigOmega K + P.m.primeFactors.card := by
        conv_lhs => rw [← hKm]
        rw [bigOmega_mul_v5i hK_pos.ne' hrad_pos.ne', hbo_rad]
      have hbo_n : bigOmega n = 1 + 2 * bigOmega P.m := by
        have hn1 : n = P.p * (P.m * P.m) := by
          have h := P.hn_eq; change n = P.p ^ P.α * P.m ^ 2 at h
          rw [hα1, pow_one, sq] at h; exact h
        conv_lhs => rw [hn1]
        rw [bigOmega_mul_v5i P.hp_prime.ne_zero (Nat.mul_pos hm_pos hm_pos).ne',
          bigOmega_mul_v5i hm_pos.ne' hm_pos.ne',
          show bigOmega P.p = 1 by simpa only [pow_one] using bigOmega_prime_pow_v5i P.hp_prime 1]
        ring
      have hω_eq : omega n = P.m.primeFactors.card + 1 := (omega_and_radical_eq_of_params n P).2.2.1
      omega
    have hbo_K_ge28 : 28 ≤ bigOmega K := by
      have hlin := (hOR n hodd hperf).2.2
      omega
    have hbo_K' : 29 - e₀ ≤ bigOmega K' := by
      have hsplit : bigOmega K = (e₀ - 1) + bigOmega K' := by
        rw [hK_eq, bigOmega_mul_v5i (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne',
          bigOmega_prime_pow_v5i hq₀_pr]
      omega
    have hK'_dvd_n : K' ∣ n := by
      conv_rhs => rw [P.hn_eq]
      have hK'_m : K' ∣ P.m := dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [mul_comm, ← hK_eq]⟩ ⟨radical P.m, hKm.symm⟩
      exact dvd_mul_of_dvd_right (dvd_pow hK'_m (by decide)) _
    have hmf_pos : 0 < n.minFac := by
      have hn1 : 1 < n := by
        have := (hOR n hodd hperf).1
        have h10 : 1 < 10 ^ 2200 := one_lt_pow₀ (by decide : 1 < 10) (by decide)
        omega
      exact (Nat.minFac_prime (by omega)).pos
    have hmf_le_K' : n.minFac ^ (29 - e₀) ≤ K' :=
      le_trans (Nat.pow_le_pow_right hmf_pos hbo_K')
        (minFac_pow_bigOmega_le_of_dvd_v5i hK'_pos.ne' hK'_dvd_n)
    have hq₀_gt : n.minFac ^ (2 * (29 - e₀)) < q₀ := by
      calc n.minFac ^ (2 * (29 - e₀)) = (n.minFac ^ (29 - e₀)) ^ 2 := by rw [← pow_mul, mul_comm]
        _ ≤ K' ^ 2 := Nat.pow_le_pow_left hmf_le_K' 2
        _ < q₀ := hK'_sq_lt_q₀
    have hK2_lt_p : K ^ 2 < P.p := by
      have hle : K ^ 2 ≤ P.p := by
        by_contra hlt
        exact hnot (radical_sq_lt_of_p_lt_K_sq_v5i P hα1 (Nat.lt_of_not_ge hlt))
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      rcases P.hp_prime.eq_one_or_self_of_dvd K ⟨K, by rw [← sq, heq]⟩ with hK1 | hKp
      · rw [hK1, one_pow] at heq; exact P.hp_prime.ne_one heq.symm
      · rw [hKp] at heq; have := P.hp_prime.two_le; nlinarith
    have hp_gt : n.minFac ^ ((4 * e₀ - 2) * (29 - e₀)) < P.p := by
      have hexp : (4 * e₀ - 2) * (29 - e₀) = 2 * (29 - e₀) * (2 * e₀ - 2) + 2 * (29 - e₀) := by
        zify [show 2 ≤ 4 * e₀ by omega, show 2 ≤ 2 * e₀ by omega, show e₀ ≤ 29 by omega]; ring
      have hK2_eq : K ^ 2 = q₀ ^ (2 * e₀ - 2) * K' ^ 2 := by
        rw [hK_eq, mul_pow, ← pow_mul]
        congr 2; omega
      calc n.minFac ^ ((4 * e₀ - 2) * (29 - e₀))
          = (n.minFac ^ (2 * (29 - e₀))) ^ (2 * e₀ - 2) * (n.minFac ^ (29 - e₀)) ^ 2 := by
              rw [hexp, pow_add, ← pow_mul, ← pow_mul, mul_comm (29 - e₀) 2]
        _ ≤ q₀ ^ (2 * e₀ - 2) * K' ^ 2 :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hq₀_gt.le _) (Nat.pow_le_pow_left hmf_le_K' 2)
        _ = K ^ 2 := hK2_eq.symm
        _ < P.p := hK2_lt_p
    exact ⟨hq₀_gt, hp_gt⟩

private theorem h1_tier_C_a0_sub_quarter_v5i (hABC : ABCConjectureStmt)
    (e₀ : ℕ) (he₀5 : 5 ≤ e₀) (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = e₀ → ¬ (q₀ ∣ P.s * P.v ^ 2) →
        C * (n : ℝ) ^ (1 / (4 - 4 / (e₀ : ℝ)) + η) ≤ (P.p : ℝ) →
        (radical n) ^ 2 < n := by
    have he₀_pos_r : (0 : ℝ) < (e₀ : ℝ) := by exact_mod_cast (show 0 < e₀ by omega)
    have h4e4_pos : (0 : ℝ) < 4 * (e₀ : ℝ) - 4 := by
      have : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he₀5
      linarith
    set δ : ℝ := (4 * (e₀ : ℝ) - 4) * η / (12 * (e₀ : ℝ))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨K, hK_pos, hK_abc⟩ := hABC δ hδ_pos
    set K₁ : ℝ := K * (8 : ℝ) ^ δ
    have hK₁_pos : 0 < K₁ := by positivity
    set C : ℝ := max 1 ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀)
    have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨C, hC_pos, fun n q₀ hodd hperf P hα1 hq₀ hp_dvd heq ha0 hp_ge ↦ ?_⟩
    by_contra hnot
    have hm_pos : 0 < P.m := m_pos_v5i P
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_v5i hodd hq₀_dvd_n
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
    set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
    set K' : ℕ := nonGeneratorExcess P q₀
    have hcube : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := by
      have h := (htier.2.2.2.1 hnot).2
      dsimp only [eulerGeneratorCofactor] at h
      simpa only [heq] using h
    have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := by
      have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * e₀)) := heq ▸ hp_dvd
      exact Nat.mul_div_cancel' hp_dvd'
    have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
      rw [sigma_one_prime_pow hq₀_pr]
      exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
    have hg_pos : 0 < g := by
      rcases Nat.eq_zero_or_pos g with h0 | hp
      · rw [h0, mul_zero] at hpg; omega
      · exact hp
    have hK'_pos : 0 < K' := by
      obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
      have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
      have hK_eq : P.m / radical P.m = q₀ ^ (P.m.factorization q₀ - 1) * K' := htier.2.1
      rcases Nat.eq_zero_or_pos K' with h0 | hp
      · rw [h0, mul_zero] at hK_eq; rw [hK_eq, zero_mul] at hKm; omega
      · exact hp
    have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
      have h := P.hsigma_p
      rw [hα1, sigma_one_prime_pow P.hp_prime] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
      linarith
    have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
      rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
    have hqg_ge2 : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg_pos
    set A : ℕ := q₀ ^ (2 * e₀ + 1)
    set B : ℕ := (q₀ - 1) * g - 1
    set C_abc : ℕ := 2 * (q₀ - 1) * g * (P.s * P.v ^ 2)
    have hA_pos : 0 < A := pow_pos hq₀_pr.pos _
    have hB_pos : 0 < B := by dsimp only [B]; omega
    have hsum_abc : A + B = C_abc := by
      have hsub : 1 + B = (q₀ - 1) * g := by dsimp only [B]; omega
      calc A + B = (1 + (q₀ - 1) * (P.p * g)) + B := by rw [← hgeom]
        _ = (q₀ - 1) * g * P.p + (1 + B) := by ring
        _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
        _ = (q₀ - 1) * g * (P.p + 1) := by ring
        _ = (q₀ - 1) * g * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
        _ = C_abc := by dsimp only [C_abc]; ring
    have hcop_abc : Nat.Coprime A B := by
      refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqB ↦ ?_).pow_left _
      have hqC : q₀ ∣ C_abc := hsum_abc ▸ dvd_add (dvd_pow_self q₀ (by omega)) hqB
      have hcop_2qg : Nat.Coprime q₀ (2 * (q₀ - 1) * g) := by
        refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
        · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
        · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
        · refine hq₀_pr.coprime_iff_not_dvd.mpr fun hqg ↦ ?_
          have hqσ : q₀ ∣ σ 1 (q₀ ^ (2 * e₀)) := hpg ▸ dvd_mul_of_dvd_right hqg P.p
          have hcop_qσ := coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)
          exact hq₀_pr.not_dvd_one (hcop_qσ.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqσ)
      exact ha0 (hcop_2qg.dvd_of_dvd_mul_left hqC)
    set R : ℕ := radical (A * B * C_abc)
    have hR_le : R ≤ 2 * q₀ * (q₀ - 1) ^ 2 * g ^ 2 * P.s * P.v := by
      have hT_pos : 0 < 2 * q₀ * (q₀ - 1) ^ 2 * g ^ 2 * P.s * P.v :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hq₀_pr.pos)
          (pow_pos (by omega) 2)) (pow_pos hg_pos 2)) P.hs_pos) P.hv_pos
      have hR1 : R ≤ q₀ * B * (2 * (q₀ - 1) * g * P.s * P.v) := by
        have hT1 : 0 < q₀ * B * (2 * (q₀ - 1) * g * P.s * P.v) :=
          Nat.mul_pos (Nat.mul_pos hq₀_pr.pos hB_pos)
            (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hg_pos) P.hs_pos) P.hv_pos)
        refine radical_le_of_primeFactors_dvd hT1 fun r hr ↦ ?_
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hrd := Nat.dvd_of_mem_primeFactors hr
        rcases hrp.dvd_mul.mp hrd with hrAB | hrC
        · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrA) B) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrB q₀) _
        · rcases hrp.dvd_mul.mp hrC with hr2qg | hrsv2
          · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
            · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr2 (q₀ - 1)) g) P.s) P.v) _
              · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred 2) g) P.s) P.v) _
            · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrg _) P.s) P.v) _
          · rcases hrp.dvd_mul.mp hrsv2 with hrs | hrv2
            · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrs _) P.v) _
            · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _) _
      have hB_le : B ≤ (q₀ - 1) * g := Nat.sub_le _ 1
      calc R ≤ q₀ * B * (2 * (q₀ - 1) * g * P.s * P.v) := hR1
        _ ≤ q₀ * ((q₀ - 1) * g) * (2 * (q₀ - 1) * g * P.s * P.v) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q₀ hB_le)
        _ = 2 * q₀ * (q₀ - 1) ^ 2 * g ^ 2 * P.s * P.v := by ring
    have hR_lt_8n6 : R < 8 * n ^ 6 := by
      have hA_lt_n2 : A < n ^ 2 := by
        have hq2e_dvd : q₀ ^ (2 * e₀) ∣ P.m ^ 2 := by
          have hq_e : q₀ ^ e₀ ∣ P.m := (hq₀_pr.pow_dvd_iff_le_factorization hm_pos.ne').mpr (le_of_eq heq.symm)
          simpa only [← pow_mul, mul_comm e₀ 2] using pow_dvd_pow_of_dvd hq_e 2
        have hq2e_le_n : q₀ ^ (2 * e₀) ≤ n := by
          have hd : q₀ ^ (2 * e₀) ∣ n := by
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_right hq2e_dvd _
          exact Nat.le_of_dvd hperf.2 hd
        have hq_lt_n : q₀ < n := by
          have : q₀ * P.p ≤ n := by
            have hcop_qp : Nat.Coprime q₀ P.p :=
              (P.hp_prime.coprime_iff_not_dvd.mpr fun h ↦
                (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (dvd_trans h (Nat.dvd_of_mem_primeFactors hq₀))).symm
            have hp_dvd_n : P.p ∣ n := by
              conv_rhs => rw [P.hn_eq]
              rw [hα1, pow_one]
              exact dvd_mul_right P.p _
            exact Nat.le_of_dvd hperf.2 (hcop_qp.mul_dvd_of_dvd_of_dvd hq₀_dvd_n hp_dvd_n)
          have := P.hp_prime.two_le; nlinarith
        calc A = q₀ ^ (2 * e₀) * q₀ := by dsimp only [A]; rw [pow_succ]
          _ < n * n := Nat.mul_lt_mul_of_le_of_lt hq2e_le_n hq_lt_n hperf.2
          _ = n ^ 2 := by ring
      have hB_lt_A : B < A := by
        have h1 : (q₀ - 1) * g < q₀ ^ 3 := by
          calc (q₀ - 1) * g = (q₀ - 1) * g * 1 := by ring
            _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_left _ (pow_pos hK'_pos 2)
            _ < q₀ ^ 3 := hcube
        have h2 : q₀ ^ 3 ≤ A := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
        dsimp only [B]; omega
      have hC_lt_2n2 : C_abc < 2 * n ^ 2 := by omega
      have hABC_pos : 0 < A * B * C_abc := Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) (by omega)
      calc R ≤ A * B * C_abc := Nat.le_of_dvd hABC_pos (radical_dvd_self hABC_pos.ne').1
        _ < n ^ 2 * n ^ 2 * (2 * n ^ 2) :=
            Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA_lt_n2 (lt_trans hB_lt_A hA_lt_n2)) hC_lt_2n2
        _ = 2 * n ^ 6 := by ring
        _ < 8 * n ^ 6 := by have := pow_pos hperf.2 6; omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
    have hR_pos_r : (0 : ℝ) < (R : ℝ) := by
      have hABC_pos : 0 < A * B * C_abc := Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) (by omega)
      exact Nat.cast_pos.mpr (radical_dvd_self hABC_pos.ne').2
    have habc := hK_abc A B C_abc hA_pos hB_pos hsum_abc hcop_abc
    have hv_lt : (P.v : ℝ) < K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) ^ 4 / (K' : ℝ) ^ 2 := by
      have hRδ : (R : ℝ) ^ δ ≤ (8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ) := by
        have hR_r : (R : ℝ) ≤ 8 * (n : ℝ) ^ 6 := by exact_mod_cast hR_lt_8n6.le
        calc (R : ℝ) ^ δ ≤ (8 * (n : ℝ) ^ 6) ^ δ := Real.rpow_le_rpow hR_pos_r.le hR_r hδ_pos.le
          _ = (8 : ℝ) ^ δ * ((n : ℝ) ^ (6 : ℕ)) ^ δ := Real.mul_rpow (by norm_num) (by positivity)
          _ = (8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ) := by
              rw [← Real.rpow_natCast (n : ℝ) 6, ← Real.rpow_mul hn_pos_r.le]; norm_num
      have hR_r : (R : ℝ) ≤ 2 * (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) ^ 2 * (g : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ) := by
        exact_mod_cast hR_le
      have hfac_pos : (0 : ℝ) < 2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ) := by
        have : (0 : ℝ) < ((q₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q₀ - 1 by omega)
        have : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
        have : (0 : ℝ) < (P.s : ℝ) := Nat.cast_pos.mpr P.hs_pos
        have : (0 : ℝ) < (P.v : ℝ) := Nat.cast_pos.mpr P.hv_pos
        positivity
      have hstep : (2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) <
          (2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) *
            (K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) * (((q₀ - 1 : ℕ) : ℝ) * (g : ℝ))) := by
        have hC_cast : (C_abc : ℝ) =
            (2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ) := by
          dsimp only [C_abc]; push_cast; ring
        have hR_split : (R : ℝ) ^ (1 + δ) = (R : ℝ) ^ δ * (R : ℝ) := by
          rw [Real.rpow_add hR_pos_r, Real.rpow_one, mul_comm]
        calc (2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) * (P.v : ℝ)
            = (C_abc : ℝ) := hC_cast.symm
          _ < K * ((R : ℝ) ^ δ * (R : ℝ)) := by rwa [hR_split] at habc
          _ ≤ K * (((8 : ℝ) ^ δ * (n : ℝ) ^ (6 * δ)) *
                (2 * (q₀ : ℝ) * ((q₀ - 1 : ℕ) : ℝ) ^ 2 * (g : ℝ) ^ 2 * (P.s : ℝ) * (P.v : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hRδ hR_r hR_pos_r.le (by positivity)) hK_pos.le
          _ = (2 * ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) * (P.s : ℝ) * (P.v : ℝ)) *
                (K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) * (((q₀ - 1 : ℕ) : ℝ) * (g : ℝ))) := by
              dsimp only [K₁]; ring
      have hv1 : (P.v : ℝ) < K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) * (((q₀ - 1 : ℕ) : ℝ) * (g : ℝ)) :=
        lt_of_mul_lt_mul_left hstep hfac_pos.le
      have hcube_r : (((q₀ - 1 : ℕ) : ℝ) * (g : ℝ)) * (K' : ℝ) ^ 2 < (q₀ : ℝ) ^ 3 := by
        exact_mod_cast hcube
      have hqg_div : ((q₀ - 1 : ℕ) : ℝ) * (g : ℝ) < (q₀ : ℝ) ^ 3 / (K' : ℝ) ^ 2 :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (K' : ℝ) ^ 2)).mpr hcube_r
      calc (P.v : ℝ) < K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) * (((q₀ - 1 : ℕ) : ℝ) * (g : ℝ)) := hv1
        _ < K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) * ((q₀ : ℝ) ^ 3 / (K' : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_left hqg_div (by positivity)
        _ = K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) ^ 4 / (K' : ℝ) ^ 2 := by ring
    have hp3q2e_lt : P.p ^ 3 * q₀ ^ (2 * e₀) < 4 * P.v ^ 2 * n := by
      have hq_ndvd_s : ¬ (q₀ ∣ P.s) := fun h ↦ ha0 (dvd_mul_of_dvd_left h _)
      have hq_ndvd_v : ¬ (q₀ ∣ P.v) := fun h ↦ ha0 (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
      have hqe_dvd_u : q₀ ^ e₀ ∣ P.u := by
        have hqe_m : q₀ ^ e₀ ∣ P.s * P.u * P.v :=
          (hq₀_pr.pow_dvd_iff_le_factorization hm_pos.ne').mpr (le_of_eq heq.symm)
        have hcop_s : Nat.Coprime (q₀ ^ e₀) P.s := (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_s).pow_left e₀
        have hcop_v : Nat.Coprime (q₀ ^ e₀) P.v := (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_v).pow_left e₀
        have hqe_su : q₀ ^ e₀ ∣ P.s * P.u := hcop_v.dvd_of_dvd_mul_right hqe_m
        exact hcop_s.dvd_of_dvd_mul_left hqe_su
      have hq2e_le_u2 : q₀ ^ (2 * e₀) ≤ P.u ^ 2 := by
        have hd : q₀ ^ (2 * e₀) ∣ P.u ^ 2 := by
          simpa only [← pow_mul, mul_comm e₀ 2] using pow_dvd_pow_of_dvd hqe_dvd_u 2
        exact Nat.le_of_dvd (pow_pos P.hu_pos 2) hd
      calc P.p ^ 3 * q₀ ^ (2 * e₀) ≤ P.p ^ 3 * P.u ^ 2 := Nat.mul_le_mul_left _ hq2e_le_u2
        _ < P.p * (P.p + 1) ^ 2 * P.u ^ 2 := by
            have h1 : P.p ^ 2 < (P.p + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
            have h2 := Nat.mul_lt_mul_of_pos_left h1 P.hp_prime.pos
            have h3 := Nat.mul_lt_mul_of_pos_right h2 (pow_pos P.hu_pos 2)
            linarith
        _ = P.p * (2 * (P.s * P.v ^ 2)) ^ 2 * P.u ^ 2 := by rw [hp1]
        _ = 4 * P.v ^ 2 * (P.p * (P.s * P.u * P.v) ^ 2) := by ring
        _ = 4 * P.v ^ 2 * n := by
            have hn1 : n = P.p * (P.s * P.u * P.v) ^ 2 := by
              have h := P.hn_eq; rwa [hα1, pow_one] at h
            rw [← hn1]
    have hp3q_lt : (P.p : ℝ) ^ 3 * (q₀ : ℝ) ^ (2 * e₀ - 8) < 4 * K₁ ^ 2 * (n : ℝ) ^ (1 + 12 * δ) := by
      have hp3_r : (P.p : ℝ) ^ 3 * (q₀ : ℝ) ^ (2 * e₀) < 4 * (P.v : ℝ) ^ 2 * (n : ℝ) := by
        exact_mod_cast hp3q2e_lt
      have hv2_lt : (P.v : ℝ) ^ 2 < (K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) ^ 4 / (K' : ℝ) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hv_lt (Nat.cast_nonneg _) (by decide)
      have hK'4_ge1 : (1 : ℝ) ≤ (K' : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr hK'_pos)
      have hn12 : ((n : ℝ) ^ (6 * δ)) ^ 2 * (n : ℝ) = (n : ℝ) ^ (1 + 12 * δ) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (6 * δ)) 2, ← Real.rpow_mul hn_pos_r.le,
          Real.rpow_add hn_pos_r, Real.rpow_one]
        have h12 : 6 * δ * ((2 : ℕ) : ℝ) = 12 * δ := by push_cast; ring
        rw [h12, mul_comm]
      have hmul : (P.p : ℝ) ^ 3 * (q₀ : ℝ) ^ (2 * e₀ - 8) * (q₀ : ℝ) ^ 8 <
          (4 * K₁ ^ 2 * (n : ℝ) ^ (1 + 12 * δ)) * (q₀ : ℝ) ^ 8 := by
        calc (P.p : ℝ) ^ 3 * (q₀ : ℝ) ^ (2 * e₀ - 8) * (q₀ : ℝ) ^ 8
            = (P.p : ℝ) ^ 3 * (q₀ : ℝ) ^ (2 * e₀) := by
                rw [mul_assoc, ← pow_add, show 2 * e₀ - 8 + 8 = 2 * e₀ by omega]
          _ < 4 * (P.v : ℝ) ^ 2 * (n : ℝ) := hp3_r
          _ < 4 * (K₁ * (n : ℝ) ^ (6 * δ) * (q₀ : ℝ) ^ 4 / (K' : ℝ) ^ 2) ^ 2 * (n : ℝ) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hv2_lt (by norm_num)) hn_pos_r
          _ = (4 * K₁ ^ 2 * (((n : ℝ) ^ (6 * δ)) ^ 2 * (n : ℝ)) * (q₀ : ℝ) ^ 8) / (K' : ℝ) ^ 4 := by
              rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
          _ ≤ 4 * K₁ ^ 2 * (((n : ℝ) ^ (6 * δ)) ^ 2 * (n : ℝ)) * (q₀ : ℝ) ^ 8 :=
              div_le_self (by positivity) hK'4_ge1
          _ = (4 * K₁ ^ 2 * (n : ℝ) ^ (1 + 12 * δ)) * (q₀ : ℝ) ^ 8 := by rw [hn12]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have h2p_lt_3q2e : (2 / 3 : ℝ) * (P.p : ℝ) < (q₀ : ℝ) ^ (2 * e₀) := by
      have hnat : 2 * P.p < 3 * q₀ ^ (2 * e₀) := by
        have h2q : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
        have hmul : (q₀ - 1) * (2 * P.p) < (q₀ - 1) * (3 * q₀ ^ (2 * e₀)) := by
          calc (q₀ - 1) * (2 * P.p) ≤ (q₀ - 1) * (2 * (P.p * g)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right P.p hg_pos))
            _ = 2 * ((q₀ - 1) * (P.p * g)) := by ring
            _ < 2 * q₀ ^ (2 * e₀ + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            _ = (2 * q₀) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
            _ ≤ (3 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ h2q
            _ = (q₀ - 1) * (3 * q₀ ^ (2 * e₀)) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hr : (2 : ℝ) * (P.p : ℝ) < 3 * (q₀ : ℝ) ^ (2 * e₀) := by exact_mod_cast hnat
      linarith
    have hp4e_lt : (P.p : ℝ) ^ (4 * e₀ - 4) <
        ((3 / 2 : ℝ) ^ (e₀ - 4) * (4 * K₁ ^ 2) ^ e₀) * (n : ℝ) ^ ((e₀ : ℝ) * (1 + 12 * δ)) :=
      h1_a0_elim_q0_v5i he₀5 (Nat.cast_pos.mpr P.hp_prime.pos) (Nat.cast_pos.mpr hq₀_pr.pos)
        hn_pos_r hp3q_lt h2p_lt_3q2e
    exact h1_a0_final_contra_v5i he₀5 hn_pos_r hp4e_lt hp_ge

/-- **`F5B-4` — `H1 (e₀ ≥ 2)` Tier C Closures (All OPNs, Classical `abc` Alone)**:
1. `a ≥ 2` & `3 ≤ K'`: unconditional `(radical n) ^ 2 < n`;
2. `a = 1` + `OchemRaoUpdatedLowerBoundStmt` (`2 ≤ e₀ ≤ 28`): doubled parabolic window
   `(n.minFac) ^ (2 * (29 - e₀)) < q₀` and `(n.minFac) ^ ((4 * e₀ - 2) * (29 - e₀)) < P.p`;
3. `a = 0` + `ABCConjectureStmt` (`e₀ ≥ 5`, `η > 0`): exact Tier C whenever `C * n^(1/(4 - 4/e₀) + η) ≤ P.p`! -/
theorem h1_tier_C_a2_a1_a0_closures
    (hABC : ABCConjectureStmt) :
    (∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
      q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → q₀ ^ 2 ∣ P.s * P.v ^ 2 →
      3 ≤ (P.m / radical P.m) / q₀ ^ (P.m.factorization q₀ - 1) →
      (radical n) ^ 2 < n) ∧
    (OchemRaoUpdatedLowerBoundStmt → ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n), P.α = 1 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≤ 28 →
      q₀ ∣ P.s * P.v ^ 2 → ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) → n ≤ (radical n) ^ 2 →
      n.minFac ^ (2 * (29 - P.m.factorization q₀)) < q₀ ∧
      n.minFac ^ ((4 * P.m.factorization q₀ - 2) * (29 - P.m.factorization q₀)) < P.p) ∧
    (∀ (e₀ : ℕ), 5 ≤ e₀ → ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n), P.α = 1 →
        q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        P.m.factorization q₀ = e₀ → ¬ (q₀ ∣ P.s * P.v ^ 2) →
        C * (n : ℝ) ^ (1 / (4 - 4 / (e₀ : ℝ)) + η) ≤ (P.p : ℝ) →
        (radical n) ^ 2 < n) :=
  ⟨fun _ _ hodd hperf P hα1 hq₀ hp_dvd _ ha2 hK'3 ↦
      tier_C_of_sq_dvd_h_and_K'_ge_two_v5i hodd hperf P hα1 hq₀ hp_dvd ha2 (by
        change 2 ≤ (P.m / radical P.m) / _ ^ _; omega),
    fun hOR n q₀ hodd hperf P hα1 hq₀ hp_dvd he2 he28 ha1_dvd _ hfail ↦
      h1_tier_C_a1_doubled_parabolic_v5i hOR n q₀ hodd hperf P hα1 hq₀ hp_dvd he2 he28 ha1_dvd hfail,
    fun e₀ he₀5 η hη ↦ h1_tier_C_a0_sub_quarter_v5i hABC e₀ he₀5 η hη⟩

/-! ### Block 8 — Anti-Spoof Filter (`descartesSpoof`) -/

/-- Pure-`ℕ` anti-spoof verification on Descartes' odd spoof `198585576189`:
fails Ochem–Rao (`< 10^1500`), divisible by `3`, composite Euler candidate `22021 = 19^2 * 61`,
and violates exact Tier C (`N < radical(N)^2`). -/
theorem descartesSpoof_voie5_and_tierC_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      (spoofValue descartesSpoof).natAbs < 10 ^ 1500 ∧
      3 ∣ (spoofValue descartesSpoof).natAbs ∧
      ¬ Nat.Prime 22021) ∧
    (spoofValue descartesSpoof).natAbs < (radical (spoofValue descartesSpoof).natAbs) ^ 2 := by
  have hf := descartesSpoof_voie5_ochem_rao_filter
  have h22021 : ¬ Nat.Prime 22021 := by
    intro hp
    have hd : 19 ∣ 22021 := ⟨1159, by decide⟩
    rcases hp.eq_one_or_self_of_dvd 19 hd with h1 | h2 <;> omega
  exact ⟨⟨hf.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.1, h22021⟩, hf.2.2.2.1⟩

end Strategy.Proofs
