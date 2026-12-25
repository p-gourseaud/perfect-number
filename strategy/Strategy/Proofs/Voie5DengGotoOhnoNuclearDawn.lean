module

public import Strategy.Proofs.Voie5NuclearBakerOchemImpossibilities
public import Strategy.Proofs.DengFiveSixthsBound
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.RadicalRegimeH1Phi5Resultants
public import Strategy.Proofs.RadicalRegimeNotThreeDvdNineSixteenths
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
import Assumptions.Proofs.Sylvester
import Strategy.Proofs.IndexABC
import Strategy.Proofs.LockBAlphaFiveAndPadicTight
import Strategy.Proofs.LockBAlphaFiveCompleteZeroPoly
import Strategy.Proofs.LockBAlphaFiveJointRadical
import Strategy.Proofs.LockBFactorization
import Strategy.Proofs.LockBProductMiracleAndVoletA
import Strategy.Proofs.LockCEoOneCore
import Strategy.Proofs.OneRestrainedQ0Three
import Strategy.Proofs.RadicalRegimeCore
import Strategy.Proofs.RadicalTierCConditionalCorridor
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.TopPrimesEngine
import Strategy.Proofs.UniversalFixedExponentAndPell7

/-!
# Dawn Wave 2 Voie 5 — Deng `5/6` × `37/62` × Goto–Ohno × Baker `C = 6/5` × `ERH` Nuclear Dawn

Formalized completely in Lean `v4.37.0` + pure Mathlib `v4.37.0` (zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance` [`IMP-06`], strictly anti-`IMP-12`):

- **Block 1**: New ultra-compact exact `BPF` prime-product certificates (`(1/12, 1) ≤ 108`,
  `(1/24, 1) ≤ 11842`, `(1/48, 1) ≤ 26904275`, `(1/12, 1/2) ≤ 1555408796`, plus `(1/4, 1/3) ≤ 1404`,
  `(1/5, 1/3) ≤ 294550`, `(1/8, 1/2) ≤ 52601`), Deng `5/6` × `37/62` & `H1 (15/26)` radical-to-`ω ≥ 7`
  amplifications, and Wall-1 `SelfContainedOddProductABCStmt` upgrades (`H1 15/26`, `3 ∤ n` `9/16`).
- **Block 2**: Zero-Ochem–Rao constant-1 top-prime & size records via Goto–Ohno (`P₁ > 10^8`),
  Iannucci (`P₂ > 10^4`, `P₃ > 100`), Nielsen (`ω ≥ 10`), `2/11`, `4/13`, and `37/62`.
- **Block 3**: Global constant-1 `P₁(n)` and `P₁(n) * P₂(n)` direct `→ False` under `EffectiveABC`
  (ALL OPNs, ZERO `e₀`/`q₀`/`Poly`) and uniform Baker `5/12` + Ochem–Rao `10^2200`.
- **Block 4**: Lock B Direct Baker nuclear upgrades: `α = 5` zero-BPF (both pure-`ω(n)` via
  `1 + p^3 = 2 sB y^2` and 3-factor miracle in `ω(n) + ω((p-1)/2)` with non-vacuous `P.s ≥ 39`),
  `p % 3 = 2` (ZERO `P.s` bound), general `α ≥ 9` Lock B (`ω ≤ 201..348`, `s ≤ 10^314..516`),
  and ZERO-Lock-B (`10^62 < p^α`, unbounded `P.m`, uniform & `ω ≤ 10`).
- **Block 5**: `3 ∤ n` Direct Baker `ω ≤ 346`, zero-`10^2200` parabolic Tier-C kills (`3 ∣ n`
  `g = 1` & Oracle-repaired arbitrary-`g` `K(1/24)`, `15 ∤ n` Baker `1/2` & `K(1/24)`), and
  `ERH × Baker (C ≤ 6/5)` floor collapse.
- **Block 6**: Non-vacuous Iannucci-rescued `D₀ ⊔ V₀` (`W = 13, k_d = 12, R₀ ≤ 61 * 10^18, V₀ = ∅`,
  ALL `a ≥ 0`), zero-`ω(n)`-bound exclusion of `q ^ (2 e_q) > 10^62` in `D₀`, and Descartes
  anti-spoof filter (`descartesSpoof = 198585576189`).
- **Block 4**: Lock B direct Baker nuclear upgrades (`α = 5` zero-BPF, `p % 3 = 2`, general `α ≥ 9`,
  and zero-Lock-B unbounded-`m` `p^α > 10^62`).
- **Block 5**: `3 ∤ n` direct Baker `ω ≤ 346` explosion, zero-`10^2200` parabolic Tier-C kills
  (`3 ∣ n` & `15 ∤ n`, with Oracle-repaired `K(1/24)` thresholds), and `ERH × Baker (C = 6/5)` floor
  collapse.
- **Block 6**: Non-vacuous `D₀ ⊔ V₀` Iannucci-rescue (`W = 13, k_d = 12, R₀ ≤ 61 * 10^18`),
  zero-`ω` exclusion of `q^(2 e_q) > 10^62` in `D₀`, and Descartes anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open Assumptions Assumptions.Proofs ArithmeticFunction Finset
open scoped sigma

/-! ### Block 0 — Shared Private Certified Prime-Product & Arithmetic Helpers (`_dw6`) -/

private def isSortedLt_dw6 : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isSortedLt_dw6 (b :: t)

private theorem pairwise_lt_of_isSortedLt_dw6 :
    ∀ L : List ℕ, isSortedLt_dw6 L = true → L.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isSortedLt_dw6, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := pairwise_lt_of_isSortedLt_dw6 (b :: t) h.2
    refine List.Pairwise.cons (fun x hx ↦ ?_) ih
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 ((List.pairwise_cons.mp ih).1 x hxt)

private theorem nodup_of_isSortedLt_dw6 {L : List ℕ} (h : isSortedLt_dw6 L = true) : L.Nodup :=
  (pairwise_lt_of_isSortedLt_dw6 L h).imp fun {_ _} hlt ↦ ne_of_lt hlt

private def isPrimeLe168_dw6 (n : ℕ) : Bool :=
  decide (2 ≤ n) && ([2, 3, 5, 7, 11] : List ℕ).all fun d ↦ !(decide (d < n) && n % d == 0)

private theorem prime_iff_isPrimeLe168_dw6 {n : ℕ} (hn : n ≤ 168) :
    n.Prime ↔ isPrimeLe168_dw6 n = true := by
  simp only [isPrimeLe168_dw6, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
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
    have hm_le12 : n.minFac ≤ 12 := by nlinarith
    have hm_lt : n.minFac < n := by
      have hle : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hne : n.minFac ≠ n := fun h ↦ hnp (h ▸ hm_prime)
      omega
    have hm_mem : n.minFac ∈ ([2, 3, 5, 7, 11] : List ℕ) := by
      have hm2 := hm_prime.two_le
      have hcases :
          n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 4 ∨ n.minFac = 5 ∨ n.minFac = 6 ∨
          n.minFac = 7 ∨ n.minFac = 8 ∨ n.minFac = 9 ∨ n.minFac = 10 ∨ n.minFac = 11 ∨
          n.minFac = 12 := by omega
      rcases hcases with h | h | h | h | h | h | h | h | h | h | h
      · simp [h]
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
      · simp [h]
      · rw [h] at hm_prime; exact absurd hm_prime (by decide)
    rcases hall n.minFac hm_mem with hnotlt | hmod
    · exact hnotlt hm_lt
    · exact hmod (Nat.mod_eq_zero_of_dvd hm_dvd)

private theorem filter_primes_Icc_of_list_dw6 {X : ℕ} (hX : X ≤ 168) {L : List ℕ}
    (hlist : (List.range (X + 1)).filter isPrimeLe168_dw6 = L) :
    (Finset.Icc 1 X).filter Nat.Prime = L.toFinset := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, ← hlist, List.mem_filter,
    List.mem_range]
  constructor
  · rintro ⟨⟨_, hnX⟩, hp⟩
    exact ⟨by omega, (prime_iff_isPrimeLe168_dw6 (by omega)).mp hp⟩
  · rintro ⟨hnX1, hbool⟩
    have hnX : n ≤ X := by omega
    have hp : n.Prime := (prime_iff_isPrimeLe168_dw6 (by omega)).mpr hbool
    exact ⟨⟨hp.one_le, hnX⟩, hp⟩

private theorem bakerPrimeProdFactor_le_of_nat_cert_dw6
    {t p q X K : ℕ} (ht : 0 < t) (hq : 0 < q)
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
    exact Finset.prod_nonneg fun r hr ↦ by
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hr).2.pos
      positivity
  exact le_of_pow_le_pow_left₀ hq.ne' (Nat.cast_nonneg K) hpowq_le

private theorem floor_inv_rpow_neg_inv_one_dw6 (t : ℕ) (ht : 0 < t) :
    ⌊((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((1 : ℝ) / (1 : ℝ))))⌋₊ = t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hexp : -(1 / ((1 : ℝ) / (1 : ℝ))) = (-1 : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg_one, one_div, inv_inv, Nat.floor_natCast]

private theorem floor_inv_rpow_neg_inv_half_dw6 (t : ℕ) (ht : 0 < t) :
    ⌊((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((1 : ℝ) / (2 : ℝ))))⌋₊ = t ^ 2 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hexp : -(1 / ((1 : ℝ) / (2 : ℝ))) = (-(2 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow, inv_inv,
    ← Nat.cast_pow, Nat.floor_natCast]

private theorem floor_inv_rpow_neg_inv_third_dw6 (t : ℕ) (ht : 0 < t) :
    ⌊((1 : ℝ) / (t : ℝ)) ^ (-(1 / ((1 : ℝ) / (3 : ℝ))))⌋₊ = t ^ 3 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hexp : -(1 / ((1 : ℝ) / (3 : ℝ))) = (-(3 : ℕ) : ℝ) := by norm_num
  rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow, inv_inv,
    ← Nat.cast_pow, Nat.floor_natCast]

private theorem two_pow_lt_ten_pow_485_dw6 {a b : ℕ} (ha : 0 < a) (h : 146 * a ≤ 485 * b) :
    2 ^ a < 10 ^ b := by
  refine lt_of_pow_lt_pow_left₀ 485 (Nat.zero_le _) ?_
  have h240 : 2 ^ 240 < 1767 * 10 ^ 69 := by norm_num
  have h245 : 2 ^ 245 < 5654 * 10 ^ 70 := by norm_num
  have h485 : 2 ^ 485 < 10 ^ 146 := by
    calc 2 ^ 485 = 2 ^ 240 * 2 ^ 245 := by rw [← pow_add]
      _ < (1767 * 10 ^ 69) * (5654 * 10 ^ 70) := Nat.mul_lt_mul_of_lt_of_lt h240 h245
      _ = (1767 * 5654) * (10 ^ 69 * 10 ^ 70) := by ring
      _ < 10 ^ 7 * 10 ^ 139 := by
          rw [← pow_add]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
      _ = 10 ^ 146 := (pow_add 10 7 139).symm
  calc (2 ^ a) ^ 485 = (2 ^ 485) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (10 ^ 146) ^ a := Nat.pow_lt_pow_left h485 ha.ne'
    _ = 10 ^ (146 * a) := by rw [← pow_mul]
    _ ≤ 10 ^ (485 * b) := Nat.pow_le_pow_right (by decide) h
    _ = (10 ^ b) ^ 485 := by rw [← pow_mul, mul_comm]

private theorem odd_perfect_selfContained_n_lt_dw6 {n : ℕ} {η C₀ : ℝ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hSC : SelfContainedOddProductABCStmt η C₀) :
    (n : ℝ) ^ (1 - η) < C₀ * (radical n : ℝ) ^ (1 + η) := by
  rcases hSC with ⟨_, hC₀_pos, hABC⟩
  have hn0 : n ≠ 0 := hperf.2.ne'
  set S := n.primeFactors
  set a := fun q ↦ n.factorization q
  have hS_ne : S.Nonempty := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    exact Finset.card_pos.mp (by change 0 < n.primeFactors.card; unfold omega at h4; omega)
  have hall : ∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    exact ⟨hq_pr, hodd.of_dvd_nat hq_dvd,
      (hq_pr.dvd_iff_one_le_factorization hn0).mp hq_dvd⟩
  have hprod_σ : ∏ q ∈ S, σ 1 (q ^ a q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2_not_mem : 2 ∉ S := fun h2 ↦
    (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr dvd_rfl)) (hall 2 h2).2.1
  have hrad_2n : radical (2 * n) = 2 * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert h2_not_mem]
  have hrad_dvd : radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q := by
    rw [hprod_σ, hrad_2n]; exact dvd_rfl
  have hv2_le : (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 := by
    rw [hprod_σ, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2_not_mem
        ((Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_two, h⟩)), add_zero]
  have hprod_pow : ∏ q ∈ S, q ^ (a q + 1) = n * radical n := by
    have hfac : ∏ q ∈ S, q ^ a q = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at h
    calc ∏ q ∈ S, q ^ (a q + 1) = ∏ q ∈ S, (q ^ a q * q) :=
          Finset.prod_congr rfl fun q _ ↦ pow_succ q (a q)
      _ = (∏ q ∈ S, q ^ a q) * (∏ q ∈ S, q) := Finset.prod_mul_distrib
      _ = n * radical n := by rw [hfac]; rfl
  set A := ∏ q ∈ S, (q - 1)
  have hA_pos : 0 < A := Finset.prod_pos fun q hq ↦ by have := (hall q hq).1.two_le; omega
  have hrad_pos_nat : 0 < radical n := (radical_dvd_self hn0).2
  have h2_dvd_A : 2 ∣ A := by
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have h2_q₁ : 2 ∣ q₁ - 1 := by rcases (hall q₁ hq₁).2.1 with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact dvd_trans h2_q₁ (Finset.dvd_prod_of_mem (fun q ↦ q - 1) hq₁)
  have hprod_trip : ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) = A * radical n * (2 * n) := by
    calc ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)
          = (∏ q ∈ S, (q - 1) * q) * (∏ q ∈ S, σ 1 (q ^ a q)) := Finset.prod_mul_distrib
      _ = (∏ q ∈ S, (q - 1)) * (∏ q ∈ S, q) * (2 * n) := by
            rw [Finset.prod_mul_distrib, hprod_σ]
      _ = A * radical n * (2 * n) := rfl
  have hpf_sub : (A * radical n * (2 * n)).primeFactors ⊆ (A * radical n).primeFactors := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ A * radical n * (2 * n) := Nat.dvd_of_mem_primeFactors hr
    refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hA_pos.ne' hrad_pos_nat.ne')).mpr ⟨hr_pr, ?_⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2n
    · exact h1
    · rcases hr_pr.dvd_mul.mp h2n with h2 | hn
      · rw [(Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2]
        exact dvd_mul_of_dvd_left h2_dvd_A _
      · have hr_S : r ∈ S := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hr_pr, hn⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr_S) A
  have hrad_le_Arad : radical (A * radical n * (2 * n)) ≤ A * radical n := by
    have h1 : radical (A * radical n * (2 * n)) ≤ radical (A * radical n) := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (Nat.le_of_dvd (mul_pos hA_pos hrad_pos_nat)
      (radical_dvd_self (mul_ne_zero hA_pos.ne' hrad_pos_nat.ne')).1)
  have hA_lt_rad : A < radical n := by
    change ∏ q ∈ S, (q - 1) < ∏ q ∈ S, q
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have hq₁_gt : q₁ - 1 < q₁ := Nat.sub_lt (hall q₁ hq₁).1.pos one_pos
    rw [← Finset.mul_prod_erase S (fun q ↦ q - 1) hq₁, ← Finset.mul_prod_erase S (fun q ↦ q) hq₁]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₁, q :=
      Finset.prod_pos fun q hq ↦ (hall q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₁, (q - 1) ≤ ∏ q ∈ S.erase q₁, q :=
      Finset.prod_le_prod fun q _ ↦ Nat.sub_le q 1
    calc (q₁ - 1) * ∏ q ∈ S.erase q₁, (q - 1)
          ≤ (q₁ - 1) * ∏ q ∈ S.erase q₁, q := Nat.mul_le_mul_left _ hrest_le
      _ < q₁ * ∏ q ∈ S.erase q₁, q := Nat.mul_lt_mul_of_pos_right hq₁_gt hrest_pos
  have hrad_strict : radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (radical n) ^ 2 := by
    rw [hprod_trip, sq]
    exact lt_of_le_of_lt hrad_le_Arad (Nat.mul_lt_mul_of_pos_right hA_lt_rad hrad_pos_nat)
  have hsc := hABC S a hS_ne hall hrad_dvd hv2_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast hrad_pos_nat
  have hrad_strict_r :
      (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ) < (radical n : ℝ) ^ 2 := by
    exact_mod_cast hrad_strict
  rw [hprod_pow, Nat.cast_mul, Real.mul_rpow hn_pos.le hrad_pos.le] at hsc
  have hstrict : (n : ℝ) ^ (1 - η) * (radical n : ℝ) ^ (1 - η) < C₀ * (radical n : ℝ) ^ 2 :=
    lt_of_le_of_lt hsc (mul_lt_mul_of_pos_left hrad_strict_r hC₀_pos)
  have hrad_split : (radical n : ℝ) ^ (1 + η) * (radical n : ℝ) ^ (1 - η) =
      (radical n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hrad_pos, show (1 + η) + (1 - η) = (2 : ℝ) by ring, Real.rpow_two]
  have hmul : (n : ℝ) ^ (1 - η) * (radical n : ℝ) ^ (1 - η) <
      (C₀ * (radical n : ℝ) ^ (1 + η)) * (radical n : ℝ) ^ (1 - η) := by
    rw [mul_assoc, hrad_split]; exact hstrict
  exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hrad_pos _).le

/-! ### Block 1 — New Ultra-Compact `BPF` Certificates & Deng `5/6` × `37/62` / `H1` / Wall-1 Upgrades -/

private def primesLe12List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11]

private def primesLe24List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def primesLe48List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

private def primesLe64List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def primesLe125List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]

private def primesLe144List_dw6 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private theorem baker_prime_prod_fourth_third_cert_dw6 :
    bakerPrimeProdFactor (1 / 4) (1 / 3) ≤ 1404 := by
  have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 4) (p := 1) (q := 3) (X := 64)
    (K := 1404) (by decide) (by decide)
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (floor_inv_rpow_neg_inv_third_dw6 4 (by decide)).trans (by decide : 4 ^ 3 = 64))
    primesLe64List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
    (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
    (by norm_num [primesLe64List_dw6])
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hcert

private theorem baker_prime_prod_fifth_third_cert_dw6 :
    bakerPrimeProdFactor (1 / 5) (1 / 3) ≤ 294550 := by
  have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 5) (p := 1) (q := 3) (X := 125)
    (K := 294550) (by decide) (by decide)
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (floor_inv_rpow_neg_inv_third_dw6 5 (by decide)).trans (by decide : 5 ^ 3 = 125))
    primesLe125List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
    (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
    (by norm_num [primesLe125List_dw6])
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hcert

private theorem baker_prime_prod_eighth_half_cert_dw6 :
    bakerPrimeProdFactor (1 / 8) (1 / 2) ≤ 52601 := by
  have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 8) (p := 1) (q := 2) (X := 64)
    (K := 52601) (by decide) (by decide)
    (by simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (floor_inv_rpow_neg_inv_half_dw6 8 (by decide)).trans (by decide : 8 ^ 2 = 64))
    primesLe64List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
    (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
    (by norm_num [primesLe64List_dw6])
  simpa only [Nat.cast_one, Nat.cast_ofNat] using hcert

/-- **Block 1 (Theorem 1.1 — Exact Compact `BPF` Prime-Product Dawn Certificates)**:
Certifies the 4 brand-new ultra-compact `bakerPrimeProdFactor` upper bounds (5, 9, 15, and 34 primes)
plus the 18-prime `(1/4, 1/3) ≤ 1404`, 30-prime `(1/5, 1/3) ≤ 294550`, and 18-prime
`(1/8, 1/2) ≤ 52601` certificates directly by exact kernel primorial verification. -/
theorem baker_prime_prod_dawn_certs :
    bakerPrimeProdFactor (1 / 12) 1 ≤ 108 ∧
    bakerPrimeProdFactor (1 / 24) 1 ≤ 11842 ∧
    bakerPrimeProdFactor (1 / 48) 1 ≤ 26904275 ∧
    bakerPrimeProdFactor (1 / 12) (1 / 2) ≤ 1555408796 ∧
    bakerPrimeProdFactor (1 / 4) (1 / 3) ≤ 1404 ∧
    bakerPrimeProdFactor (1 / 5) (1 / 3) ≤ 294550 ∧
    bakerPrimeProdFactor (1 / 8) (1 / 2) ≤ 52601 := by
  have h12_1 : bakerPrimeProdFactor (1 / 12) 1 ≤ 108 := by
    have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 12) (p := 1) (q := 1) (X := 12)
      (K := 108) (by decide) (by decide)
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using floor_inv_rpow_neg_inv_one_dw6 12 (by decide))
      primesLe12List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
      (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
      (by norm_num [primesLe12List_dw6])
    simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hcert
  have h24_1 : bakerPrimeProdFactor (1 / 24) 1 ≤ 11842 := by
    have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 24) (p := 1) (q := 1) (X := 24)
      (K := 11842) (by decide) (by decide)
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using floor_inv_rpow_neg_inv_one_dw6 24 (by decide))
      primesLe24List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
      (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
      (by norm_num [primesLe24List_dw6])
    simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hcert
  have h48_1 : bakerPrimeProdFactor (1 / 48) 1 ≤ 26904275 := by
    have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 48) (p := 1) (q := 1) (X := 48)
      (K := 26904275) (by decide) (by decide)
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using floor_inv_rpow_neg_inv_one_dw6 48 (by decide))
      primesLe48List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
      (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
      (by norm_num [primesLe48List_dw6])
    simpa only [Nat.cast_one, Nat.cast_ofNat, div_one] using hcert
  have h12_2 : bakerPrimeProdFactor (1 / 12) (1 / 2) ≤ 1555408796 := by
    have hcert := bakerPrimeProdFactor_le_of_nat_cert_dw6 (t := 12) (p := 1) (q := 2) (X := 144)
      (K := 1555408796) (by decide) (by decide)
      (by simpa only [Nat.cast_one, Nat.cast_ofNat] using
        (floor_inv_rpow_neg_inv_half_dw6 12 (by decide)).trans (by decide : 12 ^ 2 = 144))
      primesLe144List_dw6 (nodup_of_isSortedLt_dw6 (by decide))
      (filter_primes_Icc_of_list_dw6 (by decide) (by decide))
      (by norm_num [primesLe144List_dw6])
    simpa only [Nat.cast_one, Nat.cast_ofNat] using hcert
  exact ⟨h12_1, h24_1, h48_1, h12_2, baker_prime_prod_fourth_third_cert_dw6,
    baker_prime_prod_fifth_third_cert_dw6, baker_prime_prod_eighth_half_cert_dw6⟩

/-- **Block 1 (Theorem 1.2 — Deng `5/6` × `37/62` / `H1` Radical-to-`ω ≥ 7` & Wall-1 Upgrades)**:
1. Global `37/62` × Deng `5/6`: `10 ^ 613 < radical n → 7 ≤ omega n`;
2. Branch `H1 (15/26)` × Deng `5/6`: `10 ^ 593 < radical n → 7 ≤ omega n`;
3. Wall-1 `SelfContainedOddProductABCStmt` upgrades:
   - `H1 (15/26)`: `0 < η < 11 / 41 ⇒ (n : ℝ) ^ ((11 - 41 * η) / 26) < C₀`, and at `η = 1 / 10`:
     `(n : ℝ) ^ 69 < C₀ ^ 260` (closing `C₀ ≤ 10 ^ 583` under Ochem–Rao `10 ^ 2200` and
     `C₀ ≤ 10 ^ 133488461538` under `10 ^ (503 * 10 ^ 9) < n` — exact sharp integer floors of
     `2200 * 69 / 260 = 583.846` and `503e9 * 69 / 260 = 133488461538.46`);
   - `3 ∤ n` unconditional `9/16`: `0 < η < 7 / 25 ⇒ (n : ℝ) ^ ((7 - 25 * η) / 16) < C₀ * 2 ^ (3 * (1 + η) / 2)`,
     and at `η = 1 / 10`: `(n : ℝ) ^ 45 < C₀ ^ 160 * 2 ^ 264` (closing `C₀ ≤ 10 ^ 618` under
     Ochem–Rao `10 ^ 2200`!). -/
theorem deng_five_sixths_radical_omega_ge_seven_and_wall1_upgrades :
    -- (1) Global 37/62 × Deng 5/6 ⇒ rad(n) > 10^613 → ω(n) ≥ 7:
    (∀ n : ℕ, Odd n → Nat.Perfect n → 10 ^ 613 < radical n → 7 ≤ omega n) ∧
    -- (2) H1 (15/26) × Deng 5/6 ⇒ rad(n) > 10^593 → ω(n) ≥ 7:
    (∀ n p m q : ℕ, Odd n → Nat.Perfect n → p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
      q ∈ m.primeFactors → p ∣ σ 1 (q ^ (2 * m.factorization q)) → 2 ≤ m.factorization q →
      10 ^ 593 < radical n → 7 ≤ omega n) ∧
    -- (3a) Wall-1 H1 (15/26): η < 11/41 and η = 1/10 (OR C₀ ≤ 10^583, OZ C₀ ≤ 10^133488461538):
    (∀ {η C₀ : ℝ}, 0 < η → η < 11 / 41 → SelfContainedOddProductABCStmt η C₀ →
      ∀ n p m q : ℕ, Odd n → Nat.Perfect n → p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
        q ∈ m.primeFactors → p ∣ σ 1 (q ^ (2 * m.factorization q)) → 2 ≤ m.factorization q →
        (n : ℝ) ^ ((11 - 41 * η) / 26 : ℝ) < C₀) ∧
    (∀ {C₀ : ℝ}, SelfContainedOddProductABCStmt (1 / 10) C₀ →
      ∀ n p m q : ℕ, Odd n → Nat.Perfect n → p.Prime → Nat.Coprime p m → n = p * m ^ 2 →
        q ∈ m.primeFactors → p ∣ σ 1 (q ^ (2 * m.factorization q)) → 2 ≤ m.factorization q →
        (n : ℝ) ^ 69 < C₀ ^ 260 ∧
        (C₀ ≤ (10 : ℝ) ^ 583 → OchemRaoUpdatedLowerBoundStmt → False) ∧
        (C₀ ≤ (10 : ℝ) ^ 133488461538 → 10 ^ (503 * 10 ^ 9) < n → False)) ∧
    -- (3b) Wall-1 3 ∤ n unconditional 9/16: η < 7/25 and η = 1/10 (OR C₀ ≤ 10^618):
    (∀ {η C₀ : ℝ}, 0 < η → η < 7 / 25 → SelfContainedOddProductABCStmt η C₀ →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ 3 ∣ n →
        (n : ℝ) ^ ((7 - 25 * η) / 16 : ℝ) < C₀ * (2 : ℝ) ^ (3 * (1 + η) / 2)) ∧
    (∀ {C₀ : ℝ}, SelfContainedOddProductABCStmt (1 / 10) C₀ →
      ∀ n : ℕ, Odd n → Nat.Perfect n → ¬ 3 ∣ n →
        (n : ℝ) ^ 45 < C₀ ^ 160 * (2 : ℝ) ^ 264 ∧
        (C₀ ≤ (10 : ℝ) ^ 618 → OchemRaoUpdatedLowerBoundStmt → False)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hodd hperf hrad
    by_contra hlt
    have hω6 : omega n ≤ 6 := by omega
    have hdeng : 441 * n ^ 6 < 2 ^ (5 * 4 ^ 6) :=
      lt_of_lt_of_le (deng_five_sixths_sharp_bound hodd hperf).2.1
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) hω6)))
    have h37 : (radical n) ^ 62 < n ^ 37 := odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
    have hlo : 10 ^ 228110 < 441 ^ 37 * (radical n) ^ 372 := by
      have h441 : (10 ^ 2) ^ 37 < 441 ^ 37 := Nat.pow_lt_pow_left (by decide) (by decide)
      have hr62 : (10 ^ 613) ^ 62 < (radical n) ^ 62 := Nat.pow_lt_pow_left hrad (by decide)
      have hr : ((10 ^ 613) ^ 62) ^ 6 < (radical n) ^ 372 := by
        rw [show (radical n) ^ 372 = ((radical n) ^ 62) ^ 6 by rw [← pow_mul]]
        exact Nat.pow_lt_pow_left hr62 (by decide)
      calc 10 ^ 228110 = (10 ^ 2) ^ 37 * ((10 ^ 613) ^ 62) ^ 6 := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
        _ < 441 ^ 37 * (radical n) ^ 372 := Nat.mul_lt_mul_of_lt_of_lt h441 hr
    have hmid : 441 ^ 37 * (radical n) ^ 372 < 2 ^ 757760 := by
      calc 441 ^ 37 * (radical n) ^ 372
          = 441 ^ 37 * ((radical n) ^ 62) ^ 6 := by rw [← pow_mul]
        _ < 441 ^ 37 * (n ^ 37) ^ 6 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h37 (by decide)) (by positivity)
        _ = (441 * n ^ 6) ^ 37 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 37 6]
        _ < (2 ^ (5 * 4 ^ 6)) ^ 37 := Nat.pow_lt_pow_left hdeng (by decide)
        _ = 2 ^ 757760 := by rw [← pow_mul]; congr 1
    have hhi : 2 ^ 757760 < 10 ^ 228110 := two_pow_lt_ten_pow_485_dw6 (by decide) (by decide)
    exact lt_asymm (lt_trans hlo hmid) hhi
  · intro n p m q hodd hperf hp hcop hn hq hp_dvd he2 hrad
    by_contra hlt
    have hω6 : omega n ≤ 6 := by omega
    have hdeng : 441 * n ^ 6 < 2 ^ (5 * 4 ^ 6) :=
      lt_of_lt_of_le (deng_five_sixths_sharp_bound hodd hperf).2.1
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide) hω6)))
    have h15 : (radical n) ^ 26 < n ^ 15 :=
      odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq hp_dvd he2
    have hlo : 10 ^ 30846 < 441 ^ 5 * (radical n) ^ 52 := by
      have h441 : (10 ^ 2) ^ 5 < 441 ^ 5 := Nat.pow_lt_pow_left (by decide) (by decide)
      have hr : (10 ^ 593) ^ 52 < (radical n) ^ 52 := Nat.pow_lt_pow_left hrad (by omega)
      calc 10 ^ 30846 = (10 ^ 2) ^ 5 * (10 ^ 593) ^ 52 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
        _ < 441 ^ 5 * (radical n) ^ 52 := Nat.mul_lt_mul_of_lt_of_lt h441 hr
    have hmid : 441 ^ 5 * (radical n) ^ 52 < 2 ^ 102400 := by
      calc 441 ^ 5 * (radical n) ^ 52
          = 441 ^ 5 * ((radical n) ^ 26) ^ 2 := by rw [← pow_mul]
        _ < 441 ^ 5 * (n ^ 15) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h15 (by decide)) (by positivity)
        _ = (441 * n ^ 6) ^ 5 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        _ < (2 ^ (5 * 4 ^ 6)) ^ 5 := Nat.pow_lt_pow_left hdeng (by decide)
        _ = 2 ^ 102400 := by rw [← pow_mul]; congr 1
    have hhi : 2 ^ 102400 < 10 ^ 30846 := two_pow_lt_ten_pow_485_dw6 (by decide) (by decide)
    exact lt_asymm (lt_trans hlo hmid) hhi
  · intro η C₀ hη_pos hη_lt hSC n p m q hodd hperf hp hcop hn hq hp_dvd he2
    have hC₀_pos : 0 < C₀ := hSC.2.1
    have hn_lt := odd_perfect_selfContained_n_lt_dw6 hodd hperf hSC
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast (radical_dvd_self hperf.2.ne').2
    have hrad26 : (radical n : ℝ) ^ (26 : ℝ) < (n : ℝ) ^ (15 : ℝ) := by
      rw [Real.rpow_ofNat, Real.rpow_ofNat]
      exact_mod_cast
        odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq hp_dvd he2
    have hrad_rpow : (radical n : ℝ) ^ (1 + η) < (n : ℝ) ^ (15 * (1 + η) / 26 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hrad_pos.le _) hrad26
        (by positivity : (0 : ℝ) < (1 + η) / 26)
      rw [← Real.rpow_mul hrad_pos.le, ← Real.rpow_mul hn_pos.le] at h1
      have hL : (26 : ℝ) * ((1 + η) / 26) = 1 + η := by ring
      have hR : (15 : ℝ) * ((1 + η) / 26) = 15 * (1 + η) / 26 := by ring
      rwa [hL, hR] at h1
    have hcomb : (n : ℝ) ^ (1 - η) < C₀ * (n : ℝ) ^ (15 * (1 + η) / 26 : ℝ) :=
      lt_trans hn_lt (mul_lt_mul_of_pos_left hrad_rpow hC₀_pos)
    have hsplit : (n : ℝ) ^ (1 - η) =
        (n : ℝ) ^ ((11 - 41 * η) / 26 : ℝ) * (n : ℝ) ^ (15 * (1 + η) / 26 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hn_pos _).le
  · intro C₀ hSC n p m q hodd hperf hp hcop hn hq hp_dvd he2
    have hC₀_pos : 0 < C₀ := hSC.2.1
    have hn_lt := odd_perfect_selfContained_n_lt_dw6 hodd hperf hSC
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast (radical_dvd_self hperf.2.ne').2
    have h69 : (n : ℝ) ^ 69 < C₀ ^ 260 := by
      have hpow := pow_lt_pow_left₀ hn_lt (by positivity) (by decide : 260 ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 260, ← Real.rpow_mul hn_pos.le, mul_pow,
        ← Real.rpow_natCast ((radical n : ℝ) ^ _) 260, ← Real.rpow_mul hrad_pos.le,
        show (1 - 1 / 10 : ℝ) * ((260 : ℕ) : ℝ) = ((234 : ℕ) : ℝ) by norm_num,
        show (1 + 1 / 10 : ℝ) * ((260 : ℕ) : ℝ) = ((286 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast] at hpow
      have hrad26 : (radical n : ℝ) ^ 26 < (n : ℝ) ^ 15 := by
        exact_mod_cast
          odd_perfect_branch_H1_radical_pow_26_lt_pow_15 n p m q hodd hperf hp hcop hn hq hp_dvd he2
      have h286 : (radical n : ℝ) ^ 286 < (n : ℝ) ^ 165 := by
        have h := pow_lt_pow_left₀ hrad26 (by positivity) (by decide : 11 ≠ 0)
        simpa only [← pow_mul] using h
      have hcomb : (n : ℝ) ^ 69 * (n : ℝ) ^ 165 < C₀ ^ 260 * (n : ℝ) ^ 165 := by
        rw [← pow_add]
        exact lt_trans hpow (mul_lt_mul_of_pos_left h286 (pow_pos hC₀_pos 260))
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    refine ⟨h69, ?_, ?_⟩
    · intro hC_le hORu
      have hn2200 : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
      have hL : (10 : ℝ) ^ (2200 * 69) < (n : ℝ) ^ 69 := by
        have h := pow_lt_pow_left₀ hn2200 (by positivity) (by decide : 69 ≠ 0)
        rwa [← pow_mul] at h
      have hR : C₀ ^ 260 ≤ (10 : ℝ) ^ (583 * 260) := by
        have h := pow_le_pow_left₀ hC₀_pos.le hC_le 260
        rwa [← pow_mul] at h
      have hle : (10 : ℝ) ^ (583 * 260) ≤ (10 : ℝ) ^ (2200 * 69) :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      exact not_lt_of_ge hle (lt_of_lt_of_le (lt_trans hL h69) hR)
    · intro hC_le hOZ
      have hn503 : (10 : ℝ) ^ (503 * 10 ^ 9) < (n : ℝ) := by exact_mod_cast hOZ
      have hL : (10 : ℝ) ^ (503 * 10 ^ 9 * 69) < (n : ℝ) ^ 69 := by
        have h := pow_lt_pow_left₀ hn503 (by positivity) (by decide : 69 ≠ 0)
        rwa [← pow_mul] at h
      have hR : C₀ ^ 260 ≤ (10 : ℝ) ^ (133488461538 * 260) := by
        have h := pow_le_pow_left₀ hC₀_pos.le hC_le 260
        rwa [← pow_mul] at h
      have hle : (10 : ℝ) ^ (133488461538 * 260) ≤ (10 : ℝ) ^ (503 * 10 ^ 9 * 69) :=
        pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact not_lt_of_ge hle (lt_of_lt_of_le (lt_trans hL h69) hR)
  · intro η C₀ hη_pos hη_lt hSC n hodd hperf h3
    have hC₀_pos : 0 < C₀ := hSC.2.1
    have hn_lt := odd_perfect_selfContained_n_lt_dw6 hodd hperf hSC
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast (radical_dvd_self hperf.2.ne').2
    have hrad16 : (radical n : ℝ) ^ (16 : ℝ) < (2 : ℝ) ^ (24 : ℝ) * (n : ℝ) ^ (9 : ℝ) := by
      rw [Real.rpow_ofNat, Real.rpow_ofNat, Real.rpow_ofNat]
      exact_mod_cast odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf h3
    have hrad_rpow : (radical n : ℝ) ^ (1 + η) <
        (2 : ℝ) ^ (3 * (1 + η) / 2) * (n : ℝ) ^ (9 * (1 + η) / 16 : ℝ) := by
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hrad_pos.le _) hrad16
        (by positivity : (0 : ℝ) < (1 + η) / 16)
      rw [← Real.rpow_mul hrad_pos.le,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn_pos.le] at h1
      have hL : (16 : ℝ) * ((1 + η) / 16) = 1 + η := by ring
      have hR1 : (24 : ℝ) * ((1 + η) / 16) = 3 * (1 + η) / 2 := by ring
      have hR2 : (9 : ℝ) * ((1 + η) / 16) = 9 * (1 + η) / 16 := by ring
      rwa [hL, hR1, hR2] at h1
    have hcomb : (n : ℝ) ^ (1 - η) <
        (C₀ * (2 : ℝ) ^ (3 * (1 + η) / 2)) * (n : ℝ) ^ (9 * (1 + η) / 16 : ℝ) := by
      calc (n : ℝ) ^ (1 - η) < C₀ * (radical n : ℝ) ^ (1 + η) := hn_lt
        _ < C₀ * ((2 : ℝ) ^ (3 * (1 + η) / 2) * (n : ℝ) ^ (9 * (1 + η) / 16 : ℝ)) :=
            mul_lt_mul_of_pos_left hrad_rpow hC₀_pos
        _ = (C₀ * (2 : ℝ) ^ (3 * (1 + η) / 2)) * (n : ℝ) ^ (9 * (1 + η) / 16 : ℝ) := by ring
    have hsplit : (n : ℝ) ^ (1 - η) =
        (n : ℝ) ^ ((7 - 25 * η) / 16 : ℝ) * (n : ℝ) ^ (9 * (1 + η) / 16 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    rw [hsplit] at hcomb
    exact lt_of_mul_lt_mul_right hcomb (Real.rpow_pos_of_pos hn_pos _).le
  · intro C₀ hSC n hodd hperf h3
    have hC₀_pos : 0 < C₀ := hSC.2.1
    have hn_lt := odd_perfect_selfContained_n_lt_dw6 hodd hperf hSC
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by exact_mod_cast (radical_dvd_self hperf.2.ne').2
    have h45 : (n : ℝ) ^ 45 < C₀ ^ 160 * (2 : ℝ) ^ 264 := by
      have hpow := pow_lt_pow_left₀ hn_lt (by positivity) (by decide : 160 ≠ 0)
      rw [← Real.rpow_natCast ((n : ℝ) ^ _) 160, ← Real.rpow_mul hn_pos.le, mul_pow,
        ← Real.rpow_natCast ((radical n : ℝ) ^ _) 160, ← Real.rpow_mul hrad_pos.le,
        show (1 - 1 / 10 : ℝ) * ((160 : ℕ) : ℝ) = ((144 : ℕ) : ℝ) by norm_num,
        show (1 + 1 / 10 : ℝ) * ((160 : ℕ) : ℝ) = ((176 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.rpow_natCast] at hpow
      have hrad16 : (radical n : ℝ) ^ 16 < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := by
        exact_mod_cast odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf h3
      have h176 : (radical n : ℝ) ^ 176 < (2 : ℝ) ^ 264 * (n : ℝ) ^ 99 := by
        have h := pow_lt_pow_left₀ hrad16 (by positivity) (by decide : 11 ≠ 0)
        simpa only [mul_pow, ← pow_mul] using h
      have hcomb : (n : ℝ) ^ 45 * (n : ℝ) ^ 99 < (C₀ ^ 160 * (2 : ℝ) ^ 264) * (n : ℝ) ^ 99 := by
        rw [← pow_add, mul_assoc]
        exact lt_trans hpow (mul_lt_mul_of_pos_left h176 (pow_pos hC₀_pos 160))
      exact lt_of_mul_lt_mul_right hcomb (by positivity)
    refine ⟨h45, ?_⟩
    intro hC_le hORu
    have hn2200 : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
    have hL : (10 : ℝ) ^ 99000 < (n : ℝ) ^ 45 := by
      have h := pow_lt_pow_left₀ hn2200 (by positivity) (by decide : 45 ≠ 0)
      rwa [← pow_mul] at h
    have h2_264 : (2 : ℝ) ^ 264 < (10 : ℝ) ^ 120 := by
      calc (2 : ℝ) ^ 264 ≤ (2 : ℝ) ^ 300 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ = ((2 : ℝ) ^ 3) ^ 100 := by rw [← pow_mul]
        _ < (10 : ℝ) ^ 100 := pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
        _ ≤ (10 : ℝ) ^ 120 := pow_le_pow_right₀ (by norm_num) (by decide)
    have hR : C₀ ^ 160 * (2 : ℝ) ^ 264 < (10 : ℝ) ^ 99000 := by
      have hC160 : C₀ ^ 160 ≤ (10 : ℝ) ^ 98880 := by
        have h := pow_le_pow_left₀ hC₀_pos.le hC_le 160
        rwa [← pow_mul] at h
      calc C₀ ^ 160 * (2 : ℝ) ^ 264
          ≤ (10 : ℝ) ^ 98880 * (2 : ℝ) ^ 264 :=
            mul_le_mul_of_nonneg_right hC160 (by positivity)
        _ < (10 : ℝ) ^ 98880 * (10 : ℝ) ^ 120 :=
            mul_lt_mul_of_pos_left h2_264 (by positivity)
        _ = (10 : ℝ) ^ 99000 := (pow_add _ _ _).symm
    exact lt_asymm (lt_trans hL h45) hR

/-! ### Block 2 — ZERO-Ochem–Rao Goto–Ohno + Iannucci + Nielsen + `2/11` + `4/13` + `37/62` Records -/

private theorem prod_ge_of_sdiff_ge_pos_dw6 {S T : Finset ℕ} {M : ℕ} (hM : 0 < M)
    (hcard : T.card ≤ S.card)
    (hT_le : ∀ t ∈ T, t ≤ M)
    (hS_ge : ∀ s ∈ S, s ∉ T → M ≤ s) :
    ∏ t ∈ T, t ≤ ∏ s ∈ S, s := by
  classical
  have hT_split : ∏ t ∈ T, t = (∏ x ∈ S ∩ T, x) * (∏ t ∈ T \ S, t) := by
    rw [← Finset.prod_union (Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto))]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hS_split : ∏ s ∈ S, s = (∏ x ∈ S ∩ T, x) * (∏ s ∈ S \ T, s) := by
    rw [← Finset.prod_union (Finset.disjoint_iff_inter_eq_empty.mpr (by
      ext x; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false]; tauto))]
    congr 1; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hcard_le : (T \ S).card ≤ (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h1
    omega
  have hL : ∏ t ∈ T \ S, t ≤ M ^ (T \ S).card := by
    calc ∏ t ∈ T \ S, t ≤ ∏ _t ∈ T \ S, M :=
          Finset.prod_le_prod fun t ht ↦ hT_le t (Finset.mem_sdiff.mp ht).1
      _ = M ^ (T \ S).card := Finset.prod_const M
  have hR : M ^ (S \ T).card ≤ ∏ s ∈ S \ T, s := by
    calc M ^ (S \ T).card = ∏ _s ∈ S \ T, M := (Finset.prod_const M).symm
      _ ≤ ∏ s ∈ S \ T, s :=
          Finset.prod_le_prod fun s hs ↦ hS_ge s (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp hs).2
  rw [hT_split, hS_split]
  exact Nat.mul_le_mul_left _ (le_trans hL (le_trans (Nat.pow_le_pow_right hM hcard_le) hR))

private theorem odd_prime_le_22_cases_dw6 {s : ℕ} (hs_pr : s.Prime) (hs_od : Odd s) (hs : s < 23) :
    s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 17 ∨ s = 19 := by
  have h2 := hs_pr.two_le
  rcases hs_od with ⟨t, rfl⟩
  have ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 := by
    omega
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hs_pr (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hs_pr (by decide)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  · exact absurd hs_pr (by decide)

private theorem odd_prime_le_28_cases_dw6 {s : ℕ} (hs_pr : s.Prime) (hs_od : Odd s) (hs : s < 29) :
    s = 3 ∨ s = 5 ∨ s = 7 ∨ s = 11 ∨ s = 13 ∨ s = 17 ∨ s = 19 ∨ s = 23 := by
  by_cases h23 : s < 23
  · rcases odd_prime_le_22_cases_dw6 hs_pr hs_od h23 with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rcases hs_od with ⟨t, rfl⟩
    have ht : t = 11 ∨ t = 12 ∨ t = 13 := by omega
    rcases ht with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact absurd hs_pr (by decide)
    · exact absurd hs_pr (by decide)

private theorem prod_seven_odd_primes_avoid_105_dw6 {S : Finset ℕ}
    (hcard : 7 ≤ S.card) (hpr : ∀ s ∈ S, s.Prime ∧ Odd s)
    (h105 : ¬ (3 ∈ S ∧ 5 ∈ S ∧ 7 ∈ S)) :
    15935205 ≤ ∏ s ∈ S, s := by
  have hcases : 7 ∉ S ∨ 5 ∉ S ∨ 3 ∉ S := by tauto
  rcases hcases with h7 | h5 | h3
  · let T : Finset ℕ := {3, 5, 11, 13, 17, 19, 23}
    have hprodT : ∏ t ∈ T, t = 15935205 := by decide
    have hTcard : T.card = 7 := by decide
    rw [← hprodT]
    refine prod_ge_of_sdiff_ge_pos_dw6 (M := 23) (by decide) (by omega) ?_ ?_
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      rcases odd_prime_le_22_cases_dw6 (hpr s hs).1 (hpr s hs).2 (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact h7 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
  · let T : Finset ℕ := {3, 7, 11, 13, 17, 19, 23}
    have hprodT : 15935205 ≤ ∏ t ∈ T, t := by decide
    have hTcard : T.card = 7 := by decide
    refine le_trans hprodT (prod_ge_of_sdiff_ge_pos_dw6 (M := 23) (by decide) (by omega) ?_ ?_)
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      rcases odd_prime_le_22_cases_dw6 (hpr s hs).1 (hpr s hs).2 (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnotT (by decide)
      · exact h5 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
  · let T : Finset ℕ := {5, 7, 11, 13, 17, 19, 23}
    have hprodT : 15935205 ≤ ∏ t ∈ T, t := by decide
    have hTcard : T.card = 7 := by decide
    refine le_trans hprodT (prod_ge_of_sdiff_ge_pos_dw6 (M := 23) (by decide) (by omega) ?_ ?_)
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      rcases odd_prime_le_22_cases_dw6 (hpr s hs).1 (hpr s hs).2 (by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)

private theorem prod_seven_odd_primes_no3_dw6 {S : Finset ℕ}
    (hcard : 7 ≤ S.card) (hpr : ∀ s ∈ S, s.Prime ∧ Odd s) (h3 : 3 ∉ S) :
    37182145 ≤ ∏ s ∈ S, s := by
  let T : Finset ℕ := {5, 7, 11, 13, 17, 19, 23}
  have hprodT : ∏ t ∈ T, t = 37182145 := by decide
  have hTcard : T.card = 7 := by decide
  rw [← hprodT]
  refine prod_ge_of_sdiff_ge_pos_dw6 (M := 23) (by decide) (by omega) ?_ ?_
  · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
  · intro s hs hnotT
    by_contra hlt
    rcases odd_prime_le_22_cases_dw6 (hpr s hs).1 (hpr s hs).2 (by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 hs
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)

private theorem prod_seven_odd_primes_no15_dw6 {S : Finset ℕ}
    (hcard : 7 ≤ S.card) (hpr : ∀ s ∈ S, s.Prime ∧ Odd s) (h3 : 3 ∉ S) (h5 : 5 ∉ S) :
    215656441 ≤ ∏ s ∈ S, s := by
  let T : Finset ℕ := {7, 11, 13, 17, 19, 23, 29}
  have hprodT : ∏ t ∈ T, t = 215656441 := by decide
  have hTcard : T.card = 7 := by decide
  rw [← hprodT]
  refine prod_ge_of_sdiff_ge_pos_dw6 (M := 29) (by decide) (by omega) ?_ ?_
  · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
  · intro s hs hnotT
    by_contra hlt
    rcases odd_prime_le_28_cases_dw6 (hpr s hs).1 (hpr s hs).2 (by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3 hs
    · exact h5 hs
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)
    · exact hnotT (by decide)

private theorem radical_split_top_three_dw6 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hω10 : 10 ≤ omega n) :
    let P₁ := nthLargestPrimeFactor n 1
    let P₂ := nthLargestPrimeFactor n 2
    let P₃ := nthLargestPrimeFactor n 3
    let R := ((n.primeFactors.erase P₁).erase P₂).erase P₃
    7 ≤ R.card ∧ (∀ s ∈ R, s.Prime ∧ Odd s) ∧
    (¬ (3 ∈ R ∧ 5 ∈ R ∧ 7 ∈ R)) ∧
    (¬ 3 ∣ n → 3 ∉ R) ∧ (¬ 5 ∣ n → 5 ∉ R) ∧
    radical n = P₁ * P₂ * P₃ * ∏ s ∈ R, s := by
  intro P₁ P₂ P₃ R
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hP₁_mem, _, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, _, _, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨hP₃_mem, _, _, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hP₃_lt_P₂ : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have hP₂_mem1 : P₂ ∈ n.primeFactors.erase P₁ := Finset.mem_erase.mpr ⟨by omega, hP₂_mem⟩
  have hP₃_mem2 : P₃ ∈ (n.primeFactors.erase P₁).erase P₂ :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hP₃_mem⟩⟩
  have hcard : 7 ≤ R.card := by
    have h1 := Finset.card_erase_of_mem hP₁_mem
    have h2 := Finset.card_erase_of_mem hP₂_mem1
    have h3 := Finset.card_erase_of_mem hP₃_mem2
    unfold omega at hω10
    dsimp only [R, P₁, P₂, P₃] at h1 h2 h3 ⊢
    omega
  have hR_sub : R ⊆ n.primeFactors := fun s hs ↦
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hs))
  have hpr : ∀ s ∈ R, s.Prime ∧ Odd s := fun s hs ↦
    ⟨Nat.prime_of_mem_primeFactors (hR_sub hs),
      hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors (hR_sub hs))⟩
  have h105 : ¬ (3 ∈ R ∧ 5 ∈ R ∧ 7 ∈ R) := by
    rintro ⟨h3, h5, h7⟩
    have h3d : 3 ∣ n := Nat.dvd_of_mem_primeFactors (hR_sub h3)
    have h5d : 5 ∣ n := Nat.dvd_of_mem_primeFactors (hR_sub h5)
    have h7d : 7 ∣ n := Nat.dvd_of_mem_primeFactors (hR_sub h7)
    have h15d : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
    have h105d : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15d h7d
    exact sylvester_not_dvd_105 n hodd hperf h105d
  have hno3 : ¬ 3 ∣ n → 3 ∉ R := fun h3 hmem ↦ h3 (Nat.dvd_of_mem_primeFactors (hR_sub hmem))
  have hno5 : ¬ 5 ∣ n → 5 ∉ R := fun h5 hmem ↦ h5 (Nat.dvd_of_mem_primeFactors (hR_sub hmem))
  have hprod : radical n = P₁ * P₂ * P₃ * ∏ s ∈ R, s := by
    unfold radical
    rw [← Finset.mul_prod_erase n.primeFactors (fun p ↦ p) hP₁_mem,
      ← Finset.mul_prod_erase (n.primeFactors.erase P₁) (fun p ↦ p) hP₂_mem1,
      ← Finset.mul_prod_erase ((n.primeFactors.erase P₁).erase P₂) (fun p ↦ p) hP₃_mem2]
    dsimp only [R]; ring
  exact ⟨hcard, hpr, h105, hno3, hno5, hprod⟩

/-- **Block 2 (Theorem 2.1 — ZERO-Ochem–Rao Goto–Ohno + Iannucci + Nielsen + `2/11` + `4/13` + `37/62` Records)**:
Without `OchemRaoUpdatedLowerBoundStmt` and without `abc`:
1. Iannucci `P₂ > 10 ^ 4` + `P₂ ^ 11 < 1000 * n ^ 2` ⇒ constant-1 **`P₂ ^ 41 < n ^ 8`**;
2. Goto–Ohno `P₁ > 10 ^ 8` + `e₀ = 1` (`P₁ ^ 13 < 6561 * n ^ 4`) ⇒ constant-1 **`P₁ ^ 25 < n ^ 8`**
   and **`P₁ ^ 103 < n ^ 33`**;
3. Goto–Ohno + Iannucci (`P₂ > 10^4`, `P₃ > 100`) + Nielsen (`ω ≥ 10`) + `37/62` (`9/16` for `3 ∤ n`):
   - ALL OPNs: **`343 * 10 ^ 33 < n`** and constant-1 **`P₂ ^ 21 < n ^ 4`** (`4/21`);
   - `3 ∤ n`: **`142 * 10 ^ 34 < n`**;
   - `15 ∤ n`: **`270 * 10 ^ 35 < n`**;
4. Combined with `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`): constant-1 **`P₂ ^ 731 < n ^ 133`**. -/
theorem zero_ochem_rao_goto_ohno_iannucci_constant_one_bounds :
    -- (1) Iannucci P₂ > 10^4 + 2/11 ⇒ constant-1 P₂^41 < n^8:
    (IannucciSecondPrimeStmt → ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 2) ^ 41 < n ^ 8) ∧
    -- (2) Goto-Ohno P₁ > 10^8 + e₀ = 1 (4/13) ⇒ constant-1 P₁^25 < n^8 ∧ P₁^103 < n^33:
    (GotoOhnoLargestPrimeStmt → ∀ {n q : ℕ}, Odd n → Nat.Perfect n →
      ∀ (P : OddPerfectParams n), P.α = 1 → q ∈ P.m.primeFactors →
      P.m.factorization q = 1 → P.p ∣ q ^ 2 + q + 1 →
      (nthLargestPrimeFactor n 1) ^ 25 < n ^ 8 ∧ (nthLargestPrimeFactor n 1) ^ 103 < n ^ 33) ∧
    -- (3) Goto-Ohno + Iannucci + Nielsen + 37/62 (ZERO Ochem-Rao!):
    (GotoOhnoLargestPrimeStmt → IannucciSecondPrimeStmt → IannucciThirdPrimeStmt →
      NielsenOmegaGeTenStmt → ∀ n : ℕ, Odd n → Nat.Perfect n →
      343 * 10 ^ 33 < n ∧
      (nthLargestPrimeFactor n 2) ^ 21 < n ^ 4 ∧
      (¬ 3 ∣ n → 142 * 10 ^ 34 < n) ∧
      (¬ 3 ∣ n → ¬ 5 ∣ n → 270 * 10 ^ 35 < n)) ∧
    -- (4) Ochem-Rao 10^2200 + 2/11 ⇒ constant-1 P₂^731 < n^133:
    (OchemRaoUpdatedLowerBoundStmt → ∀ n : ℕ, Odd n → Nat.Perfect n →
      (nthLargestPrimeFactor n 2) ^ 731 < n ^ 133) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hI2 n hodd hperf
    set P₂ := nthLargestPrimeFactor n 2
    have hP₂_gt : 10 ^ 4 < P₂ := hI2 n hodd hperf
    have h11 : P₂ ^ 11 < 1000 * n ^ 2 := odd_perfect_second_prime_pow_eleven_lt n hodd hperf
    have h44 : P₂ ^ 41 * P₂ ^ 3 < n ^ 8 * P₂ ^ 3 := by
      have hpow4 : (P₂ ^ 11) ^ 4 < (1000 * n ^ 2) ^ 4 := Nat.pow_lt_pow_left h11 (by decide)
      have h1000 : 1000 ^ 4 < P₂ ^ 3 := by
        have h3 : (10 ^ 4) ^ 3 < P₂ ^ 3 := Nat.pow_lt_pow_left hP₂_gt (by decide)
        simpa only [show (10 ^ 4 : ℕ) ^ 3 = 1000 ^ 4 by norm_num] using h3
      calc P₂ ^ 41 * P₂ ^ 3 = (P₂ ^ 11) ^ 4 := by ring
        _ < (1000 * n ^ 2) ^ 4 := hpow4
        _ = n ^ 8 * 1000 ^ 4 := by ring
        _ < n ^ 8 * P₂ ^ 3 := Nat.mul_lt_mul_of_pos_left h1000 (pow_pos hperf.2 8)
    exact Nat.lt_of_mul_lt_mul_right h44
  · intro hGO n q hodd hperf P hα1 hq_m he1 hp_dvd
    set P₁ := nthLargestPrimeFactor n 1
    have hP₁_gt : 10 ^ 8 < P₁ := hGO n hodd hperf
    have h13 : P₁ ^ 13 < 6561 * n ^ 4 :=
      (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
        hodd hperf P hα1 hq_m he1 hp_dvd).2.1
    have h25 : P₁ ^ 25 < n ^ 8 := by
      have hmul : P₁ ^ 25 * P₁ < n ^ 8 * P₁ := by
        have hpow2 : (P₁ ^ 13) ^ 2 < (6561 * n ^ 4) ^ 2 := Nat.pow_lt_pow_left h13 (by decide)
        have h6561 : 6561 ^ 2 < P₁ := lt_trans (by norm_num : 6561 ^ 2 < 10 ^ 8) hP₁_gt
        calc P₁ ^ 25 * P₁ = (P₁ ^ 13) ^ 2 := by ring
          _ < (6561 * n ^ 4) ^ 2 := hpow2
          _ = n ^ 8 * 6561 ^ 2 := by ring
          _ < n ^ 8 * P₁ := Nat.mul_lt_mul_of_pos_left h6561 (pow_pos hperf.2 8)
      exact Nat.lt_of_mul_lt_mul_right hmul
    have h103 : P₁ ^ 103 < n ^ 33 := by
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
      have hP₁_r : (10 : ℝ) ^ 8 < (P₁ : ℝ) := by exact_mod_cast hP₁_gt
      have h13_r : (P₁ : ℝ) ^ 13 < (6561 : ℝ) * (n : ℝ) ^ 4 := by exact_mod_cast h13
      have hmul : ((P₁ : ℝ) ^ 103) ^ 4 * (P₁ : ℝ) ^ 17 < ((n : ℝ) ^ 33) ^ 4 * (P₁ : ℝ) ^ 17 := by
        have hpow33 : ((P₁ : ℝ) ^ 13) ^ 33 < ((6561 : ℝ) * (n : ℝ) ^ 4) ^ 33 :=
          pow_lt_pow_left₀ h13_r (by positivity) (by decide)
        have h6561_33 : (6561 : ℝ) ^ 33 < (P₁ : ℝ) ^ 17 := by
          calc (6561 : ℝ) ^ 33 < ((10 : ℝ) ^ 4) ^ 33 :=
                pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
            _ = (10 : ℝ) ^ 132 := by rw [← pow_mul]
            _ ≤ (10 : ℝ) ^ 136 := pow_le_pow_right₀ (by norm_num) (by decide)
            _ = ((10 : ℝ) ^ 8) ^ 17 := by rw [← pow_mul]
            _ < (P₁ : ℝ) ^ 17 := pow_lt_pow_left₀ hP₁_r (by positivity) (by decide)
        calc ((P₁ : ℝ) ^ 103) ^ 4 * (P₁ : ℝ) ^ 17 = ((P₁ : ℝ) ^ 13) ^ 33 := by ring
          _ < ((6561 : ℝ) * (n : ℝ) ^ 4) ^ 33 := hpow33
          _ = ((n : ℝ) ^ 33) ^ 4 * (6561 : ℝ) ^ 33 := by ring
          _ < ((n : ℝ) ^ 33) ^ 4 * (P₁ : ℝ) ^ 17 :=
              mul_lt_mul_of_pos_left h6561_33 (pow_pos (pow_pos hn_pos_r 33) 4)
      have hlt4 : ((P₁ : ℝ) ^ 103) ^ 4 < ((n : ℝ) ^ 33) ^ 4 :=
        lt_of_mul_lt_mul_right hmul (by positivity)
      have hlt_r : (P₁ : ℝ) ^ 103 < (n : ℝ) ^ 33 := lt_of_pow_lt_pow_left₀ 4 (by positivity) hlt4
      exact_mod_cast hlt_r
    exact ⟨h25, h103⟩
  · intro hGO hI2 hI3 hN10 n hodd hperf
    set P₁ := nthLargestPrimeFactor n 1
    set P₂ := nthLargestPrimeFactor n 2
    set P₃ := nthLargestPrimeFactor n 3
    have hP₁ : 10 ^ 8 < P₁ := hGO n hodd hperf
    have hP₂ : 10 ^ 4 < P₂ := hI2 n hodd hperf
    have hP₃ : 101 ≤ P₃ := hI3 n hodd hperf
    have hω10 : 10 ≤ omega n := hN10 n hodd hperf
    obtain ⟨hRcard, hRpr, hR105, hRno3, hRno5, hrad_eq⟩ := radical_split_top_three_dw6 hodd hperf hω10
    have htop : 101 * 10 ^ 12 ≤ P₁ * P₂ * P₃ := by
      calc 101 * 10 ^ 12 = 10 ^ 8 * 10 ^ 4 * 101 := by norm_num
        _ ≤ P₁ * P₂ * P₃ := Nat.mul_le_mul (Nat.mul_le_mul hP₁.le hP₂.le) hP₃
    have hn_all : 343 * 10 ^ 33 < n := by
      have hR_lb : 15935205 ≤ ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
        prod_seven_odd_primes_avoid_105_dw6 hRcard hRpr hR105
      have hrad_lb : 1609455705 * 10 ^ 12 ≤ radical n := by
        rw [hrad_eq]
        calc 1609455705 * 10 ^ 12 = (101 * 10 ^ 12) * 15935205 := by norm_num
          _ ≤ (P₁ * P₂ * P₃) * ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
              Nat.mul_le_mul htop hR_lb
      have h37 : (radical n) ^ 62 < n ^ 37 := odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
      have h343_r : ((343 : ℝ) * (10 : ℝ) ^ 33) ^ 37 < (n : ℝ) ^ 37 := by
        have hrad_r : (1609455705 : ℝ) * (10 : ℝ) ^ 12 ≤ (radical n : ℝ) := by exact_mod_cast hrad_lb
        have h37_r : (radical n : ℝ) ^ 62 < (n : ℝ) ^ 37 := by exact_mod_cast h37
        have hL1 : (343 : ℝ) ^ 37 < 640 * (10 : ℝ) ^ 91 := by norm_num
        have hR15 : 1259 * (10 : ℝ) ^ 135 < (1609455705 : ℝ) ^ 15 := by norm_num
        have hR16 : 2027 * (10 : ℝ) ^ 144 < (1609455705 : ℝ) ^ 16 := by norm_num
        have hR31 : 2551993 * (10 : ℝ) ^ 279 < (1609455705 : ℝ) ^ 31 := by
          calc 2551993 * (10 : ℝ) ^ 279 = (1259 * (10 : ℝ) ^ 135) * (2027 * (10 : ℝ) ^ 144) := by
                rw [show (279 : ℕ) = 135 + 144 by decide, pow_add]; ring
            _ < (1609455705 : ℝ) ^ 15 * (1609455705 : ℝ) ^ 16 :=
                mul_lt_mul'' hR15 hR16 (by positivity) (by positivity)
            _ = (1609455705 : ℝ) ^ 31 := (pow_add _ 15 16).symm
        have hR62 : 640 * (10 : ℝ) ^ 568 < (1609455705 : ℝ) ^ 62 := by
          have hsq : (2551993 * (10 : ℝ) ^ 279) ^ 2 < ((1609455705 : ℝ) ^ 31) ^ 2 :=
            pow_lt_pow_left₀ hR31 (by positivity) (by decide)
          calc 640 * (10 : ℝ) ^ 568 = (640 * (10 : ℝ) ^ 10) * ((10 : ℝ) ^ 279) ^ 2 := by
                rw [← pow_mul, mul_assoc (640 : ℝ), ← pow_add]
            _ < (2551993 : ℝ) ^ 2 * ((10 : ℝ) ^ 279) ^ 2 :=
                mul_lt_mul_of_pos_right (by norm_num) (by positivity)
            _ = (2551993 * (10 : ℝ) ^ 279) ^ 2 := (mul_pow _ _ 2).symm
            _ < ((1609455705 : ℝ) ^ 31) ^ 2 := hsq
            _ = (1609455705 : ℝ) ^ 62 := by rw [← pow_mul]
        calc ((343 : ℝ) * (10 : ℝ) ^ 33) ^ 37 = (343 : ℝ) ^ 37 * (10 : ℝ) ^ 1221 := by
              rw [mul_pow, ← pow_mul]
          _ < (640 * (10 : ℝ) ^ 91) * (10 : ℝ) ^ 1221 :=
              mul_lt_mul_of_pos_right hL1 (by positivity)
          _ = (640 * (10 : ℝ) ^ 568) * (10 : ℝ) ^ 744 := by
              rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add]
          _ < (1609455705 : ℝ) ^ 62 * (10 : ℝ) ^ 744 :=
              mul_lt_mul_of_pos_right hR62 (by positivity)
          _ = ((1609455705 : ℝ) * (10 : ℝ) ^ 12) ^ 62 := by rw [mul_pow, ← pow_mul]
          _ ≤ (radical n : ℝ) ^ 62 := pow_le_pow_left₀ (by positivity) hrad_r 62
          _ < (n : ℝ) ^ 37 := h37_r
      have hlt_r : (343 : ℝ) * (10 : ℝ) ^ 33 < (n : ℝ) :=
        lt_of_pow_lt_pow_left₀ 37 (Nat.cast_nonneg n) h343_r
      exact_mod_cast hlt_r
    have hP₂_21 : P₂ ^ 21 < n ^ 4 := by
      have h11 : P₂ ^ 11 < 1000 * n ^ 2 := odd_perfect_second_prime_pow_eleven_lt n hodd hperf
      have h11_r : (P₂ : ℝ) ^ 11 < (1000 : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h11
      have hn_r : (343 : ℝ) * (10 : ℝ) ^ 33 < (n : ℝ) := by exact_mod_cast hn_all
      have h1000_21 : (1000 : ℝ) ^ 21 < (n : ℝ) ^ 2 := by
        calc (1000 : ℝ) ^ 21 = 1 * (10 : ℝ) ^ 63 := by
              rw [one_mul, show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul]
          _ < ((343 : ℝ) ^ 2 * (10 : ℝ) ^ 3) * (10 : ℝ) ^ 63 :=
              mul_lt_mul_of_pos_right (by norm_num) (by positivity)
          _ = (343 : ℝ) ^ 2 * (10 : ℝ) ^ 66 := by rw [mul_assoc, ← pow_add]
          _ = ((343 : ℝ) * (10 : ℝ) ^ 33) ^ 2 := by rw [mul_pow, ← pow_mul]
          _ < (n : ℝ) ^ 2 := pow_lt_pow_left₀ hn_r (by positivity) (by decide)
      have hpow11 : ((P₂ : ℝ) ^ 21) ^ 11 < ((n : ℝ) ^ 4) ^ 11 := by
        calc ((P₂ : ℝ) ^ 21) ^ 11 = ((P₂ : ℝ) ^ 11) ^ 21 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < ((1000 : ℝ) * (n : ℝ) ^ 2) ^ 21 := pow_lt_pow_left₀ h11_r (by positivity) (by decide)
          _ = (1000 : ℝ) ^ 21 * (n : ℝ) ^ 42 := by rw [mul_pow, ← pow_mul]
          _ < (n : ℝ) ^ 2 * (n : ℝ) ^ 42 := mul_lt_mul_of_pos_right h1000_21 (by positivity)
          _ = ((n : ℝ) ^ 4) ^ 11 := by rw [← pow_add, ← pow_mul]
      have hlt_r : (P₂ : ℝ) ^ 21 < (n : ℝ) ^ 4 := lt_of_pow_lt_pow_left₀ 11 (by positivity) hpow11
      exact_mod_cast hlt_r
    have hn_no3 : ¬ 3 ∣ n → 142 * 10 ^ 34 < n := by
      intro h3
      have hR_lb : 37182145 ≤ ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
        prod_seven_odd_primes_no3_dw6 hRcard hRpr (hRno3 h3)
      have hrad_lb : 3755396645 * 10 ^ 12 ≤ radical n := by
        rw [hrad_eq]
        calc 3755396645 * 10 ^ 12 = (101 * 10 ^ 12) * 37182145 := by norm_num
          _ ≤ (P₁ * P₂ * P₃) * ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
              Nat.mul_le_mul htop hR_lb
      have h916 : (radical n) ^ 16 < 2 ^ 24 * n ^ 9 :=
        odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf h3
      have h9_r : (2 : ℝ) ^ 24 * ((142 : ℝ) * (10 : ℝ) ^ 34) ^ 9 < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := by
        have hrad_r : (3755396645 : ℝ) * (10 : ℝ) ^ 12 ≤ (radical n : ℝ) := by exact_mod_cast hrad_lb
        have h916_r : (radical n : ℝ) ^ 16 < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := by exact_mod_cast h916
        have hnum : (2 : ℝ) ^ 24 * (142 : ℝ) ^ 9 * (10 : ℝ) ^ 114 < (3755396645 : ℝ) ^ 16 := by
          norm_num
        calc (2 : ℝ) ^ 24 * ((142 : ℝ) * (10 : ℝ) ^ 34) ^ 9
            = ((2 : ℝ) ^ 24 * (142 : ℝ) ^ 9 * (10 : ℝ) ^ 114) * (10 : ℝ) ^ 192 := by
              rw [mul_pow, ← pow_mul, show 34 * 9 = 114 + 192 by decide, pow_add]; ring
          _ < (3755396645 : ℝ) ^ 16 * (10 : ℝ) ^ 192 :=
              mul_lt_mul_of_pos_right hnum (by positivity)
          _ = ((3755396645 : ℝ) * (10 : ℝ) ^ 12) ^ 16 := by rw [mul_pow, ← pow_mul]
          _ ≤ (radical n : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) hrad_r 16
          _ < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := h916_r
      have hlt_r : (142 : ℝ) * (10 : ℝ) ^ 34 < (n : ℝ) :=
        lt_of_pow_lt_pow_left₀ 9 (Nat.cast_nonneg n) (lt_of_mul_lt_mul_left h9_r (by positivity))
      exact_mod_cast hlt_r
    have hn_no15 : ¬ 3 ∣ n → ¬ 5 ∣ n → 270 * 10 ^ 35 < n := by
      intro h3 h5
      have hR_lb : 215656441 ≤ ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
        prod_seven_odd_primes_no15_dw6 hRcard hRpr (hRno3 h3) (hRno5 h5)
      have hrad_lb : 21781300541 * 10 ^ 12 ≤ radical n := by
        rw [hrad_eq]
        calc 21781300541 * 10 ^ 12 = (101 * 10 ^ 12) * 215656441 := by norm_num
          _ ≤ (P₁ * P₂ * P₃) * ∏ s ∈ ((n.primeFactors.erase P₁).erase P₂).erase P₃, s :=
              Nat.mul_le_mul htop hR_lb
      have h916 : (radical n) ^ 16 < 2 ^ 24 * n ^ 9 :=
        odd_perfect_not_three_dvd_radical_pow_16_lt_const_mul_pow_9 n hodd hperf h3
      have h9_r : (2 : ℝ) ^ 24 * ((270 : ℝ) * (10 : ℝ) ^ 35) ^ 9 < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := by
        have hrad_r : (21781300541 : ℝ) * (10 : ℝ) ^ 12 ≤ (radical n : ℝ) := by exact_mod_cast hrad_lb
        have h916_r : (radical n : ℝ) ^ 16 < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := by exact_mod_cast h916
        have hnum : (2 : ℝ) ^ 24 * (270 : ℝ) ^ 9 * (10 : ℝ) ^ 123 < (21781300541 : ℝ) ^ 16 := by
          norm_num
        calc (2 : ℝ) ^ 24 * ((270 : ℝ) * (10 : ℝ) ^ 35) ^ 9
            = ((2 : ℝ) ^ 24 * (270 : ℝ) ^ 9 * (10 : ℝ) ^ 123) * (10 : ℝ) ^ 192 := by
              rw [mul_pow, ← pow_mul, show 35 * 9 = 123 + 192 by decide, pow_add]; ring
          _ < (21781300541 : ℝ) ^ 16 * (10 : ℝ) ^ 192 :=
              mul_lt_mul_of_pos_right hnum (by positivity)
          _ = ((21781300541 : ℝ) * (10 : ℝ) ^ 12) ^ 16 := by rw [mul_pow, ← pow_mul]
          _ ≤ (radical n : ℝ) ^ 16 := pow_le_pow_left₀ (by positivity) hrad_r 16
          _ < (2 : ℝ) ^ 24 * (n : ℝ) ^ 9 := h916_r
      have hlt_r : (270 : ℝ) * (10 : ℝ) ^ 35 < (n : ℝ) :=
        lt_of_pow_lt_pow_left₀ 9 (Nat.cast_nonneg n) (lt_of_mul_lt_mul_left h9_r (by positivity))
      exact_mod_cast hlt_r
    exact ⟨hn_all, hP₂_21, hn_no3, hn_no15⟩
  · intro hORu n hodd hperf
    set P₂ := nthLargestPrimeFactor n 2
    have h11 : P₂ ^ 11 < 1000 * n ^ 2 := odd_perfect_second_prime_pow_eleven_lt n hodd hperf
    have h11_r : (P₂ : ℝ) ^ 11 < (1000 : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast h11
    have hn_r : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
    have h1000_731 : (1000 : ℝ) ^ 731 < (n : ℝ) := by
      calc (1000 : ℝ) ^ 731 = (10 : ℝ) ^ 2193 := by
            rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, ← pow_mul]
        _ ≤ (10 : ℝ) ^ 2200 := pow_le_pow_right₀ (by norm_num) (by decide)
        _ < (n : ℝ) := hn_r
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hpow11 : ((P₂ : ℝ) ^ 731) ^ 11 < ((n : ℝ) ^ 133) ^ 11 := by
      calc ((P₂ : ℝ) ^ 731) ^ 11 = ((P₂ : ℝ) ^ 11) ^ 731 := by
            rw [← pow_mul, ← pow_mul, mul_comm]
        _ < ((1000 : ℝ) * (n : ℝ) ^ 2) ^ 731 := pow_lt_pow_left₀ h11_r (by positivity) (by decide)
        _ = (1000 : ℝ) ^ 731 * (n : ℝ) ^ 1462 := by rw [mul_pow, ← pow_mul]
        _ < (n : ℝ) * (n : ℝ) ^ 1462 := mul_lt_mul_of_pos_right h1000_731 (pow_pos hn_pos_r 1462)
        _ = ((n : ℝ) ^ 133) ^ 11 := by rw [← pow_succ', ← pow_mul]
    have hlt_r : (P₂ : ℝ) ^ 731 < (n : ℝ) ^ 133 := lt_of_pow_lt_pow_left₀ 11 (by positivity) hpow11
    exact_mod_cast hlt_r

/-! ### Block 3 — Global Constant-1 `P₁(n)` & `P₁(n) * P₂(n)` (`EffectiveABC` & Baker `5/12`) -/

private theorem m_pos_dw6 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_prime_pow_one_eq_dw6 {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have h := sigma_one_prime_pow hp 1
  simp only [pow_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero] at h
  rw [h, add_comm]

private theorem sigma_prime_pow_two_eq_dw6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem sigma_prime_pow_four_eq_dw6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq 4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring

private theorem prime_pow_lt_sigma_dw6 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ^ k < σ 1 (p ^ k) := by
  rw [sigma_one_prime_pow hp k, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, p ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  omega

private theorem baker_effective_of_cert_dw6 {C ε₀ δ B : ℝ}
    (hC : 0 < C) (hε₀ : 0 < ε₀) (hδ : 0 < δ)
    (hB : bakerPrimeProdFactor ε₀ δ ≤ B)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) < (B * C) * (radical (a * b * c) : ℝ) ^ (1 + (ε₀ + δ)) := by
  have hM : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos ha hb) (by omega)
  have hrad_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self hM.ne').2
  have h1 := hBaker ε₀ hε₀ a b c ha hb hab hcop
  have h2 := baker_prime_prod_absorption hε₀ hδ hM.ne'
  calc (c : ℝ) < C * ε₀ ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε₀) := h1
    _ ≤ C * (bakerPrimeProdFactor ε₀ δ * (radical (a * b * c) : ℝ) ^ δ) *
          (radical (a * b * c) : ℝ) ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hC.le) (by positivity)
    _ ≤ C * (B * (radical (a * b * c) : ℝ) ^ δ) * (radical (a * b * c) : ℝ) ^ (1 + ε₀) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB (by positivity)) hC.le)
          (by positivity)
    _ = (B * C) * ((radical (a * b * c) : ℝ) ^ (1 + ε₀) * (radical (a * b * c) : ℝ) ^ δ) := by ring
    _ = (B * C) * (radical (a * b * c) : ℝ) ^ (1 + (ε₀ + δ)) := by
        rw [← Real.rpow_add hrad_pos]; congr 2; ring

private theorem abc_euler_gen_master_tight_dw6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    {Kval ε : ℝ} (hK : 0 < Kval) (hε : 0 < ε)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < Kval * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    (P.p : ℝ) < (3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) ∧
    2 * k * P.p ^ 2 * m' ^ 2 < 3 * n ∧
    q₀ ^ (2 * e) < k * P.p ∧ 1 ≤ k ∧ 0 < m' := by
  intro e k m'
  obtain ⟨hq₀_pr, hq₀_odd, hq₀3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, hcop_qk,
    h2h, _, hd_eq, hm2_eq, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀ hp_dvd
  set h := (P.p + 1) / 2
  have hh_pos : 0 < h := by have := P.hp_prime.two_le; dsimp only [h]; omega
  set f := h.factorization q₀
  have hqf_dvd_h : q₀ ^ f ∣ h := Nat.ordProj_dvd h q₀
  set h' := h / q₀ ^ f
  have hh_eq : h = q₀ ^ f * h' := (Nat.mul_div_cancel' hqf_dvd_h).symm
  have hh'_pos : 0 < h' := Nat.div_pos (Nat.le_of_dvd hh_pos hqf_dvd_h) (pow_pos hq₀_pr.pos f)
  have hcop_qh' : Nat.Coprime q₀ h' := by
    refine hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h1 : q₀ ^ (f + 1) ∣ h := by rw [hh_eq, pow_succ]; exact mul_dvd_mul_left _ hd
    have hle : f + 1 ≤ f := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp h1
    omega
  have hf_le : f ≤ 2 * e := by
    have h1 : q₀ ^ f ∣ P.m ^ 2 := by rw [hm2_eq]; exact dvd_mul_of_dvd_left hqf_dvd_h _
    have hle : f ≤ (P.m ^ 2).factorization q₀ :=
      (hq₀_pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 (m_pos_dw6 P).ne')).mp h1
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hle
    exact hle
  set t := σ 1 (m' ^ 2) / q₀ ^ (2 * e - f)
  have hqb_dvd_σm' : q₀ ^ (2 * e - f) ∣ σ 1 (m' ^ 2) := by
    have h1 : q₀ ^ (2 * e) ∣ q₀ ^ f * (h' * k * σ 1 (m' ^ 2)) := by
      have h2 : q₀ ^ (2 * e) ∣ P.m ^ 2 := by
        rw [hm_eq, mul_pow, ← pow_mul, mul_comm e 2]; exact dvd_mul_right _ _
      rw [hm2_eq, hd_eq, hh_eq] at h2
      convert h2 using 1; ring
    have hsplit : q₀ ^ (2 * e) = q₀ ^ f * q₀ ^ (2 * e - f) := by
      rw [← pow_add, Nat.add_sub_of_le hf_le]
    rw [hsplit] at h1
    have h2 : q₀ ^ (2 * e - f) ∣ (h' * k) * σ 1 (m' ^ 2) :=
      (Nat.mul_dvd_mul_iff_left (pow_pos hq₀_pr.pos f)).mp h1
    exact ((hcop_qh'.mul_right hcop_qk).pow_left _).dvd_of_dvd_mul_left h2
  have hm'2_eq : m' ^ 2 = h' * k * t := by
    have h1 : q₀ ^ (2 * e) * m' ^ 2 = q₀ ^ (2 * e) * (h' * k * t) := by
      have hsplit : q₀ ^ (2 * e) = q₀ ^ f * q₀ ^ (2 * e - f) := by
        rw [← pow_add, Nat.add_sub_of_le hf_le]
      calc q₀ ^ (2 * e) * m' ^ 2 = P.m ^ 2 := by rw [hm_eq, mul_pow, ← pow_mul, mul_comm e 2]
        _ = h * P.index := hm2_eq
        _ = (q₀ ^ f * h') * (k * σ 1 (m' ^ 2)) := by rw [hh_eq, hd_eq]
        _ = q₀ ^ f * h' * k * (q₀ ^ (2 * e - f) * t) := by rw [Nat.mul_div_cancel' hqb_dvd_σm']; ring
        _ = (q₀ ^ f * q₀ ^ (2 * e - f)) * (h' * k * t) := by ring
        _ = q₀ ^ (2 * e) * (h' * k * t) := by rw [← hsplit]
    exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos (2 * e)) h1
  have hgeom : 1 + (q₀ - 1) * (k * P.p) = q₀ ^ (2 * e + 1) := by
    rw [← hσq_eq]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e)
  have hkq_ge2 : 2 ≤ k * (q₀ - 1) := Nat.mul_le_mul hk1 (by omega : 2 ≤ q₀ - 1)
  set A := q₀ ^ (2 * e + 1 - f)
  set B := (k * (q₀ - 1) - 1) / q₀ ^ f
  set C := 2 * k * (q₀ - 1) * h'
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

private theorem abc_euler_gen_e0_min_pow_dw6
    {n q₀ e₀_min : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    {Kval ε : ℝ} (hK : 0 < Kval) (hε : 0 < ε)
    (he0_pos : 0 < e₀_min) (he_ge : e₀_min ≤ P.m.factorization q₀)
    (hcond : 2 + 3 * ε ≤ (e₀_min : ℝ) * (1 - ε))
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < Kval * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    (P.p : ℝ) ^ (2 + ε - (2 + 3 * ε) / (2 * (e₀_min : ℝ))) <
      3 * Kval * (n : ℝ) ^ ((1 + ε) / 2) := by
  obtain ⟨hmaster, h2kp2m'2, hq2e_lt, hk1, hm'_pos⟩ :=
    abc_euler_gen_master_tight_dw6 hodd hperf P hα1 hq₀ hp_dvd hK hε habc
  set e₀ := P.m.factorization q₀
  set k := σ 1 (q₀ ^ (2 * e₀)) / P.p
  set m' := P.m / q₀ ^ e₀
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_pr.one_le
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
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
  set θ : ℝ := (2 + 3 * ε) / (2 * (e₀_min : ℝ))
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) < (k : ℝ) ^ θ * (P.p : ℝ) ^ θ := by
    have hq2e_ge : (q₀ : ℝ) ^ ((2 * e₀_min : ℕ) : ℝ) < (k : ℝ) * (P.p : ℝ) := by
      have hle : q₀ ^ (2 * e₀_min) ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
      have hlt : q₀ ^ (2 * e₀_min) < k * P.p := lt_of_le_of_lt hle hq2e_lt
      have hc : ((q₀ ^ (2 * e₀_min) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast] using hc
    have h := Real.rpow_lt_rpow (by positivity) hq2e_ge hθ_pos
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at h
    have hexp : ((2 * e₀_min : ℕ) : ℝ) * θ = 2 + 3 * ε := by
      dsimp only [θ]; push_cast; field_simp [he0_r_pos.ne']
    rwa [hexp] at h
  have hk_exp_le : ε + θ ≤ (1 + ε) / 2 := by
    dsimp only [θ]
    rw [show ε + (2 + 3 * ε) / (2 * (e₀_min : ℝ)) =
        (2 * (e₀_min : ℝ) * ε + (2 + 3 * ε)) / (2 * (e₀_min : ℝ)) by field_simp [he0_r_pos.ne'],
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hk_pow_le : (k : ℝ) ^ (ε + θ) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp_le
  have h32_le : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ 3 := by
    have h1 : (3 / 2 : ℝ) ^ ((1 + ε) / 2) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h1; linarith
  have hkp2_split : ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
      (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε) := by
    rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le]
    congr 2; push_cast; ring
  have hcancel_pos : (0 : ℝ) < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ := by positivity
  have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ) * (P.p : ℝ) ^ (2 + ε - θ) <
      ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ) * (3 * Kval * (n : ℝ) ^ ((1 + ε) / 2)) := by
    have hp_lhs : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ θ * (P.p : ℝ) ^ (2 + ε - θ) := by
      rw [← Real.rpow_add hp_pos, add_sub_cancel]
      have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    calc ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ) * (P.p : ℝ) ^ (2 + ε - θ)
        = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
            rw [hkp2_split]; calc _ = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) ^ θ * (P.p : ℝ) ^ (2 + ε - θ)) := by ring
              _ = (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) := by rw [← hp_lhs]
              _ = _ := by ring
      _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) *
            ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
          mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
      _ = ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
            ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
      _ < ((3 / 2 : ℝ) * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
            ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
          mul_lt_mul_of_pos_left hrad_pow_mul (by positivity)
      _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval * (k : ℝ) ^ ε *
            (q₀ : ℝ) ^ (2 + 3 * ε) * (n : ℝ) ^ ((1 + ε) / 2) := by
          rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
      _ < ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval * (k : ℝ) ^ ε *
            ((k : ℝ) ^ θ * (P.p : ℝ) ^ θ) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
      _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval *
            ((k : ℝ) ^ ε * (k : ℝ) ^ θ) * (P.p : ℝ) ^ θ * (n : ℝ) ^ ((1 + ε) / 2) := by ring
      _ = ((3 / 2 : ℝ) * (3 / 2 : ℝ) ^ ((1 + ε) / 2)) * Kval *
            (k : ℝ) ^ (ε + θ) * (P.p : ℝ) ^ θ * (n : ℝ) ^ ((1 + ε) / 2) := by
          rw [← Real.rpow_add hk_pos]
      _ ≤ 3 * Kval * (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ * (n : ℝ) ^ ((1 + ε) / 2) := by
          gcongr
      _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ θ) * (3 * Kval * (n : ℝ) ^ ((1 + ε) / 2)) := by
          ring
  exact lt_of_mul_lt_mul_left hstep hcancel_pos.le

private theorem e0_two_beta2_rad_drop_tight_dw6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (ε : ℝ) (hε : 0 < ε) (hε19 : ε ≤ 1 / 19)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he2 : P.m.factorization q₀ = 2) (hp_dvd : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
    (hf0 : ((P.p + 1) / 2).factorization q₀ = 0)
    (hq_ndvd_t : ¬ (q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4))
    (hβ2_ex : ∃ r ∈ (P.m / q₀ ^ 2).primeFactors,
      q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) ∧
      2 ≤ (P.m / q₀ ^ 2).factorization r) :
    (P.p : ℝ) ^ ((25 + 5 * ε) / 16) < 3 * K ε * (n : ℝ) ^ ((1 + ε) / 2) := by
  obtain ⟨hK_pos, htri⟩ := hABC ε hε
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
    rw [he2]; exact sigma_prime_pow_four_eq_dw6 hq₀_pr
  have hp_dvd_σ : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := hσq4.symm ▸ hp_dvd
  obtain ⟨hmaster_raw, h2kp2m'2_raw, hq2e_lt_raw, hg1_raw, hm'_pos_raw⟩ :=
    abc_euler_gen_master_tight_dw6 hodd hperf P hα1 hq₀_m hp_dvd_σ hK_pos hε htri
  obtain ⟨_, _, hq₀3, _, hm_eq_raw, _, hcop_qm'_raw, hσq_raw, _, _, hcop_qk_raw,
    _, _, hd_eq_raw, hm2_eq, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd_σ
  set m' := P.m / q₀ ^ 2
  set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
  have hm_eq : P.m = q₀ ^ 2 * m' := by simpa only [he2] using hm_eq_raw
  have hm'_pos : 0 < m' := by simpa only [he2] using hm'_pos_raw
  have hcop_qm' : Nat.Coprime q₀ m' := by simpa only [he2] using hcop_qm'_raw
  have hg1 : 1 ≤ g := by simpa only [hσq4] using hg1_raw
  have hcop_qg : Nat.Coprime q₀ g := by simpa only [hσq4] using hcop_qk_raw
  have hd_eq : P.index = g * σ 1 (m' ^ 2) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hd_eq_raw
  have hmaster : (P.p : ℝ) < (3 / 2 : ℝ) * K ε * (g : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using hmaster_raw
  have h2gpm2 : 2 * g * P.p ^ 2 * m' ^ 2 < 3 * n := by
    dsimp only [g, m']; rw [← hσq4]; simpa only [he2] using h2kp2m'2_raw
  have hq4_lt_gp : q₀ ^ 4 < g * P.p := by
    dsimp only [g]; rw [← hσq4]; simpa only [he2] using hq2e_lt_raw
  -- Pure-`ℕ` `β₂` radical-drop: `∃ β₂, 1 ≤ β₂ ∧ β₂ ≤ 4 ∧ 2 * g^2 * p^4 * q₀^β₂ * (rad m')^4 < 9 * n^2`
  have hq4_dvd_σm' : q₀ ^ 4 ∣ σ 1 (m' ^ 2) := by
    set h := (P.p + 1) / 2
    have hh_pos : 0 < h := by have := P.hp_prime.two_le; dsimp only [h]; omega
    have hq_ndvd_h : ¬ (q₀ ∣ h) := fun hd ↦ by
      have h1 : 1 ≤ h.factorization q₀ := (hq₀_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
      exact absurd h1 (by change ¬ (1 ≤ ((P.p + 1) / 2).factorization q₀); omega)
    have h1 : q₀ ^ 4 ∣ (h * g) * σ 1 (m' ^ 2) := by
      have h2 : q₀ ^ 4 ∣ P.m ^ 2 := by rw [hm_eq, mul_pow]; exact ⟨m' ^ 2, by ring⟩
      rw [hm2_eq, hd_eq] at h2; convert h2 using 1; ring
    have hcop : Nat.Coprime (q₀ ^ 4) (h * g) :=
      ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_h).mul_right hcop_qg).pow_left 4
    exact hcop.dvd_of_dvd_mul_left h1
  set t := σ 1 (m' ^ 2) / q₀ ^ 4
  have hσm'_eq : σ 1 (m' ^ 2) = t * q₀ ^ 4 := (Nat.div_mul_cancel hq4_dvd_σm').symm
  have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm'_pos.ne')⟩
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hσm'_pos hq4_dvd_σm') (pow_pos hq₀_pr.pos 4)
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 := by
    have hσm2_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
      have hσn : σ 1 n = 2 * n := by
        have hdiv := hperf.1
        have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
          rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
        conv_lhs => rw [P.hn_eq]
        change σ 1 (P.p ^ P.α * P.m ^ 2) = _
        rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
          sigma_prime_pow_one_eq_dw6 P.hp_prime]
      have h2n : 2 * n = P.p * (2 * P.m ^ 2) := by
        conv_lhs => rw [P.hn_eq]
        change 2 * (P.p ^ P.α * P.m ^ 2) = _
        rw [hα1, pow_one]; ring
      have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 (m_pos_dw6 P).ne')⟩
      have hmul : P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) := by
        calc P.p * σ 1 (P.m ^ 2) < (P.p + 1) * σ 1 (P.m ^ 2) :=
              Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self P.p) hσm_pos
          _ = σ 1 n := hmul_σ.symm
          _ = 2 * n := hσn
          _ = P.p * (2 * P.m ^ 2) := h2n
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hmul : q₀ ^ 4 * σ 1 (m' ^ 2) < q₀ ^ 4 * (2 * m' ^ 2) := by
      calc q₀ ^ 4 * σ 1 (m' ^ 2) < σ 1 (q₀ ^ 4) * σ 1 (m' ^ 2) :=
            Nat.mul_lt_mul_of_pos_right (prime_pow_lt_sigma_dw6 hq₀_pr (by decide)) hσm'_pos
        _ = σ 1 (P.m ^ 2) := by
            rw [hm_eq, mul_pow, show (q₀ ^ 2) ^ 2 = q₀ ^ 4 by ring]
            exact (isMultiplicative_sigma.map_mul_of_coprime ((hcop_qm'.pow_left 4).pow_right 2)).symm
        _ < 2 * P.m ^ 2 := hσm2_lt
        _ = q₀ ^ 4 * (2 * m' ^ 2) := by rw [hm_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  set S₂ : Finset ℕ := m'.primeFactors.filter
    (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) ∧ 2 ≤ m'.factorization r)
  have hS₂_sub : S₂ ⊆ m'.primeFactors := Finset.filter_subset _ _
  set M₂ : ℕ := ∏ r ∈ S₂, r ^ m'.factorization r
  set M_rest : ℕ := ∏ r ∈ m'.primeFactors \ S₂, r ^ m'.factorization r
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).pos _
  have hMrest_pos : 0 < M_rest := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).pos _
  have hm'_split : m' = M_rest * M₂ := by
    dsimp only [M_rest, M₂]
    rw [Finset.prod_sdiff hS₂_sub, ← Nat.support_factorization m']
    exact (Nat.prod_factorization_pow_eq_self hm'_pos.ne').symm
  have hcop_rest_M₂ : Nat.Coprime M_rest M₂ := by
    refine Nat.Coprime.prod_left fun a ha ↦ Nat.Coprime.prod_right fun b hb ↦ ?_
    have ha_pr := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ha).1
    have hb_pr := Nat.prime_of_mem_primeFactors (hS₂_sub hb)
    have hne : a ≠ b := fun heq ↦ (Finset.mem_sdiff.mp ha).2 (heq ▸ hb)
    exact ((Nat.coprime_primes ha_pr hb_pr).mpr hne).pow _ _
  have hσ_split : σ 1 (m' ^ 2) = σ 1 (M_rest ^ 2) * σ 1 (M₂ ^ 2) := by
    rw [hm'_split, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop_rest_M₂.pow 2 2)
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
  have hσMrest_pos : 0 < σ 1 (M_rest ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hMrest_pos.ne')⟩
  set β₂ : ℕ := (σ 1 (M₂ ^ 2)).factorization q₀
  have hβ₂_ge1 : 1 ≤ β₂ := by
    obtain ⟨r₀, hr₀_mem, hr₀_dvd, hr₀_e2⟩ := hβ2_ex
    have hr₀_S₂ : r₀ ∈ S₂ := Finset.mem_filter.mpr ⟨hr₀_mem, hr₀_dvd, hr₀_e2⟩
    have hr₀_pr : r₀.Prime := Nat.prime_of_mem_primeFactors hr₀_mem
    have hM₂_eq : M₂ = r₀ ^ m'.factorization r₀ * ∏ r ∈ S₂.erase r₀, r ^ m'.factorization r :=
      (Finset.mul_prod_erase S₂ _ hr₀_S₂).symm
    have hcop_r₀ : Nat.Coprime (r₀ ^ m'.factorization r₀)
        (∏ r ∈ S₂.erase r₀, r ^ m'.factorization r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_pr := Nat.prime_of_mem_primeFactors (hS₂_sub (Finset.mem_of_mem_erase hr))
      exact ((Nat.coprime_primes hr₀_pr hr_pr).mpr (Finset.ne_of_mem_erase hr).symm).pow _ _
    have hσ_r₀_dvd : σ 1 (r₀ ^ (2 * m'.factorization r₀)) ∣ σ 1 (M₂ ^ 2) := by
      have hM₂2 : M₂ ^ 2 = r₀ ^ (2 * m'.factorization r₀) *
          (∏ r ∈ S₂.erase r₀, r ^ m'.factorization r) ^ 2 := by
        rw [hM₂_eq, mul_pow, ← pow_mul, mul_comm (m'.factorization r₀) 2]
      rw [hM₂2, isMultiplicative_sigma.map_mul_of_coprime
        (by rw [mul_comm 2, pow_mul]; exact hcop_r₀.pow 2 2)]
      exact dvd_mul_right _ _
    exact (hq₀_pr.dvd_iff_one_le_factorization hσM₂_pos.ne').mp (dvd_trans hr₀_dvd hσ_r₀_dvd)
  have hβ₂_le4 : β₂ ≤ 4 := by
    have hfac_m' : (σ 1 (m' ^ 2)).factorization q₀ = 4 := by
      rw [hσm'_eq, Nat.factorization_mul ht_pos.ne' (pow_ne_zero 4 hq₀_pr.ne_zero), add_apply,
        Nat.factorization_eq_zero_of_not_dvd hq_ndvd_t, zero_add, hq₀_pr.factorization_pow,
        Finsupp.single_eq_same]
    have hfac_split : (σ 1 (m' ^ 2)).factorization q₀ =
        (σ 1 (M_rest ^ 2)).factorization q₀ + β₂ := by
      rw [hσ_split, Nat.factorization_mul hσMrest_pos.ne' hσM₂_pos.ne', add_apply]
    omega
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 := by
    have hMrest_le : M_rest ^ 2 ≤ σ 1 (M_rest ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
        (Nat.mem_divisors_self _ (pow_ne_zero 2 hMrest_pos.ne'))
    have hmul : M_rest ^ 2 * σ 1 (M₂ ^ 2) < M_rest ^ 2 * (2 * M₂ ^ 2) := by
      calc M_rest ^ 2 * σ 1 (M₂ ^ 2) ≤ σ 1 (M_rest ^ 2) * σ 1 (M₂ ^ 2) :=
            Nat.mul_le_mul_right _ hMrest_le
        _ = σ 1 (m' ^ 2) := hσ_split.symm
        _ < 2 * m' ^ 2 := hσm'_lt
        _ = M_rest ^ 2 * (2 * M₂ ^ 2) := by rw [hm'_split]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hqβ₂_lt : q₀ ^ β₂ < 2 * M₂ ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd hσM₂_pos (Nat.ordProj_dvd _ _)) hσM₂_lt
  have hradM₂_sq : (radical M₂) ^ 2 ≤ M₂ := by
    have hpf_sub : M₂.primeFactors ⊆ S₂ := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hex : ∀ T : Finset ℕ, r ∣ ∏ q ∈ T, q ^ m'.factorization q →
          ∃ q ∈ T, r ∣ q ^ m'.factorization q := by
        intro T
        induction T using Finset.induction with
        | empty => intro h1; rw [Finset.prod_empty] at h1; exact absurd h1 hr_pr.not_dvd_one
        | @insert a T ha ih =>
          intro h1; rw [Finset.prod_insert ha] at h1
          rcases hr_pr.dvd_mul.mp h1 with hda | hdT
          · exact ⟨a, Finset.mem_insert_self a T, hda⟩
          · obtain ⟨q, hqT, hdq⟩ := ih hdT; exact ⟨q, Finset.mem_insert_of_mem hqT, hdq⟩
      obtain ⟨q, hqS₂, hqr⟩ := hex S₂ (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS₂_sub hqS₂)
      exact ((Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)) ▸ hqS₂
    have hrad_le : radical M₂ ≤ ∏ r ∈ S₂, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).one_le
    calc (radical M₂) ^ 2 ≤ (∏ r ∈ S₂, r) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = ∏ r ∈ S₂, r ^ 2 := (Finset.prod_pow S₂ 2 _).symm
      _ ≤ ∏ r ∈ S₂, r ^ m'.factorization r := Finset.prod_le_prod fun r hr ↦
          Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (hS₂_sub hr)).pos
            (Finset.mem_filter.mp hr).2.2
  have hrad_m'4 : (radical m') ^ 4 ≤ m' ^ 2 * M_rest ^ 2 := by
    have hrad2 : (radical m') ^ 2 ≤ m' * M_rest := by
      have hmul : radical m' ≤ radical M_rest * radical M₂ := by
        rw [hm'_split]; exact radical_mul_le hMrest_pos.ne' hM₂_pos.ne'
      calc (radical m') ^ 2 ≤ (radical M_rest * radical M₂) ^ 2 := Nat.pow_le_pow_left hmul 2
        _ = (radical M_rest) ^ 2 * (radical M₂) ^ 2 := by ring
        _ ≤ M_rest ^ 2 * M₂ := Nat.mul_le_mul
            (Nat.pow_le_pow_left (Nat.le_of_dvd hMrest_pos (radical_dvd_self hMrest_pos.ne').1) 2)
            hradM₂_sq
        _ = m' * M_rest := by rw [hm'_split]; ring
    have h := Nat.pow_le_pow_left hrad2 2
    simpa only [mul_pow, ← pow_mul] using h
  have hnat_bd : 2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4 < 9 * n ^ 2 := by
    have h4g2p4 : 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 < 9 * n ^ 2 := by
      have h := Nat.pow_lt_pow_left h2gpm2 (by decide : 2 ≠ 0)
      have hlhs : (2 * g * P.p ^ 2 * m' ^ 2) ^ 2 = 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 := by ring
      have hrhs : (3 * n) ^ 2 = 9 * n ^ 2 := by ring
      rwa [hlhs, hrhs] at h
    have hrad_pos : 0 < radical m' := (radical_dvd_self hm'_pos.ne').2
    have hqβ₂_rad4 : q₀ ^ β₂ * (radical m') ^ 4 < 2 * m' ^ 4 := by
      calc q₀ ^ β₂ * (radical m') ^ 4 < (2 * M₂ ^ 2) * (radical m') ^ 4 :=
            Nat.mul_lt_mul_of_pos_right hqβ₂_lt (pow_pos hrad_pos 4)
        _ ≤ (2 * M₂ ^ 2) * (m' ^ 2 * M_rest ^ 2) := Nat.mul_le_mul_left _ hrad_m'4
        _ = 2 * m' ^ 2 * (M_rest * M₂) ^ 2 := by ring
        _ = 2 * m' ^ 4 := by rw [← hm'_split]; ring
    calc 2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4
        = (2 * g ^ 2 * P.p ^ 4) * (q₀ ^ β₂ * (radical m') ^ 4) := by ring
      _ < (2 * g ^ 2 * P.p ^ 4) * (2 * m' ^ 4) :=
          Nat.mul_lt_mul_of_pos_left hqβ₂_rad4
            (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hg1 2)) (pow_pos P.hp_prime.pos 4))
      _ = 4 * g ^ 2 * P.p ^ 4 * m' ^ 4 := by ring
      _ < 9 * n ^ 2 := h4g2p4
  -- Combine with `hmaster` using exact constant `(3/2) * (9/2)^((1+ε)/4) < 3`!
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
  have hg_ge1 : (1 : ℝ) ≤ (g : ℝ) := Nat.one_le_cast.mpr hg1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  set βR : ℝ := (β₂ : ℝ)
  have hβR_ge1 : (1 : ℝ) ≤ βR := by dsimp only [βR]; exact_mod_cast hβ₂_ge1
  have hβR_le4 : βR ≤ 4 := by dsimp only [βR]; exact_mod_cast hβ₂_le4
  have hbd_r : (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4 <
      (9 / 2 : ℝ) * (n : ℝ) ^ 2 := by
    have hc : ((2 * g ^ 2 * P.p ^ 4 * q₀ ^ β₂ * (radical m') ^ 4 : ℕ) : ℝ) <
        ((9 * n ^ 2 : ℕ) : ℝ) := Nat.cast_lt.mpr hnat_bd
    push_cast at hc; linarith
  have hfac_pos : 0 < (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ := by positivity
  have hrad_mul : (radical m' : ℝ) ^ (1 + ε) *
      ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) <
      (9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
    have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
      rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; push_cast; ring
    have h2 : ((9 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
        (9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    rw [h1, ← Real.mul_rpow (by positivity) hfac_pos.le, ← h2]
    have hcomm : (radical m' : ℝ) ^ 4 * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) =
        (g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂ * (radical m' : ℝ) ^ 4 := by ring
    rw [hcomm]
    exact Real.rpow_lt_rpow (by positivity) hbd_r (by linarith)
  have hlhs_eq : (P.p : ℝ) * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) =
      (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (g : ℝ) 2, ← Real.rpow_mul hg_pos.le,
      ← Real.rpow_natCast (P.p : ℝ) 4, ← Real.rpow_mul hp_pos.le,
      ← Real.rpow_natCast (q₀ : ℝ) β₂, ← Real.rpow_mul hq₀_pos.le]
    have hg_e : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
    have hp_e : (4 : ℕ) * ((1 + ε) / 4) = 1 + ε := by push_cast; ring
    have hq_e : (β₂ : ℝ) * ((1 + ε) / 4) = βR * (1 + ε) / 4 := by dsimp only [βR]; ring
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
      have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    rw [hg_e, hp_e, hq_e]
    calc (P.p : ℝ) * ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4))
        = (g : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by ring
      _ = (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) * (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by rw [hp_add]
  set Eq : ℝ := (8 - βR + (12 - βR) * ε) / 4
  have hEq_pos : 0 < Eq := by
    have h1 : 0 < (12 - βR) * ε := mul_pos (by linarith) hε
    dsimp only [Eq]; linarith
  have hq_split : (q₀ : ℝ) ^ (2 + 3 * ε) = (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (q₀ : ℝ) ^ Eq := by
    rw [← Real.rpow_add hq₀_pos]; congr 1; dsimp only [Eq]; ring
  have hq_lt_gp : (q₀ : ℝ) ^ Eq < (g : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ (Eq / 4) := by
    have hq4_r : (q₀ : ℝ) ^ (4 : ℝ) < (g : ℝ) * (P.p : ℝ) := by
      have hc : ((q₀ ^ 4 : ℕ) : ℝ) < ((g * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq4_lt_gp
      simpa only [Nat.cast_pow, Nat.cast_mul, Real.rpow_ofNat] using hc
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq4_r (by positivity : 0 < Eq / 4)
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hg_pos.le hp_pos.le] at h
    have hexp : (4 : ℝ) * (Eq / 4) = Eq := by ring
    rwa [hexp] at h
  have hconst_le3 : (3 / 2 : ℝ) * (9 / 2 : ℝ) ^ ((1 + ε) / 4) ≤ 3 := by
    have h4 : ((9 / 2 : ℝ) ^ ((1 + ε) / 4)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast ((9 / 2 : ℝ) ^ _) 4, ← Real.rpow_mul (by norm_num),
        show ((1 + ε) / 4) * ((4 : ℕ) : ℝ) = 1 + ε by push_cast; ring]
      calc (9 / 2 : ℝ) ^ (1 + ε) ≤ (9 / 2 : ℝ) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ 16 := by
            have hsq : ((9 / 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (16 : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast ((9 / 2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
            exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num) hsq
        _ = (2 : ℝ) ^ 4 := by norm_num
    have hle2 : (9 / 2 : ℝ) ^ ((1 + ε) / 4) ≤ 2 :=
      le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h4
    linarith
  set D : ℝ := (24 + βR + (4 + βR) * ε) / 16
  have hg_exp_le : ε + Eq / 4 ≤ (1 + ε) / 2 := by
    dsimp only [Eq]
    have h1 : (20 - βR) * ε ≤ 19 * (1 / 19 : ℝ) := by
      calc (20 - βR) * ε ≤ 19 * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
        _ ≤ 19 * (1 / 19 : ℝ) := mul_le_mul_of_nonneg_left hε19 (by norm_num)
    linarith
  have hg_pow_le : (g : ℝ) ^ (ε + Eq / 4) ≤ (g : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hg_ge1 hg_exp_le
  have hp_D_lt : (P.p : ℝ) ^ D < 3 * K ε * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hp_split : (P.p : ℝ) ^ (2 + ε) = (P.p : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [Eq, D]; ring
    have hcancel_pos : 0 < (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
        (q₀ : ℝ) ^ (βR * (1 + ε) / 4) := by positivity
    have hstep : ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
          (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (P.p : ℝ) ^ D <
        ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
          (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (3 * K ε * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (P.p : ℝ) ^ D
          = (P.p : ℝ) * ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) := by
            rw [hlhs_eq, hp_split]; ring
        _ < ((3 / 2 : ℝ) * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) *
              ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hfac_pos _)
        _ = ((3 / 2 : ℝ) * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) *
                ((g : ℝ) ^ 2 * (P.p : ℝ) ^ 4 * (q₀ : ℝ) ^ β₂) ^ ((1 + ε) / 4)) := by ring
        _ < ((3 / 2 : ℝ) * K ε * (g : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((9 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) :=
            mul_lt_mul_of_pos_left hrad_mul (by positivity)
        _ = ((3 / 2 : ℝ) * (9 / 2 : ℝ) ^ ((1 + ε) / 4)) * K ε * (g : ℝ) ^ ε *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (q₀ : ℝ) ^ Eq * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [hq_split]; ring
        _ < ((3 / 2 : ℝ) * (9 / 2 : ℝ) ^ ((1 + ε) / 4)) * K ε * (g : ℝ) ^ ε *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * ((g : ℝ) ^ (Eq / 4) * (P.p : ℝ) ^ (Eq / 4)) *
              (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = ((3 / 2 : ℝ) * (9 / 2 : ℝ) ^ ((1 + ε) / 4)) * K ε *
              ((g : ℝ) ^ ε * (g : ℝ) ^ (Eq / 4)) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by ring
        _ = ((3 / 2 : ℝ) * (9 / 2 : ℝ) ^ ((1 + ε) / 4)) * K ε *
              (g : ℝ) ^ (ε + Eq / 4) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
            rw [← Real.rpow_add hg_pos]
        _ ≤ 3 * K ε * (g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
        _ = ((g : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (Eq / 4) *
              (q₀ : ℝ) ^ (βR * (1 + ε) / 4)) * (3 * K ε * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep hcancel_pos.le
  have hD_ge : (25 + 5 * ε) / 16 ≤ D := by
    have h1 : 5 * ε ≤ (4 + βR) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    dsimp only [D]; linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hp_ge1 hD_ge) hp_D_lt

/-- **Block 3 (Theorem 3.1 — Global Constant-1 `P₁(n)` Direct `→ False` under `EffectiveABC`)**:
For EVERY odd perfect number `n` (ZERO `e₀`, ZERO `q₀`, ZERO `Poly`!), under
`EffectiveABCConjectureStmt K` and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), kills ALL 8
constant-1 sub-cubic regimes (`33/100`, `13/40`, `323/1000`). -/
theorem global_constant_one_top_prime_effective_abc_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let P₁ := nthLargestPrimeFactor n 1
    ((n ^ 33 ≤ P₁ ^ 100 ∧
       (K (1 / 48) ≤ 10 ^ 15 ∨ K (1 / 96) ≤ 10 ^ 24 ∨ K (1 / 192) ≤ 10 ^ 29)) ∨
     (n ^ 13 ≤ P₁ ^ 40 ∧
       (K (1 / 96) ≤ 10 ^ 7 ∨ K (1 / 192) ≤ 10 ^ 11 ∨ K (1 / 384) ≤ 10 ^ 14)) ∨
     (n ^ 323 ≤ P₁ ^ 1000 ∧
       (K (1 / 384) ≤ 10 ^ 7 ∨ K (1 / 768) ≤ 10 ^ 8))) → False := by
  intro P₁ hcases
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
  have hP₁_323 : n ^ 323 ≤ P₁ ^ 1000 := by
    have hmon : ∀ a b : ℕ, 0 < b → n ^ a ≤ P₁ ^ b → 323 * b ≤ 1000 * a → n ^ 323 ≤ P₁ ^ 1000 := by
      intro a b hb hle harith
      have hle_r : (n : ℝ) ^ a ≤ (P₁ : ℝ) ^ b := by exact_mod_cast hle
      have hpow : ((n : ℝ) ^ 323) ^ b ≤ ((P₁ : ℝ) ^ 1000) ^ b := by
        calc ((n : ℝ) ^ 323) ^ b = (n : ℝ) ^ (323 * b) := by rw [← pow_mul]
          _ ≤ (n : ℝ) ^ (1000 * a) := pow_le_pow_right₀ hn_ge1 harith
          _ = ((n : ℝ) ^ a) ^ 1000 := by rw [← pow_mul, mul_comm]
          _ ≤ ((P₁ : ℝ) ^ b) ^ 1000 := pow_le_pow_left₀ (by positivity) hle_r 1000
          _ = ((P₁ : ℝ) ^ 1000) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hlt_r : (n : ℝ) ^ 323 ≤ (P₁ : ℝ) ^ 1000 := le_of_pow_le_pow_left₀ hb.ne' (by positivity) hpow
      exact_mod_cast hlt_r
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hmon 33 100 (by decide) h (by decide)
    · exact hmon 13 40 (by decide) h (by decide)
    · exact h
  have hP₁_323_r : (n : ℝ) ^ 323 ≤ (P₁ : ℝ) ^ 1000 := by exact_mod_cast hP₁_323
  -- Helper: kill any unconditional bound `P₁ ^ d < C_u * n ^ c` with `C_u ≤ 10 ^ s` and `1000 * c < 323 * d`
  have hkill_uncond : ∀ {c d s : ℕ} {Cu : ℝ}, 0 < d → (P₁ : ℝ) ^ d < Cu * (n : ℝ) ^ c →
      Cu ≤ (10 : ℝ) ^ s → 1000 * c < 323 * d → 1000 * s ≤ 2200 * (323 * d - 1000 * c) → False := by
    intro c d s Cu hd hlt hCu hgap hnum
    have hL : (n : ℝ) ^ (323 * d) ≤ (P₁ : ℝ) ^ (1000 * d) := by
      have h := pow_le_pow_left₀ (by positivity) hP₁_323_r d
      rwa [← pow_mul, ← pow_mul] at h
    have hR : (P₁ : ℝ) ^ (1000 * d) < (10 : ℝ) ^ (1000 * s) * (n : ℝ) ^ (1000 * c) := by
      have h1 : (P₁ : ℝ) ^ d < (10 : ℝ) ^ s * (n : ℝ) ^ c :=
        lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hCu (by positivity))
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 1000 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 1000, mul_comm s 1000, mul_comm c 1000] at h2
      exact h2
    have hsplit : (n : ℝ) ^ (323 * d) = (n : ℝ) ^ (323 * d - 1000 * c) * (n : ℝ) ^ (1000 * c) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hL
    have hn_lt : (n : ℝ) ^ (323 * d - 1000 * c) < (10 : ℝ) ^ (1000 * s) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
    have hn_gt_pow : (10 : ℝ) ^ (2200 * (323 * d - 1000 * c)) < (n : ℝ) ^ (323 * d - 1000 * c) := by
      have h := pow_lt_pow_left₀ hn_gt (by positivity) (by omega : 323 * d - 1000 * c ≠ 0)
      rwa [← pow_mul] at h
    have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hnum
    exact not_lt_of_ge hle (lt_trans hn_gt_pow hn_lt)
  have hn_pf_ne : n.primeFactors.Nonempty := by
    rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
  have hP₁_mem : P₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
  by_cases hP₁_p : P₁ = P.p
  · by_cases hα5 : 5 ≤ P.α
    · have hp5_lt : P₁ ^ 5 < 2 * n ^ 1 := by
        rw [hP₁_p, pow_one]
        have hp5_le : P.p ^ 5 ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
            (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_dw6 P) 2))
        have := hperf.2; omega
      exact hkill_uncond (c := 1) (d := 5) (s := 1) (Cu := 2) (by decide) (by exact_mod_cast hp5_lt)
        (by norm_num) (by decide) (by decide)
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      obtain ⟨q₀, hq₀_m, hp_dvd, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
      have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
      have he1_ge : 1 ≤ P.m.factorization q₀ :=
        (hq₀_pr.dvd_iff_one_le_factorization (m_pos_dw6 P).ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
      -- Both `e₀ = 2 ∧ β₂ ≥ 1` and `e₀ ≥ 3` yield the unified `EffectiveABC` bound:
      have hmaster_bound : ∀ (N : ℕ), 20 ≤ N →
          (P₁ : ℝ) ^ (25 * N + 5) < (3 * K (1 / (N : ℝ))) ^ (16 * N) * (n : ℝ) ^ (8 * N + 8) := by
        intro N hN20
        have hN_pos : 0 < N := by omega
        have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
        have hε19 : (1 : ℝ) / (N : ℝ) ≤ 1 / 19 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (19 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 19 ≤ N)
          linarith
        have hpow_from_rpow :
            (P.p : ℝ) ^ ((25 + 5 * (1 / (N : ℝ))) / 16) <
              3 * K (1 / (N : ℝ)) * (n : ℝ) ^ ((1 + 1 / (N : ℝ)) / 2) →
            (P₁ : ℝ) ^ (25 * N + 5) < (3 * K (1 / (N : ℝ))) ^ (16 * N) * (n : ℝ) ^ (8 * N + 8) := by
          intro hlt
          have h1 := pow_lt_pow_left₀ hlt (by positivity) (by positivity : 16 * N ≠ 0)
          have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
          rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) (16 * N), ← Real.rpow_mul hp_pos.le,
            mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (16 * N), ← Real.rpow_mul hn_pos.le] at h1
          have heL : (25 + 5 * (1 / (N : ℝ))) / 16 * ((16 * N : ℕ) : ℝ) = ((25 * N + 5 : ℕ) : ℝ) := by
            push_cast; field_simp [hN_ne]
          have heR : (1 + 1 / (N : ℝ)) / 2 * ((16 * N : ℕ) : ℝ) = ((8 * N + 8 : ℕ) : ℝ) := by
            push_cast; field_simp [hN_ne]; ring
          rw [heL, heR, Real.rpow_natCast, Real.rpow_natCast, ← hP₁_p] at h1
          exact h1
        rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨
            3 ≤ P.m.factorization q₀) with he_eq1 | he_eq2 | he_ge3
        · exfalso
          have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
            rw [he_eq1, mul_one]; exact sigma_prime_pow_two_eq_dw6 hq₀_pr
          have hp13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
            hodd hperf P hα1 hq₀_m he_eq1 (hσq2 ▸ hp_dvd)).2.1
          exact hkill_uncond (c := 4) (d := 13) (s := 4) (Cu := 6561) (by decide)
            (by exact_mod_cast hp13) (by norm_num) (by decide) (by decide)
        · have hσq4 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
            rw [he_eq2]; exact sigma_prime_pow_four_eq_dw6 hq₀_pr
          have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := hσq4 ▸ hp_dvd
          obtain ⟨hf_le1, hf1_imp, hf0_imp⟩ :=
            alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hq₀_m he_eq2 hp_dvd4
          rcases (by omega : ((P.p + 1) / 2).factorization q₀ = 1 ∨
              ((P.p + 1) / 2).factorization q₀ = 0) with hf1 | hf0
          · exfalso
            have hp10 : P₁ ^ 10 < 8 * n ^ 3 := by
              rw [hP₁_p]; have h := hf1_imp hf1; rwa [show (2 * n) ^ 3 = 8 * n ^ 3 by ring] at h
            exact hkill_uncond (c := 3) (d := 10) (s := 1) (Cu := 8) (by decide)
              (by exact_mod_cast hp10) (by norm_num) (by decide) (by decide)
          · obtain ⟨_, hqt_imp, hβ2_zero_imp⟩ := hf0_imp hf0
            by_cases hqt : q₀ ∣ σ 1 ((P.m / q₀ ^ 2) ^ 2) / q₀ ^ 4
            · exfalso
              have hp13 : P₁ ^ 13 < 243 * n ^ 4 := by
                rw [hP₁_p]; have h := hqt_imp hqt; omega
              exact hkill_uncond (c := 4) (d := 13) (s := 3) (Cu := 243) (by decide)
                (by exact_mod_cast hp13) (by norm_num) (by decide) (by decide)
            · by_cases hβ2_ex : ∃ r ∈ (P.m / q₀ ^ 2).primeFactors,
                  q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) ∧
                  2 ≤ (P.m / q₀ ^ 2).factorization r
              · exact hpow_from_rpow
                  (e0_two_beta2_rad_drop_tight_dw6 K hABC (1 / (N : ℝ)) hε_pos hε19
                    hodd hperf P hα1 hq₀_m he_eq2 hp_dvd4 hf0 hqt hβ2_ex)
              · exfalso
                have hβ2_0 : ∀ r ∈ (P.m / q₀ ^ 2).primeFactors,
                    q₀ ∣ σ 1 (r ^ (2 * (P.m / q₀ ^ 2).factorization r)) →
                    (P.m / q₀ ^ 2).factorization r = 1 := by
                  intro r hr hdiv
                  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
                  have hm'_ne : P.m / q₀ ^ 2 ≠ 0 := (Nat.mem_primeFactors.mp hr).2.2
                  have hge1 : 1 ≤ (P.m / q₀ ^ 2).factorization r :=
                    (hr_pr.dvd_iff_one_le_factorization hm'_ne).mp (Nat.dvd_of_mem_primeFactors hr)
                  by_contra hne1; exact hβ2_ex ⟨r, hr, hdiv, by omega⟩
                have hp25 : P₁ ^ 25 < 3 ^ 9 * 726 ^ 4 * n ^ 8 := by
                  rw [hP₁_p]; have h := hβ2_zero_imp hqt hβ2_0; omega
                exact hkill_uncond (c := 8) (d := 25) (s := 16) (Cu := (3 : ℝ) ^ 9 * 726 ^ 4)
                  (by decide) (by exact_mod_cast hp25) (by norm_num) (by decide) (by decide)
        · obtain ⟨hK_pos, htri⟩ := hABC (1 / (N : ℝ)) hε_pos
          have hbd := abc_euler_gen_e0_min_pow_dw6 (e₀_min := 3) hodd hperf P hα1 hq₀_m hp_dvd
            hK_pos hε_pos (by decide) he_ge3 (by push_cast; linarith) htri
          have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
          have hexp_le : (25 + 5 * (1 / (N : ℝ))) / 16 ≤
              2 + 1 / (N : ℝ) - (2 + 3 * (1 / (N : ℝ))) / (2 * ((3 : ℕ) : ℝ)) := by
            push_cast; linarith
          exact hpow_from_rpow (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hp_ge1 hexp_le) hbd)
      -- Kill helper using `3 ^ 23 < 10 ^ 11`:
      have h3_23 : (3 : ℝ) ^ 23 ≤ (10 : ℝ) ^ 11 := by norm_num
      have hkill_abc : ∀ (a b N kK : ℕ), 20 ≤ N → 0 < b → n ^ a ≤ P₁ ^ b →
          K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK →
          b * (8 * N + 8) < a * (25 * N + 5) →
          (kK * (16 * N * b)) * 23 + 11 * (16 * N * b) ≤
            23 * (2200 * (a * (25 * N + 5) - b * (8 * N + 8))) → False := by
        intro a b N kK hN20 hb hna hK_le hgap hnum
        have hK_pos : 0 < K (1 / (N : ℝ)) := (hABC (1 / (N : ℝ)) (by positivity)).1
        have hbd := hmaster_bound N hN20
        have hna_r : (n : ℝ) ^ a ≤ (P₁ : ℝ) ^ b := by exact_mod_cast hna
        have hL : (n : ℝ) ^ (a * (25 * N + 5)) ≤ (P₁ : ℝ) ^ (b * (25 * N + 5)) := by
          have h := pow_le_pow_left₀ (by positivity) hna_r (25 * N + 5)
          rwa [← pow_mul, ← pow_mul] at h
        have hR : (P₁ : ℝ) ^ (b * (25 * N + 5)) <
            (3 * (10 : ℝ) ^ kK) ^ (16 * N * b) * (n : ℝ) ^ (b * (8 * N + 8)) := by
          have h1 : (P₁ : ℝ) ^ (25 * N + 5) <
              (3 * (10 : ℝ) ^ kK) ^ (16 * N) * (n : ℝ) ^ (8 * N + 8) :=
            lt_of_lt_of_le hbd (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hK_le (by norm_num)) _)
              (by positivity))
          have h2 := pow_lt_pow_left₀ h1 (by positivity) hb.ne'
          rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm (25 * N + 5) b,
            mul_comm (8 * N + 8) b] at h2
          exact h2
        set E : ℕ := a * (25 * N + 5) - b * (8 * N + 8)
        have hE_pos : 0 < E := by dsimp only [E]; omega
        have hsplit : (n : ℝ) ^ (a * (25 * N + 5)) = (n : ℝ) ^ E * (n : ℝ) ^ (b * (8 * N + 8)) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        rw [hsplit] at hL
        have hn_E_lt : (n : ℝ) ^ E < (3 * (10 : ℝ) ^ kK) ^ (16 * N * b) :=
          lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
        have h23 := pow_lt_pow_left₀ hn_E_lt (by positivity) (by decide : 23 ≠ 0)
        have hLo : (10 : ℝ) ^ (23 * (2200 * E)) < ((n : ℝ) ^ E) ^ 23 := by
          have h := pow_lt_pow_left₀ hn_gt (by positivity) (by positivity : E * 23 ≠ 0)
          rw [← pow_mul] at h
          calc (10 : ℝ) ^ (23 * (2200 * E)) = (10 : ℝ) ^ (2200 * (E * 23)) := by congr 1; ring
            _ < (n : ℝ) ^ (E * 23) := h
            _ = ((n : ℝ) ^ E) ^ 23 := pow_mul _ _ _
        have hHi : ((3 * (10 : ℝ) ^ kK) ^ (16 * N * b)) ^ 23 ≤
            (10 : ℝ) ^ ((kK * (16 * N * b)) * 23 + 11 * (16 * N * b)) := by
          have h3pow : ((3 : ℝ) ^ 23) ^ (16 * N * b) ≤ ((10 : ℝ) ^ 11) ^ (16 * N * b) :=
            pow_le_pow_left₀ (by positivity) h3_23 (16 * N * b)
          calc ((3 * (10 : ℝ) ^ kK) ^ (16 * N * b)) ^ 23
              = ((3 : ℝ) ^ 23) ^ (16 * N * b) * (10 : ℝ) ^ ((kK * (16 * N * b)) * 23) := by
                rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                congr 2 <;> ring
            _ ≤ ((10 : ℝ) ^ 11) ^ (16 * N * b) * (10 : ℝ) ^ ((kK * (16 * N * b)) * 23) :=
                mul_le_mul_of_nonneg_right h3pow (by positivity)
            _ = (10 : ℝ) ^ ((kK * (16 * N * b)) * 23 + 11 * (16 * N * b)) := by
                rw [← pow_mul, ← pow_add, add_comm]
        have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hnum
        exact not_lt_of_ge hle (lt_of_lt_of_le (lt_trans hLo h23) hHi)
      rcases hcases with ⟨h33, hK | hK | hK⟩ | ⟨h13, hK | hK | hK⟩ | ⟨h323, hK | hK⟩
      · exact hkill_abc 33 100 48 15 (by decide) (by decide) h33 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 33 100 96 24 (by decide) (by decide) h33 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 33 100 192 29 (by decide) (by decide) h33 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 13 40 96 7 (by decide) (by decide) h13 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 13 40 192 11 (by decide) (by decide) h13 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 13 40 384 14 (by decide) (by decide) h13 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 323 1000 384 7 (by decide) (by decide) h323 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
      · exact hkill_abc 323 1000 768 8 (by decide) (by decide) h323 (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · -- Non-Euler prime `P₁ ≠ P.p`: unconditionally `P₁ ^ 4 < n`.
    have hP₁_4 : P₁ ^ 4 < 1 * n ^ 1 := by
      simpa only [one_mul, pow_one] using
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p
    exact hkill_uncond (c := 1) (d := 4) (s := 0) (Cu := 1) (by decide)
      (by exact_mod_cast hP₁_4) (by norm_num) (by decide) (by decide)

/-- Pure-`ℕ` Regime III-2a (`e₀ = 2`) abundance inequality `2 * g * min q₀ P₂ < 9 * c`. -/
private theorem regime_iii2a_e0_two_abundance_dw6
    {P₁ P₂ q₀ b' g c : ℕ} (hP₂_17 : 17 ≤ P₂) (hq₀_3 : 3 ≤ q₀) (hP₁_gt : P₂ ^ 2 < P₁)
    (hb'_pos : 0 < b') (hg1 : 1 ≤ g) (hc_eq : c = g * σ 1 (b' ^ 2))
    (hbal : (P₁ + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) =
      2 * (P₁ * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2) :
    2 * g * min q₀ P₂ < 9 * c := by
  set A_num : ℕ := (P₁ + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)
  set A_den : ℕ := P₁ * P₂ ^ 2 * q₀ ^ 4
  have hP₂_pos : 0 < P₂ := by omega
  have hP₁_pos : 0 < P₁ := lt_trans (pow_pos hP₂_pos 2) hP₁_gt
  have hq₀_pos : 0 < q₀ := by omega
  have hA_gt : A_den < A_num :=
    Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self P₁) (by omega)) (by omega)
  have hσ_pos : 0 < σ 1 (b' ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb'_pos.ne')⟩
  have hσ_lt : σ 1 (b' ^ 2) < 2 * b' ^ 2 := by
    have hmul : A_den * σ 1 (b' ^ 2) < A_den * (2 * b' ^ 2) := by
      calc A_den * σ 1 (b' ^ 2) < A_num * σ 1 (b' ^ 2) := Nat.mul_lt_mul_of_pos_right hA_gt hσ_pos
        _ = 2 * A_den * b' ^ 2 := hbal
        _ = A_den * (2 * b' ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hAden_le : A_den ≤ (A_num - A_den) * σ 1 (b' ^ 2) := by
    have h1 : A_den * (2 * b' ^ 2 - σ 1 (b' ^ 2)) = (A_num - A_den) * σ 1 (b' ^ 2) := by
      zify [hσ_lt.le, hA_gt.le]
      have hbal_Z : (A_num : ℤ) * (σ 1 (b' ^ 2) : ℤ) = 2 * (A_den : ℤ) * (b' : ℤ) ^ 2 := by
        exact_mod_cast hbal
      linarith
    calc A_den = A_den * 1 := (mul_one A_den).symm
      _ ≤ A_den * (2 * b' ^ 2 - σ 1 (b' ^ 2)) := Nat.mul_le_mul_left A_den (by omega)
      _ = (A_num - A_den) * σ 1 (b' ^ 2) := h1
  set M : ℕ := min q₀ P₂
  have hM_le_q : M ≤ q₀ := min_le_left q₀ P₂
  have hM_le_P2 : M ≤ P₂ := min_le_right q₀ P₂
  have hgeom_P2 : (P₂ - 1) * (P₂ ^ 2 + P₂ + 1) < P₂ ^ 3 := by
    zify [show 1 ≤ P₂ by omega]
    have h : ((P₂ : ℤ) - 1) * ((P₂ : ℤ) ^ 2 + (P₂ : ℤ) + 1) = (P₂ : ℤ) ^ 3 - 1 := by ring
    linarith
  have hgeom_q : (q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) < q₀ ^ 5 := by
    zify [show 1 ≤ q₀ by omega]
    have h : ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 4 + (q₀ : ℤ) ^ 3 + (q₀ : ℤ) ^ 2 + (q₀ : ℤ) + 1) =
        (q₀ : ℤ) ^ 5 - 1 := by ring
    linarith
  have hcore_mul : (P₂ - 1) * (q₀ - 1) * (A_num - A_den) <
      P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) := by
    have hprod_lt : (P₂ - 1) * (q₀ - 1) * A_num < (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 := by
      calc (P₂ - 1) * (q₀ - 1) * A_num
            = (P₁ + 1) * ((P₂ - 1) * (P₂ ^ 2 + P₂ + 1)) *
                ((q₀ - 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1)) := by dsimp only [A_num]; ring
        _ < (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_left hgeom_P2 (Nat.succ_pos P₁)) hgeom_q
    have hdiff_eq : (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 - (P₂ - 1) * (q₀ - 1) * A_den =
        P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) := by
      have h1 : (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 := by
        have hle1 : (P₂ - 1) * (q₀ - 1) ≤ P₂ * q₀ := Nat.mul_le_mul (by omega) (by omega)
        calc (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ * q₀) * (P₁ * P₂ ^ 2 * q₀ ^ 4) :=
              Nat.mul_le_mul_right A_den hle1
          _ = P₁ * P₂ ^ 3 * q₀ ^ 5 := by ring
          _ ≤ (P₁ + 1) * P₂ ^ 3 * q₀ ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ P₁))
      zify [h1, show 1 ≤ P₂ by omega, show 1 ≤ q₀ by omega, show 1 ≤ P₂ + q₀ by omega]
      dsimp only [A_den]; push_cast; ring
    have hsub_le : (P₂ - 1) * (q₀ - 1) * (A_num - A_den) =
        (P₂ - 1) * (q₀ - 1) * A_num - (P₂ - 1) * (q₀ - 1) * A_den := by
      zify [hA_gt.le, show (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ - 1) * (q₀ - 1) * A_num from
        Nat.mul_le_mul_left _ hA_gt.le]
      ring
    rw [hsub_le, ← hdiff_eq]
    have hle_den : (P₂ - 1) * (q₀ - 1) * A_den ≤ (P₂ - 1) * (q₀ - 1) * A_num :=
      Nat.mul_le_mul_left _ hA_gt.le
    omega
  have h17_ineq : 2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀) < 9 * (P₂ - 1) * (q₀ - 1) * P₁ := by
    have hM_sum : M * (P₂ + q₀ - 1) < 2 * P₂ * q₀ := by
      have h1 : M * P₂ ≤ P₂ * q₀ := by rw [mul_comm P₂ q₀]; exact Nat.mul_le_mul_right P₂ hM_le_q
      have h2 : M * q₀ ≤ P₂ * q₀ := Nat.mul_le_mul_right q₀ hM_le_P2
      have hM_pos : 0 < M := lt_min hq₀_pos hP₂_pos
      have h3 : M * (P₂ + q₀ - 1) + M = M * P₂ + M * q₀ := by
        zify [show 1 ≤ P₂ + q₀ by omega]; ring
      have h4 : 2 * P₂ * q₀ = P₂ * q₀ + P₂ * q₀ := by ring
      omega
    have h17M : 17 * M < P₁ := by
      calc 17 * M ≤ P₂ * P₂ := Nat.mul_le_mul hP₂_17 hM_le_P2
        _ = P₂ ^ 2 := (sq P₂).symm
        _ < P₁ := hP₁_gt
    have h17_lhs : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) < 70 * P₁ * P₂ * q₀ := by
      have ht1 : 34 * P₁ * (M * (P₂ + q₀ - 1)) < 34 * P₁ * (2 * P₂ * q₀) :=
        Nat.mul_lt_mul_of_pos_left hM_sum (by positivity)
      have ht2 : 2 * (17 * M) * (P₂ * q₀) < 2 * P₁ * (P₂ * q₀) :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h17M (by decide))
          (Nat.mul_pos hP₂_pos hq₀_pos)
      have hrew : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) =
          34 * P₁ * (M * (P₂ + q₀ - 1)) + 2 * (17 * M) * (P₂ * q₀) := by ring
      rw [hrew]; linarith
    have h17_rhs : 96 * P₁ * P₂ * q₀ ≤ 17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by
      have h1 : 16 * P₂ ≤ 17 * (P₂ - 1) := by omega
      have h2 : 2 * q₀ ≤ 3 * (q₀ - 1) := by omega
      have h3 : (16 * P₂) * (2 * q₀) ≤ (17 * (P₂ - 1)) * (3 * (q₀ - 1)) := Nat.mul_le_mul h1 h2
      calc 96 * P₁ * P₂ * q₀ = (3 * P₁) * ((16 * P₂) * (2 * q₀)) := by ring
        _ ≤ (3 * P₁) * ((17 * (P₂ - 1)) * (3 * (q₀ - 1))) := Nat.mul_le_mul_left (3 * P₁) h3
        _ = 17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by ring
    have hP₁P₂q_pos : 0 < P₁ * P₂ * q₀ := Nat.mul_pos (Nat.mul_pos hP₁_pos hP₂_pos) hq₀_pos
    have h17_lt : 17 * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) <
        17 * (9 * (P₂ - 1) * (q₀ - 1) * P₁) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h17_lt
  have h2M_diff : 2 * M * (A_num - A_den) < 9 * A_den := by
    have hmul : ((P₂ - 1) * (q₀ - 1)) * (2 * M * (A_num - A_den)) <
        ((P₂ - 1) * (q₀ - 1)) * (9 * A_den) := by
      calc ((P₂ - 1) * (q₀ - 1)) * (2 * M * (A_num - A_den))
            = (2 * M) * ((P₂ - 1) * (q₀ - 1) * (A_num - A_den)) := by ring
        _ < (2 * M) * (P₂ ^ 2 * q₀ ^ 4 * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) :=
            Nat.mul_lt_mul_of_pos_left hcore_mul (Nat.mul_pos (by decide) (lt_min hq₀_pos hP₂_pos))
        _ = (P₂ ^ 2 * q₀ ^ 4) * (2 * M * (P₁ * (P₂ + q₀ - 1) + P₂ * q₀)) := by ring
        _ < (P₂ ^ 2 * q₀ ^ 4) * (9 * (P₂ - 1) * (q₀ - 1) * P₁) :=
            Nat.mul_lt_mul_of_pos_left h17_ineq (Nat.mul_pos (pow_pos hP₂_pos 2) (pow_pos hq₀_pos 4))
        _ = ((P₂ - 1) * (q₀ - 1)) * (9 * A_den) := by dsimp only [A_den]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2M_σ : 2 * M < 9 * σ 1 (b' ^ 2) := by
    have hmul : A_den * (2 * M) < A_den * (9 * σ 1 (b' ^ 2)) := by
      calc A_den * (2 * M) = 2 * M * A_den := by ring
        _ ≤ 2 * M * ((A_num - A_den) * σ 1 (b' ^ 2)) := Nat.mul_le_mul_left _ hAden_le
        _ = (2 * M * (A_num - A_den)) * σ 1 (b' ^ 2) := by ring
        _ < (9 * A_den) * σ 1 (b' ^ 2) := Nat.mul_lt_mul_of_pos_right h2M_diff hσ_pos
        _ = A_den * (9 * σ 1 (b' ^ 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  rw [hc_eq]
  calc 2 * g * M = g * (2 * M) := by ring
    _ < g * (9 * σ 1 (b' ^ 2)) := Nat.mul_lt_mul_of_pos_left h2M_σ hg1
    _ = 9 * (g * σ 1 (b' ^ 2)) := by ring

/-- Master unconditional-vs-`e₀ ≥ 3` reduction for `P₁ * P₂`:
Given `10 ^ 2200 < n` and `n ^ 23 ≤ (P₁ * P₂) ^ 49`, EVERY odd perfect number MUST lie in
`P.α = 1`, `P₁ = P.p`, with Euler generator `q₀` satisfying `3 ≤ P.m.factorization q₀` and
EITHER `P₂ ^ 2 < P₁` OR `P₂ ^ 7 < n`! -/
private theorem top_two_primes_prod_uncond_or_e3_dw6
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hprod49 : n ^ 23 ≤ (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2) ^ 49) :
    let P₁ := nthLargestPrimeFactor n 1
    let P₂ := nthLargestPrimeFactor n 2
    ∃ (P : OddPerfectParams n), P.α = 1 ∧ P₁ = P.p ∧
      ∃ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
        3 ≤ P.m.factorization q₀ ∧ (P₂ ^ 2 < P₁ ∨ P₂ ^ 7 < n) := by
  intro P₁ P₂
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn2200 : 10 ^ 2200 < n := (hORu n hodd hperf).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast hn2200
  have h49_r : (n : ℝ) ^ 23 ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ 49 := by exact_mod_cast hprod49
  have hω7 : 7 ≤ omega n := deng_five_sixths_omega_amplifications.2.2.2.1 hORu n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hP₁_mem, _, _, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, _, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  -- Show `17 ≤ P₂` from `ω(n) ≥ 7` (at least 5 distinct odd primes strictly below `P₂`):
  have hP₂_17 : 17 ≤ P₂ := by
    have h3 : nthLargestPrimeFactor n 3 < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
    have h4 : nthLargestPrimeFactor n 4 < nthLargestPrimeFactor n 3 := hspec.2.2 3 4 (by decide) (by decide) (by omega)
    have h5 : nthLargestPrimeFactor n 5 < nthLargestPrimeFactor n 4 := hspec.2.2 4 5 (by decide) (by decide) (by omega)
    have h6 : nthLargestPrimeFactor n 6 < nthLargestPrimeFactor n 5 := hspec.2.2 5 6 (by decide) (by decide) (by omega)
    have h7 : nthLargestPrimeFactor n 7 < nthLargestPrimeFactor n 6 := hspec.2.2 6 7 (by decide) (by decide) (by omega)
    have hp7 : 3 ≤ nthLargestPrimeFactor n 7 := (hspec.2.1 7 (by decide) (by omega)).2.2.2.1
    have ho6 : Odd (nthLargestPrimeFactor n 6) := (hspec.2.1 6 (by decide) (by omega)).2.2.1
    have ho5 : Odd (nthLargestPrimeFactor n 5) := (hspec.2.1 5 (by decide) (by omega)).2.2.1
    have ho4 : Odd (nthLargestPrimeFactor n 4) := (hspec.2.1 4 (by decide) (by omega)).2.2.1
    have ho3 : Odd (nthLargestPrimeFactor n 3) := (hspec.2.1 3 (by decide) (by omega)).2.2.1
    have ho2 : Odd P₂ := (hspec.2.1 2 (by decide) (by omega)).2.2.1
    have hpr4 : (nthLargestPrimeFactor n 4).Prime := (hspec.2.1 4 (by decide) (by omega)).2.1
    have hpr3 : (nthLargestPrimeFactor n 3).Prime := (hspec.2.1 3 (by decide) (by omega)).2.1
    rcases ho6 with ⟨k6, hk6⟩; rcases ho5 with ⟨k5, hk5⟩; rcases ho4 with ⟨k4, hk4⟩
    rcases ho3 with ⟨k3, hk3⟩; rcases ho2 with ⟨k2, hk2⟩
    have h9_ne : nthLargestPrimeFactor n 4 ≠ 9 := fun heq ↦ absurd (heq ▸ hpr4) (by decide)
    have h15_ne : nthLargestPrimeFactor n 3 ≠ 15 := fun heq ↦ absurd (heq ▸ hpr3) (by decide)
    have h9_ne5 : nthLargestPrimeFactor n 5 ≠ 9 := fun heq ↦
      absurd (heq ▸ (hspec.2.1 5 (by decide) (by omega)).2.1) (by decide)
    have h15_ne2 : P₂ ≠ 15 := fun heq ↦ absurd (by change (nthLargestPrimeFactor n 2).Prime at hP₂_pr; rwa [show nthLargestPrimeFactor n 2 = 15 from heq] at hP₂_pr) (by decide)
    omega
  -- Helper: kill any unconditional bound `(P₁ * P₂) ^ d < Cu * n ^ c` with `Cu ≤ 10 ^ s` and `49 * c < 23 * d`
  have hkill_prod : ∀ {c d s : ℕ} {Cu : ℝ}, 0 < d →
      ((P₁ * P₂ : ℕ) : ℝ) ^ d < Cu * (n : ℝ) ^ c →
      Cu ≤ (10 : ℝ) ^ s → 49 * c < 23 * d → 49 * s ≤ 2200 * (23 * d - 49 * c) → False := by
    intro c d s Cu hd hlt hCu hgap hnum
    have hL : (n : ℝ) ^ (23 * d) ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ (49 * d) := by
      have h := pow_le_pow_left₀ (by positivity) h49_r d
      rwa [← pow_mul, ← pow_mul] at h
    have hR : ((P₁ * P₂ : ℕ) : ℝ) ^ (49 * d) < (10 : ℝ) ^ (49 * s) * (n : ℝ) ^ (49 * c) := by
      have h1 : ((P₁ * P₂ : ℕ) : ℝ) ^ d < (10 : ℝ) ^ s * (n : ℝ) ^ c :=
        lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_right hCu (by positivity))
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 49 ≠ 0)
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 49, mul_comm s 49, mul_comm c 49] at h2
      exact h2
    have hsplit : (n : ℝ) ^ (23 * d) = (n : ℝ) ^ (23 * d - 49 * c) * (n : ℝ) ^ (49 * c) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hL
    have hn_lt : (n : ℝ) ^ (23 * d - 49 * c) < (10 : ℝ) ^ (49 * s) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
    have hn_gt_pow : (10 : ℝ) ^ (2200 * (23 * d - 49 * c)) < (n : ℝ) ^ (23 * d - 49 * c) := by
      have h := pow_lt_pow_left₀ hn_gt (by positivity) (by omega : 23 * d - 49 * c ≠ 0)
      rwa [← pow_mul] at h
    exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hnum) (lt_trans hn_gt_pow hn_lt)
  have hP₁_cube : P₁ ^ 3 < 3 * n := prime_factor_cube_lt_three_mul n hodd hperf hP₁_mem
  have hP₂_11 : P₂ ^ 11 < 1000 * n ^ 2 := odd_perfect_second_prime_pow_eleven_lt n hodd hperf
  have hkill_of_sq4 : P₁ ^ 2 * P₂ ^ 4 < 2 * n → False := fun hsq4 ↦ by
    have hpow12 : (P₁ * P₂) ^ 12 < 72 * n ^ 5 := by
      have h3 := Nat.pow_lt_pow_left hsq4 (by decide : 3 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hP₁_cube (by decide : 2 ≠ 0)
      calc (P₁ * P₂) ^ 12 = (P₁ ^ 2 * P₂ ^ 4) ^ 3 * (P₁ ^ 3) ^ 2 := by ring
        _ < (2 * n) ^ 3 * (3 * n) ^ 2 := Nat.mul_lt_mul_of_lt_of_lt h3 h2
        _ = 72 * n ^ 5 := by ring
    exact hkill_prod (c := 5) (d := 12) (s := 2) (Cu := 72) (by decide)
      (by exact_mod_cast hpow12) (by norm_num) (by decide) (by decide)
  by_cases hP₁_p : P₁ = P.p
  · by_cases hα5 : 5 ≤ P.α
    · exfalso
      have hP₁_5 : P₁ ^ 5 < 2 * n := by
        rw [hP₁_p]
        have hp5_le : P.p ^ 5 ≤ n := by
          conv_rhs => rw [P.hn_eq]
          exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
            (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_dw6 P) 2))
        have := hperf.2; omega
      have hpow55 : (P₁ * P₂) ^ 55 < (2 ^ 11 * 1000 ^ 5) * n ^ 21 := by
        have h1 := Nat.pow_lt_pow_left hP₁_5 (by decide : 11 ≠ 0)
        have h2 := Nat.pow_lt_pow_left hP₂_11 (by decide : 5 ≠ 0)
        calc (P₁ * P₂) ^ 55 = (P₁ ^ 5) ^ 11 * (P₂ ^ 11) ^ 5 := by ring
          _ < (2 * n) ^ 11 * (1000 * n ^ 2) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = (2 ^ 11 * 1000 ^ 5) * n ^ 21 := by ring
      exact hkill_prod (c := 21) (d := 55) (s := 19) (Cu := (2 : ℝ) ^ 11 * 1000 ^ 5) (by decide)
        (by exact_mod_cast hpow55) (by norm_num) (by decide) (by decide)
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      have hm_pos : 0 < P.m := m_pos_dw6 P
      have hP₂_m : P₂ ∈ P.m.primeFactors := by
        have hpf := (omega_and_radical_eq_of_params n P).1
        rw [hpf, Finset.mem_insert] at hP₂_mem
        exact hP₂_mem.resolve_left (by omega)
      have he2_ge1 : 1 ≤ P.m.factorization P₂ :=
        (hP₂_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hP₂_m)
      have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
        rw [sigma_one_apply]
        exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
          ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hm_pos.ne')⟩
      have hσm_lt : σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
        have hσn : σ 1 n = 2 * n := by
          have hdiv := hperf.1
          have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
            rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          change σ 1 (P.p ^ P.α * P.m ^ 2) = _
          rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
            sigma_prime_pow_one_eq_dw6 P.hp_prime]
        have h2n : 2 * n = P.p * (2 * P.m ^ 2) := by
          conv_lhs => rw [P.hn_eq]
          change 2 * (P.p ^ P.α * P.m ^ 2) = _
          rw [hα1, pow_one]; ring
        have hmul : P.p * σ 1 (P.m ^ 2) < P.p * (2 * P.m ^ 2) := by
          calc P.p * σ 1 (P.m ^ 2) < (P.p + 1) * σ 1 (P.m ^ 2) :=
                Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self P.p) hσm_pos
            _ = σ 1 n := hmul_σ.symm
            _ = 2 * n := hσn
            _ = P.p * (2 * P.m ^ 2) := h2n
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hP₁_dvd_σm : P.p ∣ σ 1 (P.m ^ 2) := by
        have h := P.hsigma_m; rw [hα1, pow_one] at h; exact ⟨P.s * P.u ^ 2, by rw [h]; ring⟩
      rcases (by omega : 2 ≤ P.m.factorization P₂ ∨ P.m.factorization P₂ = 1) with he2_ge2 | he2_eq1
      · set e₂ := P.m.factorization P₂
        set b := P.m / P₂ ^ e₂
        have hP₂e_dvd : P₂ ^ e₂ ∣ P.m := Nat.ordProj_dvd P.m P₂
        have hm_eq : P.m = P₂ ^ e₂ * b := (Nat.mul_div_cancel' hP₂e_dvd).symm
        have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos hP₂e_dvd) (pow_pos hP₂_pr.pos e₂)
        have hcop_P2b : Nat.Coprime P₂ b := by
          refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
          have h1 : P₂ ^ (e₂ + 1) ∣ P.m := by rw [hm_eq, pow_succ]; exact mul_dvd_mul_left _ hd
          have hle : e₂ + 1 ≤ e₂ := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h1; omega
        have hσ_split : σ 1 (P.m ^ 2) = σ 1 (P₂ ^ (2 * e₂)) * σ 1 (b ^ 2) := by
          rw [hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2,
            isMultiplicative_sigma.map_mul_of_coprime ((hcop_P2b.pow_left (2 * e₂)).pow_right 2)]
        have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
          have hσb_pos : 0 < σ 1 (b ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
          have hmul : P₂ ^ (2 * e₂) * σ 1 (b ^ 2) < P₂ ^ (2 * e₂) * (2 * b ^ 2) := by
            calc P₂ ^ (2 * e₂) * σ 1 (b ^ 2) < σ 1 (P₂ ^ (2 * e₂)) * σ 1 (b ^ 2) :=
                  Nat.mul_lt_mul_of_pos_right (prime_pow_lt_sigma_dw6 hP₂_pr (by omega)) hσb_pos
              _ = σ 1 (P.m ^ 2) := hσ_split.symm
              _ < 2 * P.m ^ 2 := hσm_lt
              _ = P₂ ^ (2 * e₂) * (2 * b ^ 2) := by rw [hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        by_cases hp_dvd_P2 : P.p ∣ σ 1 (P₂ ^ (2 * e₂))
        · rcases (by omega : e₂ = 2 ∨ 3 ≤ e₂) with he2_2 | he2_3
          · exfalso
            have he2_2' : P.m.factorization P₂ = 2 := he2_2
            have hσ4 : σ 1 (P₂ ^ (2 * P.m.factorization P₂)) = P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := by
              rw [he2_2']; exact sigma_prime_pow_four_eq_dw6 hP₂_pr
            have hp_dvd4 : P.p ∣ P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := hσ4 ▸ hp_dvd_P2
            obtain ⟨hf_le1, hf1_imp, _⟩ :=
              alpha_one_e0_two_unconditional_subcubic_atlas hodd hperf P hα1 hP₂_m he2_2' hp_dvd4
            obtain ⟨_, _, _, _, _, _, _, hσq_raw, hk1_raw, _, hcop_qk_raw,
              _, _, hd_eq_raw, hm2_hd, h2n_raw⟩ :=
              alpha_one_euler_gen_of_prime hodd hperf P hα1 hP₂_m hp_dvd_P2
            set h := (P.p + 1) / 2
            have hh_pos : 0 < h := by have := P.hp_prime.two_le; dsimp only [h]; omega
            set g := (P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1) / P.p
            have hgp : g * P.p = P₂ ^ 4 + P₂ ^ 3 + P₂ ^ 2 + P₂ + 1 := by
              have h1 := hσq_raw; rw [hσ4] at h1; exact h1.symm
            have hg1 : 1 ≤ g := by dsimp only [g]; rw [← hσ4]; exact hk1_raw
            have hcop_P2g : Nat.Coprime P₂ g := by dsimp only [g]; rw [← hσ4]; exact hcop_qk_raw
            have hd_eq : P.index = g * σ 1 (b ^ 2) := by
              dsimp only [g, b]; rw [← hσ4]; exact hd_eq_raw
            have h2n_eq : 2 * n = P.p * (P.p + 1) * g * σ 1 (b ^ 2) := by
              dsimp only [g, b]; rw [← hσ4]; exact h2n_raw
            rcases (by omega : h.factorization P₂ = 1 ∨ h.factorization P₂ = 0) with hf1 | hf0
            · have hp10 : P₁ ^ 10 < 8 * n ^ 3 := by
                rw [hP₁_p]; have h1 := hf1_imp hf1; rwa [show (2 * n) ^ 3 = 8 * n ^ 3 by ring] at h1
              have hP₂_8 : P₂ ^ 8 < 2 * n := by
                have hf1' : h.factorization P₂ = 1 := hf1
                have hP2_dvd_h : P₂ ∣ h :=
                  (hP₂_pr.dvd_iff_one_le_factorization hh_pos.ne').mpr (hf1'.symm ▸ le_rfl)
                have hP22_ndvd_h : ¬ (P₂ ^ 2 ∣ h) := fun hd ↦ by
                  have hle : 2 ≤ h.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hd
                  omega
                obtain ⟨h', hh'⟩ := hP2_dvd_h
                have hnd : ¬ (P₂ ∣ h') := fun hd ↦ hP22_ndvd_h (by rw [hh', sq]; exact mul_dvd_mul_left P₂ hd)
                have h4 : P₂ ^ 4 ∣ h * P.index := by rw [← hm2_hd, hm_eq, he2_2]; exact ⟨b ^ 2, by ring⟩
                have hP23_dvd_d : P₂ ^ 3 ∣ P.index := by
                  have h1 : P₂ * P₂ ^ 3 ∣ P₂ * (h' * P.index) := by
                    rw [show P₂ * P₂ ^ 3 = P₂ ^ 4 by ring, ← mul_assoc, ← hh']; exact h4
                  exact ((hP₂_pr.coprime_iff_not_dvd.mpr hnd).pow_left 3).dvd_of_dvd_mul_left
                    ((Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1)
                have hP23g_le : P₂ ^ 3 * g ≤ P.index :=
                  Nat.le_of_dvd (Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2))
                    ((hcop_P2g.pow_left 3).mul_dvd_of_dvd_of_dvd hP23_dvd_d ⟨_, hd_eq⟩)
                have h2n_d : 2 * n = P.p * (P.p + 1) * P.index := by rw [hd_eq, ← mul_assoc]; exact h2n_eq
                rw [h2n_d]
                calc P₂ ^ 8 = P₂ * P₂ ^ 4 * P₂ ^ 3 := by ring
                  _ < P.p * (g * P.p) * P₂ ^ 3 :=
                      Nat.mul_lt_mul_of_pos_right
                        (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by rw [hgp]; omega)) (pow_pos hP₂_pr.pos 3)
                  _ = P.p * P.p * (P₂ ^ 3 * g) := by ring
                  _ < P.p * (P.p + 1) * (P₂ ^ 3 * g) :=
                      Nat.mul_lt_mul_of_pos_right
                        (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos)
                        (Nat.mul_pos (pow_pos hP₂_pr.pos 3) hg1)
                  _ ≤ P.p * (P.p + 1) * P.index := Nat.mul_le_mul_left _ hP23g_le
              have hpow40 : (P₁ * P₂) ^ 40 < (8 ^ 4 * 2 ^ 5) * n ^ 17 := by
                have h1 := Nat.pow_lt_pow_left hp10 (by decide : 4 ≠ 0)
                have h2 := Nat.pow_lt_pow_left hP₂_8 (by decide : 5 ≠ 0)
                calc (P₁ * P₂) ^ 40 = (P₁ ^ 10) ^ 4 * (P₂ ^ 8) ^ 5 := by ring
                  _ < (8 * n ^ 3) ^ 4 * (2 * n) ^ 5 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
                  _ = (8 ^ 4 * 2 ^ 5) * n ^ 17 := by ring
              exact hkill_prod (c := 17) (d := 40) (s := 6) (Cu := (8 : ℝ) ^ 4 * 2 ^ 5) (by decide)
                (by exact_mod_cast hpow40) (by norm_num) (by decide) (by decide)
            · have hP2_ndvd_h : ¬ (P₂ ∣ h) := fun hd ↦ by
                have hle : 1 ≤ h.factorization P₂ := (hP₂_pr.dvd_iff_one_le_factorization hh_pos.ne').mp hd
                omega
              have hP24_dvd_σb : P₂ ^ 4 ∣ σ 1 (b ^ 2) := by
                have h1 : P₂ ^ 4 ∣ h * (g * σ 1 (b ^ 2)) := by
                  rw [← hd_eq, ← hm2_hd, hm_eq, he2_2]; exact ⟨b ^ 2, by ring⟩
                exact (((hP₂_pr.coprime_iff_not_dvd.mpr hP2_ndvd_h).mul_right hcop_P2g).pow_left 4).dvd_of_dvd_mul_left
                  (by convert h1 using 1; ring)
              have hσb_pos : 0 < σ 1 (b ^ 2) := by
                rw [sigma_one_apply]
                exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
                  ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
              have hσb_ge : P₂ ^ 4 ≤ σ 1 (b ^ 2) := Nat.le_of_dvd hσb_pos hP24_dvd_σb
              exact hkill_of_sq4 (by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 4 = P.p * P.p * 1 * P₂ ^ 4 := by ring
                  _ < P.p * (P.p + 1) * g * σ 1 (b ^ 2) :=
                      Nat.mul_lt_mul_of_lt_of_le
                        (Nat.mul_lt_mul_of_lt_of_le
                          (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) P.hp_prime.pos) hg1 hg1)
                        hσb_ge hσb_pos)
          · -- Subcase 3A-ii: `3 ≤ e₂` and `P.p ∣ σ 1 (P₂ ^ (2 * e₂))`, hence `P₂ ^ 7 < n`!
            have hP₂_7 : P₂ ^ 7 < n := by
              have h2e : 6 ≤ 2 * e₂ := by omega
              calc P₂ ^ 7 = P₂ * P₂ ^ 6 * 1 := by ring
                _ < P.p * P₂ ^ (2 * e₂) * b ^ 2 :=
                    Nat.mul_lt_mul_of_lt_of_le
                      (Nat.mul_lt_mul_of_lt_of_le (by omega)
                        (Nat.pow_le_pow_right hP₂_pr.pos h2e) (pow_pos hP₂_pr.pos (2 * e₂)))
                      (pow_pos hb_pos 2) (pow_pos hb_pos 2)
                _ = P.p ^ P.α * P.m ^ 2 := by rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
                _ = n := P.hn_eq.symm
            exact ⟨P, hα1, hP₁_p, P₂, hP₂_m, hp_dvd_P2, he2_3, Or.inr hP₂_7⟩
        · exfalso
          have hp_dvd_σb : P.p ∣ σ 1 (b ^ 2) := by
            rw [hσ_split] at hP₁_dvd_σm
            exact (P.hp_prime.dvd_mul.mp hP₁_dvd_σm).resolve_left hp_dvd_P2
          have hσb_pos : 0 < σ 1 (b ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
          have hp_lt_2b2 : P.p < 2 * b ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hp_dvd_σb) hσb_lt
          exact hkill_of_sq4 (by
            rw [hP₁_p]
            calc P.p ^ 2 * P₂ ^ 4 = P.p * P₂ ^ 4 * P.p := by ring
              _ < P.p * P₂ ^ (2 * e₂) * (2 * b ^ 2) :=
                  Nat.mul_lt_mul_of_le_of_lt
                    (Nat.mul_le_mul_left P.p (Nat.pow_le_pow_right hP₂_pr.pos (by omega)))
                    hp_lt_2b2 (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos (2 * e₂)))
              _ = 2 * (P.p ^ P.α * P.m ^ 2) := by rw [hα1, pow_one, hm_eq, mul_pow, ← pow_mul, mul_comm e₂ 2]; ring
              _ = 2 * n := by conv_rhs => rw [P.hn_eq])
      · -- Subcase 3B: `P.m.factorization P₂ = 1`.
        by_cases hIII1 : P.p ∣ P₂ ^ 2 + P₂ + 1
        · exfalso
          have h13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
            hodd hperf P hα1 hP₂_m he2_eq1 hIII1).2.2.2.1
          rw [← hP₁_p] at h13
          exact hkill_prod (c := 6) (d := 13) (s := 5) (Cu := 38095) (by decide)
            (by exact_mod_cast h13) (by norm_num) (by decide) (by decide)
        · set h := (P.p + 1) / 2
          have hh_pos : 0 < h := by have := P.hp_prime.two_le; dsimp only [h]; omega
          have h2h : 2 * h = P.p + 1 := by
            have hodd_p : Odd P.p := by have := P.hp4; rw [Nat.odd_iff]; omega
            rcases hodd_p with ⟨u, hu⟩; dsimp only [h]; omega
          set b := P.m / P₂
          have hm_eq : P.m = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
          have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_pr.pos
          have hcop_P2b : Nat.Coprime P₂ b := by
            refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
            have h2 : P₂ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₂ hd
            have hle : 2 ≤ P.m.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
            omega
          have hσ_split : σ 1 (P.m ^ 2) = (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by
            rw [hm_eq, mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hcop_P2b.pow 2 2),
              sigma_prime_pow_two_eq_dw6 hP₂_pr]
          have hP₁_dvd_σb : P.p ∣ σ 1 (b ^ 2) := by
            rw [hσ_split] at hP₁_dvd_σm
            exact (P.hp_prime.dvd_mul.mp hP₁_dvd_σm).resolve_left hIII1
          have hσb_pos : 0 < σ 1 (b ^ 2) := by
            rw [sigma_one_apply]
            exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
              ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hb_pos.ne')⟩
          have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
            have hmul : P₂ ^ 2 * σ 1 (b ^ 2) < P₂ ^ 2 * (2 * b ^ 2) := by
              calc P₂ ^ 2 * σ 1 (b ^ 2) < (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) :=
                    Nat.mul_lt_mul_of_pos_right (by omega) hσb_pos
                _ = σ 1 (P.m ^ 2) := hσ_split.symm
                _ < 2 * P.m ^ 2 := hσm_lt
                _ = P₂ ^ 2 * (2 * b ^ 2) := by rw [hm_eq]; ring
            exact Nat.lt_of_mul_lt_mul_left hmul
          have hσn : σ 1 n = 2 * n := by
            have hdiv := hperf.1
            have hsum : σ 1 n = (∑ d ∈ n.properDivisors, d) + n := by
              rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
            omega
          have hbal : h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P.p * P₂ ^ 2 * b ^ 2 := by
            have hmul_σ : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
              conv_lhs => rw [P.hn_eq]
              change σ 1 (P.p ^ P.α * P.m ^ 2) = _
              rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
                sigma_prime_pow_one_eq_dw6 P.hp_prime]
            have h2n : 2 * n = 2 * (P.p * P₂ ^ 2 * b ^ 2) := by
              conv_lhs => rw [P.hn_eq]
              change 2 * (P.p ^ P.α * P.m ^ 2) = _
              rw [hα1, pow_one, hm_eq]; ring
            have hmul2 : 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = 2 * (P.p * P₂ ^ 2 * b ^ 2) := by
              calc 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                    = (2 * h) * ((P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) := by ring
                _ = (P.p + 1) * σ 1 (P.m ^ 2) := by rw [h2h, hσ_split]
                _ = σ 1 n := hmul_σ.symm
                _ = 2 * n := hσn
                _ = 2 * (P.p * P₂ ^ 2 * b ^ 2) := h2n
            exact Nat.mul_left_cancel (by decide) hmul2
          have h2n_eq : 2 * n = P.p * P₂ ^ 2 * (2 * b ^ 2) := by
            conv_lhs => rw [P.hn_eq]
            change 2 * (P.p ^ P.α * P.m ^ 2) = _
            rw [hα1, pow_one, hm_eq]; ring
          by_cases hP₂2_h : P₂ ^ 2 ∣ h
          · -- Regime III-2a: `P₂ ^ 2 ∣ h` ⇒ `P₂ ^ 2 < P₁`.
            have hP₁_gt_P₂2 : P₂ ^ 2 < P.p := by
              have hle := Nat.le_of_dvd hh_pos hP₂2_h
              have hsq : 289 ≤ P₂ ^ 2 := le_trans (by decide) (Nat.pow_le_pow_left hP₂_17 2)
              omega
            obtain ⟨q₀, hq₀_m, hp_dvd_q₀, _⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
            have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
            have he₀_ge1 : 1 ≤ P.m.factorization q₀ :=
              (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀_m)
            have hq₀_ne_P2 : q₀ ≠ P₂ := fun heq ↦ by
              rw [heq, he2_eq1, mul_one, sigma_prime_pow_two_eq_dw6 hP₂_pr] at hp_dvd_q₀
              exact hIII1 hp_dvd_q₀
            rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨
                3 ≤ P.m.factorization q₀) with he₀_1 | he₀_2 | he₀_3
            · exfalso
              have hσq2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) = q₀ ^ 2 + q₀ + 1 := by
                rw [he₀_1, mul_one]; exact sigma_prime_pow_two_eq_dw6 hq₀_pr
              have hp13 := (alpha_one_e1_unconditional_four_thirteenths_and_six_thirteenths
                hodd hperf P hα1 hq₀_m he₀_1 (hσq2 ▸ hp_dvd_q₀)).1
              have hpow26 : (P₁ * P₂) ^ 26 < 6561 ^ 3 * n ^ 12 := by
                rw [hP₁_p]
                have h39 : P.p ^ 39 < 6561 ^ 3 * n ^ 12 := by
                  have h1 := Nat.pow_lt_pow_left hp13 (by decide : 3 ≠ 0)
                  have hlhs : (P.p ^ 13) ^ 3 = P.p ^ 39 := by ring
                  have hrhs : (6561 * n ^ 4) ^ 3 = 6561 ^ 3 * n ^ 12 := by ring
                  rwa [hlhs, hrhs] at h1
                have hP₂_26 : P₂ ^ 26 < P.p ^ 13 := by
                  have h1 := Nat.pow_lt_pow_left hP₁_gt_P₂2 (by decide : 13 ≠ 0)
                  have hlhs : (P₂ ^ 2) ^ 13 = P₂ ^ 26 := by ring
                  rwa [hlhs] at h1
                calc (P.p * P₂) ^ 26 = P.p ^ 26 * P₂ ^ 26 := by ring
                  _ < P.p ^ 26 * P.p ^ 13 := Nat.mul_lt_mul_of_pos_left hP₂_26 (pow_pos P.hp_prime.pos 26)
                  _ = P.p ^ 39 := by ring
                  _ < 6561 ^ 3 * n ^ 12 := h39
              exact hkill_prod (c := 12) (d := 26) (s := 12) (Cu := (6561 : ℝ) ^ 3) (by decide)
                (by exact_mod_cast hpow26) (by norm_num) (by decide) (by decide)
            · exfalso
              have hq₀_odd : Odd q₀ := hodd.of_dvd_nat (by
                conv_rhs => rw [P.hn_eq]
                exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _)
              have hq₀_3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
              have hP2_fac0 : P₂.factorization q₀ = 0 :=
                Nat.factorization_eq_zero_of_not_dvd fun hd ↦
                  hq₀_ne_P2 ((Nat.prime_dvd_prime_iff_eq hq₀_pr hP₂_pr).mp hd)
              have hb_fac_q : b.factorization q₀ = 2 := by
                have h1 := congrArg (fun x ↦ x.factorization q₀) hm_eq
                rw [Nat.factorization_mul hP₂_pr.ne_zero hb_pos.ne', add_apply, hP2_fac0, zero_add] at h1
                omega
              have hq2_dvd_b : q₀ ^ 2 ∣ b := (hq₀_pr.pow_dvd_iff_le_factorization hb_pos.ne').mpr (by omega)
              set b' := b / q₀ ^ 2
              have hb_eq : b = q₀ ^ 2 * b' := (Nat.mul_div_cancel' hq2_dvd_b).symm
              have hb'_pos : 0 < b' := Nat.div_pos (Nat.le_of_dvd hb_pos hq2_dvd_b) (pow_pos hq₀_pr.pos 2)
              have hcop_qb' : Nat.Coprime q₀ b' := by
                refine hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
                have h3 : q₀ ^ 3 ∣ b := by rw [hb_eq, show q₀ ^ 3 = q₀ ^ 2 * q₀ by ring]; exact mul_dvd_mul_left _ hd
                have hle := (hq₀_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h3; omega
              have hσq4 : σ 1 (q₀ ^ 4) = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := sigma_prime_pow_four_eq_dw6 hq₀_pr
              have hp_dvd4 : P.p ∣ q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := by
                rw [he₀_2] at hp_dvd_q₀; simpa only [hσq4] using hp_dvd_q₀
              set g := (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) / P.p
              have hgp : g * P.p = q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1 := Nat.div_mul_cancel hp_dvd4
              have hg1 : 1 ≤ g := by
                rcases Nat.eq_zero_or_pos g with h0 | hp
                · rw [h0, zero_mul] at hgp; omega
                · exact hp
              have h2gp_lt : 2 * g * P.p < 3 * q₀ ^ 4 := by
                rw [mul_assoc, hgp]
                obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hq₀_3
                have hid : (3 + y) ^ 4 = 2 * ((3 + y) ^ 3 + (3 + y) ^ 2 + (3 + y) + 1) +
                    (y ^ 4 + 10 * y ^ 3 + 34 * y ^ 2 + 40 * y + 1) := by ring
                omega
              have hσb_split : σ 1 (b ^ 2) = (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) := by
                rw [hb_eq, mul_pow, show (q₀ ^ 2) ^ 2 = q₀ ^ 4 by ring,
                  isMultiplicative_sigma.map_mul_of_coprime ((hcop_qb'.pow_left 4).pow_right 2), hσq4]
              set c := σ 1 (b ^ 2) / P.p
              have hc_eq : c = g * σ 1 (b' ^ 2) := by
                have hmul : c * P.p = (g * σ 1 (b' ^ 2)) * P.p := by
                  calc c * P.p = σ 1 (b ^ 2) := Nat.div_mul_cancel hP₁_dvd_σb
                    _ = (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) := hσb_split
                    _ = (g * P.p) * σ 1 (b' ^ 2) := by rw [hgp]
                    _ = (g * σ 1 (b' ^ 2)) * P.p := by ring
                exact Nat.mul_right_cancel P.hp_prime.pos hmul
              have hbal_full : (P.p + 1) * (P₂ ^ 2 + P₂ + 1) * (q₀ ^ 4 + q₀ ^ 3 + q₀ ^ 2 + q₀ + 1) * σ 1 (b' ^ 2) =
                  2 * (P.p * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2 := by
                have h1 : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
                  conv_lhs => rw [P.hn_eq]
                  change σ 1 (P.p ^ P.α * P.m ^ 2) = _
                  rw [hα1, pow_one, isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
                    sigma_prime_pow_one_eq_dw6 P.hp_prime]
                have h2 : 2 * n = 2 * (P.p * P₂ ^ 2 * q₀ ^ 4) * b' ^ 2 := by
                  conv_lhs => rw [P.hn_eq]
                  change 2 * (P.p ^ P.α * P.m ^ 2) = _
                  rw [hα1, pow_one, hm_eq, hb_eq]; ring
                rw [← h2, ← hσn, h1, hσ_split, hσb_split]; ring
              have habund : 2 * g * min q₀ P₂ < 9 * c :=
                regime_iii2a_e0_two_abundance_dw6 hP₂_17 hq₀_3 hP₁_gt_P₂2 hb'_pos hg1 hc_eq hbal_full
              have hcp2 : c * P.p ^ 2 * P₂ ^ 2 < 2 * n := by
                calc c * P.p ^ 2 * P₂ ^ 2 = P.p * P₂ ^ 2 * (c * P.p) := by ring
                  _ = P.p * P₂ ^ 2 * σ 1 (b ^ 2) := by rw [Nat.div_mul_cancel hP₁_dvd_σb]
                  _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2))
                  _ = 2 * n := h2n_eq.symm
              rcases le_or_gt P₂ q₀ with hP₂_le_q | hq_lt_P₂
              · rw [min_eq_right hP₂_le_q] at habund
                have h2P₂ : 2 * P₂ < 9 * c :=
                  lt_of_le_of_lt (by calc 2 * P₂ = 2 * 1 * P₂ := by ring
                    _ ≤ 2 * g * P₂ := Nat.mul_le_mul_right P₂ (Nat.mul_le_mul_left 2 hg1)) habund
                have hbase : P.p ^ 2 * P₂ ^ 3 < 9 * n := by
                  have hmul : 2 * (P.p ^ 2 * P₂ ^ 3) < 2 * (9 * n) := by
                    calc 2 * (P.p ^ 2 * P₂ ^ 3) = (2 * P₂) * (P.p ^ 2 * P₂ ^ 2) := by ring
                      _ < (9 * c) * (P.p ^ 2 * P₂ ^ 2) :=
                          Nat.mul_lt_mul_of_pos_right h2P₂ (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 2))
                      _ = 9 * (c * P.p ^ 2 * P₂ ^ 2) := by ring
                      _ < 9 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcp2 (by decide)
                      _ = 2 * (9 * n) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                have hpow9 : (P₁ * P₂) ^ 9 < 2187 * n ^ 4 := by
                  rw [hP₁_p]
                  have h3 := Nat.pow_lt_pow_left hbase (by decide : 3 ≠ 0)
                  calc (P.p * P₂) ^ 9 = (P.p ^ 2 * P₂ ^ 3) ^ 3 * P.p ^ 3 := by ring
                    _ < (9 * n) ^ 3 * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3 (hP₁_p ▸ hP₁_cube)
                    _ = 2187 * n ^ 4 := by ring
                exact hkill_prod (c := 4) (d := 9) (s := 4) (Cu := 2187) (by decide)
                  (by exact_mod_cast hpow9) (by norm_num) (by decide) (by decide)
              · rw [min_eq_left hq_lt_P₂.le] at habund
                have hbase : g * q₀ * P.p ^ 2 * P₂ ^ 2 < 9 * n := by
                  have hmul : 2 * (g * q₀ * P.p ^ 2 * P₂ ^ 2) < 2 * (9 * n) := by
                    calc 2 * (g * q₀ * P.p ^ 2 * P₂ ^ 2) = (2 * g * q₀) * (P.p ^ 2 * P₂ ^ 2) := by ring
                      _ < (9 * c) * (P.p ^ 2 * P₂ ^ 2) :=
                          Nat.mul_lt_mul_of_pos_right habund (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (pow_pos hP₂_pr.pos 2))
                      _ = 9 * (c * P.p ^ 2 * P₂ ^ 2) := by ring
                      _ < 9 * (2 * n) := Nat.mul_lt_mul_of_pos_left hcp2 (by decide)
                      _ = 2 * (9 * n) := by ring
                  exact Nat.lt_of_mul_lt_mul_left hmul
                have hbase4 : g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8 < 6561 * n ^ 4 := by
                  have h1 := Nat.pow_lt_pow_left hbase (by decide : 4 ≠ 0)
                  have hlhs : (g * q₀ * P.p ^ 2 * P₂ ^ 2) ^ 4 = g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8 := by ring
                  have hrhs : (9 * n) ^ 4 = 6561 * n ^ 4 := by ring
                  rwa [hlhs, hrhs] at h1
                have h2p9 : 2 * P.p ^ 9 * P₂ ^ 8 < 19683 * n ^ 4 := by
                  calc 2 * P.p ^ 9 * P₂ ^ 8 = 2 * 1 * P.p ^ 9 * P₂ ^ 8 := by ring
                    _ ≤ 2 * g ^ 5 * P.p ^ 9 * P₂ ^ 8 :=
                        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.one_le_pow 5 g hg1)))
                    _ = (2 * g * P.p) * (g ^ 4 * P.p ^ 8 * P₂ ^ 8) := by ring
                    _ < (3 * q₀ ^ 4) * (g ^ 4 * P.p ^ 8 * P₂ ^ 8) :=
                        Nat.mul_lt_mul_of_pos_right h2gp_lt
                          (Nat.mul_pos (Nat.mul_pos (pow_pos hg1 4) (pow_pos P.hp_prime.pos 8)) (pow_pos hP₂_pr.pos 8))
                    _ = 3 * (g ^ 4 * q₀ ^ 4 * P.p ^ 8 * P₂ ^ 8) := by ring
                    _ < 3 * (6561 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hbase4 (by decide)
                    _ = 19683 * n ^ 4 := by ring
                have hpow26 : (P₁ * P₂) ^ 26 < 19683 ^ 3 * n ^ 12 := by
                  rw [hP₁_p]
                  have h3 := Nat.pow_lt_pow_left h2p9 (by decide : 3 ≠ 0)
                  have h1 : 8 * (P.p * P₂) ^ 26 < 19683 ^ 3 * n ^ 12 := by
                    calc 8 * (P.p * P₂) ^ 26 = (8 * P.p ^ 26 * P₂ ^ 24) * P₂ ^ 2 := by ring
                      _ < (8 * P.p ^ 26 * P₂ ^ 24) * P.p :=
                          Nat.mul_lt_mul_of_pos_left hP₁_gt_P₂2
                            (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos P.hp_prime.pos 26)) (pow_pos hP₂_pr.pos 24))
                      _ = (2 * P.p ^ 9 * P₂ ^ 8) ^ 3 := by ring
                      _ < (19683 * n ^ 4) ^ 3 := h3
                      _ = 19683 ^ 3 * n ^ 12 := by ring
                  omega
                exact hkill_prod (c := 12) (d := 26) (s := 13) (Cu := (19683 : ℝ) ^ 3) (by decide)
                  (by exact_mod_cast hpow26) (by norm_num) (by decide) (by decide)
            · exact ⟨P, hα1, hP₁_p, q₀, hq₀_m, hp_dvd_q₀, he₀_3, Or.inl (hP₁_p.symm ▸ hP₁_gt_P₂2)⟩
          · exfalso
            have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
              refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
              have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
              exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
            have hcop_P1P2 : Nat.Coprime P.p P₂ := (Nat.coprime_primes P.hp_prime hP₂_pr).mpr (by omega)
            by_cases hP₂_h : P₂ ∣ h
            · obtain ⟨w, hw⟩ := hP₂_h
              have hP₂_ndvd_w : ¬ (P₂ ∣ w) := fun hd ↦ hP₂2_h (by rw [hw, sq]; exact mul_dvd_mul_left P₂ hd)
              have hbal' : w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P.p * P₂ * b ^ 2 := by
                have hmul : P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = P₂ * (P.p * P₂ * b ^ 2) := by
                  calc P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                        = (P₂ * w) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
                    _ = P.p * P₂ ^ 2 * b ^ 2 := by rw [← hw, hbal]
                    _ = P₂ * (P.p * P₂ * b ^ 2) := by ring
                exact Nat.mul_left_cancel hP₂_pr.pos hmul
              have hP₂_dvd_σb : P₂ ∣ σ 1 (b ^ 2) :=
                ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_w).mul_right hcop_P2_sum).dvd_of_dvd_mul_left
                  ⟨P.p * b ^ 2, by linarith⟩
              have hP₁P₂_lt : P.p * P₂ < 2 * b ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd hσb_pos
                  (hcop_P1P2.mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂_dvd_σb)) hσb_lt
              have hbase : P₁ ^ 2 * P₂ ^ 3 < 2 * n := by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 3 = P.p * P₂ ^ 2 * (P.p * P₂) := by ring
                  _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hP₁P₂_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2))
              have hpow9 : (P₁ * P₂) ^ 9 < 24 * n ^ 4 := by
                have h3 := Nat.pow_lt_pow_left hbase (by decide : 3 ≠ 0)
                calc (P₁ * P₂) ^ 9 = (P₁ ^ 2 * P₂ ^ 3) ^ 3 * P₁ ^ 3 := by ring
                  _ < (2 * n) ^ 3 * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3 hP₁_cube
                  _ = 24 * n ^ 4 := by ring
              exact hkill_prod (c := 4) (d := 9) (s := 2) (Cu := 24) (by decide)
                (by exact_mod_cast hpow9) (by norm_num) (by decide) (by decide)
            · have hP₂2_dvd_σb : P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
                (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_h).mul_right hcop_P2_sum).pow_left 2).dvd_of_dvd_mul_left
                  ⟨P.p * b ^ 2, by linarith⟩
              have hP₁P₂2_lt : P.p * P₂ ^ 2 < 2 * b ^ 2 :=
                lt_of_le_of_lt (Nat.le_of_dvd hσb_pos
                  ((hcop_P1P2.pow_right 2).mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂2_dvd_σb)) hσb_lt
              exact hkill_of_sq4 (by
                rw [hP₁_p, h2n_eq]
                calc P.p ^ 2 * P₂ ^ 4 = P.p * P₂ ^ 2 * (P.p * P₂ ^ 2) := by ring
                  _ < P.p * P₂ ^ 2 * (2 * b ^ 2) :=
                      Nat.mul_lt_mul_of_pos_left hP₁P₂2_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hP₂_pr.pos 2)))
  · exfalso
    have hP₁_4 : P₁ ^ 4 < n :=
      non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hP₁_p
    have hpow44 : (P₁ * P₂) ^ 44 < 1000 ^ 4 * n ^ 19 := by
      have h1 := Nat.pow_lt_pow_left hP₁_4 (by decide : 11 ≠ 0)
      have h2 := Nat.pow_lt_pow_left hP₂_11 (by decide : 4 ≠ 0)
      calc (P₁ * P₂) ^ 44 = (P₁ ^ 4) ^ 11 * (P₂ ^ 11) ^ 4 := by ring
        _ < n ^ 11 * (1000 * n ^ 2) ^ 4 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 1000 ^ 4 * n ^ 19 := by ring
    exact hkill_prod (c := 19) (d := 44) (s := 12) (Cu := (1000 : ℝ) ^ 4) (by decide)
      (by exact_mod_cast hpow44) (by norm_num) (by decide) (by decide)

/-- **Block 3 (Theorem 3.2 — Global Constant-1 `P₁(n) * P₂(n)` Direct `→ False` under `EffectiveABC`)**:
For EVERY odd perfect number `n` (ZERO `e₀`, ZERO `q₀`, ZERO `Poly`!), under
`EffectiveABCConjectureStmt K` and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), kills ALL 11
constant-1 top-two prime-product regimes (`1/2`, `12/25`, `8/17`, `23/49`). -/
theorem global_constant_one_top_two_effective_abc_impossible
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let P₁ := nthLargestPrimeFactor n 1
    let P₂ := nthLargestPrimeFactor n 2
    ((n ≤ (P₁ * P₂) ^ 2 ∧
       (K (1 / 8) ≤ 10 ^ 30 ∨ K (1 / 12) ≤ 10 ^ 60 ∨
        K (1 / 24) ≤ 10 ^ 91 ∨ K (1 / 48) ≤ 10 ^ 106)) ∨
     (n ^ 12 ≤ (P₁ * P₂) ^ 25 ∧
       (K (1 / 12) ≤ 10 ^ 10 ∨ K (1 / 24) ≤ 10 ^ 41 ∨ K (1 / 48) ≤ 10 ^ 57)) ∨
     (n ^ 8 ≤ (P₁ * P₂) ^ 17 ∧
       (K (1 / 24) ≤ 10 ^ 18 ∨ K (1 / 48) ≤ 10 ^ 34 ∨ K (1 / 96) ≤ 10 ^ 41)) ∨
     (n ^ 23 ≤ (P₁ * P₂) ^ 49 ∧ K (1 / 48) ≤ 10 ^ 31)) → False := by
  intro P₁ P₂ hcases
  have hn2200 : 10 ^ 2200 < n := (hORu n hodd hperf).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast hn2200
  have hprod49 : n ^ 23 ≤ (P₁ * P₂) ^ 49 := by
    have hmon : ∀ a b : ℕ, 0 < b → n ^ a ≤ (P₁ * P₂) ^ b → 23 * b ≤ 49 * a → n ^ 23 ≤ (P₁ * P₂) ^ 49 := by
      intro a b hb hle harith
      have hle_r : (n : ℝ) ^ a ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ b := by exact_mod_cast hle
      have hpow : ((n : ℝ) ^ 23) ^ b ≤ (((P₁ * P₂ : ℕ) : ℝ) ^ 49) ^ b := by
        calc ((n : ℝ) ^ 23) ^ b = (n : ℝ) ^ (23 * b) := by rw [← pow_mul]
          _ ≤ (n : ℝ) ^ (49 * a) := pow_le_pow_right₀ hn_ge1 harith
          _ = ((n : ℝ) ^ a) ^ 49 := by rw [← pow_mul, mul_comm]
          _ ≤ (((P₁ * P₂ : ℕ) : ℝ) ^ b) ^ 49 := pow_le_pow_left₀ (by positivity) hle_r 49
          _ = (((P₁ * P₂ : ℕ) : ℝ) ^ 49) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b 49]
      have hlt_r : (n : ℝ) ^ 23 ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ 49 :=
        le_of_pow_le_pow_left₀ hb.ne' (by positivity) hpow
      exact_mod_cast hlt_r
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact hmon 1 2 (by decide) (by simpa only [pow_one] using h) (by decide)
    · exact hmon 12 25 (by decide) h (by decide)
    · exact hmon 8 17 (by decide) h (by decide)
    · exact h
  obtain ⟨P, hα1, hP₁_p, q₀, hq₀_m, hp_dvd, he₀_3, hbranch⟩ :=
    top_two_primes_prod_uncond_or_e3_dw6 hORu hodd hperf hprod49
  have h3_23 : (3 : ℝ) ^ 23 ≤ (10 : ℝ) ^ 11 := by norm_num
  have hkill_abc : ∀ (a b N kK : ℕ), 8 ≤ N → 0 < b → n ^ a ≤ (P₁ * P₂) ^ b →
      K (1 / (N : ℝ)) ≤ (10 : ℝ) ^ kK →
      9 * b * (N + 1) < 2 * a * (10 * N + 3) →
      (kK * (18 * N * b)) * 23 + 11 * (18 * N * b) ≤
        23 * (2200 * (2 * a * (10 * N + 3) - 9 * b * (N + 1))) → False := by
    intro a b N kK hN8 hb hna hK_le hgap hnum
    have hN_pos : 0 < N := by omega
    have hε_pos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    obtain ⟨hK_pos, htri⟩ := hABC (1 / (N : ℝ)) hε_pos
    have hN_ge8 : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
    have hcond : 2 + 3 * (1 / (N : ℝ)) ≤ ((3 : ℕ) : ℝ) * (1 - 1 / (N : ℝ)) := by
      have h1 : 6 * (1 / (N : ℝ)) ≤ 1 := by
        rw [← div_eq_mul_one_div, div_le_one (by positivity)]; linarith
      push_cast; linarith
    have hbd_rpow := abc_euler_gen_e0_min_pow_dw6 (e₀_min := 3) hodd hperf P hα1 hq₀_m hp_dvd
      hK_pos hε_pos (by decide) he₀_3 hcond htri
    have hP₁_pow : (P₁ : ℝ) ^ (10 * N + 3) < (3 * (10 : ℝ) ^ kK) ^ (6 * N) * (n : ℝ) ^ (3 * N + 3) := by
      have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
      have h1 : (P.p : ℝ) ^ (2 + 1 / (N : ℝ) - (2 + 3 * (1 / (N : ℝ))) / (2 * ((3 : ℕ) : ℝ))) <
          3 * (10 : ℝ) ^ kK * (n : ℝ) ^ ((1 + 1 / (N : ℝ)) / 2) :=
        lt_of_lt_of_le hbd_rpow (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_le (by norm_num)) (by positivity))
      have h2 := pow_lt_pow_left₀ h1 (by positivity) (by positivity : 6 * N ≠ 0)
      rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) (6 * N), ← Real.rpow_mul hp_pos.le,
        mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (6 * N), ← Real.rpow_mul hn_pos.le] at h2
      have heL : (2 + 1 / (N : ℝ) - (2 + 3 * (1 / (N : ℝ))) / (2 * ((3 : ℕ) : ℝ))) * ((6 * N : ℕ) : ℝ) =
          ((10 * N + 3 : ℕ) : ℝ) := by push_cast; field_simp [hN_ne]; ring
      have heR : (1 + 1 / (N : ℝ)) / 2 * ((6 * N : ℕ) : ℝ) = ((3 * N + 3 : ℕ) : ℝ) := by
        push_cast; field_simp [hN_ne]; ring
      rw [heL, heR, Real.rpow_natCast, Real.rpow_natCast, ← hP₁_p] at h2
      exact h2
    have hprod_pow : ((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (10 * N + 3)) <
        (3 * (10 : ℝ) ^ kK) ^ (18 * N) * (n : ℝ) ^ (9 * N + 9) := by
      rcases hbranch with hP2_sq | hP2_7
      · have h2lt : ((P₁ * P₂ : ℕ) : ℝ) ^ 2 < (P₁ : ℝ) ^ 3 := by
          have hP₁_pos : 0 < P₁ := by change 0 < nthLargestPrimeFactor n 1; rw [hP₁_p]; exact P.hp_prime.pos
          have hnat : (P₁ * P₂) ^ 2 < P₁ ^ 3 := by
            have h1 : P₁ ^ 2 * P₂ ^ 2 < P₁ ^ 2 * P₁ :=
              Nat.mul_lt_mul_of_pos_left hP2_sq (pow_pos hP₁_pos 2)
            calc (P₁ * P₂) ^ 2 = P₁ ^ 2 * P₂ ^ 2 := by ring
              _ < P₁ ^ 2 * P₁ := h1
              _ = P₁ ^ 3 := by ring
          exact_mod_cast hnat
        calc ((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (10 * N + 3))
            = (((P₁ * P₂ : ℕ) : ℝ) ^ 2) ^ (10 * N + 3) := by rw [pow_mul]
          _ < ((P₁ : ℝ) ^ 3) ^ (10 * N + 3) := pow_lt_pow_left₀ h2lt (by positivity) (by omega)
          _ = ((P₁ : ℝ) ^ (10 * N + 3)) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ < ((3 * (10 : ℝ) ^ kK) ^ (6 * N) * (n : ℝ) ^ (3 * N + 3)) ^ 3 :=
              pow_lt_pow_left₀ hP₁_pow (by positivity) (by decide)
          _ = (3 * (10 : ℝ) ^ kK) ^ (18 * N) * (n : ℝ) ^ (9 * N + 9) := by
              rw [mul_pow, ← pow_mul (3 * (10 : ℝ) ^ kK), ← pow_mul (n : ℝ)]; congr 2 <;> ring
      · have hP2_7_r : (P₂ : ℝ) ^ 7 < (n : ℝ) := by exact_mod_cast hP2_7
        have hB_ge1 : (1 : ℝ) ≤ 3 * (10 : ℝ) ^ kK := by
          have : (1 : ℝ) ≤ (10 : ℝ) ^ kK := one_le_pow₀ (by norm_num)
          linarith
        have hpow7 : (((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (10 * N + 3))) ^ 7 <
            ((3 * (10 : ℝ) ^ kK) ^ (18 * N) * (n : ℝ) ^ (9 * N + 9)) ^ 7 := by
          have h1 := pow_lt_pow_left₀ hP₁_pow (by positivity) (by decide : 14 ≠ 0)
          have h2 := pow_lt_pow_left₀ hP2_7_r (by positivity) (by omega : 2 * (10 * N + 3) ≠ 0)
          calc (((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (10 * N + 3))) ^ 7
              = ((P₁ : ℝ) ^ (10 * N + 3)) ^ 14 * ((P₂ : ℝ) ^ 7) ^ (2 * (10 * N + 3)) := by
                rw [Nat.cast_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                congr 2 <;> ring
            _ < ((3 * (10 : ℝ) ^ kK) ^ (6 * N) * (n : ℝ) ^ (3 * N + 3)) ^ 14 *
                  (n : ℝ) ^ (2 * (10 * N + 3)) :=
                mul_lt_mul'' h1 h2 (by positivity) (by positivity)
            _ = (3 * (10 : ℝ) ^ kK) ^ (84 * N) * (n : ℝ) ^ (62 * N + 48) := by
                rw [mul_pow, ← pow_mul (3 * (10 : ℝ) ^ kK), ← pow_mul (n : ℝ), mul_assoc, ← pow_add]
                congr 2 <;> ring
            _ ≤ (3 * (10 : ℝ) ^ kK) ^ (126 * N) * (n : ℝ) ^ (63 * N + 63) :=
                mul_le_mul (pow_le_pow_right₀ hB_ge1 (by omega))
                  (pow_le_pow_right₀ hn_ge1 (by omega)) (by positivity) (by positivity)
            _ = ((3 * (10 : ℝ) ^ kK) ^ (18 * N) * (n : ℝ) ^ (9 * N + 9)) ^ 7 := by
                symm; rw [mul_pow, ← pow_mul (3 * (10 : ℝ) ^ kK), ← pow_mul (n : ℝ)]; congr 2 <;> ring
        exact lt_of_pow_lt_pow_left₀ 7 (by positivity) hpow7
    have hna_r : (n : ℝ) ^ a ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ b := by exact_mod_cast hna
    have hL : (n : ℝ) ^ (2 * a * (10 * N + 3)) ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ (b * (2 * (10 * N + 3))) := by
      have h := pow_le_pow_left₀ (by positivity) hna_r (2 * (10 * N + 3))
      rw [← pow_mul, ← pow_mul] at h
      rwa [show a * (2 * (10 * N + 3)) = 2 * a * (10 * N + 3) by ring] at h
    have hR : ((P₁ * P₂ : ℕ) : ℝ) ^ (b * (2 * (10 * N + 3))) <
        (3 * (10 : ℝ) ^ kK) ^ (18 * N * b) * (n : ℝ) ^ (9 * b * (N + 1)) := by
      have h := pow_lt_pow_left₀ hprod_pow (by positivity) hb.ne'
      rw [← pow_mul, mul_pow, ← pow_mul (3 * (10 : ℝ) ^ kK), ← pow_mul (n : ℝ)] at h
      have h1 : 2 * (10 * N + 3) * b = b * (2 * (10 * N + 3)) := by ring
      have h2 : (9 * N + 9) * b = 9 * b * (N + 1) := by ring
      rwa [h1, h2] at h
    set E : ℕ := 2 * a * (10 * N + 3) - 9 * b * (N + 1)
    have hE_pos : 0 < E := by dsimp only [E]; omega
    have hsplit : (n : ℝ) ^ (2 * a * (10 * N + 3)) = (n : ℝ) ^ E * (n : ℝ) ^ (9 * b * (N + 1)) := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hsplit] at hL
    have hn_E_lt : (n : ℝ) ^ E < (3 * (10 : ℝ) ^ kK) ^ (18 * N * b) :=
      lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)
    have h23 := pow_lt_pow_left₀ hn_E_lt (by positivity) (by decide : 23 ≠ 0)
    have hLo : (10 : ℝ) ^ (23 * (2200 * E)) < ((n : ℝ) ^ E) ^ 23 := by
      have h := pow_lt_pow_left₀ hn_gt (by positivity) (by positivity : E * 23 ≠ 0)
      rw [← pow_mul] at h
      calc (10 : ℝ) ^ (23 * (2200 * E)) = (10 : ℝ) ^ (2200 * (E * 23)) := by congr 1; ring
        _ < (n : ℝ) ^ (E * 23) := h
        _ = ((n : ℝ) ^ E) ^ 23 := pow_mul _ _ _
    have hHi : ((3 * (10 : ℝ) ^ kK) ^ (18 * N * b)) ^ 23 ≤
        (10 : ℝ) ^ ((kK * (18 * N * b)) * 23 + 11 * (18 * N * b)) := by
      have h3pow : ((3 : ℝ) ^ 23) ^ (18 * N * b) ≤ ((10 : ℝ) ^ 11) ^ (18 * N * b) :=
        pow_le_pow_left₀ (by positivity) h3_23 (18 * N * b)
      calc ((3 * (10 : ℝ) ^ kK) ^ (18 * N * b)) ^ 23
          = ((3 : ℝ) ^ 23) ^ (18 * N * b) * (10 : ℝ) ^ ((kK * (18 * N * b)) * 23) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
            congr 2 <;> ring
        _ ≤ ((10 : ℝ) ^ 11) ^ (18 * N * b) * (10 : ℝ) ^ ((kK * (18 * N * b)) * 23) :=
            mul_le_mul_of_nonneg_right h3pow (by positivity)
        _ = (10 : ℝ) ^ ((kK * (18 * N * b)) * 23 + 11 * (18 * N * b)) := by
            rw [← pow_mul, ← pow_add, add_comm]
    exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hnum)
      (lt_of_lt_of_le (lt_trans hLo h23) hHi)
  rcases hcases with ⟨h12, hK | hK | hK | hK⟩ | ⟨h1225, hK | hK | hK⟩ |
    ⟨h817, hK | hK | hK⟩ | ⟨h2349, hK⟩
  · exact hkill_abc 1 2 8 30 (by decide) (by decide) (by simpa only [pow_one] using h12)
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 1 2 12 60 (by decide) (by decide) (by simpa only [pow_one] using h12)
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 1 2 24 91 (by decide) (by decide) (by simpa only [pow_one] using h12)
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 1 2 48 106 (by decide) (by decide) (by simpa only [pow_one] using h12)
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 12 25 12 10 (by decide) (by decide) h1225
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 12 25 24 41 (by decide) (by decide) h1225
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 12 25 48 57 (by decide) (by decide) h1225
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 8 17 24 18 (by decide) (by decide) h817
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 8 17 48 34 (by decide) (by decide) h817
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 8 17 96 41 (by decide) (by decide) h817
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)
  · exact hkill_abc 23 49 48 31 (by decide) (by decide) h2349
      (by simpa only [Nat.cast_ofNat] using hK) (by decide) (by decide)

/-- **Block 3 (Theorem 3.3 — Uniform Baker `5/12` on `P₁(n)` & `P₁(n) * P₂(n)`)**:
Using `baker_prime_prod_sixth_quarter_cert` (`BPF(1/6, 1/4) ≤ 31 * 10 ^ 26`) and
`OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), kills ALL 14 constant-1 regimes across
`P₁ ≥ n ^ (31/100)` (`e₀ ≥ 18..35`) and `P₁ * P₂ ≥ n ^ (1/2), n ^ (12/25), n ^ (8/17)`
(`e₀ ≥ 7..25`) for `P.α = 1`! -/
theorem uniform_baker_five_twelfths_top_prime_and_top_two_impossible
    {C : ℝ} (hC_pos : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors) (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let P₁ := nthLargestPrimeFactor n 1
    let P₂ := nthLargestPrimeFactor n 2
    ((n ^ 31 ≤ P₁ ^ 100 ∧
       ((18 ≤ e₀ ∧ C ≤ 6 / 5) ∨ (20 ≤ e₀ ∧ C ≤ 10 ^ 6) ∨
        (25 ≤ e₀ ∧ C ≤ 10 ^ 17) ∨ (35 ≤ e₀ ∧ C ≤ 10 ^ 30))) ∨
     (n ≤ (P₁ * P₂) ^ 2 ∧
       ((7 ≤ e₀ ∧ C ≤ 10 ^ 15) ∨ (8 ≤ e₀ ∧ C ≤ 10 ^ 36) ∨
        (10 ≤ e₀ ∧ C ≤ 10 ^ 66) ∨ (15 ≤ e₀ ∧ C ≤ 10 ^ 106))) ∨
     (n ^ 12 ≤ (P₁ * P₂) ^ 25 ∧
       ((10 ≤ e₀ ∧ C ≤ 6 / 5) ∨ (12 ≤ e₀ ∧ C ≤ 10 ^ 19) ∨ (15 ≤ e₀ ∧ C ≤ 10 ^ 38))) ∨
     (n ^ 8 ≤ (P₁ * P₂) ^ 17 ∧
       ((15 ≤ e₀ ∧ C ≤ 10 ^ 6) ∨ (18 ≤ e₀ ∧ C ≤ 10 ^ 19) ∨ (25 ≤ e₀ ∧ C ≤ 10 ^ 36)))) →
    False := by
  intro e₀ P₁ P₂ hcases
  have hn2200 : 10 ^ 2200 < n := (hORu n hodd hperf).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
  have hn_gt : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast hn2200
  have habc_512 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < (31 * (10 : ℝ) ^ 26 * C) * (radical (a * b * c) : ℝ) ^ (1 + (5 : ℝ) / 12) := by
    intro a b c ha hb hab hcop
    have h := baker_effective_of_cert_dw6 hC_pos (by norm_num : (0 : ℝ) < 1 / 6)
      (by norm_num : (0 : ℝ) < 1 / 4) baker_prime_prod_sixth_quarter_cert hBaker ha hb hab hcop
    simpa only [show (1 / 6 : ℝ) + 1 / 4 = 5 / 12 by norm_num] using h
  have hp_512 : ∀ {e₀_min : ℕ}, 7 ≤ e₀_min → e₀_min ≤ e₀ →
      (P.p : ℝ) ^ (58 * e₀_min - 39) <
        (93 * (10 : ℝ) ^ 26 * C) ^ (24 * e₀_min) * (n : ℝ) ^ (17 * e₀_min) := by
    intro e₀_min h7 he_ge
    have he0_r : (7 : ℝ) ≤ (e₀_min : ℝ) := by exact_mod_cast h7
    have hbd := abc_euler_gen_e0_min_pow_dw6 (e₀_min := e₀_min) hodd hperf P hα1 hq₀ hp_dvd
      (by positivity : 0 < 31 * (10 : ℝ) ^ 26 * C) (by norm_num : (0 : ℝ) < 5 / 12)
      (by omega) he_ge (by linarith) habc_512
    have hpow := pow_lt_pow_left₀ hbd (by positivity) (by omega : 24 * e₀_min ≠ 0)
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
    have he0_ne : (e₀_min : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) (24 * e₀_min), ← Real.rpow_mul hp_pos.le,
      mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _) (24 * e₀_min), ← Real.rpow_mul hn_pos.le] at hpow
    have heL : (2 + (5 : ℝ) / 12 - (2 + 3 * ((5 : ℝ) / 12)) / (2 * (e₀_min : ℝ))) *
        ((24 * e₀_min : ℕ) : ℝ) = ((58 * e₀_min - 39 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 39 ≤ 58 * e₀_min)]; push_cast; field_simp [he0_ne]; ring
    have heR : (1 + (5 : ℝ) / 12) / 2 * ((24 * e₀_min : ℕ) : ℝ) = ((17 * e₀_min : ℕ) : ℝ) := by
      push_cast; ring
    rw [heL, heR, Real.rpow_natCast, Real.rpow_natCast] at hpow
    simpa only [show 3 * (31 * (10 : ℝ) ^ 26 * C) = 93 * (10 : ℝ) ^ 26 * C by ring] using hpow
  have h93_32 : (93 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 63 := by norm_num
  have h93_65_20 : (93 * (6 / 5 : ℝ)) ^ 20 ≤ (10 : ℝ) ^ 41 := by norm_num
  have hkill_pow_r : ∀ {E R r s : ℕ} {B : ℝ}, 0 < E → 0 < r → 0 < B →
      (n : ℝ) ^ E < B ^ R → B ^ r ≤ (10 : ℝ) ^ s → s * R ≤ r * (2200 * E) → False := by
    intro E R r s B hE hr hB hlt hBr hnum
    have hr_pow := pow_lt_pow_left₀ hlt (by positivity) hr.ne'
    have hLo : (10 : ℝ) ^ (r * (2200 * E)) < ((n : ℝ) ^ E) ^ r := by
      have h := pow_lt_pow_left₀ hn_gt (by positivity) (mul_ne_zero hE.ne' hr.ne')
      rw [← pow_mul] at h
      calc (10 : ℝ) ^ (r * (2200 * E)) = (10 : ℝ) ^ (2200 * (E * r)) := by congr 1; ring
        _ < (n : ℝ) ^ (E * r) := h
        _ = ((n : ℝ) ^ E) ^ r := pow_mul _ _ _
    have hHi : (B ^ R) ^ r ≤ (10 : ℝ) ^ (s * R) := by
      calc (B ^ R) ^ r = (B ^ r) ^ R := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((10 : ℝ) ^ s) ^ R := pow_le_pow_left₀ (by positivity) hBr R
        _ = (10 : ℝ) ^ (s * R) := by rw [← pow_mul]
    exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) hnum)
      (lt_of_lt_of_le (lt_trans hLo hr_pow) hHi)
  have hBr_pow10 : ∀ kC : ℕ, C ≤ (10 : ℝ) ^ kC →
      (93 * (10 : ℝ) ^ 26 * (10 : ℝ) ^ kC) ^ 32 ≤ (10 : ℝ) ^ (63 + 32 * (26 + kC)) := by
    intro kC _
    calc (93 * (10 : ℝ) ^ 26 * (10 : ℝ) ^ kC) ^ 32
        = (93 : ℝ) ^ 32 * ((10 : ℝ) ^ (26 + kC)) ^ 32 := by rw [mul_assoc, ← pow_add, mul_pow]
      _ ≤ (10 : ℝ) ^ 63 * (10 : ℝ) ^ (32 * (26 + kC)) := by
          rw [← pow_mul, mul_comm (26 + kC) 32]
          exact mul_le_mul_of_nonneg_right h93_32 (by positivity)
      _ = (10 : ℝ) ^ (63 + 32 * (26 + kC)) := (pow_add _ _ _).symm
  have hBr_65 : (93 * (10 : ℝ) ^ 26 * (6 / 5 : ℝ)) ^ 20 ≤ (10 : ℝ) ^ (41 + 20 * 26) := by
    calc (93 * (10 : ℝ) ^ 26 * (6 / 5 : ℝ)) ^ 20
        = (93 * (6 / 5 : ℝ)) ^ 20 * ((10 : ℝ) ^ 26) ^ 20 := by rw [mul_right_comm, mul_pow]
      _ ≤ (10 : ℝ) ^ 41 * (10 : ℝ) ^ (20 * 26) := by
          rw [← pow_mul, mul_comm 26 20]
          exact mul_le_mul_of_nonneg_right h93_65_20 (by positivity)
      _ = (10 : ℝ) ^ (41 + 20 * 26) := (pow_add _ _ _).symm
  rcases hcases with ⟨hP1_31, hP1_cases⟩ | hP1P2_cases
  · -- Branch A: `n ^ 31 ≤ P₁ ^ 100`.
    have hn_pf_ne : n.primeFactors.Nonempty := by
      rw [(omega_and_radical_eq_of_params n P).1]; exact ⟨P.p, Finset.mem_insert_self _ _⟩
    have hP₁_mem : P₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
    have hP₁_p : P₁ = P.p := by
      by_contra hne
      have hP₁_4 : P₁ ^ 4 < n :=
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hP₁_mem hne
      have hpow : P₁ ^ 100 < n ^ 25 := by
        have h := Nat.pow_lt_pow_left hP₁_4 (by decide : 25 ≠ 0)
        rwa [← pow_mul] at h
      have hlt : n ^ 25 < n ^ 31 := Nat.pow_lt_pow_right (by omega : 1 < n) (by decide)
      omega
    have hP1_31_r : (n : ℝ) ^ 31 ≤ (P.p : ℝ) ^ 100 := by rw [← hP₁_p]; exact_mod_cast hP1_31
    have hkill_P1 : ∀ (e₀_min r s : ℕ) (Cub : ℝ), 7 ≤ e₀_min → e₀_min ≤ e₀ →
        C ≤ Cub → 0 < r → 0 < Cub → (93 * (10 : ℝ) ^ 26 * Cub) ^ r ≤ (10 : ℝ) ^ s →
        100 * (17 * e₀_min) < 31 * (58 * e₀_min - 39) →
        s * (24 * e₀_min * 100) ≤ r * (2200 * (31 * (58 * e₀_min - 39) - 100 * (17 * e₀_min))) →
        False := by
      intro e₀_min r s Cub h7 he_ge hCub hr hCub_pos hBr hgap hnum
      have hbd := lt_of_lt_of_le (hp_512 h7 he_ge) (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hCub (by positivity)) _)
        (by positivity))
      have hL : (n : ℝ) ^ (31 * (58 * e₀_min - 39)) ≤ (P.p : ℝ) ^ (100 * (58 * e₀_min - 39)) := by
        have h := pow_le_pow_left₀ (by positivity) hP1_31_r (58 * e₀_min - 39)
        rwa [← pow_mul, ← pow_mul] at h
      have hR : (P.p : ℝ) ^ (100 * (58 * e₀_min - 39)) <
          (93 * (10 : ℝ) ^ 26 * Cub) ^ (24 * e₀_min * 100) * (n : ℝ) ^ (100 * (17 * e₀_min)) := by
        have h := pow_lt_pow_left₀ hbd (by positivity) (by decide : 100 ≠ 0)
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm (58 * e₀_min - 39) 100,
          mul_comm (17 * e₀_min) 100] at h
        exact h
      set E := 31 * (58 * e₀_min - 39) - 100 * (17 * e₀_min)
      have hsplit : (n : ℝ) ^ (31 * (58 * e₀_min - 39)) = (n : ℝ) ^ E * (n : ℝ) ^ (100 * (17 * e₀_min)) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hL
      exact hkill_pow_r (by dsimp only [E]; omega) hr (by positivity)
        (lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)) hBr hnum
    rcases hP1_cases with ⟨h18, hC65⟩ | ⟨h20, hC6⟩ | ⟨h25, hC17⟩ | ⟨h35, hC30⟩
    · exact hkill_P1 18 20 (41 + 20 * 26) (6 / 5) (by decide) h18 hC65 (by decide) (by norm_num)
        hBr_65 (by decide) (by decide)
    · exact hkill_P1 20 32 (63 + 32 * 32) ((10 : ℝ) ^ 6) (by decide) h20 hC6 (by decide) (by positivity)
        (hBr_pow10 6 hC6) (by decide) (by decide)
    · exact hkill_P1 25 32 (63 + 32 * 43) ((10 : ℝ) ^ 17) (by decide) h25 hC17 (by decide) (by positivity)
        (hBr_pow10 17 hC17) (by decide) (by decide)
    · exact hkill_P1 35 32 (63 + 32 * 56) ((10 : ℝ) ^ 30) (by decide) h35 hC30 (by decide) (by positivity)
        (hBr_pow10 30 hC30) (by decide) (by decide)
  · -- Branch B: `P₁ * P₂` (`1/2`, `12/25`, `8/17`).
    have hprod49 : n ^ 23 ≤ (P₁ * P₂) ^ 49 := by
      have hmon : ∀ a b : ℕ, 0 < b → n ^ a ≤ (P₁ * P₂) ^ b → 23 * b ≤ 49 * a → n ^ 23 ≤ (P₁ * P₂) ^ 49 := by
        intro a b hb hle harith
        have hle_r : (n : ℝ) ^ a ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ b := by exact_mod_cast hle
        have hpow : ((n : ℝ) ^ 23) ^ b ≤ (((P₁ * P₂ : ℕ) : ℝ) ^ 49) ^ b := by
          calc ((n : ℝ) ^ 23) ^ b = (n : ℝ) ^ (23 * b) := by rw [← pow_mul]
            _ ≤ (n : ℝ) ^ (49 * a) := pow_le_pow_right₀ hn_ge1 harith
            _ = ((n : ℝ) ^ a) ^ 49 := by rw [← pow_mul, mul_comm]
            _ ≤ (((P₁ * P₂ : ℕ) : ℝ) ^ b) ^ 49 := pow_le_pow_left₀ (by positivity) hle_r 49
            _ = (((P₁ * P₂ : ℕ) : ℝ) ^ 49) ^ b := by rw [← pow_mul, ← pow_mul, mul_comm b 49]
        have hlt_r : (n : ℝ) ^ 23 ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ 49 :=
          le_of_pow_le_pow_left₀ hb.ne' (by positivity) hpow
        exact_mod_cast hlt_r
      rcases hP1P2_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hmon 1 2 (by decide) (by simpa only [pow_one] using h) (by decide)
      · exact hmon 12 25 (by decide) h (by decide)
      · exact hmon 8 17 (by decide) h (by decide)
    obtain ⟨P', hα1', hP₁_p', _, _, _, _, hbranch⟩ :=
      top_two_primes_prod_uncond_or_e3_dw6 hORu hodd hperf hprod49
    -- `P.p = P'.p` by uniqueness of the Euler prime:
    have hP₁_p : P₁ = P.p := by
      have hp_eq : P.p = P'.p := by
        have hfac_n : n.factorization P'.p = 1 := by
          have hn1 : n = P'.p ^ 1 * P'.m ^ 2 := by rw [← hα1']; exact P'.hn_eq
          rw [congrArg (fun x ↦ x.factorization P'.p) hn1,
            Nat.factorization_mul (pow_ne_zero 1 P'.hp_prime.ne_zero) (pow_ne_zero 2 (m_pos_dw6 P').ne'),
            add_apply, P'.hp_prime.factorization_pow, Finsupp.single_eq_same,
            Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd (P'.hp_prime.coprime_iff_not_dvd.mp P'.hcop),
            mul_zero, add_zero]
        by_contra hne
        have hn1 : n = P.p ^ 1 * P.m ^ 2 := by rw [← hα1]; exact P.hn_eq
        have hfac2 : n.factorization P'.p = 2 * P.m.factorization P'.p := by
          rw [congrArg (fun x ↦ x.factorization P'.p) hn1,
            Nat.factorization_mul (pow_ne_zero 1 P.hp_prime.ne_zero) (pow_ne_zero 2 (m_pos_dw6 P).ne'),
            add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne (Ne.symm hne), zero_add,
            Nat.factorization_pow, smul_apply, smul_eq_mul]
        omega
      dsimp only [P₁]; rw [hP₁_p', ← hp_eq]
    have hkill_P1P2 : ∀ (a b e₀_min r s : ℕ) (Cub : ℝ), 0 < b → 7 ≤ e₀_min → e₀_min ≤ e₀ →
        n ^ a ≤ (P₁ * P₂) ^ b → C ≤ Cub → 1 ≤ Cub → 0 < r →
        (93 * (10 : ℝ) ^ 26 * Cub) ^ r ≤ (10 : ℝ) ^ s →
        b * (51 * e₀_min) < 2 * a * (58 * e₀_min - 39) →
        s * (72 * e₀_min * b) ≤
          r * (2200 * (2 * a * (58 * e₀_min - 39) - b * (51 * e₀_min))) → False := by
      intro a b e₀_min r s Cub hb h7 he_ge hna hCub hCub1 hr hBr hgap hnum
      set B : ℝ := 93 * (10 : ℝ) ^ 26 * Cub
      have hB_ge1 : (1 : ℝ) ≤ B := by
        have h93 : (1 : ℝ) ≤ 93 * (10 : ℝ) ^ 26 := by norm_num
        dsimp only [B]; nlinarith
      have hP1_pow : (P₁ : ℝ) ^ (58 * e₀_min - 39) < B ^ (24 * e₀_min) * (n : ℝ) ^ (17 * e₀_min) := by
        rw [hP₁_p]
        exact lt_of_lt_of_le (hp_512 h7 he_ge) (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hCub (by positivity)) _)
          (by positivity))
      have hprod_pow : ((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (58 * e₀_min - 39)) <
          B ^ (72 * e₀_min) * (n : ℝ) ^ (51 * e₀_min) := by
        rcases hbranch with hP2_sq | hP2_7
        · have h2lt : ((P₁ * P₂ : ℕ) : ℝ) ^ 2 < (P₁ : ℝ) ^ 3 := by
            have hP₁_pos : 0 < P₁ := by rw [hP₁_p]; exact P.hp_prime.pos
            have hnat : (P₁ * P₂) ^ 2 < P₁ ^ 3 := by
              have h1 : P₁ ^ 2 * P₂ ^ 2 < P₁ ^ 2 * P₁ :=
                Nat.mul_lt_mul_of_pos_left hP2_sq (pow_pos hP₁_pos 2)
              calc (P₁ * P₂) ^ 2 = P₁ ^ 2 * P₂ ^ 2 := by ring
                _ < P₁ ^ 2 * P₁ := h1
                _ = P₁ ^ 3 := by ring
            exact_mod_cast hnat
          calc ((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (58 * e₀_min - 39))
              = (((P₁ * P₂ : ℕ) : ℝ) ^ 2) ^ (58 * e₀_min - 39) := by rw [pow_mul]
            _ < ((P₁ : ℝ) ^ 3) ^ (58 * e₀_min - 39) := pow_lt_pow_left₀ h2lt (by positivity) (by omega)
            _ = ((P₁ : ℝ) ^ (58 * e₀_min - 39)) ^ 3 := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ < (B ^ (24 * e₀_min) * (n : ℝ) ^ (17 * e₀_min)) ^ 3 :=
                pow_lt_pow_left₀ hP1_pow (by positivity) (by decide)
            _ = B ^ (72 * e₀_min) * (n : ℝ) ^ (51 * e₀_min) := by
                rw [mul_pow, ← pow_mul B, ← pow_mul (n : ℝ)]; congr 2 <;> ring
        · have hP2_7_r : (P₂ : ℝ) ^ 7 < (n : ℝ) := by exact_mod_cast hP2_7
          have hpow7 : (((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (58 * e₀_min - 39))) ^ 7 <
              (B ^ (72 * e₀_min) * (n : ℝ) ^ (51 * e₀_min)) ^ 7 := by
            have h1 := pow_lt_pow_left₀ hP1_pow (by positivity) (by decide : 14 ≠ 0)
            have h2 := pow_lt_pow_left₀ hP2_7_r (by positivity) (by omega : 2 * (58 * e₀_min - 39) ≠ 0)
            calc (((P₁ * P₂ : ℕ) : ℝ) ^ (2 * (58 * e₀_min - 39))) ^ 7
                = ((P₁ : ℝ) ^ (58 * e₀_min - 39)) ^ 14 * ((P₂ : ℝ) ^ 7) ^ (2 * (58 * e₀_min - 39)) := by
                  rw [Nat.cast_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
                  congr 2 <;> ring
              _ < (B ^ (24 * e₀_min) * (n : ℝ) ^ (17 * e₀_min)) ^ 14 *
                    (n : ℝ) ^ (2 * (58 * e₀_min - 39)) :=
                  mul_lt_mul'' h1 h2 (by positivity) (by positivity)
              _ = B ^ (336 * e₀_min) * (n : ℝ) ^ (238 * e₀_min + 2 * (58 * e₀_min - 39)) := by
                  rw [mul_pow, ← pow_mul B, ← pow_mul (n : ℝ), mul_assoc, ← pow_add]; congr 2 <;> ring
              _ ≤ B ^ (504 * e₀_min) * (n : ℝ) ^ (357 * e₀_min) :=
                  mul_le_mul (pow_le_pow_right₀ hB_ge1 (by omega))
                    (pow_le_pow_right₀ hn_ge1 (by omega)) (by positivity) (by positivity)
              _ = (B ^ (72 * e₀_min) * (n : ℝ) ^ (51 * e₀_min)) ^ 7 := by
                  symm; rw [mul_pow, ← pow_mul B, ← pow_mul (n : ℝ)]; congr 2 <;> ring
          exact lt_of_pow_lt_pow_left₀ 7 (by positivity) hpow7
      have hna_r : (n : ℝ) ^ a ≤ ((P₁ * P₂ : ℕ) : ℝ) ^ b := by exact_mod_cast hna
      have hL : (n : ℝ) ^ (2 * a * (58 * e₀_min - 39)) ≤
          ((P₁ * P₂ : ℕ) : ℝ) ^ (b * (2 * (58 * e₀_min - 39))) := by
        have h := pow_le_pow_left₀ (by positivity) hna_r (2 * (58 * e₀_min - 39))
        rw [← pow_mul, ← pow_mul] at h
        rwa [show a * (2 * (58 * e₀_min - 39)) = 2 * a * (58 * e₀_min - 39) by ring] at h
      have hR : ((P₁ * P₂ : ℕ) : ℝ) ^ (b * (2 * (58 * e₀_min - 39))) <
          B ^ (72 * e₀_min * b) * (n : ℝ) ^ (b * (51 * e₀_min)) := by
        have h := pow_lt_pow_left₀ hprod_pow (by positivity) hb.ne'
        rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * (58 * e₀_min - 39)) b,
          mul_comm (51 * e₀_min) b] at h
        exact h
      set E := 2 * a * (58 * e₀_min - 39) - b * (51 * e₀_min)
      have hsplit : (n : ℝ) ^ (2 * a * (58 * e₀_min - 39)) = (n : ℝ) ^ E * (n : ℝ) ^ (b * (51 * e₀_min)) := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hsplit] at hL
      exact hkill_pow_r (by dsimp only [E]; omega) hr (by positivity)
        (lt_of_mul_lt_mul_right (lt_of_le_of_lt hL hR) (by positivity)) hBr hnum
    rcases hP1P2_cases with ⟨h12, ⟨h7, hC15⟩ | ⟨h8, hC36⟩ | ⟨h10, hC66⟩ | ⟨h15, hC106⟩⟩ |
      ⟨h1225, ⟨h10, hC65⟩ | ⟨h12, hC19⟩ | ⟨h15, hC38⟩⟩ |
      ⟨h817, ⟨h15, hC6⟩ | ⟨h18, hC19⟩ | ⟨h25, hC36⟩⟩
    · exact hkill_P1P2 1 2 7 32 (63 + 32 * 41) ((10 : ℝ) ^ 15) (by decide) (by decide) h7
        (by simpa only [pow_one] using h12) hC15 (by norm_num) (by decide) (hBr_pow10 15 hC15) (by decide) (by decide)
    · exact hkill_P1P2 1 2 8 32 (63 + 32 * 62) ((10 : ℝ) ^ 36) (by decide) (by decide) h8
        (by simpa only [pow_one] using h12) hC36 (by norm_num) (by decide) (hBr_pow10 36 hC36) (by decide) (by decide)
    · exact hkill_P1P2 1 2 10 32 (63 + 32 * 92) ((10 : ℝ) ^ 66) (by decide) (by decide) h10
        (by simpa only [pow_one] using h12) hC66 (by norm_num) (by decide) (hBr_pow10 66 hC66) (by decide) (by decide)
    · exact hkill_P1P2 1 2 15 32 (63 + 32 * 132) ((10 : ℝ) ^ 106) (by decide) (by decide) h15
        (by simpa only [pow_one] using h12) hC106 (by norm_num) (by decide) (hBr_pow10 106 hC106) (by decide) (by decide)
    · exact hkill_P1P2 12 25 10 20 (41 + 20 * 26) (6 / 5) (by decide) (by decide) h10
        h1225 hC65 (by norm_num) (by decide) hBr_65 (by decide) (by decide)
    · exact hkill_P1P2 12 25 12 32 (63 + 32 * 45) ((10 : ℝ) ^ 19) (by decide) (by decide) h12
        h1225 hC19 (by norm_num) (by decide) (hBr_pow10 19 hC19) (by decide) (by decide)
    · exact hkill_P1P2 12 25 15 32 (63 + 32 * 64) ((10 : ℝ) ^ 38) (by decide) (by decide) h15
        h1225 hC38 (by norm_num) (by decide) (hBr_pow10 38 hC38) (by decide) (by decide)
    · exact hkill_P1P2 8 17 15 32 (63 + 32 * 32) ((10 : ℝ) ^ 6) (by decide) (by decide) h15
        h817 hC6 (by norm_num) (by decide) (hBr_pow10 6 hC6) (by decide) (by decide)
    · exact hkill_P1P2 8 17 18 32 (63 + 32 * 45) ((10 : ℝ) ^ 19) (by decide) (by decide) h18
        h817 hC19 (by norm_num) (by decide) (hBr_pow10 19 hC19) (by decide) (by decide)
    · exact hkill_P1P2 8 17 25 32 (63 + 32 * 62) ((10 : ℝ) ^ 36) (by decide) (by decide) h25
        h817 hC36 (by norm_num) (by decide) (hBr_pow10 36 hC36) (by decide) (by decide)

/-! ### Block 4 — Lock B Direct Baker Nuclear Upgrades (`α = 5` Zero-BPF, `p % 3 = 2`, `α ≥ 9`, & Zero-Lock-B `p^α > 10^62`) -/

private theorem pow_rpow_cancel_nat_dw6 {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : 0 < N) :
    (x ^ (1 + 1 / (N : ℝ))) ^ N = x ^ (N + 1) := by
  have hN_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [← Real.rpow_natCast (x ^ _) N, ← Real.rpow_mul hx]
  have hexp : (1 + 1 / (N : ℝ)) * (N : ℝ) = ((N + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hN_r.ne']
  rw [hexp, Real.rpow_natCast]

private theorem inv_nat_zpow_neg_dw6 {N : ℕ} (hN : 0 < N) (W : ℕ) :
    (1 / (N : ℝ)) ^ (-(W : ℤ)) = (N : ℝ) ^ W := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]

private theorem n_lt_p_pow_3alpha_dw6 {n : ℕ} (P : OddPerfectParams n) (hm_lt : P.m < P.p ^ P.α) :
    n < P.p ^ (3 * P.α) := by
  calc n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hm_lt (by decide))
          (pow_pos P.hp_prime.pos P.α)
    _ = P.p ^ (3 * P.α) := by rw [← pow_mul, ← pow_add]; congr 1; ring

private theorem prime_dvd_n_of_dvd_m_dw6 {n r : ℕ} (P : OddPerfectParams n) (hr : r ∣ P.m) :
    r ∣ n := by
  conv_rhs => rw [P.hn_eq]
  exact dvd_mul_of_dvd_right (dvd_pow hr (by decide : 2 ≠ 0)) _

private theorem prime_dvd_n_of_dvd_sv_dw6 {n r : ℕ} (P : OddPerfectParams n) (hr : r ∣ P.s * P.v) :
    r ∣ n :=
  prime_dvd_n_of_dvd_m_dw6 P (dvd_trans hr ⟨P.u, by dsimp only [OddPerfectParams.m]; ring⟩)

private theorem omega_euler_triple_le_dw6 {n : ℕ} (P : OddPerfectParams n) :
    omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) ≤
      omega n + omega ((P.p - 1) / 2) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  have hsub : (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)).primeFactors ⊆
      n.primeFactors ∪ ((P.p - 1) / 2).primeFactors := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_d : q ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq
    have hn_ne : n ≠ 0 := by
      rw [P.hn_eq]
      exact mul_ne_zero (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 (m_pos_dw6 P).ne')
    rcases hq_pr.dvd_mul.mp hq_d with hqb | hqp
    · rcases hq_pr.dvd_mul.mp hqb with hqp1 | hq2sv
      · have hqp1' : q ∣ 2 * ((P.p - 1) / 2) := by
          rwa [show 2 * ((P.p - 1) / 2) = P.p - 1 by have := P.hp4; omega]
        rcases hq_pr.dvd_mul.mp hqp1' with hq2 | hqhalf
        · exact Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq2 h2_dvd_half, hhalf_pos.ne'⟩)
        · exact Finset.mem_union_right _
            (Nat.mem_primeFactors.mpr ⟨hq_pr, hqhalf, hhalf_pos.ne'⟩)
      · rcases hq_pr.dvd_mul.mp hq2sv with hq2s | hqv2
        · rcases hq_pr.dvd_mul.mp hq2s with hq2 | hqs
          · exact Finset.mem_union_right _
              (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq2 h2_dvd_half, hhalf_pos.ne'⟩)
          · exact Finset.mem_union_left _
              (Nat.mem_primeFactors.mpr ⟨hq_pr, prime_dvd_n_of_dvd_sv_dw6 P (dvd_mul_of_dvd_left hqs P.v), hn_ne⟩)
        · exact Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr
              ⟨hq_pr, prime_dvd_n_of_dvd_sv_dw6 P (dvd_mul_of_dvd_right (hq_pr.dvd_of_dvd_pow hqv2) P.s), hn_ne⟩)
    · have hq_dvd_p : q ∣ P.p := hq_pr.dvd_of_dvd_pow hqp
      have hp_dvd_n : P.p ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
      exact Finset.mem_union_left _
        (Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd_p hp_dvd_n, hn_ne⟩)
  unfold omega
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem one_le_omega_half_pred_dw6 {n : ℕ} (P : OddPerfectParams n) :
    1 ≤ omega ((P.p - 1) / 2) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_mem : 2 ∈ ((P.p - 1) / 2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega), by omega⟩
  unfold omega
  exact Finset.card_pos.mpr ⟨2, h2_mem⟩

private theorem alpha_five_sB_direct_baker_dw6
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n sB y : ℕ} (P : OddPerfectParams n)
    (hsB_pos : 0 < sB) (hy_pos : 0 < y)
    (hsB_dvd_s : sB ∣ P.s) (hy_dvd_v : y ∣ P.v)
    (hB_eq : P.p ^ 3 + 1 = 2 * sB * y ^ 2)
    (N : ℕ) (hN : 6 ≤ N) :
    (P.p : ℝ) ^ (N - 5) <
      (C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hp_pos : 0 < P.p := P.hp_prime.pos
  have hn_ne : n ≠ 0 := by
    rw [P.hn_eq]
    exact mul_ne_zero (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 (m_pos_dw6 P).ne')
  have habc_eq : 1 + P.p ^ 3 = 2 * sB * y ^ 2 := by omega
  have hω_le : omega (1 * P.p ^ 3 * (2 * sB * y ^ 2)) ≤ omega n + 1 := by
    have hsub : (1 * P.p ^ 3 * (2 * sB * y ^ 2)).primeFactors ⊆ insert 2 n.primeFactors := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ P.p ^ 3 * (2 * sB * y ^ 2) := by
        simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq
      rcases hq_pr.dvd_mul.mp hqd with hqp3 | hq2sy
      · have hp_dvd_n : P.p ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
        exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
          ⟨hq_pr, dvd_trans (hq_pr.dvd_of_dvd_pow hqp3) hp_dvd_n, hn_ne⟩)
      · rcases hq_pr.dvd_mul.mp hq2sy with hq2s | hqy2
        · rcases hq_pr.dvd_mul.mp hq2s with hq2 | hqsB
          · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hq2))
          · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
              ⟨hq_pr, prime_dvd_n_of_dvd_sv_dw6 P (dvd_mul_of_dvd_left (dvd_trans hqsB hsB_dvd_s) P.v), hn_ne⟩)
        · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr
            ⟨hq_pr, prime_dvd_n_of_dvd_sv_dw6 P
              (dvd_mul_of_dvd_right (dvd_trans (hq_pr.dvd_of_dvd_pow hqy2) hy_dvd_v) P.s), hn_ne⟩)
    unfold omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le 2 n.primeFactors)
  set R : ℕ := radical (1 * P.p ^ 3 * (2 * sB * y ^ 2))
  have hR_le : R ≤ 2 * P.p * sB * y := by
    refine radical_le_of_primeFactors_dvd (by positivity) fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ P.p ^ 3 * (2 * sB * y ^ 2) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq
    rcases hq_pr.dvd_mul.mp hqd with hqp3 | hq2sy
    · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqp3) ⟨2 * sB * y, by ring⟩
    · rcases hq_pr.dvd_mul.mp hq2sy with hq2s | hqy2
      · rcases hq_pr.dvd_mul.mp hq2s with hq2 | hqsB
        · exact dvd_trans hq2 ⟨P.p * sB * y, by ring⟩
        · exact dvd_trans hqsB ⟨2 * P.p * y, by ring⟩
      · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqy2) ⟨2 * P.p * sB, by ring⟩
  have hR2_le : R ^ 2 ≤ 2 * P.p ^ 2 * sB * (2 * sB * y ^ 2) := by
    calc R ^ 2 ≤ (2 * P.p * sB * y) ^ 2 := Nat.pow_le_pow_left hR_le 2
      _ = 2 * P.p ^ 2 * sB * (2 * sB * y ^ 2) := by ring
  have habc := hBaker (1 / (N : ℝ)) (one_div_pos.mpr hN_rpos) 1 (P.p ^ 3) (2 * sB * y ^ 2)
    Nat.zero_lt_one (pow_pos hp_pos 3) habc_eq (Nat.coprime_one_left _)
  rw [inv_nat_zpow_neg_dw6 hN_pos] at habc
  have hW_r : (N : ℝ) ^ omega (1 * P.p ^ 3 * (2 * sB * y ^ 2)) ≤ (N : ℝ) ^ (omega n + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hω_le
  have h1 : ((2 * sB * y ^ 2 : ℕ) : ℝ) <
      (C * (N : ℝ) ^ (omega n + 1)) * (R : ℝ) ^ (1 + 1 / (N : ℝ)) :=
    lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW_r hC.le) (by positivity))
  have hpow2N := pow_lt_pow_left₀ h1 (by positivity) (by omega : 2 * N ≠ 0)
  have hR_pow : ((R : ℝ) ^ (1 + 1 / (N : ℝ))) ^ (2 * N) = ((R ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
    rw [mul_comm 2 N, pow_mul, pow_rpow_cancel_nat_dw6 (Nat.cast_nonneg R) hN_pos,
      ← pow_mul, mul_comm (N + 1) 2, pow_mul, Nat.cast_pow]
  rw [mul_pow, hR_pow] at hpow2N
  have hR2_r : ((R ^ 2 : ℕ) : ℝ) ^ (N + 1) ≤
      ((2 * sB : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * (N + 1)) *
        ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
    have hcast : ((R ^ 2 : ℕ) : ℝ) ≤
        ((2 * sB : ℕ) : ℝ) * (P.p : ℝ) ^ 2 * ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
      have : R ^ 2 ≤ (2 * sB) * P.p ^ 2 * (2 * sB * y ^ 2) := by
        simpa only [show 2 * P.p ^ 2 * sB * (2 * sB * y ^ 2) =
          (2 * sB) * P.p ^ 2 * (2 * sB * y ^ 2) by ring] using hR2_le
      exact_mod_cast this
    calc ((R ^ 2 : ℕ) : ℝ) ^ (N + 1)
        ≤ (((2 * sB : ℕ) : ℝ) * (P.p : ℝ) ^ 2 * ((2 * sB * y ^ 2 : ℕ) : ℝ)) ^ (N + 1) :=
          pow_le_pow_left₀ (by positivity) hcast (N + 1)
      _ = ((2 * sB : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * (N + 1)) *
            ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) := by rw [mul_pow, mul_pow, ← pow_mul]
  have hstep : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N - 1) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) <
      ((C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
        (P.p : ℝ) ^ (2 * (N + 1))) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
    have hL : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N - 1) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) =
        ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (2 * N) := by rw [← pow_add]; congr 1; omega
    rw [hL]
    calc ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (2 * N)
        < (C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((R ^ 2 : ℕ) : ℝ) ^ (N + 1) := hpow2N
      _ ≤ (C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) *
            (((2 * sB : ℕ) : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * (N + 1)) *
              ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left hR2_r (by positivity)
      _ = ((C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
            (P.p : ℝ) ^ (2 * (N + 1))) * ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N + 1) := by ring
  have hcancel : ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N - 1) <
      (C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
        (P.p : ℝ) ^ (2 * (N + 1)) :=
    lt_of_mul_lt_mul_right hstep (by positivity)
  have hp3_le : (P.p : ℝ) ^ (3 * (N - 1)) ≤ ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N - 1) := by
    have hnat : P.p ^ 3 ≤ 2 * sB * y ^ 2 := by omega
    calc (P.p : ℝ) ^ (3 * (N - 1)) = ((P.p ^ 3 : ℕ) : ℝ) ^ (N - 1) := by
          rw [Nat.cast_pow, ← pow_mul]
      _ ≤ ((2 * sB * y ^ 2 : ℕ) : ℝ) ^ (N - 1) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat) (N - 1)
  have hfinal : (P.p : ℝ) ^ (N - 5) * (P.p : ℝ) ^ (2 * (N + 1)) <
      ((C * (N : ℝ) ^ (omega n + 1)) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1)) *
        (P.p : ℝ) ^ (2 * (N + 1)) := by
    have hsplit : (P.p : ℝ) ^ (N - 5) * (P.p : ℝ) ^ (2 * (N + 1)) = (P.p : ℝ) ^ (3 * (N - 1)) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    exact lt_of_le_of_lt hp3_le hcancel
  exact lt_of_mul_lt_mul_right hfinal (by positivity)

private theorem alpha_five_three_factor_direct_baker_dw6
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5)
    (N : ℕ) (hN : 12 ≤ N) :
    (P.p : ℝ) ^ (2 * N - 13) <
      (C * (N : ℝ) ^ (omega n + omega ((P.p - 1) / 2))) ^ (3 * N) * (P.s : ℝ) ^ (N + 1) := by
  have hN_pos : 0 < N := by omega
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have h2_pm1 : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
  have h2_pp1 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  set Wext : ℕ := omega n + omega ((P.p - 1) / 2)
  have hW1 : omega n + 1 ≤ Wext := by
    have := one_le_omega_half_pred_dw6 P; dsimp only [Wext]; omega
  obtain ⟨s₀, s₁, s₂, sB, y₀, z₁, z₂, y,
      hs₀_pos, hs₁_pos, hs₂_pos, hsB_pos, hy₀_pos, hz₁_pos, hz₂_pos, hy_pos,
      hs₀_sf, hs₁_sf, hs₂_sf, hsB_sf, h2sv2, hF0, hF1, hF2, hB_fac, hsBy2, hPs, hPv, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  -- Triple 1 (`sB`, zero `p - 1`):
  have hsB_bd : (P.p : ℝ) ^ (N - 5) <
      (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) := by
    have h1 := alpha_five_sB_direct_baker_dw6 hC hBaker P hsB_pos hy_pos
      ⟨s₂, by linarith⟩ ⟨z₂, by linarith⟩ hB_fac N (by omega)
    have hW_r : (N : ℝ) ^ (omega n + 1) ≤ (N : ℝ) ^ Wext :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hW1
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hW_r hC.le) _) (by positivity))
  -- Common identity `1 + (p - 1) * (2 * P.s * P.v ^ 2) = p ^ 6`:
  set B6 : ℕ := (P.p - 1) * (2 * P.s * P.v ^ 2)
  have hB6_eq1 : B6 = (P.p - 1) * (P.p + 1) * (s₁ * s₂) * (z₁ * z₂) ^ 2 := by
    dsimp only [B6]; rw [h2sv2, hF1, hF2]; ring
  have hB6_eq2 : B6 = (P.p - 1) * (2 * s₀ * y₀ ^ 2) * (P.p ^ 2 - P.p + 1) * (s₂ * z₂ ^ 2) := by
    dsimp only [B6]
    have hp1 : P.p + 1 = 2 * s₀ * y₀ ^ 2 := by rw [← h2_pp1, hF0]; ring
    rw [h2sv2, hp1, hF2]; ring
  have habc6_eq : 1 + B6 = P.p ^ 6 := by
    have h := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    rw [P.hsigma_p, hα5] at h
    exact h
  have hB6_pos : 0 < B6 :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  have hω6 : omega (1 * B6 * P.p ^ 6) ≤ Wext := by
    have h := omega_euler_triple_le_dw6 P
    simpa only [hα5, B6] using h
  have habc6 := hBaker (1 / (N : ℝ)) (one_div_pos.mpr hN_rpos) 1 B6 (P.p ^ 6)
    Nat.zero_lt_one hB6_pos habc6_eq (Nat.coprime_one_left _)
  rw [inv_nat_zpow_neg_dw6 hN_pos] at habc6
  set R6 : ℕ := radical (1 * B6 * P.p ^ 6)
  have h6_base : (P.p : ℝ) ^ (12 * N) < (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
    have hW_r : (N : ℝ) ^ omega (1 * B6 * P.p ^ 6) ≤ (N : ℝ) ^ Wext :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hω6
    have h1 : ((P.p ^ 6 : ℕ) : ℝ) < (C * (N : ℝ) ^ Wext) * (R6 : ℝ) ^ (1 + 1 / (N : ℝ)) :=
      lt_of_lt_of_le habc6 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hW_r hC.le) (by positivity))
    have hpow := pow_lt_pow_left₀ h1 (by positivity) (by omega : 2 * N ≠ 0)
    have hR_pow : ((R6 : ℝ) ^ (1 + 1 / (N : ℝ))) ^ (2 * N) = ((R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
      rw [mul_comm 2 N, pow_mul, pow_rpow_cancel_nat_dw6 (Nat.cast_nonneg R6) hN_pos,
        ← pow_mul, mul_comm (N + 1) 2, pow_mul, Nat.cast_pow]
    rw [Nat.cast_pow, ← pow_mul, mul_pow, hR_pow] at hpow
    simpa only [show 6 * (2 * N) = 12 * N by ring] using hpow
  -- Triple 2 (`s₁ * s₂`): `16 * R6 ^ 2 < P.p ^ 10 * (s₁ * s₂)`
  set R₁₂ : ℕ := P.p * ((P.p - 1) / 2) * ((P.p + 1) / 2) * s₁ * z₁ * s₂ * z₂
  have hR6_le_R12 : R6 ≤ R₁₂ := by
    have hR12_pos : 0 < R₁₂ := by
      have h1 : 0 < (P.p - 1) / 2 := by omega
      have h2 : 0 < (P.p + 1) / 2 := by omega
      dsimp only [R₁₂]; positivity
    refine radical_le_of_primeFactors_dvd hR12_pos fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ B6 * P.p ^ 6 := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq
    rw [hB6_eq1] at hqd
    have hR12_eq : R₁₂ = P.p * ((P.p - 1) / 2) * ((P.p + 1) / 2) * s₁ * z₁ * s₂ * z₂ := rfl
    have hD_p : P.p ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _
    have hD_hm : (P.p - 1) / 2 ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    have hD_hp : (P.p + 1) / 2 ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    have hD_s1 : s₁ ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    have hD_z1 : z₁ ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hD_s2 : s₂ ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hD_z2 : z₂ ∣ R₁₂ := by rw [hR12_eq]; exact dvd_mul_left _ _
    rcases hq_pr.dvd_mul.mp hqd with hqb | hqp6
    · rcases hq_pr.dvd_mul.mp hqb with hqb1 | hqz2
      · rcases hq_pr.dvd_mul.mp hqb1 with hqp12 | hqs12
        · rcases hq_pr.dvd_mul.mp hqp12 with hqm1 | hqp1
          · rw [← h2_pm1] at hqm1
            rcases hq_pr.dvd_mul.mp hqm1 with hq2 | hqhm
            · exact dvd_trans (dvd_trans hq2 h2_dvd_half) hD_hm
            · exact dvd_trans hqhm hD_hm
          · rw [← h2_pp1] at hqp1
            rcases hq_pr.dvd_mul.mp hqp1 with hq2 | hqhp
            · exact dvd_trans (dvd_trans hq2 h2_dvd_half) hD_hm
            · exact dvd_trans hqhp hD_hp
        · rcases hq_pr.dvd_mul.mp hqs12 with hqs1 | hqs2
          · exact dvd_trans hqs1 hD_s1
          · exact dvd_trans hqs2 hD_s2
      · rcases hq_pr.dvd_mul.mp (hq_pr.dvd_of_dvd_pow hqz2) with hqz1 | hqz2'
        · exact dvd_trans hqz1 hD_z1
        · exact dvd_trans hqz2' hD_z2
    · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqp6) hD_p
  have h16R_lt : 16 * R6 ^ 2 < P.p ^ 10 * (s₁ * s₂) := by
    have h16R12 : 16 * R₁₂ ^ 2 = P.p ^ 2 * (s₁ * s₂) * (((P.p - 1) * (P.p + 1)) * B6) := by
      have h1 : 16 * R₁₂ ^ 2 = P.p ^ 2 * (s₁ * s₂) *
          (((2 * ((P.p - 1) / 2)) * (2 * ((P.p + 1) / 2))) *
            ((2 * ((P.p - 1) / 2)) * (2 * ((P.p + 1) / 2)) * (s₁ * s₂) * (z₁ * z₂) ^ 2)) := by
        dsimp only [R₁₂]; ring
      rw [h2_pm1, h2_pp1, ← hB6_eq1] at h1; exact h1
    have hlt1 : (P.p - 1) * (P.p + 1) < P.p ^ 2 := by
      have h1 : (P.p - 1) * (P.p + 1) + 1 = P.p ^ 2 := by
        set k := P.p - 1
        have hpk : P.p = k + 1 := by dsimp only [k]; omega
        rw [hpk]; ring
      omega
    have hlt2 : B6 < P.p ^ 6 := by omega
    calc 16 * R6 ^ 2 ≤ 16 * R₁₂ ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hR6_le_R12 2)
      _ = P.p ^ 2 * (s₁ * s₂) * (((P.p - 1) * (P.p + 1)) * B6) := h16R12
      _ < P.p ^ 2 * (s₁ * s₂) * (P.p ^ 2 * P.p ^ 6) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2)
            (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (Nat.mul_pos hs₁_pos hs₂_pos))
      _ = P.p ^ 10 * (s₁ * s₂) := by ring
  have hs12_bd : (16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * N - 10) <
      (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1) := by
    have h1 : ((16 * R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) < ((P.p ^ 10 * (s₁ * s₂) : ℕ) : ℝ) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast h16R_lt) (by positivity) (Nat.succ_ne_zero N)
    have hcomb : ((16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * N - 10)) * (P.p : ℝ) ^ (10 * (N + 1)) <
        ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (10 * (N + 1)) := by
      have hL : ((16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * N - 10)) * (P.p : ℝ) ^ (10 * (N + 1)) =
          (16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (12 * N) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hL]
      calc (16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (12 * N)
          < (16 : ℝ) ^ (N + 1) * ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((R6 ^ 2 : ℕ) : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left h6_base (by positivity)
        _ = (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((16 * R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
            rw [Nat.cast_mul, mul_pow]; push_cast; ring
        _ < (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((P.p ^ 10 * (s₁ * s₂) : ℕ) : ℝ) ^ (N + 1) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (10 * (N + 1)) := by
            rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]; ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Triple 3 (`s₀ * s₂`): `8 * R6 ^ 2 < P.p ^ 11 * (s₀ * s₂)`
  set R₀₂ : ℕ := P.p * ((P.p - 1) / 2) * (P.p ^ 2 - P.p + 1) * s₀ * y₀ * s₂ * z₂
  have hR6_le_R02 : R6 ≤ R₀₂ := by
    have hR02_pos : 0 < R₀₂ := by
      have h1 : 0 < (P.p - 1) / 2 := by omega
      have h2 : 0 < P.p ^ 2 - P.p + 1 := Nat.succ_pos _
      dsimp only [R₀₂]; positivity
    refine radical_le_of_primeFactors_dvd hR02_pos fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ B6 * P.p ^ 6 := by simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hq
    rw [hB6_eq2] at hqd
    have hR02_eq : R₀₂ = P.p * ((P.p - 1) / 2) * (P.p ^ 2 - P.p + 1) * s₀ * y₀ * s₂ * z₂ := rfl
    have hD_p : P.p ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _) _
    have hD_h : (P.p - 1) / 2 ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _) _
    have hD_q : P.p ^ 2 - P.p + 1 ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
    have hD_s0 : s₀ ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
    have hD_y0 : y₀ ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hD_s2 : s₂ ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hD_z2 : z₂ ∣ R₀₂ := by rw [hR02_eq]; exact dvd_mul_left _ _
    rcases hq_pr.dvd_mul.mp hqd with hqb | hqp6
    · rcases hq_pr.dvd_mul.mp hqb with hqb1 | hqs2z2
      · rcases hq_pr.dvd_mul.mp hqb1 with hqb2 | hqq2
        · rcases hq_pr.dvd_mul.mp hqb2 with hqm1 | hq2sy
          · rw [← h2_pm1] at hqm1
            rcases hq_pr.dvd_mul.mp hqm1 with hq2 | hqhm
            · exact dvd_trans (dvd_trans hq2 h2_dvd_half) hD_h
            · exact dvd_trans hqhm hD_h
          · rcases hq_pr.dvd_mul.mp hq2sy with hq2s0 | hqy02
            · rcases hq_pr.dvd_mul.mp hq2s0 with hq2 | hqs0
              · exact dvd_trans (dvd_trans hq2 h2_dvd_half) hD_h
              · exact dvd_trans hqs0 hD_s0
            · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqy02) hD_y0
        · exact dvd_trans hqq2 hD_q
      · rcases hq_pr.dvd_mul.mp hqs2z2 with hqs2 | hqz22
        · exact dvd_trans hqs2 hD_s2
        · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqz22) hD_z2
    · exact dvd_trans (hq_pr.dvd_of_dvd_pow hqp6) hD_p
  have h8R_lt : 8 * R6 ^ 2 < P.p ^ 11 * (s₀ * s₂) := by
    have h8R02 : 8 * R₀₂ ^ 2 = P.p ^ 2 * (s₀ * s₂) * (((P.p - 1) * (P.p ^ 2 - P.p + 1)) * B6) := by
      have h1 : 8 * R₀₂ ^ 2 = P.p ^ 2 * (s₀ * s₂) *
          (((2 * ((P.p - 1) / 2)) * (P.p ^ 2 - P.p + 1)) *
            ((2 * ((P.p - 1) / 2)) * (2 * s₀ * y₀ ^ 2) * (P.p ^ 2 - P.p + 1) * (s₂ * z₂ ^ 2))) := by
        dsimp only [R₀₂]; ring
      rw [h2_pm1, ← hB6_eq2] at h1; exact h1
    have hlt1 : (P.p - 1) * (P.p ^ 2 - P.p + 1) < P.p ^ 3 := by
      have hp_le_sq : P.p ≤ P.p ^ 2 := by
        simpa only [sq] using Nat.le_mul_of_pos_right P.p P.hp_prime.pos
      have h1 : P.p ^ 2 - P.p + 1 ≤ P.p ^ 2 := by omega
      calc (P.p - 1) * (P.p ^ 2 - P.p + 1) ≤ (P.p - 1) * P.p ^ 2 := Nat.mul_le_mul_left _ h1
        _ < P.p * P.p ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos P.hp_prime.pos 2)
        _ = P.p ^ 3 := by ring
    have hlt2 : B6 < P.p ^ 6 := by omega
    calc 8 * R6 ^ 2 ≤ 8 * R₀₂ ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hR6_le_R02 2)
      _ = P.p ^ 2 * (s₀ * s₂) * (((P.p - 1) * (P.p ^ 2 - P.p + 1)) * B6) := h8R02
      _ < P.p ^ 2 * (s₀ * s₂) * (P.p ^ 3 * P.p ^ 6) :=
          Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt hlt1 hlt2)
            (Nat.mul_pos (pow_pos P.hp_prime.pos 2) (Nat.mul_pos hs₀_pos hs₂_pos))
      _ = P.p ^ 11 * (s₀ * s₂) := by ring
  have hs02_bd : (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N - 11) <
      (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1) := by
    have h1 : ((8 * R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) < ((P.p ^ 11 * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) :=
      pow_lt_pow_left₀ (by exact_mod_cast h8R_lt) (by positivity) (Nat.succ_ne_zero N)
    have hcomb : ((8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N - 11)) * (P.p : ℝ) ^ (11 * (N + 1)) <
        ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (11 * (N + 1)) := by
      have hL : ((8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N - 11)) * (P.p : ℝ) ^ (11 * (N + 1)) =
          (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (12 * N) := by
        rw [mul_assoc, ← pow_add]; congr 2; omega
      rw [hL]
      calc (8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (12 * N)
          < (8 : ℝ) ^ (N + 1) * ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((R6 ^ 2 : ℕ) : ℝ) ^ (N + 1)) :=
            mul_lt_mul_of_pos_left h6_base (by positivity)
        _ = (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((8 * R6 ^ 2 : ℕ) : ℝ) ^ (N + 1) := by
            rw [Nat.cast_mul, mul_pow]; push_cast; ring
        _ < (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((P.p ^ 11 * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) :=
            mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1)) * (P.p : ℝ) ^ (11 * (N + 1)) := by
            rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul]; ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Multiply all 3 bounds and use `sB * (s₁ * s₂) * (s₀ * s₂) = g ^ 2 * P.s ^ 2 ≤ 9 * P.s ^ 2`:
  have hpair := alpha_five_pairwise_product_and_eisenstein_tight P hα5
    hs₀_pos hs₁_pos hs₂_pos hsB_pos hy₀_pos hz₁_pos hz₂_pos hy_pos
    hs₀_sf hs₁_sf hs₂_sf hsB_sf hF0 hF1 hF2 hsBy2 hPs
  have hg_le3 : Nat.gcd s₀ s₁ ≤ 3 := Nat.le_of_dvd (by decide) hpair.1
  have hprod_le : (2 * sB) * (s₁ * s₂) * (s₀ * s₂) ≤ 128 * P.s ^ 2 := by
    have heq : (2 * sB) * (s₁ * s₂) * (s₀ * s₂) = 2 * (Nat.gcd s₀ s₁) ^ 2 * P.s ^ 2 := by
      have h1 : sB * (Nat.gcd s₀ s₁) ^ 2 = s₀ * s₁ := hpair.2.1
      calc (2 * sB) * (s₁ * s₂) * (s₀ * s₂) = 2 * sB * (s₀ * s₁) * s₂ ^ 2 := by ring
        _ = 2 * sB * (sB * (Nat.gcd s₀ s₁) ^ 2) * s₂ ^ 2 := by rw [← h1]
        _ = 2 * (Nat.gcd s₀ s₁) ^ 2 * (s₂ * sB) ^ 2 := by ring
        _ = 2 * (Nat.gcd s₀ s₁) ^ 2 * P.s ^ 2 := by rw [hPs]
    rw [heq]
    have h18 : 2 * (Nat.gcd s₀ s₁) ^ 2 ≤ 128 :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hg_le3 2)) (by decide)
    exact Nat.mul_le_mul_right _ h18
  have hprod_lt : (128 : ℝ) ^ (N + 1) * ((P.p : ℝ) ^ (2 * N - 13)) ^ 2 <
      (128 : ℝ) ^ (N + 1) * ((C * (N : ℝ) ^ Wext) ^ (3 * N) * (P.s : ℝ) ^ (N + 1)) ^ 2 := by
    have h3 := mul_lt_mul'' (mul_lt_mul'' hsB_bd hs12_bd (by positivity) (by positivity))
      hs02_bd (by positivity) (by positivity)
    have hL : (P.p : ℝ) ^ (N - 5) * ((16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * N - 10)) *
        ((8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N - 11)) =
        (128 : ℝ) ^ (N + 1) * ((P.p : ℝ) ^ (2 * N - 13)) ^ 2 := by
      have h128 : (16 : ℝ) ^ (N + 1) * (8 : ℝ) ^ (N + 1) = (128 : ℝ) ^ (N + 1) := by
        rw [← mul_pow]; norm_num
      have hp_eq : (P.p : ℝ) ^ (N - 5) * (P.p : ℝ) ^ (2 * N - 10) * (P.p : ℝ) ^ (N - 11) =
          ((P.p : ℝ) ^ (2 * N - 13)) ^ 2 := by
        rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; omega
      calc (P.p : ℝ) ^ (N - 5) * ((16 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (2 * N - 10)) *
              ((8 : ℝ) ^ (N + 1) * (P.p : ℝ) ^ (N - 11))
          = ((16 : ℝ) ^ (N + 1) * (8 : ℝ) ^ (N + 1)) *
              ((P.p : ℝ) ^ (N - 5) * (P.p : ℝ) ^ (2 * N - 10) * (P.p : ℝ) ^ (N - 11)) := by ring
        _ = (128 : ℝ) ^ (N + 1) * ((P.p : ℝ) ^ (2 * N - 13)) ^ 2 := by rw [h128, hp_eq]
    have hR : (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
        ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1)) *
        ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1)) ≤
        (128 : ℝ) ^ (N + 1) * ((C * (N : ℝ) ^ Wext) ^ (3 * N) * (P.s : ℝ) ^ (N + 1)) ^ 2 := by
      have hprod_r : (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) ≤
          (128 : ℝ) ^ (N + 1) * ((P.s : ℝ) ^ (N + 1)) ^ 2 := by
        have hcast : (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ≤ 128 * (P.s : ℝ) ^ 2 := by
          exact_mod_cast hprod_le
        calc (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1)
            ≤ (128 * (P.s : ℝ) ^ 2) ^ (N + 1) := pow_le_pow_left₀ (by positivity) hcast (N + 1)
          _ = (128 : ℝ) ^ (N + 1) * ((P.s : ℝ) ^ (N + 1)) ^ 2 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (N + 1)]
      have hrew : (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
          ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1)) *
          ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1)) =
          ((C * (N : ℝ) ^ Wext) ^ (3 * N)) ^ 2 *
            (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) := by
        have h6 : ((C * (N : ℝ) ^ Wext) ^ (2 * N)) * ((C * (N : ℝ) ^ Wext) ^ (2 * N)) *
            ((C * (N : ℝ) ^ Wext) ^ (2 * N)) = ((C * (N : ℝ) ^ Wext) ^ (3 * N)) ^ 2 := by
          rw [← pow_add, ← pow_add, ← pow_mul]; congr 1; ring
        have hs_eq : ((2 * sB : ℕ) : ℝ) ^ (N + 1) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1) *
            ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1) =
            (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) := by
          rw [← mul_pow, ← mul_pow]; push_cast; rfl
        calc (C * (N : ℝ) ^ Wext) ^ (2 * N) * ((2 * sB : ℕ) : ℝ) ^ (N + 1) *
                ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1)) *
                ((C * (N : ℝ) ^ Wext) ^ (2 * N) * ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1))
            = ((C * (N : ℝ) ^ Wext) ^ (2 * N) * (C * (N : ℝ) ^ Wext) ^ (2 * N) *
                (C * (N : ℝ) ^ Wext) ^ (2 * N)) *
                (((2 * sB : ℕ) : ℝ) ^ (N + 1) * ((s₁ * s₂ : ℕ) : ℝ) ^ (N + 1) *
                  ((s₀ * s₂ : ℕ) : ℝ) ^ (N + 1)) := by ring
          _ = ((C * (N : ℝ) ^ Wext) ^ (3 * N)) ^ 2 *
                (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1) := by rw [h6, hs_eq]
      rw [hrew]
      calc ((C * (N : ℝ) ^ Wext) ^ (3 * N)) ^ 2 *
              (((2 * sB) * (s₁ * s₂) * (s₀ * s₂) : ℕ) : ℝ) ^ (N + 1)
          ≤ ((C * (N : ℝ) ^ Wext) ^ (3 * N)) ^ 2 * ((128 : ℝ) ^ (N + 1) * ((P.s : ℝ) ^ (N + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_r (by positivity)
        _ = (128 : ℝ) ^ (N + 1) * ((C * (N : ℝ) ^ Wext) ^ (3 * N) * (P.s : ℝ) ^ (N + 1)) ^ 2 := by
            rw [mul_pow]; ring
    rw [← hL]
    exact lt_of_lt_of_le h3 hR
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity)
    (lt_of_mul_lt_mul_left hprod_lt (by positivity))

/-- **Block 4 (Theorem 4.1 — `α = 5` Lock B Zero-BPF Direct Baker Nuclear Impossibilities)**:
For EVERY `α = 5` Lock B odd perfect number (`P.α = 5 ∧ P.m < P.p ^ 5`, including `3 ∣ n`) under
`BakerExplicitABCAtStmt C` and `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), with **ZERO
prime-product `BPF` table** and strictly **non-vacuous** `P.s` ranges (respecting `39 ≤ P.s` from
`alpha_five_exact_three_factorization`):
1. **(Pure `omega n` via `1 + P.p ^ 3 = 2 * sB * y ^ 2`, ZERO `omega ((P.p - 1) / 2)` bound!)**:
   kills all 6 exact regimes:
   - `omega n ≤ 38 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6`
   - `omega n ≤ 37 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 10`
   - `omega n ≤ 10 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 93`
   - `omega n ≤ 10 ∧ P.s ≤ 10 ^ 6 ∧ C ≤ 10 ^ 44`
   - `omega n ≤ 27 ∧ C ≤ 6 / 5 ∧ P.s ^ 4 ≤ P.p`
   - `omega n ≤ 15 ∧ C ≤ 6 / 5 ∧ P.s ^ 2 ≤ P.p`
2. **(Full 3-factor miracle in `W_ext := omega n + omega ((P.p - 1) / 2)`, ZERO BPF)**:
   honestly accounting for the prime factors of `(P.p - 1) / 2` in `1 + (p - 1) σ(p ^ 5) = p ^ 6`,
   kills all 5 exact regimes:
   - `W_ext ≤ 50 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6`
   - `W_ext ≤ 11 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 205`
   - `W_ext ≤ 11 ∧ P.s ≤ 10 ^ 6 ∧ C ≤ 10 ^ 67`
   - `W_ext ≤ 21 ∧ C ≤ 6 / 5 ∧ P.s ≤ P.p`
   - `W_ext ≤ 35 ∧ C ≤ 6 / 5 ∧ P.s ^ 2 ≤ P.p`. -/
theorem lock_b_alpha_five_zero_bpf_direct_baker_impossible
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) (hm_lt : P.m < P.p ^ 5) :
    let Wext := omega n + omega ((P.p - 1) / 2)
    ((omega n ≤ 38 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6) ∨
     (omega n ≤ 37 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 10) ∨
     (omega n ≤ 10 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 93) ∨
     (omega n ≤ 10 ∧ P.s ≤ 10 ^ 6 ∧ C ≤ (10 : ℝ) ^ 44) ∨
     (omega n ≤ 27 ∧ C ≤ 6 / 5 ∧ P.s ^ 4 ≤ P.p) ∨
     (omega n ≤ 15 ∧ C ≤ 6 / 5 ∧ P.s ^ 2 ≤ P.p) ∨
     (Wext ≤ 50 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 6) ∨
     (Wext ≤ 11 ∧ C ≤ 6 / 5 ∧ P.s ≤ 10 ^ 205) ∨
     (Wext ≤ 11 ∧ P.s ≤ 10 ^ 6 ∧ C ≤ (10 : ℝ) ^ 67) ∨
     (Wext ≤ 21 ∧ C ≤ 6 / 5 ∧ P.s ≤ P.p) ∨
     (Wext ≤ 35 ∧ C ≤ 6 / 5 ∧ P.s ^ 2 ≤ P.p)) → False := by
  intro Wext hcases
  have hp15 : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ 15 := by
    have hn1 : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have hn2 : n < P.p ^ 15 := by
      have := n_lt_p_pow_3alpha_dw6 P (hα5.symm ▸ hm_lt)
      simpa only [hα5] using this
    exact_mod_cast lt_trans hn1 hn2
  obtain ⟨_, _, s₂, sB, _, _, z₂, y, _, _, hs₂_pos, hsB_pos, _, _, _, hy_pos,
      _, _, _, _, _, _, _, _, hB_fac, _, hPs, hPv, _⟩ :=
    alpha_five_exact_three_factorization n P hα5
  have hsB_le_s : sB ≤ P.s := by rw [hPs]; exact Nat.le_mul_of_pos_left sB hs₂_pos
  have h65_25 : ((6 / 5 : ℝ)) ^ 25 ≤ (10 : ℝ) ^ 2 := by norm_num
  have h2_23 : (2 : ℝ) ^ 23 ≤ (10 : ℝ) ^ 7 := by norm_num
  -- Clean elimination helper for Part (A):
  -- From `p^Ep < C^(2N*thD) * N^(2N*thD*(W+1)) * 2^((N+1)*thD) * 10^(kS*(N+1)*thD)`:
  have hkillA : ∀ (N W kS thN thD rN sN rC sC : ℕ) (Cub : ℝ),
      6 ≤ N → omega n ≤ W → C ≤ Cub → 0 < Cub → 0 < rN → 0 < rC → 0 < thD → thN ≤ 1 →
      (thN = 0 → P.s ≤ 10 ^ kS) → (thN = 1 → kS = 0 ∧ P.s ^ thD ≤ P.p) →
      (N : ℝ) ^ rN ≤ (10 : ℝ) ^ sN → Cub ^ rC ≤ (10 : ℝ) ^ sC →
      (N + 1) * thN < (N - 5) * thD →
      30 * N * thD * (sC * rN * 23 + (W + 1) * sN * rC * 23) +
        15 * (N + 1) * thD * (7 * rN * rC + kS * 23 * rN * rC) ≤
        2200 * ((N - 5) * thD - (N + 1) * thN) * 23 * rN * rC → False := by
    intro N W kS thN thD rN sN rC sC Cub hN6 hW hCub hCub_pos hrN hrC hthD hthN1 hS0 hS1 hN_ub hC_ub hgap hnum
    have hsb := alpha_five_sB_direct_baker_dw6 hC hBaker P hsB_pos hy_pos
      ⟨s₂, by linarith⟩ ⟨z₂, by linarith⟩ hB_fac N hN6
    have hsB_r : ((2 * sB : ℕ) : ℝ) ≤ 2 * (P.s : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hsB_le_s
    have hbase : (P.p : ℝ) ^ (N - 5) <
        (Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N) * (2 * (P.s : ℝ)) ^ (N + 1) := by
      have h1 : C * (N : ℝ) ^ (omega n + 1) ≤ Cub * (N : ℝ) ^ (W + 1) :=
        mul_le_mul hCub (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega))
          (by positivity) hCub_pos.le
      exact lt_of_lt_of_le hsb (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
        (pow_le_pow_left₀ (by positivity) hsB_r _) (by positivity) (by positivity))
    set Ep := (N - 5) * thD - (N + 1) * thN
    have hstep : (P.p : ℝ) ^ Ep <
        (Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 * (10 : ℝ) ^ kS) ^ ((N + 1) * thD) := by
      have hth := pow_lt_pow_left₀ hbase (by positivity) hthD.ne'
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hth
      rcases Nat.eq_zero_or_pos thN with rfl | hthN_pos
      · have hs_le : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hS0 rfl
        have hEp : Ep = (N - 5) * thD := by dsimp only [Ep]; omega
        rw [hEp]
        exact lt_of_lt_of_le hth (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hs_le (by norm_num)) _)
          (by positivity))
      · have hth1 : thN = 1 := by omega
        obtain ⟨hk0, hsthd⟩ := hS1 hth1
        have hsthd_r : (P.s : ℝ) ^ thD ≤ (P.p : ℝ) := by exact_mod_cast hsthd
        have hs_pow : (P.s : ℝ) ^ ((N + 1) * thD) ≤ (P.p : ℝ) ^ ((N + 1) * thN) := by
          rw [hth1, mul_one, mul_comm (N + 1) thD, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hsthd_r (N + 1)
        have hcomb : (P.p : ℝ) ^ Ep * (P.p : ℝ) ^ ((N + 1) * thN) <
            ((Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 * (10 : ℝ) ^ kS) ^ ((N + 1) * thD)) *
              (P.p : ℝ) ^ ((N + 1) * thN) := by
          have hL : (P.p : ℝ) ^ Ep * (P.p : ℝ) ^ ((N + 1) * thN) = (P.p : ℝ) ^ ((N - 5) * thD) := by
            rw [← pow_add]; congr 1; dsimp only [Ep]; omega
          rw [hL, hk0, pow_zero, mul_one]
          calc (P.p : ℝ) ^ ((N - 5) * thD)
              < (Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 * (P.s : ℝ)) ^ ((N + 1) * thD) := hth
            _ = (Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 : ℝ) ^ ((N + 1) * thD) *
                  (P.s : ℝ) ^ ((N + 1) * thD) := by rw [mul_pow 2 (P.s : ℝ)]; ring
            _ ≤ ((Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 : ℝ) ^ ((N + 1) * thD)) *
                  (P.p : ℝ) ^ ((N + 1) * thN) :=
                mul_le_mul_of_nonneg_left hs_pow (by positivity)
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
    set M : ℕ := 23 * rN * rC
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have hL10 : (10 : ℝ) ^ (2200 * Ep * M) < ((P.p : ℝ) ^ Ep) ^ (15 * M) := by
      have h1 := pow_lt_pow_left₀ hp15 (by positivity) (show Ep * M ≠ 0 by
        exact Nat.mul_ne_zero (by dsimp only [Ep]; omega) hM_pos.ne')
      rw [← pow_mul, ← pow_mul] at h1
      simpa only [show 2200 * (Ep * M) = 2200 * Ep * M by ring,
        show 15 * (Ep * M) = Ep * (15 * M) by ring, pow_mul] using h1
    have hR10 : ((Cub * (N : ℝ) ^ (W + 1)) ^ (2 * N * thD) * (2 * (10 : ℝ) ^ kS) ^ ((N + 1) * thD)) ^ (15 * M) ≤
        (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23 + (W + 1) * sN * rC * 23) +
          15 * (N + 1) * thD * (7 * rN * rC + kS * 23 * rN * rC)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, ← pow_mul (N : ℝ), ← pow_mul (10 : ℝ)]
      have hC_p : Cub ^ (2 * N * thD * (15 * M)) ≤ (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23)) := by
        have h1 : 2 * N * thD * (15 * M) = rC * (30 * N * thD * rN * 23) := by dsimp only [M]; ring
        rw [h1, pow_mul]
        calc (Cub ^ rC) ^ (30 * N * thD * rN * 23)
            ≤ ((10 : ℝ) ^ sC) ^ (30 * N * thD * rN * 23) := pow_le_pow_left₀ (by positivity) hC_ub _
          _ = (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23)) := by rw [← pow_mul]; congr 1; ring
      have hN_p : (N : ℝ) ^ ((W + 1) * (2 * N * thD * (15 * M))) ≤
          (10 : ℝ) ^ (30 * N * thD * ((W + 1) * sN * rC * 23)) := by
        have h1 : (W + 1) * (2 * N * thD * (15 * M)) = rN * (30 * N * thD * (W + 1) * rC * 23) := by
          dsimp only [M]; ring
        rw [h1, pow_mul]
        calc ((N : ℝ) ^ rN) ^ (30 * N * thD * (W + 1) * rC * 23)
            ≤ ((10 : ℝ) ^ sN) ^ (30 * N * thD * (W + 1) * rC * 23) := pow_le_pow_left₀ (by positivity) hN_ub _
          _ = (10 : ℝ) ^ (30 * N * thD * ((W + 1) * sN * rC * 23)) := by rw [← pow_mul]; congr 1; ring
      have h2_p : (2 : ℝ) ^ ((N + 1) * thD * (15 * M)) ≤ (10 : ℝ) ^ (15 * (N + 1) * thD * (7 * rN * rC)) := by
        have h1 : (N + 1) * thD * (15 * M) = 23 * (15 * (N + 1) * thD * rN * rC) := by dsimp only [M]; ring
        rw [h1, pow_mul]
        calc ((2 : ℝ) ^ 23) ^ (15 * (N + 1) * thD * rN * rC)
            ≤ ((10 : ℝ) ^ 7) ^ (15 * (N + 1) * thD * rN * rC) := pow_le_pow_left₀ (by positivity) h2_23 _
          _ = (10 : ℝ) ^ (15 * (N + 1) * thD * (7 * rN * rC)) := by rw [← pow_mul]; congr 1; ring
      have h10_p : (10 : ℝ) ^ (kS * ((N + 1) * thD * (15 * M))) =
          (10 : ℝ) ^ (15 * (N + 1) * thD * (kS * 23 * rN * rC)) := by congr 1; dsimp only [M]; ring
      rw [h10_p]
      calc Cub ^ (2 * N * thD * (15 * M)) * (N : ℝ) ^ ((W + 1) * (2 * N * thD * (15 * M))) *
              ((2 : ℝ) ^ ((N + 1) * thD * (15 * M)) * (10 : ℝ) ^ (15 * (N + 1) * thD * (kS * 23 * rN * rC)))
          ≤ (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23)) *
              (10 : ℝ) ^ (30 * N * thD * ((W + 1) * sN * rC * 23)) *
              ((10 : ℝ) ^ (15 * (N + 1) * thD * (7 * rN * rC)) *
                (10 : ℝ) ^ (15 * (N + 1) * thD * (kS * 23 * rN * rC))) :=
            mul_le_mul (mul_le_mul hC_p hN_p (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_right h2_p (by positivity)) (by positivity) (by positivity)
        _ = (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23 + (W + 1) * sN * rC * 23) +
              15 * (N + 1) * thD * (7 * rN * rC + kS * 23 * rN * rC)) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
    have hlt_10 : (10 : ℝ) ^ (2200 * Ep * M) <
        (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23 + (W + 1) * sN * rC * 23) +
          15 * (N + 1) * thD * (7 * rN * rC + kS * 23 * rN * rC)) :=
      lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity) (by omega))) hR10
    have hle_10 : (10 : ℝ) ^ (30 * N * thD * (sC * rN * 23 + (W + 1) * sN * rC * 23) +
          15 * (N + 1) * thD * (7 * rN * rC + kS * 23 * rN * rC)) ≤
        (10 : ℝ) ^ (2200 * Ep * M) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [Ep, M]; simpa only [mul_assoc] using hnum)
    exact not_lt_of_ge hle_10 hlt_10
  -- Clean elimination helper for Part (B) (3-factor miracle in `Wext`):
  have hkillB : ∀ (N W kS thN thD rN sN rC sC : ℕ) (Cub : ℝ),
      12 ≤ N → Wext ≤ W → C ≤ Cub → 0 < Cub → 0 < rN → 0 < rC → 0 < thD → thN ≤ 1 →
      (thN = 0 → P.s ≤ 10 ^ kS) → (thN = 1 → kS = 0 ∧ P.s ^ thD ≤ P.p) →
      (N : ℝ) ^ rN ≤ (10 : ℝ) ^ sN → Cub ^ rC ≤ (10 : ℝ) ^ sC →
      (N + 1) * thN < (2 * N - 13) * thD →
      45 * N * thD * (sC * rN + W * sN * rC) + 15 * (N + 1) * thD * kS * rN * rC ≤
        2200 * ((2 * N - 13) * thD - (N + 1) * thN) * rN * rC → False := by
    intro N W kS thN thD rN sN rC sC Cub hN12 hW hCub hCub_pos hrN hrC hthD hthN1 hS0 hS1 hN_ub hC_ub hgap hnum
    have h3f := alpha_five_three_factor_direct_baker_dw6 hC hBaker P hα5 N hN12
    have hbase : (P.p : ℝ) ^ (2 * N - 13) <
        (Cub * (N : ℝ) ^ W) ^ (3 * N) * (P.s : ℝ) ^ (N + 1) := by
      have h1 : C * (N : ℝ) ^ Wext ≤ Cub * (N : ℝ) ^ W :=
        mul_le_mul hCub (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) hW)
          (by positivity) hCub_pos.le
      exact lt_of_lt_of_le h3f (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 _) (by positivity))
    set Ep := (2 * N - 13) * thD - (N + 1) * thN
    have hstep : (P.p : ℝ) ^ Ep <
        (Cub * (N : ℝ) ^ W) ^ (3 * N * thD) * ((10 : ℝ) ^ kS) ^ ((N + 1) * thD) := by
      have hth := pow_lt_pow_left₀ hbase (by positivity) hthD.ne'
      rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul] at hth
      rcases Nat.eq_zero_or_pos thN with rfl | hthN_pos
      · have hs_le : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hS0 rfl
        have hEp : Ep = (2 * N - 13) * thD := by dsimp only [Ep]; omega
        rw [hEp]
        exact lt_of_lt_of_le hth (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hs_le _) (by positivity))
      · have hth1 : thN = 1 := by omega
        obtain ⟨hk0, hsthd⟩ := hS1 hth1
        have hs_pow : (P.s : ℝ) ^ ((N + 1) * thD) ≤ (P.p : ℝ) ^ ((N + 1) * thN) := by
          rw [hth1, mul_one, mul_comm (N + 1) thD, pow_mul]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hsthd) (N + 1)
        have hcomb : (P.p : ℝ) ^ Ep * (P.p : ℝ) ^ ((N + 1) * thN) <
            ((Cub * (N : ℝ) ^ W) ^ (3 * N * thD) * ((10 : ℝ) ^ kS) ^ ((N + 1) * thD)) *
              (P.p : ℝ) ^ ((N + 1) * thN) := by
          have hL : (P.p : ℝ) ^ Ep * (P.p : ℝ) ^ ((N + 1) * thN) = (P.p : ℝ) ^ ((2 * N - 13) * thD) := by
            rw [← pow_add]; congr 1; dsimp only [Ep]; omega
          rw [hL, hk0, pow_zero, one_pow, mul_one]
          exact lt_of_lt_of_le hth (mul_le_mul_of_nonneg_left hs_pow (by positivity))
        exact lt_of_mul_lt_mul_right hcomb (by positivity)
    set M : ℕ := rN * rC
    have hM_pos : 0 < M := Nat.mul_pos hrN hrC
    have hL10 : (10 : ℝ) ^ (2200 * Ep * M) < ((P.p : ℝ) ^ Ep) ^ (15 * M) := by
      have h1 := pow_lt_pow_left₀ hp15 (by positivity) (show Ep * M ≠ 0 by
        exact Nat.mul_ne_zero (by dsimp only [Ep]; omega) hM_pos.ne')
      rw [← pow_mul, ← pow_mul] at h1
      simpa only [show 2200 * (Ep * M) = 2200 * Ep * M by ring,
        show 15 * (Ep * M) = Ep * (15 * M) by ring, pow_mul] using h1
    have hR10 : ((Cub * (N : ℝ) ^ W) ^ (3 * N * thD) * ((10 : ℝ) ^ kS) ^ ((N + 1) * thD)) ^ (15 * M) ≤
        (10 : ℝ) ^ (45 * N * thD * (sC * rN + W * sN * rC) + 15 * (N + 1) * thD * kS * rN * rC) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul (N : ℝ), ← pow_mul (10 : ℝ)]
      have hC_p : Cub ^ (3 * N * thD * (15 * M)) ≤ (10 : ℝ) ^ (45 * N * thD * (sC * rN)) := by
        have h1 : 3 * N * thD * (15 * M) = rC * (45 * N * thD * rN) := by dsimp only [M]; ring
        rw [h1, pow_mul]
        calc (Cub ^ rC) ^ (45 * N * thD * rN)
            ≤ ((10 : ℝ) ^ sC) ^ (45 * N * thD * rN) := pow_le_pow_left₀ (by positivity) hC_ub _
          _ = (10 : ℝ) ^ (45 * N * thD * (sC * rN)) := by rw [← pow_mul]; congr 1; ring
      have hN_p : (N : ℝ) ^ (W * (3 * N * thD * (15 * M))) ≤ (10 : ℝ) ^ (45 * N * thD * (W * sN * rC)) := by
        have h1 : W * (3 * N * thD * (15 * M)) = rN * (45 * N * thD * W * rC) := by dsimp only [M]; ring
        rw [h1, pow_mul]
        calc ((N : ℝ) ^ rN) ^ (45 * N * thD * W * rC)
            ≤ ((10 : ℝ) ^ sN) ^ (45 * N * thD * W * rC) := pow_le_pow_left₀ (by positivity) hN_ub _
          _ = (10 : ℝ) ^ (45 * N * thD * (W * sN * rC)) := by rw [← pow_mul]; congr 1; ring
      have h10_p : (10 : ℝ) ^ (kS * ((N + 1) * thD * (15 * M))) =
          (10 : ℝ) ^ (15 * (N + 1) * thD * kS * rN * rC) := by congr 1; dsimp only [M]; ring
      rw [h10_p]
      calc Cub ^ (3 * N * thD * (15 * M)) * (N : ℝ) ^ (W * (3 * N * thD * (15 * M))) *
              (10 : ℝ) ^ (15 * (N + 1) * thD * kS * rN * rC)
          ≤ (10 : ℝ) ^ (45 * N * thD * (sC * rN)) * (10 : ℝ) ^ (45 * N * thD * (W * sN * rC)) *
              (10 : ℝ) ^ (15 * (N + 1) * thD * kS * rN * rC) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hC_p hN_p (by positivity) (by positivity)) (by positivity)
        _ = (10 : ℝ) ^ (45 * N * thD * (sC * rN + W * sN * rC) + 15 * (N + 1) * thD * kS * rN * rC) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hlt_10 := lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity) (by omega))) hR10
    have hle_10 : (10 : ℝ) ^ (45 * N * thD * (sC * rN + W * sN * rC) +
          15 * (N + 1) * thD * kS * rN * rC) ≤ (10 : ℝ) ^ (2200 * Ep * M) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [Ep, M]; simpa only [mul_assoc] using hnum)
    exact not_lt_of_ge hle_10 hlt_10
  -- Dispatch all 11 regimes (6 pure `omega n` + 5 3-factor `Wext`):
  rcases hcases with ⟨hW, hC65, hs⟩ | ⟨hW, hC65, hs⟩ | ⟨hW, hC65, hs⟩ | ⟨hW, hs, hC44⟩ |
      ⟨hW, hC65, hs⟩ | ⟨hW, hC65, hs⟩ |
      ⟨hW, hC65, hs⟩ | ⟨hW, hC65, hs⟩ | ⟨hW, hs, hC67⟩ | ⟨hW, hC65, hs⟩ | ⟨hW, hC65, hs⟩
  · exact hkillA 20 38 6 0 1 23 30 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillA 24 37 10 0 1 21 29 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillA 96 10 93 0 1 1 2 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillA 96 10 6 0 1 1 2 1 44 ((10 : ℝ) ^ 44) (by decide) hW hC44 (by positivity)
      (by decide) (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact hkillA 30 27 0 1 4 23 34 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hs⟩)
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillA 60 15 0 1 2 32 57 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hs⟩)
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillB 30 50 6 0 1 23 34 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillB 96 11 205 0 1 1 2 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillB 96 11 6 0 1 1 2 1 67 ((10 : ℝ) ^ 67) (by decide) hW hC67 (by positivity)
      (by decide) (by decide) (by decide) (by decide) (fun _ ↦ hs) (fun h ↦ absurd h (by decide))
      (by norm_num) (by norm_num) (by decide) (by decide)
  · exact hkillB 60 21 0 1 1 59 105 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun h ↦ absurd h (by decide))
      (fun _ ↦ ⟨rfl, by simpa only [pow_one] using hs⟩)
      (by norm_num) h65_25 (by decide) (by decide)
  · exact hkillB 48 35 0 1 2 22 37 25 2 (6 / 5) (by decide) hW hC65 (by norm_num) (by decide)
      (by decide) (by decide) (by decide) (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hs⟩)
      (by norm_num) h65_25 (by decide) (by decide)

private theorem euler_direct_baker_mod3_eq2_dw6
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α)
    (hm_lt : P.m < P.p ^ P.α) (hp32 : P.p % 3 = 2) :
    (P.p : ℝ) ^ (9 * P.α - 80) <
      (C * 1555408796 * (12 : ℝ) ^ omega n) ^ 48 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hm_pos : 0 < P.m := m_pos_dw6 P
  have hrad_m := radical_dvd_self hm_pos.ne'
  have hkm_pos : 0 < P.m / radical P.m :=
    Nat.div_pos (Nat.le_of_dvd hm_pos hrad_m.1) hrad_m.2
  -- Step 1: `P.p ^ P.α < (4 * eulerVsq P) ^ 4` via `P.p % 3 = 2` ⇒ `∀ q ∈ S_p, 2 ≤ e_q`:
  have hnot_phi3 : ∀ q : ℕ, q.Prime → ¬ (P.p ∣ q ^ 2 + q + 1) := by
    intro q hq hdvd
    have hq3 : P.p ∣ q ^ 3 - 1 := by
      have hid : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
        zify [hq.one_le, Nat.one_le_pow 3 q hq.one_le]; ring
      rw [hid]; exact dvd_mul_of_dvd_right hdvd _
    have hp_ndvd_q : ¬ (P.p ∣ q) := by
      intro hq_div
      have h1 : P.p ∣ q * (q + 1) := dvd_mul_of_dvd_left hq_div _
      have h2 : P.p ∣ 1 := (Nat.dvd_add_right h1).mp (by simpa only [sq, mul_add, mul_one] using hdvd)
      exact absurd (Nat.le_of_dvd (by decide) h2) (by omega)
    have hcop : Nat.Coprime q P.p := (P.hp_prime.coprime_iff_not_dvd.mpr hp_ndvd_q).symm
    have hflt : q ^ (P.p - 1) ≡ 1 [MOD P.p] := by
      simpa only [Nat.totient_prime P.hp_prime] using Nat.ModEq.pow_totient hcop
    have hq3_m : q ^ 3 ≡ 1 [MOD P.p] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow 3 q hq.one_le)).mpr hq3).symm
    have hp_split : P.p - 1 = 3 * ((P.p - 1) / 3) + 1 := by omega
    have hq_mod1 : q ≡ 1 [MOD P.p] := by
      have hpow : q ^ (P.p - 1) ≡ q [MOD P.p] := by
        rw [hp_split, pow_add, pow_mul, pow_one]
        have h1 : (q ^ 3) ^ ((P.p - 1) / 3) ≡ 1 [MOD P.p] := by
          simpa only [one_pow] using hq3_m.pow ((P.p - 1) / 3)
        simpa only [one_mul] using h1.mul_right q
      exact hpow.symm.trans hflt
    have hphi : q ^ 2 + q + 1 ≡ 3 [MOD P.p] := by
      have hsq : q ^ 2 ≡ 1 [MOD P.p] := by simpa only [one_pow] using hq_mod1.pow 2
      exact (hsq.add hq_mod1).add_right 1
    have h3_dvd : P.p ∣ 3 := by
      have h0 : (q ^ 2 + q + 1) % P.p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      rw [Nat.ModEq] at hphi
      exact Nat.dvd_of_mod_eq_zero (by omega)
    exact absurd ((Nat.prime_dvd_prime_iff_eq P.hp_prime Nat.prime_three).mp h3_dvd) (by omega)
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
    exact hnot_phi3 q hq_pr hdvd
  have hprod_dvd_km : (∏ q ∈ eulerPreimages P, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
    have hcop_prod : ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ P.m.primeFactors) →
        (∏ q ∈ T, q ^ (P.m.factorization q - 1)) ∣ P.m / radical P.m := by
      intro T
      classical
      induction T using Finset.induction_on with
      | empty => intro _; simp only [Finset.prod_empty, one_dvd]
      | insert a s ha ih =>
        intro hmem
        rw [Finset.prod_insert ha]
        have ha_m : a ∈ P.m.primeFactors := hmem a (Finset.mem_insert_self a s)
        have ha_pr : a.Prime := Nat.prime_of_mem_primeFactors ha_m
        have hcop : Nat.Coprime (a ^ (P.m.factorization a - 1))
            (∏ q ∈ s, q ^ (P.m.factorization q - 1)) := by
          refine Nat.Coprime.prod_right fun q hq ↦ ?_
          have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hmem q (Finset.mem_insert_of_mem hq))
          exact ((Nat.coprime_primes ha_pr hq_pr).mpr (fun h ↦ ha (h ▸ hq))).pow _ _
        have ha_dvd : a ^ (P.m.factorization a - 1) ∣ P.m / radical P.m := by
          rw [ha_pr.pow_dvd_iff_le_factorization hkm_pos.ne']
          have hmul : radical P.m * (P.m / radical P.m) = P.m := Nat.mul_div_cancel' hrad_m.1
          have hsum : (radical P.m).factorization a + (P.m / radical P.m).factorization a = P.m.factorization a := by
            rw [← add_apply, ← Nat.factorization_mul hrad_m.2.ne' hkm_pos.ne', hmul]
          have hrad_a : (radical P.m).factorization a = 1 := by
            unfold radical
            rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
            have hsum : ∑ s ∈ P.m.primeFactors, s.factorization a =
                ∑ s ∈ P.m.primeFactors, if a = s then 1 else 0 :=
              Finset.sum_congr rfl fun s hs ↦ by
                rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
            rw [hsum, Finset.sum_ite_eq]; simp only [ha_m, ↓reduceIte]
          omega
        exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd (ih fun q hq ↦ hmem q (Finset.mem_insert_of_mem hq))
    exact hcop_prod (eulerPreimages P) fun q hq ↦ (Finset.mem_filter.mp hq).1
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
  unfold eulerPreimagesValSum at hmir
  rw [(eulerPreimages_sum_factorization_and_card_bounds P).1] at hmir
  have hpα_lt : P.p ^ P.α < (4 * eulerVsq P) ^ 4 := by
    calc P.p ^ P.α < 2 * (∏ q ∈ eulerPreimages P, q ^ P.m.factorization q) ^ 2 := hmir
      _ ≤ 2 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_left 2 hprod_sq_le
      _ ≤ 16 * (P.m / radical P.m) ^ 4 := Nat.mul_le_mul_right _ (by decide)
      _ = (2 * (P.m / radical P.m)) ^ 4 := by ring
      _ < (4 * eulerVsq P) ^ 4 := Nat.pow_lt_pow_left ((radical_quotient_m_dvd_u_gcd_Kv P).2 hm_lt) (by decide)
  -- Step 2: Apply Direct Baker at `t = 12` + `BPF(1/12, 1/2) ≤ 1555408796` on `1 + (p-1)*(2*s*v^2) = p^(α+1)`:
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  -- `(4 * eulerVsq P) * R < P.p ^ (P.α + 2)` (same 20-line argument as `euler_eq_v_sq_upper_of_effective_abc`):
  set g : ℕ := Nat.gcd P.s P.v
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P.v P.hs_pos
  set s' : ℕ := P.s / g
  have hgs' : g * s' = P.s := Nat.mul_div_cancel' (Nat.gcd_dvd_left P.s P.v)
  have hs'_pos : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | hp
    · rw [h0, mul_zero] at hgs'; exact absurd hgs'.symm P.hs_pos.ne'
    · exact hp
  have hrad_v := radical_dvd_self P.hv_pos.ne'
  set rv : ℕ := radical P.v
  set kv : ℕ := P.v / rv
  have hrv_kv : rv * kv = P.v := Nat.mul_div_cancel' hrad_v.1
  set q4 : ℕ := (P.p - 1) / 4
  have hq4_eq : 4 * q4 = P.p - 1 := Nat.mul_div_cancel' (by have := P.hp4; omega)
  have hq4_pos : 0 < q4 := by omega
  have hR_le_M : R ≤ 2 * q4 * s' * rv * P.p := by
    refine radical_le_of_primeFactors_dvd (by have := hrad_v.2; have := P.hp_prime.pos; positivity) fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    have hdvd_rv_of_v : r ∣ P.v → r ∣ rv := fun hrv_d ↦
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hrv_d, P.hv_pos.ne'⟩)
    rcases hr.dvd_mul.mp hr_d with hrb | hrp
    · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
      · rw [← hq4_eq] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr4 | hrq4
        · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2 ^ 2 by simpa using hr4)
          exact dvd_trans hr2 ⟨q4 * s' * rv * P.p, by ring⟩
        · exact dvd_trans hrq4 ⟨2 * s' * rv * P.p, by ring⟩
      · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_trans hr2 ⟨q4 * s' * rv * P.p, by ring⟩
          · rw [← hgs'] at hrs
            rcases hr.dvd_mul.mp hrs with hrg | hrs'
            · exact dvd_trans (hdvd_rv_of_v (dvd_trans hrg (Nat.gcd_dvd_right P.s P.v))) ⟨2 * q4 * s' * P.p, by ring⟩
            · exact dvd_trans hrs' ⟨2 * q4 * rv * P.p, by ring⟩
        · exact dvd_trans (hdvd_rv_of_v (hr.dvd_of_dvd_pow hrv2)) ⟨2 * q4 * s' * P.p, by ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨2 * q4 * s' * rv, by ring⟩
  have h4VR_lt : (4 * eulerVsq P) * R < P.p ^ (P.α + 2) := by
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc (4 * eulerVsq P) * R
        ≤ (4 * (P.v * g * kv)) * (2 * q4 * s' * rv * P.p) := Nat.mul_le_mul_left _ hR_le_M
      _ = (4 * q4) * (2 * (g * s') * (P.v * (rv * kv))) * P.p := by ring
      _ = (P.p - 1) * (2 * P.s * P.v ^ 2) * P.p := by rw [hq4_eq, hgs', hrv_kv, sq]
      _ < P.p ^ (P.α + 1) * P.p := Nat.mul_lt_mul_of_pos_right hsub P.hp_prime.pos
      _ = P.p ^ (P.α + 2) := by rw [← pow_succ]
  -- Baker at `ε = 1 / 12`, absorbing `(P.p - 1) / 2` via `BPF(1/12, 1/2) ≤ 1555408796`:
  have habc := hBaker (1 / 12 : ℝ) (by norm_num) 1 ((P.p - 1) * (2 * P.s * P.v ^ 2)) (P.p ^ (P.α + 1))
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  have hinv12 : (1 / 12 : ℝ) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ)) ≤
      (12 : ℝ) ^ omega n * (12 : ℝ) ^ omega ((P.p - 1) / 2) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (omega_euler_triple_le_dw6 P)
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have habs_half : (12 : ℝ) ^ omega ((P.p - 1) / 2) ≤ 1555408796 * (P.p : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := baker_prime_prod_absorption (ε₀ := 1 / 12) (δ := 1 / 2) (by norm_num) (by norm_num) hhalf_pos.ne'
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv] at h1
    have hB : bakerPrimeProdFactor 12⁻¹ (1 / 2) ≤ 1555408796 := by
      simpa only [one_div] using baker_prime_prod_dawn_certs.2.2.2.1
    have hrad_le : (radical ((P.p - 1) / 2) : ℝ) ≤ (P.p : ℝ) := by
      have hnat : radical ((P.p - 1) / 2) ≤ P.p :=
        le_trans (Nat.le_of_dvd hhalf_pos (radical_dvd_self hhalf_pos.ne').1) (by omega)
      exact_mod_cast hnat
    exact le_trans h1 (mul_le_mul hB (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by norm_num))
      (by positivity) (by norm_num))
  set B : ℝ := C * 1555408796 * (12 : ℝ) ^ omega n
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have h1 : (P.p : ℝ) ^ (P.α + 1) < B * (P.p : ℝ) ^ (1 / 2 : ℝ) * (R : ℝ) ^ (1 + 1 / (12 : ℝ)) := by
    have hle : C * (1 / 12 : ℝ) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ)) ≤
        B * (P.p : ℝ) ^ (1 / 2 : ℝ) := by
      calc C * (1 / 12 : ℝ) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ))
          ≤ C * ((12 : ℝ) ^ omega n * (12 : ℝ) ^ omega ((P.p - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hinv12 hC.le
        _ ≤ C * ((12 : ℝ) ^ omega n * (1555408796 * (P.p : ℝ) ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_half (by positivity)) hC.le
        _ = B * (P.p : ℝ) ^ (1 / 2 : ℝ) := by dsimp only [B]; ring
    have hcast : (P.p : ℝ) ^ (P.α + 1) = ((P.p ^ (P.α + 1) : ℕ) : ℝ) := by rw [Nat.cast_pow]
    rw [hcast]
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hle (by positivity))
  have hpow24 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 24 ≠ 0)
  have hp_half24 : ((P.p : ℝ) ^ (1 / 2 : ℝ)) ^ 24 = (P.p : ℝ) ^ 12 := by
    rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) 24, ← Real.rpow_mul (Nat.cast_nonneg P.p)]
    have : (1 / 2 : ℝ) * ((24 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  have hR_24 : ((R : ℝ) ^ (1 + 1 / (12 : ℝ))) ^ 24 = (R : ℝ) ^ 26 := by
    have h12 : (1 / (12 : ℝ)) = 1 / ((12 : ℕ) : ℝ) := by norm_num
    rw [h12, show (24 : ℕ) = 12 * 2 by decide, pow_mul,
      pow_rpow_cancel_nat_dw6 (N := 12) (Nat.cast_nonneg R) (by decide), ← pow_mul]
  rw [← pow_mul, mul_pow, mul_pow, hp_half24, hR_24] at hpow24
  have h4V_26 : ((4 * eulerVsq P : ℕ) : ℝ) ^ 26 < B ^ 24 * (P.p : ℝ) ^ (2 * P.α + 40) := by
    have h4V_pos : 0 < 4 * eulerVsq P := by
      unfold eulerVsq
      have hrad_v' := radical_dvd_self P.hv_pos.ne'
      have hkv_pos : 0 < P.v / radical P.v := Nat.div_pos (Nat.le_of_dvd P.hv_pos hrad_v'.1) hrad_v'.2
      exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos P.hv_pos (Nat.gcd_pos_of_pos_left P.v P.hs_pos)) hkv_pos)
    have h4VR26 : (((4 * eulerVsq P : ℕ) : ℝ) * (R : ℝ)) ^ 26 < ((P.p : ℝ) ^ (P.α + 2)) ^ 26 :=
      pow_lt_pow_left₀ (by exact_mod_cast h4VR_lt) (by positivity) (by decide)
    have hcomb : ((4 * eulerVsq P : ℕ) : ℝ) ^ 26 * (P.p : ℝ) ^ ((P.α + 1) * 24) <
        (B ^ 24 * (P.p : ℝ) ^ (2 * P.α + 40)) * (P.p : ℝ) ^ ((P.α + 1) * 24) := by
      calc ((4 * eulerVsq P : ℕ) : ℝ) ^ 26 * (P.p : ℝ) ^ ((P.α + 1) * 24)
          < ((4 * eulerVsq P : ℕ) : ℝ) ^ 26 * (B ^ 24 * (P.p : ℝ) ^ 12 * (R : ℝ) ^ 26) :=
            mul_lt_mul_of_pos_left hpow24 (by exact_mod_cast pow_pos h4V_pos 26)
        _ = B ^ 24 * (P.p : ℝ) ^ 12 * (((4 * eulerVsq P : ℕ) : ℝ) * (R : ℝ)) ^ 26 := by
            rw [mul_pow]; ring
        _ < B ^ 24 * (P.p : ℝ) ^ 12 * ((P.p : ℝ) ^ (P.α + 2)) ^ 26 :=
            mul_lt_mul_of_pos_left h4VR26 (by positivity)
        _ = (B ^ 24 * (P.p : ℝ) ^ (2 * P.α + 40)) * (P.p : ℝ) ^ ((P.α + 1) * 24) := by
            rw [← pow_mul, mul_assoc, ← pow_add, mul_assoc, ← pow_add]; congr 2; ring
    exact lt_of_mul_lt_mul_right hcomb (by positivity)
  -- Step 3: Combine `P.p ^ P.α < (4 * eulerVsq P) ^ 4` with `((4 * eulerVsq P))^26 < B^24 * p^(2α+40)`:
  have hpα_r : (P.p : ℝ) ^ P.α < ((4 * eulerVsq P : ℕ) : ℝ) ^ 4 := by exact_mod_cast hpα_lt
  have hcomb2 : (P.p : ℝ) ^ (9 * P.α - 80) * (P.p : ℝ) ^ (4 * P.α + 80) <
      B ^ 48 * (P.p : ℝ) ^ (4 * P.α + 80) := by
    have hL : (P.p : ℝ) ^ (9 * P.α - 80) * (P.p : ℝ) ^ (4 * P.α + 80) = ((P.p : ℝ) ^ P.α) ^ 13 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [hL]
    calc ((P.p : ℝ) ^ P.α) ^ 13
        < (((4 * eulerVsq P : ℕ) : ℝ) ^ 4) ^ 13 := pow_lt_pow_left₀ hpα_r (by positivity) (by decide)
      _ = (((4 * eulerVsq P : ℕ) : ℝ) ^ 26) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ < (B ^ 24 * (P.p : ℝ) ^ (2 * P.α + 40)) ^ 2 := pow_lt_pow_left₀ h4V_26 (by positivity) (by decide)
      _ = B ^ 48 * (P.p : ℝ) ^ (4 * P.α + 80) := by rw [mul_pow, ← pow_mul, ← pow_mul]; congr 2; ring
  exact lt_of_mul_lt_mul_right hcomb2 (by positivity)

private theorem euler_direct_baker_general_alpha_dw6
    {C B : ℝ} (hC : 0 < C) (hB_pos : 0 < B)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n t p_num q_den : ℕ} (P : OddPerfectParams n)
    (ht : 2 ≤ t) (hp_num : 1 ≤ p_num) (hq_den : 1 ≤ q_den)
    (hcert : bakerPrimeProdFactor (1 / (t : ℝ)) ((p_num : ℝ) / (q_den : ℝ)) ≤ B)
    (hE_pos : 2 * q_den * t + 4 * q_den + 2 * p_num * t < (t - 1) * q_den * P.α) :
    (8 : ℝ) ^ ((t + 1) * q_den) *
        (P.p : ℝ) ^ ((t - 1) * q_den * P.α - (2 * q_den * t + 4 * q_den + 2 * p_num * t)) <
      (C * B * (t : ℝ) ^ omega n) ^ (2 * t * q_den) * (P.s : ℝ) ^ ((t + 1) * q_den) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have ht_pos : 0 < t := by omega
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hq_rpos : (0 : ℝ) < (q_den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_rpos : (0 : ℝ) < (p_num : ℝ) := Nat.cast_pos.mpr (by omega)
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  set Rs : ℕ := P.p * ((P.p - 1) / 2) * P.s * P.v
  have h2_pm1 : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have hR_le_Rs : R ≤ Rs := by
    have hRs_pos : 0 < Rs := by dsimp only [Rs]; have := P.hp_prime.pos; have := P.hs_pos; have := P.hv_pos; positivity
    refine radical_le_of_primeFactors_dvd hRs_pos fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    rcases hr.dvd_mul.mp hr_d with hrb | hrp
    · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
      · rw [← h2_pm1] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr2 | hrh
        · exact dvd_trans (dvd_trans hr2 h2_dvd_half) ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
        · exact dvd_trans hrh ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
      · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_trans (dvd_trans hr2 h2_dvd_half) ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
          · exact dvd_trans hrs ⟨P.p * ((P.p - 1) / 2) * P.v, by dsimp only [Rs]; ring⟩
        · exact dvd_trans (hr.dvd_of_dvd_pow hrv2) ⟨P.p * ((P.p - 1) / 2) * P.s, by dsimp only [Rs]; ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨((P.p - 1) / 2) * P.s * P.v, by dsimp only [Rs]; ring⟩
  have h8R2_lt : 8 * R ^ 2 < P.p ^ (P.α + 4) * P.s := by
    have h8Rs : 8 * Rs ^ 2 = P.p ^ 2 * (P.p - 1) * P.s * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by
      have h1 : 8 * Rs ^ 2 = P.p ^ 2 * (2 * ((P.p - 1) / 2)) * P.s *
          ((2 * ((P.p - 1) / 2)) * (2 * P.s * P.v ^ 2)) := by dsimp only [Rs]; ring
      rwa [h2_pm1] at h1
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc 8 * R ^ 2 ≤ 8 * Rs ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hR_le_Rs 2)
      _ = P.p ^ 2 * (P.p - 1) * P.s * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := h8Rs
      _ < P.p ^ 2 * P.p * P.s * P.p ^ (P.α + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos P.hp_prime.pos 2)) P.hs_pos)
            hsub
      _ = P.p ^ (P.α + 4) * P.s := by
          have : P.p ^ (P.α + 4) = P.p ^ 2 * P.p * P.p ^ (P.α + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; ring
          rw [this]; ring
  have habc := hBaker (1 / (t : ℝ)) (one_div_pos.mpr ht_rpos) 1 ((P.p - 1) * (2 * P.s * P.v ^ 2))
    (P.p ^ (P.α + 1)) Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  have hinv_t : (1 / (t : ℝ)) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ)) ≤
      (t : ℝ) ^ omega n * (t : ℝ) ^ omega ((P.p - 1) / 2) := by
    rw [inv_nat_zpow_neg_dw6 ht_pos, ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) (omega_euler_triple_le_dw6 P)
  have habs_half : (t : ℝ) ^ omega ((P.p - 1) / 2) ≤ B * (P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by
    have h1 := baker_prime_prod_absorption (ε₀ := 1 / (t : ℝ)) (δ := (p_num : ℝ) / (q_den : ℝ))
      (one_div_pos.mpr ht_rpos) (div_pos hp_rpos hq_rpos) hhalf_pos.ne'
    rw [inv_nat_zpow_neg_dw6 ht_pos] at h1
    have hrad_le : (radical ((P.p - 1) / 2) : ℝ) ≤ (P.p : ℝ) := by
      have hnat : radical ((P.p - 1) / 2) ≤ P.p :=
        le_trans (Nat.le_of_dvd hhalf_pos (radical_dvd_self hhalf_pos.ne').1) (by omega)
      exact_mod_cast hnat
    exact le_trans h1 (mul_le_mul hcert (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by positivity))
      (by positivity) hB_pos.le)
  set M : ℝ := C * B * (t : ℝ) ^ omega n
  have h1 : (P.p : ℝ) ^ (P.α + 1) <
      M * (P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) * (R : ℝ) ^ (1 + 1 / (t : ℝ)) := by
    have hle : C * (1 / (t : ℝ)) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ)) ≤
        M * (P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by
      calc C * (1 / (t : ℝ)) ^ (-(omega (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1)) : ℤ))
          ≤ C * ((t : ℝ) ^ omega n * (t : ℝ) ^ omega ((P.p - 1) / 2)) :=
            mul_le_mul_of_nonneg_left hinv_t hC.le
        _ ≤ C * ((t : ℝ) ^ omega n * (B * (P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_half (by positivity)) hC.le
        _ = M * (P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by dsimp only [M]; ring
    rw [show (P.p : ℝ) ^ (P.α + 1) = ((P.p ^ (P.α + 1) : ℕ) : ℝ) by rw [Nat.cast_pow]]
    exact lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hle (by positivity))
  have hpow := pow_lt_pow_left₀ h1 (by positivity) (show 2 * t * q_den ≠ 0 by positivity)
  have hp_pq : ((P.p : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ))) ^ (2 * t * q_den) = (P.p : ℝ) ^ (2 * p_num * t) := by
    rw [← Real.rpow_natCast ((P.p : ℝ) ^ _) (2 * t * q_den), ← Real.rpow_mul (Nat.cast_nonneg P.p)]
    have hexp : ((p_num : ℝ) / (q_den : ℝ)) * ((2 * t * q_den : ℕ) : ℝ) = ((2 * p_num * t : ℕ) : ℝ) := by
      push_cast; field_simp [hq_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hR_pow : ((R : ℝ) ^ (1 + 1 / (t : ℝ))) ^ (2 * t * q_den) = ((R ^ 2 : ℕ) : ℝ) ^ ((t + 1) * q_den) := by
    rw [show 2 * t * q_den = t * (2 * q_den) by ring, pow_mul,
      pow_rpow_cancel_nat_dw6 (Nat.cast_nonneg R) ht_pos,
      ← pow_mul, show (t + 1) * (2 * q_den) = 2 * ((t + 1) * q_den) by ring, pow_mul, Nat.cast_pow]
  rw [← pow_mul, mul_pow, mul_pow, hp_pq, hR_pow] at hpow
  have h8R_pow : ((8 * R ^ 2 : ℕ) : ℝ) ^ ((t + 1) * q_den) <
      ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) ^ ((t + 1) * q_den) :=
    pow_lt_pow_left₀ (by exact_mod_cast h8R2_lt) (by positivity) (by positivity)
  set E := (t - 1) * q_den * P.α - (2 * q_den * t + 4 * q_den + 2 * p_num * t)
  have hcomb : ((8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E) *
        (P.p : ℝ) ^ (2 * p_num * t + (P.α + 4) * ((t + 1) * q_den)) <
      (M ^ (2 * t * q_den) * (P.s : ℝ) ^ ((t + 1) * q_den)) *
        (P.p : ℝ) ^ (2 * p_num * t + (P.α + 4) * ((t + 1) * q_den)) := by
    have hL : ((8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E) *
          (P.p : ℝ) ^ (2 * p_num * t + (P.α + 4) * ((t + 1) * q_den)) =
        (8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ ((P.α + 1) * (2 * t * q_den)) := by
      rw [mul_assoc, ← pow_add]; congr 2
      have h1 : (t - 1) * q_den * P.α + (P.α + 4) * ((t + 1) * q_den) =
          (P.α + 1) * (2 * t * q_den) + (2 * q_den * t + 4 * q_den) := by
        zify [(by omega : 1 ≤ t)]; ring
      dsimp only [E]; omega
    rw [hL]
    calc (8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ ((P.α + 1) * (2 * t * q_den))
        < (8 : ℝ) ^ ((t + 1) * q_den) *
            (M ^ (2 * t * q_den) * (P.p : ℝ) ^ (2 * p_num * t) * ((R ^ 2 : ℕ) : ℝ) ^ ((t + 1) * q_den)) :=
          mul_lt_mul_of_pos_left hpow (by positivity)
      _ = M ^ (2 * t * q_den) * (P.p : ℝ) ^ (2 * p_num * t) * ((8 * R ^ 2 : ℕ) : ℝ) ^ ((t + 1) * q_den) := by
          rw [Nat.cast_mul, mul_pow]; push_cast; ring
      _ < M ^ (2 * t * q_den) * (P.p : ℝ) ^ (2 * p_num * t) * ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) ^ ((t + 1) * q_den) :=
          mul_lt_mul_of_pos_left h8R_pow (by positivity)
      _ = (M ^ (2 * t * q_den) * (P.s : ℝ) ^ ((t + 1) * q_den)) *
            (P.p : ℝ) ^ (2 * p_num * t + (P.α + 4) * ((t + 1) * q_den)) := by
          rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, pow_add]; ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

private theorem euler_uniform_baker_half_dw6
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (P : OddPerfectParams n) (hα9 : 9 ≤ P.α) :
    (512 : ℝ) * (P.p : ℝ) ^ (P.α - 8) < (20381853 * C) ^ 4 * (P.s : ℝ) ^ 3 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have heq : 1 + (P.p - 1) * (2 * P.s * P.v ^ 2) = P.p ^ (P.α + 1) := by
    rw [← P.hsigma_p]; exact one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
  have hb_pos : 0 < (P.p - 1) * (2 * P.s * P.v ^ 2) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (Nat.mul_pos (by decide) P.hs_pos) (pow_pos P.hv_pos 2))
  set R : ℕ := radical (1 * ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1))
  set Rs : ℕ := P.p * ((P.p - 1) / 2) * P.s * P.v
  have h2_pm1 : 2 * ((P.p - 1) / 2) = P.p - 1 := by have := P.hp4; omega
  have h2_dvd_half : 2 ∣ (P.p - 1) / 2 := Nat.dvd_of_mod_eq_zero (by have := P.hp4; omega)
  have hhalf_pos : 0 < (P.p - 1) / 2 := by omega
  have hR_le_Rs : R ≤ Rs := by
    have hRs_pos : 0 < Rs := by dsimp only [Rs]; have := P.hp_prime.pos; have := P.hs_pos; have := P.hv_pos; positivity
    refine radical_le_of_primeFactors_dvd hRs_pos fun r hr_mem ↦ ?_
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_d : r ∣ ((P.p - 1) * (2 * P.s * P.v ^ 2)) * P.p ^ (P.α + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr_mem
    rcases hr.dvd_mul.mp hr_d with hrb | hrp
    · rcases hr.dvd_mul.mp hrb with hrp1 | hr2sv
      · rw [← h2_pm1] at hrp1
        rcases hr.dvd_mul.mp hrp1 with hr2 | hrh
        · exact dvd_trans (dvd_trans hr2 h2_dvd_half) ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
        · exact dvd_trans hrh ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
      · rcases hr.dvd_mul.mp hr2sv with hr2s | hrv2
        · rcases hr.dvd_mul.mp hr2s with hr2 | hrs
          · exact dvd_trans (dvd_trans hr2 h2_dvd_half) ⟨P.p * P.s * P.v, by dsimp only [Rs]; ring⟩
          · exact dvd_trans hrs ⟨P.p * ((P.p - 1) / 2) * P.v, by dsimp only [Rs]; ring⟩
        · exact dvd_trans (hr.dvd_of_dvd_pow hrv2) ⟨P.p * ((P.p - 1) / 2) * P.s, by dsimp only [Rs]; ring⟩
    · exact dvd_trans (hr.dvd_of_dvd_pow hrp) ⟨((P.p - 1) / 2) * P.s * P.v, by dsimp only [Rs]; ring⟩
  have h8R2_lt : 8 * R ^ 2 < P.p ^ (P.α + 4) * P.s := by
    have h8Rs : 8 * Rs ^ 2 = P.p ^ 2 * (P.p - 1) * P.s * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := by
      have h1 : 8 * Rs ^ 2 = P.p ^ 2 * (2 * ((P.p - 1) / 2)) * P.s *
          ((2 * ((P.p - 1) / 2)) * (2 * P.s * P.v ^ 2)) := by dsimp only [Rs]; ring
      rwa [h2_pm1] at h1
    have hsub : (P.p - 1) * (2 * P.s * P.v ^ 2) < P.p ^ (P.α + 1) := by omega
    calc 8 * R ^ 2 ≤ 8 * Rs ^ 2 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hR_le_Rs 2)
      _ = P.p ^ 2 * (P.p - 1) * P.s * ((P.p - 1) * (2 * P.s * P.v ^ 2)) := h8Rs
      _ < P.p ^ 2 * P.p * P.s * P.p ^ (P.α + 1) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos P.hp_prime.pos 2)) P.hs_pos)
            hsub
      _ = P.p ^ (P.α + 4) * P.s := by
          have : P.p ^ (P.α + 4) = P.p ^ 2 * P.p * P.p ^ (P.α + 1) := by
            rw [← pow_succ, ← pow_add]; congr 1; ring
          rw [this]; ring
  have heff := baker_effective_of_cert_dw6 (ε₀ := 1 / 4) (δ := 1 / 4) (B := 20381853)
    hC (by norm_num) (by norm_num) baker_prime_prod_quarter_quarter_cert.2 hBaker
    Nat.zero_lt_one hb_pos heq (Nat.coprime_one_left _)
  have h1 : (P.p : ℝ) ^ (P.α + 1) < (20381853 * C) * (R : ℝ) ^ (3 / 2 : ℝ) := by
    have : (1 : ℝ) + (1 / 4 + 1 / 4) = 3 / 2 := by norm_num
    rw [this] at heff
    simpa only [Nat.cast_pow] using heff
  have hpow4 := pow_lt_pow_left₀ h1 (by positivity) (by decide : 4 ≠ 0)
  have hR4 : ((R : ℝ) ^ (3 / 2 : ℝ)) ^ 4 = ((R ^ 2 : ℕ) : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((R : ℝ) ^ _) 4, ← Real.rpow_mul (Nat.cast_nonneg R)]
    have : (3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast, Nat.cast_pow, ← pow_mul]
  rw [← pow_mul, mul_pow, hR4] at hpow4
  have h8R3 : ((8 * R ^ 2 : ℕ) : ℝ) ^ 3 < ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) ^ 3 :=
    pow_lt_pow_left₀ (by exact_mod_cast h8R2_lt) (by positivity) (by decide)
  have hcomb : ((512 : ℝ) * (P.p : ℝ) ^ (P.α - 8)) * (P.p : ℝ) ^ (3 * P.α + 12) <
      ((20381853 * C) ^ 4 * (P.s : ℝ) ^ 3) * (P.p : ℝ) ^ (3 * P.α + 12) := by
    have hL : ((512 : ℝ) * (P.p : ℝ) ^ (P.α - 8)) * (P.p : ℝ) ^ (3 * P.α + 12) =
        (8 : ℝ) ^ 3 * (P.p : ℝ) ^ ((P.α + 1) * 4) := by
      have h512 : (512 : ℝ) = (8 : ℝ) ^ 3 := by norm_num
      rw [h512, mul_assoc, ← pow_add]; congr 2; omega
    rw [hL]
    calc (8 : ℝ) ^ 3 * (P.p : ℝ) ^ ((P.α + 1) * 4)
        < (8 : ℝ) ^ 3 * ((20381853 * C) ^ 4 * ((R ^ 2 : ℕ) : ℝ) ^ 3) :=
          mul_lt_mul_of_pos_left hpow4 (by positivity)
      _ = (20381853 * C) ^ 4 * ((8 * R ^ 2 : ℕ) : ℝ) ^ 3 := by
          rw [Nat.cast_mul, mul_pow]; push_cast; ring
      _ < (20381853 * C) ^ 4 * ((P.p ^ (P.α + 4) * P.s : ℕ) : ℝ) ^ 3 :=
          mul_lt_mul_of_pos_left h8R3 (by positivity)
      _ = ((20381853 * C) ^ 4 * (P.s : ℝ) ^ 3) * (P.p : ℝ) ^ (3 * P.α + 12) := by
          rw [Nat.cast_mul, Nat.cast_pow, mul_pow ((P.p : ℝ) ^ (P.α + 4)) (P.s : ℝ), ← pow_mul (P.p : ℝ)]
          have h3 : (P.α + 4) * 3 = 3 * P.α + 12 := by ring
          rw [h3]; ring
  exact lt_of_mul_lt_mul_right hcomb (by positivity)

/-- **Block 4 (Theorem 4.2 — `p % 3 = 2` Lock B, General `α ≥ 9` Lock B, & Zero-Lock-B `p^α > 10^62`
Direct Baker Impossibilities)**:
Using Block 1's tiny certified `BPF` bounds (`(1/12, 1/2) ≤ 1555408796`, `(1/24, 1) ≤ 11842`,
`(1/48, 1) ≤ 26904275`, `(1/5, 1/3) ≤ 294550`, `(1/4, 1/4) ≤ 20381853`, `(1/3, 1/3) ≤ 33`,
`(1/6, 1/2) ≤ 811`):
1. **`P.p % 3 = 2` Lock B (ZERO `P.s` bound!)** under `OchemRaoUpdatedLowerBoundStmt`:
   kills `α = 13` (`W ≤ 31` or `C ≤ 10^23`), `α = 17` (`W ≤ 52` or `C ≤ 10^45`),
   `α = 21` (`W ≤ 64` or `C ≤ 10^59`), `α = 41` (`W ≤ 91` or `C ≤ 10^87`).
2. **General `α ≥ 9` Lock B (`P.m < P.p ^ P.α`, `C ≤ 6 / 5`)** under `OchemRaoUpdatedLowerBoundStmt`:
   kills `α = 9` (`s ≤ 10^10, W ≤ 201`; `W ≤ 10, s ≤ 10^314 ∨ s ≤ p^3`),
   `α = 13` (`s ≤ 10^10, W ≤ 270`; `W ≤ 10, s ≤ 10^430 ∨ s ≤ p^7`),
   `α = 17` (`s ≤ 10^10, W ≤ 314`; `W ≤ 10, s ≤ 10^483 ∨ s ≤ p^11`),
   `α = 21` (`s ≤ 10^10, W ≤ 348`; `W ≤ 10, s ≤ 10^516 ∨ s ≤ p^14`).
3. **ZERO-Lock-B (unbounded `P.m`, ONLY `10 ^ 62 < P.p ^ P.α`, `C ≤ 6 / 5`, strictly non-vacuous)**:
   - Uniform (ZERO `omega n` bound!): `(α = 17 ∧ P.s ≤ 90) ∨ (α = 21 ∧ P.s ≤ 10 ^ 3) ∨ (α = 25 ∧ P.s ≤ 10 ^ 5) ∨ (α = 41 ∧ P.s ≤ 10 ^ 7) → False`;
   - `omega n ≤ 10`: `(α = 9 ∧ P.s ≤ 10 ^ 4) ∨ (α = 13 ∧ P.s ≤ 10 ^ 10) ∨ (α = 17 ∧ P.s ≤ 10 ^ 14) → False`. -/
theorem lock_b_p_mod3_eq2_and_general_alpha_ge9_direct_baker_impossible
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (OchemRaoUpdatedLowerBoundStmt → P.m < P.p ^ P.α → P.p % 3 = 2 →
      ((P.α = 13 ∧ ((C ≤ 6 / 5 ∧ omega n ≤ 31) ∨ (omega n ≤ 10 ∧ C ≤ (10 : ℝ) ^ 23))) ∨
       (P.α = 17 ∧ ((C ≤ 6 / 5 ∧ omega n ≤ 52) ∨ (omega n ≤ 10 ∧ C ≤ (10 : ℝ) ^ 45))) ∨
       (P.α = 21 ∧ ((C ≤ 6 / 5 ∧ omega n ≤ 64) ∨ (omega n ≤ 10 ∧ C ≤ (10 : ℝ) ^ 59))) ∨
       (P.α = 41 ∧ ((C ≤ 6 / 5 ∧ omega n ≤ 91) ∨ (omega n ≤ 10 ∧ C ≤ (10 : ℝ) ^ 87)))) → False) ∧
    (OchemRaoUpdatedLowerBoundStmt → P.m < P.p ^ P.α → C ≤ 6 / 5 →
      ((P.α = 9 ∧ ((P.s ≤ 10 ^ 10 ∧ omega n ≤ 201) ∨ (omega n ≤ 10 ∧ (P.s ≤ 10 ^ 314 ∨ P.s ≤ P.p ^ 3)))) ∨
       (P.α = 13 ∧ ((P.s ≤ 10 ^ 10 ∧ omega n ≤ 270) ∨ (omega n ≤ 10 ∧ (P.s ≤ 10 ^ 430 ∨ P.s ≤ P.p ^ 7)))) ∨
       (P.α = 17 ∧ ((P.s ≤ 10 ^ 10 ∧ omega n ≤ 314) ∨ (omega n ≤ 10 ∧ (P.s ≤ 10 ^ 483 ∨ P.s ≤ P.p ^ 11)))) ∨
       (P.α = 21 ∧ ((P.s ≤ 10 ^ 10 ∧ omega n ≤ 348) ∨ (omega n ≤ 10 ∧ (P.s ≤ 10 ^ 516 ∨ P.s ≤ P.p ^ 14))))) →
      False) ∧
    (C ≤ 6 / 5 → 10 ^ 62 < P.p ^ P.α →
        ((P.α = 17 ∧ P.s ≤ 90) ∨ (P.α = 21 ∧ P.s ≤ 10 ^ 3) ∨
         (P.α = 25 ∧ P.s ≤ 10 ^ 5) ∨ (P.α = 41 ∧ P.s ≤ 10 ^ 7) ∨
         (omega n ≤ 10 ∧
           ((P.α = 9 ∧ P.s ≤ 10 ^ 4) ∨ (P.α = 13 ∧ P.s ≤ 10 ^ 10) ∨ (P.α = 17 ∧ P.s ≤ 10 ^ 14)))) →
        False) := by
  have h65_25 : ((6 / 5 : ℝ)) ^ 25 ≤ (10 : ℝ) ^ 2 := by norm_num
  have h10_8 : (10 : ℝ) ^ 9 ≤ (8 : ℝ) ^ 10 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `P.p % 3 = 2` Lock B (ZERO `P.s` bound!)
    intro hORu hm_lt hp32 hcases
    have hp3α : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ (3 * P.α) := by
      exact_mod_cast lt_trans (hORu n hodd hperf).1 (n_lt_p_pow_3alpha_dw6 P hm_lt)
    have hB12 : (1555408796 : ℝ) ^ 26 ≤ (10 : ℝ) ^ 239 := by norm_num
    have h12_25 : (12 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 27 := by norm_num
    have hkill_m3 : ∀ (α W rC sC : ℕ) (Cub : ℝ), P.α = α → 9 ≤ α → omega n ≤ W →
        C ≤ Cub → 0 < Cub → 0 < rC → Cub ^ rC ≤ (10 : ℝ) ^ sC →
        144 * α * (sC * 26 * 25 + 239 * rC * 25 + W * 27 * rC * 26) ≤
          2200 * (9 * α - 80) * rC * 26 * 25 → False := by
      intro α W rC sC Cub hαeq hα9 hW hCub hCub_pos hrC hCub_r hnum
      have hbd := euler_direct_baker_mod3_eq2_dw6 hC hBaker P (hαeq ▸ hα9) hm_lt hp32
      rw [hαeq] at hbd hp3α
      have hM : C * 1555408796 * (12 : ℝ) ^ omega n ≤ Cub * 1555408796 * (12 : ℝ) ^ W :=
        mul_le_mul (mul_le_mul_of_nonneg_right hCub (by norm_num))
          (pow_le_pow_right₀ (by norm_num) hW) (by positivity) (by positivity)
      have hstep : (P.p : ℝ) ^ (9 * α - 80) < (Cub * 1555408796 * (12 : ℝ) ^ W) ^ 48 :=
        lt_of_lt_of_le hbd (pow_le_pow_left₀ (by positivity) hM 48)
      set E := 9 * α - 80
      set K := rC * 26 * 25
      have hE_pos : 0 < E := by dsimp only [E]; omega
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hL10 : (10 : ℝ) ^ (2200 * E * K) < ((P.p : ℝ) ^ E) ^ (3 * α * K) := by
        have h1 := pow_lt_pow_left₀ hp3α (by positivity) (Nat.mul_ne_zero hE_pos.ne' hK_pos.ne')
        rw [← pow_mul, ← pow_mul] at h1
        simpa only [show 2200 * (E * K) = 2200 * E * K by ring,
          show 3 * α * (E * K) = E * (3 * α * K) by ring, pow_mul] using h1
      have hR10 : ((Cub * 1555408796 * (12 : ℝ) ^ W) ^ 48) ^ (3 * α * K) ≤
          (10 : ℝ) ^ (144 * α * (sC * 26 * 25 + 239 * rC * 25 + W * 27 * rC * 26)) := by
        rw [← pow_mul, mul_pow, mul_pow, ← pow_mul (12 : ℝ)]
        have h1 : Cub ^ (48 * (3 * α * K)) ≤ (10 : ℝ) ^ (144 * α * (sC * 26 * 25)) := by
          rw [show 48 * (3 * α * K) = rC * (144 * α * 26 * 25) by dsimp only [K]; ring, pow_mul]
          calc (Cub ^ rC) ^ (144 * α * 26 * 25) ≤ ((10 : ℝ) ^ sC) ^ (144 * α * 26 * 25) :=
                pow_le_pow_left₀ (by positivity) hCub_r _
            _ = (10 : ℝ) ^ (144 * α * (sC * 26 * 25)) := by rw [← pow_mul]; congr 1; ring
        have h2 : (1555408796 : ℝ) ^ (48 * (3 * α * K)) ≤ (10 : ℝ) ^ (144 * α * (239 * rC * 25)) := by
          rw [show 48 * (3 * α * K) = 26 * (144 * α * rC * 25) by dsimp only [K]; ring, pow_mul]
          calc ((1555408796 : ℝ) ^ 26) ^ (144 * α * rC * 25) ≤ ((10 : ℝ) ^ 239) ^ (144 * α * rC * 25) :=
                pow_le_pow_left₀ (by positivity) hB12 _
            _ = (10 : ℝ) ^ (144 * α * (239 * rC * 25)) := by rw [← pow_mul]; congr 1; ring
        have h3 : (12 : ℝ) ^ (W * (48 * (3 * α * K))) ≤ (10 : ℝ) ^ (144 * α * (W * 27 * rC * 26)) := by
          rw [show W * (48 * (3 * α * K)) = 25 * (144 * α * W * rC * 26) by dsimp only [K]; ring, pow_mul]
          calc ((12 : ℝ) ^ 25) ^ (144 * α * W * rC * 26) ≤ ((10 : ℝ) ^ 27) ^ (144 * α * W * rC * 26) :=
                pow_le_pow_left₀ (by positivity) h12_25 _
            _ = (10 : ℝ) ^ (144 * α * (W * 27 * rC * 26)) := by rw [← pow_mul]; congr 1; ring
        calc Cub ^ (48 * (3 * α * K)) * (1555408796 : ℝ) ^ (48 * (3 * α * K)) *
                (12 : ℝ) ^ (W * (48 * (3 * α * K)))
            ≤ (10 : ℝ) ^ (144 * α * (sC * 26 * 25)) * (10 : ℝ) ^ (144 * α * (239 * rC * 25)) *
                (10 : ℝ) ^ (144 * α * (W * 27 * rC * 26)) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (144 * α * (sC * 26 * 25 + 239 * rC * 25 + W * 27 * rC * 26)) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
      have hlt := lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity) (by positivity))) hR10
      have hle : (10 : ℝ) ^ (144 * α * (sC * 26 * 25 + 239 * rC * 25 + W * 27 * rC * 26)) ≤
          (10 : ℝ) ^ (2200 * E * K) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [E, K]; simpa only [mul_assoc] using hnum)
      exact not_lt_of_ge hle hlt
    rcases hcases with ⟨hα, ⟨hC65, hW⟩ | ⟨hW, hCk⟩⟩ | ⟨hα, ⟨hC65, hW⟩ | ⟨hW, hCk⟩⟩ |
        ⟨hα, ⟨hC65, hW⟩ | ⟨hW, hCk⟩⟩ | ⟨hα, ⟨hC65, hW⟩ | ⟨hW, hCk⟩⟩
    · exact hkill_m3 13 31 25 2 (6 / 5) hα (by decide) hW hC65 (by norm_num) (by decide) h65_25 (by decide)
    · exact hkill_m3 13 10 1 23 ((10 : ℝ) ^ 23) hα (by decide) hW hCk (by positivity) (by decide) (by norm_num) (by decide)
    · exact hkill_m3 17 52 25 2 (6 / 5) hα (by decide) hW hC65 (by norm_num) (by decide) h65_25 (by decide)
    · exact hkill_m3 17 10 1 45 ((10 : ℝ) ^ 45) hα (by decide) hW hCk (by positivity) (by decide) (by norm_num) (by decide)
    · exact hkill_m3 21 64 25 2 (6 / 5) hα (by decide) hW hC65 (by norm_num) (by decide) h65_25 (by decide)
    · exact hkill_m3 21 10 1 59 ((10 : ℝ) ^ 59) hα (by decide) hW hCk (by positivity) (by decide) (by norm_num) (by decide)
    · exact hkill_m3 41 91 25 2 (6 / 5) hα (by decide) hW hC65 (by norm_num) (by decide) h65_25 (by decide)
    · exact hkill_m3 41 10 1 87 ((10 : ℝ) ^ 87) hα (by decide) hW hCk (by positivity) (by decide) (by norm_num) (by decide)
  · -- Part 2: General `α ≥ 9` Lock B (`P.m < P.p ^ P.α`, `C ≤ 6 / 5`)
    intro hORu hm_lt hC65 hcases
    have hp3α : (10 : ℝ) ^ 2200 < (P.p : ℝ) ^ (3 * P.α) := by
      exact_mod_cast lt_trans (hORu n hodd hperf).1 (n_lt_p_pow_3alpha_dw6 P hm_lt)
    -- Unified elimination helper using `euler_direct_baker_general_alpha_dw6` (keeping `8` for `α = 9, W ≤ 201`!):
    have hkill_gen : ∀ (α t p_num q_den W kS th rB sB rt st : ℕ) (B : ℝ),
        P.α = α → 1 ≤ α → 2 ≤ t → 1 ≤ p_num → 1 ≤ q_den → 0 < B → 0 < rB → 0 < rt →
        bakerPrimeProdFactor (1 / (t : ℝ)) ((p_num : ℝ) / (q_den : ℝ)) ≤ B →
        omega n ≤ W → (th = 0 → P.s ≤ 10 ^ kS) → (0 < th → kS = 0 ∧ P.s ≤ P.p ^ th) →
        B ^ rB ≤ (10 : ℝ) ^ sB → (t : ℝ) ^ rt ≤ (10 : ℝ) ^ st →
        2 * q_den * t + 4 * q_den + 2 * p_num * t + th * (t + 1) * q_den < (t - 1) * q_den * α →
        (6 * α * t * q_den * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB) +
          3 * α * (t + 1) * q_den * kS * 25 * rB * rt) * 10 ≤
          (2200 * ((t - 1) * q_den * α - (2 * q_den * t + 4 * q_den + 2 * p_num * t) - th * (t + 1) * q_den) * 10 +
            3 * α * (t + 1) * q_den * 9) * 25 * rB * rt → False := by
      intro α t p_num q_den W kS th rB sB rt st B hαeq hα1 ht hp_num hq_den hB_pos hrB hrt
        hcert hW hS0 hSth hB_ub ht_ub hgap hnum
      have hE0 : 2 * q_den * t + 4 * q_den + 2 * p_num * t < (t - 1) * q_den * P.α := by
        rw [hαeq]; omega
      have hbd := euler_direct_baker_general_alpha_dw6 hC hB_pos hBaker P ht hp_num hq_den hcert hE0
      rw [hαeq] at hbd hp3α
      set E0 := (t - 1) * q_den * α - (2 * q_den * t + 4 * q_den + 2 * p_num * t)
      set E := E0 - th * ((t + 1) * q_den)
      have hE_pos : 0 < E := by
        dsimp only [E, E0]; have : th * ((t + 1) * q_den) = th * (t + 1) * q_den := by ring
        omega
      have hM : C * B * (t : ℝ) ^ omega n ≤ (6 / 5 : ℝ) * B * (t : ℝ) ^ W :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC65 hB_pos.le)
          (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) hW) (by positivity) (by positivity)
      have hstep : (8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E <
          ((6 / 5 : ℝ) * B * (t : ℝ) ^ W) ^ (2 * t * q_den) * ((10 : ℝ) ^ kS) ^ ((t + 1) * q_den) := by
        rcases Nat.eq_zero_or_pos th with rfl | hth_pos
        · have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ kS := by exact_mod_cast hS0 rfl
          have hE_eq : E = E0 := by dsimp only [E]; omega
          rw [hE_eq]
          exact lt_of_lt_of_le hbd (mul_le_mul (pow_le_pow_left₀ (by positivity) hM _)
            (pow_le_pow_left₀ (by positivity) hs_r _) (by positivity) (by positivity))
        · obtain ⟨hk0, hsth⟩ := hSth hth_pos
          have hsth_r : (P.s : ℝ) ≤ (P.p : ℝ) ^ th := by exact_mod_cast hsth
          have hs_pow : (P.s : ℝ) ^ ((t + 1) * q_den) ≤ (P.p : ℝ) ^ (th * ((t + 1) * q_den)) := by
            conv_rhs => rw [pow_mul]
            exact pow_le_pow_left₀ (by positivity) hsth_r _
          have hcomb : ((8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E) * (P.p : ℝ) ^ (th * ((t + 1) * q_den)) <
              (((6 / 5 : ℝ) * B * (t : ℝ) ^ W) ^ (2 * t * q_den) * ((10 : ℝ) ^ kS) ^ ((t + 1) * q_den)) *
                (P.p : ℝ) ^ (th * ((t + 1) * q_den)) := by
            have hL : ((8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E) * (P.p : ℝ) ^ (th * ((t + 1) * q_den)) =
                (8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E0 := by
              rw [mul_assoc, ← pow_add]; congr 2; dsimp only [E]; omega
            rw [hL, hk0, pow_zero, one_pow, mul_one]
            exact lt_of_lt_of_le hbd (mul_le_mul (pow_le_pow_left₀ (by positivity) hM _)
              hs_pow (by positivity) (by positivity))
          exact lt_of_mul_lt_mul_right hcomb (by positivity)
      set K : ℕ := 25 * rB * rt
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hL10 : (10 : ℝ) ^ ((2200 * E * 10 + 3 * α * (t + 1) * q_den * 9) * K) <
          ((8 : ℝ) ^ ((t + 1) * q_den) * (P.p : ℝ) ^ E) ^ (3 * α * 10 * K) := by
        have h8_lb : (10 : ℝ) ^ (3 * α * (t + 1) * q_den * 9 * K) ≤
            ((8 : ℝ) ^ ((t + 1) * q_den)) ^ (3 * α * 10 * K) := by
          calc (10 : ℝ) ^ (3 * α * (t + 1) * q_den * 9 * K)
              = ((10 : ℝ) ^ 9) ^ (3 * α * (t + 1) * q_den * K) := by rw [← pow_mul]; congr 1; ring
            _ ≤ ((8 : ℝ) ^ 10) ^ (3 * α * (t + 1) * q_den * K) := pow_le_pow_left₀ (by positivity) h10_8 _
            _ = ((8 : ℝ) ^ ((t + 1) * q_den)) ^ (3 * α * 10 * K) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hp_lb : (10 : ℝ) ^ (2200 * E * 10 * K) < ((P.p : ℝ) ^ E) ^ (3 * α * 10 * K) := by
          have h1 := pow_lt_pow_left₀ hp3α (by positivity) (show E * 10 * K ≠ 0 by positivity)
          rw [← pow_mul, ← pow_mul] at h1
          simpa only [show 2200 * (E * 10 * K) = 2200 * E * 10 * K by ring,
            show 3 * α * (E * 10 * K) = E * (3 * α * 10 * K) by ring, pow_mul] using h1
        rw [mul_pow, show (2200 * E * 10 + 3 * α * (t + 1) * q_den * 9) * K =
          3 * α * (t + 1) * q_den * 9 * K + 2200 * E * 10 * K by ring, pow_add]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h8_lb (by positivity))
          (mul_lt_mul_of_pos_left hp_lb (by positivity))
      have hR10 : (((6 / 5 : ℝ) * B * (t : ℝ) ^ W) ^ (2 * t * q_den) *
            ((10 : ℝ) ^ kS) ^ ((t + 1) * q_den)) ^ (3 * α * 10 * K) ≤
          (10 : ℝ) ^ ((6 * α * t * q_den * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB) +
            3 * α * (t + 1) * q_den * kS * 25 * rB * rt) * 10) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, ← pow_mul (t : ℝ), ← pow_mul (10 : ℝ)]
        have h1 : (6 / 5 : ℝ) ^ (2 * t * q_den * (3 * α * 10 * K)) ≤
            (10 : ℝ) ^ (6 * α * t * q_den * (2 * rB * rt) * 10) := by
          rw [show 2 * t * q_den * (3 * α * 10 * K) = 25 * (6 * α * t * q_den * rB * rt * 10) by dsimp only [K]; ring,
            pow_mul]
          calc ((6 / 5 : ℝ) ^ 25) ^ (6 * α * t * q_den * rB * rt * 10)
              ≤ ((10 : ℝ) ^ 2) ^ (6 * α * t * q_den * rB * rt * 10) := pow_le_pow_left₀ (by positivity) h65_25 _
            _ = (10 : ℝ) ^ (6 * α * t * q_den * (2 * rB * rt) * 10) := by rw [← pow_mul]; congr 1; ring
        have h2 : B ^ (2 * t * q_den * (3 * α * 10 * K)) ≤
            (10 : ℝ) ^ (6 * α * t * q_den * (25 * sB * rt) * 10) := by
          rw [show 2 * t * q_den * (3 * α * 10 * K) = rB * (6 * α * t * q_den * 25 * rt * 10) by dsimp only [K]; ring,
            pow_mul]
          calc (B ^ rB) ^ (6 * α * t * q_den * 25 * rt * 10)
              ≤ ((10 : ℝ) ^ sB) ^ (6 * α * t * q_den * 25 * rt * 10) := pow_le_pow_left₀ (by positivity) hB_ub _
            _ = (10 : ℝ) ^ (6 * α * t * q_den * (25 * sB * rt) * 10) := by rw [← pow_mul]; congr 1; ring
        have h3 : (t : ℝ) ^ (W * (2 * t * q_den * (3 * α * 10 * K))) ≤
            (10 : ℝ) ^ (6 * α * t * q_den * (25 * W * st * rB) * 10) := by
          rw [show W * (2 * t * q_den * (3 * α * 10 * K)) = rt * (6 * α * t * q_den * 25 * W * rB * 10) by
            dsimp only [K]; ring, pow_mul]
          calc ((t : ℝ) ^ rt) ^ (6 * α * t * q_den * 25 * W * rB * 10)
              ≤ ((10 : ℝ) ^ st) ^ (6 * α * t * q_den * 25 * W * rB * 10) := pow_le_pow_left₀ (by positivity) ht_ub _
            _ = (10 : ℝ) ^ (6 * α * t * q_den * (25 * W * st * rB) * 10) := by rw [← pow_mul]; congr 1; ring
        have h4 : (10 : ℝ) ^ (kS * ((t + 1) * q_den * (3 * α * 10 * K))) =
            (10 : ℝ) ^ (3 * α * (t + 1) * q_den * kS * 25 * rB * rt * 10) := by congr 1; dsimp only [K]; ring
        rw [h4]
        calc (6 / 5 : ℝ) ^ (2 * t * q_den * (3 * α * 10 * K)) * B ^ (2 * t * q_den * (3 * α * 10 * K)) *
                (t : ℝ) ^ (W * (2 * t * q_den * (3 * α * 10 * K))) *
                (10 : ℝ) ^ (3 * α * (t + 1) * q_den * kS * 25 * rB * rt * 10)
            ≤ (10 : ℝ) ^ (6 * α * t * q_den * (2 * rB * rt) * 10) *
                (10 : ℝ) ^ (6 * α * t * q_den * (25 * sB * rt) * 10) *
                (10 : ℝ) ^ (6 * α * t * q_den * (25 * W * st * rB) * 10) *
                (10 : ℝ) ^ (3 * α * (t + 1) * q_den * kS * 25 * rB * rt * 10) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity))
                (by positivity)
          _ = (10 : ℝ) ^ ((6 * α * t * q_den * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB) +
                3 * α * (t + 1) * q_den * kS * 25 * rB * rt) * 10) := by
              rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have hlt := lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity)
        (show 3 * α * 10 * K ≠ 0 by positivity))) hR10
      have hle : (10 : ℝ) ^ ((6 * α * t * q_den * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB) +
            3 * α * (t + 1) * q_den * kS * 25 * rB * rt) * 10) ≤
          (10 : ℝ) ^ ((2200 * E * 10 + 3 * α * (t + 1) * q_den * 9) * K) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        have hE_eq : E = (t - 1) * q_den * α - (2 * q_den * t + 4 * q_den + 2 * p_num * t) -
            th * (t + 1) * q_den := by
          dsimp only [E, E0]; rw [show th * ((t + 1) * q_den) = th * (t + 1) * q_den by ring]
        rw [hE_eq]; dsimp only [K]; dsimp only [E0] at hnum; simpa only [mul_assoc] using hnum
      exact not_lt_of_ge hle hlt
    -- Precompute small-exponent upper bounds for the 6 `BPF` constants & bases:
    have hB_5_13 : (294550 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 93 := by norm_num
    have hB_4_14 : (20381853 : ℝ) ^ 29 ≤ (10 : ℝ) ^ 212 := by norm_num
    have hB_3_13 : (33 : ℝ) ^ 27 ≤ (10 : ℝ) ^ 41 := by norm_num
    have hB_24_1 : (11842 : ℝ) ^ 27 ≤ (10 : ℝ) ^ 110 := by norm_num
    have hB_48_1 : (26904275 : ℝ) ^ 27 ≤ (10 : ℝ) ^ 201 := by norm_num
    have h5_10 : (5 : ℝ) ^ 10 ≤ (10 : ℝ) ^ 7 := by norm_num
    have h4_93 : (4 : ℝ) ^ 93 ≤ (10 : ℝ) ^ 56 := by norm_num
    have h3_44 : (3 : ℝ) ^ 44 ≤ (10 : ℝ) ^ 21 := by norm_num
    have h24_21 : (24 : ℝ) ^ 21 ≤ (10 : ℝ) ^ 29 := by norm_num
    have h48_22 : (48 : ℝ) ^ 22 ≤ (10 : ℝ) ^ 37 := by norm_num
    rcases hcases with ⟨hα, ⟨hs, hW⟩ | ⟨hW, hs | hsp⟩⟩ | ⟨hα, ⟨hs, hW⟩ | ⟨hW, hs | hsp⟩⟩ |
        ⟨hα, ⟨hs, hW⟩ | ⟨hW, hs | hsp⟩⟩ | ⟨hα, ⟨hs, hW⟩ | ⟨hW, hs | hsp⟩⟩
    · exact hkill_gen 9 5 1 3 201 10 0 17 93 10 7 294550 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_dawn_certs.2.2.2.2.2.1)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_5_13 h5_10 (by decide) (by decide)
    · exact hkill_gen 9 24 1 1 10 314 0 27 110 21 29 11842 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.1)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_24_1 h24_21 (by decide) (by decide)
    · exact hkill_gen 9 24 1 1 10 0 3 27 110 21 29 11842 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.1)
        hW (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hsp⟩) hB_24_1 h24_21 (by decide) (by decide)
    · exact hkill_gen 13 4 1 4 270 10 0 29 212 93 56 20381853 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_quarter_quarter_cert.2)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_4_14 h4_93 (by decide) (by decide)
    · exact hkill_gen 13 48 1 1 10 430 0 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_48_1 h48_22 (by decide) (by decide)
    · exact hkill_gen 13 48 1 1 10 0 7 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hsp⟩) hB_48_1 h48_22 (by decide) (by decide)
    · exact hkill_gen 17 3 1 3 314 10 0 27 41 44 21 33 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_third_third_cert)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_3_13 h3_44 (by decide) (by decide)
    · exact hkill_gen 17 48 1 1 10 483 0 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_48_1 h48_22 (by decide) (by decide)
    · exact hkill_gen 17 48 1 1 10 0 11 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hsp⟩) hB_48_1 h48_22 (by decide) (by decide)
    · exact hkill_gen 21 3 1 3 348 10 0 27 41 44 21 33 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_third_third_cert)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_3_13 h3_44 (by decide) (by decide)
    · exact hkill_gen 21 48 1 1 10 516 0 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun _ ↦ hs) (fun h ↦ absurd h (by decide)) hB_48_1 h48_22 (by decide) (by decide)
    · exact hkill_gen 21 48 1 1 10 0 14 27 201 22 37 26904275 hα (by decide) (by decide) (by decide) (by decide)
        (by norm_num) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using baker_prime_prod_dawn_certs.2.2.1)
        hW (fun h ↦ absurd h (by decide)) (fun _ ↦ ⟨rfl, hsp⟩) hB_48_1 h48_22 (by decide) (by decide)
  · -- Part 3: ZERO-Lock-B (unbounded `P.m`, ONLY `10 ^ 62 < P.p ^ P.α`, `C ≤ 6 / 5`)
    intro hC65 hp62 hcases
    have hp62_r : (10 : ℝ) ^ 62 < (P.p : ℝ) ^ P.α := by exact_mod_cast hp62
    have hB_4_14 : (20381853 : ℝ) ^ 29 ≤ (10 : ℝ) ^ 212 := by norm_num
    have h10_512 : (10 : ℝ) ^ 27 ≤ (512 : ℝ) ^ 10 := by norm_num
    have hkill_unif : ∀ (α rS sS : ℕ) (Sub : ℝ), P.α = α → 9 ≤ α → 0 < rS → (P.s : ℝ) ≤ Sub →
        0 < Sub → Sub ^ rS ≤ (10 : ℝ) ^ sS →
        α * (4 * (212 * 25 + 2 * 29) * rS * 10 + 3 * sS * 29 * 25 * 10) ≤
          (62 * (α - 8) * 10 + α * 27) * 29 * 25 * rS → False := by
      intro α rS sS Sub hαeq hα9 hrS hS hSub_pos hS_ub hnum
      have hbd := euler_uniform_baker_half_dw6 hC hBaker P (hαeq ▸ hα9)
      rw [hαeq] at hbd hp62_r
      have hstep : (512 : ℝ) * (P.p : ℝ) ^ (α - 8) < (20381853 * (6 / 5 : ℝ)) ^ 4 * Sub ^ 3 :=
        lt_of_lt_of_le hbd (mul_le_mul (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left hC65 (by norm_num)) 4)
          (pow_le_pow_left₀ (by positivity) hS 3) (by positivity) (by positivity))
      set K : ℕ := 29 * 25 * rS
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hL10 : (10 : ℝ) ^ ((62 * (α - 8) * 10 + α * 27) * K) <
          ((512 : ℝ) * (P.p : ℝ) ^ (α - 8)) ^ (α * 10 * K) := by
        have h512_lb : (10 : ℝ) ^ (α * 27 * K) ≤ (512 : ℝ) ^ (α * 10 * K) := by
          calc (10 : ℝ) ^ (α * 27 * K) = ((10 : ℝ) ^ 27) ^ (α * K) := by rw [← pow_mul]; congr 1; ring
            _ ≤ ((512 : ℝ) ^ 10) ^ (α * K) := pow_le_pow_left₀ (by positivity) h10_512 _
            _ = (512 : ℝ) ^ (α * 10 * K) := by rw [← pow_mul]; congr 1; ring
        have hp_lb : (10 : ℝ) ^ (62 * (α - 8) * 10 * K) < ((P.p : ℝ) ^ (α - 8)) ^ (α * 10 * K) := by
          have h1 := pow_lt_pow_left₀ hp62_r (by positivity) (show (α - 8) * 10 * K ≠ 0 by
            exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by decide)) hK_pos.ne')
          rw [← pow_mul, ← pow_mul] at h1
          simpa only [show 62 * ((α - 8) * 10 * K) = 62 * (α - 8) * 10 * K by ring,
            show α * ((α - 8) * 10 * K) = (α - 8) * (α * 10 * K) by ring, pow_mul] using h1
        rw [mul_pow, show (62 * (α - 8) * 10 + α * 27) * K = α * 27 * K + 62 * (α - 8) * 10 * K by ring, pow_add]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h512_lb (by positivity))
          (mul_lt_mul_of_pos_left hp_lb (by positivity))
      have hR10 : ((20381853 * (6 / 5 : ℝ)) ^ 4 * Sub ^ 3) ^ (α * 10 * K) ≤
          (10 : ℝ) ^ (α * (4 * (212 * 25 + 2 * 29) * rS * 10 + 3 * sS * 29 * 25 * 10)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
        have h1 : (20381853 : ℝ) ^ (4 * (α * 10 * K)) ≤ (10 : ℝ) ^ (α * (4 * (212 * 25) * rS * 10)) := by
          rw [show 4 * (α * 10 * K) = 29 * (α * 4 * 25 * rS * 10) by dsimp only [K]; ring, pow_mul]
          calc ((20381853 : ℝ) ^ 29) ^ (α * 4 * 25 * rS * 10) ≤ ((10 : ℝ) ^ 212) ^ (α * 4 * 25 * rS * 10) :=
                pow_le_pow_left₀ (by positivity) hB_4_14 _
            _ = (10 : ℝ) ^ (α * (4 * (212 * 25) * rS * 10)) := by rw [← pow_mul]; congr 1; ring
        have h2 : (6 / 5 : ℝ) ^ (4 * (α * 10 * K)) ≤ (10 : ℝ) ^ (α * (4 * (2 * 29) * rS * 10)) := by
          rw [show 4 * (α * 10 * K) = 25 * (α * 4 * 29 * rS * 10) by dsimp only [K]; ring, pow_mul]
          calc ((6 / 5 : ℝ) ^ 25) ^ (α * 4 * 29 * rS * 10) ≤ ((10 : ℝ) ^ 2) ^ (α * 4 * 29 * rS * 10) :=
                pow_le_pow_left₀ (by positivity) h65_25 _
            _ = (10 : ℝ) ^ (α * (4 * (2 * 29) * rS * 10)) := by rw [← pow_mul]; congr 1; ring
        have h3 : Sub ^ (3 * (α * 10 * K)) ≤ (10 : ℝ) ^ (α * (3 * sS * 29 * 25 * 10)) := by
          rw [show 3 * (α * 10 * K) = rS * (α * 3 * 29 * 25 * 10) by dsimp only [K]; ring, pow_mul]
          calc (Sub ^ rS) ^ (α * 3 * 29 * 25 * 10) ≤ ((10 : ℝ) ^ sS) ^ (α * 3 * 29 * 25 * 10) :=
                pow_le_pow_left₀ (by positivity) hS_ub _
            _ = (10 : ℝ) ^ (α * (3 * sS * 29 * 25 * 10)) := by rw [← pow_mul]; congr 1; ring
        calc (20381853 : ℝ) ^ (4 * (α * 10 * K)) * (6 / 5 : ℝ) ^ (4 * (α * 10 * K)) * Sub ^ (3 * (α * 10 * K))
            ≤ (10 : ℝ) ^ (α * (4 * (212 * 25) * rS * 10)) * (10 : ℝ) ^ (α * (4 * (2 * 29) * rS * 10)) *
                (10 : ℝ) ^ (α * (3 * sS * 29 * 25 * 10)) :=
              mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (α * (4 * (212 * 25 + 2 * 29) * rS * 10 + 3 * sS * 29 * 25 * 10)) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
      have hlt := lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity) (by positivity))) hR10
      have hle : (10 : ℝ) ^ (α * (4 * (212 * 25 + 2 * 29) * rS * 10 + 3 * sS * 29 * 25 * 10)) ≤
          (10 : ℝ) ^ ((62 * (α - 8) * 10 + α * 27) * K) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; simpa only [mul_assoc] using hnum)
      exact not_lt_of_ge hle hlt
    have hkill_w10 : ∀ (α kS : ℕ), P.α = α → 9 ≤ α → omega n ≤ 10 → P.s ≤ 10 ^ kS →
        α * (12 * (2 * 11 * 32 + 32 * 25 * 32 + 10 * 25 * 25 * 11) + 7 * kS * 25 * 11 * 32) ≤
          62 * (5 * α - 22) * 25 * 11 * 32 → False := by
      intro α kS hαeq hα9 hW10 hs hnum
      have hE0 : 2 * 2 * 6 + 4 * 2 + 2 * 1 * 6 < (6 - 1) * 2 * P.α := by rw [hαeq]; omega
      have hbd := euler_direct_baker_general_alpha_dw6 hC (by norm_num : (0 : ℝ) < 811) hBaker P
        (t := 6) (p_num := 1) (q_den := 2) (by decide) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_sixth_half_cert) hE0
      rw [hαeq] at hbd hp62_r
      have h8_ge1 : (1 : ℝ) ≤ (8 : ℝ) ^ ((6 + 1) * 2) := one_le_pow₀ (by norm_num)
      have hM : C * 811 * (6 : ℝ) ^ omega n ≤ (6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hC65 (by norm_num))
          (pow_le_pow_right₀ (by norm_num) hW10) (by positivity) (by positivity)
      have hsq : ((P.p : ℝ) ^ (5 * α - 22)) ^ 2 <
          (((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 12 * ((10 : ℝ) ^ kS) ^ 7) ^ 2 := by
        have h1 : (P.p : ℝ) ^ (2 * (5 * α - 22)) <
            ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 24 * ((10 : ℝ) ^ kS) ^ 14 := by
          have hL : (P.p : ℝ) ^ (2 * (5 * α - 22)) ≤
              (8 : ℝ) ^ ((6 + 1) * 2) * (P.p : ℝ) ^ ((6 - 1) * 2 * α - (2 * 2 * 6 + 4 * 2 + 2 * 1 * 6)) := by
            rw [show (6 - 1) * 2 * α - (2 * 2 * 6 + 4 * 2 + 2 * 1 * 6) = 2 * (5 * α - 22) by omega]
            exact le_mul_of_one_le_left (by positivity) h8_ge1
          exact lt_of_le_of_lt hL (lt_of_lt_of_le hbd (mul_le_mul (pow_le_pow_left₀ (by positivity) hM _)
            (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs) _) (by positivity) (by positivity)))
        have hL_eq : ((P.p : ℝ) ^ (5 * α - 22)) ^ 2 = (P.p : ℝ) ^ (2 * (5 * α - 22)) := by
          rw [← pow_mul]; congr 1; ring
        have hR_eq : (((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 12 * ((10 : ℝ) ^ kS) ^ 7) ^ 2 =
            ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 24 * ((10 : ℝ) ^ kS) ^ 14 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
        rwa [hL_eq, hR_eq]
      have hstep : (P.p : ℝ) ^ (5 * α - 22) <
          ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 12 * ((10 : ℝ) ^ kS) ^ 7 :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h811_11 : (811 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 32 := by norm_num
      have h6_32 : (6 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 25 := by norm_num
      set K : ℕ := 25 * 11 * 32
      have hL10 : (10 : ℝ) ^ (62 * (5 * α - 22) * K) < ((P.p : ℝ) ^ (5 * α - 22)) ^ (α * K) := by
        have h1 := pow_lt_pow_left₀ hp62_r (by positivity) (show (5 * α - 22) * K ≠ 0 by
          dsimp only [K]; omega)
        rw [← pow_mul, ← pow_mul] at h1
        simpa only [show 62 * ((5 * α - 22) * K) = 62 * (5 * α - 22) * K by ring,
          show α * ((5 * α - 22) * K) = (5 * α - 22) * (α * K) by ring, pow_mul] using h1
      have hR10 : (((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 10) ^ 12 * ((10 : ℝ) ^ kS) ^ 7) ^ (α * K) ≤
          (10 : ℝ) ^ (α * (12 * (2 * 11 * 32 + 32 * 25 * 32 + 10 * 25 * 25 * 11) +
            7 * kS * 25 * 11 * 32)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, ← pow_mul (6 : ℝ), ← pow_mul (10 : ℝ)]
        have h1 : (6 / 5 : ℝ) ^ (12 * (α * K)) ≤ (10 : ℝ) ^ (α * (12 * (2 * 11 * 32))) := by
          rw [show 12 * (α * K) = 25 * (α * 12 * 11 * 32) by dsimp only [K]; ring, pow_mul]
          calc ((6 / 5 : ℝ) ^ 25) ^ (α * 12 * 11 * 32) ≤ ((10 : ℝ) ^ 2) ^ (α * 12 * 11 * 32) :=
                pow_le_pow_left₀ (by positivity) h65_25 _
            _ = (10 : ℝ) ^ (α * (12 * (2 * 11 * 32))) := by rw [← pow_mul]; congr 1; ring
        have h2 : (811 : ℝ) ^ (12 * (α * K)) ≤ (10 : ℝ) ^ (α * (12 * (32 * 25 * 32))) := by
          rw [show 12 * (α * K) = 11 * (α * 12 * 25 * 32) by dsimp only [K]; ring, pow_mul]
          calc ((811 : ℝ) ^ 11) ^ (α * 12 * 25 * 32) ≤ ((10 : ℝ) ^ 32) ^ (α * 12 * 25 * 32) :=
                pow_le_pow_left₀ (by positivity) h811_11 _
            _ = (10 : ℝ) ^ (α * (12 * (32 * 25 * 32))) := by rw [← pow_mul]; congr 1; ring
        have h3 : (6 : ℝ) ^ (10 * (12 * (α * K))) ≤ (10 : ℝ) ^ (α * (12 * (10 * 25 * 25 * 11))) := by
          rw [show 10 * (12 * (α * K)) = 32 * (α * 12 * 10 * 25 * 11) by dsimp only [K]; ring, pow_mul]
          calc ((6 : ℝ) ^ 32) ^ (α * 12 * 10 * 25 * 11) ≤ ((10 : ℝ) ^ 25) ^ (α * 12 * 10 * 25 * 11) :=
                pow_le_pow_left₀ (by positivity) h6_32 _
            _ = (10 : ℝ) ^ (α * (12 * (10 * 25 * 25 * 11))) := by rw [← pow_mul]; congr 1; ring
        have h4 : (10 : ℝ) ^ (kS * (7 * (α * K))) = (10 : ℝ) ^ (α * (7 * kS * 25 * 11 * 32)) := by
          congr 1; dsimp only [K]; ring
        rw [h4]
        calc (6 / 5 : ℝ) ^ (12 * (α * K)) * (811 : ℝ) ^ (12 * (α * K)) * (6 : ℝ) ^ (10 * (12 * (α * K))) *
                (10 : ℝ) ^ (α * (7 * kS * 25 * 11 * 32))
            ≤ (10 : ℝ) ^ (α * (12 * (2 * 11 * 32))) * (10 : ℝ) ^ (α * (12 * (32 * 25 * 32))) *
                (10 : ℝ) ^ (α * (12 * (10 * 25 * 25 * 11))) * (10 : ℝ) ^ (α * (7 * kS * 25 * 11 * 32)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity))
                (by positivity)
          _ = (10 : ℝ) ^ (α * (12 * (2 * 11 * 32 + 32 * 25 * 32 + 10 * 25 * 25 * 11) +
                7 * kS * 25 * 11 * 32)) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      have hlt := lt_of_lt_of_le (lt_trans hL10 (pow_lt_pow_left₀ hstep (by positivity) (by positivity))) hR10
      have hle : (10 : ℝ) ^ (α * (12 * (2 * 11 * 32 + 32 * 25 * 32 + 10 * 25 * 25 * 11) +
            7 * kS * 25 * 11 * 32)) ≤ (10 : ℝ) ^ (62 * (5 * α - 22) * K) :=
        pow_le_pow_right₀ (by norm_num) (by dsimp only [K]; simpa only [mul_assoc] using hnum)
      exact not_lt_of_ge hle hlt
    rcases hcases with ⟨hα, hs⟩ | ⟨hα, hs⟩ | ⟨hα, hs⟩ | ⟨hα, hs⟩ | ⟨hW10, ⟨hα, hs⟩ | ⟨hα, hs⟩ | ⟨hα, hs⟩⟩
    · exact hkill_unif 17 22 43 90 hα (by decide) (by decide) (by exact_mod_cast hs) (by norm_num) (by norm_num) (by decide)
    · exact hkill_unif 21 1 3 ((10 : ℝ) ^ 3) hα (by decide) (by decide) (by exact_mod_cast hs) (by positivity) (by norm_num) (by decide)
    · exact hkill_unif 25 1 5 ((10 : ℝ) ^ 5) hα (by decide) (by decide) (by exact_mod_cast hs) (by positivity) (by norm_num) (by decide)
    · exact hkill_unif 41 1 7 ((10 : ℝ) ^ 7) hα (by decide) (by decide) (by exact_mod_cast hs) (by positivity) (by norm_num) (by decide)
    · exact hkill_w10 9 4 hα (by decide) hW10 hs (by decide)
    · exact hkill_w10 13 10 hα (by decide) hW10 hs (by decide)
    · exact hkill_w10 17 14 hα (by decide) hW10 hs (by decide)

/-! ### Block 5 — `3 ∤ n` Direct Baker `ω ≤ 346`, Zero-`10^2200` Parabolic Kills (`3 ∣ n` & `15 ∤ n`), & `ERH × Baker (C = 6/5)` -/

private theorem odd_of_dvd_odd_dw6 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a :=
  hb.of_dvd_nat hab

private theorem bigOmega_mul_dw6 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_pow_dw6 {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prod_primes_dw6 (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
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
      bigOmega_mul_dw6 ha.ne_zero hs_ne,
      show bigOmega a = 1 by simpa only [pow_one] using bigOmega_prime_pow_dw6 ha 1,
      ih hs, add_comm]

private theorem bigOmega_m_div_rad_ge_28_dw6 {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hlin : 2 * omega n + 55 ≤ bigOmega n) :
    28 ≤ bigOmega (P.m / radical P.m) := by
  have hm_pos : 0 < P.m := m_pos_dw6 P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hbig_rad : bigOmega (radical P.m) = omega P.m :=
    bigOmega_prod_primes_dw6 P.m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hm_big : bigOmega P.m = bigOmega K + omega P.m := by
    conv_lhs => rw [← hKm]
    rw [bigOmega_mul_dw6 hK_pos.ne' hrad_pos.ne', hbig_rad]
  have hm2_big : bigOmega (P.m ^ 2) = 2 * bigOmega P.m := by
    rw [sq, bigOmega_mul_dw6 hm_pos.ne' hm_pos.ne']; ring
  have hn_big : bigOmega n = 1 + 2 * bigOmega P.m := by
    conv_lhs => rw [P.hn_eq]
    rw [hα1, pow_one,
      bigOmega_mul_dw6 P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      show bigOmega P.p = 1 by simpa only [pow_one] using bigOmega_prime_pow_dw6 P.hp_prime 1,
      hm2_big]
  omega

private theorem prime_dvd_finset_prod_dw6 {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hdvd : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hda | hds
    · exact ⟨a, Finset.mem_insert_self a s, hda⟩
    · obtain ⟨i, hi, hdi⟩ := ih hds
      exact ⟨i, Finset.mem_insert_of_mem hi, hdi⟩

private theorem abc_q0_pow_bound_dw6
    {q₀ e₀ a c₁ c₂ p d : ℕ} {A' B' C' : ℕ} {Kval : ℝ}
    (hq₀ : 2 ≤ q₀) (ha1 : a ≤ 1) (hp_lt_d : p < d) (hK : 0 < Kval)
    (hC_gt : q₀ ^ (2 * e₀ + 1 - a) < C')
    (hrad_lt : q₀ ^ a * radical (A' * B' * C') < q₀ ^ (e₀ + c₂))
    (hc1 : c₁ + 1 = c₂)
    (hgap : c₁ * d + c₂ * p < (d - p) * e₀)
    (habc : (C' : ℝ) < Kval * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :
    (q₀ : ℝ) ^ ((d - p) * e₀ - (c₁ * d + c₂ * p)) < Kval ^ d := by
  have hd_pos : 0 < d := by omega
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hqa_ge1 : (1 : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow a q₀ (by omega)
  have hqC : (q₀ : ℝ) ^ (2 * e₀ + 1) < ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) := by
    have hnat : q₀ ^ (2 * e₀ + 1) < q₀ ^ a * C' := by
      rw [show q₀ ^ (2 * e₀ + 1) = q₀ ^ a * q₀ ^ (2 * e₀ + 1 - a) by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]]
      exact Nat.mul_lt_mul_of_pos_left hC_gt (pow_pos (by omega) a)
    exact_mod_cast hnat
  have hrad_r : ((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) < (q₀ : ℝ) ^ (e₀ + c₂) := by
    exact_mod_cast hrad_lt
  have hqa_pow : ((q₀ ^ a : ℕ) : ℝ) ≤ ((q₀ ^ a : ℕ) : ℝ) ^ (1 + (p : ℝ) / (d : ℝ)) := by
    have hexp1 : (1 : ℝ) ≤ 1 + (p : ℝ) / (d : ℝ) := by
      have : (0 : ℝ) ≤ (p : ℝ) / (d : ℝ) := by positivity
      linarith
    calc ((q₀ ^ a : ℕ) : ℝ) = ((q₀ ^ a : ℕ) : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ((q₀ ^ a : ℕ) : ℝ) ^ (1 + (p : ℝ) / (d : ℝ)) := Real.rpow_le_rpow_of_exponent_le hqa_ge1 hexp1
  have hstep : (q₀ : ℝ) ^ (2 * e₀ + 1) < Kval * ((q₀ : ℝ) ^ (e₀ + c₂)) ^ (1 + (p : ℝ) / (d : ℝ)) := by
    have h1 : ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ) <
        Kval * (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ)) ^ (1 + (p : ℝ) / (d : ℝ)) := by
      calc ((q₀ ^ a : ℕ) : ℝ) * (C' : ℝ)
          < ((q₀ ^ a : ℕ) : ℝ) * (Kval * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :=
            mul_lt_mul_of_pos_left habc (by positivity)
        _ = Kval * (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) := by ring
        _ ≤ Kval * (((q₀ ^ a : ℕ) : ℝ) ^ (1 + (p : ℝ) / (d : ℝ)) *
              (radical (A' * B' * C') : ℝ) ^ (1 + (p : ℝ) / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqa_pow (by positivity)) hK.le
        _ = Kval * (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ)) ^ (1 + (p : ℝ) / (d : ℝ)) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
    have h2 : (((q₀ ^ a : ℕ) : ℝ) * (radical (A' * B' * C') : ℝ)) ^ (1 + (p : ℝ) / (d : ℝ)) <
        ((q₀ : ℝ) ^ (e₀ + c₂)) ^ (1 + (p : ℝ) / (d : ℝ)) :=
      Real.rpow_lt_rpow (by positivity) hrad_r (by positivity)
    exact lt_trans hqC (lt_trans h1 (mul_lt_mul_of_pos_left h2 hK))
  have hpow := pow_lt_pow_left₀ hstep (by positivity) hd_pos.ne'
  have hrpow : (((q₀ : ℝ) ^ (e₀ + c₂)) ^ (1 + (p : ℝ) / (d : ℝ))) ^ d =
      (q₀ : ℝ) ^ ((e₀ + c₂) * (d + p)) := by
    rw [← Real.rpow_natCast (((q₀ : ℝ) ^ _) ^ _) d, ← Real.rpow_mul (by positivity)]
    have hexp : (1 + (p : ℝ) / (d : ℝ)) * (d : ℝ) = ((d + p : ℕ) : ℝ) := by
      push_cast; field_simp [hd_rpos.ne']
    rw [hexp, Real.rpow_natCast, ← pow_mul]
  rw [← pow_mul, mul_pow, hrpow] at hpow
  have hsplit : (q₀ : ℝ) ^ ((2 * e₀ + 1) * d) =
      (q₀ : ℝ) ^ ((d - p) * e₀ - (c₁ * d + c₂ * p)) * (q₀ : ℝ) ^ ((e₀ + c₂) * (d + p)) := by
    rw [← pow_add]; congr 1
    have h1 : (d - p) * e₀ + (e₀ + c₂) * (d + p) = (2 * e₀ + 1) * d + (c₁ * d + c₂ * p) := by
      zify [(by omega : p ≤ d)]; rw [← hc1]; push_cast; ring
    omega
  rw [hsplit] at hpow
  exact lt_of_mul_lt_mul_right hpow (by positivity)

private theorem not_three_dvd_tier_C_sharp_triple_dw6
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
  have hm_pos : 0 < P.m := m_pos_dw6 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := prime_dvd_n_of_dvd_m_dw6 P (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw6 hodd hq₀_dvd_n
  have hq₀_ne3 : q₀ ≠ 3 := fun h ↦ h3 (h ▸ hq₀_dvd_n)
  have hq₀_ge5 : 5 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have ha_le1 : a ≤ 1 := by
    by_contra hgt
    have ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2 :=
      (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mpr (by omega)
    exact hnot_tierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2)
  have ha_cases : a = 0 ∨ a = 1 := by omega
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  set K' : ℕ := nonGeneratorExcess P q₀
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hK_eq : K = q₀ ^ (e₀ - 1) * K' := htier.2.1
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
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
    dsimp only [M₁, P₁]; rw [← Finset.prod_pow]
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
      obtain ⟨r, hrS1, hℓ_σr⟩ := prime_dvd_finset_prod_dw6 hℓ_pr S₁ _ hℓ_P1
      have hσr_eq : σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
        rw [sigma_one_prime_pow (hS₁_pr r hrS1)]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
      rw [hσr_eq] at hℓ_σr
      have hℓ_m2 : ℓ ∣ P.m ^ 2 := dvd_trans hℓ_P1 hP₁_dvd_m2
      have hℓ_m : ℓ ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hℓ_pr, hℓ_pr.dvd_of_dvd_pow hℓ_m2⟩
      have hℓ_dvd_n : ℓ ∣ n := prime_dvd_n_of_dvd_m_dw6 P (hℓ_pr.dvd_of_dvd_pow hℓ_m2)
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
            rw [hσℓ_eq]; have hℓ_eq : ℓ = 3 * (ℓ / 3) + 1 := by omega
            refine ⟨3 * (ℓ / 3) ^ 2 + 3 * (ℓ / 3) + 1, ?_⟩; (conv_lhs => rw [hℓ_eq]); ring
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
      _ ≤ q₀ ^ e₀ * (q₀ ^ e₀ * K' ^ 2) * K' ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM₁_le)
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
      calc 1024 * n = 1024 * (P.p * P.m ^ 2) := by conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one]
        _ ≤ 1024 * (P.p * (q₀ ^ (4 * e₀) * K' ^ 8)) := Nat.mul_le_mul_left 1024 (Nat.mul_le_mul_left P.p hm2_le)
        _ = (4 * P.p) * (256 * K' ^ 8) * q₀ ^ (4 * e₀) := by ring
        _ < (5 * q₀ ^ (2 * e₀)) * (625 * q₀ ^ 8) * q₀ ^ (4 * e₀) :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h4p_lt hK'8_lt) (by positivity)
        _ = 3125 * (q₀ ^ (2 * e₀) * q₀ ^ (4 * e₀) * q₀ ^ 8) := by ring
        _ = 3125 * q₀ ^ (6 * e₀ + 8) := by rw [← pow_add, ← pow_add, hexp_eq]
        _ < 4096 * q₀ ^ (6 * e₀ + 8) := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hq₀_pr.pos _)
        _ = 1024 * (4 * q₀ ^ (6 * e₀ + 8)) := by ring
    exact Nat.lt_of_mul_lt_mul_left h1024n
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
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
    · rw [ha1, pow_one]; exact (hq₀_pr.dvd_iff_one_le_factorization P.hs_pos.ne').mpr (by omega)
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
  have hA'_mul : q₀ ^ a * A' = A₀ := by dsimp only [A', A₀]; rw [← pow_add, Nat.add_sub_of_le (by omega)]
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
    have hq_succ_B : q₀ ^ (a + 1) ∣ B₀ := by rw [← hB'_mul, pow_succ]; exact mul_dvd_mul_left (q₀ ^ a) hqB'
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
    intro hqv; have h1 : 1 ≤ P.v.factorization q₀ := (hq₀_pr.dvd_iff_one_le_factorization P.hv_pos.ne').mp hqv
    omega
  have h2_dvd_pred : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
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
            dsimp only [OddPerfectParams.m]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrs P.u) P.v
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
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul h1 hcube.le) hK'_lt_q₀.le)
      _ = q₀ ^ (e₀ + 6) := by
          rw [show e₀ + 6 = 1 + 1 + 3 + 1 + e₀ by ring, pow_add, pow_add, pow_add, pow_add, pow_one]
  have hBpred_pos : 0 < B' * (q₀ - 1) := Nat.mul_pos hB'_pos (by omega)
  have hBpred_lt : B' * (q₀ - 1) < q₀ ^ 4 := by
    have hB'_le_B0 : B' ≤ B₀ := by
      calc B' = 1 * B' := (one_mul B').symm
        _ ≤ q₀ ^ a * B' := Nat.mul_le_mul_right B' (Nat.one_le_pow a q₀ hq₀_pr.pos)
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
      rcases hrp.dvd_mul.mp hrd with hrAB | hrC
      · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
        · exact Or.inl (hmem_n (dvd_trans (hrp.dvd_of_dvd_pow hrA) hq₀_dvd_n))
        · exact Or.inr (hmem_B (dvd_mul_of_dvd_left hrB _))
      · rcases hrp.dvd_mul.mp hrC with hr2qg | hrs'v2
        · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
          · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
            · exact Or.inr (hmem_B (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _))
            · exact Or.inr (hmem_B (dvd_mul_of_dvd_right hrpred _))
          · exact Or.inl (hmem_n (prime_dvd_n_of_dvd_m_dw6 P (hrp.dvd_of_dvd_pow (dvd_trans hrg hg_dvd_m2))))
        · rcases hrp.dvd_mul.mp hrs'v2 with hrs' | hrv2
          · have hrs : r ∣ P.s := dvd_trans hrs' ⟨q₀ ^ a, by rw [mul_comm, ← hs'_mul]⟩
            exact Or.inl (hmem_n (prime_dvd_n_of_dvd_sv_dw6 P (dvd_mul_of_dvd_left hrs P.v)))
          · exact Or.inl (hmem_n (prime_dvd_n_of_dvd_sv_dw6 P (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) P.s)))
    unfold omega
    exact le_trans (Finset.card_le_card hsub_pf) (Finset.card_union_le _ _)
  exact ⟨hq₀_ge5, he₀_pos, ha_cases, hn_lt,
    ⟨A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, hω_le, hBpred_pos, hBpred_lt⟩⟩

private theorem three_dvd_s_one_arbitrary_g_triple_dw6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hs1 : P.s = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (htierC : n ≤ (radical n) ^ 2)
    (he₀_ge2 : 2 ≤ P.m.factorization q₀) (hq₀_ge5 : 5 ≤ q₀) :
    let e₀ := P.m.factorization q₀
    ∃ A₀ B₀ C₀ : ℕ, 0 < A₀ ∧ 0 < B₀ ∧ A₀ + B₀ = C₀ ∧ Nat.Coprime A₀ B₀ ∧
      q₀ ^ (2 * e₀ + 1 - 0) < C₀ ∧
      q₀ ^ 0 * radical (A₀ * B₀ * C₀) < q₀ ^ (e₀ + 6) := by
  intro e₀
  have hnot_tierC : ¬ ((radical n) ^ 2 < n) := by omega
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw6 hodd (prime_dvd_n_of_dvd_m_dw6 P (Nat.dvd_of_mem_primeFactors hq₀))
  have h2_dvd_pred : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
  have hq₀_ndvd_v : ¬ (q₀ ∣ P.v) := by
    intro hqv
    have hsq : q₀ ^ 2 ∣ P.s * P.v ^ 2 := by rw [hs1, one_mul]; exact pow_dvd_pow_of_dvd hqv 2
    exact hnot_tierC (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd hsq)
  have htier := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hσ_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hK'_pos : 0 < nonGeneratorExcess P q₀ := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self (m_pos_dw6 P).ne'
    have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have hK_pos : 0 < P.m / radical P.m := by
      rcases Nat.eq_zero_or_pos (P.m / radical P.m) with h0 | hp
      · rw [h0, zero_mul] at hKm; have := m_pos_dw6 P; omega
      · exact hp
    have hK_eq := htier.2.1
    rcases Nat.eq_zero_or_pos (nonGeneratorExcess P q₀) with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  have hqg_lt_q3 : (q₀ - 1) * g < q₀ ^ 3 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos hK'_pos 2)) (htier.2.2.2.1 hnot_tierC).2
  have hp1 : P.p + 1 = 2 * P.v ^ 2 := by
    have h := P.hsigma_p; rw [hα1, hs1, mul_one, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  have hqg_ge4 : 4 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 4 ≤ q₀ - 1) hg_pos
  set A₀ : ℕ := q₀ ^ (2 * e₀ + 1)
  set B₀ : ℕ := (q₀ - 1) * g - 1
  set C₀ : ℕ := 2 * (q₀ - 1) * g * P.v ^ 2
  have hA₀_pos : 0 < A₀ := pow_pos hq₀_pr.pos _
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; omega
  have hsum₀ : A₀ + B₀ = C₀ := by
    have hsub : 1 + B₀ = (q₀ - 1) * g := by dsimp only [B₀]; omega
    calc A₀ + B₀ = (1 + (q₀ - 1) * (P.p * g)) + B₀ := by rw [← hgeom]
      _ = (q₀ - 1) * g * P.p + (1 + B₀) := by ring
      _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
      _ = (q₀ - 1) * g * (P.p + 1) := by ring
      _ = (q₀ - 1) * g * (2 * P.v ^ 2) := by rw [hp1]
      _ = C₀ := by dsimp only [C₀]; ring
  have hcop₀ : Nat.Coprime A₀ B₀ := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqB ↦ ?_).pow_left _
    have hqA : q₀ ∣ A₀ := dvd_pow_self q₀ (by omega)
    have hqC : q₀ ∣ C₀ := hsum₀ ▸ dvd_add hqA hqB
    have hcop_2qg : Nat.Coprime q₀ (2 * (q₀ - 1) * g) := by
      refine Nat.Coprime.mul_right (Nat.Coprime.mul_right ?_ ?_) ?_
      · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
      · exact hq₀_pr.coprime_iff_not_dvd.mpr fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega
      · refine hq₀_pr.coprime_iff_not_dvd.mpr fun hqg ↦ ?_
        have hqσ : q₀ ∣ σ 1 (q₀ ^ (2 * e₀)) := hpg ▸ dvd_mul_of_dvd_right hqg P.p
        exact hq₀_pr.not_dvd_one
          ((coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqσ)
    exact hq₀_ndvd_v (hq₀_pr.dvd_of_dvd_pow (hcop_2qg.dvd_of_dvd_mul_left hqC))
  have hgv2_lt : g * P.v ^ 2 < q₀ ^ (2 * e₀) := by
    have hq3_le : q₀ ^ 3 ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    have hB0_lt : B₀ < q₀ ^ (2 * e₀) := lt_of_lt_of_le (lt_trans (by dsimp only [B₀]; omega) hqg_lt_q3) hq3_le
    have hmul : 2 * (q₀ - 1) * (g * P.v ^ 2) < 2 * (q₀ - 1) * q₀ ^ (2 * e₀) := by
      calc 2 * (q₀ - 1) * (g * P.v ^ 2) = A₀ + B₀ := by rw [hsum₀]; dsimp only [C₀]; ring
        _ < q₀ ^ (2 * e₀ + 1) + q₀ ^ (2 * e₀) := Nat.add_lt_add_left hB0_lt _
        _ = (q₀ + 1) * q₀ ^ (2 * e₀) := by rw [pow_succ]; ring
        _ ≤ (2 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hrad_le : radical (A₀ * B₀ * C₀) ≤ q₀ * B₀ * (q₀ - 1) * g * P.v := by
    have hT_pos : 0 < q₀ * B₀ * (q₀ - 1) * g * P.v := by
      have hq1 : 0 < q₀ - 1 := by omega
      have := hq₀_pr.pos; have := P.hv_pos; positivity
    refine radical_le_of_primeFactors_dvd hT_pos fun r hr ↦ ?_
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rcases hrp.dvd_mul.mp hrd with hrAB | hrC
    · rcases hrp.dvd_mul.mp hrAB with hrA | hrB
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrA) B₀) (q₀ - 1)) g) P.v
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right hrB q₀) (q₀ - 1)) g) P.v
    · rcases hrp.dvd_mul.mp hrC with hr2qg | hrv2
      · rcases hrp.dvd_mul.mp hr2qg with hr2q | hrg
        · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) g) P.v
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred _) g) P.v
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrg _) P.v
      · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _
  have hrad_sq : (radical (A₀ * B₀ * C₀)) ^ 2 < (q₀ ^ (e₀ + 6)) ^ 2 := by
    have hB0_lt_q3 : B₀ < q₀ ^ 3 := lt_trans (by dsimp only [B₀]; omega) hqg_lt_q3
    have hB02_lt : B₀ ^ 2 < q₀ ^ 6 := by
      have := Nat.pow_lt_pow_left hB0_lt_q3 (by decide : 2 ≠ 0); rwa [← pow_mul] at this
    have hpredg_lt : (q₀ - 1) ^ 2 * g < q₀ ^ 4 := by
      calc (q₀ - 1) ^ 2 * g = (q₀ - 1) * ((q₀ - 1) * g) := by ring
        _ < q₀ * q₀ ^ 3 := Nat.mul_lt_mul_of_lt_of_lt (by omega) hqg_lt_q3
        _ = q₀ ^ 4 := by ring
    calc (radical (A₀ * B₀ * C₀)) ^ 2
        ≤ (q₀ * B₀ * (q₀ - 1) * g * P.v) ^ 2 := Nat.pow_le_pow_left hrad_le 2
      _ = q₀ ^ 2 * B₀ ^ 2 * ((q₀ - 1) ^ 2 * g) * (g * P.v ^ 2) := by ring
      _ < q₀ ^ 2 * q₀ ^ 6 * q₀ ^ 4 * q₀ ^ (2 * e₀) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_left hB02_lt (pow_pos hq₀_pr.pos 2)) hpredg_lt)
            hgv2_lt
      _ = (q₀ ^ (e₀ + 6)) ^ 2 := by
          rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  refine ⟨A₀, B₀, C₀, hA₀_pos, hB₀_pos, hsum₀, hcop₀, ?_, ?_⟩
  · rw [Nat.sub_zero]; dsimp only [A₀] at hsum₀; omega
  · rw [pow_zero, one_mul]; exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hrad_sq

/-- **Block 5 (Theorem 5.1 — `3 ∤ n` ALL `a ∈ {0, 1}` Direct Baker `ω ≤ 346` Explosion)**:
Using the sharp `3 ∤ n` Tier-C triple (`10 ^ 2199 < q₀ ^ (6 * e₀ + 8)`) + `BPF` certificates
`(1/8, 1/2) ≤ 52601`, `(1/12, 1/2) ≤ 1555408796`, and `(1/6, 1/2) ≤ 811` at `C ≤ 6 / 5`,
shatters Wave 1's `ω ≤ 87` (`e₀ ≥ 100`) all the way to **`ω ≤ 346`** (`e₀ ≥ 100`), killing all 7
exact certified regimes `e₀ ≥ 10 (ω ≤ 30)` through `e₀ ≥ 100 (ω ≤ 346)`. -/
theorem not_three_dvd_all_a_direct_baker_omega_346_impossible
    {C : ℝ} (_ : 0 < C) (hC65 : C ≤ 6 / 5)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (htierC : n ≤ (radical n) ^ 2) :
    let e₀ := P.m.factorization q₀
    ((10 ≤ e₀ ∧ omega n ≤ 30) ∨
     (12 ≤ e₀ ∧ omega n ≤ 79) ∨
     (15 ≤ e₀ ∧ omega n ≤ 128) ∨
     (20 ≤ e₀ ∧ omega n ≤ 187) ∨
     (30 ≤ e₀ ∧ omega n ≤ 251) ∨
     (60 ≤ e₀ ∧ omega n ≤ 318) ∨
     (100 ≤ e₀ ∧ omega n ≤ 346)) → False := by
  intro e₀ hcases
  obtain ⟨hq₀_ge5, he₀_pos, ha_cases, hn_lt,
      A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, hω_le, hBpred_pos, hBpred_lt⟩ :=
    not_three_dvd_tier_C_sharp_triple_dw6 hodd hperf h3 P hα1 hq₀ hp_dvd htierC
  have hq0_lb : (10 : ℝ) ^ 2199 < (q₀ : ℝ) ^ (6 * e₀ + 8) := by
    have hn1 : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have h4 : 10 * 10 ^ 2199 < 4 * q₀ ^ (6 * e₀ + 8) := by
      have : 10 * 10 ^ 2199 = 10 ^ 2200 := by rw [← pow_succ']
      rw [this]; exact lt_trans hn1 hn_lt
    have hnat : 10 ^ 2199 < q₀ ^ (6 * e₀ + 8) := by omega
    exact_mod_cast hnat
  have h65_25 : ((6 / 5 : ℝ)) ^ 25 ≤ (10 : ℝ) ^ 2 := by norm_num
  have hB8 : (52601 : ℝ) ^ 18 ≤ (10 : ℝ) ^ 85 := by norm_num
  have hB12 : (1555408796 : ℝ) ^ 26 ≤ (10 : ℝ) ^ 239 := by norm_num
  have hB6 : (811 : ℝ) ^ 11 ≤ (10 : ℝ) ^ 32 := by norm_num
  have h8_31 : (8 : ℝ) ^ 31 ≤ (10 : ℝ) ^ 28 := by norm_num
  have h12_25 : (12 : ℝ) ^ 25 ≤ (10 : ℝ) ^ 27 := by norm_num
  have h6_122 : (6 : ℝ) ^ 122 ≤ (10 : ℝ) ^ 95 := by norm_num
  have hkill : ∀ (eMin W t rB sB rt st : ℕ) (B : ℝ),
      eMin ≤ e₀ → omega n ≤ W → 2 ≤ t → 0 < B → 0 < rB → 0 < rt →
      bakerPrimeProdFactor (1 / (t : ℝ)) (1 / 2) ≤ B →
      B ^ rB ≤ (10 : ℝ) ^ sB → (t : ℝ) ^ rt ≤ (10 : ℝ) ^ st →
      7 * t + 6 < (t - 1) * eMin →
      t * (6 * eMin + 8) * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB) ≤
        2199 * ((t - 1) * eMin - (7 * t + 6)) * 25 * rB * rt → False := by
    intro eMin W t rB sB rt st B he_ge hW ht hB_pos hrB hrt hcert hB_ub ht_ub hgap hnum
    have ht_pos : 0 < t := by omega
    have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
    have habc := hBaker (1 / (t : ℝ)) (one_div_pos.mpr ht_rpos) A' B' C' hA'_pos hB'_pos hsum' hcop'
    have hinv_t : (1 / (t : ℝ)) ^ (-(omega (A' * B' * C') : ℤ)) ≤
        (t : ℝ) ^ W * (t : ℝ) ^ omega (B' * (q₀ - 1)) := by
      rw [inv_nat_zpow_neg_dw6 ht_pos, ← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) (by omega)
    have habs_B : (t : ℝ) ^ omega (B' * (q₀ - 1)) ≤ B * (q₀ : ℝ) ^ 2 := by
      have h1 := baker_prime_prod_absorption (ε₀ := 1 / (t : ℝ)) (δ := 1 / 2)
        (one_div_pos.mpr ht_rpos) (by norm_num) hBpred_pos.ne'
      rw [inv_nat_zpow_neg_dw6 ht_pos] at h1
      have hrad_le : (radical (B' * (q₀ - 1)) : ℝ) ≤ (q₀ : ℝ) ^ 4 := by
        have hnat : radical (B' * (q₀ - 1)) ≤ q₀ ^ 4 :=
          le_trans (Nat.le_of_dvd hBpred_pos (radical_dvd_self hBpred_pos.ne').1) hBpred_lt.le
        exact_mod_cast hnat
      have hrpow_q2 : (radical (B' * (q₀ - 1)) : ℝ) ^ (1 / 2 : ℝ) ≤ (q₀ : ℝ) ^ 2 := by
        calc (radical (B' * (q₀ - 1)) : ℝ) ^ (1 / 2 : ℝ)
            ≤ ((q₀ : ℝ) ^ 4) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by norm_num)
          _ = (q₀ : ℝ) ^ 2 := by
              rw [← Real.rpow_natCast (q₀ : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg q₀)]
              have : ((4 : ℕ) : ℝ) * (1 / 2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
              rw [this, Real.rpow_natCast]
      exact le_trans h1 (mul_le_mul hcert hrpow_q2 (by positivity) hB_pos.le)
    set M : ℝ := (6 / 5 : ℝ) * B * (t : ℝ) ^ W
    have hM_pos : 0 < M := by dsimp only [M]; positivity
    have habc' : (C' : ℝ) < (M * (q₀ : ℝ) ^ 2) * (radical (A' * B' * C') : ℝ) ^ (1 + ((1 : ℕ) : ℝ) / (t : ℝ)) := by
      have hle : C * (1 / (t : ℝ)) ^ (-(omega (A' * B' * C') : ℤ)) ≤ M * (q₀ : ℝ) ^ 2 := by
        calc C * (1 / (t : ℝ)) ^ (-(omega (A' * B' * C') : ℤ))
            ≤ (6 / 5 : ℝ) * ((t : ℝ) ^ W * (t : ℝ) ^ omega (B' * (q₀ - 1))) :=
              mul_le_mul hC65 hinv_t (by positivity) (by norm_num)
          _ ≤ (6 / 5 : ℝ) * ((t : ℝ) ^ W * (B * (q₀ : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs_B (by positivity)) (by norm_num)
          _ = M * (q₀ : ℝ) ^ 2 := by dsimp only [M]; ring
      simpa only [Nat.cast_one] using lt_of_lt_of_le habc (mul_le_mul_of_nonneg_right hle (by positivity))
    have hq_pow0 := abc_q0_pow_bound_dw6 (c₁ := 5) (c₂ := 6) (p := 1) (d := t) (by omega)
      (by rcases ha_cases with h | h <;> omega) (by omega) (by positivity) hC'_gt hrad_sharp rfl
      (by
        have h1 : (t - 1) * eMin ≤ (t - 1) * e₀ := Nat.mul_le_mul_left _ he_ge
        dsimp only [e₀] at h1; omega) habc'
    rw [mul_pow, ← pow_mul (q₀ : ℝ)] at hq_pow0
    set E := (t - 1) * e₀ - (7 * t + 6)
    have hE_pos : 0 < E := by
      have h1 : (t - 1) * eMin ≤ (t - 1) * e₀ := Nat.mul_le_mul_left _ he_ge
      dsimp only [E]; omega
    have hq_E : (q₀ : ℝ) ^ E < M ^ t := by
      have hsplit : (q₀ : ℝ) ^ ((t - 1) * P.m.factorization q₀ - (5 * t + 6 * 1)) =
          (q₀ : ℝ) ^ E * (q₀ : ℝ) ^ (2 * t) := by
        rw [← pow_add]; congr 1
        have h1 : (t - 1) * eMin ≤ (t - 1) * e₀ := Nat.mul_le_mul_left _ he_ge
        dsimp only [E, e₀] at h1 ⊢; omega
      rw [hsplit] at hq_pow0
      exact lt_of_mul_lt_mul_right hq_pow0 (by positivity)
    -- Monotonicity in `e₀ ≥ eMin`: `((t-1)*eMin - (7t+6)) * (6*e₀ + 8) ≤ E * (6*eMin + 8)`!
    set Emin := (t - 1) * eMin - (7 * t + 6)
    have hmono : Emin * (6 * e₀ + 8) ≤ E * (6 * eMin + 8) := by
      dsimp only [E, Emin]
      have hle_m : 7 * t + 6 ≤ (t - 1) * eMin := by omega
      have hle_0 : 7 * t + 6 ≤ (t - 1) * e₀ := le_trans hle_m (Nat.mul_le_mul_left _ he_ge)
      zify [hle_m, hle_0, (by omega : 1 ≤ t)]
      have hge_z : (eMin : ℤ) ≤ (e₀ : ℤ) := by exact_mod_cast he_ge
      have ht_z : (2 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
      nlinarith
    set K : ℕ := 25 * rB * rt
    have hK_pos : 0 < K := by dsimp only [K]; positivity
    have hL10 : (10 : ℝ) ^ (2199 * Emin * (6 * e₀ + 8) * K) <
        (M ^ t) ^ ((6 * e₀ + 8) * (6 * eMin + 8) * K) := by
      have h1 : (10 : ℝ) ^ (2199 * Emin * (6 * e₀ + 8) * K) ≤
          (10 : ℝ) ^ (2199 * E * (6 * eMin + 8) * K) :=
        pow_le_pow_right₀ (by norm_num) (by
          calc 2199 * Emin * (6 * e₀ + 8) * K = 2199 * (Emin * (6 * e₀ + 8)) * K := by ring
            _ ≤ 2199 * (E * (6 * eMin + 8)) * K :=
                Nat.mul_le_mul_right K (Nat.mul_le_mul_left 2199 hmono)
            _ = 2199 * E * (6 * eMin + 8) * K := by ring)
      have h2 := pow_lt_pow_left₀ hq0_lb (by positivity) (show E * (6 * eMin + 8) * K ≠ 0 by positivity)
      rw [← pow_mul, ← pow_mul] at h2
      have h3 := pow_lt_pow_left₀ hq_E (by positivity) (show (6 * e₀ + 8) * (6 * eMin + 8) * K ≠ 0 by positivity)
      rw [← pow_mul] at h3
      have hexp1 : 2199 * (E * (6 * eMin + 8) * K) = 2199 * E * (6 * eMin + 8) * K := by ring
      have hexp2 : (6 * e₀ + 8) * (E * (6 * eMin + 8) * K) = E * ((6 * e₀ + 8) * (6 * eMin + 8) * K) := by ring
      rw [hexp1, hexp2] at h2
      exact lt_of_le_of_lt h1 (lt_trans h2 h3)
    have hR10 : (M ^ t) ^ ((6 * e₀ + 8) * (6 * eMin + 8) * K) ≤
        (10 : ℝ) ^ ((t * (6 * eMin + 8) * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB)) * (6 * e₀ + 8)) := by
      rw [← pow_mul]; dsimp only [M]; rw [mul_pow, mul_pow, ← pow_mul (t : ℝ)]
      set Pexp := t * ((6 * e₀ + 8) * (6 * eMin + 8) * K)
      have h1 : (6 / 5 : ℝ) ^ Pexp ≤ (10 : ℝ) ^ (t * (6 * eMin + 8) * (2 * rB * rt) * (6 * e₀ + 8)) := by
        rw [show Pexp = 25 * (t * (6 * eMin + 8) * rB * rt * (6 * e₀ + 8)) by dsimp only [Pexp, K]; ring, pow_mul]
        calc ((6 / 5 : ℝ) ^ 25) ^ (t * (6 * eMin + 8) * rB * rt * (6 * e₀ + 8))
            ≤ ((10 : ℝ) ^ 2) ^ (t * (6 * eMin + 8) * rB * rt * (6 * e₀ + 8)) := pow_le_pow_left₀ (by positivity) h65_25 _
          _ = (10 : ℝ) ^ (t * (6 * eMin + 8) * (2 * rB * rt) * (6 * e₀ + 8)) := by rw [← pow_mul]; congr 1; ring
      have h2 : B ^ Pexp ≤ (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * sB * rt) * (6 * e₀ + 8)) := by
        rw [show Pexp = rB * (t * (6 * eMin + 8) * 25 * rt * (6 * e₀ + 8)) by dsimp only [Pexp, K]; ring, pow_mul]
        calc (B ^ rB) ^ (t * (6 * eMin + 8) * 25 * rt * (6 * e₀ + 8))
            ≤ ((10 : ℝ) ^ sB) ^ (t * (6 * eMin + 8) * 25 * rt * (6 * e₀ + 8)) := pow_le_pow_left₀ (by positivity) hB_ub _
          _ = (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * sB * rt) * (6 * e₀ + 8)) := by rw [← pow_mul]; congr 1; ring
      have h3 : (t : ℝ) ^ (W * Pexp) ≤ (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * W * st * rB) * (6 * e₀ + 8)) := by
        rw [show W * Pexp = rt * (t * (6 * eMin + 8) * 25 * W * rB * (6 * e₀ + 8)) by dsimp only [Pexp, K]; ring, pow_mul]
        calc ((t : ℝ) ^ rt) ^ (t * (6 * eMin + 8) * 25 * W * rB * (6 * e₀ + 8))
            ≤ ((10 : ℝ) ^ st) ^ (t * (6 * eMin + 8) * 25 * W * rB * (6 * e₀ + 8)) := pow_le_pow_left₀ (by positivity) ht_ub _
          _ = (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * W * st * rB) * (6 * e₀ + 8)) := by rw [← pow_mul]; congr 1; ring
      calc (6 / 5 : ℝ) ^ Pexp * B ^ Pexp * (t : ℝ) ^ (W * Pexp)
          ≤ (10 : ℝ) ^ (t * (6 * eMin + 8) * (2 * rB * rt) * (6 * e₀ + 8)) *
              (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * sB * rt) * (6 * e₀ + 8)) *
              (10 : ℝ) ^ (t * (6 * eMin + 8) * (25 * W * st * rB) * (6 * e₀ + 8)) :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ ((t * (6 * eMin + 8) * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB)) * (6 * e₀ + 8)) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hlt := lt_of_lt_of_le hL10 hR10
    have hle : (10 : ℝ) ^ ((t * (6 * eMin + 8) * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB)) * (6 * e₀ + 8)) ≤
        (10 : ℝ) ^ (2199 * Emin * (6 * e₀ + 8) * K) := by
      refine pow_le_pow_right₀ (by norm_num) ?_
      calc (t * (6 * eMin + 8) * (2 * rB * rt + 25 * sB * rt + 25 * W * st * rB)) * (6 * e₀ + 8)
          ≤ (2199 * Emin * K) * (6 * e₀ + 8) :=
            Nat.mul_le_mul_right _ (by dsimp only [Emin, K]; simpa only [mul_assoc] using hnum)
        _ = 2199 * Emin * (6 * e₀ + 8) * K := by ring
    exact not_lt_of_ge hle hlt
  rcases hcases with ⟨he, hW⟩ | ⟨he, hW⟩ | ⟨he, hW⟩ | ⟨he, hW⟩ | ⟨he, hW⟩ | ⟨he, hW⟩ | ⟨he, hW⟩
  · exact hkill 10 30 8 18 85 31 28 52601 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_dawn_certs.2.2.2.2.2.2)
      hB8 h8_31 (by decide) (by decide)
  · exact hkill 12 79 12 26 239 25 27 1555408796 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_dawn_certs.2.2.2.1)
      hB12 h12_25 (by decide) (by decide)
  · exact hkill 15 128 8 18 85 31 28 52601 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_dawn_certs.2.2.2.2.2.2)
      hB8 h8_31 (by decide) (by decide)
  · exact hkill 20 187 6 11 32 122 95 811 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_sixth_half_cert)
      hB6 h6_122 (by decide) (by decide)
  · exact hkill 30 251 6 11 32 122 95 811 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_sixth_half_cert)
      hB6 h6_122 (by decide) (by decide)
  · exact hkill 60 318 6 11 32 122 95 811 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_sixth_half_cert)
      hB6 h6_122 (by decide) (by decide)
  · exact hkill 100 346 6 11 32 122 95 811 he hW (by decide) (by norm_num) (by decide) (by decide)
      (by simpa only [Nat.cast_ofNat] using baker_prime_prod_sixth_half_cert)
      hB6 h6_122 (by decide) (by decide)

/-- **Block 5 (Theorem 5.2 — Zero-`10^2200` Parabolic Tier-C Kills for `3 ∣ n` & `15 ∤ n`)**:
Uses **ONLY** `2 * omega n + 55 ≤ bigOmega n` and `n ≤ (radical n) ^ 2` (ZERO `10 ^ 2200`!) via
`odd_perfect_parabolic_tier_C_lower_bound` (`P.m.minFac ^ (29 - e₀) < q₀`):
1. **`3 ∣ n` allowed, `P.s = 1`, `g = 1` (`P.p = σ 1 (q₀ ^ (2 * e₀))`), Baker `1/2`**:
   kills `e₀ = 9 (C ≤ 10^2)`, `e₀ = 12 (C ≤ 10^12)`, `e₀ = 15 (C ≤ 10^19)`, `e₀ = 18 (C ≤ 10^21)`,
   `e₀ = 24 (C ≤ 10^12)`;
2. **`3 ∣ n` allowed, `P.s = 1`, ARBITRARY `g`, Oracle-repaired `EffectiveABC K(1/24)`**:
   kills `e₀ = 10 (10^39)`, `e₀ = 12 (10^50)`, `e₀ = 15 (10^60)`, `e₀ = 18 (10^62)`,
   `e₀ = 20 (10^59)`, `e₀ = 24 (10^42)`;
3. **`15 ∤ n` (`¬ 3 ∣ n ∧ ¬ 5 ∣ n`), ALL `g`, ALL `P.s`**:
   - Baker `1/2`: kills `e₀ = 18 (C ≤ 10)`, `e₀ = 20 (C ≤ 10^7)`, `e₀ = 22 (C ≤ 10^10)`, `e₀ = 24 (C ≤ 10^9)`;
   - `EffectiveABC K(1/24)`: kills `e₀ = 7 (10^27)`, `e₀ = 10 (10^69)`, `e₀ = 14 (10^103)`,
     `e₀ = 18 (10^111)`, `e₀ = 24 (10^75)`. -/
theorem parabolic_three_dvd_and_fifteen_not_dvd_zero_n2200_kills
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hlin : 2 * omega n + 55 ≤ bigOmega n) (htierC : n ≤ (radical n) ^ 2) :
    let e₀ := P.m.factorization q₀
    (P.s = 1 → P.p = σ 1 (q₀ ^ (2 * e₀)) →
      ∀ {C : ℝ}, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((e₀ = 9 ∧ C ≤ (10 : ℝ) ^ 2) ∨ (e₀ = 12 ∧ C ≤ (10 : ℝ) ^ 12) ∨
         (e₀ = 15 ∧ C ≤ (10 : ℝ) ^ 19) ∨ (e₀ = 18 ∧ C ≤ (10 : ℝ) ^ 21) ∨
         (e₀ = 24 ∧ C ≤ (10 : ℝ) ^ 12)) → False) ∧
    (P.s = 1 →
      ∀ {K : ℝ → ℝ}, EffectiveABCConjectureStmt K →
        ((e₀ = 10 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 39) ∨ (e₀ = 12 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 50) ∨
         (e₀ = 15 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 60) ∨ (e₀ = 18 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 62) ∨
         (e₀ = 20 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 59) ∨ (e₀ = 24 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 42)) → False) ∧
    (¬ 3 ∣ n → ¬ 5 ∣ n →
      (∀ {C : ℝ}, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        ((e₀ = 18 ∧ C ≤ (10 : ℝ) ^ 1) ∨ (e₀ = 20 ∧ C ≤ (10 : ℝ) ^ 7) ∨
         (e₀ = 22 ∧ C ≤ (10 : ℝ) ^ 10) ∨ (e₀ = 24 ∧ C ≤ (10 : ℝ) ^ 9)) → False) ∧
      (∀ {K : ℝ → ℝ}, EffectiveABCConjectureStmt K →
        ((e₀ = 7 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 27) ∨ (e₀ = 10 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 69) ∨
         (e₀ = 14 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 103) ∨ (e₀ = 18 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 111) ∨
         (e₀ = 24 ∧ K (1 / 24) ≤ (10 : ℝ) ^ 75)) → False)) := by
  intro e₀
  have hnot_tierC : ¬ ((radical n) ^ 2 < n) := by omega
  have hL28 : 28 ≤ bigOmega (P.m / radical P.m) := bigOmega_m_div_rad_ge_28_dw6 P hα1 hlin
  have hm_pos : 0 < P.m := m_pos_dw6 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw6 hodd (prime_dvd_n_of_dvd_m_dw6 P (Nat.dvd_of_mem_primeFactors hq₀))
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hm_gt1 : 1 < P.m := by have := Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hq₀); omega
  have hmf_pr : P.m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_odd : Odd P.m.minFac := odd_of_dvd_odd_dw6 hodd (prime_dvd_n_of_dvd_m_dw6 P (Nat.minFac_dvd P.m))
  have hmf_ge3 : 3 ≤ P.m.minFac := by have := hmf_pr.two_le; rcases hmf_odd with ⟨t, ht⟩; omega
  have hpar_3 : e₀ ≤ 28 → 3 ^ (29 - e₀) < q₀ := fun he28 ↦ by
    have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd hL28 he28 hnot_tierC).1
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hmf_ge3 (29 - e₀)) (by simpa only [show 28 + 1 = 29 by decide] using hpar)
  have h3_65 : (10 : ℝ) ^ 31 ≤ (3 : ℝ) ^ 65 := by norm_num
  have h7_71 : (10 : ℝ) ^ 60 < (7 : ℝ) ^ 71 := by norm_num
  have hB20 : (20381853 : ℝ) ^ 29 ≤ (10 : ℝ) ^ 212 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `3 ∣ n` allowed, `P.s = 1`, `g = 1`, Baker `1/2`
    intro hs1 hp_eq C hC hBaker hcases
    have hp1 : P.p + 1 = 2 * P.v ^ 2 := by
      have h := P.hsigma_p; rw [hα1, hs1, mul_one, sigma_one_prime_pow P.hp_prime] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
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
      have := Nat.le_of_dvd hA_pos h; dsimp only [A] at this; omega
    have hC₀_gt : q₀ ^ (2 * e₀ + 1 - 0) < C₀ := by rw [Nat.sub_zero]; dsimp only [A, B] at hsum; omega
    have he₀_pos : 1 ≤ e₀ :=
      (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
    have hv_lt : P.v < q₀ ^ e₀ := by
      have hsq : P.v ^ 2 < (q₀ ^ e₀) ^ 2 := by
        have hmul : 2 * (q₀ - 1) * P.v ^ 2 < 2 * (q₀ - 1) * (q₀ ^ e₀) ^ 2 := by
          have hq2e_ge : 2 ≤ q₀ ^ (2 * e₀) := by
            have : 3 ^ 2 ≤ q₀ ^ (2 * e₀) :=
              le_trans (Nat.pow_le_pow_left hq₀_ge3 2) (Nat.pow_le_pow_right hq₀_pr.pos (by omega))
            omega
          have h2pred : 2 * (q₀ - 1) = q₀ + (q₀ - 2) := by omega
          calc 2 * (q₀ - 1) * P.v ^ 2 = (q₀ - 2) + q₀ ^ (2 * e₀ + 1) := hsum.symm
            _ < (q₀ - 2) * q₀ ^ (2 * e₀) + q₀ ^ (2 * e₀ + 1) :=
                Nat.add_lt_add_right (lt_mul_of_one_lt_right (by omega) (by omega)) _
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
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrB) _) (q₀ - 1)) P.v
        · rcases hrp.dvd_mul.mp hrC with hr2q | hrv2
          · rcases hrp.dvd_mul.mp hr2q with hr2 | hrpred
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hr2 h2_dvd_pred) _) P.v
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrpred _) P.v
          · exact dvd_mul_of_dvd_right (hrp.dvd_of_dvd_pow hrv2) _
      calc radical (A * B * C₀) ≤ (q₀ - 2) * q₀ * (q₀ - 1) * P.v := hrad_le
        _ < q₀ * q₀ * q₀ * q₀ ^ e₀ :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_pos_right (by omega) hq₀_pr.pos) (by omega)) hv_lt
        _ = q₀ ^ (e₀ + 3) := by rw [show e₀ + 3 = 1 + 1 + 1 + e₀ by ring, pow_add, pow_add, pow_add, pow_one]
    have habc := baker_effective_of_cert_dw6 (ε₀ := 1 / 4) (δ := 1 / 4) (B := 20381853)
      hC (by norm_num) (by norm_num) baker_prime_prod_quarter_quarter_cert.2 hBaker hA_pos hB_pos hsum hcop
    have habc' : (C₀ : ℝ) < (20381853 * C) * (radical (A * B * C₀) : ℝ) ^ (1 + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) := by
      have : (1 : ℝ) + (1 / 4 + 1 / 4) = 1 + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
      rwa [this] at habc
    have hkill1 : ∀ (ev kC : ℕ), e₀ = ev → 8 ≤ ev → ev ≤ 28 → C ≤ (10 : ℝ) ^ kC →
        2 * (212 + 29 * kC) * 65 ≤ (29 - ev) * (ev - 7) * 31 * 29 → False := by
      intro ev kC hev he8 he28 hCk hnum
      have hq_bd := abc_q0_pow_bound_dw6 (c₁ := 2) (c₂ := 3) (p := 1) (d := 2) (by omega)
        (by decide) (by decide) (by positivity) hC₀_gt hrad_lt rfl (by omega) habc'
      have h3q : (3 : ℝ) ^ (29 - ev) < (q₀ : ℝ) := by exact_mod_cast (hev ▸ hpar_3 (by omega))
      rw [hev] at hq_bd
      have hstep : (3 : ℝ) ^ ((29 - ev) * (ev - 7)) < (20381853 * (10 : ℝ) ^ kC) ^ 2 := by
        have h1 : (3 : ℝ) ^ ((29 - ev) * (ev - 7)) < (q₀ : ℝ) ^ (ev - 7) := by
          rw [pow_mul]; exact pow_lt_pow_left₀ h3q (by positivity) (by omega)
        have h2 : (20381853 * C) ^ 2 ≤ (20381853 * (10 : ℝ) ^ kC) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hCk (by norm_num)) 2
        exact lt_of_lt_of_le (lt_trans h1 (by simpa only [show (2 - 1) * ev - (2 * 2 + 3 * 1) = ev - 7 by omega] using hq_bd)) h2
      have hL10 : (10 : ℝ) ^ ((29 - ev) * (ev - 7) * 31 * 29) ≤
          ((3 : ℝ) ^ ((29 - ev) * (ev - 7))) ^ (65 * 29) := by
        calc (10 : ℝ) ^ ((29 - ev) * (ev - 7) * 31 * 29)
            = ((10 : ℝ) ^ 31) ^ ((29 - ev) * (ev - 7) * 29) := by rw [← pow_mul]; congr 1; ring
          _ ≤ ((3 : ℝ) ^ 65) ^ ((29 - ev) * (ev - 7) * 29) := pow_le_pow_left₀ (by positivity) h3_65 _
          _ = ((3 : ℝ) ^ ((29 - ev) * (ev - 7))) ^ (65 * 29) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have hR10 : ((20381853 * (10 : ℝ) ^ kC) ^ 2) ^ (65 * 29) ≤
          (10 : ℝ) ^ (2 * (212 + 29 * kC) * 65) := by
        rw [← pow_mul, mul_pow, ← pow_mul (10 : ℝ)]
        have h1 : (20381853 : ℝ) ^ (2 * (65 * 29)) ≤ (10 : ℝ) ^ (2 * 212 * 65) := by
          rw [show 2 * (65 * 29) = 29 * (2 * 65) by ring, pow_mul]
          calc ((20381853 : ℝ) ^ 29) ^ (2 * 65) ≤ ((10 : ℝ) ^ 212) ^ (2 * 65) := pow_le_pow_left₀ (by positivity) hB20 _
            _ = (10 : ℝ) ^ (2 * 212 * 65) := by rw [← pow_mul]
        calc (20381853 : ℝ) ^ (2 * (65 * 29)) * (10 : ℝ) ^ (kC * (2 * (65 * 29)))
            ≤ (10 : ℝ) ^ (2 * 212 * 65) * (10 : ℝ) ^ (kC * (2 * (65 * 29))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (10 : ℝ) ^ (2 * (212 + 29 * kC) * 65) := by rw [← pow_add]; congr 1; ring
      have hlt := lt_of_le_of_lt hL10 (lt_of_lt_of_le (pow_lt_pow_left₀ hstep (by positivity) (by decide)) hR10)
      exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hnum) hlt
    rcases hcases with ⟨he, hCk⟩ | ⟨he, hCk⟩ | ⟨he, hCk⟩ | ⟨he, hCk⟩ | ⟨he, hCk⟩
    · exact hkill1 9 2 he (by decide) (by decide) hCk (by decide)
    · exact hkill1 12 12 he (by decide) (by decide) hCk (by decide)
    · exact hkill1 15 19 he (by decide) (by decide) hCk (by decide)
    · exact hkill1 18 21 he (by decide) (by decide) hCk (by decide)
    · exact hkill1 24 12 he (by decide) (by decide) hCk (by decide)
  · -- Part 2: `3 ∣ n` allowed, `P.s = 1`, ARBITRARY `g`, Oracle-repaired `K(1/24)`
    intro hs1 K hABC hcases
    have hkill2 : ∀ (ev kK : ℕ), e₀ = ev → 10 ≤ ev → ev ≤ 24 → K (1 / 24) ≤ (10 : ℝ) ^ kK →
        24 * kK * 65 ≤ (29 - ev) * (23 * ev - 126) * 31 → False := by
      intro ev kK hev he10 he24 hKk hnum
      have h3q_nat : 3 ^ (29 - ev) < q₀ := hev ▸ hpar_3 (by omega)
      have hq5 : 5 ≤ q₀ := lt_of_le_of_lt (le_trans (by decide : 5 ≤ 3 ^ 5)
        (Nat.pow_le_pow_right (by decide) (by omega))) h3q_nat |>.le
      obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hsum₀, hcop₀, hC₀_gt, hrad_lt⟩ :=
        three_dvd_s_one_arbitrary_g_triple_dw6 hodd hperf P hα1 hs1 hq₀ hp_dvd htierC (by omega) hq5
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / 24 : ℝ) (by norm_num)
      have habc := hABC_ineq A₀ B₀ C₀ hA₀ hB₀ hsum₀ hcop₀
      have hq_bd := abc_q0_pow_bound_dw6 (c₁ := 5) (c₂ := 6) (p := 1) (d := 24) (by omega)
        (by decide) (by decide) hK_pos hC₀_gt hrad_lt rfl (by dsimp only [e₀] at hev; omega)
        (by simpa only [Nat.cast_one, Nat.cast_ofNat] using habc)
      dsimp only [e₀] at hev
      rw [hev] at hq_bd
      have hstep : (3 : ℝ) ^ ((29 - ev) * (23 * ev - 126)) < (10 : ℝ) ^ (24 * kK) := by
        have h1 : (3 : ℝ) ^ ((29 - ev) * (23 * ev - 126)) < (q₀ : ℝ) ^ (23 * ev - 126) := by
          rw [pow_mul]; exact pow_lt_pow_left₀ (by exact_mod_cast h3q_nat) (by positivity) (by omega)
        have h2 : K (1 / 24) ^ 24 ≤ (10 : ℝ) ^ (24 * kK) := by
          calc K (1 / 24) ^ 24 ≤ ((10 : ℝ) ^ kK) ^ 24 := pow_le_pow_left₀ hK_pos.le hKk 24
            _ = (10 : ℝ) ^ (24 * kK) := by rw [← pow_mul]; congr 1; ring
        exact lt_of_lt_of_le (lt_trans h1 (by simpa only [show (24 - 1) * ev - (5 * 24 + 6 * 1) = 23 * ev - 126 by omega] using hq_bd)) h2
      have hL10 : (10 : ℝ) ^ ((29 - ev) * (23 * ev - 126) * 31) ≤
          ((3 : ℝ) ^ ((29 - ev) * (23 * ev - 126))) ^ 65 := by
        rw [Nat.mul_comm _ 31, pow_mul]
        calc ((10 : ℝ) ^ 31) ^ ((29 - ev) * (23 * ev - 126))
            ≤ ((3 : ℝ) ^ 65) ^ ((29 - ev) * (23 * ev - 126)) :=
              pow_le_pow_left₀ (by positivity) h3_65 _
          _ = ((3 : ℝ) ^ ((29 - ev) * (23 * ev - 126))) ^ 65 := by
              rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      have hlt : (10 : ℝ) ^ ((29 - ev) * (23 * ev - 126) * 31) < (10 : ℝ) ^ (24 * kK * 65) := by
        have h := pow_lt_pow_left₀ hstep (by positivity) (by decide : 65 ≠ 0)
        rw [← pow_mul (10 : ℝ)] at h
        exact lt_of_le_of_lt hL10 h
      exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hnum) hlt
    rcases hcases with ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩
    · exact hkill2 10 39 he (by decide) (by decide) hKk (by norm_num)
    · exact hkill2 12 50 he (by decide) (by decide) hKk (by norm_num)
    · exact hkill2 15 60 he (by decide) (by decide) hKk (by norm_num)
    · exact hkill2 18 62 he (by decide) (by decide) hKk (by norm_num)
    · exact hkill2 20 59 he (by decide) (by decide) hKk (by norm_num)
    · exact hkill2 24 42 he (by decide) (by decide) hKk (by norm_num)
  · -- Part 3: `15 ∤ n` (`¬ 3 ∣ n ∧ ¬ 5 ∣ n`), ALL `g`, ALL `P.s`
    intro h3 h5
    have hmf_ge7 : 7 ≤ P.m.minFac := by
      have hne3 : P.m.minFac ≠ 3 := fun h ↦ h3 (prime_dvd_n_of_dvd_m_dw6 P (h ▸ Nat.minFac_dvd P.m))
      have hne5 : P.m.minFac ≠ 5 := fun h ↦ h5 (prime_dvd_n_of_dvd_m_dw6 P (h ▸ Nat.minFac_dvd P.m))
      rcases hmf_odd with ⟨t, ht⟩; omega
    have hpar_7 : e₀ ≤ 28 → 7 ^ (29 - e₀) < q₀ := fun he28 ↦ by
      have hpar := (odd_perfect_parabolic_tier_C_lower_bound hodd hperf P hα1 hq₀ hp_dvd hL28 he28 hnot_tierC).1
      exact lt_of_le_of_lt (Nat.pow_le_pow_left hmf_ge7 (29 - e₀)) (by simpa only [show 28 + 1 = 29 by decide] using hpar)
    obtain ⟨hq₀_ge5, _, ha_cases, _, A', B', C', hA'_pos, hB'_pos, hsum', hcop', hC'_gt, hrad_sharp, _⟩ :=
      not_three_dvd_tier_C_sharp_triple_dw6 hodd hperf h3 P hα1 hq₀ hp_dvd htierC
    constructor
    · intro C hC hBaker hcases
      have habc := baker_effective_of_cert_dw6 (ε₀ := 1 / 4) (δ := 1 / 4) (B := 20381853)
        hC (by norm_num) (by norm_num) baker_prime_prod_quarter_quarter_cert.2 hBaker hA'_pos hB'_pos hsum' hcop'
      have habc' : (C' : ℝ) < (20381853 * C) * (radical (A' * B' * C') : ℝ) ^ (1 + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) := by
        have : (1 : ℝ) + (1 / 4 + 1 / 4) = 1 + ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
        rwa [this] at habc
      have hkill3a : ∀ (ev kC : ℕ), e₀ = ev → 17 ≤ ev → ev ≤ 28 → C ≤ (10 : ℝ) ^ kC →
          2 * (212 + 29 * kC) * 71 ≤ (29 - ev) * (ev - 16) * 60 * 29 → False := by
        intro ev kC hev he17 he28 hCk hnum
        have hq_bd := abc_q0_pow_bound_dw6 (c₁ := 5) (c₂ := 6) (p := 1) (d := 2) (by omega)
          (by rcases ha_cases with h | h <;> omega) (by decide) (by positivity) hC'_gt hrad_sharp rfl
          (by dsimp only [e₀] at hev; omega) habc'
        have h7q : (7 : ℝ) ^ (29 - ev) < (q₀ : ℝ) := by exact_mod_cast (hev ▸ hpar_7 (by omega))
        dsimp only [e₀] at hev
        rw [hev] at hq_bd
        have hstep : (7 : ℝ) ^ ((29 - ev) * (ev - 16)) < (20381853 * (10 : ℝ) ^ kC) ^ 2 := by
          have h1 : (7 : ℝ) ^ ((29 - ev) * (ev - 16)) < (q₀ : ℝ) ^ (ev - 16) := by
            rw [pow_mul]; exact pow_lt_pow_left₀ h7q (by positivity) (by omega)
          have h2 : (20381853 * C) ^ 2 ≤ (20381853 * (10 : ℝ) ^ kC) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hCk (by norm_num)) 2
          exact lt_of_lt_of_le (lt_trans h1 (by simpa only [show (2 - 1) * ev - (5 * 2 + 6 * 1) = ev - 16 by omega] using hq_bd)) h2
        have hL10 : (10 : ℝ) ^ ((29 - ev) * (ev - 16) * 60 * 29) ≤
            ((7 : ℝ) ^ ((29 - ev) * (ev - 16))) ^ (71 * 29) := by
          calc (10 : ℝ) ^ ((29 - ev) * (ev - 16) * 60 * 29)
              = ((10 : ℝ) ^ 60) ^ ((29 - ev) * (ev - 16) * 29) := by rw [← pow_mul]; congr 1; ring
            _ ≤ ((7 : ℝ) ^ 71) ^ ((29 - ev) * (ev - 16) * 29) := pow_le_pow_left₀ (by positivity) h7_71.le _
            _ = ((7 : ℝ) ^ ((29 - ev) * (ev - 16))) ^ (71 * 29) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        have hR10 : ((20381853 * (10 : ℝ) ^ kC) ^ 2) ^ (71 * 29) ≤
            (10 : ℝ) ^ (2 * (212 + 29 * kC) * 71) := by
          rw [← pow_mul, mul_pow, ← pow_mul (10 : ℝ)]
          have h1 : (20381853 : ℝ) ^ (2 * (71 * 29)) ≤ (10 : ℝ) ^ (2 * 212 * 71) := by
            rw [show 2 * (71 * 29) = 29 * (2 * 71) by ring, pow_mul]
            calc ((20381853 : ℝ) ^ 29) ^ (2 * 71) ≤ ((10 : ℝ) ^ 212) ^ (2 * 71) := pow_le_pow_left₀ (by positivity) hB20 _
              _ = (10 : ℝ) ^ (2 * 212 * 71) := by rw [← pow_mul]
          calc (20381853 : ℝ) ^ (2 * (71 * 29)) * (10 : ℝ) ^ (kC * (2 * (71 * 29)))
              ≤ (10 : ℝ) ^ (2 * 212 * 71) * (10 : ℝ) ^ (kC * (2 * (71 * 29))) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (10 : ℝ) ^ (2 * (212 + 29 * kC) * 71) := by rw [← pow_add]; congr 1; ring
        have hlt := lt_of_le_of_lt hL10 (lt_of_lt_of_le (pow_lt_pow_left₀ hstep (by positivity) (by decide)) hR10)
        exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hnum) hlt
      rcases hcases with ⟨he, hCk⟩ | ⟨he, hCk⟩ | ⟨he, hCk⟩ | ⟨he, hCk⟩
      · exact hkill3a 18 1 he (by decide) (by decide) hCk (by decide)
      · exact hkill3a 20 7 he (by decide) (by decide) hCk (by decide)
      · exact hkill3a 22 10 he (by decide) (by decide) hCk (by decide)
      · exact hkill3a 24 9 he (by decide) (by decide) hCk (by decide)
    · intro K hABC hcases
      obtain ⟨hK_pos, hABC_ineq⟩ := hABC (1 / 24 : ℝ) (by norm_num)
      have habc := hABC_ineq A' B' C' hA'_pos hB'_pos hsum' hcop'
      have hkill3b : ∀ (ev kK : ℕ), e₀ = ev → 7 ≤ ev → ev ≤ 24 → K (1 / 24) ≤ (10 : ℝ) ^ kK →
          24 * kK * 71 ≤ (29 - ev) * (23 * ev - 126) * 60 → False := by
        intro ev kK hev he7 he24 hKk hnum
        have hq_bd := abc_q0_pow_bound_dw6 (c₁ := 5) (c₂ := 6) (p := 1) (d := 24) (by omega)
          (by rcases ha_cases with h | h <;> omega) (by decide) hK_pos hC'_gt hrad_sharp rfl
          (by dsimp only [e₀] at hev; omega) (by simpa only [Nat.cast_one, Nat.cast_ofNat] using habc)
        have h7q : (7 : ℝ) ^ (29 - ev) < (q₀ : ℝ) := by exact_mod_cast (hev ▸ hpar_7 (by omega))
        dsimp only [e₀] at hev
        rw [hev] at hq_bd
        have hstep : (7 : ℝ) ^ ((29 - ev) * (23 * ev - 126)) < (10 : ℝ) ^ (24 * kK) := by
          have h1 : (7 : ℝ) ^ ((29 - ev) * (23 * ev - 126)) < (q₀ : ℝ) ^ (23 * ev - 126) := by
            rw [pow_mul]; exact pow_lt_pow_left₀ h7q (by positivity) (by omega)
          have h2 : K (1 / 24) ^ 24 ≤ (10 : ℝ) ^ (24 * kK) := by
            calc K (1 / 24) ^ 24 ≤ ((10 : ℝ) ^ kK) ^ 24 := pow_le_pow_left₀ hK_pos.le hKk 24
              _ = (10 : ℝ) ^ (24 * kK) := by rw [← pow_mul]; congr 1; ring
          exact lt_of_lt_of_le (lt_trans h1 (by simpa only [show (24 - 1) * ev - (5 * 24 + 6 * 1) = 23 * ev - 126 by omega] using hq_bd)) h2
        have hL10 : (10 : ℝ) ^ ((29 - ev) * (23 * ev - 126) * 60) <
            ((7 : ℝ) ^ ((29 - ev) * (23 * ev - 126))) ^ 71 := by
          rw [Nat.mul_comm _ 60, pow_mul]
          calc ((10 : ℝ) ^ 60) ^ ((29 - ev) * (23 * ev - 126))
              < ((7 : ℝ) ^ 71) ^ ((29 - ev) * (23 * ev - 126)) :=
                pow_lt_pow_left₀ h7_71 (by positivity) (Nat.mul_ne_zero (by omega) (by omega))
            _ = ((7 : ℝ) ^ ((29 - ev) * (23 * ev - 126))) ^ 71 := by
                rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        have hlt : (10 : ℝ) ^ ((29 - ev) * (23 * ev - 126) * 60) < (10 : ℝ) ^ (24 * kK * 71) := by
          have h := pow_lt_pow_left₀ hstep (by positivity) (by decide : 71 ≠ 0)
          rw [← pow_mul (10 : ℝ)] at h
          exact lt_trans hL10 h
        exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) hnum) hlt
      rcases hcases with ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩ | ⟨he, hKk⟩
      · exact hkill3b 7 27 he (by decide) (by decide) hKk (by norm_num)
      · exact hkill3b 10 69 he (by decide) (by decide) hKk (by norm_num)
      · exact hkill3b 14 103 he (by decide) (by decide) hKk (by norm_num)
      · exact hkill3b 18 111 he (by decide) (by decide) hKk (by norm_num)
      · exact hkill3b 24 75 he (by decide) (by decide) hKk (by norm_num)

/-- **Block 5 (Theorem 5.3 — `ERH × Baker (C = 6 / 5)` Floor Collapse)**:
At Baker's conjectured constant `C ≤ 6 / 5`, `⌊2 * C⌋₊ + 1 ≤ 3 ≤ n.minFac` holds AUTOMATICALLY
for EVERY odd perfect number `n`, completely eliminating the `Baker` minimum-prime floor inside
`erh_baker_spread_degree_and_super_norton_tier_C_impossible`! -/
theorem erh_baker_six_fifths_floor_collapse_impossible
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c C A D β : ℝ} (hc : 0 < c) (hC : 0 < C) (hC65 : C ≤ 6 / 5)
    (hA : 0 < A) (hD : 0 < D) (hβ : β < 2)
    (M : ℕ) (hM : 1 ≤ M) (hθ : ExplicitGRHThetaAPStmt c)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c' : ℕ, 0 < a → 0 < b → a + b = c' → Nat.Coprime a b →
      (c' : ℝ) < C * ε ^ (-(omega (a * b * c') : ℤ)) * (radical (a * b * c') : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hmin : P_grh c (⌈D * (M : ℝ)⌉₊ + 2) β A ≤ n.minFac)
    (hω : (omega n : ℝ) ≤ (n.minFac : ℝ) ^ A)
    (hP1 : (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D)
    (hdeg : ((n.primeFactors.filter fun q ↦
      M < omega (σ 1 (q ^ (n.factorization q)))).card : ℝ) ≤ (n.minFac : ℝ) ^ β) :
    False := by
  have hfl : ⌊2 * C⌋₊ + 1 ≤ 3 := by
    have h2C_lt : 2 * C < ((3 : ℕ) : ℝ) := by push_cast; linarith
    have hfl_lt : ⌊2 * C⌋₊ < 3 := (Nat.floor_lt (by positivity)).mpr h2C_lt
    omega
  have hmin3 : 3 ≤ n.minFac := by
    have hn_gt1 : 1 < n := by
      have hne1 : n ≠ 1 := by
        intro h1; subst h1
        have hsum := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide)).mp hperf
        revert hsum; decide
      have := hperf.2; omega
    have hpr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hodd_mf : Odd n.minFac := odd_of_dvd_odd_dw6 hodd (Nat.minFac_dvd n)
    have := hpr.two_le; rcases hodd_mf with ⟨t, ht⟩; omega
  exact erh_baker_spread_degree_and_super_norton_tier_C_impossible.1 hBridge hc hC hA hD hβ M hM
    hθ hBaker hodd hperf (max_le (le_trans hfl hmin3) hmin) hω hP1 hdeg

/-! ### Block 6 — Non-Vacuous `D₀ ⊔ V₀` Iannucci-Rescue Theorem & Descartes Anti-Spoof Filter -/

private theorem odd_prime_lt_41_mem_dw6 {s : ℕ} (hs_pr : s.Prime) (hs_odd : Odd s) (hlt : s < 41) :
    s ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by
  have h1 : isPrimeLe168_dw6 s = true := (prime_iff_isPrimeLe168_dw6 (by omega)).mp hs_pr
  have h2 : s % 2 = 1 := Nat.odd_iff.mp hs_odd
  have hfin : ∀ x < 41, isPrimeLe168_dw6 x = true → x % 2 = 1 →
      x ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) := by decide
  exact hfin s hlt h1 h2

private theorem prod_eleven_odd_primes_avoid_105_dw6 {S : Finset ℕ}
    (hcard : 11 ≤ S.card) (hpr : ∀ s ∈ S, s.Prime ∧ Odd s)
    (h105 : ¬ (3 ∈ S ∧ 5 ∈ S ∧ 7 ∈ S)) :
    21732161680515 ≤ ∏ s ∈ S, s := by
  have hcases : 7 ∉ S ∨ 5 ∉ S ∨ 3 ∉ S := by tauto
  rcases hcases with h7 | h5 | h3
  · let T : Finset ℕ := {3, 5, 11, 13, 17, 19, 23, 29, 31, 37, 41}
    have hprodT : ∏ t ∈ T, t = 21732161680515 := by decide
    have hTcard : T.card = 11 := by decide
    rw [← hprodT]
    refine prod_ge_of_sdiff_ge_pos_dw6 (M := 41) (by decide) (by omega) ?_ ?_
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      have hmem := odd_prime_lt_41_mem_dw6 (hpr s hs).1 (hpr s hs).2 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact h7 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
  · let T : Finset ℕ := {3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}
    have hprodT : 21732161680515 ≤ ∏ t ∈ T, t := by decide
    have hTcard : T.card = 11 := by decide
    refine le_trans hprodT (prod_ge_of_sdiff_ge_pos_dw6 (M := 41) (by decide) (by omega) ?_ ?_)
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      have hmem := odd_prime_lt_41_mem_dw6 (hpr s hs).1 (hpr s hs).2 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnotT (by decide)
      · exact h5 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
  · let T : Finset ℕ := {5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}
    have hprodT : 21732161680515 ≤ ∏ t ∈ T, t := by decide
    have hTcard : T.card = 11 := by decide
    refine le_trans hprodT (prod_ge_of_sdiff_ge_pos_dw6 (M := 41) (by decide) (by omega) ?_ ?_)
    · intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht; omega
    · intro s hs hnotT
      by_contra hlt
      have hmem := odd_prime_lt_41_mem_dw6 (hpr s hs).1 (hpr s hs).2 (by omega)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3 hs
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)
      · exact hnotT (by decide)

private theorem alpha_one_global_n_lt_four_q0_sq_m0_pow8_dw6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let m₀ := nonGeneratorPart P q₀
    q₀ ∈ P.index.primeFactors ∧ n < 4 * q₀ ^ 2 * m₀ ^ 8 := by
  intro m₀
  have hm_pos : 0 < P.m := m_pos_dw6 P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hh_pos : 0 < P.s * P.v ^ 2 := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw6 hodd (prime_dvd_n_of_dvd_m_dw6 P (Nat.dvd_of_mem_primeFactors hq₀))
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  set e₀ : ℕ := P.m.factorization q₀
  have he₀_pos : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _⟩ :=
    alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hq₀_dvd_d : q₀ ∣ P.index :=
    (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.1
  have hq₀_mem_d : q₀ ∈ P.index.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq₀_pr, hq₀_dvd_d, hd_pos.ne'⟩
  set g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hσq_pos : 0 < σ 1 (q₀ ^ (2 * e₀)) := by
    rw [sigma_one_prime_pow hq₀_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hg_pos : 0 < g := by
    rcases Nat.eq_zero_or_pos g with h0 | hp
    · rw [h0, mul_zero] at hpg; omega
    · exact hp
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
    have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime] at h
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h; linarith
  have hm2_q2e : P.m ^ 2 = q₀ ^ (2 * e₀) * m₀ ^ 2 := by
    rw [← hm₀_mul, mul_pow, ← pow_mul, mul_comm e₀ 2]; ring
  have hd_eq_gσ : P.index = g * σ 1 (m₀ ^ 2) := by
    have hσm2 : P.p * P.index = σ 1 (P.m ^ 2) := by
      have h := P.hsigma_m; rw [hα1, pow_one] at h; dsimp only [OddPerfectParams.index, OddPerfectParams.m]; linarith
    have hcop_sq : Nat.Coprime (q₀ ^ (2 * e₀)) (m₀ ^ 2) := hcop_q₀_m₀.pow (2 * e₀) 2
    have hmul : P.p * P.index = P.p * (g * σ 1 (m₀ ^ 2)) := by
      calc P.p * P.index = σ 1 (q₀ ^ (2 * e₀) * m₀ ^ 2) := by rw [hσm2, hm2_q2e]
        _ = σ 1 (q₀ ^ (2 * e₀)) * σ 1 (m₀ ^ 2) := isMultiplicative_sigma.map_mul_of_coprime hcop_sq
        _ = (P.p * g) * σ 1 (m₀ ^ 2) := by rw [hpg]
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
  have hq_ndvd_X : ¬ (q₀ ∣ X) := fun hdvd ↦ by
    have hpow : q₀ ^ (a + 1) ∣ P.s * P.v ^ 2 := by rw [← hX_mul, pow_succ]; exact mul_dvd_mul_left (q₀ ^ a) hdvd
    have hle := (hq₀_pr.pow_dvd_iff_le_factorization hh_pos.ne').mp hpow; omega
  have hq_ndvd_g : ¬ (q₀ ∣ g) := fun hdvd ↦
    hq₀_pr.not_dvd_one ((coprime_prime_sigma_one_prime_pow hq₀_pr (2 * e₀)).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl (hpg ▸ dvd_mul_of_dvd_right hdvd P.p))
  have hgX_le_m₀2 : g * X ≤ m₀ ^ 2 := by
    have hcop_gX : Nat.Coprime (g * X) (q₀ ^ (2 * e₀)) :=
      ((hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_g).mul_right
        (hq₀_pr.coprime_iff_not_dvd.mpr hq_ndvd_X)).symm.pow_right (2 * e₀)
    have hdvd : g * X ∣ q₀ ^ (2 * e₀) * m₀ ^ 2 := by
      rw [← hm2_q2e, hm2_dh, hd_eq_gσ, ← hX_mul]; exact ⟨σ 1 (m₀ ^ 2) * q₀ ^ a, by ring⟩
    exact Nat.le_of_dvd (pow_pos hm₀_pos 2) (hcop_gX.dvd_of_dvd_mul_left hdvd)
  have hq2e_lt_gp : q₀ ^ (2 * e₀) < g * P.p := by
    rw [mul_comm g P.p, hpg, sigma_one_prime_pow hq₀_pr, Finset.sum_range_succ]
    have hpos : 0 < ∑ i ∈ Finset.range (2 * e₀), q₀ ^ i :=
      Finset.sum_pos (fun i _ ↦ pow_pos hq₀_pr.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have ha_lt_2e : a < 2 * e₀ := by
    by_contra hge
    have h2q2e : 2 * q₀ ^ (2 * e₀) ≤ P.p + 1 := by
      calc 2 * q₀ ^ (2 * e₀) ≤ 2 * (q₀ ^ a * X) :=
            Nat.mul_le_mul_left 2 (le_trans (Nat.pow_le_pow_right hq₀_pr.pos (by omega)) (Nat.le_mul_of_pos_right _ hX_pos))
        _ = P.p + 1 := by rw [hX_mul, ← hp1]
    have hpred := pred_mul_sigma_one_prime_pow_lt hq₀_pr (2 * e₀)
    have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) := Nat.le_of_dvd hσq_pos ⟨g, hpg.symm⟩
    have h2p_lt : 2 * (q₀ - 1) * P.p < 2 * q₀ * q₀ ^ (2 * e₀) := by
      calc 2 * (q₀ - 1) * P.p ≤ 2 * ((q₀ - 1) * σ 1 (q₀ ^ (2 * e₀))) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hp_le_σ)
        _ < 2 * (q₀ * q₀ ^ (2 * e₀)) := Nat.mul_lt_mul_of_pos_left hpred (by decide)
        _ = 2 * q₀ * q₀ ^ (2 * e₀) := by ring
    have hmul_lb : 2 * (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) ≤ 2 * (q₀ - 1) * (P.p + 1) :=
      Nat.mul_le_mul_left _ h2q2e
    have hq_le : q₀ ≤ q₀ ^ (2 * e₀) := by
      calc q₀ = q₀ ^ 1 := (pow_one q₀).symm
        _ ≤ q₀ ^ (2 * e₀) := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
    have h1 : (2 * q₀ + 2) * q₀ ^ (2 * e₀) ≤ 4 * (q₀ - 1) * q₀ ^ (2 * e₀) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : 2 * (q₀ - 1) * (P.p + 1) = 2 * (q₀ - 1) * P.p + 2 * (q₀ - 1) := by ring
    have h3 : 2 * (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) = 4 * (q₀ - 1) * q₀ ^ (2 * e₀) := by ring
    have h4 : (2 * q₀ + 2) * q₀ ^ (2 * e₀) = 2 * q₀ * q₀ ^ (2 * e₀) + 2 * q₀ ^ (2 * e₀) := by ring
    omega
  have hqa_lt_q0g : q₀ ^ a < q₀ * g := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
    · rw [ha0, pow_zero]; nlinarith
    · have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
        rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
      have hqg_ge2 : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg_pos
      have hsum : q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1) = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by
        have hsub : 1 + ((q₀ - 1) * g - 1) = (q₀ - 1) * g := by omega
        calc q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1)
            = (1 + (q₀ - 1) * (P.p * g)) + ((q₀ - 1) * g - 1) := by rw [← hgeom]
          _ = (q₀ - 1) * g * P.p + (1 + ((q₀ - 1) * g - 1)) := by ring
          _ = (q₀ - 1) * g * P.p + (q₀ - 1) * g := by rw [hsub]
          _ = (q₀ - 1) * g * (P.p + 1) := by ring
          _ = (q₀ - 1) * g * (2 * (P.s * P.v ^ 2)) := by rw [hp1]
          _ = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by ring
      have hqa_dvd_B : q₀ ^ a ∣ (q₀ - 1) * g - 1 :=
        (Nat.dvd_add_right (pow_dvd_pow q₀ (by omega))).mp (hsum ▸ dvd_mul_of_dvd_right hqa_dvd_h _)
      have hqa_le_B : q₀ ^ a ≤ (q₀ - 1) * g - 1 := Nat.le_of_dvd (by omega) hqa_dvd_B
      have hle : (q₀ - 1) * g ≤ q₀ * g := Nat.mul_le_mul_right g (Nat.sub_le q₀ 1)
      omega
  have hp_lt : P.p < 2 * q₀ * m₀ ^ 2 := by
    have hp_lt_2h : P.p < 2 * (q₀ ^ a * X) := by rw [hX_mul]; omega
    calc P.p < 2 * (q₀ ^ a * X) := hp_lt_2h
      _ < 2 * ((q₀ * g) * X) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hqa_lt_q0g hX_pos) (by decide)
      _ = 2 * q₀ * (g * X) := by ring
      _ ≤ 2 * q₀ * m₀ ^ 2 := Nat.mul_le_mul_left _ hgX_le_m₀2
  have hq2e_lt : q₀ ^ (2 * e₀) < 2 * q₀ * m₀ ^ 4 := by
    have hg_le : g ≤ m₀ ^ 2 := le_trans (Nat.le_mul_of_pos_right g hX_pos) hgX_le_m₀2
    calc q₀ ^ (2 * e₀) < g * P.p := hq2e_lt_gp
      _ < g * (2 * q₀ * m₀ ^ 2) := Nat.mul_lt_mul_of_pos_left hp_lt hg_pos
      _ = 2 * q₀ * (g * m₀ ^ 2) := by ring
      _ ≤ 2 * q₀ * (m₀ ^ 2 * m₀ ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hg_le)
      _ = 2 * q₀ * m₀ ^ 4 := by ring
  refine ⟨hq₀_mem_d, ?_⟩
  calc n = P.p * (q₀ ^ (2 * e₀) * m₀ ^ 2) := by conv_lhs => rw [P.hn_eq]; rw [hα1, pow_one, hm2_q2e]
    _ < (2 * q₀ * m₀ ^ 2) * ((2 * q₀ * m₀ ^ 4) * m₀ ^ 2) :=
        Nat.mul_lt_mul_of_lt_of_lt hp_lt (Nat.mul_lt_mul_of_pos_right hq2e_lt (pow_pos hm₀_pos 2))
    _ = 4 * q₀ ^ 2 * m₀ ^ 8 := by ring

private theorem per_prime_D0_general_dw6
    {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n q₀ q t p_num q_den : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq_D : q ∈ P.index.primeFactors.erase q₀)
    (ht : 2 ≤ t) (hp_num : 1 ≤ p_num) (hq_den : 1 ≤ q_den)
    (hcert : bakerPrimeProdFactor (1 / (t : ℝ)) ((p_num : ℝ) / (q_den : ℝ)) ≤ B)
    (hE_pos : p_num * t < (2 * t - 1) * q_den) :
    ((q : ℝ) ^ P.m.factorization q) ^ ((2 * t - 1) * q_den - p_num * t) <
      (C * B * (t : ℝ) ^ omega P.index) ^ (t * q_den) * (radical P.index : ℝ) ^ ((t + 1) * q_den) := by
  have hm_pos : 0 < P.m := m_pos_dw6 P
  have hd_pos : 0 < P.index := Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)
  have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq_D).1
  have hq_d : q ∈ P.index.primeFactors := Finset.mem_of_mem_erase hq_D
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_d
  have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
    dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
  have hq_m : q ∈ P.m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_pr, hq_pr.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hq_d) hd_dvd_m2), hm_pos.ne'⟩
  set e_q : ℕ := P.m.factorization q
  have heq_pos : 1 ≤ e_q :=
    (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_m)
  obtain ⟨q₁, hq₁, hp_dvd₁, huniq⟩ := alpha_one_unique_euler_generator n hodd hperf P hα1
  have hq₀_eq : q₀ = q₁ := huniq.1 q₀ hq₀ hp_dvd
  subst hq₀_eq
  have hσq_dvd_d : σ 1 (q ^ (2 * e_q)) ∣ P.index := huniq.2.2.2.1 q hq_m hq_ne
  have hσq_pos : 0 < σ 1 (q ^ (2 * e_q)) := by
    rw [sigma_one_prime_pow hq_pr]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set b_q : ℕ := (q - 1) * σ 1 (q ^ (2 * e_q))
  set c_q : ℕ := q ^ (2 * e_q + 1)
  have hb_pos : 0 < b_q := Nat.mul_pos (by have := hq_pr.two_le; omega) hσq_pos
  have hsum_q : 1 + b_q = c_q := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e_q)
  set M_q : ℕ := 1 * b_q * c_q
  have hq_ndvd_σ : ¬ (q ∣ σ 1 (q ^ (2 * e_q))) := fun hd ↦
    hq_pr.not_dvd_one ((coprime_prime_sigma_one_prime_pow hq_pr (2 * e_q)).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hωM : omega M_q ≤ omega P.index + omega (q - 1) := by
    have hsub : M_q.primeFactors ⊆ P.index.primeFactors ∪ (q - 1).primeFactors := by
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ b_q * c_q := by simpa only [M_q, one_mul] using Nat.dvd_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hrp, hrq1, by have := hq_pr.two_le; omega⟩)
        · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩)
      · rw [(Nat.prime_dvd_prime_iff_eq hrp hq_pr).mp (hrp.dvd_of_dvd_pow hrc)]
        exact Finset.mem_union_left _ hq_d
    unfold omega
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hradM : radical M_q ≤ q * radical P.index := by
    have hrad_d_pos : 0 < radical P.index := (radical_dvd_self hd_pos.ne').2
    set R' : ℕ := radical P.index / q
    have hqR' : q * R' = radical P.index := Nat.mul_div_cancel' (Finset.dvd_prod_of_mem id hq_d)
    have hR'_pos : 0 < R' := by
      rcases Nat.eq_zero_or_pos R' with h0 | hp
      · rw [h0, mul_zero] at hqR'; omega
      · exact hp
    have hle1 : radical M_q ≤ q * (q - 1) * R' := by
      refine radical_le_of_primeFactors_dvd (Nat.mul_pos (Nat.mul_pos hq_pr.pos (by have := hq_pr.two_le; omega)) hR'_pos) fun r hr ↦ ?_
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd : r ∣ b_q * c_q := by simpa only [M_q, one_mul] using Nat.dvd_of_mem_primeFactors hr
      rcases hrp.dvd_mul.mp hrd with hrb | hrc
      · rcases hrp.dvd_mul.mp hrb with hrq1 | hrσ
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrq1 q) R'
        · have hr_ne_q : r ≠ q := fun heq ↦ hq_ndvd_σ (heq ▸ hrσ)
          have hr_dvd_rad : r ∣ q * R' := by
            rw [hqR']; exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrσ hσq_dvd_d, hd_pos.ne'⟩)
          exact dvd_mul_of_dvd_right (((Nat.coprime_primes hrp hq_pr).mpr hr_ne_q).dvd_of_dvd_mul_left hr_dvd_rad) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hrp.dvd_of_dvd_pow hrc) (q - 1)) R'
    calc radical M_q ≤ q * (q - 1) * R' := hle1
      _ = (q - 1) * (q * R') := by ring
      _ = (q - 1) * radical P.index := by rw [hqR']
      _ ≤ q * radical P.index := Nat.mul_le_mul_right _ (Nat.sub_le q 1)
  have ht_pos : 0 < t := by omega
  have ht_rpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hq_rpos : (0 : ℝ) < (q_den : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_rpos : (0 : ℝ) < (p_num : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm1_pos : 0 < q - 1 := by have := hq_pr.two_le; omega
  have habc := hBaker (1 / (t : ℝ)) (one_div_pos.mpr ht_rpos) 1 b_q c_q Nat.zero_lt_one hb_pos hsum_q (Nat.coprime_one_left _)
  have hinv_t : (1 / (t : ℝ)) ^ (-(omega M_q : ℤ)) ≤ (t : ℝ) ^ omega P.index * (t : ℝ) ^ omega (q - 1) := by
    rw [inv_nat_zpow_neg_dw6 ht_pos, ← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ t)) hωM
  have habs : (t : ℝ) ^ omega (q - 1) ≤ B * (q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by
    have h1 := baker_prime_prod_absorption (ε₀ := 1 / (t : ℝ)) (δ := (p_num : ℝ) / (q_den : ℝ))
      (one_div_pos.mpr ht_rpos) (div_pos hp_rpos hq_rpos) hqm1_pos.ne'
    rw [inv_nat_zpow_neg_dw6 ht_pos] at h1
    have hrad_le : (radical (q - 1) : ℝ) ≤ (q : ℝ) := by
      have hnat : radical (q - 1) ≤ q :=
        le_trans (Nat.le_of_dvd hqm1_pos (radical_dvd_self hqm1_pos.ne').1) (by omega)
      exact_mod_cast hnat
    exact le_trans h1 (mul_le_mul hcert (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (by positivity))
      (by positivity) hB.le)
  set Kval : ℝ := C * B * (t : ℝ) ^ omega P.index
  have h1 : (q : ℝ) ^ (2 * e_q + 1) <
      Kval * (q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) * ((q : ℝ) * (radical P.index : ℝ)) ^ (1 + 1 / (t : ℝ)) := by
    have hle1 : C * (1 / (t : ℝ)) ^ (-(omega M_q : ℤ)) ≤ Kval * (q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by
      calc C * (1 / (t : ℝ)) ^ (-(omega M_q : ℤ))
          ≤ C * ((t : ℝ) ^ omega P.index * (t : ℝ) ^ omega (q - 1)) := mul_le_mul_of_nonneg_left hinv_t hC.le
        _ ≤ C * ((t : ℝ) ^ omega P.index * (B * (q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left habs (by positivity)) hC.le
        _ = Kval * (q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ)) := by dsimp only [Kval]; ring
    have hle2 : (radical M_q : ℝ) ^ (1 + 1 / (t : ℝ)) ≤ ((q : ℝ) * (radical P.index : ℝ)) ^ (1 + 1 / (t : ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hradM) (by positivity)
    rw [show (q : ℝ) ^ (2 * e_q + 1) = (c_q : ℝ) by dsimp only [c_q]; rw [Nat.cast_pow]]
    exact lt_of_lt_of_le habc (mul_le_mul hle1 hle2 (by positivity) (by positivity))
  have hpow := pow_lt_pow_left₀ h1 (by positivity) (show t * q_den ≠ 0 by positivity)
  have hq_pq : ((q : ℝ) ^ ((p_num : ℝ) / (q_den : ℝ))) ^ (t * q_den) = (q : ℝ) ^ (p_num * t) := by
    rw [← Real.rpow_natCast ((q : ℝ) ^ _) (t * q_den), ← Real.rpow_mul (Nat.cast_nonneg q)]
    have hexp : ((p_num : ℝ) / (q_den : ℝ)) * ((t * q_den : ℕ) : ℝ) = ((p_num * t : ℕ) : ℝ) := by
      push_cast; field_simp [hq_rpos.ne']
    rw [hexp, Real.rpow_natCast]
  have hqR_pow : (((q : ℝ) * (radical P.index : ℝ)) ^ (1 + 1 / (t : ℝ))) ^ (t * q_den) =
      (q : ℝ) ^ ((t + 1) * q_den) * (radical P.index : ℝ) ^ ((t + 1) * q_den) := by
    rw [pow_mul, pow_rpow_cancel_nat_dw6 (by positivity) ht_pos, ← pow_mul, mul_pow]
  rw [← pow_mul, mul_pow, mul_pow, hq_pq, hqR_pow] at hpow
  have hsplit : (q : ℝ) ^ ((2 * e_q + 1) * (t * q_den)) =
      (q : ℝ) ^ (2 * t * q_den * e_q - (q_den + p_num * t)) * (q : ℝ) ^ (p_num * t + (t + 1) * q_den) := by
    rw [← pow_add]; congr 1
    have hle : q_den + p_num * t ≤ 2 * t * q_den * e_q := by
      have h2t : (2 * t - 1) * q_den + q_den = 2 * t * q_den := by zify [(by omega : 1 ≤ 2 * t)]; ring
      have h2 : q_den + p_num * t < 2 * t * q_den := by omega
      calc q_den + p_num * t ≤ 2 * t * q_den := h2.le
        _ = 2 * t * q_den * 1 := (mul_one _).symm
        _ ≤ 2 * t * q_den * e_q := Nat.mul_le_mul_left _ heq_pos
    have hsum : (2 * e_q + 1) * (t * q_den) + (q_den + p_num * t) =
        2 * t * q_den * e_q + (p_num * t + (t + 1) * q_den) := by ring
    omega
  have hreord : Kval ^ (t * q_den) * (q : ℝ) ^ (p_num * t) *
        ((q : ℝ) ^ ((t + 1) * q_den) * (radical P.index : ℝ) ^ ((t + 1) * q_den)) =
      (Kval ^ (t * q_den) * (radical P.index : ℝ) ^ ((t + 1) * q_den)) *
        (q : ℝ) ^ (p_num * t + (t + 1) * q_den) := by rw [pow_add]; ring
  rw [hsplit, hreord] at hpow
  have hcancel := lt_of_mul_lt_mul_right hpow (by positivity)
  have hmono : ((q : ℝ) ^ e_q) ^ ((2 * t - 1) * q_den - p_num * t) ≤
      (q : ℝ) ^ (2 * t * q_den * e_q - (q_den + p_num * t)) := by
    rw [← pow_mul]
    refine pow_le_pow_right₀ (Nat.one_le_cast.mpr hq_pr.one_le) ?_
    have h1 : (q_den + p_num * t) * 1 ≤ (q_den + p_num * t) * e_q := Nat.mul_le_mul_left _ heq_pos
    have h2 : ((2 * t - 1) * q_den - p_num * t) + (q_den + p_num * t) = 2 * t * q_den := by
      have : (2 * t - 1) * q_den + q_den = 2 * t * q_den := by zify [(by omega : 1 ≤ 2 * t)]; ring
      omega
    have h3 : e_q * ((2 * t - 1) * q_den - p_num * t) + (q_den + p_num * t) * e_q = 2 * t * q_den * e_q := by
      calc e_q * ((2 * t - 1) * q_den - p_num * t) + (q_den + p_num * t) * e_q
          = (((2 * t - 1) * q_den - p_num * t) + (q_den + p_num * t)) * e_q := by ring
        _ = 2 * t * q_den * e_q := by rw [h2]
    omega
  exact lt_of_le_of_lt hmono hcancel

/-- **Block 6 (Theorem 6.1 — Non-Vacuous `D₀ ⊔ V₀` Iannucci-Rescue & ZERO-`ω` `q^(2 e_q) > 10^62` Exclusion)**:
Under `BakerExplicitABC` at `C ≤ 6 / 5`:
1. **(Iannucci-Rescued Non-Vacuous `V₀ = ∅`, ALL `a ≥ 0`)**:
   Using `n < 4 * q₀ ^ 2 * m₀ ^ 8`, `q₀ * 21732161680515 ≤ radical P.index` (`105 ∤ n`),
   and `BPF(1/4, 1/3) ≤ 1404` under `OchemRaoUpdatedLowerBoundStmt`, kills
   `omega P.index = 12 ∧ radical P.index ≤ 61 * 10 ^ 18 ∧ P.m.primeFactors ⊆ P.index.primeFactors`
   (strictly `114×` above Iannucci's minimum `5.36 · 10 ^ 17`, rescuing Wave 1 Case 3!);
2. **(ZERO-`ω(n)`-Bound Exclusion of `q ^ (2 * e_q) > 10 ^ 62` in `D₀`, ZERO `10 ^ 2200`!)**:
   For ANY `q ∈ P.index.primeFactors.erase q₀` with `10 ^ 62 < q ^ (2 * P.m.factorization q)`,
   kills ALL THREE regimes `(omega P.index = 2 ∧ radical P.index ≤ 10 ^ 28)`,
   `(omega P.index = 4 ∧ radical P.index ≤ 10 ^ 26)`, and
   `(omega P.index = 8 ∧ radical P.index ≤ 10 ^ 23)` via `BPF(1/6, 1/2) ≤ 811`! -/
theorem direct_baker_D0_V0_iannucci_rescued_impossible
    {C : ℝ} (hC : 0 < C) (hC65 : C ≤ 6 / 5)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    (OchemRaoUpdatedLowerBoundStmt →
      omega P.index = 12 → radical P.index ≤ 61 * 10 ^ 18 →
      P.m.primeFactors ⊆ P.index.primeFactors → False) ∧
    (∀ q ∈ P.index.primeFactors.erase q₀, 10 ^ 62 < q ^ (2 * P.m.factorization q) →
      ((omega P.index = 2 ∧ radical P.index ≤ 10 ^ 28) ∨
       (omega P.index = 4 ∧ radical P.index ≤ 10 ^ 26) ∨
       (omega P.index = 8 ∧ radical P.index ≤ 10 ^ 23)) → False) := by
  have h65_25 : ((6 / 5 : ℝ)) ^ 25 ≤ (10 : ℝ) ^ 2 := by norm_num
  constructor
  · -- Part 1: Non-vacuous Iannucci-rescued `V₀ = ∅`, `k_d = 12`, `R₀ ≤ 61 * 10 ^ 18`, ALL `a ≥ 0`
    intro hORu hkd hR0 hsub_m
    obtain ⟨hq₀_mem_d, hn_lt_4q0m0⟩ :=
      alpha_one_global_n_lt_four_q0_sq_m0_pow8_dw6 hodd hperf P hα1 hq₀ hp_dvd
    set D₀ : Finset ℕ := P.index.primeFactors.erase q₀
    have hD₀_card : D₀.card = 11 := by
      have h1 : D₀.card = P.index.primeFactors.card - 1 := Finset.card_erase_of_mem hq₀_mem_d
      unfold omega at hkd; omega
    have hD₀_ne : D₀.Nonempty := Finset.card_pos.mp (by omega)
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]; exact ⟨P.s * P.v ^ 2, by ring⟩
    have hD₀_dvd_n : ∀ r ∈ D₀, r ∣ n := fun r hr ↦ by
      have hr_d := Finset.mem_of_mem_erase hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr_d
      exact prime_dvd_n_of_dvd_m_dw6 P (hr_pr.dvd_of_dvd_pow (dvd_trans (Nat.dvd_of_mem_primeFactors hr_d) hd_dvd_m2))
    have hD₀_pr : ∀ r ∈ D₀, r.Prime ∧ Odd r := fun r hr ↦
      ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr), odd_of_dvd_odd_dw6 hodd (hD₀_dvd_n r hr)⟩
    have hD₀_105 : ¬ (3 ∈ D₀ ∧ 5 ∈ D₀ ∧ 7 ∈ D₀) := by
      rintro ⟨h3, h5, h7⟩
      have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd (hD₀_dvd_n 3 h3) (hD₀_dvd_n 5 h5)
      exact sylvester_not_dvd_105 n hodd hperf ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 (hD₀_dvd_n 7 h7))
    have hdiv_lb : 21732161680515 ≤ ∏ r ∈ D₀, r :=
      prod_eleven_odd_primes_avoid_105_dw6 (by omega) hD₀_pr hD₀_105
    have hq0_mul_div : 21732161680515 * q₀ ≤ 61 * 10 ^ 18 := by
      have hrad_split : radical P.index = q₀ * ∏ r ∈ D₀, r := by
        unfold radical; exact (Finset.mul_prod_erase P.index.primeFactors id hq₀_mem_d).symm
      calc 21732161680515 * q₀ ≤ (∏ r ∈ D₀, r) * q₀ := Nat.mul_le_mul_right q₀ hdiv_lb
        _ = radical P.index := by rw [hrad_split, mul_comm]
        _ ≤ 61 * 10 ^ 18 := hR0
    -- Identify `m₀ = ∏ r ∈ D₀, r ^ (P.m.factorization r)` (since `V₀ = ∅` ⇒ `m₀.primeFactors = D₀`):
    set m₀ : ℕ := nonGeneratorPart P q₀
    obtain ⟨hm₀_pos, hm₀_mul, hcop_q₀_m₀, _⟩ :=
      alpha_one_non_generator_part_spec n hodd hperf P hα1 q₀ hq₀ hp_dvd
    have hm₀_eq_prod : m₀ = ∏ r ∈ D₀, r ^ P.m.factorization r := by
      have hm_pos : 0 < P.m := m_pos_dw6 P
      have hpf_eq : m₀.primeFactors = D₀ := by
        ext r; simp only [D₀, Finset.mem_erase, Nat.mem_primeFactors]
        constructor
        · rintro ⟨hr_pr, hr_m0, _⟩
          have hr_ne : r ≠ q₀ := fun h ↦ by
            have hgcd : r ∣ Nat.gcd q₀ m₀ := Nat.dvd_gcd (h ▸ dvd_rfl) hr_m0
            rw [hcop_q₀_m₀.gcd_eq_one] at hgcd; exact hr_pr.not_dvd_one hgcd
          have hr_m : r ∈ P.m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hr_pr, dvd_trans hr_m0 ⟨q₀ ^ P.m.factorization q₀, hm₀_mul.symm⟩, hm_pos.ne'⟩
          exact ⟨hr_ne, by simpa only [Nat.mem_primeFactors] using hsub_m hr_m⟩
        · rintro ⟨hr_ne, hr_pr, hr_d, _⟩
          have hr_m : r ∣ P.m := hr_pr.dvd_of_dvd_pow (dvd_trans hr_d hd_dvd_m2)
          have hcop_rq : Nat.Coprime r (q₀ ^ P.m.factorization q₀) :=
            ((Nat.coprime_primes hr_pr (Nat.prime_of_mem_primeFactors hq₀)).mpr hr_ne).pow_right _
          have hr_mul : r ∣ m₀ * q₀ ^ P.m.factorization q₀ := by rwa [hm₀_mul]
          exact ⟨hr_pr, hcop_rq.dvd_of_dvd_mul_right hr_mul, hm₀_pos.ne'⟩
      have hfac_eq : ∀ r ∈ D₀, m₀.factorization r = P.m.factorization r := fun r hr ↦ by
        have hr_ne : r ≠ q₀ := (Finset.mem_erase.mp hr).1
        rw [← hm₀_mul, Nat.factorization_mul hm₀_pos.ne' (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq₀).ne_zero),
          add_apply, (Nat.prime_of_mem_primeFactors hq₀).factorization_pow, Finsupp.single_eq_of_ne hr_ne, add_zero]
      have hself : ∏ r ∈ m₀.primeFactors, r ^ m₀.factorization r = m₀ := by
        simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm₀_pos.ne'
      rw [← hself, hpf_eq]
      exact Finset.prod_congr rfl fun r hr ↦ by rw [hfac_eq r hr]
    -- Product of per-prime `D₀` bounds via `BPF(1/4, 1/3) ≤ 1404`:
    set K₁ : ℝ := (6 / 5 : ℝ) * 1404 * (4 : ℝ) ^ 12
    have hK₁_pos : 0 < K₁ := by dsimp only [K₁]; positivity
    have hper : ∀ r ∈ D₀, ((r : ℝ) ^ P.m.factorization r) ^ 17 < K₁ ^ 12 * (61 * (10 : ℝ) ^ 18) ^ 15 := by
      intro r hr
      have hbd := per_prime_D0_general_dw6 hC (by norm_num : (0 : ℝ) < 1404) hBaker hodd hperf P hα1 hq₀ hp_dvd
        hr (t := 4) (p_num := 1) (q_den := 3) (by decide) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_dawn_certs.2.2.2.2.1)
        (by decide)
      rw [hkd] at hbd
      have hK_le : C * 1404 * (4 : ℝ) ^ 12 ≤ K₁ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC65 (by norm_num)) (by positivity)
      have hR_le : (radical P.index : ℝ) ≤ 61 * (10 : ℝ) ^ 18 := by exact_mod_cast hR0
      have hbd' : ((r : ℝ) ^ P.m.factorization r) ^ 17 <
          (C * 1404 * (4 : ℝ) ^ 12) ^ 12 * (radical P.index : ℝ) ^ 15 := by
        simpa only [show (2 * 4 - 1) * 3 - 1 * 4 = 17 by decide,
          show 4 * 3 = 12 by decide, show (4 + 1) * 3 = 15 by decide, Nat.cast_ofNat] using hbd
      exact lt_of_lt_of_le hbd'
        (mul_le_mul (pow_le_pow_left₀ (by positivity) hK_le 12)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 15) (by positivity) (by positivity))
    have hm₀_pow17 : (m₀ : ℝ) ^ 17 < K₁ ^ 132 * (61 * (10 : ℝ) ^ 18) ^ 165 := by
      have hprod_lt : ∏ r ∈ D₀, ((r : ℝ) ^ P.m.factorization r) ^ 17 <
          ∏ _r ∈ D₀, (K₁ ^ 12 * (61 * (10 : ℝ) ^ 18) ^ 15) := by
        have haux : ∀ s : Finset ℕ, s.Nonempty → (∀ r ∈ s, 0 < ((r : ℝ) ^ P.m.factorization r) ^ 17) →
            (∀ r ∈ s, ((r : ℝ) ^ P.m.factorization r) ^ 17 < K₁ ^ 12 * (61 * (10 : ℝ) ^ 18) ^ 15) →
            ∏ r ∈ s, ((r : ℝ) ^ P.m.factorization r) ^ 17 < ∏ _r ∈ s, (K₁ ^ 12 * (61 * (10 : ℝ) ^ 18) ^ 15) := by
          intro s hs
          refine Finset.Nonempty.cons_induction ?_ ?_ hs
          · intro a _ hlt; simpa only [Finset.prod_singleton] using hlt a (Finset.mem_singleton_self a)
          · intro a t ha ht ih hpos hlt
            rw [Finset.prod_cons, Finset.prod_cons]
            have ha_lt := hlt a (Finset.mem_cons_self a t)
            have ht_lt := ih (fun r hr ↦ hpos r (Finset.mem_cons_of_mem hr))
              (fun r hr ↦ hlt r (Finset.mem_cons_of_mem hr))
            have hprod_pos : 0 < ∏ r ∈ t, ((r : ℝ) ^ P.m.factorization r) ^ 17 :=
              Finset.prod_pos (fun r hr ↦ hpos r (Finset.mem_cons_of_mem hr))
            exact mul_lt_mul'' ha_lt ht_lt (hpos a (Finset.mem_cons_self a t)).le hprod_pos.le
        exact haux D₀ hD₀_ne
          (fun r hr ↦ pow_pos (pow_pos (Nat.cast_pos.mpr (hD₀_pr r hr).1.pos) _) _) hper
      rw [Finset.prod_const, hD₀_card, Finset.prod_pow] at hprod_lt
      have hm₀_r : (m₀ : ℝ) = ∏ r ∈ D₀, (r : ℝ) ^ P.m.factorization r := by
        rw [hm₀_eq_prod]; push_cast; rfl
      rw [hm₀_r]
      simpa only [mul_pow, ← pow_mul, show 12 * 11 = 132 by decide, show 15 * 11 = 165 by decide] using hprod_lt
    -- Combine `n < 4 * q₀ ^ 2 * m₀ ^ 8`, `21732161680515 * q₀ ≤ 61 * 10 ^ 18`, and `10 ^ 2200 < n`:
    have hcomb : (21732161680515 : ℝ) ^ 34 * (10 : ℝ) ^ 37400 <
        (4 : ℝ) ^ 17 * K₁ ^ 1056 * (61 * (10 : ℝ) ^ 18) ^ 1354 := by
      have hn_r : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
      have h4_r : (n : ℝ) < 4 * (q₀ : ℝ) ^ 2 * (m₀ : ℝ) ^ 8 := by exact_mod_cast hn_lt_4q0m0
      have hq0_r : (21732161680515 : ℝ) * (q₀ : ℝ) ≤ 61 * (10 : ℝ) ^ 18 := by exact_mod_cast hq0_mul_div
      have hstep_alg : ∀ a b c d : ℝ, a ^ 34 * (b * c ^ 2 * d ^ 8) ^ 17 =
          b ^ 17 * (a * c) ^ 34 * (d ^ 17) ^ 8 := fun a b c d ↦ by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul c, ← pow_mul d, ← pow_mul d]; ring
      calc (21732161680515 : ℝ) ^ 34 * (10 : ℝ) ^ 37400
          = (21732161680515 : ℝ) ^ 34 * ((10 : ℝ) ^ 2200) ^ 17 := by rw [← pow_mul]
        _ < (21732161680515 : ℝ) ^ 34 * (n : ℝ) ^ 17 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn_r (by positivity) (by decide)) (by positivity)
        _ < (21732161680515 : ℝ) ^ 34 * (4 * (q₀ : ℝ) ^ 2 * (m₀ : ℝ) ^ 8) ^ 17 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h4_r (by positivity) (by decide)) (by positivity)
        _ = (4 : ℝ) ^ 17 * ((21732161680515 : ℝ) * (q₀ : ℝ)) ^ 34 * ((m₀ : ℝ) ^ 17) ^ 8 :=
            hstep_alg 21732161680515 4 (q₀ : ℝ) (m₀ : ℝ)
        _ ≤ (4 : ℝ) ^ 17 * (61 * (10 : ℝ) ^ 18) ^ 34 * ((m₀ : ℝ) ^ 17) ^ 8 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq0_r 34) (by positivity)) (by positivity)
        _ < (4 : ℝ) ^ 17 * (61 * (10 : ℝ) ^ 18) ^ 34 * (K₁ ^ 132 * (61 * (10 : ℝ) ^ 18) ^ 165) ^ 8 :=
            mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm₀_pow17 (by positivity) (by decide)) (by positivity)
        _ = (4 : ℝ) ^ 17 * K₁ ^ 1056 * (61 * (10 : ℝ) ^ 18) ^ 1354 := by
            have hA : (K₁ ^ 132 * (61 * (10 : ℝ) ^ 18) ^ 165) ^ 8 =
                K₁ ^ 1056 * (61 * (10 : ℝ) ^ 18) ^ 1320 := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
            rw [hA]
            have hB : ∀ a b c : ℝ, a * c ^ 34 * (b * c ^ 1320) = a * b * c ^ 1354 := fun a b c ↦ by
              rw [show (1354 : ℕ) = 34 + 1320 by decide, pow_add]; ring
            exact hB ((4 : ℝ) ^ 17) (K₁ ^ 1056) (61 * (10 : ℝ) ^ 18)
    -- Direct M = 1 numeric contradiction (`10 ^ 37853 ≤ LHS < RHS ≤ 10 ^ 37848`):
    have hdiv3 : (10 : ℝ) ^ 40 ≤ (21732161680515 : ℝ) ^ 3 := by norm_num
    have hdiv1 : (10 : ℝ) ^ 13 ≤ (21732161680515 : ℝ) := by norm_num
    have h4_17 : (4 : ℝ) ^ 17 ≤ (10 : ℝ) ^ 11 := by norm_num
    have hK1_22 : K₁ ^ 22 ≤ (10 : ℝ) ^ 230 := by dsimp only [K₁]; norm_num
    have h61_14 : (61 : ℝ) ^ 14 ≤ (10 : ℝ) ^ 25 := by norm_num
    have hL10 : (10 : ℝ) ^ 37853 ≤ (21732161680515 : ℝ) ^ 34 * (10 : ℝ) ^ 37400 := by
      have h34 : (10 : ℝ) ^ 453 ≤ (21732161680515 : ℝ) ^ 34 := by
        calc (10 : ℝ) ^ 453
            = ((10 : ℝ) ^ 40) ^ 11 * (10 : ℝ) ^ 13 := by rw [← pow_mul, ← pow_add]
          _ ≤ ((21732161680515 : ℝ) ^ 3) ^ 11 * (21732161680515 : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv3 11) hdiv1 (by positivity) (by positivity)
          _ = (21732161680515 : ℝ) ^ 34 := by rw [← pow_mul, ← pow_succ]
      calc (10 : ℝ) ^ 37853
          = (10 : ℝ) ^ 453 * (10 : ℝ) ^ 37400 := by rw [← pow_add]
        _ ≤ (21732161680515 : ℝ) ^ 34 * (10 : ℝ) ^ 37400 := mul_le_mul_of_nonneg_right h34 (by positivity)
    have hR10 : (4 : ℝ) ^ 17 * K₁ ^ 1056 * (61 * (10 : ℝ) ^ 18) ^ 1354 ≤ (10 : ℝ) ^ 37848 := by
      have hK_bd : K₁ ^ 1056 ≤ (10 : ℝ) ^ 11040 := by
        calc K₁ ^ 1056 = (K₁ ^ 22) ^ 48 := by rw [← pow_mul]
          _ ≤ ((10 : ℝ) ^ 230) ^ 48 := pow_le_pow_left₀ (by positivity) hK1_22 48
          _ = (10 : ℝ) ^ 11040 := by rw [← pow_mul]
      have h61_bd : (61 : ℝ) ^ 1354 ≤ (10 : ℝ) ^ 2425 := by
        calc (61 : ℝ) ^ 1354 ≤ (61 : ℝ) ^ 1358 := pow_le_pow_right₀ (by norm_num) (by decide)
          _ = ((61 : ℝ) ^ 14) ^ 97 := by rw [← pow_mul]
          _ ≤ ((10 : ℝ) ^ 25) ^ 97 := pow_le_pow_left₀ (by positivity) h61_14 97
          _ = (10 : ℝ) ^ 2425 := by rw [← pow_mul]
      have h61_18 : (61 * (10 : ℝ) ^ 18) ^ 1354 ≤ (10 : ℝ) ^ 26797 := by
        rw [mul_pow, ← pow_mul]
        calc (61 : ℝ) ^ 1354 * (10 : ℝ) ^ (18 * 1354)
            ≤ (10 : ℝ) ^ 2425 * (10 : ℝ) ^ (18 * 1354) := mul_le_mul_of_nonneg_right h61_bd (by positivity)
          _ = (10 : ℝ) ^ 26797 := by rw [← pow_add]
      calc (4 : ℝ) ^ 17 * K₁ ^ 1056 * (61 * (10 : ℝ) ^ 18) ^ 1354
          ≤ (10 : ℝ) ^ 11 * (10 : ℝ) ^ 11040 * (10 : ℝ) ^ 26797 :=
            mul_le_mul (mul_le_mul h4_17 hK_bd (by positivity) (by positivity)) h61_18 (by positivity) (by positivity)
        _ = (10 : ℝ) ^ 37848 := by rw [← pow_add, ← pow_add]
    have hlt : (10 : ℝ) ^ 37853 < (10 : ℝ) ^ 37848 := lt_of_le_of_lt hL10 (lt_of_lt_of_le hcomb hR10)
    exact not_lt_of_ge (pow_le_pow_right₀ (by norm_num) (by decide : 37848 ≤ 37853)) hlt
  · -- Part 2: ZERO-`ω(n)`-bound exclusion of `q ^ (2 * e_q) > 10 ^ 62` in `D₀`
    intro q hq_D hq62 hcases
    have hq31 : (10 : ℝ) ^ 31 < (q : ℝ) ^ P.m.factorization q := by
      have hsq : (10 ^ 31) ^ 2 < (q ^ P.m.factorization q) ^ 2 := by
        rw [← pow_mul, ← pow_mul, mul_comm (P.m.factorization q) 2]; exact hq62
      exact_mod_cast lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
    have hkill_D : ∀ (kd kR : ℕ), omega P.index = kd → radical P.index ≤ 10 ^ kR →
        ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ kd) ^ 6 * ((10 : ℝ) ^ kR) ^ 7 ≤ (10 : ℝ) ^ 248 → False := by
      intro kd kR hkd hR0 hnum
      have hbd := per_prime_D0_general_dw6 hC (by norm_num : (0 : ℝ) < 811) hBaker hodd hperf P hα1 hq₀ hp_dvd
        hq_D (t := 6) (p_num := 1) (q_den := 2) (by decide) (by decide) (by decide)
        (by simpa only [Nat.cast_ofNat, Nat.cast_one] using baker_prime_prod_sixth_half_cert)
        (by decide)
      rw [hkd] at hbd
      have hsq : (((q : ℝ) ^ P.m.factorization q) ^ 8) ^ 2 <
          (((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ kd) ^ 6 * ((10 : ℝ) ^ kR) ^ 7) ^ 2 := by
        have hK_le : C * 811 * (6 : ℝ) ^ kd ≤ (6 / 5 : ℝ) * 811 * (6 : ℝ) ^ kd :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC65 (by norm_num)) (by positivity)
        have hbd' : ((q : ℝ) ^ P.m.factorization q) ^ 16 <
            (C * 811 * (6 : ℝ) ^ kd) ^ 12 * (radical P.index : ℝ) ^ 14 := by
          simpa only [show (2 * 6 - 1) * 2 - 1 * 6 = 16 by decide,
            show 6 * 2 = 12 by decide, show (6 + 1) * 2 = 14 by decide, Nat.cast_ofNat] using hbd
        have hR_le : (radical P.index : ℝ) ≤ (10 : ℝ) ^ kR := by exact_mod_cast hR0
        have h1 := lt_of_lt_of_le hbd'
          (mul_le_mul (pow_le_pow_left₀ (by positivity) hK_le 12)
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 14) (by positivity) (by positivity))
        have hL : (((q : ℝ) ^ P.m.factorization q) ^ 8) ^ 2 = ((q : ℝ) ^ P.m.factorization q) ^ 16 := by rw [← pow_mul]
        have hR : (((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ kd) ^ 6 * ((10 : ℝ) ^ kR) ^ 7) ^ 2 =
            ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ kd) ^ 12 * ((10 : ℝ) ^ kR) ^ 14 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
        rwa [hL, hR]
      have hstep := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have hL10 : (10 : ℝ) ^ 248 < ((q : ℝ) ^ P.m.factorization q) ^ 8 := by
        calc (10 : ℝ) ^ 248 = ((10 : ℝ) ^ 31) ^ 8 := by rw [← pow_mul]
          _ < ((q : ℝ) ^ P.m.factorization q) ^ 8 := pow_lt_pow_left₀ hq31 (by positivity) (by decide)
      exact not_lt_of_ge hnum (lt_trans hL10 hstep)
    rcases hcases with ⟨hkd, hR0⟩ | ⟨hkd, hR0⟩ | ⟨hkd, hR0⟩
    · exact hkill_D 2 28 hkd hR0 (by
        have hbase : ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 2) ^ 6 ≤ (10 : ℝ) ^ 52 := by norm_num
        rw [← pow_mul]; calc _ ≤ (10 : ℝ) ^ 52 * (10 : ℝ) ^ (28 * 7) := mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = (10 : ℝ) ^ 248 := by rw [← pow_add])
    · exact hkill_D 4 26 hkd hR0 (by
        have hbase : ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 4) ^ 6 ≤ (10 : ℝ) ^ 66 := by norm_num
        rw [← pow_mul]; calc _ ≤ (10 : ℝ) ^ 66 * (10 : ℝ) ^ (26 * 7) := mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = (10 : ℝ) ^ 248 := by rw [← pow_add])
    · exact hkill_D 8 23 hkd hR0 (by
        have hbase : ((6 / 5 : ℝ) * 811 * (6 : ℝ) ^ 8) ^ 6 ≤ (10 : ℝ) ^ 87 := by norm_num
        rw [← pow_mul]; calc _ ≤ (10 : ℝ) ^ 87 * (10 : ℝ) ^ (23 * 7) := mul_le_mul_of_nonneg_right hbase (by positivity)
          _ = (10 : ℝ) ^ 248 := by rw [← pow_add])

/-- **Block 6 (Theorem 6.2 — Descartes Anti-Spoof Filter for Dawn Wave 2 Voie 5)**:
Evaluates all global Voie 5 Dawn Wave 2 bounds on Descartes' odd spoof
`N = 198585576189 = 3^2 · 7^2 · 11^2 · 13^2 · 19^2 · 61`:
- `N = 198585576189`, `¬ Nat.Perfect N`;
- **PASSES** global `37/62` (`(radical N) ^ 62 < N ^ 37`), `Deng 5/6` (`441 * N ^ 6 < 2 ^ (5 * 4 ^ omega N)`),
  `33/103` (`P₁ ^ 103 < N ^ 33`), `2/11` (`P₂ ^ 11 < 1000 * N ^ 2`), and `8/17` (`(P₁ * P₂) ^ 17 < N ^ 8`);
- **FAILS** `10 ^ 8 < P₁` (`P₁ = 61`), `10 ^ 4 < P₂` (`P₂ = 19`), `100 < P₃` (`P₃ = 13`),
  `10 ≤ omega N` (`omega N = 6`), and `10 ^ 2200 < N`. -/
theorem descartesSpoof_voie5_deng_goto_ohno_dawn_filter :
    let N : ℕ := (spoofValue descartesSpoof).natAbs
    N = 198585576189 ∧
    ¬ Nat.Perfect N ∧
    (radical N) ^ 62 < N ^ 37 ∧
    441 * N ^ 6 < 2 ^ (5 * 4 ^ omega N) ∧
    (nthLargestPrimeFactor N 1) ^ 103 < N ^ 33 ∧
    (nthLargestPrimeFactor N 2) ^ 11 < 1000 * N ^ 2 ∧
    (nthLargestPrimeFactor N 1 * nthLargestPrimeFactor N 2) ^ 17 < N ^ 8 ∧
    ¬ (10 ^ 8 < nthLargestPrimeFactor N 1) ∧
    ¬ (10 ^ 4 < nthLargestPrimeFactor N 2) ∧
    ¬ (100 < nthLargestPrimeFactor N 3) ∧
    ¬ (10 ≤ omega N) ∧
    ¬ (10 ^ 2200 < N) := by
  have hvo := descartesSpoof_voie5_ochem_rao_filter
  have h37 := descartesSpoof_37_62_anti_spoof_filter
  have hdeng := descartesSpoof_deng_five_sixths_filter
  have hN : (spoofValue descartesSpoof).natAbs = 198585576189 := hvo.2.1
  have hω : omega 198585576189 = 6 := by rw [← hN]; exact hvo.2.2.2.2.2.2.1
  have hP1 : nthLargestPrimeFactor 198585576189 1 = 61 := by
    rw [← hN]; exact hvo.2.2.2.2.2.2.2.2.2.1
  have hpf : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
    have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by norm_num
    rw [hfact,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 3),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 7),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 11),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 13),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) (by decide : Nat.Prime 19),
      Nat.primeFactors_prime_pow (by decide : 1 ≠ 0) (by decide : Nat.Prime 61)]
    decide
  have hsort : (198585576189 : ℕ).primeFactors.sort (· ≥ ·) = [61, 19, 13, 11, 7, 3] := by
    have hpf' : (198585576189 : ℕ).primeFactors =
        insert 61 (insert 19 (insert 13 (insert 11 (insert 7 (insert 3 ∅))))) := by
      rw [hpf]; decide
    rw [hpf',
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb; omega) (by decide),
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb; omega) (by decide),
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb; omega) (by decide),
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb; omega) (by decide),
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb; omega) (by decide),
      Finset.sort_insert (· ≥ ·) (fun b hb ↦ by simp only [Finset.notMem_empty] at hb) (by decide),
      Finset.sort_empty]
  have hP2 : nthLargestPrimeFactor 198585576189 2 = 19 := by
    unfold nthLargestPrimeFactor; rw [hsort]; decide
  have hP3 : nthLargestPrimeFactor 198585576189 3 = 13 := by
    unfold nthLargestPrimeFactor; rw [hsort]; decide
  have hrad62 : (radical 198585576189) ^ 62 < 198585576189 ^ 37 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by positivity)) h37.2.2.2.1
  have hdeng6 : 441 * 198585576189 ^ 6 < 2 ^ (5 * 4 ^ 6) :=
    lt_of_lt_of_le hdeng.2.2.2.2 (Nat.pow_le_pow_right (by decide) (by norm_num))
  have hN_lt_2200 : 198585576189 < 10 ^ 2200 := by
    have h12 : (198585576189 : ℕ) < 10 ^ 12 := by norm_num
    have hpow : (10 : ℕ) ^ 12 ≤ 10 ^ 2200 := pow_le_pow_right₀ (by decide) (by decide)
    exact lt_of_lt_of_le h12 hpow
  have h61_103 : (61 : ℕ) ^ 103 < 198585576189 ^ 33 := by
    have h1 : (61 : ℕ) ^ 103 < (10 ^ 2) ^ 103 := Nat.pow_lt_pow_left (by decide) (by decide)
    have h2 : (10 : ℕ) ^ (2 * 103) ≤ 10 ^ (7 * 33) := Nat.pow_le_pow_right (by decide) (by decide)
    have h3 : (10 ^ 7 : ℕ) ^ 33 ≤ 198585576189 ^ 33 := Nat.pow_le_pow_left (by decide) 33
    rw [← pow_mul] at h1
    rw [pow_mul 10 7 33] at h2
    exact lt_of_lt_of_le h1 (le_trans h2 h3)
  have hprod17 : (61 * 19 : ℕ) ^ 17 < 198585576189 ^ 8 := by norm_num
  refine ⟨hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hN]; exact h37.1
  · rw [hN]; exact hrad62
  · rw [hN, hω]; exact hdeng6
  · rw [hN, hP1]; exact h61_103
  · rw [hN, hP2]; norm_num
  · rw [hN, hP1, hP2]; exact hprod17
  · rw [hN, hP1]; omega
  · rw [hN, hP2]; omega
  · rw [hN, hP3]; omega
  · rw [hN, hω]; omega
  · rw [hN]; exact not_lt_of_ge hN_lt_2200.le

end Strategy.Proofs
end
