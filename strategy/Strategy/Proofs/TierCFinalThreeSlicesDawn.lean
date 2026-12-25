module

public import Assumptions.Proofs.AcquaahKonyagin
public import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
public import Strategy.Proofs.OneRestrainedKillAndOchemZelinsky
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
public import Strategy.Proofs.LockCZeroPolyDeepClosure
public import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid
public import Strategy.Proofs.Voie5NuclearBakerOchemImpossibilities
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Tier C Final Three Micro-Slices Crush (`TierCFinalThreeSlicesDawn`)

This module crushes the final three micro-slices of Exact Tier C (`n ≤ (radical n) ^ 2`,
`P.α = 1`) across 6 self-contained blocks, building strictly above the Solstice Wave 1 hubs:

- **Block 1**: Universal max-`S₁₁` collapse (`∀ r ∈ S₁₁, r < Q` and `M₁₂ ^ 2 ≤ Q` for ALL
  `P.α = 1` OPNs, `3 ∣ n` allowed), Tier-C `(q₀, e₀)` finiteness engine, and Slice (i) (`q₀ = 3`)
  unconditional `P₁(n) = P.p`, quasi-polynomial `n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1)`, and
  `53 ≤ 2 * e₃ + 1` under `OchemRaoUpdatedLowerBoundStmt`.
- **Block 2**: Slice (i) zero-table direct Baker engine (`ℓ % (6 * r₀) = 1`), pure-polynomial
  Ochem–Zelinsky × `BakerExplicitABC` kills across all 4 regimes, zero-OZ all-`θ < 1` finiteness
  under `BakerExplicitABC`, and zero-JRB all-`θ < 1` finiteness under `EffectiveABC`.
- **Block 3**: Slice (ii) `a = 1` unconditional deep anatomy (`3 ≤ K'`, `6 ≤ μ`, `¬ r₀ ∣ μ`,
  `5 * K' ^ 2 < q₀`, `61 ≤ q₀`, sharp `(K', q₀)` power laws for `e₀ ∈ {2, 3, 5}`, small-`(e₀, μ)`
  eliminations) and 100% unconditional finiteness for bounded `(e₀, μ)`.
- **Block 4**: Slice (ii) `a = 1` 0-`Poly` `EffectiveABC` & `BakerExplicitABC` crush (unbounded `μ`,
  `3 ∣ n` allowed and sharp `¬ 3 ∣ n` kills).
- **Block 5**: Slice (ii) `a = 0` unconditional primality of `2 * e₀ + 1` and `3 ≤ K'`, unbounded-`g`
  `P.s = 1` kills under `EffectiveABC` and `BakerExplicitABC`, and Belyi bounded-`g` 0-`Poly`
  finiteness for all `2 ≤ e₀`.
- **Block 6**: Slice (iii) (`q₀ % 3 = 2, e₀ = 1, a = 0`) unconditional anatomy (`53 ≤ q₀`,
  `q₀ ^ 2 ∣ σ 1 (M₂ ^ 2)`, `M₁₂ ≤ M₂`, `¬ 3 ∣ n → n < 2 * P.p ^ 7 ∧ n < 2 * q₀ ^ 12`), Case 1a
  total 0-`Poly` finiteness & Ochem–Rao kills, Case 1b collapse, and Descartes anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open Assumptions ArithmeticFunction Finset
open scoped sigma

/-! ### Shared Pure-`ℕ` Helpers -/

private theorem m_pos_dw5 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  mul_pos (mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_dw5 {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  rcases hdvd with ⟨k, rfl⟩
  exact (Nat.odd_mul.mp hb).1

private theorem m_odd_dw5 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2_dvd : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left _ _
  have hm_dvd : P.m ∣ n := dvd_trans (dvd_pow_self P.m (by decide)) hm2_dvd
  exact odd_of_dvd_odd_dw5 hodd hm_dvd

private theorem alpha_one_hn_eq_dw5 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq
  rwa [hα1, pow_one] at h

private theorem alpha_one_half_p_add_one_eq_dw5 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * (P.s * P.v ^ 2) := by
  have hσ := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at hσ
  linarith

private theorem alpha_one_K_sq_le_p_of_tier_C_dw5 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2) :
    (P.m / radical P.m) ^ 2 ≤ P.p := by
  have hm_pos : 0 < P.m := m_pos_dw5 P
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hK2_rad2 : (P.m / radical P.m) ^ 2 * (radical n) ^ 2 = P.p * n := by
    calc
      (P.m / radical P.m) ^ 2 * (radical n) ^ 2
        = P.p ^ 2 * ((P.m / radical P.m) * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p * (P.p * P.m ^ 2) := by rw [hKm]; ring
      _ = P.p * n := by rw [← alpha_one_hn_eq_dw5 P hα1]
  have hmul : (P.m / radical P.m) ^ 2 * n ≤ P.p * n := by
    calc
      (P.m / radical P.m) ^ 2 * n
        ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 := Nat.mul_le_mul_left _ htierC
      _ = P.p * n := hK2_rad2
  exact Nat.le_of_mul_le_mul_right hmul hperf.2

private theorem le_of_sq_le_sq_dw5 {a b : ℕ} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private theorem three_pow_lt_ten_pow_of_le_two_mul_dw5 {m k : ℕ} (hk : 0 < k) (hm : m ≤ 2 * k) :
    3 ^ m < 10 ^ k :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 3) hm) (by
    rw [pow_mul]
    exact pow_lt_pow_left₀ (by decide : 3 ^ 2 < 10) (Nat.zero_le _) hk.ne')

private theorem sigma_one_prime_pow_dw5 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private theorem sigma_one_prime_pow_pos_dw5 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow_dw5 hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem sigma_one_prime_sq_dw5 {r : ℕ} (hr : r.Prime) :
    σ 1 (r ^ 2) = r ^ 2 + r + 1 := by
  rw [sigma_one_prime_pow_dw5 hr]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prod_prime_pow_dw5 (S : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ S, r.Prime) :
    σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    rw [sigma_one_apply]
    decide
  | @insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun h ↦ ha (h ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr hne).pow (f a) (f r)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem no_prime_mod3_eq2_dvd_geom_sq_dw5 {q : ℕ} (hq : q.Prime) (hq2 : q % 3 = 2)
    (r : ℕ) : ¬ (q ∣ r ^ 2 + r + 1) := by
  intro hdvd
  have : Fact q.Prime := ⟨hq⟩
  have hzero : ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) = 0 := by
    have hcast : ((r ^ 2 + r + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    exact hcast
  have hr_ne0 : (r : ZMod q) ≠ 0 := by
    intro h0
    rw [h0] at hzero
    norm_num at hzero
  have hr_ne1 : (r : ZMod q) ≠ 1 := by
    intro h1
    rw [h1] at hzero
    have h3 : ((3 : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination hzero
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
    have hq_eq : q = 3 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3
    omega
  have hr3 : (r : ZMod q) ^ 3 = 1 := by
    have hsub : (r : ZMod q) ^ 3 - 1 = ((r : ZMod q) - 1) * ((r : ZMod q) ^ 2 + (r : ZMod q) + 1) := by
      ring
    rw [hzero, mul_zero] at hsub
    exact sub_eq_zero.mp hsub
  let u : (ZMod q)ˣ := Units.mk0 (r : ZMod q) hr_ne0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hr3
  have hu_ne1 : u ≠ 1 := by
    intro h1
    apply hr_ne1
    have := congrArg Units.val h1
    simpa [u] using this
  have hord_dvd3 : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
  have hord_ne1 : orderOf u ≠ 1 := by
    intro h1
    exact hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hord3 : orderOf u = 3 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hord_dvd3 with h1 | h3
    · exact absurd h1 hord_ne1
    · exact h3
  have h3_dvd : 3 ∣ q - 1 := by
    have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have hd := orderOf_dvd_card (x := u)
    rw [hord3, hcard] at hd
    exact hd
  have hq2_le := hq.two_le
  omega

private theorem prime_dvd_geom_prime_exp_dw5 {r₀ q ℓ : ℕ} (hr₀ : r₀.Prime) (hℓ : ℓ.Prime)
    (hdvd : ℓ ∣ ∑ i ∈ Finset.range r₀, q ^ i) : ℓ = r₀ ∨ ℓ % r₀ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsum_zero : ∑ i ∈ Finset.range r₀, (q : ZMod ℓ) ^ i = 0 := by
    have hcast : ((∑ i ∈ Finset.range r₀, q ^ i : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hcast
    exact hcast
  by_cases hq1 : (q : ZMod ℓ) = 1
  · left
    rw [hq1] at hsum_zero
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_zero
    have hℓ_dvd : ℓ ∣ r₀ := (ZMod.natCast_eq_zero_iff r₀ ℓ).mp hsum_zero
    exact (Nat.prime_dvd_prime_iff_eq hℓ hr₀).mp hℓ_dvd
  · right
    have hq_ne0 : (q : ZMod ℓ) ≠ 0 := by
      intro h0
      rw [h0] at hsum_zero
      have hpos : 0 < r₀ := hr₀.pos
      have hsplit : ∑ i ∈ Finset.range r₀, (0 : ZMod ℓ) ^ i = 1 := by
        cases r₀ with
        | zero => omega
        | succ k =>
          rw [Finset.sum_range_succ']
          simp only [pow_zero, zero_pow (Nat.succ_ne_zero _), Finset.sum_const_zero, zero_add]
      rw [hsplit] at hsum_zero
      exact one_ne_zero hsum_zero
    have hqpow : (q : ZMod ℓ) ^ r₀ = 1 := by
      have hgeom : ((q : ZMod ℓ) - 1) * ∑ i ∈ Finset.range r₀, (q : ZMod ℓ) ^ i =
          (q : ZMod ℓ) ^ r₀ - 1 := by
        linear_combination geom_sum_mul (q : ZMod ℓ) r₀
      rw [hsum_zero, mul_zero] at hgeom
      exact sub_eq_zero.mp hgeom.symm
    let u : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ) hq_ne0
    have hu_pow : u ^ r₀ = 1 := by ext; simpa [u] using hqpow
    have hu_ne1 : u ≠ 1 := fun h1 ↦ hq1 (by have := congrArg Units.val h1; simpa [u] using this)
    have hord : orderOf u = r₀ := by
      rcases (Nat.dvd_prime hr₀).mp (orderOf_dvd_of_pow_eq_one hu_pow) with h1 | hr
      · exact absurd (orderOf_eq_one_iff.mp h1) hu_ne1
      · exact hr
    have hr₀_dvd : r₀ ∣ ℓ - 1 := by
      have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
      have hd := orderOf_dvd_card (x := u)
      rwa [hord, hcard] at hd
    have hℓ_gt : r₀ < ℓ := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) hr₀_dvd
      have hℓ2 := hℓ.two_le
      omega
    rcases hr₀_dvd with ⟨k, hk⟩
    have hℓ_eq : ℓ = r₀ * k + 1 := by
      have hℓ2 := hℓ.two_le
      omega
    rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀.one_lt]

private theorem all_other_exp_one_imp_isOneRestrained_dw5 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hall : ∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1) :
    IsOneRestrained n := by
  unfold IsOneRestrained
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hsub :
      (n.primeFactors.filter fun r ↦ Even (n.factorization r) ∧ 4 ≤ n.factorization r) ⊆ {q₀} := by
    intro r hr
    rw [Finset.mem_filter] at hr
    rw [Finset.mem_singleton]
    have hr_mem : r ∈ n.primeFactors := hr.1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hfac_n : n.factorization r = P.p.factorization r + 2 * P.m.factorization r := by
      conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
      rw [Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hr_ne_p : r ≠ P.p := by
      intro hrp
      subst hrp
      have hm0 : P.m.factorization P.p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop)
      rw [P.hp_prime.factorization_self, hm0] at hfac_n
      omega
    have hp0 : P.p.factorization r = 0 := by
      rw [P.hp_prime.factorization, Finsupp.single_eq_of_ne hr_ne_p]
    rw [hp0, zero_add] at hfac_n
    have hr_in_m : r ∈ P.m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨hr_pr, (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
    by_contra hne
    have h1 := hall r hr_in_m hne
    omega
  exact le_trans (Finset.card_le_card hsub) (by simp)

private theorem nonGeneratorExcess_eq_prod_S2_dw5 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos : 0 < P.m := m_pos_dw5 P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hrad_fact : ∀ r ∈ P.m.primeFactors, (radical P.m).factorization r = 1 := by
    intro r hr
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hsum : ∑ s ∈ P.m.primeFactors, s.factorization r =
        ∑ s ∈ P.m.primeFactors, if r = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
    simp only [hr, ↓reduceIte]
  have hK_fact : ∀ r ∈ P.m.primeFactors, K.factorization r = P.m.factorization r - 1 := by
    intro r hr
    have hmul : (K * radical P.m).factorization r = K.factorization r + (radical P.m).factorization r := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact r hr] at hmul
    omega
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hsub : K.primeFactors ⊆ P.m.primeFactors := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ P.m := dvd_trans (Nat.dvd_of_mem_primeFactors hr) ⟨radical P.m, hKm.symm⟩
      exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_dvd⟩
    have h1 := (Nat.prod_factorization_pow_eq_self hK_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at h1
    rw [h1]
    have h2 : ∏ r ∈ K.primeFactors, r ^ K.factorization r =
        ∏ r ∈ P.m.primeFactors, r ^ K.factorization r := by
      refine Finset.prod_subset hsub fun r hr hnot ↦ ?_
      have h0 : K.factorization r = 0 := by
        by_contra hne
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hdvd : r ∣ K := (hr_pr.dvd_iff_one_le_factorization hK_pos.ne').mpr (by omega)
        exact hnot ((Nat.mem_primeFactors_of_ne_zero hK_pos.ne').mpr ⟨hr_pr, hdvd⟩)
      rw [h0, pow_zero]
    rw [h2]
    exact Finset.prod_congr rfl fun r hr ↦ by rw [hK_fact r hr]
  have hK_split : K = q₀ ^ (P.m.factorization q₀ - 1) *
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
    rw [hK_prod, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀]
    congr 1
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun r hr hnot ↦ ?_
    have hle1 : P.m.factorization r ≤ 1 := by
      by_contra hgt
      exact hnot (Finset.mem_filter.mpr ⟨hr, by omega⟩)
    have hsub0 : P.m.factorization r - 1 = 0 := by omega
    rw [hsub0, pow_zero]
  unfold nonGeneratorExcess
  change K / q₀ ^ (P.m.factorization q₀ - 1) = _
  rw [hK_split, Nat.mul_div_cancel_left _ (pow_pos (Nat.prime_of_mem_primeFactors hq₀).pos _)]

private theorem M2_le_nonGeneratorExcess_sq_dw5 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    (∏ r ∈ S₂, r ^ P.m.factorization r) ≤ (nonGeneratorExcess P q₀) ^ 2 := by
  intro S₂
  rw [nonGeneratorExcess_eq_prod_S2_dw5 P hq₀, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have he2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hr_pr.pos (by omega)

private theorem max_S11_lt_Q_of_balance_dw5
    {S₁₁ S₁₂ : Finset ℕ} {B Q : ℕ}
    (hS₁₁_pr : ∀ r ∈ S₁₁, r.Prime ∧ r % 3 = 1)
    (hS₁₂_pr : ∀ s ∈ S₁₂, s.Prime ∧ s % 3 = 2)
    (hB_pos : 0 < B) (hB_lt_Q : B < Q)
    (hM12_sq_le_B : (∏ s ∈ S₁₂, s) ^ 2 ≤ B)
    (hbal : B * (∏ r ∈ S₁₁, (r ^ 2 + r + 1)) * (∏ s ∈ S₁₂, (s ^ 2 + s + 1)) =
      Q * (∏ r ∈ S₁₁, r) ^ 2 * (∏ s ∈ S₁₂, s) ^ 2) :
    ∀ r ∈ S₁₁, r < Q := by
  intro r₀ hr₀
  have hne : S₁₁.Nonempty := ⟨r₀, hr₀⟩
  set R : ℕ := S₁₁.max' hne
  have hR_mem : R ∈ S₁₁ := Finset.max'_mem S₁₁ hne
  have hr₀_le_R : r₀ ≤ R := Finset.le_max' S₁₁ r₀ hr₀
  have hR_pr : R.Prime := (hS₁₁_pr R hR_mem).1
  have hR_mod3 : R % 3 = 1 := (hS₁₁_pr R hR_mem).2
  set M₁₁ : ℕ := ∏ r ∈ S₁₁, r
  set M₁₂ : ℕ := ∏ s ∈ S₁₂, s
  have hM12_pos : 0 < M₁₂ := Finset.prod_pos fun s hs ↦ (hS₁₂_pr s hs).1.pos
  have hσ11_pos : 0 < ∏ r ∈ S₁₁, (r ^ 2 + r + 1) := Finset.prod_pos fun _ _ ↦ by positivity
  have hσ12_pos : 0 < ∏ s ∈ S₁₂, (s ^ 2 + s + 1) := Finset.prod_pos fun _ _ ↦ by positivity
  suffices hR_lt_Q : R < Q from lt_of_le_of_lt hr₀_le_R hR_lt_Q
  -- Helper: two distinct roots `x, y < R` of `t² + t + 1 ≡ 0 (mod R)` satisfy `x + y + 1 = R`.
  have htwo_roots : ∀ x y : ℕ, x < R → y < R → x ≠ y →
      R ∣ x ^ 2 + x + 1 → R ∣ y ^ 2 + y + 1 → x + y + 1 = R := by
    intro x y hx hy hxy hdx hdy
    have hdiff_z : (R : ℤ) ∣ ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by
      have h1 : (R : ℤ) ∣ (x : ℤ) ^ 2 + (x : ℤ) + 1 := by exact_mod_cast hdx
      have h2 : (R : ℤ) ∣ (y : ℤ) ^ 2 + (y : ℤ) + 1 := by exact_mod_cast hdy
      have hsub := dvd_sub h1 h2
      have hfac : ((x : ℤ) ^ 2 + (x : ℤ) + 1) - ((y : ℤ) ^ 2 + (y : ℤ) + 1) =
          ((x : ℤ) - (y : ℤ)) * ((x : ℤ) + (y : ℤ) + 1) := by ring
      rwa [hfac] at hsub
    have hR_int : Prime (R : ℤ) := Nat.prime_iff_prime_int.mp hR_pr
    rcases hR_int.dvd_or_dvd hdiff_z with hsub_dvd | hsum_dvd
    · exfalso
      have habs : R ∣ ((x : ℤ) - (y : ℤ)).natAbs := Int.natCast_dvd.mp hsub_dvd
      have hpos : 0 < ((x : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by omega))
      have hle := Nat.le_of_dvd hpos habs
      omega
    · have hsum_nat : R ∣ x + y + 1 := by exact_mod_cast hsum_dvd
      rcases hsum_nat with ⟨k, hk⟩
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hp
        · omega
        · exact hp
      have hk_le1 : k ≤ 1 := by
        by_contra h2
        have : 2 * R ≤ R * k := by nlinarith
        omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      exact hk
  -- Valuation bound: `v_R(∏ r ∈ S₁₁, (r² + r + 1)) ≤ 1`.
  have hval_S11 : (∏ r ∈ S₁₁, (r ^ 2 + r + 1)).factorization R ≤ 1 := by
    rw [Nat.factorization_prod_apply fun _ _ ↦ by positivity]
    have hterm_le1 : ∀ r ∈ S₁₁, (r ^ 2 + r + 1).factorization R ≤ 1 := by
      intro r hr
      by_contra hgt
      have h2 : 2 ≤ (r ^ 2 + r + 1).factorization R := by omega
      have hR2_dvd : R ^ 2 ∣ r ^ 2 + r + 1 :=
        (hR_pr.pow_dvd_iff_le_factorization (by positivity)).mpr h2
      have hr_le : r ≤ R := Finset.le_max' S₁₁ r hr
      by_cases heq : r = R
      · subst heq
        have hR_dvd : R ∣ R ^ 2 + R + 1 := dvd_trans (dvd_pow_self R (by decide)) hR2_dvd
        have hR_dvd1 : R ∣ 1 :=
          (Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp hR_dvd
        exact hR_pr.not_dvd_one hR_dvd1
      · have hr_lt : r < R := lt_of_le_of_ne hr_le heq
        have hr2 : 2 ≤ r := (hS₁₁_pr r hr).1.two_le
        have hle := Nat.le_of_dvd (by positivity) hR2_dvd
        nlinarith
    have huniq : ∀ r₁ ∈ S₁₁, ∀ r₂ ∈ S₁₁, R ∣ r₁ ^ 2 + r₁ + 1 → R ∣ r₂ ^ 2 + r₂ + 1 → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hd1 hd2
      by_contra hne12
      have hnotR : ∀ r ∈ S₁₁, R ∣ r ^ 2 + r + 1 → r < R := by
        intro r hr hd
        have hle := Finset.le_max' S₁₁ r hr
        by_cases heq : r = R
        · subst heq
          have hR1 : R ∣ 1 :=
            (Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp hd
          exact absurd hR1 hR_pr.not_dvd_one
        · exact lt_of_le_of_ne hle heq
      have hsum := htwo_roots r₁ r₂ (hnotR r₁ hr₁ hd1) (hnotR r₂ hr₂ hd2) hne12 hd1 hd2
      have hm1 : r₁ % 3 = 1 := (hS₁₁_pr r₁ hr₁).2
      have hm2 : r₂ % 3 = 1 := (hS₁₁_pr r₂ hr₂).2
      omega
    by_cases hex : ∃ r₁ ∈ S₁₁, R ∣ r₁ ^ 2 + r₁ + 1
    · rcases hex with ⟨r₁, hr₁, hd1⟩
      have hzero : ∀ r ∈ S₁₁, r ≠ r₁ → (r ^ 2 + r + 1).factorization R = 0 := fun r hr hne_r ↦
        Nat.factorization_eq_zero_of_not_dvd fun hd ↦ hne_r (huniq r hr r₁ hr₁ hd hd1)
      rw [Finset.sum_eq_single r₁ (fun r hr hne_r ↦ hzero r hr hne_r) (fun h ↦ absurd hr₁ h)]
      exact hterm_le1 r₁ hr₁
    · push Not at hex
      have hsum0 : ∑ r ∈ S₁₁, (r ^ 2 + r + 1).factorization R = 0 :=
        Finset.sum_eq_zero fun r hr ↦ Nat.factorization_eq_zero_of_not_dvd (hex r hr)
      omega
  -- Total `R`-adic valuation of `B * (∏ S₁₁) * (∏ S₁₂)` is `≥ 2`.
  have hval_tot : 2 ≤ B.factorization R + (∏ r ∈ S₁₁, (r ^ 2 + r + 1)).factorization R +
      (∏ s ∈ S₁₂, (s ^ 2 + s + 1)).factorization R := by
    have hR2_dvd : R ^ 2 ∣ B * (∏ r ∈ S₁₁, (r ^ 2 + r + 1)) * (∏ s ∈ S₁₂, (s ^ 2 + s + 1)) := by
      rw [hbal]
      have hR_dvd_M11 : R ∣ M₁₁ := Finset.dvd_prod_of_mem id hR_mem
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hR_dvd_M11 2) Q) _
    have hv := (hR_pr.pow_dvd_iff_le_factorization
      (mul_ne_zero (mul_ne_zero hB_pos.ne' hσ11_pos.ne') hσ12_pos.ne')).mp hR2_dvd
    rw [Nat.factorization_mul (mul_ne_zero hB_pos.ne' hσ11_pos.ne') hσ12_pos.ne', add_apply,
      Nat.factorization_mul hB_pos.ne' hσ11_pos.ne', add_apply] at hv
    exact hv
  -- Case split: `R ∣ B` vs `¬ (R ∣ B)`.
  by_cases hRB : R ∣ B
  · exact lt_of_le_of_lt (Nat.le_of_dvd hB_pos hRB) hB_lt_Q
  · have hvB0 : B.factorization R = 0 := Nat.factorization_eq_zero_of_not_dvd hRB
    have hvS12_pos : 1 ≤ (∏ s ∈ S₁₂, (s ^ 2 + s + 1)).factorization R := by omega
    have hR_dvd_σ12 : R ∣ ∏ s ∈ S₁₂, (s ^ 2 + s + 1) :=
      (hR_pr.dvd_iff_one_le_factorization hσ12_pos.ne').mpr hvS12_pos
    obtain ⟨s, hs, hR_dvd_s⟩ := hR_pr.prime.exists_mem_finset_dvd hR_dvd_σ12
    have hs_pr : s.Prime := (hS₁₂_pr s hs).1
    have hs_mod3 : s % 3 = 2 := (hS₁₂_pr s hs).2
    have hs_ne_R : s ≠ R := by omega
    by_cases hs_gt : R < s
    · have hs_le_M12 : s ≤ M₁₂ := Nat.le_of_dvd hM12_pos (Finset.dvd_prod_of_mem id hs)
      have hM12_le_sq : M₁₂ ≤ M₁₂ ^ 2 := by nlinarith
      exact lt_of_lt_of_le hs_gt
        (le_trans hs_le_M12 (le_trans hM12_le_sq (le_trans hM12_sq_le_B hB_lt_Q.le)))
    · have hs_lt : s < R := lt_of_le_of_ne (by omega) hs_ne_R
      have hR_le_geom : R ≤ s ^ 2 + s + 1 := Nat.le_of_dvd (by positivity) hR_dvd_s
      by_cases hlt_geom : R < s ^ 2 + s + 1
      · rcases hR_dvd_s with ⟨k, hk⟩
        have hk2 : 2 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hp
          · omega
          · by_contra h1
            have hk1 : k = 1 := by omega
            rw [hk1, mul_one] at hk
            omega
        have h2R_lt : 2 * R < 2 * s ^ 2 := by
          have hs2 : 2 ≤ s := hs_pr.two_le
          nlinarith
        have hR_lt_s2 : R < s ^ 2 := by omega
        have hs_le_M12 : s ≤ M₁₂ := Nat.le_of_dvd hM12_pos (Finset.dvd_prod_of_mem id hs)
        exact lt_of_lt_of_le hR_lt_s2
          (le_trans (Nat.pow_le_pow_left hs_le_M12 2) (le_trans hM12_sq_le_B hB_lt_Q.le))
      · have hR_eq : R = s ^ 2 + s + 1 := by omega
        have hno_other_lt : ∀ t : ℕ, t.Prime → t < R → t ≠ s → ¬ (R ∣ t ^ 2 + t + 1) := by
          intro t ht_pr ht_lt ht_ne hd_t
          have hsum := htwo_roots t s ht_lt hs_lt ht_ne hd_t hR_dvd_s
          have ht_eq : t = s ^ 2 := by omega
          have hnot_pr : ¬ (s ^ 2).Prime := by
            intro hsq
            have hs2 := hs_pr.two_le
            have hseq : s = s ^ 2 :=
              (Nat.prime_dvd_prime_iff_eq hs_pr hsq).mp (dvd_pow_self s (by decide))
            nlinarith
          exact hnot_pr (ht_eq ▸ ht_pr)
        have hvS11_zero : (∏ r ∈ S₁₁, (r ^ 2 + r + 1)).factorization R = 0 := by
          rw [Nat.factorization_prod_apply fun _ _ ↦ by positivity]
          refine Finset.sum_eq_zero fun r hr ↦ Nat.factorization_eq_zero_of_not_dvd fun hd ↦ ?_
          have hr_pr := (hS₁₁_pr r hr).1
          have hr_mod3 := (hS₁₁_pr r hr).2
          have hr_ne_s : r ≠ s := by omega
          have hr_le := Finset.le_max' S₁₁ r hr
          by_cases hrR : r = R
          · subst hrR
            exact hR_pr.not_dvd_one
              ((Nat.dvd_add_right (dvd_add (dvd_pow_self R (by decide)) (dvd_refl R))).mp hd)
          · exact hno_other_lt r hr_pr (lt_of_le_of_ne hr_le hrR) hr_ne_s hd
        have hvS12_ge2 : 2 ≤ (∏ x ∈ S₁₂, (x ^ 2 + x + 1)).factorization R := by omega
        rw [Nat.factorization_prod_apply fun _ _ ↦ by positivity,
          ← Finset.add_sum_erase S₁₂ _ hs, ← hR_eq, hR_pr.factorization_self] at hvS12_ge2
        have hex2 : ∃ s₂ ∈ S₁₂.erase s, 0 < (s₂ ^ 2 + s₂ + 1).factorization R := by
          by_contra hnone
          push Not at hnone
          have hsum0 : ∑ x ∈ S₁₂.erase s, (x ^ 2 + x + 1).factorization R = 0 :=
            Finset.sum_eq_zero fun x hx ↦ Nat.eq_zero_of_le_zero (hnone x hx)
          omega
        rcases hex2 with ⟨s₂, hs₂_er, hv2_pos⟩
        have hs₂ : s₂ ∈ S₁₂ := Finset.mem_of_mem_erase hs₂_er
        have hs₂_ne_s : s₂ ≠ s := Finset.ne_of_mem_erase hs₂_er
        have hs₂_pr := (hS₁₂_pr s₂ hs₂).1
        have hs₂_mod3 := (hS₁₂_pr s₂ hs₂).2
        have hs₂_ne_R : s₂ ≠ R := by omega
        have hR_dvd_s₂ : R ∣ s₂ ^ 2 + s₂ + 1 :=
          (hR_pr.dvd_iff_one_le_factorization (by positivity)).mpr hv2_pos
        have hs₂_gt_R : R < s₂ := by
          by_contra hle
          exact hno_other_lt s₂ hs₂_pr (lt_of_le_of_ne (by omega) hs₂_ne_R) hs₂_ne_s hR_dvd_s₂
        have hs₂_le_M12 : s₂ ≤ M₁₂ := Nat.le_of_dvd hM12_pos (Finset.dvd_prod_of_mem id hs₂)
        have hM12_le_sq : M₁₂ ≤ M₁₂ ^ 2 := by nlinarith
        exact lt_of_lt_of_le hs₂_gt_R
          (le_trans hs₂_le_M12 (le_trans hM12_le_sq (le_trans hM12_sq_le_B hB_lt_Q.le)))

/-! ### Block 1 — Universal Max-`S₁₁` Collapse, Tier-C `(q₀, e₀)` Finiteness, & Slice (i) Collapse -/

/-- **[Block 1 — Theorem 1.1 (100% Unconditional, ALL `P.α = 1` OPNs, `3 ∣ n` allowed)]**:
Universal max-`S₁₁` and `M₁₂` collapse:
for EVERY odd perfect number with `P.α = 1` and Euler generator `q₀ ∈ P.m.primeFactors`
(`P.p ∣ σ 1 (q₀ ^ (2 * e₀))`), let
- `S₁₁ = {r ≠ q₀ : e_r = 1, r ≡ 1 (3)}`,
- `S₁₂ = {s ≠ q₀ : e_s = 1, s ≡ 2 (3)}`, `M₁₂ = ∏ s ∈ S₁₂, s`,
- `S₂ = {r ≠ q₀ : e_r ≥ 2}`, `M₂ = ∏ r ∈ S₂, r ^ e_r`,
- `Q = (if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1) * (if q₀ % 3 = 2 then 1 else q₀ ^ (2 * e₀)) * M₂ ^ 2`.
Then:
1. `M₁₂ ^ 2 ≤ Q`;
2. `∀ r ∈ S₁₁, r < Q`;
3. `q₀ % 3 = 2 → M₁₂ ≤ M₂`;
4. `q₀ % 3 = 2 → q₀ ^ (2 * e₀) ∣ (P.s * P.v ^ 2) * eulerGeneratorCofactor P q₀ * σ 1 (M₂ ^ 2)`. -/
theorem alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let S₁₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
    let S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    let M₁₂ := ∏ s ∈ S₁₂, s
    let M₂ := ∏ r ∈ S₂, r ^ (P.m.factorization r)
    let Q := (if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1) *
      (if q₀ % 3 = 2 then 1 else q₀ ^ (2 * e₀)) * M₂ ^ 2
    M₁₂ ^ 2 ≤ Q ∧
    (∀ r ∈ S₁₁, r < Q) ∧
    (q₀ % 3 = 2 → M₁₂ ≤ M₂) ∧
    (q₀ % 3 = 2 → q₀ ^ (2 * e₀) ∣ (P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2)) := by
  intro e₀ g S₁₁ S₁₂ S₂ M₁₂ M₂ Q
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  set S₃ : Finset ℕ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 0)
  set T₃ : ℕ := if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 3 else 1
  set M₁₁ : ℕ := ∏ r ∈ S₁₁, r
  -- Step 1: Identify `∏ r ∈ S₃, r ^ e_r = T₃` and partition `P.m.primeFactors`.
  have hS₃_eq : S₃ = if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then {3} else ∅ := by
    split_ifs with h3
    · ext r
      simp only [S₃, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hr_mem⟩, _, hr0⟩
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
        exact (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero hr0) |>.symm
      · rintro rfl
        have h3_mem : 3 ∈ P.m.primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
            ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
        exact ⟨⟨h3.1.symm, h3_mem⟩, h3.2, by decide⟩
    · rw [Finset.filter_eq_empty_iff]
      intro r hr ⟨he1, hr0⟩
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
      have hr3 : r = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero hr0)).symm
      subst hr3
      exact h3 ⟨(Finset.ne_of_mem_erase hr).symm, he1⟩
  have hprod_S₃ : ∏ r ∈ S₃, r ^ P.m.factorization r = T₃ := by
    rw [hS₃_eq]
    dsimp only [T₃]
    split_ifs with h3
    · simp only [Finset.prod_singleton, h3.2, pow_one]
    · simp only [Finset.prod_empty]
  have hT₃_sq : T₃ ^ 2 = if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1 := by
    dsimp only [T₃]; split_ifs <;> decide
  have hσ_T₃_sq : σ 1 (T₃ ^ 2) = if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 13 else 1 := by
    dsimp only [T₃]
    split_ifs
    · rw [sigma_one_prime_sq_dw5 Nat.prime_three]; decide
    · rw [one_pow, sigma_one_apply]; decide
  have hprod_S₁₁ : ∏ r ∈ S₁₁, r ^ P.m.factorization r = M₁₁ :=
    Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
  have hprod_S₁₂ : ∏ r ∈ S₁₂, r ^ P.m.factorization r = M₁₂ :=
    Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
  -- Partition `P.m.primeFactors.erase q₀ = S₃ ∪ S₁₁ ∪ S₁₂ ∪ S₂` pairwise disjointly.
  have hdisj_3_11 : Disjoint S₃ S₁₁ :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hdisj_311_12 : Disjoint (S₃ ∪ S₁₁) S₁₂ :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have h2m := (Finset.mem_filter.mp h2).2.2
      rcases Finset.mem_union.mp h1 with h3 | h11
      · have := (Finset.mem_filter.mp h3).2.2; omega
      · have := (Finset.mem_filter.mp h11).2.2; omega
  have hdisj_1_2 : Disjoint (S₃ ∪ S₁₁ ∪ S₁₂) S₂ :=
    Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have h2e := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h311 | h12
      · rcases Finset.mem_union.mp h311 with h3 | h11
        · have := (Finset.mem_filter.mp h3).2.1; omega
        · have := (Finset.mem_filter.mp h11).2.1; omega
      · have := (Finset.mem_filter.mp h12).2.1; omega
  have herase_eq : P.m.primeFactors.erase q₀ = S₃ ∪ S₁₁ ∪ S₁₂ ∪ S₂ := by
    ext r
    simp only [Finset.mem_union, S₃, S₁₁, S₁₂, S₂, Finset.mem_filter]
    constructor
    · intro hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
      have he1 : 1 ≤ P.m.factorization r :=
        (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr))
      by_cases h2 : 2 ≤ P.m.factorization r
      · exact Or.inr ⟨hr, h2⟩
      · have heq1 : P.m.factorization r = 1 := by omega
        have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2m
        · exact Or.inl (Or.inl (Or.inl ⟨hr, heq1, h0⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hr, heq1, h1⟩))
        · exact Or.inl (Or.inr ⟨hr, heq1, h2m⟩)
    · rintro (((⟨hr, _⟩ | ⟨hr, _⟩) | ⟨hr, _⟩) | ⟨hr, _⟩) <;> exact hr
  -- Step 2: Factor `P.m = q₀ ^ e₀ * T₃ * M₁₁ * M₁₂ * M₂` and split `σ 1 (P.m ^ 2)`.
  have hm_eq_prod : P.m = q₀ ^ e₀ * T₃ * M₁₁ * M₁₂ * M₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [hfac, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, herase_eq,
      Finset.prod_union hdisj_1_2, Finset.prod_union hdisj_311_12, Finset.prod_union hdisj_3_11,
      hprod_S₃, hprod_S₁₁, hprod_S₁₂]
    ring
  have hσ_m2_eq : σ 1 (P.m ^ 2) =
      σ 1 (q₀ ^ (2 * e₀)) * σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) * σ 1 (M₂ ^ 2) := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ (2 * P.m.factorization r) := by
      conv_lhs => rw [hfac]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    rw [hm2_prod, sigma_one_prod_prime_pow_dw5 _ _ fun r hr ↦ Nat.prime_of_mem_primeFactors hr,
      ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, herase_eq,
      Finset.prod_union hdisj_1_2, Finset.prod_union hdisj_311_12, Finset.prod_union hdisj_3_11]
    have h1 : ∏ r ∈ S₃, σ 1 (r ^ (2 * P.m.factorization r)) = σ 1 (T₃ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_dw5 S₃ (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
      congr 1
      rw [← hprod_S₃, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have h2 : ∏ r ∈ S₁₁, σ 1 (r ^ (2 * P.m.factorization r)) = σ 1 (M₁₁ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_dw5 S₁₁ (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
      congr 1
      rw [← hprod_S₁₁, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have h3 : ∏ r ∈ S₁₂, σ 1 (r ^ (2 * P.m.factorization r)) = σ 1 (M₁₂ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_dw5 S₁₂ (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
      congr 1
      rw [← hprod_S₁₂, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    have h4 : ∏ r ∈ S₂, σ 1 (r ^ (2 * P.m.factorization r)) = σ 1 (M₂ ^ 2) := by
      rw [← sigma_one_prod_prime_pow_dw5 S₂ (fun r ↦ 2 * P.m.factorization r)
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
      congr 1
      dsimp only [M₂]
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    rw [h1, h2, h3, h4]
    ring
  have hσ_M11_eq : σ 1 (M₁₁ ^ 2) = ∏ r ∈ S₁₁, (r ^ 2 + r + 1) := by
    have hpow : M₁₁ ^ 2 = ∏ r ∈ S₁₁, r ^ 2 := (Finset.prod_pow S₁₁ 2 id).symm
    rw [hpow, sigma_one_prod_prime_pow_dw5 S₁₁ (fun _ ↦ 2)
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))]
    exact Finset.prod_congr rfl fun r hr ↦
      sigma_one_prime_sq_dw5 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1))
  have hσ_M12_eq : σ 1 (M₁₂ ^ 2) = ∏ s ∈ S₁₂, (s ^ 2 + s + 1) := by
    have hpow : M₁₂ ^ 2 = ∏ s ∈ S₁₂, s ^ 2 := (Finset.prod_pow S₁₂ 2 id).symm
    rw [hpow, sigma_one_prod_prime_pow_dw5 S₁₂ (fun _ ↦ 2)
      (fun s hs ↦ Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))]
    exact Finset.prod_congr rfl fun s hs ↦
      sigma_one_prime_sq_dw5 (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1))
  -- Step 3: Fundamental balance equation `B₀ * σ(M₁₁²) * σ(M₁₂²) = q₀^(2e₀) * T₃² * M₂² * M₁₁² * M₁₂²`.
  set B₀ : ℕ := (P.s * P.v ^ 2) * g * σ 1 (T₃ ^ 2) * σ 1 (M₂ ^ 2)
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
  have hbal₀ : B₀ * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) =
      q₀ ^ (2 * e₀) * T₃ ^ 2 * M₂ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2 := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hσ_split : σ 1 n = (P.p + 1) * σ 1 (P.m ^ 2) := by
      conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
      rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2),
        sigma_one_apply, P.hp_prime.divisors, Finset.sum_pair P.hp_prime.ne_one.symm, add_comm]
    have h2p_mul : (2 * P.p) * (B₀ * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) =
        (2 * P.p) * (q₀ ^ (2 * e₀) * T₃ ^ 2 * M₂ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2) := by
      have hLHS : (2 * P.p) * (B₀ * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) = σ 1 n := by
        rw [hσ_split, alpha_one_half_p_add_one_eq_dw5 P hα1, hσ_m2_eq, ← hpg]
        dsimp only [B₀]
        ring
      have hRHS : (2 * P.p) * (q₀ ^ (2 * e₀) * T₃ ^ 2 * M₂ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2) = 2 * n := by
        conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
        rw [hm_eq_prod]
        ring
      rw [hLHS, hRHS, hσn]
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (by decide) P.hp_prime.pos) h2p_mul
  -- Step 4: Coprimality of primes `≡ 2 (mod 3)` with `σ(M₁₁²)`, `σ(M₁₂²)`, and `σ(T₃²)`.
  have hcop_mod2_σM11 : ∀ q : ℕ, q.Prime → q % 3 = 2 → Nat.Coprime q (σ 1 (M₁₁ ^ 2)) := by
    intro q hq hq2
    rw [hσ_M11_eq]
    exact Nat.Coprime.prod_right fun r _ ↦
      hq.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_dw5 hq hq2 r)
  have hcop_mod2_σM12 : ∀ q : ℕ, q.Prime → q % 3 = 2 → Nat.Coprime q (σ 1 (M₁₂ ^ 2)) := by
    intro q hq hq2
    rw [hσ_M12_eq]
    exact Nat.Coprime.prod_right fun s _ ↦
      hq.coprime_iff_not_dvd.mpr (no_prime_mod3_eq2_dvd_geom_sq_dw5 hq hq2 s)
  have hcop_mod2_σT3 : ∀ q : ℕ, q.Prime → q % 3 = 2 → Nat.Coprime q (σ 1 (T₃ ^ 2)) := by
    intro q hq hq2
    rw [hσ_T₃_sq]
    split_ifs
    · refine hq.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h13 : q = 13 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hd
      omega
    · exact Nat.coprime_one_right q
  -- Part 4: `q₀ % 3 = 2 → q₀ ^ (2 * e₀) ∣ (P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2)`.
  have hpart4 : q₀ % 3 = 2 → q₀ ^ (2 * e₀) ∣ (P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2) := by
    intro hq2
    have hdvd_tot : q₀ ^ (2 * e₀) ∣
        ((P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2)) * (σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) := by
      have heq : ((P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2)) * (σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) =
          B₀ * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by dsimp only [B₀]; ring
      rw [heq, hbal₀]
      exact ⟨T₃ ^ 2 * M₂ ^ 2 * M₁₁ ^ 2 * M₁₂ ^ 2, by ring⟩
    have hcop_rhs : Nat.Coprime (q₀ ^ (2 * e₀)) (σ 1 (T₃ ^ 2) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) :=
      (((hcop_mod2_σT3 q₀ hq₀_pr hq2).mul_right (hcop_mod2_σM11 q₀ hq₀_pr hq2)).mul_right
        (hcop_mod2_σM12 q₀ hq₀_pr hq2)).pow_left (2 * e₀)
    exact hcop_rhs.dvd_of_dvd_mul_right hdvd_tot
  -- Step 5: Reduced balance `B * σ(M₁₁²) * σ(M₁₂²) = Q * M₁₁² * M₁₂²`.
  set Dq : ℕ := if q₀ % 3 = 2 then q₀ ^ (2 * e₀) else 1
  set B : ℕ := B₀ / Dq
  have hDq_pos : 0 < Dq := by
    dsimp only [Dq]; split_ifs
    · exact pow_pos hq₀_pr.pos _
    · decide
  have hDq_dvd : Dq ∣ B₀ := by
    dsimp only [Dq]
    split_ifs with hq2
    · have h4 := hpart4 hq2
      have hB₀_eq : B₀ = ((P.s * P.v ^ 2) * g * σ 1 (M₂ ^ 2)) * σ 1 (T₃ ^ 2) := by
        dsimp only [B₀]; ring
      rw [hB₀_eq]
      exact dvd_mul_of_dvd_left h4 _
    · exact one_dvd _
  have hBDq : Dq * B = B₀ := Nat.mul_div_cancel' hDq_dvd
  have hQ_mul : Dq * Q = q₀ ^ (2 * e₀) * T₃ ^ 2 * M₂ ^ 2 := by
    dsimp only [Dq, Q]
    rw [hT₃_sq]
    by_cases hq2 : q₀ % 3 = 2
    · simp only [hq2, ↓reduceIte]; ring
    · simp only [hq2, ↓reduceIte]; ring
  have hbal : B * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) = Q * M₁₁ ^ 2 * M₁₂ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hDq_pos
    calc
      Dq * (B * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2))
        = (Dq * B) * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by ring
      _ = B₀ * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by rw [hBDq]
      _ = (q₀ ^ (2 * e₀) * T₃ ^ 2 * M₂ ^ 2) * M₁₁ ^ 2 * M₁₂ ^ 2 := hbal₀
      _ = (Dq * Q) * M₁₁ ^ 2 * M₁₂ ^ 2 := by rw [← hQ_mul]
      _ = Dq * (Q * M₁₁ ^ 2 * M₁₂ ^ 2) := by ring
  have hM11_pos : 0 < M₁₁ :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos
  have hM12_pos : 0 < M₁₂ :=
    Finset.prod_pos fun s hs ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
  have hM2_pos : 0 < M₂ :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hQ_pos : 0 < Q := by
    dsimp only [Q]
    refine mul_pos (mul_pos ?_ ?_) (pow_pos hM2_pos 2)
    · split_ifs <;> decide
    · split_ifs
      · decide
      · exact pow_pos hq₀_pr.pos _
  have hB_pos : 0 < B := by
    refine Nat.pos_of_ne_zero fun hB0 ↦ ?_
    rw [hB0, zero_mul, zero_mul] at hbal
    have hRHS_pos : 0 < Q * M₁₁ ^ 2 * M₁₂ ^ 2 :=
      mul_pos (mul_pos hQ_pos (pow_pos hM11_pos 2)) (pow_pos hM12_pos 2)
    exact hRHS_pos.ne' hbal.symm
  -- `M₁₁² ≤ σ(M₁₁²)` (strict if `S₁₁.Nonempty`) and `M₁₂² ≤ σ(M₁₂²)`.
  have hM11_sq_le : M₁₁ ^ 2 ≤ σ 1 (M₁₁ ^ 2) := by
    rw [hσ_M11_eq, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun r _ ↦ by omega
  have hM12_sq_le : M₁₂ ^ 2 ≤ σ 1 (M₁₂ ^ 2) := by
    rw [hσ_M12_eq, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun s _ ↦ by omega
  have hB_le_Q : B ≤ Q := by
    have hmul : B * (M₁₁ ^ 2 * M₁₂ ^ 2) ≤ Q * (M₁₁ ^ 2 * M₁₂ ^ 2) := by
      calc
        B * (M₁₁ ^ 2 * M₁₂ ^ 2)
          ≤ B * (σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) :=
            Nat.mul_le_mul_left B (Nat.mul_le_mul hM11_sq_le hM12_sq_le)
        _ = B * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by ring
        _ = Q * M₁₁ ^ 2 * M₁₂ ^ 2 := hbal
        _ = Q * (M₁₁ ^ 2 * M₁₂ ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (mul_pos (pow_pos hM11_pos 2) (pow_pos hM12_pos 2))
  -- Step 6: `M₁₂ ^ 2 ∣ B`, giving Part 1 (`M₁₂ ^ 2 ≤ Q`) and Part 3 (`q₀ % 3 = 2 → M₁₂ ≤ M₂`).
  have hM12_sq_dvd_B : M₁₂ ^ 2 ∣ B := by
    have hcop_M12 : Nat.Coprime (M₁₂ ^ 2) (σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) := by
      refine (Nat.Coprime.prod_left fun s hs ↦ ?_).pow_left 2
      have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
      have hs2 := (Finset.mem_filter.mp hs).2.2
      exact (hcop_mod2_σM11 s hs_pr hs2).mul_right (hcop_mod2_σM12 s hs_pr hs2)
    have hdvd : M₁₂ ^ 2 ∣ B * (σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) := by
      rw [← mul_assoc, hbal]
      exact dvd_mul_left _ _
    exact hcop_M12.dvd_of_dvd_mul_right hdvd
  have hM12_sq_le_B : M₁₂ ^ 2 ≤ B := Nat.le_of_dvd hB_pos hM12_sq_dvd_B
  have hpart1 : M₁₂ ^ 2 ≤ Q := le_trans hM12_sq_le_B hB_le_Q
  have hpart3 : q₀ % 3 = 2 → M₁₂ ≤ M₂ := by
    intro hq2
    by_cases h3 : q₀ ≠ 3 ∧ P.m.factorization 3 = 1
    · -- `13 ∣ B` and `Nat.Coprime 13 (M₁₂ ^ 2)`, so `13 * M₁₂ ^ 2 ≤ B ≤ Q = 9 * M₂ ^ 2`!
      have h13_dvd_B0 : 13 ∣ B₀ := by
        have hσT : σ 1 (T₃ ^ 2) = 13 := by rw [hσ_T₃_sq]; simp only [h3.1, h3.2, and_self, ne_eq, not_false_eq_true, ↓reduceIte]
        dsimp only [B₀]
        rw [hσT]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      have hcop_13_Dq : Nat.Coprime 13 Dq := by
        dsimp only [Dq]
        simp only [hq2, ↓reduceIte]
        refine ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 13) hq₀_pr).not.mpr
          (by omega) |> (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr).pow_right (2 * e₀)
      have h13_dvd_B : 13 ∣ B := by
        rw [← hBDq] at h13_dvd_B0
        exact hcop_13_Dq.dvd_of_dvd_mul_left h13_dvd_B0
      have hcop_13_M12 : Nat.Coprime 13 (M₁₂ ^ 2) := by
        refine (Nat.Coprime.prod_right fun s hs ↦ ?_).pow_right 2
        have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
        have hs2 := (Finset.mem_filter.mp hs).2.2
        exact (by norm_num : Nat.Prime 13).coprime_iff_not_dvd.mpr fun hd ↦ by
          have := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 13) hs_pr).mp hd
          omega
      have h13M_dvd : 13 * M₁₂ ^ 2 ∣ B := hcop_13_M12.mul_dvd_of_dvd_of_dvd h13_dvd_B hM12_sq_dvd_B
      have h13M_le : 13 * M₁₂ ^ 2 ≤ 9 * M₂ ^ 2 := by
        have hQ_eq : Q = 9 * M₂ ^ 2 := by
          dsimp only [Q]
          simp only [h3.1, h3.2, and_self, ne_eq, not_false_eq_true, hq2, ↓reduceIte, mul_one]
        exact le_trans (Nat.le_of_dvd hB_pos h13M_dvd) (hQ_eq ▸ hB_le_Q)
      have hsq : M₁₂ ^ 2 ≤ M₂ ^ 2 := by omega
      exact le_of_sq_le_sq_dw5 hsq
    · have hQ_eq : Q = M₂ ^ 2 := by
        dsimp only [Q]
        simp only [h3, hq2, ↓reduceIte, one_mul]
      exact le_of_sq_le_sq_dw5 (hQ_eq ▸ hpart1)
  -- Step 7: Part 2 — `∀ r ∈ S₁₁, r < Q`, via extracted pure lemma `max_S11_lt_Q_of_balance_dw5`.
  have hpart2 : ∀ r ∈ S₁₁, r < Q := by
    intro r₀ hr₀
    have hM11_sq_lt : M₁₁ ^ 2 < σ 1 (M₁₁ ^ 2) := by
      have h1 : M₁₁ ^ 2 = r₀ ^ 2 * ∏ r ∈ S₁₁.erase r₀, r ^ 2 := by
        dsimp only [M₁₁]
        rw [← Finset.prod_pow, ← Finset.mul_prod_erase S₁₁ (fun r ↦ r ^ 2) hr₀]
      have h2 : σ 1 (M₁₁ ^ 2) = (r₀ ^ 2 + r₀ + 1) * ∏ r ∈ S₁₁.erase r₀, (r ^ 2 + r + 1) := by
        rw [hσ_M11_eq, ← Finset.mul_prod_erase S₁₁ (fun r ↦ r ^ 2 + r + 1) hr₀]
      rw [h2, h1]
      refine Nat.mul_lt_mul_of_lt_of_le' (by omega : r₀ ^ 2 < r₀ ^ 2 + r₀ + 1)
        (Finset.prod_le_prod fun r _ ↦ by omega)
        (Finset.prod_pos fun r hr ↦
          pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hr)).1)).pos 2)
    have hB_lt_Q : B < Q := by
      have hmul : B * (M₁₁ ^ 2 * M₁₂ ^ 2) < Q * (M₁₁ ^ 2 * M₁₂ ^ 2) := by
        calc
          B * (M₁₁ ^ 2 * M₁₂ ^ 2)
            < B * (σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left
                (Nat.mul_lt_mul_of_lt_of_le' hM11_sq_lt hM12_sq_le (pow_pos hM12_pos 2)) hB_pos
          _ = B * σ 1 (M₁₁ ^ 2) * σ 1 (M₁₂ ^ 2) := by ring
          _ = Q * M₁₁ ^ 2 * M₁₂ ^ 2 := hbal
          _ = Q * (M₁₁ ^ 2 * M₁₂ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hbal_prod : B * (∏ r ∈ S₁₁, (r ^ 2 + r + 1)) * (∏ s ∈ S₁₂, (s ^ 2 + s + 1)) =
        Q * (∏ r ∈ S₁₁, r) ^ 2 * (∏ s ∈ S₁₂, s) ^ 2 := by
      rw [← hσ_M11_eq, ← hσ_M12_eq]; exact hbal
    exact max_S11_lt_Q_of_balance_dw5
      (fun r hr ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1),
        (Finset.mem_filter.mp hr).2.2⟩)
      (fun s hs ↦ ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1),
        (Finset.mem_filter.mp hs).2.2⟩)
      hB_pos hB_lt_Q hM12_sq_le_B hbal_prod r₀ hr₀
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- **[Block 1 — Master Tier-C `(q₀, e₀)` Finiteness Engine (100% Unconditional)]**:
Any Exact Tier C OPN (`P.α = 1`, `n ≤ (radical n) ^ 2`) with `q₀ ≤ Q₀` and `P.m.factorization q₀ ≤ E₀`
satisfies `n ≤ ((9 * Q₀ ^ (2 * E₀ + 4)) ^ (9 * Q₀ ^ (2 * E₀ + 4))) ^ 2`!
Directly powered by Theorem 1.1 (`∀ r ∈ S₁₁, r < Q` and `M₁₂ ^ 2 ≤ Q`). -/
theorem alpha_one_tier_C_n_le_of_q0_e0_bound
    {n q₀ Q₀ E₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_le : q₀ ≤ Q₀) (he₀_le : P.m.factorization q₀ ≤ E₀) :
    let R := 9 * Q₀ ^ (2 * E₀ + 4)
    n ≤ (R ^ R) ^ 2 := by
  intro R
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hQ₀_pos : 1 ≤ Q₀ := le_trans hq₀_pr.one_le hq₀_le
  set e₀ := P.m.factorization q₀
  set S₁₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
  set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁₂ := ∏ s ∈ S₁₂, s
  set M₂ := ∏ r ∈ S₂, r ^ (P.m.factorization r)
  set Q := (if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1) *
    (if q₀ % 3 = 2 then 1 else q₀ ^ (2 * e₀)) * M₂ ^ 2
  obtain ⟨hM12_sq_le_Q, hS11_lt_Q, _, _⟩ :=
    alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional hodd hperf P hα1 hq₀ hp_dvd
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hK'_lt_q₀ : nonGeneratorExcess P q₀ < q₀ := (hng.2.2.2.1 (not_lt_of_ge htierC)).1
  have hM₂_le_q₀2 : M₂ ≤ q₀ ^ 2 :=
    le_trans (M2_le_nonGeneratorExcess_sq_dw5 P hq₀) (Nat.pow_le_pow_left hK'_lt_q₀.le 2)
  have hQ_le_R : Q ≤ R := by
    have h1 : (if q₀ ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1) ≤ 9 := by split_ifs <;> decide
    have h2 : (if q₀ % 3 = 2 then 1 else q₀ ^ (2 * e₀)) ≤ q₀ ^ (2 * e₀) := by
      split_ifs
      · exact one_le_pow₀ hq₀_pr.one_le
      · exact le_rfl
    calc
      Q ≤ 9 * q₀ ^ (2 * e₀) * (q₀ ^ 2) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.pow_le_pow_left hM₂_le_q₀2 2)
      _ = 9 * q₀ ^ (2 * e₀ + 4) := by rw [mul_assoc, ← pow_mul, ← pow_add]
      _ ≤ 9 * Q₀ ^ (2 * E₀ + 4) :=
          Nat.mul_le_mul_left 9
            (le_trans (Nat.pow_le_pow_left hq₀_le _) (Nat.pow_le_pow_right hQ₀_pos (by omega)))
  have hp_le_R : P.p ≤ R := by
    have hσ_le : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
      Nat.le_of_dvd (sigma_one_prime_pow_pos_dw5 hq₀_pr _) hp_dvd
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
    have hq₀_ge2 := hq₀_pr.two_le
    have hp_lt : P.p < q₀ ^ (2 * e₀ + 1) := by
      have : 1 * σ 1 (q₀ ^ (2 * e₀)) ≤ (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    calc
      P.p ≤ q₀ ^ (2 * e₀ + 1) := hp_lt.le
      _ ≤ Q₀ ^ (2 * E₀ + 4) :=
          le_trans (Nat.pow_le_pow_left hq₀_le _) (Nat.pow_le_pow_right hQ₀_pos (by omega))
      _ ≤ 9 * Q₀ ^ (2 * E₀ + 4) := Nat.le_mul_of_pos_left _ (by decide)
  have hM12_pos : 0 < M₁₂ :=
    Finset.prod_pos fun s hs ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
  have hM2_pos : 0 < M₂ :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  -- Every prime `r ∈ n.primeFactors` satisfies `r ≤ R`.
  have hpf_sub : n.primeFactors ⊆ Finset.Icc 1 R := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    refine Finset.mem_Icc.mpr ⟨hr_pr.one_le, ?_⟩
    have hr_dvd : r ∣ P.p * P.m ^ 2 := by
      rw [← alpha_one_hn_eq_dw5 P hα1]
      exact Nat.dvd_of_mem_primeFactors hr
    rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hrm2
    · have heq : r = P.p := (Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hrp
      exact heq ▸ hp_le_R
    · have hr_m : r ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_pr.dvd_of_dvd_pow hrm2⟩
      by_cases hrq : r = q₀
      · rw [hrq]
        calc
          q₀ = q₀ ^ 1 := (pow_one q₀).symm
          _ ≤ Q₀ ^ (2 * E₀ + 4) :=
              le_trans (Nat.pow_le_pow_left hq₀_le 1) (Nat.pow_le_pow_right hQ₀_pos (by omega))
          _ ≤ R := Nat.le_mul_of_pos_left _ (by decide)
      · have hr_er : r ∈ P.m.primeFactors.erase q₀ := Finset.mem_erase.mpr ⟨hrq, hr_m⟩
        have he1 : 1 ≤ P.m.factorization r :=
          (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (hr_pr.dvd_of_dvd_pow hrm2)
        by_cases h2 : 2 ≤ P.m.factorization r
        · have hr_S2 : r ∈ S₂ := Finset.mem_filter.mpr ⟨hr_er, h2⟩
          have hr_le_M2 : r ≤ M₂ :=
            Nat.le_of_dvd hM2_pos (dvd_trans (dvd_pow_self r (by omega)) (Finset.dvd_prod_of_mem _ hr_S2))
          calc
            r ≤ M₂ := hr_le_M2
            _ ≤ q₀ ^ 2 := hM₂_le_q₀2
            _ ≤ Q₀ ^ (2 * E₀ + 4) :=
                le_trans (Nat.pow_le_pow_left hq₀_le 2) (Nat.pow_le_pow_right hQ₀_pos (by omega))
            _ ≤ R := Nat.le_mul_of_pos_left _ (by decide)
        · have heq1 : P.m.factorization r = 1 := by omega
          have hmod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
          rcases hmod with h0 | h1 | h2m
          · have hr3 : r = 3 :=
              ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            have hR9 : 9 ≤ R := by
              have : 1 ≤ Q₀ ^ (2 * E₀ + 4) := one_le_pow₀ hQ₀_pos
              dsimp only [R]; omega
            omega
          · have hr_S11 : r ∈ S₁₁ := Finset.mem_filter.mpr ⟨hr_er, heq1, h1⟩
            exact le_trans (hS11_lt_Q r hr_S11).le hQ_le_R
          · have hr_S12 : r ∈ S₁₂ := Finset.mem_filter.mpr ⟨hr_er, heq1, h2m⟩
            have hr_le_M12 : r ≤ M₁₂ := Nat.le_of_dvd hM12_pos (Finset.dvd_prod_of_mem id hr_S12)
            have hM12_le_Q : M₁₂ ≤ Q := le_trans (by nlinarith : M₁₂ ≤ M₁₂ ^ 2) hM12_sq_le_Q
            exact le_trans hr_le_M12 (le_trans hM12_le_Q hQ_le_R)
  have hrad_le : radical n ≤ R ^ R := by
    unfold radical
    calc
      ∏ r ∈ n.primeFactors, r
        ≤ ∏ _r ∈ n.primeFactors, R := Finset.prod_le_prod fun r hr ↦ (Finset.mem_Icc.mp (hpf_sub hr)).2
      _ = R ^ n.primeFactors.card := Finset.prod_const R
      _ ≤ R ^ R := by
          have hcard : n.primeFactors.card ≤ R := by
            have h := Finset.card_le_card hpf_sub
            rw [Nat.card_Icc] at h
            omega
          have hR_pos : 1 ≤ R := by
            have : 1 ≤ Q₀ ^ (2 * E₀ + 4) := one_le_pow₀ hQ₀_pos
            dsimp only [R]; omega
          exact Nat.pow_le_pow_right hR_pos hcard
  exact le_trans htierC (Nat.pow_le_pow_left hrad_le 2)

/-- **[Block 1 — Theorem 1.2 (100% Unconditional Slice (i) `q₀ = 3` Collapse)]**:
For EVERY Exact Tier C OPN with `P.α = 1`, `q₀ = 3`, and `P.p ∣ σ 1 (3 ^ (2 * e₃))`:
1. `nthLargestPrimeFactor n 1 = P.p` (eliminates any `P.p = P₁(n)` hypothesis!);
2. `M₁₂ ≤ 3 ^ e₃` and `S₁₁.card = 2 * e₃`;
3. `n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1)`;
4. Under `OchemRaoUpdatedLowerBoundStmt` (`10 ^ 2200 < n`), `53 ≤ 2 * e₃ + 1`! -/
theorem slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (h3m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    let e₃ := P.m.factorization 3
    let S₁₁ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
    let S₁₂ := (P.m.primeFactors.erase 3).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
    let M₁₂ := ∏ s ∈ S₁₂, s
    nthLargestPrimeFactor n 1 = P.p ∧
    M₁₂ ≤ 3 ^ e₃ ∧
    S₁₁.card = 2 * e₃ ∧
    n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1) ∧
    (OchemRaoUpdatedLowerBoundStmt → 53 ≤ 2 * e₃ + 1) := by
  intro e₃ S₁₁ S₁₂ M₁₂
  have hm_pos : 0 < P.m := m_pos_dw5 P
  obtain ⟨h1r, hK'1, _, he₃_ge6, hr₀_pr, _, h2p_eq, _, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  obtain ⟨_, _, _, _, _, _, hM11_card_n, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
  obtain ⟨hM12_sq_le_Q, hS11_lt_Q, _, _⟩ :=
    alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional hodd hperf P hα1 h3m hp_dvd
  -- Since `K' = 1`, every `r ∈ P.m.primeFactors.erase 3` has `P.m.factorization r = 1`, so `S₂ = ∅`, `M₂ = 1`, `Q = 3 ^ (2 * e₃)`.
  set S₂ := (P.m.primeFactors.erase 3).filter (fun r ↦ 2 ≤ P.m.factorization r)
  have hS₂_empty : S₂ = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r hr h2
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
    have hprod := nonGeneratorExcess_eq_prod_S2_dw5 P h3m
    rw [hK'1] at hprod
    have hr_mem : r ∈ S₂ := Finset.mem_filter.mpr ⟨hr, h2⟩
    have hdvd : r ^ (P.m.factorization r - 1) ∣ 1 := by
      have h1 := Finset.dvd_prod_of_mem (fun x ↦ x ^ (P.m.factorization x - 1)) hr_mem
      rwa [← hprod] at h1
    have hge2 : 2 ≤ r ^ (P.m.factorization r - 1) :=
      le_trans hr_pr.two_le (Nat.le_self_pow (by omega) r)
    have hle1 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hall_one : ∀ r ∈ P.m.primeFactors.erase 3, P.m.factorization r = 1 := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
    have hge1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hr))
    by_contra hne1
    have : r ∈ S₂ := Finset.mem_filter.mpr ⟨hr, by omega⟩
    rw [hS₂_empty] at this
    exact Finset.notMem_empty r this
  have hQ_eq : (if (3 : ℕ) ≠ 3 ∧ P.m.factorization 3 = 1 then 9 else 1) *
      (if (3 : ℕ) % 3 = 2 then 1 else 3 ^ (2 * e₃)) *
      (∏ r ∈ S₂, r ^ P.m.factorization r) ^ 2 = 3 ^ (2 * e₃) := by
    simp only [hS₂_empty, Finset.prod_empty, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
      Nat.mod_self, OfNat.zero_ne_ofNat, one_mul, one_pow, mul_one]
  rw [hQ_eq] at hM12_sq_le_Q hS11_lt_Q
  -- Part 2a: `M₁₂ ≤ 3 ^ e₃`.
  have hM12_le : M₁₂ ≤ 3 ^ e₃ := by
    have hsq : M₁₂ ^ 2 ≤ (3 ^ e₃) ^ 2 := by
      simpa only [← pow_mul, mul_comm 2 e₃] using hM12_sq_le_Q
    exact le_of_sq_le_sq_dw5 hsq
  -- Part 2b: `S₁₁ = n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)`, hence `S₁₁.card = 2 * e₃`.
  have hS11_eq : S₁₁ = n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1) := by
    ext r
    simp only [S₁₁, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hr3, hr_m⟩, _, hr1⟩
      have hr_pr := Nat.prime_of_mem_primeFactors hr_m
      have hr_dvd_m := Nat.dvd_of_mem_primeFactors hr_m
      have hr_n : r ∈ n.primeFactors := by
        refine (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hr_pr, ?_⟩
        conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
        exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
      have hr_ne_p : r ≠ P.p := fun h ↦ by
        subst h
        exact P.hp_prime.not_dvd_one (P.hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hr_dvd_m 1))
      exact ⟨hr_n, hr_ne_p, hr1⟩
    · rintro ⟨hr_n, hr_ne_p, hr1⟩
      have hr_pr := Nat.prime_of_mem_primeFactors hr_n
      have hr_dvd : r ∣ P.p * P.m ^ 2 := by
        rw [← alpha_one_hn_eq_dw5 P hα1]
        exact Nat.dvd_of_mem_primeFactors hr_n
      have hr_m : r ∈ P.m.primeFactors := by
        rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hrm2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hrp) hr_ne_p
        · exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_pr.dvd_of_dvd_pow hrm2⟩
      have hr_ne3 : r ≠ 3 := by omega
      have hr_er : r ∈ P.m.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hr_ne3, hr_m⟩
      exact ⟨⟨hr_ne3, hr_m⟩, hall_one r hr_er, hr1⟩
  have hS11_card : S₁₁.card = 2 * e₃ := by rw [hS11_eq]; exact hM11_card_n
  -- `3 ^ (2 * e₃) < P.p` since `2 * P.p = 3 ^ (2 * e₃ + 1) - 1 = 3 * 3 ^ (2 * e₃) - 1`.
  have h2p_e3 : 2 * P.p = 3 ^ (2 * e₃ + 1) - 1 := h2p_eq
  have h3_2e_lt_p : 3 ^ (2 * e₃) < P.p := by
    have hpow : 3 ^ (2 * e₃ + 1) = 3 * 3 ^ (2 * e₃) := by rw [pow_succ, mul_comm]
    have hge : 1 < 3 ^ (2 * e₃) := one_lt_pow₀ (by decide : 1 < 3) (by omega)
    omega
  -- Part 1: `nthLargestPrimeFactor n 1 = P.p`.
  have hp_mem_n : P.p ∈ n.primeFactors := by
    refine (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨P.hp_prime, ?_⟩
    conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
    exact dvd_mul_right _ _
  have hmax_p : ∀ r ∈ n.primeFactors, r ≤ P.p := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ P.p * P.m ^ 2 := by
      rw [← alpha_one_hn_eq_dw5 P hα1]
      exact Nat.dvd_of_mem_primeFactors hr
    rcases hr_pr.dvd_mul.mp hr_dvd with hrp | hrm2
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hrp)
    · have hr_m : r ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hr_pr, hr_pr.dvd_of_dvd_pow hrm2⟩
      by_cases hr3 : r = 3
      · subst hr3
        exact le_trans (by decide : 3 ≤ 3 ^ 12) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h3_2e_lt_p.le)
      · have hr_er : r ∈ P.m.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hr3, hr_m⟩
        have he1 := hall_one r hr_er
        have hr_ne0 : r % 3 ≠ 0 := fun h0 ↦
          hr3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        by_cases h1 : r % 3 = 1
        · exact (lt_trans (hS11_lt_Q r (Finset.mem_filter.mpr ⟨hr_er, he1, h1⟩)) h3_2e_lt_p).le
        · have h2 : r % 3 = 2 := by omega
          have hr_S12 : r ∈ S₁₂ := Finset.mem_filter.mpr ⟨hr_er, he1, h2⟩
          have hM12_pos : 0 < M₁₂ :=
            Finset.prod_pos fun s hs ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
          have hr_le_M12 : r ≤ M₁₂ := Nat.le_of_dvd hM12_pos (Finset.dvd_prod_of_mem id hr_S12)
          exact le_trans hr_le_M12 (le_trans hM12_le
            (le_trans (Nat.pow_le_pow_right (by decide) (by omega : e₃ ≤ 2 * e₃)) h3_2e_lt_p.le))
  have hP1_eq : nthLargestPrimeFactor n 1 = P.p :=
    le_antisymm
      (hmax_p _ (Assumptions.Proofs.nthLargestPrimeFactor_one_mem_primeFactors ⟨P.p, hp_mem_n⟩))
      (le_nthLargestPrimeFactor_one_of_mem hp_mem_n)
  -- Part 3: `n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1)`.
  set M₁₁ : ℕ := ∏ r ∈ S₁₁, r
  have hm_eq : P.m = 3 ^ e₃ * M₁₁ * M₁₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have herase : P.m.primeFactors.erase 3 = S₁₁ ∪ S₁₂ := by
      ext r
      simp only [Finset.mem_union, S₁₁, S₁₂, Finset.mem_filter]
      constructor
      · intro hr
        have he1 := hall_one r hr
        have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)
        have hne0 : r % 3 ≠ 0 := fun h0 ↦
          (Finset.ne_of_mem_erase hr)
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        by_cases h1 : r % 3 = 1
        · exact Or.inl ⟨hr, he1, h1⟩
        · exact Or.inr ⟨hr, he1, by omega⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    have hdisj : Disjoint S₁₁ S₁₂ :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    rw [hfac, ← Finset.mul_prod_erase P.m.primeFactors _ h3m, herase, Finset.prod_union hdisj]
    have h1 : ∏ r ∈ S₁₁, r ^ P.m.factorization r = M₁₁ :=
      Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.mp hr).2.1, pow_one]
    have h2 : ∏ s ∈ S₁₂, s ^ P.m.factorization s = M₁₂ :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
    rw [h1, h2, mul_assoc]
  have hM11_le : M₁₁ ≤ 3 ^ (4 * e₃ ^ 2) := by
    calc
      M₁₁ = ∏ r ∈ S₁₁, r := rfl
      _ ≤ ∏ _r ∈ S₁₁, 3 ^ (2 * e₃) := Finset.prod_le_prod fun r hr ↦ (hS11_lt_Q r hr).le
      _ = (3 ^ (2 * e₃)) ^ S₁₁.card := Finset.prod_const _
      _ = 3 ^ (4 * e₃ ^ 2) := by rw [hS11_card, ← pow_mul]; congr 1; ring
  have hm_le : P.m ≤ 3 ^ (4 * e₃ ^ 2 + 2 * e₃) := by
    calc
      P.m = 3 ^ e₃ * M₁₁ * M₁₂ := hm_eq
      _ ≤ 3 ^ e₃ * 3 ^ (4 * e₃ ^ 2) * 3 ^ e₃ :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hM11_le) hM12_le
      _ = 3 ^ (4 * e₃ ^ 2 + 2 * e₃) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hp_lt : P.p < 3 ^ (2 * e₃ + 1) := by omega
  have hn_lt : n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1) := by
    calc
      n = P.p * P.m ^ 2 := alpha_one_hn_eq_dw5 P hα1
      _ < 3 ^ (2 * e₃ + 1) * (3 ^ (4 * e₃ ^ 2 + 2 * e₃)) ^ 2 :=
          Nat.mul_lt_mul_of_lt_of_le' hp_lt (Nat.pow_le_pow_left hm_le 2) (by positivity)
      _ = 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  -- Part 4: Under `OchemRaoUpdatedLowerBoundStmt`, `53 ≤ 2 * e₃ + 1`.
  have hOR_r0 : OchemRaoUpdatedLowerBoundStmt → 53 ≤ 2 * e₃ + 1 := by
    intro hORu
    have hn_gt : 10 ^ 2200 < n := (hORu n hodd hperf).1
    have he24 : 24 ≤ e₃ := by
      by_contra hle23
      have hexp : 8 * e₃ ^ 2 + 6 * e₃ + 1 ≤ 2 * 2200 := by nlinarith
      have h3_le : 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1) < 10 ^ 2200 :=
        three_pow_lt_ten_pow_of_le_two_mul_dw5 (by decide) hexp
      exact lt_irrefl _ (lt_trans hn_gt (lt_trans hn_lt h3_le))
    have hr₀_pr' : (2 * e₃ + 1).Prime := hr₀_pr
    have he_ne24 : e₃ ≠ 24 := by
      intro h24
      have : (49 : ℕ).Prime := by simpa only [h24] using hr₀_pr'
      exact absurd this (by norm_num)
    have he_ne25 : e₃ ≠ 25 := by
      intro h25
      have : (51 : ℕ).Prime := by simpa only [h25] using hr₀_pr'
      exact absurd this (by norm_num)
    omega
  exact ⟨hP1_eq, hM12_le, hS11_card, hn_lt, hOR_r0⟩

/-! ### Block 2 — Slice (i) Zero-Table Direct Baker Engine (`ℓ ≡ 1 mod 6 r₀`) & All-`θ` Finiteness -/

private theorem pow_ten_lt_pow_three_of_109_dw5 {A B : ℕ} (hA : 0 < A) (h : 109 * A ≤ 52 * B) :
    (10 : ℝ) ^ A < (3 : ℝ) ^ B := by
  have hbase : (10 : ℝ) ^ 52 < (3 : ℝ) ^ 109 := by norm_num
  have h52 : ((10 : ℝ) ^ A) ^ 52 < ((3 : ℝ) ^ B) ^ 52 := by
    calc
      ((10 : ℝ) ^ A) ^ 52 = ((10 : ℝ) ^ 52) ^ A := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ < ((3 : ℝ) ^ 109) ^ A := pow_lt_pow_left₀ hbase (by positivity) hA.ne'
      _ = (3 : ℝ) ^ (109 * A) := by rw [← pow_mul]
      _ ≤ (3 : ℝ) ^ (52 * B) := pow_le_pow_right₀ (by norm_num) h
      _ = ((3 : ℝ) ^ B) ^ 52 := by rw [← pow_mul, mul_comm]
  exact lt_of_pow_lt_pow_left₀ 52 (by positivity) h52

private theorem radical_four_three_pow_sv2_le_dw5 {r₀ s v : ℕ}
    (hs : 0 < s) (hv : 0 < v) :
    radical (1 * 3 ^ r₀ * (4 * (s * v ^ 2))) ≤ 6 * (s * v) := by
  have hM_ne : 1 * 3 ^ r₀ * (4 * (s * v ^ 2)) ≠ 0 := by positivity
  have hB_pos : 0 < 6 * (s * v) := by positivity
  have hsub : (1 * 3 ^ r₀ * (4 * (s * v ^ 2))).primeFactors ⊆ (6 * (s * v)).primeFactors := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 1 * 3 ^ r₀ * (4 * (s * v ^ 2)) := Nat.dvd_of_mem_primeFactors hq
    refine (Nat.mem_primeFactors_of_ne_zero hB_pos.ne').mpr ⟨hq_pr, ?_⟩
    rw [one_mul] at hq_dvd
    rcases hq_pr.dvd_mul.mp hq_dvd with h3 | h4sv
    · have hq3 : q ∣ 3 := hq_pr.dvd_of_dvd_pow h3
      exact dvd_mul_of_dvd_left (dvd_trans hq3 (by decide : 3 ∣ 6)) _
    · rcases hq_pr.dvd_mul.mp h4sv with h4 | hsv
      · have hq2 : q ∣ 2 := hq_pr.dvd_of_dvd_pow (by simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using h4)
        exact dvd_mul_of_dvd_left (dvd_trans hq2 (by decide : 2 ∣ 6)) _
      · rcases hq_pr.dvd_mul.mp hsv with hs_d | hv2
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hs_d v) 6
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hq_pr.dvd_of_dvd_pow hv2) s) 6
  have hrad_le : radical (1 * 3 ^ r₀ * (4 * (s * v ^ 2))) ≤ radical (6 * (s * v)) := by
    unfold radical
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun q hq _ ↦
      (Nat.prime_of_mem_primeFactors hq).one_le
  exact le_trans hrad_le (Nat.le_of_dvd hB_pos (radical_dvd_self hB_pos.ne').1)

private theorem omega_four_three_pow_sv2_le_dw5 {r₀ s v : ℕ} (hs : 0 < s) (hv : 0 < v) :
    omega (1 * 3 ^ r₀ * (4 * (s * v ^ 2))) ≤ 2 + omega (s * v) := by
  have hsub : (1 * 3 ^ r₀ * (4 * (s * v ^ 2))).primeFactors ⊆
      insert 2 (insert 3 (s * v).primeFactors) := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 1 * 3 ^ r₀ * (4 * (s * v ^ 2)) := Nat.dvd_of_mem_primeFactors hq
    rw [one_mul] at hq_dvd
    simp only [Finset.mem_insert]
    rcases hq_pr.dvd_mul.mp hq_dvd with h3 | h4sv
    · right; left
      exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_three).mp (hq_pr.dvd_of_dvd_pow h3)
    · rcases hq_pr.dvd_mul.mp h4sv with h4 | hsv
      · left
        have hq2 : q ∣ 2 := hq_pr.dvd_of_dvd_pow (by simpa only [show (4 : ℕ) = 2 ^ 2 by decide] using h4)
        exact (Nat.prime_dvd_prime_iff_eq hq_pr Nat.prime_two).mp hq2
      · right; right
        refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hs.ne' hv.ne')).mpr ⟨hq_pr, ?_⟩
        rcases hq_pr.dvd_mul.mp hsv with hs_d | hv2
        · exact dvd_mul_of_dvd_left hs_d v
        · exact dvd_mul_of_dvd_right (hq_pr.dvd_of_dvd_pow hv2) s
  calc
    omega (1 * 3 ^ r₀ * (4 * (s * v ^ 2)))
      ≤ (insert 2 (insert 3 (s * v).primeFactors)).card := Finset.card_le_card hsub
    _ ≤ (insert 3 (s * v).primeFactors).card + 1 := Finset.card_insert_le _ _
    _ ≤ (s * v).primeFactors.card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ = 2 + omega (s * v) := by unfold omega; omega

/-- **[Block 2 — Theorem 2.1 (Pure-`ℕ` `6 * r₀` Repunit Congruence Engine)]**:
For any odd prime `r₀ ≥ 5` and positive odd `s, v` satisfying `4 * (s * v ^ 2) = 3 ^ r₀ + 1`:
1. Every prime `ℓ ∣ s * v` satisfies `ℓ % (6 * r₀) = 1` and `6 * r₀ < ℓ`;
2. `(6 * r₀) ^ omega (s * v) < s * v` (zero-table exponential separation of `ω(s * v)`!). -/
theorem repunit_prime_dvd_sv_mod_six_r0
    {r₀ s v : ℕ} (hr₀ : r₀.Prime) (hr₀5 : 5 ≤ r₀)
    (hs : 0 < s) (hv : 0 < v) (hsv_odd : Odd (s * v))
    (heq : 4 * (s * v ^ 2) = 3 ^ r₀ + 1) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ s * v → ℓ % (6 * r₀) = 1 ∧ 6 * r₀ < ℓ) ∧
    (6 * r₀) ^ omega (s * v) < s * v := by
  have hprime_mod : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ s * v → ℓ % (6 * r₀) = 1 ∧ 6 * r₀ < ℓ := by
    intro ℓ hℓ hℓ_dvd_sv
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_dw5 hsv_odd hℓ_dvd_sv
    have hℓ_ne2 : ℓ ≠ 2 := by rcases hℓ_odd with ⟨t, ht⟩; omega
    have hℓ_dvd_sum : ℓ ∣ 3 ^ r₀ + 1 := by
      rw [← heq]
      have hd1 : s * v ∣ s * v ^ 2 := ⟨v, by ring⟩
      exact dvd_trans hℓ_dvd_sv (dvd_trans hd1 (dvd_mul_left _ 4))
    have hℓ_ne3 : ℓ ≠ 3 := by
      intro h3
      subst h3
      have h3_dvd1 : 3 ∣ 1 :=
        (Nat.dvd_add_right (dvd_pow_self 3 (by omega : r₀ ≠ 0))).mp hℓ_dvd_sum
      exact Nat.prime_three.not_dvd_one h3_dvd1
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have h3_pow : (3 : ZMod ℓ) ^ r₀ = -1 := by
      have hcast : ((3 ^ r₀ + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ_dvd_sum
      push_cast at hcast
      exact eq_neg_of_add_eq_zero_left hcast
    have h3_ne0 : (3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have hℓ3 : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp (by simpa using h0)
      exact hℓ_ne3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp hℓ3)
    have h2_ne0 : (2 : ZMod ℓ) ≠ 0 := by
      intro h0
      have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
      exact hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2)
    -- Step 1: `2 * r₀ ∣ ℓ - 1` via `orderOf (3 : (ZMod ℓ)ˣ) = 2 * r₀`.
    let u3 : (ZMod ℓ)ˣ := Units.mk0 (3 : ZMod ℓ) h3_ne0
    have hu3_2r : u3 ^ (2 * r₀) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u3, Units.val_mk0]
      rw [mul_comm, pow_mul, h3_pow]
      norm_num
    have hu3_r_ne1 : u3 ^ r₀ ≠ 1 := by
      intro h1
      have hval : (3 : ZMod ℓ) ^ r₀ = 1 := by
        have := congrArg Units.val h1
        simpa [u3] using this
      rw [h3_pow] at hval
      have h2zero : (2 : ZMod ℓ) = 0 := by linear_combination -hval
      exact h2_ne0 h2zero
    have hu3_2_ne1 : u3 ^ 2 ≠ 1 := by
      intro h1
      have hval : (3 : ZMod ℓ) ^ 2 = 1 := by
        have := congrArg Units.val h1
        simpa [u3] using this
      have h8 : ((8 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        linear_combination hval
      have hℓ8 : ℓ ∣ 2 ^ 3 := by
        simpa only [show (2 ^ 3 : ℕ) = 8 by decide] using (ZMod.natCast_eq_zero_iff 8 ℓ).mp h8
      exact hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp (hℓ.dvd_of_dvd_pow hℓ8))
    have hord_dvd : orderOf u3 ∣ 2 * r₀ := orderOf_dvd_of_pow_eq_one hu3_2r
    have hord_eq : orderOf u3 = 2 * r₀ := by
      have h2_dvd : 2 ∣ orderOf u3 := by
        by_contra h2nd
        have hcop2 : Nat.Coprime (orderOf u3) 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2nd).symm
        have hd_r : orderOf u3 ∣ r₀ := hcop2.dvd_of_dvd_mul_left hord_dvd
        exact hu3_r_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd_r)
      have hr_dvd : r₀ ∣ orderOf u3 := by
        by_contra hrnd
        have hcopr : Nat.Coprime (orderOf u3) r₀ := (hr₀.coprime_iff_not_dvd.mpr hrnd).symm
        have hd_2 : orderOf u3 ∣ 2 := hcopr.dvd_of_dvd_mul_right hord_dvd
        exact hu3_2_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd_2)
      have hcop2r : Nat.Coprime 2 r₀ :=
        Nat.prime_two.coprime_iff_not_dvd.mpr fun h2r ↦ by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr₀).mp h2r; omega
      exact Nat.dvd_antisymm hord_dvd (hcop2r.mul_dvd_of_dvd_of_dvd h2_dvd hr_dvd)
    have h2r_dvd : 2 * r₀ ∣ ℓ - 1 := by
      have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
      have hd := orderOf_dvd_card (x := u3)
      rwa [hord_eq, hcard] at hd
    -- Step 2: `3 ∣ ℓ - 1` via explicit cube root of unity `w = (-1 + 3 * 3 ^ k) / 2` in `ZMod ℓ`.
    have hr₀_odd : Odd r₀ := hr₀.odd_of_ne_two (by omega)
    rcases hr₀_odd with ⟨k, hk⟩
    let x : ZMod ℓ := (3 : ZMod ℓ) ^ k
    have h3x2 : (3 : ZMod ℓ) * x ^ 2 = -1 := by
      dsimp only [x]
      rw [← pow_mul, ← pow_succ', show k * 2 + 1 = r₀ by omega]
      exact h3_pow
    let w : ZMod ℓ := (-1 + 3 * x) * (2 : ZMod ℓ)⁻¹
    have hw_quad : w ^ 2 + w + 1 = 0 := by
      have h4 : (4 : ZMod ℓ) * (w ^ 2 + w + 1) = 0 := by
        have h2inv : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := mul_inv_cancel₀ h2_ne0
        have h2w : (2 : ZMod ℓ) * w = -1 + 3 * x := by
          dsimp only [w]
          calc
            (2 : ZMod ℓ) * ((-1 + 3 * x) * (2 : ZMod ℓ)⁻¹)
              = (-1 + 3 * x) * ((2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹) := by ring
            _ = -1 + 3 * x := by rw [h2inv, mul_one]
        calc
          (4 : ZMod ℓ) * (w ^ 2 + w + 1)
            = ((2 : ZMod ℓ) * w) ^ 2 + 2 * ((2 : ZMod ℓ) * w) + 4 := by ring
          _ = (-1 + 3 * x) ^ 2 + 2 * (-1 + 3 * x) + 4 := by rw [h2w]
          _ = 3 + 3 * ((3 : ZMod ℓ) * x ^ 2) := by ring
          _ = 3 + 3 * (-1) := by rw [h3x2]
          _ = 0 := by ring
      have h4_ne0 : (4 : ZMod ℓ) ≠ 0 := by
        have : (4 : ZMod ℓ) = (2 : ZMod ℓ) * (2 : ZMod ℓ) := by norm_num
        rw [this]
        exact mul_ne_zero h2_ne0 h2_ne0
      exact (mul_eq_zero.mp h4).resolve_left h4_ne0
    have hw_ne0 : w ≠ 0 := by
      intro h0
      rw [h0] at hw_quad
      norm_num at hw_quad
    have hw_ne1 : w ≠ 1 := by
      intro h1
      rw [h1] at hw_quad
      have h3z : (3 : ZMod ℓ) = 0 := by linear_combination hw_quad
      exact h3_ne0 h3z
    have hw3 : w ^ 3 = 1 := by
      have hsub : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      rw [hw_quad, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    let uw : (ZMod ℓ)ˣ := Units.mk0 w hw_ne0
    have huw3 : uw ^ 3 = 1 := by ext; simpa [uw] using hw3
    have huw_ne1 : uw ≠ 1 := fun h1 ↦ hw_ne1 (by have := congrArg Units.val h1; simpa [uw] using this)
    have hord_w : orderOf uw = 3 := by
      rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one huw3) with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) huw_ne1
      · exact h3
    have h3_dvd : 3 ∣ ℓ - 1 := by
      have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]
      have hd := orderOf_dvd_card (x := uw)
      rwa [hord_w, hcard] at hd
    -- Step 3: Combine `3 ∣ ℓ - 1` and `2 * r₀ ∣ ℓ - 1` since `Nat.Coprime 3 (2 * r₀)`.
    have hcop3 : Nat.Coprime 3 (2 * r₀) := by
      refine Nat.Coprime.mul_right (by decide : Nat.Coprime 3 2) ?_
      exact Nat.prime_three.coprime_iff_not_dvd.mpr fun h3r ↦ by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr₀).mp h3r; omega
    have h6r_dvd : 6 * r₀ ∣ ℓ - 1 := by
      rw [show 6 * r₀ = 3 * (2 * r₀) by ring]
      exact hcop3.mul_dvd_of_dvd_of_dvd h3_dvd h2r_dvd
    have hℓ_gt : 6 * r₀ < ℓ := by
      have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hℓ.one_lt) h6r_dvd
      have hℓ2 := hℓ.two_le
      omega
    rcases h6r_dvd with ⟨t, ht⟩
    have hℓ_eq : ℓ = 6 * r₀ * t + 1 := by
      have hℓ2 := hℓ.two_le
      omega
    refine ⟨?_, hℓ_gt⟩
    rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 6 * r₀)]
  -- Deduce `(6 * r₀) ^ omega (s * v) < s * v`.
  have hsv_gt1 : 1 < s * v := by
    by_contra hle
    have hsv1 : s * v = 1 := by nlinarith
    have hs1 : s = 1 := (mul_eq_one.mp hsv1).1
    have hv1 : v = 1 := (mul_eq_one.mp hsv1).2
    rw [hs1, hv1] at heq
    have h35 : 3 ^ 5 ≤ 3 ^ r₀ := Nat.pow_le_pow_right (by decide) hr₀5
    have h243 : 3 ^ 5 = 243 := by decide
    omega
  have hne : (s * v).primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hsv_gt1
  rcases hne with ⟨ℓ₀, hℓ₀⟩
  have hprod_lt : (6 * r₀) ^ omega (s * v) < radical (s * v) := by
    unfold omega radical
    rw [← Finset.prod_const]
    have hL : ∏ _x ∈ (s * v).primeFactors, (6 * r₀) =
        (6 * r₀) * ∏ _x ∈ (s * v).primeFactors.erase ℓ₀, (6 * r₀) :=
      (Finset.mul_prod_erase _ _ hℓ₀).symm
    have hR : ∏ x ∈ (s * v).primeFactors, x = ℓ₀ * ∏ x ∈ (s * v).primeFactors.erase ℓ₀, x :=
      (Finset.mul_prod_erase _ _ hℓ₀).symm
    rw [hL, hR]
    refine Nat.mul_lt_mul_of_lt_of_le'
      (hprime_mod ℓ₀ (Nat.prime_of_mem_primeFactors hℓ₀) (Nat.dvd_of_mem_primeFactors hℓ₀)).2
      (Finset.prod_le_prod fun ℓ hℓ ↦
        (hprime_mod ℓ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hℓ))
          (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hℓ))).2.le)
      (Finset.prod_pos fun _ _ ↦ by omega)
  have hrad_le : radical (s * v) ≤ s * v :=
    Nat.le_of_dvd (mul_pos hs hv) (radical_dvd_self (mul_pos hs hv).ne').1
  exact ⟨hprime_mod, lt_of_lt_of_le hprod_lt hrad_le⟩

/-- **[Block 2 — Theorem 2.2 (Zero-Table Direct Baker × Ochem–Zelinsky Crush of Slice (i))]**:
Under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`) and `BakerExplicitABC` (`C > 0`),
using pure integer `ε = 1 / 24` and `24 ^ 8 < 6 * r₀` (ZERO prime table, ZERO `Real.log`,
ZERO `rpow`), derives the sharp polynomial pinch `(c : ℝ) ^ 10 < 10 ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14`
and directly proves `→ False` across ALL 4 regimes:
1. `P.s ^ 10 ≤ P.p ^ 7 ∧ C ≤ 10 ^ (26 * 10 ^ 6)`;
2. `P.s ^ 3 ≤ P.p ^ 2 ∧ C ≤ 10 ^ (241 * 10 ^ 6)`;
3. `C ≤ 6 / 5 ∧ P.s ≤ 10 ^ (778 * 10 ^ 7)`;
4. `P.s = 1 ∧ C ≤ 10 ^ (455 * 10 ^ 7)`. -/
theorem slice_i_zero_table_baker_oz_impossibilities
    (C : ℝ) (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (h3m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (hOZ : 23 * 10 ^ 9 ≤ n.factorization 3)
    (hregime :
      (P.s ^ 10 ≤ P.p ^ 7 ∧ C ≤ (10 : ℝ) ^ (26 * 10 ^ 6)) ∨
      (P.s ^ 3 ≤ P.p ^ 2 ∧ C ≤ (10 : ℝ) ^ (241 * 10 ^ 6)) ∨
      (C ≤ 6 / 5 ∧ P.s ≤ 10 ^ (778 * 10 ^ 7)) ∨
      (P.s = 1 ∧ C ≤ (10 : ℝ) ^ (455 * 10 ^ 7))) : False := by
  set e₃ : ℕ := P.m.factorization 3
  set r₀ : ℕ := 2 * e₃ + 1
  obtain ⟨_, _, _, he₃_ge6, hr₀_pr, _, h2p_eq, h4h_eq, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * e₃ := by
    conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
    rw [Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      P.hp_prime.factorization, Finsupp.single_eq_of_ne h3_ne_p, zero_add]
  have hr₀_oz : 23 * 10 ^ 9 + 1 ≤ r₀ := by dsimp only [r₀]; omega
  have hsv_odd : Odd (P.s * P.v) := by
    have hdvd : P.s * P.v ∣ P.m := ⟨P.u, by change P.s * P.u * P.v = P.s * P.v * P.u; ring⟩
    exact odd_of_dvd_odd_dw5 hm_odd hdvd
  have h6r_pow : (6 * r₀) ^ omega (P.s * P.v) < P.s * P.v :=
    (repunit_prime_dvd_sv_mod_six_r0 hr₀_pr (by omega) P.hs_pos P.hv_pos hsv_odd h4h_eq).2
  -- Step 1: Apply Baker at `ε = 1 / 24` to `1 + 3 ^ r₀ = 4 * (P.s * P.v ^ 2)`.
  set c : ℕ := 4 * (P.s * P.v ^ 2)
  have hc_eq : 1 + 3 ^ r₀ = c := by
    have h4 : c = 3 ^ r₀ + 1 := h4h_eq
    omega
  have hc_pos : 0 < c := mul_pos (by decide) (mul_pos P.hs_pos (pow_pos P.hv_pos 2))
  have hrad_le : radical (1 * 3 ^ r₀ * c) ≤ 6 * (P.s * P.v) :=
    radical_four_three_pow_sv2_le_dw5 P.hs_pos P.hv_pos
  have hω_le : omega (1 * 3 ^ r₀ * c) ≤ 2 + omega (P.s * P.v) :=
    omega_four_three_pow_sv2_le_dw5 P.hs_pos P.hv_pos
  have habc := hBaker (1 / 24 : ℝ) (by norm_num) 1 (3 ^ r₀) c (by decide) (by positivity)
    hc_eq (Nat.coprime_one_left _)
  have h24_zpow : ((1 / 24 : ℝ) ^ (-(omega (1 * 3 ^ r₀ * c) : ℤ))) ≤
      (24 : ℝ) ^ 2 * (24 : ℝ) ^ omega (P.s * P.v) := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hω_le
  have hrad_r : (radical (1 * 3 ^ r₀ * c) : ℝ) ≤ 6 * ((P.s * P.v : ℕ) : ℝ) := by
    exact_mod_cast hrad_le
  have habc' : (c : ℝ) < C * ((24 : ℝ) ^ 2 * (24 : ℝ) ^ omega (P.s * P.v)) *
      (6 * ((P.s * P.v : ℕ) : ℝ)) ^ ((25 : ℝ) / 24) := by
    have h1 : 1 + (1 : ℝ) / 24 = (25 : ℝ) / 24 := by norm_num
    rw [h1] at habc
    refine lt_of_lt_of_le habc ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left h24_zpow hC.le) ?_ (by positivity) (by positivity)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num)
  -- Step 2: Raise to 24th power and absorb `((24^8)^ω(sv))^3 < (s * v)^3` using `24^8 < 6 * r₀`!
  have h24_8_lt : 24 ^ 8 ≤ 6 * r₀ := by
    have h24 : (24 : ℕ) ^ 8 = 110075314176 := by norm_num
    omega
  have h24_pow24 : ((24 : ℝ) ^ omega (P.s * P.v)) ^ 24 ≤ ((P.s * P.v : ℕ) : ℝ) ^ 3 := by
    have hnat : ((24 ^ 8) ^ omega (P.s * P.v)) ^ 3 ≤ (P.s * P.v) ^ 3 :=
      Nat.pow_le_pow_left (le_trans (Nat.pow_le_pow_left h24_8_lt _) h6r_pow.le) 3
    have hcast : ((((24 ^ 8) ^ omega (P.s * P.v)) ^ 3 : ℕ) : ℝ) ≤ (((P.s * P.v) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simp only [Nat.cast_pow, Nat.cast_ofNat] at hcast
    calc
      ((24 : ℝ) ^ omega (P.s * P.v)) ^ 24
        = (((24 : ℝ) ^ 8) ^ omega (P.s * P.v)) ^ 3 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ ((P.s * P.v : ℕ) : ℝ) ^ 3 := hcast
  have hc24 : (c : ℝ) ^ 24 < C ^ 24 * (24 : ℝ) ^ 48 * (6 : ℝ) ^ 25 * ((P.s * P.v : ℕ) : ℝ) ^ 28 := by
    have hpow := pow_lt_pow_left₀ habc' (by positivity) (by decide : 24 ≠ 0)
    have hrpow24 : ((6 * ((P.s * P.v : ℕ) : ℝ)) ^ ((25 : ℝ) / 24)) ^ (24 : ℕ) =
        (6 * ((P.s * P.v : ℕ) : ℝ)) ^ 25 := by
      rw [← Real.rpow_natCast _ 24, ← Real.rpow_mul (by positivity)]
      have hexp : ((25 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((25 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    calc
      (c : ℝ) ^ 24
        < (C * ((24 : ℝ) ^ 2 * (24 : ℝ) ^ omega (P.s * P.v)) *
            (6 * ((P.s * P.v : ℕ) : ℝ)) ^ ((25 : ℝ) / 24)) ^ 24 := hpow
      _ = C ^ 24 * ((24 : ℝ) ^ 2) ^ 24 * ((24 : ℝ) ^ omega (P.s * P.v)) ^ 24 *
            ((6 * ((P.s * P.v : ℕ) : ℝ)) ^ ((25 : ℝ) / 24)) ^ 24 := by ring
      _ = C ^ 24 * (24 : ℝ) ^ 48 * ((24 : ℝ) ^ omega (P.s * P.v)) ^ 24 *
            (6 * ((P.s * P.v : ℕ) : ℝ)) ^ 25 := by rw [← pow_mul, hrpow24]
      _ ≤ C ^ 24 * (24 : ℝ) ^ 48 * ((P.s * P.v : ℕ) : ℝ) ^ 3 *
            (6 * ((P.s * P.v : ℕ) : ℝ)) ^ 25 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h24_pow24 (by positivity)) (by positivity)
      _ = C ^ 24 * (24 : ℝ) ^ 48 * (6 : ℝ) ^ 25 * ((P.s * P.v : ℕ) : ℝ) ^ 28 := by ring
  -- Step 3: Substitute `4 * (s * v)^2 = s * c` and cancel `c^14` to get `c^10 < 10^78 * C^24 * s^14`.
  have hsv_sq : ((P.s * P.v : ℕ) : ℝ) ^ 2 = (P.s : ℝ) * (c : ℝ) / 4 := by
    have hnat : 4 * (P.s * P.v) ^ 2 = P.s * c := by dsimp only [c]; ring
    have hcast : ((4 * (P.s * P.v) ^ 2 : ℕ) : ℝ) = ((P.s * c : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast ⊢
    linarith
  have hconst78 : (24 : ℝ) ^ 48 * (6 : ℝ) ^ 25 / (4 : ℝ) ^ 14 ≤ (10 : ℝ) ^ 78 := by norm_num
  have hmaster : (c : ℝ) ^ 10 < (10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14 := by
    have hmul : (c : ℝ) ^ 10 * (c : ℝ) ^ 14 <
        ((10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14) * (c : ℝ) ^ 14 := by
      have hsv28 : ((P.s * P.v : ℕ) : ℝ) ^ 28 =
          (P.s : ℝ) ^ 14 * (c : ℝ) ^ 14 / (4 : ℝ) ^ 14 := by
        calc
          ((P.s * P.v : ℕ) : ℝ) ^ 28 = (((P.s * P.v : ℕ) : ℝ) ^ 2) ^ 14 := by rw [← pow_mul]
          _ = ((P.s : ℝ) * (c : ℝ) / 4) ^ 14 := by rw [hsv_sq]
          _ = (P.s : ℝ) ^ 14 * (c : ℝ) ^ 14 / (4 : ℝ) ^ 14 := by ring
      calc
        (c : ℝ) ^ 10 * (c : ℝ) ^ 14 = (c : ℝ) ^ 24 := by rw [← pow_add]
        _ < C ^ 24 * (24 : ℝ) ^ 48 * (6 : ℝ) ^ 25 * ((P.s * P.v : ℕ) : ℝ) ^ 28 := hc24
        _ = ((24 : ℝ) ^ 48 * (6 : ℝ) ^ 25 / (4 : ℝ) ^ 14) * C ^ 24 * (P.s : ℝ) ^ 14 *
              (c : ℝ) ^ 14 := by rw [hsv28]; ring
        _ ≤ ((10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14) * (c : ℝ) ^ 14 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst78 (by positivity))
                (by positivity)) (by positivity)
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  -- Step 4: Lower bound `10 ^ L₀ < c` with `L₀ = 10972477048` from `r₀ ≥ 23 * 10 ^ 9 + 1`.
  set L₀ : ℕ := 10972477048
  have hc_gt_L0 : (10 : ℝ) ^ L₀ < (c : ℝ) := by
    have h3_lt_c : (3 : ℝ) ^ r₀ < (c : ℝ) := by
      have hnat : 3 ^ r₀ < c := by omega
      exact_mod_cast hnat
    exact lt_trans (pow_ten_lt_pow_three_of_109_dw5 (by decide) (by dsimp only [L₀]; omega)) h3_lt_c
  have hp_lt_c : (P.p : ℝ) < (c : ℝ) := by
    have hnat : P.p < c := by
      have h2p : 2 * P.p = 3 ^ r₀ - 1 := h2p_eq
      omega
    exact_mod_cast hnat
  -- Step 5: Kill all 4 regimes cleanly via pure exponent comparisons.
  rcases hregime with ⟨hs10, hC26⟩ | ⟨hs3, hC241⟩ | ⟨hC65, hs_ub⟩ | ⟨hs1, hC455⟩
  · -- Regime 1: `P.s ^ 10 ≤ P.p ^ 7 ∧ C ≤ 10 ^ (26 * 10 ^ 6)`.
    have hs10_r : (P.s : ℝ) ^ 10 ≤ (c : ℝ) ^ 7 := by
      have h1 : (P.s : ℝ) ^ 10 ≤ (P.p : ℝ) ^ 7 := by exact_mod_cast hs10
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_lt_c.le 7)
    have h5 := pow_lt_pow_left₀ hmaster (by positivity) (by decide : 5 ≠ 0)
    have hc_lt : (c : ℝ) < (10 : ℝ) ^ (390 + 120 * (26 * 10 ^ 6)) := by
      have hmul : (c : ℝ) * (c : ℝ) ^ 49 <
          (10 : ℝ) ^ (390 + 120 * (26 * 10 ^ 6)) * (c : ℝ) ^ 49 := by
        calc
          (c : ℝ) * (c : ℝ) ^ 49 = ((c : ℝ) ^ 10) ^ 5 := by rw [← pow_mul, ← pow_succ']
          _ < ((10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14) ^ 5 := h5
          _ = (10 : ℝ) ^ 390 * C ^ 120 * ((P.s : ℝ) ^ 10) ^ 7 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          _ ≤ (10 : ℝ) ^ 390 * ((10 : ℝ) ^ (26 * 10 ^ 6)) ^ 120 * ((c : ℝ) ^ 7) ^ 7 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hC26 120) (by positivity))
                (pow_le_pow_left₀ (by positivity) hs10_r 7) (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (390 + 120 * (26 * 10 ^ 6)) * (c : ℝ) ^ 49 := by
              rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (26 * 10 ^ 6) 120]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hcontra : (10 : ℝ) ^ (390 + 120 * (26 * 10 ^ 6)) < (10 : ℝ) ^ L₀ :=
      pow_lt_pow_right₀ (by norm_num) (by dsimp only [L₀]; decide)
    exact lt_irrefl _ (lt_trans hc_gt_L0 (lt_trans hc_lt hcontra))
  · -- Regime 2: `P.s ^ 3 ≤ P.p ^ 2 ∧ C ≤ 10 ^ (241 * 10 ^ 6)`.
    have hs3_r : (P.s : ℝ) ^ 3 ≤ (c : ℝ) ^ 2 := by
      have h1 : (P.s : ℝ) ^ 3 ≤ (P.p : ℝ) ^ 2 := by exact_mod_cast hs3
      exact le_trans h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) hp_lt_c.le 2)
    have h3 := pow_lt_pow_left₀ hmaster (by positivity) (by decide : 3 ≠ 0)
    have hc2_lt : (c : ℝ) ^ 2 < (10 : ℝ) ^ (234 + 72 * (241 * 10 ^ 6)) := by
      have hmul : (c : ℝ) ^ 2 * (c : ℝ) ^ 28 <
          (10 : ℝ) ^ (234 + 72 * (241 * 10 ^ 6)) * (c : ℝ) ^ 28 := by
        calc
          (c : ℝ) ^ 2 * (c : ℝ) ^ 28 = ((c : ℝ) ^ 10) ^ 3 := by rw [← pow_mul, ← pow_add]
          _ < ((10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14) ^ 3 := h3
          _ = (10 : ℝ) ^ 234 * C ^ 72 * ((P.s : ℝ) ^ 3) ^ 14 := by ring
          _ ≤ (10 : ℝ) ^ 234 * ((10 : ℝ) ^ (241 * 10 ^ 6)) ^ 72 * ((c : ℝ) ^ 2) ^ 14 :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hC241 72) (by positivity))
                (pow_le_pow_left₀ (by positivity) hs3_r 14) (by positivity) (by positivity)
          _ = (10 : ℝ) ^ (234 + 72 * (241 * 10 ^ 6)) * (c : ℝ) ^ 28 := by
              rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm (241 * 10 ^ 6) 72]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hc2_gt : (10 : ℝ) ^ (2 * L₀) < (c : ℝ) ^ 2 := by
      rw [mul_comm, pow_mul]
      exact pow_lt_pow_left₀ hc_gt_L0 (by positivity) (by decide)
    have hcontra : (10 : ℝ) ^ (234 + 72 * (241 * 10 ^ 6)) < (10 : ℝ) ^ (2 * L₀) :=
      pow_lt_pow_right₀ (by norm_num) (by dsimp only [L₀]; decide)
    exact lt_irrefl _ (lt_trans hc2_gt (lt_trans hc2_lt hcontra))
  · -- Regime 3: `C ≤ 6 / 5 ∧ P.s ≤ 10 ^ (778 * 10 ^ 7)`.
    have h65 : (6 / 5 : ℝ) ^ 24 ≤ (10 : ℝ) ^ 2 := by norm_num
    have hs_r : (P.s : ℝ) ≤ (10 : ℝ) ^ (778 * 10 ^ 7) := by
      have hcast : (P.s : ℝ) ≤ ((10 ^ (778 * 10 ^ 7) : ℕ) : ℝ) := Nat.cast_le.mpr hs_ub
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hc10_lt : (c : ℝ) ^ 10 < (10 : ℝ) ^ (80 + 14 * (778 * 10 ^ 7)) := by
      calc
        (c : ℝ) ^ 10 < (10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14 := hmaster
        _ ≤ (10 : ℝ) ^ 78 * (6 / 5 : ℝ) ^ 24 * ((10 : ℝ) ^ (778 * 10 ^ 7)) ^ 14 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hC65 24) (by positivity))
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hs_r 14) (by positivity) (by positivity)
        _ ≤ (10 : ℝ) ^ 78 * (10 : ℝ) ^ 2 * ((10 : ℝ) ^ (778 * 10 ^ 7)) ^ 14 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h65 (by positivity)) (by positivity)
        _ = (10 : ℝ) ^ (80 + 14 * (778 * 10 ^ 7)) := by
            rw [← pow_add, ← pow_mul, ← pow_add, mul_comm (778 * 10 ^ 7) 14]
    have hc10_gt : (10 : ℝ) ^ (10 * L₀) < (c : ℝ) ^ 10 := by
      rw [mul_comm, pow_mul]
      exact pow_lt_pow_left₀ hc_gt_L0 (by positivity) (by decide)
    have hcontra : (10 : ℝ) ^ (80 + 14 * (778 * 10 ^ 7)) < (10 : ℝ) ^ (10 * L₀) :=
      pow_lt_pow_right₀ (by norm_num) (by dsimp only [L₀]; decide)
    exact lt_irrefl _ (lt_trans hc10_gt (lt_trans hc10_lt hcontra))
  · -- Regime 4: `P.s = 1 ∧ C ≤ 10 ^ (455 * 10 ^ 7)`.
    have hs1_r : (P.s : ℝ) = 1 := by exact_mod_cast hs1
    have hc10_lt : (c : ℝ) ^ 10 < (10 : ℝ) ^ (78 + 24 * (455 * 10 ^ 7)) := by
      calc
        (c : ℝ) ^ 10 < (10 : ℝ) ^ 78 * C ^ 24 * (P.s : ℝ) ^ 14 := hmaster
        _ = (10 : ℝ) ^ 78 * C ^ 24 := by rw [hs1_r, one_pow, mul_one]
        _ ≤ (10 : ℝ) ^ 78 * ((10 : ℝ) ^ (455 * 10 ^ 7)) ^ 24 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC.le hC455 24) (by positivity)
        _ = (10 : ℝ) ^ (78 + 24 * (455 * 10 ^ 7)) := by
            rw [← pow_mul, ← pow_add, mul_comm (455 * 10 ^ 7) 24]
    have hc10_gt : (10 : ℝ) ^ (10 * L₀) < (c : ℝ) ^ 10 := by
      rw [mul_comm, pow_mul]
      exact pow_lt_pow_left₀ hc_gt_L0 (by positivity) (by decide)
    have hcontra : (10 : ℝ) ^ (78 + 24 * (455 * 10 ^ 7)) < (10 : ℝ) ^ (10 * L₀) :=
      pow_lt_pow_right₀ (by norm_num) (by dsimp only [L₀]; decide)
    exact lt_irrefl _ (lt_trans hc10_gt (lt_trans hc10_lt hcontra))

/-- **[Block 2 — Theorem 2.3 (Zero-OZ All-`θ < 1` Finiteness of Slice (i) under `BakerExplicitABC`)]**:
Under `BakerExplicitABCStmt` ALONE (ZERO Ochem–Zelinsky!), for ANY real `θ < 1`, there exists
an explicit bound `B : ℕ` such that EVERY Slice (i) (`q₀ = 3`) Exact Tier C OPN with
`(P.s : ℝ) ≤ (P.p : ℝ) ^ θ` satisfies `n ≤ B` (hence FINITE!). -/
theorem slice_i_zero_oz_all_theta_finite_of_baker
    (hBaker : BakerExplicitABCStmt) (θ : ℝ) (hθ : θ < 1) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → 3 ∈ P.m.primeFactors →
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        (P.s : ℝ) ≤ (P.p : ℝ) ^ θ → n ≤ B := by
  rcases hBaker with ⟨C, hC, hB⟩
  set θ' : ℝ := max 0 θ
  have hθ'_nn : 0 ≤ θ' := le_max_left 0 θ
  have hθ'_lt1 : θ' < 1 := max_lt (by norm_num) hθ
  have hgap_pos : 0 < 1 - θ' := sub_pos.mpr hθ'_lt1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((3 + 2 * θ') / (1 - θ'))
  set k : ℕ := max 4 k₀
  have hk4 : 4 ≤ k := le_max_left 4 k₀
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_ge1 : (1 : ℝ) ≤ ((k : ℝ) - 2) - θ' * ((k : ℝ) + 2) := by
    have hk_gt : (3 + 2 * θ') / (1 - θ') < (k : ℝ) :=
      lt_of_lt_of_le hk₀ (Nat.cast_le.mpr (le_max_right 4 k₀))
    have hmul := (div_lt_iff₀ hgap_pos).mp hk_gt
    linarith
  set Ak : ℝ := (C ^ k * (k : ℝ) ^ (2 * k) * (6 : ℝ) ^ (k + 1)) ^ 2
  set E_max : ℕ := max (k ^ k) ⌊Ak⌋₊
  refine ⟨3 ^ (8 * E_max ^ 2 + 6 * E_max + 1), ?_⟩
  intro n hodd hperf htierC P hα1 h3m hp_dvd hs_le
  set e₃ : ℕ := P.m.factorization 3
  set r₀ : ℕ := 2 * e₃ + 1
  obtain ⟨_, _, _, he₃_ge6, hr₀_pr, _, h2p_eq, h4h_eq, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  have hn_lt : n < 3 ^ (8 * e₃ ^ 2 + 6 * e₃ + 1) :=
    (slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional
      hodd hperf P hα1 htierC h3m hp_dvd).2.2.2.1
  suffices he₃_le : e₃ ≤ E_max by
    refine le_trans hn_lt.le (Nat.pow_le_pow_right (by decide) ?_)
    have hsq : e₃ ^ 2 ≤ E_max ^ 2 := Nat.pow_le_pow_left he₃_le 2
    nlinarith
  by_cases hsmall : 6 * r₀ < k ^ k
  · have : e₃ ≤ k ^ k := by dsimp only [r₀] at hsmall; omega
    exact le_trans this (le_max_left _ _)
  · push Not at hsmall
    have hm_odd : Odd P.m := m_odd_dw5 hodd P
    have hsv_odd : Odd (P.s * P.v) :=
      odd_of_dvd_odd_dw5 hm_odd ⟨P.u, by change P.s * P.u * P.v = P.s * P.v * P.u; ring⟩
    have h6r_pow : (6 * r₀) ^ omega (P.s * P.v) < P.s * P.v :=
      (repunit_prime_dvd_sv_mod_six_r0 hr₀_pr (by omega) P.hs_pos P.hv_pos hsv_odd h4h_eq).2
    set c : ℕ := 4 * (P.s * P.v ^ 2)
    have hc_eq : 1 + 3 ^ r₀ = c := by
      have h4 : c = 3 ^ r₀ + 1 := h4h_eq
      omega
    have hc_pos : 0 < c := mul_pos (by decide) (mul_pos P.hs_pos (pow_pos P.hv_pos 2))
    have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc_pos
    have hrad_le : radical (1 * 3 ^ r₀ * c) ≤ 6 * (P.s * P.v) :=
      radical_four_three_pow_sv2_le_dw5 P.hs_pos P.hv_pos
    have hω_le : omega (1 * 3 ^ r₀ * c) ≤ 2 + omega (P.s * P.v) :=
      omega_four_three_pow_sv2_le_dw5 P.hs_pos P.hv_pos
    have habc := hB (1 / (k : ℝ)) (by positivity) 1 (3 ^ r₀) c (by decide) (by positivity)
      hc_eq (Nat.coprime_one_left _)
    have hk_zpow : ((1 / (k : ℝ)) ^ (-(omega (1 * 3 ^ r₀ * c) : ℤ))) ≤
        (k : ℝ) ^ 2 * (k : ℝ) ^ omega (P.s * P.v) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv, ← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) hω_le
    have hrad_r : (radical (1 * 3 ^ r₀ * c) : ℝ) ≤ 6 * ((P.s * P.v : ℕ) : ℝ) := by
      exact_mod_cast hrad_le
    have habc' : (c : ℝ) < C * ((k : ℝ) ^ 2 * (k : ℝ) ^ omega (P.s * P.v)) *
        (6 * ((P.s * P.v : ℕ) : ℝ)) ^ (1 + 1 / (k : ℝ)) := by
      refine lt_of_lt_of_le habc ?_
      refine mul_le_mul (mul_le_mul_of_nonneg_left hk_zpow hC.le) ?_ (by positivity) (by positivity)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by positivity)
    have hkk_pow : ((k : ℝ) ^ omega (P.s * P.v)) ^ k ≤ ((P.s * P.v : ℕ) : ℝ) := by
      have hnat : (k ^ k) ^ omega (P.s * P.v) ≤ P.s * P.v :=
        le_trans (Nat.pow_le_pow_left hsmall _) h6r_pow.le
      have hcast : (((k ^ k) ^ omega (P.s * P.v) : ℕ) : ℝ) ≤ ((P.s * P.v : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      calc
        ((k : ℝ) ^ omega (P.s * P.v)) ^ k = ((k : ℝ) ^ k) ^ omega (P.s * P.v) := by
          rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ ((P.s * P.v : ℕ) : ℝ) := by simpa only [Nat.cast_mul] using hcast
    have hck : (c : ℝ) ^ k < C ^ k * (k : ℝ) ^ (2 * k) * (6 : ℝ) ^ (k + 1) *
        ((P.s * P.v : ℕ) : ℝ) ^ (k + 2) := by
      have hpow := pow_lt_pow_left₀ habc' (by positivity) (by omega : k ≠ 0)
      have hrpow_k : ((6 * ((P.s * P.v : ℕ) : ℝ)) ^ (1 + 1 / (k : ℝ))) ^ k =
          (6 * ((P.s * P.v : ℕ) : ℝ)) ^ (k + 1) := by
        rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]
        have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk_pos.ne']
        rw [hexp, Real.rpow_natCast]
      calc
        (c : ℝ) ^ k
          < (C * ((k : ℝ) ^ 2 * (k : ℝ) ^ omega (P.s * P.v)) *
              (6 * ((P.s * P.v : ℕ) : ℝ)) ^ (1 + 1 / (k : ℝ))) ^ k := hpow
        _ = C ^ k * ((k : ℝ) ^ 2) ^ k * ((k : ℝ) ^ omega (P.s * P.v)) ^ k *
              ((6 * ((P.s * P.v : ℕ) : ℝ)) ^ (1 + 1 / (k : ℝ))) ^ k := by ring
        _ = C ^ k * (k : ℝ) ^ (2 * k) * ((k : ℝ) ^ omega (P.s * P.v)) ^ k *
              (6 * ((P.s * P.v : ℕ) : ℝ)) ^ (k + 1) := by rw [← pow_mul, hrpow_k]
        _ ≤ C ^ k * (k : ℝ) ^ (2 * k) * ((P.s * P.v : ℕ) : ℝ) *
              (6 * ((P.s * P.v : ℕ) : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkk_pow (by positivity)) (by positivity)
        _ = C ^ k * (k : ℝ) ^ (2 * k) * (6 : ℝ) ^ (k + 1) * ((P.s * P.v : ℕ) : ℝ) ^ (k + 2) := by
            rw [mul_pow]; ring
    have hsv_sq_le : ((P.s * P.v : ℕ) : ℝ) ^ 2 ≤ (P.s : ℝ) * (c : ℝ) := by
      have hnat : (P.s * P.v) ^ 2 ≤ P.s * c := by dsimp only [c]; nlinarith
      exact_mod_cast hnat
    have hc_km2 : (c : ℝ) ^ (k - 2) < Ak * (P.s : ℝ) ^ (k + 2) := by
      have hsq := pow_lt_pow_left₀ hck (by positivity) (by decide : 2 ≠ 0)
      have hmul : (c : ℝ) ^ (k - 2) * (c : ℝ) ^ (k + 2) <
          (Ak * (P.s : ℝ) ^ (k + 2)) * (c : ℝ) ^ (k + 2) := by
        calc
          (c : ℝ) ^ (k - 2) * (c : ℝ) ^ (k + 2) = ((c : ℝ) ^ k) ^ 2 := by
            rw [← pow_add, ← pow_mul]; congr 1; omega
          _ < (C ^ k * (k : ℝ) ^ (2 * k) * (6 : ℝ) ^ (k + 1) * ((P.s * P.v : ℕ) : ℝ) ^ (k + 2)) ^ 2 := hsq
          _ = Ak * (((P.s * P.v : ℕ) : ℝ) ^ 2) ^ (k + 2) := by
              dsimp only [Ak]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 2) 2]
          _ ≤ Ak * ((P.s : ℝ) * (c : ℝ)) ^ (k + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsv_sq_le _) (by positivity)
          _ = (Ak * (P.s : ℝ) ^ (k + 2)) * (c : ℝ) ^ (k + 2) := by rw [mul_pow]; ring
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
    have hp_lt_c : (P.p : ℝ) < (c : ℝ) := by
      have h2p : 2 * P.p = 3 ^ r₀ - 1 := h2p_eq
      exact_mod_cast (show P.p < c by omega)
    have hs_le_c : (P.s : ℝ) ≤ (c : ℝ) ^ θ' := by
      calc
        (P.s : ℝ) ≤ (P.p : ℝ) ^ θ := hs_le
        _ ≤ (P.p : ℝ) ^ θ' := Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_max_right 0 θ)
        _ ≤ (c : ℝ) ^ θ' := Real.rpow_le_rpow (Nat.cast_nonneg _) hp_lt_c.le hθ'_nn
    have hc_lt_Ak : (c : ℝ) < Ak := by
      have hpow_s : (P.s : ℝ) ^ (k + 2) ≤ (c : ℝ) ^ (θ' * ((k : ℝ) + 2)) := by
        calc
          (P.s : ℝ) ^ (k + 2) ≤ ((c : ℝ) ^ θ') ^ (k + 2) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hs_le_c (k + 2)
          _ = (c : ℝ) ^ (θ' * ((k : ℝ) + 2)) := by
              rw [← Real.rpow_natCast _ (k + 2), ← Real.rpow_mul (by positivity), Nat.cast_add,
                Nat.cast_ofNat]
      have h1 : (c : ℝ) ^ (((k : ℝ) - 2) - θ' * ((k : ℝ) + 2)) < Ak := by
        have hmul : (c : ℝ) ^ (((k : ℝ) - 2) - θ' * ((k : ℝ) + 2)) * (c : ℝ) ^ (θ' * ((k : ℝ) + 2)) <
            Ak * (c : ℝ) ^ (θ' * ((k : ℝ) + 2)) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < c), sub_add_cancel]
          have hcast_km2 : (c : ℝ) ^ ((k : ℝ) - 2) = (c : ℝ) ^ (k - 2) := by
            rw [show (k : ℝ) - 2 = ((k - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num,
              Real.rpow_natCast]
          rw [hcast_km2]
          exact lt_of_lt_of_le hc_km2 (mul_le_mul_of_nonneg_left hpow_s (by positivity))
        exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos (by positivity) _).le
      calc
        (c : ℝ) = (c : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (c : ℝ) ^ (((k : ℝ) - 2) - θ' * ((k : ℝ) + 2)) :=
            Real.rpow_le_rpow_of_exponent_le hc_ge1 hexp_ge1
        _ < Ak := h1
    have he3_lt_c : e₃ < c := by
      have h3r : r₀ < 3 ^ r₀ := Nat.lt_pow_self (by decide : 1 < 3)
      have hr_lt_c : r₀ < c := by omega
      dsimp only [r₀] at hr_lt_c; omega
    have he3_le_fl : e₃ ≤ ⌊Ak⌋₊ :=
      Nat.le_floor (lt_trans (Nat.cast_lt.mpr he3_lt_c) hc_lt_Ak).le
    exact le_trans he3_le_fl (le_max_right _ _)

/-- **[Block 2 — Theorem 2.4 (Zero-`JRB` `EffectiveABC` All-`θ < 1` Finiteness on Slice (i))]**:
Because `nthLargestPrimeFactor n 1 = P.p` unconditionally on Slice (i) (Block 1 Theorem 1.2),
`EffectiveABCConjectureStmt K` ALONE (ZERO `JRB`, ZERO `Baker`, ZERO Ochem–Zelinsky) implies
finiteness of ALL Slice (i) OPNs with `(P.s : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) ^ θ`
for every `θ < 1`! -/
theorem slice_i_subpoly_P1_zero_jrb_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (θ : ℝ) (hθ : θ < 1) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → 3 ∈ P.m.primeFactors →
        P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        (P.s : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) ^ θ → n ≤ B := by
  set θ' : ℝ := max 0 θ
  have hθ'_nn : 0 ≤ θ' := le_max_left 0 θ
  have hθ'_lt1 : θ' < 1 := max_lt (by norm_num) hθ
  set ε : ℝ := (1 - θ') / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  have hgap : (1 - θ') / 2 ≤ (1 - ε) - (1 + ε) * θ' := by
    dsimp only [ε]
    nlinarith
  have hgap_pos : 0 < (1 - θ') / 2 := by linarith
  obtain ⟨hK_pos, hK⟩ := hABC ε hε_pos
  set M_const : ℝ := (K ε) ^ 2 * (9 : ℝ) ^ (1 + ε)
  set C_bd : ℝ := M_const ^ (1 / ((1 - θ') / 2))
  set E_max : ℕ := ⌊C_bd⌋₊
  refine ⟨3 ^ (8 * E_max ^ 2 + 6 * E_max + 1), ?_⟩
  intro n hodd hperf htierC P hα1 h3m hp_dvd hs_le_P1
  set e₃ : ℕ := P.m.factorization 3
  set r₀ : ℕ := 2 * e₃ + 1
  obtain ⟨_, _, _, he₃_ge6, _, _, h2p_eq, h4h_eq, _, _, _⟩ :=
    tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  obtain ⟨hP1_eq, _, _, hn_lt, _⟩ :=
    slice_i_q0_three_P1_eq_p_quasipoly_n_and_or_r0_ge_53_unconditional hodd hperf P hα1 htierC h3m hp_dvd
  rw [hP1_eq] at hs_le_P1
  set c : ℕ := 4 * (P.s * P.v ^ 2)
  have hc_eq : 1 + 3 ^ r₀ = c := by
    have h4 : c = 3 ^ r₀ + 1 := h4h_eq
    omega
  have hc_pos : 0 < c := mul_pos (by decide) (mul_pos P.hs_pos (pow_pos P.hv_pos 2))
  have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := Nat.one_le_cast.mpr hc_pos
  have hrad_le : radical (1 * 3 ^ r₀ * c) ≤ 6 * (P.s * P.v) :=
    radical_four_three_pow_sv2_le_dw5 P.hs_pos P.hv_pos
  have habc := hK 1 (3 ^ r₀) c (by decide) (by positivity) hc_eq (Nat.coprime_one_left _)
  have hrad_sq : ((radical (1 * 3 ^ r₀ * c) : ℝ) ^ 2) ≤ 9 * (P.s : ℝ) * (c : ℝ) := by
    have hnat : (radical (1 * 3 ^ r₀ * c)) ^ 2 ≤ 9 * P.s * c := by
      calc
        (radical (1 * 3 ^ r₀ * c)) ^ 2 ≤ (6 * (P.s * P.v)) ^ 2 := Nat.pow_le_pow_left hrad_le 2
        _ = 9 * P.s * (4 * (P.s * P.v ^ 2)) := by ring
        _ = 9 * P.s * c := rfl
    exact_mod_cast hnat
  have hc_sq : (c : ℝ) ^ 2 < (K ε) ^ 2 * (9 * (P.s : ℝ) * (c : ℝ)) ^ (1 + ε) := by
    have hsq := pow_lt_pow_left₀ habc (by positivity) (by decide : 2 ≠ 0)
    calc
      (c : ℝ) ^ 2 < (K ε * (radical (1 * 3 ^ r₀ * c) : ℝ) ^ (1 + ε)) ^ 2 := hsq
      _ = (K ε) ^ 2 * ((radical (1 * 3 ^ r₀ * c) : ℝ) ^ 2) ^ (1 + ε) := by
          rw [mul_pow, ← Real.rpow_natCast ((radical _ : ℝ) ^ (1 + ε)) 2,
            ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (1 + ε),
            Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
      _ ≤ (K ε) ^ 2 * (9 * (P.s : ℝ) * (c : ℝ)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hrad_sq (by linarith)) (by positivity)
  have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
  have hp_lt_c : (P.p : ℝ) < (c : ℝ) := by
    have h2p : 2 * P.p = 3 ^ r₀ - 1 := h2p_eq
    exact_mod_cast (show P.p < c by omega)
  have hs_le_c : (P.s : ℝ) ≤ (c : ℝ) ^ θ' :=
    le_trans hs_le_P1 (le_trans (Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_max_right 0 θ))
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hp_lt_c.le hθ'_nn))
  have hc_gap_lt : (c : ℝ) ^ ((1 - θ') / 2) < M_const := by
    have h1 : (c : ℝ) ^ ((1 - ε) - (1 + ε) * θ') < M_const := by
      have hmul : (c : ℝ) ^ ((1 - ε) - (1 + ε) * θ') * (c : ℝ) ^ ((1 + ε) + (1 + ε) * θ') <
          M_const * (c : ℝ) ^ ((1 + ε) + (1 + ε) * θ') := by
        rw [← Real.rpow_add (by positivity : (0 : ℝ) < c)]
        have hexp2 : ((1 - ε) - (1 + ε) * θ') + ((1 + ε) + (1 + ε) * θ') = ((2 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hexp2, Real.rpow_natCast]
        calc
          (c : ℝ) ^ 2 < (K ε) ^ 2 * (9 * (P.s : ℝ) * (c : ℝ)) ^ (1 + ε) := hc_sq
          _ = M_const * (P.s : ℝ) ^ (1 + ε) * (c : ℝ) ^ (1 + ε) := by
              dsimp only [M_const]
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
              ring
          _ ≤ M_const * ((c : ℝ) ^ θ') ^ (1 + ε) * (c : ℝ) ^ (1 + ε) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hs_le_c (by linarith)) (by positivity))
                (by positivity)
          _ = M_const * (c : ℝ) ^ ((1 + ε) + (1 + ε) * θ') := by
              rw [← Real.rpow_mul (by positivity), mul_assoc, ← Real.rpow_add (by positivity),
                add_comm, mul_comm θ' (1 + ε)]
      exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos (by positivity) _).le
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hc_ge1 hgap) h1
  have hc_lt_Cbd : (c : ℝ) < C_bd := by
    have hpow := Real.rpow_lt_rpow (by positivity) hc_gap_lt (one_div_pos.mpr hgap_pos)
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hgap_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have he3_lt_c : e₃ < c := by
    have h3r : r₀ < 3 ^ r₀ := Nat.lt_pow_self (by decide : 1 < 3)
    have hr_lt_c : r₀ < c := by omega
    dsimp only [r₀] at hr_lt_c; omega
  have he₃_le : e₃ ≤ E_max := Nat.le_floor (lt_trans (Nat.cast_lt.mpr he3_lt_c) hc_lt_Cbd).le
  refine le_trans hn_lt.le (Nat.pow_le_pow_right (by decide) ?_)
  have hsq : e₃ ^ 2 ≤ E_max ^ 2 := Nat.pow_le_pow_left he₃_le 2
  nlinarith

/-! ### Block 3 — Slice (ii) `a = 1` Unconditional Deep Anatomy & Bounded `(e₀, μ)` Finiteness -/

private theorem nonGeneratorExcess_ge_three_of_ne_three_dw5
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors) (hq₀_ne3 : q₀ ≠ 3) :
    3 ≤ nonGeneratorExcess P q₀ := by
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  set K' := nonGeneratorExcess P q₀
  have hprod : K' = ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
      r ^ (P.m.factorization r - 1) := nonGeneratorExcess_eq_prod_S2_dw5 P hq₀
  have hK'_pos : 0 < K' := by
    rw [hprod]
    exact Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hK'_odd : Odd K' := by
    have hsub : ((P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)) ⊆
        P.m.primeFactors := fun r hr ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hK'_dvd_m : K' ∣ P.m := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      rw [hprod]
      conv_rhs => rw [hfac]
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
      exact Finset.prod_dvd_prod_of_dvd _ _ fun r _ ↦ Nat.pow_dvd_pow r (Nat.sub_le _ 1)
    exact odd_of_dvd_odd_dw5 hm_odd hK'_dvd_m
  have hK'_ne1 : K' ≠ 1 := by
    intro h1
    have hall : ∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1 := by
      intro r hr hrq
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have he1 : 1 ≤ P.m.factorization r :=
        (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
      by_contra hne1
      have hr_S2 : r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrq, hr⟩, by omega⟩
      have hdvd := Finset.dvd_prod_of_mem (fun x ↦ x ^ (P.m.factorization x - 1)) hr_S2
      rw [← hprod, h1] at hdvd
      have hge2 : 2 ≤ r ^ (P.m.factorization r - 1) :=
        le_trans hr_pr.two_le (Nat.le_self_pow (by omega) r)
      have hle1 := Nat.le_of_dvd (by decide) hdvd
      omega
    have h1r : IsOneRestrained n := all_other_exp_one_imp_isOneRestrained_dw5 P hα1 hall
    obtain ⟨he3, _, _, _, _, _, _, _⟩ :=
      one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
    have h3_in_m : 3 ∈ P.m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
    have h3_eq1 := hall 3 h3_in_m hq₀_ne3.symm
    omega
  rcases hK'_odd with ⟨t, ht⟩
  omega

private theorem dvd_mul_two_primes_dw5 {p q g : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : g ∣ p * q) :
    g = 1 ∨ g = p ∨ g = q ∨ g = p * q := by
  by_cases hpg : p ∣ g
  · rcases hpg with ⟨k, rfl⟩
    have hk_dvd : k ∣ q := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases (Nat.dvd_prime hq).mp hk_dvd with rfl | rfl
    · right; left; ring
    · right; right; right; rfl
  · have hcop : Nat.Coprime g p := (hp.coprime_iff_not_dvd.mpr hpg).symm
    have hgq : g ∣ q := hcop.dvd_of_dvd_mul_left hd
    rcases (Nat.dvd_prime hq).mp hgq with rfl | rfl
    · left; rfl
    · right; right; left; rfl

private theorem dvd_mul_three_primes_dw5 {p q r g : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hd : g ∣ p * (q * r)) :
    g = 1 ∨ g = p ∨ g = q ∨ g = r ∨ g = p * q ∨ g = p * r ∨ g = q * r ∨ g = p * (q * r) := by
  by_cases hpg : p ∣ g
  · rcases hpg with ⟨k, rfl⟩
    have hk_dvd : k ∣ q * r := Nat.dvd_of_mul_dvd_mul_left hp.pos hd
    rcases dvd_mul_two_primes_dw5 hq hr hk_dvd with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl (mul_one p))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · have hcop : Nat.Coprime g p := (hp.coprime_iff_not_dvd.mpr hpg).symm
    have hgqr : g ∣ q * r := hcop.dvd_of_dvd_mul_left hd
    rcases dvd_mul_two_primes_dw5 hq hr hgqr with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

private theorem a1_power_law_from_pinch_dw5 {q₀ μ K' e₀ c : ℕ}
    (hK'_pos : 0 < K') (he2 : 2 ≤ e₀)
    (hpinch : 50 * μ * K' ^ 2 < 51 * q₀)
    (hrec : 5 * (2 * e₀ + 1) * q₀ < 7 * μ ^ (2 * e₀ - 1))
    (hc : c * 7 * 51 ^ (2 * e₀ - 1) ≤ 5 * (2 * e₀ + 1) * 50 ^ (2 * e₀ - 1)) :
    c * K' ^ (4 * e₀ - 2) < q₀ ^ (2 * e₀ - 2) := by
  set d : ℕ := 2 * e₀ - 1
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hpow : (50 * μ * K' ^ 2) ^ d < (51 * q₀) ^ d :=
    Nat.pow_lt_pow_left hpinch hd_pos.ne'
  have hmul : (c * K' ^ (4 * e₀ - 2)) * (7 * 51 ^ d * q₀) < q₀ ^ (2 * e₀ - 2) * (7 * 51 ^ d * q₀) := by
    have hKpow : (K' ^ 2) ^ d = K' ^ (4 * e₀ - 2) := by
      rw [← pow_mul]; congr 1; dsimp only [d]; omega
    have hqpow : q₀ ^ d = q₀ ^ (2 * e₀ - 2) * q₀ := by
      rw [← pow_succ]; congr 1; dsimp only [d]; omega
    calc
      (c * K' ^ (4 * e₀ - 2)) * (7 * 51 ^ d * q₀)
        = (c * 7 * 51 ^ d) * (q₀ * K' ^ (4 * e₀ - 2)) := by ring
      _ ≤ (5 * (2 * e₀ + 1) * 50 ^ d) * (q₀ * K' ^ (4 * e₀ - 2)) :=
          Nat.mul_le_mul_right _ hc
      _ = (5 * (2 * e₀ + 1) * q₀) * (50 ^ d * K' ^ (4 * e₀ - 2)) := by ring
      _ < (7 * μ ^ d) * (50 ^ d * K' ^ (4 * e₀ - 2)) :=
          Nat.mul_lt_mul_of_pos_right hrec (mul_pos (pow_pos (by decide) d) (pow_pos hK'_pos _))
      _ = 7 * (50 * μ * K' ^ 2) ^ d := by
          rw [mul_pow, mul_pow, hKpow]; ring
      _ < 7 * (51 * q₀) ^ d := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = q₀ ^ (2 * e₀ - 2) * (7 * 51 ^ d * q₀) := by
          rw [mul_pow, hqpow]; ring
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **[Block 3 — Theorem 3.1 (Slice (ii) `a = 1` Unconditional Deep Anatomy)]**:
For EVERY Exact Tier C OPN (`P.α = 1`, `n ≤ (radical n) ^ 2`) with `q₀ ∈ P.m.primeFactors`,
`P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, and `a = 1` (`q₀ ∣ P.s * P.v ^ 2`):
- `3 ≤ K'`, `5 * K' ^ 2 < q₀`, and `61 ≤ q₀` (Oracle Guardrail #1 order!);
- `∃ μ`, `Even μ`, `6 ≤ μ`, `μ % 3 ≠ 1`, `¬ (r₀ ∣ μ)`, `g = μ * q₀ - 1 ∣ Φ_{r₀}(μ)`,
  `Even e₀ → μ % 4 = 2`, `q₀ % 4 = 3 → μ % 4 = 2`,
  `r₀ ≤ Φ_{r₀}(μ) / g`, `5 * r₀ * q₀ < 7 * μ ^ (2 * e₀ - 1)`, `50 * μ * K' ^ 2 < 51 * q₀`;
- Small-`(e₀, μ)` unconditional eliminations:
  `(e₀ = 2 → μ ∉ {4, 6, 8, 10, 12, 14})` and `(e₀ = 3 → μ ∉ {4, 6, 8, 10, 12})`;
- Exact coprime *abc* identity with `s' = P.s / q₀`;
- Sharp `(K', q₀)` power laws:
  - `e₀ = 2 → 3 * K' ^ 6 < q₀ ^ 2`,
  - `e₀ = 3 → 4 * K' ^ 10 < q₀ ^ 4`,
  - `e₀ = 5 → 5 * K' ^ 18 < q₀ ^ 8`! -/
theorem slice_ii_a1_unconditional_deep_anatomy
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha1 : q₀ ∣ P.s * P.v ^ 2) :
    let e₀ := P.m.factorization q₀
    let r₀ := 2 * e₀ + 1
    let g := eulerGeneratorCofactor P q₀
    let K' := nonGeneratorExcess P q₀
    q₀ % 3 = 1 ∧ 2 ≤ e₀ ∧ e₀ ≠ 4 ∧ r₀.Prime ∧
    3 ≤ K' ∧ 5 * K' ^ 2 < q₀ ∧ 61 ≤ q₀ ∧
    (∃ μ : ℕ, Even μ ∧ 6 ≤ μ ∧ μ % 3 ≠ 1 ∧ ¬ (r₀ ∣ μ) ∧
      g = μ * q₀ - 1 ∧ g ∣ ∑ i ∈ Finset.range r₀, μ ^ i ∧
      (Even e₀ → μ % 4 = 2) ∧ (q₀ % 4 = 3 → μ % 4 = 2) ∧
      r₀ ≤ (∑ i ∈ Finset.range r₀, μ ^ i) / g ∧
      5 * r₀ * q₀ < 7 * μ ^ (2 * e₀ - 1) ∧
      50 * μ * K' ^ 2 < 51 * q₀ ∧
      (e₀ = 2 → μ ∉ ({4, 6, 8, 10, 12, 14} : Finset ℕ)) ∧
      (e₀ = 3 → μ ∉ ({4, 6, 8, 10, 12} : Finset ℕ)) ∧
      (∃ s' : ℕ, 0 < s' ∧ P.s = q₀ * s' ∧ ¬ (q₀ ∣ P.v) ∧ ¬ (q₀ ∣ s') ∧
        q₀ ^ (2 * e₀) + (μ * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * s' * P.v ^ 2 ∧
        Nat.Coprime (q₀ ^ (2 * e₀)) (μ * (q₀ - 1) - 1))) ∧
    (e₀ = 2 → 3 * K' ^ 6 < q₀ ^ 2) ∧
    (e₀ = 3 → 4 * K' ^ 10 < q₀ ^ 4) ∧
    (e₀ = 5 → 5 * K' ^ 18 < q₀ ^ 8) := by
  intro e₀ r₀ g K'
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hq₀_mod3, he₀_ge2, he₀_ne4, hr₀_pr,
      ⟨μ, hμ_even, hμ_ge4, hg_eq, hμ_rec, ⟨h', hh'_pos, hh'_eq, hq₀_ndvd_h', habc_eq, habc_cop⟩⟩,
      _⟩ := tier_C_a_eq_one_full_anatomy_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  have hpinch_raw : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1 hnot_lt).2
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hg_dvd_σq₀ : g ∣ σ 1 (q₀ ^ (2 * e₀)) :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.2.2.2.1
  have hg4_mod1 : q₀ % 4 = 1 → g % 4 = (2 * e₀ + 1) % 4 :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.2.2.2.2.2.2.2.1
  have hg4_mod3 : q₀ % 4 = 3 → g % 4 = 1 :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.2.2.2.2.2.2.2.2.1
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  have hq₀_ge7 : 7 ≤ q₀ := by
    have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hr₀_ge5 : 5 ≤ r₀ := by dsimp only [r₀]; omega
  have hμq_ge1 : 1 ≤ μ * q₀ := Nat.mul_pos (by omega) (by omega)
  have hg_add : g + 1 = μ * q₀ := by
    have h := Nat.sub_add_cancel hμq_ge1
    rwa [← hg_eq] at h
  -- Step 1: `3 ≤ K'`.
  have hK'_ge3 : 3 ≤ K' := nonGeneratorExcess_ge_three_of_ne_three_dw5 hodd hperf P hα1 hq₀ hq₀_ne3
  -- Step 2: `μ % 3 ≠ 1`, hence `6 ≤ μ`.
  have hμ_mod3_ne1 : μ % 3 ≠ 1 := by
    intro hμ1
    have hg3 : 3 ∣ g := by
      have hmul_mod : (μ * q₀) % 3 = 1 := by rw [Nat.mul_mod, hμ1, hq₀_mod3]
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hg_dvd_σ : g ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := by
      rwa [sigma_one_prime_pow_dw5 hq₀_pr] at hg_dvd_σq₀
    have h3_dvd_sum : 3 ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := dvd_trans hg3 hg_dvd_σ
    have hmod_sum : (∑ i ∈ Finset.range r₀, q₀ ^ i) % 3 = r₀ % 3 := by
      have hcast : ((∑ i ∈ Finset.range r₀, q₀ ^ i : ℕ) : ZMod 3) = (r₀ : ZMod 3) := by
        push_cast
        have hq1 : (q₀ : ZMod 3) = 1 := by
          rw [← ZMod.natCast_mod, hq₀_mod3]; rfl
        simp only [hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp hcast
    have h3_dvd_r₀ : 3 ∣ r₀ := Nat.dvd_of_mod_eq_zero (by have := Nat.mod_eq_zero_of_dvd h3_dvd_sum; omega)
    have hr3 : r₀ = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr₀_pr).mp h3_dvd_r₀).symm
    omega
  have hμ_ge6 : 6 ≤ μ := by
    rcases hμ_even with ⟨t, ht⟩
    omega
  -- Step 3: `¬ (r₀ ∣ μ)`.
  have hr₀_ndvd_μ : ¬ (r₀ ∣ μ) := by
    intro hr_dvd_μ
    have hr_dvd_g1 : r₀ ∣ g + 1 := by rw [hg_add]; exact dvd_mul_of_dvd_left hr_dvd_μ q₀
    have hr_ndvd_g : ¬ (r₀ ∣ g) := fun hrg ↦ by
      have hr1 : r₀ ∣ 1 := (Nat.dvd_add_right hrg).mp hr_dvd_g1
      exact hr₀_pr.not_dvd_one hr1
    -- Every prime factor `ℓ` of `g` divides `∑ i < r₀, q₀ ^ i`, so `ℓ = r₀ ∨ ℓ % r₀ = 1`; since `r₀ ∤ g`, all `ℓ % r₀ = 1`!
    have hprime_g_mod1 : ∀ ℓ ∈ g.primeFactors, ℓ % r₀ = 1 := by
      intro ℓ hℓ
      have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
      have hℓ_dvd_g := Nat.dvd_of_mem_primeFactors hℓ
      have hℓ_dvd_σ : ℓ ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := by
        rw [sigma_one_prime_pow_dw5 hq₀_pr] at hg_dvd_σq₀
        exact dvd_trans hℓ_dvd_g hg_dvd_σq₀
      rcases prime_dvd_geom_prime_exp_dw5 hr₀_pr hℓ_pr hℓ_dvd_σ with rfl | h1
      · exact absurd hℓ_dvd_g hr_ndvd_g
      · exact h1
    have hg_mod_r₀ : g % r₀ = 1 := by
      have hcast : (g : ZMod r₀) = 1 := by
        have hfac := (Nat.prod_factorization_pow_eq_self hg_pos.ne').symm
        rw [Finsupp.prod, Nat.support_factorization] at hfac
        rw [hfac, Nat.cast_prod]
        refine Finset.prod_eq_one fun ℓ hℓ ↦ ?_
        rw [Nat.cast_pow, ← ZMod.natCast_mod, hprime_g_mod1 ℓ hℓ]
        simp
      have h1 := (ZMod.natCast_eq_natCast_iff' g 1 r₀).mp (by simpa using hcast)
      rwa [Nat.mod_eq_of_lt hr₀_pr.one_lt] at h1
    have hr_dvd_2 : r₀ ∣ 2 := by
      have hmod0 := Nat.mod_eq_zero_of_dvd hr_dvd_g1
      have : (g + 1) % r₀ = 2 := by
        rw [Nat.add_mod, hg_mod_r₀, Nat.mod_eq_of_lt hr₀_pr.one_lt, Nat.mod_eq_of_lt (by omega : 2 < r₀)]
      omega
    have hle2 := Nat.le_of_dvd (by decide) hr_dvd_2
    omega
  -- Step 4: Mod-4 constraints `Even e₀ → μ % 4 = 2` and `q₀ % 4 = 3 → μ % 4 = 2`.
  have hq₀_mod4_3 : q₀ % 4 = 3 → μ % 4 = 2 := by
    intro hq4
    have hg4 : g % 4 = 1 := hg4_mod3 hq4
    have hmul : (μ * q₀) % 4 = 2 := by omega
    rw [Nat.mul_mod, hq4] at hmul
    omega
  have he₀_even_mod4 : Even e₀ → μ % 4 = 2 := by
    intro hev
    rcases hev with ⟨t, ht⟩
    have hq4 : q₀ % 4 = 1 ∨ q₀ % 4 = 3 := by rcases hq₀_odd with ⟨u, hu⟩; omega
    rcases hq4 with h1 | h3
    · have hg4 : g % 4 = (2 * e₀ + 1) % 4 := hg4_mod1 h1
      have hg4_1 : g % 4 = 1 := by omega
      have hmul : (μ * q₀) % 4 = 2 := by omega
      rw [Nat.mul_mod, h1] at hmul
      omega
    · exact hq₀_mod4_3 h3
  -- Step 5: `5 * K' ^ 2 < q₀` and `61 ≤ q₀` (Oracle Guardrail #1!).
  have h5K2_lt : 5 * K' ^ 2 < q₀ := by
    have h6g : 6 * q₀ - 1 ≤ g := by
      have : 6 * q₀ ≤ μ * q₀ := Nat.mul_le_mul_right q₀ hμ_ge6
      omega
    have h5q2 : 5 * q₀ ^ 2 ≤ (q₀ - 1) * (6 * q₀ - 1) := by
      zify [show 1 ≤ q₀ by omega, show 1 ≤ 6 * q₀ by omega]
      nlinarith
    have hmul : (5 * K' ^ 2) * q₀ ^ 2 < q₀ * q₀ ^ 2 := by
      calc
        (5 * K' ^ 2) * q₀ ^ 2 = (5 * q₀ ^ 2) * K' ^ 2 := by ring
        _ ≤ ((q₀ - 1) * (6 * q₀ - 1)) * K' ^ 2 := Nat.mul_le_mul_right _ h5q2
        _ ≤ ((q₀ - 1) * g) * K' ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6g)
        _ < q₀ ^ 3 := hpinch_raw
        _ = q₀ * q₀ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hq₀_ge61 : 61 ≤ q₀ := by
    have h46 : 46 ≤ q₀ := by
      have h9 : 9 ≤ K' ^ 2 := by nlinarith
      omega
    have hne49 : q₀ ≠ 49 := fun h ↦ absurd (h ▸ hq₀_pr) (by norm_num)
    have hne55 : q₀ ≠ 55 := fun h ↦ absurd (h ▸ hq₀_pr) (by norm_num)
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- Step 6: `r₀ ≤ Φ_{r₀}(μ) / g`, `5 * r₀ * q₀ < 7 * μ ^ (2 * e₀ - 1)`, and `50 * μ * K' ^ 2 < 51 * q₀`.
  set Φ : ℕ := ∑ i ∈ Finset.range r₀, μ ^ i
  set quot : ℕ := Φ / g
  have hΦ_eq : g * quot = Φ := Nat.mul_div_cancel' hμ_rec
  have hΦ_pos : 0 < Φ :=
    Finset.sum_pos (fun i _ ↦ pow_pos (by omega : 0 < μ) i) ⟨0, Finset.mem_range.mpr hr₀_pr.pos⟩
  have hquot_pos : 0 < quot := by
    rcases Nat.eq_zero_or_pos quot with h0 | hp
    · rw [h0, mul_zero] at hΦ_eq; omega
    · exact hp
  have hquot_ne1 : quot ≠ 1 := by
    intro hq1
    rw [hq1, mul_one] at hΦ_eq
    have hΦ_mod_μ : Φ % μ = 1 := by
      have hsplit : Φ = 1 + μ * ∑ i ∈ Finset.range (2 * e₀), μ ^ i := by
        dsimp only [Φ, r₀]
        rw [Finset.sum_range_succ', pow_zero, add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ']
      rw [hsplit, add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < μ)]
    have hg_mod_μ : (g + 1) % μ = 0 := by rw [hg_add]; exact Nat.mul_mod_right μ q₀
    rw [hΦ_eq] at hg_mod_μ
    have : (Φ + 1) % μ = 2 := by
      rw [Nat.add_mod, hΦ_mod_μ, Nat.mod_eq_of_lt (by omega : 1 < μ), Nat.mod_eq_of_lt (by omega : 2 < μ)]
    omega
  have hr₀_le_quot : r₀ ≤ quot := by
    have hgt1 : 1 < quot := by omega
    obtain ⟨ℓ, hℓ_pr, hℓ_dvd_q⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    have hℓ_dvd_Φ : ℓ ∣ Φ := dvd_trans hℓ_dvd_q ⟨g, hΦ_eq.symm.trans (mul_comm g quot)⟩
    have hr₀_le_ℓ : r₀ ≤ ℓ := by
      rcases prime_dvd_geom_prime_exp_dw5 hr₀_pr hℓ_pr hℓ_dvd_Φ with rfl | h1
      · exact le_rfl
      · have h1' : ℓ % r₀ = 1 := h1
        have hℓ2 := hℓ_pr.two_le
        by_contra hlt
        have : ℓ % r₀ = ℓ := Nat.mod_eq_of_lt (by omega)
        omega
    exact le_trans hr₀_le_ℓ (Nat.le_of_dvd hquot_pos hℓ_dvd_q)
  have hg_eq' : g = μ * q₀ - 1 := hg_eq
  have hrec_bound : 5 * r₀ * q₀ < 7 * μ ^ (2 * e₀ - 1) := by
    have hgeom : (μ - 1) * Φ = μ ^ r₀ - 1 := by
      have h1 : (μ - 1) * Φ + 1 = μ ^ r₀ := by
        zify [show 1 ≤ μ by omega]
        dsimp only [Φ]
        push_cast
        linear_combination geom_sum_mul (μ : ℤ) r₀
      omega
    have h5_le_7 : 5 * μ ^ 2 * q₀ ≤ 7 * (μ - 1) * g := by
      rw [hg_eq']
      zify [show 1 ≤ μ by omega, hμq_ge1]
      nlinarith
    have hmul : (5 * r₀ * q₀) * μ ^ 2 < (7 * μ ^ (2 * e₀ - 1)) * μ ^ 2 := by
      calc
        (5 * r₀ * q₀) * μ ^ 2 = r₀ * (5 * μ ^ 2 * q₀) := by ring
        _ ≤ r₀ * (7 * (μ - 1) * g) := Nat.mul_le_mul_left r₀ h5_le_7
        _ = 7 * (μ - 1) * (g * r₀) := by ring
        _ ≤ 7 * (μ - 1) * (g * quot) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left g hr₀_le_quot)
        _ = 7 * ((μ - 1) * Φ) := by rw [hΦ_eq]; ring
        _ = 7 * (μ ^ r₀ - 1) := by rw [hgeom]
        _ < 7 * μ ^ r₀ := Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (pow_pos (by omega) r₀) (by decide)) (by decide)
        _ = (7 * μ ^ (2 * e₀ - 1)) * μ ^ 2 := by
            rw [mul_assoc, ← pow_add]
            congr 2; dsimp only [r₀]; omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h50_pinch : 50 * μ * K' ^ 2 < 51 * q₀ := by
    have h50_le_51 : 50 * μ * q₀ ^ 2 ≤ 51 * (q₀ - 1) * g := by
      rw [hg_eq']
      zify [show 1 ≤ q₀ by omega, hμq_ge1]
      nlinarith
    have hmul : (50 * μ * K' ^ 2) * q₀ ^ 2 < (51 * q₀) * q₀ ^ 2 := by
      calc
        (50 * μ * K' ^ 2) * q₀ ^ 2 = (50 * μ * q₀ ^ 2) * K' ^ 2 := by ring
        _ ≤ (51 * (q₀ - 1) * g) * K' ^ 2 := Nat.mul_le_mul_right _ h50_le_51
        _ = 51 * ((q₀ - 1) * g * K' ^ 2) := by ring
        _ < 51 * q₀ ^ 3 := Nat.mul_lt_mul_of_pos_left hpinch_raw (by decide)
        _ = (51 * q₀) * q₀ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 7: Small-`(e₀, μ)` unconditional eliminations.
  have hsmall_e2 : e₀ = 2 → μ ∉ ({4, 6, 8, 10, 12, 14} : Finset ℕ) := by
    intro he2 hmem
    have hμ4 : μ % 4 = 2 := he₀_even_mod4 ⟨1, by omega⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · -- `e₀ = 2, μ = 6`: `5 * g ≤ Φ_5(6) = 1555`, contradicting `g = 6 * q₀ - 1 ≥ 365`.
      have hΦ6 : Φ = 1555 := by
        dsimp only [Φ, r₀]; rw [he2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have h5g : 5 * g ≤ 1555 := by
        have : 5 * g ≤ g * quot := by
          rw [mul_comm]; exact Nat.mul_le_mul_left g (by dsimp only [r₀] at hr₀_le_quot; omega)
        omega
      omega
    · omega
    · omega
    · omega
    · -- `e₀ = 2, μ = 14`: `Φ_5(14) = 41371 = 11 * 3761` (both prime), `g = 14 * q₀ - 1 ≥ 853`, `5 * g ≤ 41371`.
      have hΦ14 : Φ = 11 * 3761 := by
        dsimp only [Φ, r₀]; rw [he2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have h5g : 5 * g ≤ 11 * 3761 := by
        have : 5 * g ≤ g * quot := by
          rw [mul_comm]; exact Nat.mul_le_mul_left g (by dsimp only [r₀] at hr₀_le_quot; omega)
        omega
      have hg_dvd : g ∣ 11 * 3761 := hΦ14 ▸ hμ_rec
      rcases dvd_mul_two_primes_dw5 (by norm_num) (by norm_num) hg_dvd with hg | hg | hg | hg <;> omega
  have hsmall_e3 : e₀ = 3 → μ ∉ ({4, 6, 8, 10, 12} : Finset ℕ) := by
    intro he3 hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · omega
    · -- `e₀ = 3, μ = 6`: `Φ_7(6) = 55987` is prime!
      have hΦ6 : Φ = 55987 := by
        dsimp only [Φ, r₀]; rw [he3]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have h7g : 7 * g ≤ 55987 := by
        have : 7 * g ≤ g * quot := by
          rw [mul_comm]; exact Nat.mul_le_mul_left g (by dsimp only [r₀] at hr₀_le_quot; omega)
        omega
      have hg_dvd : g ∣ 55987 := hΦ6 ▸ hμ_rec
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 55987)).mp hg_dvd with hg | hg <;> omega
    · -- `e₀ = 3, μ = 8`: `Φ_7(8) = 7 * (127 * 337)`.
      have hΦ8 : Φ = 7 * (127 * 337) := by
        dsimp only [Φ, r₀]; rw [he3]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have h7g : 7 * g ≤ 7 * (127 * 337) := by
        have : 7 * g ≤ g * quot := by
          rw [mul_comm]; exact Nat.mul_le_mul_left g (by dsimp only [r₀] at hr₀_le_quot; omega)
        omega
      have hg_dvd : g ∣ 7 * (127 * 337) := hΦ8 ▸ hμ_rec
      rcases dvd_mul_three_primes_dw5 (by norm_num) (by norm_num) (by norm_num) hg_dvd with
        hg | hg | hg | hg | hg | hg | hg | hg
      · omega
      · omega
      · omega
      · omega
      · omega
      · have hq295 : q₀ = 295 := by omega
        exact absurd (hq295 ▸ hq₀_pr) (by norm_num)
      · have hq5350 : q₀ = 5350 := by omega
        exact absurd (hq5350 ▸ hq₀_pr) (by norm_num)
      · omega
    · omega
    · -- `e₀ = 3, μ = 12`: `Φ_7(12) = 659 * 4943` (both prime).
      have hΦ12 : Φ = 659 * 4943 := by
        dsimp only [Φ, r₀]; rw [he3]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
      have h7g : 7 * g ≤ 659 * 4943 := by
        have : 7 * g ≤ g * quot := by
          rw [mul_comm]; exact Nat.mul_le_mul_left g (by dsimp only [r₀] at hr₀_le_quot; omega)
        omega
      have hg_dvd : g ∣ 659 * 4943 := hΦ12 ▸ hμ_rec
      rcases dvd_mul_two_primes_dw5 (by norm_num) (by norm_num) hg_dvd with hg | hg | hg | hg
      · omega
      · omega
      · have hq412 : q₀ = 412 := by omega
        exact absurd (hq412 ▸ hq₀_pr) (by norm_num)
      · omega
  -- Step 8: Factor `s' = P.s / q₀` (since `¬ q₀ ∣ P.v`, `q₀ ∣ P.s`, `h' = s' * P.v ^ 2`).
  have hq₀_ndvd_v : ¬ (q₀ ∣ P.v) := by
    intro hv
    have hq2 : q₀ ^ 2 ∣ P.s * P.v ^ 2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv 2) P.s
    rw [hh'_eq, sq] at hq2
    exact hq₀_ndvd_h' (Nat.dvd_of_mul_dvd_mul_left hq₀_pr.pos hq2)
  have hq₀_dvd_s : q₀ ∣ P.s := by
    rcases hq₀_pr.dvd_mul.mp ha1 with hs | hv2
    · exact hs
    · exact absurd (hq₀_pr.dvd_of_dvd_pow hv2) hq₀_ndvd_v
  set s' : ℕ := P.s / q₀
  have hs_eq : P.s = q₀ * s' := (Nat.mul_div_cancel' hq₀_dvd_s).symm
  have hs'_pos : 0 < s' := by
    rcases Nat.eq_zero_or_pos s' with h0 | hp
    · rw [h0, mul_zero] at hs_eq; have := P.hs_pos; omega
    · exact hp
  have hh'_eq_sv : h' = s' * P.v ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hq₀_pr.pos
    rw [← hh'_eq, hs_eq]; ring
  have hq₀_ndvd_s' : ¬ (q₀ ∣ s') := fun hd ↦ hq₀_ndvd_h' (hh'_eq_sv ▸ dvd_mul_of_dvd_left hd _)
  have habc_s' : q₀ ^ (2 * e₀) + (μ * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * s' * P.v ^ 2 := by
    rw [habc_eq, hh'_eq_sv]; ring
  -- Step 9: Sharp `(K', q₀)` power laws for `e₀ ∈ {2, 3, 5}` using `61 ≤ q₀` (`50 * μ * K'^2 < 51 * q₀`)!
  have hpow2 : e₀ = 2 → 3 * K' ^ 6 < q₀ ^ 2 := fun he2 ↦ by
    have h := a1_power_law_from_pinch_dw5 (e₀ := e₀) (c := 3) (by omega) he₀_ge2
      h50_pinch hrec_bound (by rw [he2]; norm_num)
    simpa only [he2] using h
  have hpow3 : e₀ = 3 → 4 * K' ^ 10 < q₀ ^ 4 := fun he3 ↦ by
    have h := a1_power_law_from_pinch_dw5 (e₀ := e₀) (c := 4) (by omega) he₀_ge2
      h50_pinch hrec_bound (by rw [he3]; norm_num)
    simpa only [he3] using h
  have hpow5 : e₀ = 5 → 5 * K' ^ 18 < q₀ ^ 8 := fun he5 ↦ by
    have h := a1_power_law_from_pinch_dw5 (e₀ := e₀) (c := 5) (by omega) he₀_ge2
      h50_pinch hrec_bound (by rw [he5]; norm_num)
    simpa only [he5] using h
  exact ⟨hq₀_mod3, he₀_ge2, he₀_ne4, hr₀_pr, hK'_ge3, h5K2_lt, hq₀_ge61,
    ⟨μ, hμ_even, hμ_ge6, hμ_mod3_ne1, hr₀_ndvd_μ, hg_eq, hμ_rec,
      he₀_even_mod4, hq₀_mod4_3, hr₀_le_quot, hrec_bound, h50_pinch, hsmall_e2, hsmall_e3,
      ⟨s', hs'_pos, hs_eq, hq₀_ndvd_v, hq₀_ndvd_s', habc_s', habc_cop⟩⟩,
    hpow2, hpow3, hpow5⟩

/-- **[Block 3 — Theorem 3.2 (100% Unconditional Finiteness of Slice (ii) `a = 1` for Bounded `(e₀, μ)`)]**:
For ANY bounds `E₀, M₀ : ℕ`, there exists an explicit `B : ℕ` such that EVERY Exact Tier C OPN
with `P.α = 1`, `a = 1` (`q₀ ∣ P.s * P.v ^ 2`), `P.m.factorization q₀ ≤ E₀`, and
`eulerGeneratorCofactor P q₀ ≤ M₀ * q₀` (equivalently `μ ≤ M₀`) satisfies `n ≤ B`!
Combines `5 * r₀ * q₀ < 7 * μ ^ (2 * e₀ - 1)` with Block 1's `(q₀, e₀)` finiteness engine! -/
theorem slice_ii_a1_bounded_e0_mu_finite_unconditional (E₀ M₀ : ℕ) :
    ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 →
        ∀ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
          q₀ ∣ P.s * P.v ^ 2 →
          P.m.factorization q₀ ≤ E₀ →
          eulerGeneratorCofactor P q₀ ≤ M₀ * q₀ →
          n ≤ B := by
  set Q₀ : ℕ := 7 * (max 1 M₀) ^ (2 * E₀)
  set R : ℕ := 9 * Q₀ ^ (2 * E₀ + 4)
  refine ⟨(R ^ R) ^ 2, ?_⟩
  intro n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd ha1 he₀_le hg_le
  obtain ⟨_, he₀_ge2, _, _, _, _, hq₀_ge61, ⟨μ, _, _, _, _, hg_eq, _, _, _, _, hrec_bd, _, _, _, _⟩, _, _, _⟩ :=
    slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  have hμ_le_M₀ : μ ≤ M₀ := by
    by_contra hgt
    have hge : M₀ + 1 ≤ μ := by omega
    have hmul : (M₀ + 1) * q₀ ≤ μ * q₀ := Nat.mul_le_mul_right q₀ hge
    have : M₀ * q₀ < μ * q₀ - 1 := by
      have h1 : M₀ * q₀ + q₀ = (M₀ + 1) * q₀ := by ring
      omega
    omega
  have hq₀_le : q₀ ≤ Q₀ := by
    have h1 : q₀ ≤ 7 * μ ^ (2 * P.m.factorization q₀ - 1) := by
      have : q₀ ≤ 5 * (2 * P.m.factorization q₀ + 1) * q₀ := by nlinarith
      exact le_trans this hrec_bd.le
    calc
      q₀ ≤ 7 * μ ^ (2 * P.m.factorization q₀ - 1) := h1
      _ ≤ 7 * (max 1 M₀) ^ (2 * E₀) :=
          Nat.mul_le_mul_left 7
            (le_trans (Nat.pow_le_pow_left (le_trans hμ_le_M₀ (le_max_right 1 M₀)) _)
              (Nat.pow_le_pow_right (le_max_left 1 M₀) (by omega)))
  exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_le he₀_le

/-! ### Block 4 — Slice (ii) `a = 1` 0-`Poly` `EffectiveABC` & `BakerExplicitABC` Crush -/

private theorem bigOmega_mul_dw5 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_dw5 {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  unfold bigOmega
  rw [Nat.primeFactorsList_prime hp]
  rfl

private theorem bigOmega_pow_dw5 {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    bigOmega (a ^ k) = k * bigOmega a := by
  induction k with
  | zero =>
    unfold bigOmega
    simp only [pow_zero, Nat.primeFactorsList_one, List.length_nil, zero_mul]
  | succ k ih =>
    rw [pow_succ, bigOmega_mul_dw5 (pow_ne_zero k ha) ha, ih, Nat.succ_mul]

private theorem bigOmega_radical_eq_omega_dw5 (m : ℕ) :
    bigOmega (radical m) = omega m := by
  unfold radical omega
  have hprod_big : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → bigOmega (∏ p ∈ S, p) = S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      unfold bigOmega
      simp only [Finset.prod_empty, Nat.primeFactorsList_one, List.length_nil, Finset.card_empty]
    | @insert a s ha ih =>
      intro hpr
      have ha_pr := hpr a (Finset.mem_insert_self a s)
      have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hpr p (Finset.mem_insert_of_mem hp)
      have hs_pos : 0 < ∏ p ∈ s, p := Finset.prod_pos fun p hp ↦ (hs_pr p hp).pos
      rw [Finset.prod_insert ha, bigOmega_mul_dw5 ha_pr.ne_zero hs_pos.ne',
        bigOmega_prime_dw5 ha_pr, ih hs_pr, Finset.card_insert_of_notMem ha, add_comm]
  exact hprod_big m.primeFactors fun p hp ↦ Nat.prime_of_mem_primeFactors hp

private theorem pow_bigOmega_le_of_min_prime_dw5 {b x : ℕ} (hx : x ≠ 0)
    (hmin : ∀ p ∈ x.primeFactorsList, b ≤ p) :
    b ^ bigOmega x ≤ x := by
  have hgen : ∀ l : List ℕ, (∀ p ∈ l, b ≤ p) → b ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p l ih =>
      intro h
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq ↦ h q (List.mem_cons_of_mem p hq))
  unfold bigOmega
  conv_rhs => rw [← Nat.prod_primeFactorsList hx]
  exact hgen x.primeFactorsList hmin

private theorem ochem_rao_K_prime_lower_bound_dw5
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let K' := nonGeneratorExcess P q₀
    29 - e₀ ≤ bigOmega K' ∧
    3 ^ (29 - e₀) ≤ K' ∧
    (¬ (3 ∣ n) → 5 ^ (29 - e₀) ≤ K' ∧ (3 ≤ K' → 5 ≤ K')) := by
  intro e₀ K'
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hOR_lin : 2 * omega n + 55 ≤ bigOmega n := (hORu n hodd hperf).2.2
  have hω_n : omega n = 1 + omega P.m := by
    have h := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  have hΩ_n : bigOmega n = 1 + 2 * bigOmega P.m := by
    conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
    rw [bigOmega_mul_dw5 P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      bigOmega_prime_dw5 P.hp_prime, bigOmega_pow_dw5 hm_pos.ne' 2]
  have hΩ_m : bigOmega P.m = bigOmega K + omega P.m := by
    conv_lhs => rw [← hKm]
    rw [bigOmega_mul_dw5 hK_pos.ne' hrad_pos.ne', bigOmega_radical_eq_omega_dw5 P.m]
  have hΩ_K : 28 ≤ bigOmega K := by omega
  have hK_eq : K = q₀ ^ (e₀ - 1) * K' :=
    (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
  have hK'_pos : 0 < K' := by
    rcases Nat.eq_zero_or_pos K' with h0 | hp
    · rw [h0, mul_zero] at hK_eq; omega
    · exact hp
  have hΩ_K' : 29 - e₀ ≤ bigOmega K' := by
    have h1 : bigOmega K = (e₀ - 1) + bigOmega K' := by
      rw [hK_eq, bigOmega_mul_dw5 (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne',
        bigOmega_pow_dw5 hq₀_pr.ne_zero, bigOmega_prime_dw5 hq₀_pr, mul_one]
    have he1 : 1 ≤ e₀ :=
      (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
    omega
  have hK'_dvd_m : K' ∣ P.m :=
    dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [hK_eq, mul_comm]⟩ ⟨radical P.m, hKm.symm⟩
  have hK'_odd : Odd K' := odd_of_dvd_odd_dw5 hm_odd hK'_dvd_m
  have h3_pow : 3 ^ (29 - e₀) ≤ K' := by
    refine le_trans (Nat.pow_le_pow_right (by decide) hΩ_K') ?_
    refine pow_bigOmega_le_of_min_prime_dw5 hK'_pos.ne' fun r hr ↦ ?_
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactorsList hr
    have hr_odd : Odd r := odd_of_dvd_odd_dw5 hK'_odd (Nat.dvd_of_mem_primeFactorsList hr)
    have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
  have hnot3 : ¬ (3 ∣ n) → 5 ^ (29 - e₀) ≤ K' ∧ (3 ≤ K' → 5 ≤ K') := by
    intro h3nd
    have h3_ndvd_K' : ¬ (3 ∣ K') := fun h3K' ↦ by
      have h3m : 3 ∣ P.m := dvd_trans h3K' hK'_dvd_m
      have h3n : 3 ∣ n := by
        conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
        exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _
      exact h3nd h3n
    refine ⟨?_, fun h3le ↦ ?_⟩
    · refine le_trans (Nat.pow_le_pow_right (by decide) hΩ_K') ?_
      refine pow_bigOmega_le_of_min_prime_dw5 hK'_pos.ne' fun r hr ↦ ?_
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactorsList hr
      have hr_dvd : r ∣ K' := Nat.dvd_of_mem_primeFactorsList hr
      have hr_odd : Odd r := odd_of_dvd_odd_dw5 hK'_odd hr_dvd
      have hr_ne3 : r ≠ 3 := fun h ↦ h3_ndvd_K' (h ▸ hr_dvd)
      have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
    · rcases hK'_odd with ⟨t, ht⟩
      have hne3 : K' ≠ 3 := fun h ↦ h3_ndvd_K' (h.symm ▸ dvd_refl 3)
      omega
  exact ⟨hΩ_K', h3_pow, hnot3⟩

private theorem baker_to_effective_quarter_quarter_dw5
    {C : ℝ} (hC : 0 < C)
    (hBaker : ∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c) (hcop : Nat.Coprime a b) :
    (c : ℝ) < (20381853 * C) * (radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2) := by
  have habc := hBaker (1 / 4 : ℝ) (by norm_num) a b c ha hb hsum hcop
  have hc_pos : 0 < c := by omega
  have hM_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc_pos.ne'
  have habs := baker_prime_prod_absorption (ε₀ := 1 / 4) (δ := 1 / 4) (by norm_num) (by norm_num) hM_ne
  have hcert : bakerPrimeProdFactor (1 / 4) (1 / 4) ≤ 20381853 :=
    baker_prime_prod_quarter_quarter_cert.2
  have hrad_pos : (0 : ℝ) < (radical (a * b * c) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self hM_ne).2
  calc
    (c : ℝ) < C * (1 / 4 : ℝ) ^ (-(omega (a * b * c) : ℤ)) *
        (radical (a * b * c) : ℝ) ^ (1 + (1 / 4 : ℝ)) := habc
    _ ≤ C * (bakerPrimeProdFactor (1 / 4) (1 / 4) * (radical (a * b * c) : ℝ) ^ (1 / 4 : ℝ)) *
        (radical (a * b * c) : ℝ) ^ (1 + (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habs hC.le) (by positivity)
    _ ≤ C * (20381853 * (radical (a * b * c) : ℝ) ^ (1 / 4 : ℝ)) *
        (radical (a * b * c) : ℝ) ^ (1 + (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcert (by positivity)) hC.le) (by positivity)
    _ = (20381853 * C) * ((radical (a * b * c) : ℝ) ^ (1 / 4 : ℝ) *
        (radical (a * b * c) : ℝ) ^ (1 + (1 / 4 : ℝ))) := by ring
    _ = (20381853 * C) * (radical (a * b * c) : ℝ) ^ ((3 : ℝ) / 2) := by
        rw [← Real.rpow_add hrad_pos]
        congr 2; norm_num

private theorem radical_le_self_dw5 {m : ℕ} (hm : 0 < m) : radical m ≤ m :=
  Nat.le_of_dvd hm (radical_dvd_self hm.ne').1

private theorem rpow_25_24_pow48_dw5 (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 + (1 / 24 : ℝ))) ^ (48 : ℕ) = (x ^ 2) ^ 25 := by
  rw [← Real.rpow_natCast _ 48, ← Real.rpow_mul hx, ← pow_mul, ← Real.rpow_natCast x (2 * 25)]
  congr 1; norm_num

private theorem rpow_3_2_pow4_dw5 (x : ℝ) (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) = (x ^ 2) ^ 3 := by
  rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hx, ← pow_mul, ← Real.rpow_natCast x (2 * 3)]
  congr 1; norm_num

private theorem pow_ten_lt_pow_three_mul3_dw5 {k m : ℕ} (hk : 0 < k) (hm : 3 * k ≤ m) :
    (10 : ℝ) ^ k < (3 : ℝ) ^ m := by
  calc
    (10 : ℝ) ^ k < ((3 : ℝ) ^ 3) ^ k :=
        pow_lt_pow_left₀ (by norm_num : (10 : ℝ) < (3 : ℝ) ^ 3) (by positivity) hk.ne'
    _ = (3 : ℝ) ^ (3 * k) := by rw [← pow_mul]
    _ ≤ (3 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

private theorem pow_ten_lt_pow_five_3_2_dw5 {k m : ℕ} (hk : 0 < k) (hm : 3 * k ≤ m) :
    (10 : ℝ) ^ (2 * k) < (5 : ℝ) ^ m := by
  calc
    (10 : ℝ) ^ (2 * k) = ((10 : ℝ) ^ 2) ^ k := by rw [pow_mul]
    _ < ((5 : ℝ) ^ 3) ^ k :=
        pow_lt_pow_left₀ (by norm_num : (10 : ℝ) ^ 2 < (5 : ℝ) ^ 3) (by positivity) hk.ne'
    _ = (5 : ℝ) ^ (3 * k) := by rw [← pow_mul]
    _ ≤ (5 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm

private theorem pow_ten_lt_pow_base_dw5 {b k m : ℕ} (hb : 10 < b) (hk : 0 < k) (hm : k ≤ m) :
    (10 : ℝ) ^ k < (b : ℝ) ^ m := by
  have hb_r : (10 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hb_r (by positivity) hk.ne') (pow_le_pow_right₀ hb1 hm)

private theorem pow_ten2_lt_pow_base_dw5 {b k m : ℕ} (hb : 100 < b) (hk : 0 < k) (hm : k ≤ m) :
    (10 : ℝ) ^ (2 * k) < (b : ℝ) ^ m := by
  have hb_r : (10 : ℝ) ^ 2 < (b : ℝ) := by
    have : (100 : ℝ) < (b : ℝ) := by exact_mod_cast hb
    linarith
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by linarith
  rw [pow_mul]
  exact lt_of_lt_of_le (pow_lt_pow_left₀ hb_r (by positivity) hk.ne') (pow_le_pow_right₀ hb1 hm)

private theorem slice_ii_a1_radical_sq_bound_dw5
    {n q₀ μ s' : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (h61 : 61 ≤ q₀) (he2 : 2 ≤ P.m.factorization q₀) (hμ6 : 6 ≤ μ) (hs'_pos : 0 < s')
    (_hg_eq : eulerGeneratorCofactor P q₀ = μ * q₀ - 1)
    (h50 : 50 * μ * (nonGeneratorExcess P q₀) ^ 2 < 51 * q₀)
    (habc : q₀ ^ (2 * P.m.factorization q₀) + (μ * (q₀ - 1) - 1) =
      2 * (q₀ - 1) * eulerGeneratorCofactor P q₀ * s' * P.v ^ 2) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let K' := nonGeneratorExcess P q₀
    let A := q₀ ^ (2 * e₀)
    let B := μ * (q₀ - 1) - 1
    let C := 2 * (q₀ - 1) * g * s' * P.v ^ 2
    0 < A ∧ 0 < B ∧ A < C ∧
    (radical (A * B * C)) ^ 2 * K' ^ 6 < q₀ ^ (2 * e₀ + 9) * s' := by
  intro e₀ g K' A B C
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
  have hA_pos : 0 < A := pow_pos hq₀_pr.pos _
  have hB_pos : 0 < B := by
    have : 6 * 60 ≤ μ * (q₀ - 1) := Nat.mul_le_mul hμ6 (by omega)
    dsimp only [B]; omega
  have hA_lt_C : A < C := by
    have : A + B = C := habc
    omega
  -- Since `q₀` is odd, `2 ∣ q₀ - 1`, so `(A * B * C).primeFactors ⊆ (q₀ * B * (q₀ - 1) * g * s' * P.v).primeFactors`.
  set R_ub : ℕ := q₀ * B * (q₀ - 1) * g * s' * P.v
  have hR_pos : 0 < R_ub :=
    mul_pos (mul_pos (mul_pos (mul_pos (mul_pos hq₀_pr.pos hB_pos) (by omega)) hg_pos) hs'_pos) P.hv_pos
  have hrad_le_R : radical (A * B * C) ≤ R_ub := by
    have hsub : (A * B * C).primeFactors ⊆ R_ub.primeFactors := by
      intro r hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have hr_dvd := Nat.dvd_of_mem_primeFactors hr
      refine (Nat.mem_primeFactors_of_ne_zero hR_pos.ne').mpr ⟨hr_pr, ?_⟩
      dsimp only [A, C, R_ub] at hr_dvd ⊢
      rcases hr_pr.dvd_mul.mp hr_dvd with hAB | hC
      · rcases hr_pr.dvd_mul.mp hAB with hqpow | hB_d
        · have hrq : r ∣ q₀ := hr_pr.dvd_of_dvd_pow hqpow
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hrq _) _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB_d _) _) _) _) _
      · rcases hr_pr.dvd_mul.mp hC with h1 | hv2
        · rcases hr_pr.dvd_mul.mp h1 with h2 | hs'd
          · rcases hr_pr.dvd_mul.mp h2 with h3 | hgd
            · rcases hr_pr.dvd_mul.mp h3 with h2d | hq1d
              · have h2_dvd_q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
                have hr_q1 : r ∣ q₀ - 1 := dvd_trans h2d h2_dvd_q1
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_q1 _) _) _) _
              · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hs'd _) _
        · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hv2) _
    have h1 : radical (A * B * C) ≤ radical R_ub := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (radical_le_self_dw5 hR_pos)
  -- `2 * (rad(ABC)) ^ 2 ≤ q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s' * C`.
  have h2rad2 : 2 * (radical (A * B * C)) ^ 2 ≤ q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s' * C := by
    calc
      2 * (radical (A * B * C)) ^ 2
        ≤ 2 * R_ub ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_le_R 2)
      _ = q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s' * (2 * (q₀ - 1) * g * s' * P.v ^ 2) := by
          dsimp only [R_ub]; ring
  -- `50 * B * K' ^ 2 < 51 * q₀ ^ 2` (since `B < μ * q₀`).
  have hB_lt_μq : B < μ * q₀ := by
    have : μ * (q₀ - 1) < μ * q₀ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    dsimp only [B]; omega
  have h50B : 50 * B * K' ^ 2 < 51 * q₀ ^ 2 := by
    calc
      50 * B * K' ^ 2 ≤ 50 * (μ * q₀) * K' ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 hB_lt_μq.le)
      _ = (50 * μ * K' ^ 2) * q₀ := by ring
      _ < (51 * q₀) * q₀ := Nat.mul_lt_mul_of_pos_right h50 hq₀_pr.pos
      _ = 51 * q₀ ^ 2 := by ring
  -- `100 * C < 101 * A` (since `B < g < q₀ ^ 2` and `100 * q₀ ^ 2 < q₀ ^ 4 ≤ A`).
  have hB_lt_q2 : B < q₀ ^ 2 := by
    have hK'3 : 3 ≤ K' := nonGeneratorExcess_ge_three_of_ne_three_dw5 hodd hperf P hα1 hq₀ (by omega)
    have hμ_lt_q : μ < q₀ := by
      have h50' : 50 * μ * K' ^ 2 < 51 * q₀ := h50
      have h9 : 9 ≤ K' ^ 2 := by nlinarith
      have : 50 * μ * 9 ≤ 50 * μ * K' ^ 2 := Nat.mul_le_mul_left _ h9
      omega
    have : μ * (q₀ - 1) < q₀ * q₀ := Nat.mul_lt_mul_of_lt_of_le' hμ_lt_q (by omega) (by omega)
    dsimp only [B]; rw [sq]; omega
  have h100C : 100 * C < 101 * A := by
    have hq2_le : 100 * q₀ ^ 2 < A := by
      have h100_lt : 100 < q₀ ^ 2 := by nlinarith
      have hq4_le : q₀ ^ 4 ≤ A := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
      calc
        100 * q₀ ^ 2 < q₀ ^ 2 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right h100_lt (pow_pos hq₀_pr.pos 2)
        _ = q₀ ^ 4 := by ring
        _ ≤ A := hq4_le
    have hsum : A + B = C := habc
    omega
  -- Combine: `500000 * rad^2 * K'^6 < 262701 * q₀^(2e₀ + 9) * s' < 500000 * q₀^(2e₀ + 9) * s'`.
  have h500k : 500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6) < 500000 * (q₀ ^ (2 * e₀ + 9) * s') := by
    have hstep1 : 500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6) ≤
        q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s' * (100 * C) := by
      calc
        500000 * ((radical (A * B * C)) ^ 2 * K' ^ 6)
          = 250000 * K' ^ 6 * (2 * (radical (A * B * C)) ^ 2) := by ring
        _ ≤ 250000 * K' ^ 6 * (q₀ ^ 2 * B ^ 2 * ((q₀ - 1) * g) * s' * C) :=
            Nat.mul_le_mul_left _ h2rad2
        _ = q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s' * (100 * C) := by ring
    have hstep2 : q₀ ^ 2 * (50 * B * K' ^ 2) ^ 2 * ((q₀ - 1) * g * K' ^ 2) * s' * (100 * C) <
        q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s' * (101 * A) := by
      have h1 : (50 * B * K' ^ 2) ^ 2 < (51 * q₀ ^ 2) ^ 2 :=
        Nat.pow_lt_pow_left h50B (by decide)
      have h2 := Nat.mul_lt_mul_of_lt_of_le'
        (Nat.mul_lt_mul_of_pos_left h1 (pow_pos hq₀_pr.pos 2)) hpinch.le
        (mul_pos (mul_pos (by omega) hg_pos) (pow_pos (by
          have := nonGeneratorExcess_ge_three_of_ne_three_dw5 hodd hperf P hα1 hq₀ (by omega); omega) 2))
      exact Nat.mul_lt_mul_of_lt_of_le'
        (Nat.mul_lt_mul_of_pos_right h2 hs'_pos) h100C.le (mul_pos (by decide) (by omega))
    have hstep3 : q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s' * (101 * A) <
        500000 * (q₀ ^ (2 * e₀ + 9) * s') := by
      have hpow_eq : q₀ ^ 2 * (51 * q₀ ^ 2) ^ 2 * q₀ ^ 3 * s' * (101 * A) =
          262701 * (q₀ ^ (2 * e₀ + 9) * s') := by
        dsimp only [A]
        rw [show 2 * e₀ + 9 = 2 * e₀ + 2 + 4 + 3 by omega, pow_add, pow_add, pow_add]
        ring
      rw [hpow_eq]
      exact Nat.mul_lt_mul_of_pos_right (by decide : 262701 < 500000) (mul_pos (pow_pos hq₀_pr.pos _) hs'_pos)
    exact lt_trans (lt_of_le_of_lt hstep1 hstep2) hstep3
  exact ⟨hA_pos, hB_pos, hA_lt_C, Nat.lt_of_mul_lt_mul_left h500k⟩

/-- **[Block 4 — Theorem 4.1 (Slice (ii) `a = 1` 0-`Poly` `EffectiveABC` & `BakerExplicitABC` Crush)]**:
Across ALL Slice (ii) `a = 1` Exact Tier C OPNs (`3 ∣ n` allowed, unbounded `μ`!):
1. Sharp coprime *abc* triple `A + B = C` with `q₀ ^ (2 * e₀) < C` and
   `(radical (A * B * C)) ^ 2 * K' ^ 6 < q₀ ^ (2 * e₀ + 9) * (P.s / q₀)`;
2. Total 0-`Poly` finiteness under `EffectiveABCConjectureStmt K` for fixed `5 ≤ e₀` and ANY
   `θ < 2 * e₀ - 9` with `((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ θ`;
3. Direct `→ False` for `P.s = q₀` (`s' = 1`, `3 ∣ n` allowed!) under `OchemRaoUpdatedLowerBoundStmt`:
   - `EffectiveABCConjectureStmt K` with `5 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 10 → False`;
   - `BakerExplicitABC` with `14 ≤ e₀ ∧ C ≤ 6 / 5 → False`! -/
theorem slice_ii_a1_abc_master_bound :
    -- (1) Exact coprime triple & radical bound
    (∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ ∣ P.s * P.v ^ 2 →
      ∃ A B C s' : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
        P.s = q₀ * s' ∧ 0 < s' ∧ q₀ ^ (2 * P.m.factorization q₀) < C ∧
        (radical (A * B * C)) ^ 2 * (nonGeneratorExcess P q₀) ^ 6 <
          q₀ ^ (2 * P.m.factorization q₀ + 9) * s') ∧
    -- (2) Total 0-Poly finiteness for `s' ≤ q₀ ^ θ` (`5 ≤ e₀`, `θ < 2 * e₀ - 9`)
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (e₀ : ℕ), 5 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 9 →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → q₀ ∣ P.s * P.v ^ 2 →
          ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B) ∧
    -- (3) Direct `→ False` for `P.s = q₀` (`3 ∣ n` allowed) under Ochem–Rao + ABC / Baker
    (OchemRaoUpdatedLowerBoundStmt →
      ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.s = q₀ →
        (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
          5 ≤ P.m.factorization q₀ → K (1 / 24) ≤ (10 : ℝ) ^ 10 → False) ∧
        (∀ C : ℝ, 0 < C →
          (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
            (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
          14 ≤ P.m.factorization q₀ → C ≤ 6 / 5 → False)) := by
  -- Part 1
  have hpart1 : ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ ∣ P.s * P.v ^ 2 →
      ∃ A B C s' : ℕ, 0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧
        P.s = q₀ * s' ∧ 0 < s' ∧ q₀ ^ (2 * P.m.factorization q₀) < C ∧
        (radical (A * B * C)) ^ 2 * (nonGeneratorExcess P q₀) ^ 6 <
          q₀ ^ (2 * P.m.factorization q₀ + 9) * s' := by
    intro n q₀ hodd hperf P hα1 htierC hq₀ hp_dvd ha1
    obtain ⟨_, he2, _, _, _, _, hq61,
      ⟨μ, _, hμ6, _, _, hg_eq, _, _, _, _, _, h50, _, _,
        ⟨s', hs'_pos, hs_eq, _, _, habc_s', habc_cop⟩⟩, _, _, _⟩ :=
      slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
    obtain ⟨hA_pos, hB_pos, hA_lt_C, hrad_bd⟩ :=
      slice_ii_a1_radical_sq_bound_dw5 hodd hperf P hα1 htierC hq₀ hp_dvd hq61 he2 hμ6 hs'_pos
        hg_eq h50 habc_s'
    exact ⟨q₀ ^ (2 * P.m.factorization q₀), μ * (q₀ - 1) - 1,
      2 * (q₀ - 1) * eulerGeneratorCofactor P q₀ * s' * P.v ^ 2, s',
      hA_pos, hB_pos, habc_s', habc_cop, hs_eq, hs'_pos, hA_lt_C, hrad_bd⟩
  -- Part 2
  have hpart2 : ∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (e₀ : ℕ), 5 ≤ e₀ → ∀ (θ : ℝ), θ < 2 * (e₀ : ℝ) - 9 →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) → q₀ ∣ P.s * P.v ^ 2 →
          ((P.s / q₀ : ℕ) : ℝ) ≤ (q₀ : ℝ) ^ θ → n ≤ B := by
    intro K hABC e₀ he5 θ hθ
    set θ' : ℝ := max 0 θ
    have hθ'_lt : θ' < 2 * (e₀ : ℝ) - 9 := max_lt (by
      have : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he5
      linarith) hθ
    set δ : ℝ := (2 * (e₀ : ℝ) - 9 - θ') / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    have hden_pos : 0 < 2 * (e₀ : ℝ) + 9 + θ' := by
      have : (0 : ℝ) ≤ θ' := le_max_left 0 θ
      have : (5 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he5
      linarith
    set ε : ℝ := δ / (2 * (e₀ : ℝ) + 9 + θ')
    have hε_pos : 0 < ε := div_pos hδ_pos hden_pos
    have hexp_ge : δ ≤ (2 * (e₀ : ℝ) - 9 - θ') - (2 * (e₀ : ℝ) + 9 + θ') * ε := by
      dsimp only [ε]
      rw [mul_div_cancel₀ _ hden_pos.ne']
      dsimp only [δ]; linarith
    obtain ⟨hK_pos, hK⟩ := hABC ε hε_pos
    set Q₀ : ℕ := ⌊((K ε) ^ 2) ^ (1 / δ)⌋₊
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, ?_⟩
    intro n hodd hperf htierC P hα1 q₀ hq₀ he_eq hp_dvd ha1 hs'_le
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he_eq]
    obtain ⟨A, B, C, s', hA_pos, hB_pos, hsum, hcop, hs_eq, hs'_pos, hC_gt, hrad_bd⟩ :=
      hpart1 hodd hperf P hα1 htierC hq₀ hp_dvd' ha1
    rw [he_eq] at hC_gt hrad_bd
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := Nat.one_le_cast.mpr hq₀_pr.one_le
    have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
    have hs'_eq_div : P.s / q₀ = s' := by
      rw [hs_eq, Nat.mul_div_cancel_left s' hq₀_pr.pos]
    rw [hs'_eq_div] at hs'_le
    have hs'_le' : (s' : ℝ) ≤ (q₀ : ℝ) ^ θ' :=
      le_trans hs'_le (Real.rpow_le_rpow_of_exponent_le hq₀_ge1 (le_max_right 0 θ))
    have hK'_ge1 : 1 ≤ nonGeneratorExcess P q₀ := by
      have h3 := (slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd' ha1).2.2.2.2.1
      omega
    have hrad_sq_le : ((radical (A * B * C) : ℝ) ^ 2) ≤ (q₀ : ℝ) ^ (2 * e₀ + 9) * (s' : ℝ) := by
      have hnat : (radical (A * B * C)) ^ 2 ≤ q₀ ^ (2 * e₀ + 9) * s' := by
        have h1 : (radical (A * B * C)) ^ 2 * 1 ^ 6 ≤
            (radical (A * B * C)) ^ 2 * (nonGeneratorExcess P q₀) ^ 6 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK'_ge1 6)
        omega
      exact_mod_cast hnat
    have habc := hK A B C hA_pos hB_pos hsum hcop
    have hq_4e : (q₀ : ℝ) ^ (4 * e₀) < (K ε) ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 9) * (s' : ℝ)) ^ (1 + ε) := by
      have hC_gt_r : (q₀ : ℝ) ^ (2 * e₀) < (C : ℝ) := by exact_mod_cast hC_gt
      have h1 := lt_trans hC_gt_r habc
      have hsq := pow_lt_pow_left₀ h1 (by positivity) (by decide : 2 ≠ 0)
      calc
        (q₀ : ℝ) ^ (4 * e₀) = ((q₀ : ℝ) ^ (2 * e₀)) ^ 2 := by rw [← pow_mul]; congr 1; ring
        _ < (K ε * (radical (A * B * C) : ℝ) ^ (1 + ε)) ^ 2 := hsq
        _ = (K ε) ^ 2 * ((radical (A * B * C) : ℝ) ^ 2) ^ (1 + ε) := by
            rw [mul_pow, ← Real.rpow_natCast ((radical _ : ℝ) ^ (1 + ε)) 2,
              ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm (1 + ε),
              Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
        _ ≤ (K ε) ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 9) * (s' : ℝ)) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hrad_sq_le (by linarith)) (by positivity)
    have hq_δ : (q₀ : ℝ) ^ δ < (K ε) ^ 2 := by
      have h1 : (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) - 9 - θ') - (2 * (e₀ : ℝ) + 9 + θ') * ε) < (K ε) ^ 2 := by
        have hmul : (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) - 9 - θ') - (2 * (e₀ : ℝ) + 9 + θ') * ε) *
            (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9 + θ') * (1 + ε)) <
            (K ε) ^ 2 * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9 + θ') * (1 + ε)) := by
          rw [← Real.rpow_add hq₀_pos_r]
          have hexp : ((2 * (e₀ : ℝ) - 9 - θ') - (2 * (e₀ : ℝ) + 9 + θ') * ε) +
              (2 * (e₀ : ℝ) + 9 + θ') * (1 + ε) = ((4 * e₀ : ℕ) : ℝ) := by
            push_cast; ring
          rw [hexp, Real.rpow_natCast]
          calc
            (q₀ : ℝ) ^ (4 * e₀) < (K ε) ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 9) * (s' : ℝ)) ^ (1 + ε) := hq_4e
            _ ≤ (K ε) ^ 2 * ((q₀ : ℝ) ^ (2 * e₀ + 9) * (q₀ : ℝ) ^ θ') ^ (1 + ε) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (by positivity)
                    (mul_le_mul_of_nonneg_left hs'_le' (by positivity)) (by linarith)) (by positivity)
            _ = (K ε) ^ 2 * (q₀ : ℝ) ^ ((2 * (e₀ : ℝ) + 9 + θ') * (1 + ε)) := by
                rw [← Real.rpow_natCast (q₀ : ℝ) (2 * e₀ + 9), ← Real.rpow_add hq₀_pos_r,
                  ← Real.rpow_mul hq₀_pos_r.le]
                push_cast; rfl
        exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos_r _).le
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hq₀_ge1 hexp_ge) h1
    have hq_lt_Q₀ : (q₀ : ℝ) < ((K ε) ^ 2) ^ (1 / δ) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hq_δ (one_div_pos.mpr hδ_pos)
      rwa [← Real.rpow_mul hq₀_pos_r.le, mul_one_div_cancel hδ_pos.ne', Real.rpow_one] at hpow
    have hq₀_le : q₀ ≤ Q₀ := Nat.le_floor hq_lt_Q₀.le
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le
  -- Part 3
  have hpart3 : OchemRaoUpdatedLowerBoundStmt →
      ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → P.s = q₀ →
        (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
          5 ≤ P.m.factorization q₀ → K (1 / 24) ≤ (10 : ℝ) ^ 10 → False) ∧
        (∀ C : ℝ, 0 < C →
          (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
            (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
          14 ≤ P.m.factorization q₀ → C ≤ 6 / 5 → False) := by
    intro hORu n q₀ hodd hperf P hα1 htierC hq₀ hp_dvd hs_eq
    have ha1 : q₀ ∣ P.s * P.v ^ 2 := by rw [hs_eq]; exact dvd_mul_right q₀ _
    obtain ⟨A, B, C, s', hA_pos, hB_pos, hsum, hcop, hs_mul, _, hC_gt, hrad_bd⟩ :=
      hpart1 hodd hperf P hα1 htierC hq₀ hp_dvd ha1
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hs'_eq1 : s' = 1 := by
      have : q₀ * s' = q₀ * 1 := by rw [← hs_mul, hs_eq, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hq₀_pr.pos this
    rw [hs'_eq1, mul_one] at hrad_bd
    set e₀ : ℕ := P.m.factorization q₀
    set K' : ℕ := nonGeneratorExcess P q₀
    obtain ⟨_, _, _, _, hK'_ge3, h5K2_lt, hq61, _, _, _, _⟩ :=
      slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
    have hK'_or : 3 ^ (29 - e₀) ≤ K' :=
      (ochem_rao_K_prime_lower_bound_dw5 hORu hodd hperf P hα1 hq₀ hp_dvd).2.1
    have hK'2_lt_q₀ : K' ^ 2 < q₀ := by
      have h5K' : 5 * K' ^ 2 < q₀ := h5K2_lt
      omega
    have hrad_r : ((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6 < (q₀ : ℝ) ^ (2 * e₀ + 9) := by
      exact_mod_cast hrad_bd
    have hC_gt_r : (q₀ : ℝ) ^ (2 * e₀) < (C : ℝ) := by exact_mod_cast hC_gt
    constructor
    · -- (3a) `EffectiveABC` at `ε = 1 / 24`, `5 ≤ e₀`, `K(1/24) ≤ 10^10`
      intro K hABC he5 hK10
      obtain ⟨hK_pos, hK⟩ := hABC (1 / 24 : ℝ) (by norm_num)
      have habc := lt_trans hC_gt_r (hK A B C hA_pos hB_pos hsum hcop)
      have h48 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
      have hpinch : (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 < (10 : ℝ) ^ 480 := by
        have hmul : ((q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 225) <
            (10 : ℝ) ^ 480 * (q₀ : ℝ) ^ (50 * e₀ + 225) := by
          have hrpow48 : ((radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ (48 : ℕ) =
              ((radical (A * B * C) : ℝ) ^ 2) ^ 25 :=
            rpow_25_24_pow48_dw5 _ (Nat.cast_nonneg _)
          have hrad25 : ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150 <
              (q₀ : ℝ) ^ (50 * e₀ + 225) := by
            calc
              ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150
                = (((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 25 := by ring
              _ < ((q₀ : ℝ) ^ (2 * e₀ + 9)) ^ 25 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
              _ = (q₀ : ℝ) ^ (50 * e₀ + 225) := by rw [← pow_mul]; congr 1; ring
          have hK48 : K (1 / 24) ^ 48 ≤ (10 : ℝ) ^ 480 := by
            calc
              K (1 / 24) ^ 48 ≤ ((10 : ℝ) ^ 10) ^ 48 := pow_le_pow_left₀ hK_pos.le hK10 48
              _ = (10 : ℝ) ^ 480 := by rw [← pow_mul]
          calc
            ((q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 225)
              = ((q₀ : ℝ) ^ (2 * e₀)) ^ 48 * (K' : ℝ) ^ 150 := by
                  rw [mul_right_comm, ← pow_add, ← pow_mul,
                    show (46 * e₀ - 225) + (50 * e₀ + 225) = 2 * e₀ * 48 by omega]
            _ < (K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ 48 * (K' : ℝ) ^ 150 :=
                mul_lt_mul_of_pos_right h48 (by positivity)
            _ = K (1 / 24) ^ 48 * (((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150) := by
                rw [mul_pow, hrpow48]; ring
            _ < (10 : ℝ) ^ 480 * (q₀ : ℝ) ^ (50 * e₀ + 225) :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK48 (by positivity))
                  (mul_lt_mul_of_pos_left hrad25 (by positivity))
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      -- Split `e₀ ≤ 27` vs `28 ≤ e₀`!
      by_cases hle27 : e₀ ≤ 27
      · have hquad : 3840 ≤ (92 * e₀ - 300) * (29 - e₀) := by
          zify [show 5 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 300 ≤ 92 * e₀ by omega,
            show e₀ ≤ 29 by omega]
          nlinarith
        have hLHS_ge : (10 : ℝ) ^ 480 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
          have hK'_r : (3 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
          have hK'2_r : (K' : ℝ) ^ 2 ≤ (q₀ : ℝ) := by exact_mod_cast hK'2_lt_q₀.le
          calc
            (10 : ℝ) ^ 480 < (3 : ℝ) ^ ((92 * e₀ - 300) * (29 - e₀)) :=
                pow_ten_lt_pow_three_mul3_dw5 (by decide) (by omega)
            _ = ((3 : ℝ) ^ (29 - e₀)) ^ (92 * e₀ - 300) := by rw [← pow_mul, mul_comm]
            _ ≤ (K' : ℝ) ^ (92 * e₀ - 300) := pow_le_pow_left₀ (by positivity) hK'_r _
            _ = ((K' : ℝ) ^ 2) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
                rw [← pow_mul, ← pow_add, show 92 * e₀ - 300 = 2 * (46 * e₀ - 225) + 150 by omega]
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'2_r _) (by positivity)
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
      · have hLHS_ge : (10 : ℝ) ^ 480 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
          have hq61_r : (61 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq61
          have hK'1_r : (1 : ℝ) ≤ (K' : ℝ) ^ 150 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K'))
          calc
            (10 : ℝ) ^ 480 < (61 : ℝ) ^ (46 * e₀ - 225) :=
                pow_ten_lt_pow_base_dw5 (by decide) (by decide) (by omega)
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) := pow_le_pow_left₀ (by positivity) hq61_r _
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := le_mul_of_one_le_right (by positivity) hK'1_r
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · -- (3b) `BakerExplicitABC` via `ε = 1 / 2` (`BPF(1/4, 1/4) ≤ 20381853`), `14 ≤ e₀`, `C ≤ 6 / 5`
      intro C_b hC_b hBaker he14 hC65
      have habc := lt_trans hC_gt_r (baker_to_effective_quarter_quarter_dw5 hC_b hBaker hA_pos hB_pos hsum hcop)
      have h4 := pow_lt_pow_left₀ habc (by positivity) (by decide : 4 ≠ 0)
      have hconst30 : (20381853 * (6 / 5 : ℝ)) ^ 4 ≤ (10 : ℝ) ^ 30 := by norm_num
      have hpinch : (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 < (10 : ℝ) ^ 30 := by
        have hmul : ((q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 27) <
            (10 : ℝ) ^ 30 * (q₀ : ℝ) ^ (6 * e₀ + 27) := by
          have hrpow4 : ((radical (A * B * C) : ℝ) ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) =
              ((radical (A * B * C) : ℝ) ^ 2) ^ 3 :=
            rpow_3_2_pow4_dw5 _ (Nat.cast_nonneg _)
          have hrad3 : ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18 <
              (q₀ : ℝ) ^ (6 * e₀ + 27) := by
            calc
              ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18
                = (((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 3 := by ring
              _ < ((q₀ : ℝ) ^ (2 * e₀ + 9)) ^ 3 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
              _ = (q₀ : ℝ) ^ (6 * e₀ + 27) := by rw [← pow_mul]; congr 1; ring
          have hC4 : (20381853 * C_b) ^ 4 ≤ (10 : ℝ) ^ 30 :=
            le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 4) hconst30
          calc
            ((q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 27)
              = ((q₀ : ℝ) ^ (2 * e₀)) ^ 4 * (K' : ℝ) ^ 18 := by
                  rw [mul_right_comm, ← pow_add, ← pow_mul,
                    show (2 * e₀ - 27) + (6 * e₀ + 27) = 2 * e₀ * 4 by omega]
            _ < ((20381853 * C_b) * (radical (A * B * C) : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 * (K' : ℝ) ^ 18 :=
                mul_lt_mul_of_pos_right h4 (by positivity)
            _ = (20381853 * C_b) ^ 4 * (((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18) := by
                rw [mul_pow, hrpow4]; ring
            _ < (10 : ℝ) ^ 30 * (q₀ : ℝ) ^ (6 * e₀ + 27) :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC4 (by positivity))
                  (mul_lt_mul_of_pos_left hrad3 (by positivity))
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      by_cases hle27 : e₀ ≤ 27
      · have hquad : 144 ≤ (4 * e₀ - 36) * (29 - e₀) := by
          zify [show 14 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 36 ≤ 4 * e₀ by omega,
            show e₀ ≤ 29 by omega]
          nlinarith
        have hLHS_ge : (10 : ℝ) ^ 30 < (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 := by
          have hK'_r : (3 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
          have hK'2_r : (K' : ℝ) ^ 2 ≤ (q₀ : ℝ) := by exact_mod_cast hK'2_lt_q₀.le
          calc
            (10 : ℝ) ^ 30 < (3 : ℝ) ^ ((4 * e₀ - 36) * (29 - e₀)) :=
                pow_ten_lt_pow_three_mul3_dw5 (by decide) (by omega)
            _ = ((3 : ℝ) ^ (29 - e₀)) ^ (4 * e₀ - 36) := by rw [← pow_mul, mul_comm]
            _ ≤ (K' : ℝ) ^ (4 * e₀ - 36) := pow_le_pow_left₀ (by positivity) hK'_r _
            _ = ((K' : ℝ) ^ 2) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 := by
                rw [← pow_mul, ← pow_add, show 4 * e₀ - 36 = 2 * (2 * e₀ - 27) + 18 by omega]
            _ ≤ (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'2_r _) (by positivity)
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
      · have hLHS_ge : (10 : ℝ) ^ 30 < (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 := by
          have hnat : 10 ^ 30 < q₀ ^ (2 * e₀ - 27) * K' ^ 18 := by
            have hnum : 10 ^ 30 < 61 ^ 29 * 3 ^ 18 := by norm_num
            calc
              10 ^ 30 < 61 ^ 29 * 3 ^ 18 := hnum
              _ ≤ q₀ ^ (2 * e₀ - 27) * K' ^ 18 :=
                  Nat.mul_le_mul
                    (le_trans (Nat.pow_le_pow_left hq61 29) (Nat.pow_le_pow_right (by omega) (by omega)))
                    (Nat.pow_le_pow_left hK'_ge3 18)
          exact_mod_cast hnat
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **[Block 4 — Theorem 4.2 (Slice (ii) `a = 1`, `¬ 3 ∣ n` Sharp Kills)]**:
When `¬ (3 ∣ n)` on Slice (ii) `a = 1`:
1. Unconditionally `n < 2 * q₀ ^ (6 * e₀ + 8)` and `5 ≤ K' ∧ 127 ≤ q₀`;
2. Under `OchemRaoUpdatedLowerBoundStmt` and `P.s = q₀`:
   - `EffectiveABCConjectureStmt K` with `5 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 25 → False`;
   - `BakerExplicitABC` with `14 ≤ e₀ ∧ C ≤ 10 ^ 6 → False`! -/
theorem slice_ii_a1_not_three_dvd_sharp_kills
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n))
    (P : OddPerfectParams n) (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha1 : q₀ ∣ P.s * P.v ^ 2) :
    let e₀ := P.m.factorization q₀
    let K' := nonGeneratorExcess P q₀
    n < 2 * q₀ ^ (6 * e₀ + 8) ∧
    5 ≤ K' ∧ 127 ≤ q₀ ∧
    (OchemRaoUpdatedLowerBoundStmt → P.s = q₀ →
      (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
        5 ≤ e₀ → K (1 / 24) ≤ (10 : ℝ) ^ 25 → False) ∧
      (∀ C : ℝ, 0 < C →
        (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
          (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
        14 ≤ e₀ → C ≤ (10 : ℝ) ^ 6 → False)) := by
  intro e₀ K'
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  obtain ⟨hq₀_mod3, _, _, _, hK'_ge3, h5K2_lt, _, _, _, _, _⟩ :=
    slice_ii_a1_unconditional_deep_anatomy hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  -- Step 1: `¬ 3 ∣ n ⇒ S₁₁ = ∅ ∧ T₃ = 1 ⇒ P.m = q₀ ^ e₀ * M₁₂ * M₂ ⇒ n < 2 * q₀ ^ (6 * e₀ + 8)`.
  have h3_ndvd_m : ¬ (3 ∣ P.m) := fun h3m ↦ h3 (by
    conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
    exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
  have hv3_zero : P.m.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3_ndvd_m
  set S₁₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
  set S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁₂ := ∏ s ∈ S₁₂, s
  set M₂ := ∏ r ∈ S₂, r ^ P.m.factorization r
  have hS₁₁_empty : S₁₁ = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro r hr ⟨he1, hr1⟩
    have hr_m := Finset.mem_of_mem_erase hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr_m
    have h3_dvd_σr : 3 ∣ σ 1 (r ^ 2) := by
      rw [sigma_one_prime_sq_dw5 hr_pr]
      refine ⟨3 * (r / 3) ^ 2 + 3 * (r / 3) + 1, ?_⟩
      have hr_eq : r = 3 * (r / 3) + 1 := by omega
      conv_lhs => rw [hr_eq]
      ring
    have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_m) 2
    have hcop_r : Nat.Coprime (r ^ 2) (P.m ^ 2 / r ^ 2) := by
      refine (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
      have hr3 : r ^ 3 ∣ P.m ^ 2 := by
        have hmul := Nat.mul_div_cancel' hr2_dvd_m2
        rw [← hmul, show r ^ 3 = r ^ 2 * r by ring]
        exact mul_dvd_mul_left (r ^ 2) hd
      have hv := (hr_pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hr3
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv
      omega
    have hσr_dvd_2n : σ 1 (r ^ 2) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσn]
      conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
      rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
      refine dvd_mul_of_dvd_right ?_ _
      rw [← Nat.mul_div_cancel' hr2_dvd_m2, isMultiplicative_sigma.map_mul_of_coprime hcop_r]
      exact dvd_mul_right _ _
    have h3_dvd_2n : 3 ∣ 2 * n := dvd_trans h3_dvd_σr hσr_dvd_2n
    exact h3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n)
  have hm_eq : P.m = q₀ ^ e₀ * M₁₂ * M₂ := by
    have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    have herase : P.m.primeFactors.erase q₀ = S₁₂ ∪ S₂ := by
      ext r
      simp only [Finset.mem_union, S₁₂, S₂, Finset.mem_filter]
      constructor
      · intro hr
        have hr_m := Finset.mem_of_mem_erase hr
        have hr_pr := Nat.prime_of_mem_primeFactors hr_m
        have he1 : 1 ≤ P.m.factorization r :=
          (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
        by_cases h2 : 2 ≤ P.m.factorization r
        · exact Or.inr ⟨hr, h2⟩
        · have heq1 : P.m.factorization r = 1 := by omega
          have hne0 : r % 3 ≠ 0 := fun h0 ↦ by
            have hr3 : r = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
            exact h3_ndvd_m (hr3 ▸ Nat.dvd_of_mem_primeFactors hr_m)
          have hne1 : r % 3 ≠ 1 := fun h1 ↦ by
            have : r ∈ S₁₁ := Finset.mem_filter.mpr ⟨hr, heq1, h1⟩
            rw [hS₁₁_empty] at this
            exact Finset.notMem_empty r this
          exact Or.inl ⟨hr, heq1, by omega⟩
      · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
    have hdisj : Disjoint S₁₂ S₂ :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
    rw [hfac, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, herase, Finset.prod_union hdisj]
    have h1 : ∏ s ∈ S₁₂, s ^ P.m.factorization s = M₁₂ :=
      Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
    rw [h1, mul_assoc]
  have hM12_sq_le : M₁₂ ^ 2 ≤ q₀ ^ (2 * e₀) * M₂ ^ 2 := by
    have h1 := (alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional hodd hperf P hα1 hq₀ hp_dvd).1
    have hnot3 : ¬ (q₀ ≠ 3 ∧ P.m.factorization 3 = 1) := by omega
    have hnot2 : ¬ (q₀ % 3 = 2) := by omega
    simp only [hnot3, hnot2, ↓reduceIte, one_mul] at h1
    exact h1
  have hK'_lt_q₀ : K' < q₀ :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).1
  have hM₂_le : M₂ ≤ q₀ ^ 2 :=
    le_trans (M2_le_nonGeneratorExcess_sq_dw5 P hq₀) (Nat.pow_le_pow_left hK'_lt_q₀.le 2)
  have hp_lt : P.p < 2 * q₀ ^ (2 * e₀) := by
    have hσ_le : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
      Nat.le_of_dvd (sigma_one_prime_pow_pos_dw5 hq₀_pr _) hp_dvd
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
    have hq3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    have hmul : (q₀ - 1) * P.p < (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
      calc
        (q₀ - 1) * P.p ≤ (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_le_mul_left _ hσ_le
        _ < q₀ ^ (2 * e₀ + 1) := by omega
        _ = q₀ * q₀ ^ (2 * e₀) := by rw [pow_succ, mul_comm]
        _ ≤ (2 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hn_lt : n < 2 * q₀ ^ (6 * e₀ + 8) := by
    have hm2_le : P.m ^ 2 ≤ q₀ ^ (4 * e₀ + 8) := by
      calc
        P.m ^ 2 = q₀ ^ (2 * e₀) * M₁₂ ^ 2 * M₂ ^ 2 := by rw [hm_eq]; ring
        _ ≤ q₀ ^ (2 * e₀) * (q₀ ^ (2 * e₀) * M₂ ^ 2) * M₂ ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM12_sq_le)
        _ = q₀ ^ (4 * e₀) * M₂ ^ 4 := by rw [← mul_assoc, ← pow_add]; ring
        _ ≤ q₀ ^ (4 * e₀) * (q₀ ^ 2) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM₂_le 4)
        _ = q₀ ^ (4 * e₀ + 8) := by rw [← pow_mul, ← pow_add]
    calc
      n = P.p * P.m ^ 2 := alpha_one_hn_eq_dw5 P hα1
      _ < (2 * q₀ ^ (2 * e₀)) * q₀ ^ (4 * e₀ + 8) :=
          Nat.mul_lt_mul_of_lt_of_le' hp_lt hm2_le (pow_pos hm_pos 2)
      _ = 2 * q₀ ^ (6 * e₀ + 8) := by rw [mul_assoc, ← pow_add]; congr 2; ring
  -- Step 2: `5 ≤ K'` and `127 ≤ q₀`.
  have hK'_odd : Odd K' := by
    have hK'_dvd_m : K' ∣ P.m := by
      obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
      have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
      exact dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [hK_eq, mul_comm]⟩
        ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
    exact odd_of_dvd_odd_dw5 hm_odd hK'_dvd_m
  have h3_ndvd_K' : ¬ (3 ∣ K') := fun h3K' ↦ by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
    exact h3_ndvd_m (dvd_trans h3K' (dvd_trans ⟨q₀ ^ (e₀ - 1), by rw [hK_eq, mul_comm]⟩
      ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩))
  have hK'_ge5 : 5 ≤ K' := by
    rcases hK'_odd with ⟨t, ht⟩
    have hne3 : K' ≠ 3 := fun h ↦ h3_ndvd_K' (h.symm ▸ dvd_refl 3)
    omega
  have hq₀_ge127 : 127 ≤ q₀ := by
    have h5K : 5 * K' ^ 2 < q₀ := h5K2_lt
    have h25 : 25 ≤ K' ^ 2 := by nlinarith
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- Step 3: Sharp `EffectiveABC` (`K(1/24) ≤ 10^25`) and `Baker` (`C ≤ 10^6`) kills!
  refine ⟨hn_lt, hK'_ge5, hq₀_ge127, fun hORu hs_eq ↦ ?_⟩
  obtain ⟨A, B, C, s', hA_pos, hB_pos, hsum, hcop, hs_mul, _, hC_gt, hrad_bd⟩ :=
    slice_ii_a1_abc_master_bound.1 hodd hperf P hα1 htierC hq₀ hp_dvd ha1
  have hs'_eq1 : s' = 1 := by
    have : q₀ * s' = q₀ * 1 := by rw [← hs_mul, hs_eq, mul_one]
    exact Nat.eq_of_mul_eq_mul_left hq₀_pr.pos this
  rw [hs'_eq1, mul_one] at hrad_bd
  have hK'_or5 : 5 ^ (29 - e₀) ≤ K' :=
    ((ochem_rao_K_prime_lower_bound_dw5 hORu hodd hperf P hα1 hq₀ hp_dvd).2.2 h3).1
  have hK'2_lt_q₀ : K' ^ 2 < q₀ := by
    have h5K' : 5 * K' ^ 2 < q₀ := h5K2_lt
    omega
  have hrad_r : ((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6 < (q₀ : ℝ) ^ (2 * e₀ + 9) := by
    exact_mod_cast hrad_bd
  have hC_gt_r : (q₀ : ℝ) ^ (2 * e₀) < (C : ℝ) := by exact_mod_cast hC_gt
  constructor
  · intro K hABC he5 hK25
    obtain ⟨hK_pos, hK⟩ := hABC (1 / 24 : ℝ) (by norm_num)
    have habc := lt_trans hC_gt_r (hK A B C hA_pos hB_pos hsum hcop)
    have h48 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
    have hpinch : (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 < (10 : ℝ) ^ 1200 := by
      have hmul : ((q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 225) <
          (10 : ℝ) ^ 1200 * (q₀ : ℝ) ^ (50 * e₀ + 225) := by
        have hrpow48 : ((radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ (48 : ℕ) =
            ((radical (A * B * C) : ℝ) ^ 2) ^ 25 :=
          rpow_25_24_pow48_dw5 _ (Nat.cast_nonneg _)
        have hrad25 : ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150 <
            (q₀ : ℝ) ^ (50 * e₀ + 225) := by
          calc
            ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150
              = (((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 25 := by ring
            _ < ((q₀ : ℝ) ^ (2 * e₀ + 9)) ^ 25 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
            _ = (q₀ : ℝ) ^ (50 * e₀ + 225) := by rw [← pow_mul]; congr 1; ring
        have hK48 : K (1 / 24) ^ 48 ≤ (10 : ℝ) ^ 1200 := by
          calc
            K (1 / 24) ^ 48 ≤ ((10 : ℝ) ^ 25) ^ 48 := pow_le_pow_left₀ hK_pos.le hK25 48
            _ = (10 : ℝ) ^ 1200 := by rw [← pow_mul]
        calc
          ((q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 225)
            = ((q₀ : ℝ) ^ (2 * e₀)) ^ 48 * (K' : ℝ) ^ 150 := by
                rw [mul_right_comm, ← pow_add, ← pow_mul,
                  show (46 * e₀ - 225) + (50 * e₀ + 225) = 2 * e₀ * 48 by omega]
          _ < (K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ 48 * (K' : ℝ) ^ 150 :=
              mul_lt_mul_of_pos_right h48 (by positivity)
          _ = K (1 / 24) ^ 48 * (((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150) := by
              rw [mul_pow, hrpow48]; ring
          _ < (10 : ℝ) ^ 1200 * (q₀ : ℝ) ^ (50 * e₀ + 225) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK48 (by positivity))
                (mul_lt_mul_of_pos_left hrad25 (by positivity))
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    by_cases hle27 : e₀ ≤ 27
    · have hquad : 3840 ≤ (92 * e₀ - 300) * (29 - e₀) := by
        zify [show 5 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 300 ≤ 92 * e₀ by omega,
          show e₀ ≤ 29 by omega]
        nlinarith
      have hLHS_ge : (10 : ℝ) ^ 1200 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
        have hK'_r : (5 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or5
        have hK'2_r : (K' : ℝ) ^ 2 ≤ (q₀ : ℝ) := by exact_mod_cast hK'2_lt_q₀.le
        calc
          (10 : ℝ) ^ 1200 = (10 : ℝ) ^ (2 * 600) := by rw [show (1200 : ℕ) = 2 * 600 by decide]
          _ < (5 : ℝ) ^ ((92 * e₀ - 300) * (29 - e₀)) :=
              pow_ten_lt_pow_five_3_2_dw5 (by decide) (by omega)
          _ = ((5 : ℝ) ^ (29 - e₀)) ^ (92 * e₀ - 300) := by rw [← pow_mul, mul_comm]
          _ ≤ (K' : ℝ) ^ (92 * e₀ - 300) := pow_le_pow_left₀ (by positivity) hK'_r _
          _ = ((K' : ℝ) ^ 2) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
              rw [← pow_mul, ← pow_add, show 92 * e₀ - 300 = 2 * (46 * e₀ - 225) + 150 by omega]
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'2_r _) (by positivity)
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · have hLHS_ge : (10 : ℝ) ^ 1200 < (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := by
        have hq127_r : (127 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge127
        have hK'1_r : (1 : ℝ) ≤ (K' : ℝ) ^ 150 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K'))
        calc
          (10 : ℝ) ^ 1200 = (10 : ℝ) ^ (2 * 600) := by rw [show (1200 : ℕ) = 2 * 600 by decide]
          _ < (127 : ℝ) ^ (46 * e₀ - 225) :=
              pow_ten2_lt_pow_base_dw5 (by decide) (by decide) (by omega)
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) := pow_le_pow_left₀ (by positivity) hq127_r _
          _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 225) * (K' : ℝ) ^ 150 := le_mul_of_one_le_right (by positivity) hK'1_r
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
  · intro C_b hC_b hBaker he14 hC6
    have habc := lt_trans hC_gt_r (baker_to_effective_quarter_quarter_dw5 hC_b hBaker hA_pos hB_pos hsum hcop)
    have h4 := pow_lt_pow_left₀ habc (by positivity) (by decide : 4 ≠ 0)
    have hconst54 : (20381853 * (10 : ℝ) ^ 6) ^ 4 ≤ (10 : ℝ) ^ 54 := by norm_num
    have hpinch : (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 < (10 : ℝ) ^ 54 := by
      have hmul : ((q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 27) <
          (10 : ℝ) ^ 54 * (q₀ : ℝ) ^ (6 * e₀ + 27) := by
        have hrpow4 : ((radical (A * B * C) : ℝ) ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) =
            ((radical (A * B * C) : ℝ) ^ 2) ^ 3 :=
          rpow_3_2_pow4_dw5 _ (Nat.cast_nonneg _)
        have hrad3 : ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18 <
            (q₀ : ℝ) ^ (6 * e₀ + 27) := by
          calc
            ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18
              = (((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 3 := by ring
            _ < ((q₀ : ℝ) ^ (2 * e₀ + 9)) ^ 3 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
            _ = (q₀ : ℝ) ^ (6 * e₀ + 27) := by rw [← pow_mul]; congr 1; ring
        have hC4 : (20381853 * C_b) ^ 4 ≤ (10 : ℝ) ^ 54 :=
          le_trans (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hC6 (by positivity)) 4) hconst54
        calc
          ((q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 27)
            = ((q₀ : ℝ) ^ (2 * e₀)) ^ 4 * (K' : ℝ) ^ 18 := by
                rw [mul_right_comm, ← pow_add, ← pow_mul,
                  show (2 * e₀ - 27) + (6 * e₀ + 27) = 2 * e₀ * 4 by omega]
          _ < ((20381853 * C_b) * (radical (A * B * C) : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 * (K' : ℝ) ^ 18 :=
              mul_lt_mul_of_pos_right h4 (by positivity)
          _ = (20381853 * C_b) ^ 4 * (((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18) := by
              rw [mul_pow, hrpow4]; ring
          _ < (10 : ℝ) ^ 54 * (q₀ : ℝ) ^ (6 * e₀ + 27) :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC4 (by positivity))
                (mul_lt_mul_of_pos_left hrad3 (by positivity))
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    by_cases hle27 : e₀ ≤ 27
    · have hquad : 144 ≤ (4 * e₀ - 36) * (29 - e₀) := by
        zify [show 14 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 36 ≤ 4 * e₀ by omega,
          show e₀ ≤ 29 by omega]
        nlinarith
      have hLHS_ge : (10 : ℝ) ^ 54 < (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 := by
        have hnat : 10 ^ 54 < q₀ ^ (2 * e₀ - 27) * K' ^ 18 := by
          have hnum : 10 ^ 54 < 5 ^ 144 := by norm_num
          calc
            10 ^ 54 < 5 ^ 144 := hnum
            _ ≤ 5 ^ ((4 * e₀ - 36) * (29 - e₀)) := Nat.pow_le_pow_right (by decide) hquad
            _ = (5 ^ (29 - e₀)) ^ (4 * e₀ - 36) := by rw [← pow_mul, mul_comm]
            _ ≤ K' ^ (4 * e₀ - 36) := Nat.pow_le_pow_left hK'_or5 _
            _ = (K' ^ 2) ^ (2 * e₀ - 27) * K' ^ 18 := by
                rw [← pow_mul, ← pow_add]; congr 1; omega
            _ ≤ q₀ ^ (2 * e₀ - 27) * K' ^ 18 :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK'2_lt_q₀.le _)
        exact_mod_cast hnat
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · have hLHS_ge : (10 : ℝ) ^ 54 < (q₀ : ℝ) ^ (2 * e₀ - 27) * (K' : ℝ) ^ 18 := by
        have hnat : 10 ^ 54 < q₀ ^ (2 * e₀ - 27) * K' ^ 18 := by
          have hnum : 10 ^ 54 < 127 ^ 29 * 5 ^ 18 := by norm_num
          calc
            10 ^ 54 < 127 ^ 29 * 5 ^ 18 := hnum
            _ ≤ q₀ ^ (2 * e₀ - 27) * K' ^ 18 :=
                Nat.mul_le_mul
                  (le_trans (Nat.pow_le_pow_left hq₀_ge127 29) (Nat.pow_le_pow_right (by omega) (by omega)))
                  (Nat.pow_le_pow_left hK'_ge5 18)
        exact_mod_cast hnat
      exact lt_irrefl _ (lt_trans hLHS_ge hpinch)

/-! ### Block 5 — Slice (ii) `a = 0` Unconditional + 0-`Poly` ABC / Baker / Belyi Crush -/

private theorem sub_one_dvd_pow_sub_one_dw5 (a k : ℕ) (ha : 1 ≤ a) :
    a - 1 ∣ a ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ a ^ k := one_le_pow₀ ha
    have heq : a ^ (k + 1) - 1 = a * (a ^ k - 1) + (a - 1) := by
      zify [ha, hpow, one_le_pow₀ ha (n := k + 1)]
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

/-- **[Block 5 — Theorem 5.1 (100% Unconditional Primality of `2 * e₀ + 1` & `3 ≤ K'` for ALL `q₀ % 3 = 1, 2 ≤ e₀` in Tier C)]**:
For EVERY Exact Tier C OPN (`P.α = 1`, `n ≤ (radical n) ^ 2`) with `q₀ % 3 = 1` and `2 ≤ e₀`
(covering BOTH `a = 0` and `a = 1`!):
1. `3 ≤ nonGeneratorExcess P q₀`;
2. `(2 * P.m.factorization q₀ + 1).Prime`;
3. `P.m.factorization q₀ ≠ 4`! -/
theorem slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 1) (he2 : 2 ≤ P.m.factorization q₀) :
    3 ≤ nonGeneratorExcess P q₀ ∧
    (2 * P.m.factorization q₀ + 1).Prime ∧
    P.m.factorization q₀ ≠ 4 := by
  set e₀ : ℕ := P.m.factorization q₀
  set r₀ : ℕ := 2 * e₀ + 1
  set g : ℕ := eulerGeneratorCofactor P q₀
  set K' : ℕ := nonGeneratorExcess P q₀
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hK'_ge3 : 3 ≤ K' := nonGeneratorExcess_ge_three_of_ne_three_dw5 hodd hperf P hα1 hq₀ hq₀_ne3
  have hr₀_pr : r₀.Prime := by
    by_contra hnot_pr
    have hr₀_ge5 : 5 ≤ r₀ := by dsimp only [r₀]; omega
    set d : ℕ := r₀.minFac
    have hd_pr : d.Prime := Nat.minFac_prime (by omega)
    have hd_dvd : d ∣ r₀ := Nat.minFac_dvd r₀
    have hd_ne : d ≠ r₀ := fun h ↦ hnot_pr (h ▸ hd_pr)
    have hr₀_odd : Odd r₀ := ⟨e₀, rfl⟩
    have hd_odd : Odd d := odd_of_dvd_odd_dw5 hr₀_odd hd_dvd
    have hd_ge3 : 3 ≤ d := by have := hd_pr.two_le; rcases hd_odd with ⟨t, ht⟩; omega
    rcases hd_dvd with ⟨k, hk⟩
    have hk_odd : Odd k := odd_of_dvd_odd_dw5 hr₀_odd ⟨d, by rw [hk, mul_comm]⟩
    have hk_ne1 : k ≠ 1 := fun h ↦ hd_ne (by rw [hk, h, mul_one])
    have hk_ge3 : 3 ≤ k := by rcases hk_odd with ⟨t, ht⟩; omega
    have h3d_le : 3 * d ≤ r₀ := by nlinarith
    have hd_le_2e2 : d ≤ 2 * e₀ - 2 := by dsimp only [r₀] at h3d_le; omega
    -- `A := σ 1 (q₀ ^ (d - 1))` divides `σ 1 (q₀ ^ (2 * e₀)) = P.p * g`.
    set A : ℕ := σ 1 (q₀ ^ (d - 1))
    have hA_geom : (q₀ - 1) * A = q₀ ^ d - 1 := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (d - 1)
      have hd1 : d - 1 + 1 = d := by omega
      rw [hd1] at h
      change 1 + (q₀ - 1) * A = q₀ ^ d at h
      omega
    have hσ_geom : (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) = q₀ ^ r₀ - 1 := by
      have h := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
      dsimp only [r₀]; omega
    have hA_dvd_σ : A ∣ σ 1 (q₀ ^ (2 * e₀)) := by
      refine Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q₀ - 1) ?_
      rw [hA_geom, hσ_geom, hk, pow_mul]
      exact sub_one_dvd_pow_sub_one_dw5 (q₀ ^ d) k (one_le_pow₀ hq₀_pr.one_le)
    have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_div_cancel' hp_dvd
    by_cases hpA : P.p ∣ A
    · -- Case 1: `P.p ∣ A ⇒ P.p ≤ A < q₀ ^ d ≤ q₀ ^ (2 * e₀ - 2) < K ^ 2`, contradicting Tier C!
      have hA_pos : 0 < A := sigma_one_prime_pow_pos_dw5 hq₀_pr (d - 1)
      have hp_le_A : P.p ≤ A := Nat.le_of_dvd hA_pos hpA
      have hA_lt_qd : A < q₀ ^ d := by
        have h1 : 1 * A ≤ (q₀ - 1) * A := Nat.mul_le_mul_right A (by omega)
        omega
      have hK_eq : P.m / radical P.m = q₀ ^ (e₀ - 1) * K' :=
        (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
      have hK2_le_p : (P.m / radical P.m) ^ 2 ≤ P.p :=
        alpha_one_K_sq_le_p_of_tier_C_dw5 hperf P hα1 htierC
      have hK2_gt : q₀ ^ d < (P.m / radical P.m) ^ 2 := by
        have hqd_le : q₀ ^ d ≤ q₀ ^ (2 * e₀ - 2) := Nat.pow_le_pow_right hq₀_pr.pos hd_le_2e2
        have hK'2_gt1 : 1 < K' ^ 2 := by nlinarith
        calc
          q₀ ^ d ≤ q₀ ^ (2 * e₀ - 2) := hqd_le
          _ = q₀ ^ (2 * e₀ - 2) * 1 := (mul_one _).symm
          _ < q₀ ^ (2 * e₀ - 2) * K' ^ 2 := Nat.mul_lt_mul_of_pos_left hK'2_gt1 (pow_pos hq₀_pr.pos _)
          _ = (q₀ ^ (e₀ - 1) * K') ^ 2 := by
              rw [mul_pow, ← pow_mul, show (e₀ - 1) * 2 = 2 * e₀ - 2 by omega]
          _ = (P.m / radical P.m) ^ 2 := by rw [← hK_eq]
      omega
    · -- Case 2: `¬ P.p ∣ A ⇒ A ∣ g ⇒ 9 * (q₀ ^ 3 - 1) ≤ (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3`, contradiction!
      have hcop : Nat.Coprime A P.p := (P.hp_prime.coprime_iff_not_dvd.mpr hpA).symm
      have hA_dvd_g : A ∣ g := by
        rw [← hpg] at hA_dvd_σ
        exact hcop.dvd_of_dvd_mul_left hA_dvd_σ
      have hg_pos : 0 < g :=
        (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
      have hA_le_g : A ≤ g := Nat.le_of_dvd hg_pos hA_dvd_g
      have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
        ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
          (not_lt_of_ge htierC)).2
      have hq3_le_qd : q₀ ^ 3 ≤ q₀ ^ d := Nat.pow_le_pow_right hq₀_pr.pos hd_ge3
      have h9 : 9 ≤ K' ^ 2 := by nlinarith
      have h9_le : 9 * (q₀ ^ 3 - 1) < q₀ ^ 3 := by
        calc
          9 * (q₀ ^ 3 - 1) ≤ (q₀ ^ d - 1) * K' ^ 2 := by
              rw [mul_comm]
              exact Nat.mul_le_mul (Nat.sub_le_sub_right hq3_le_qd 1) h9
          _ = (q₀ - 1) * A * K' ^ 2 := by rw [hA_geom]
          _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA_le_g)
          _ < q₀ ^ 3 := hpinch
      have hq3_ge : 343 ≤ q₀ ^ 3 := by
        calc 343 = 7 ^ 3 := by decide
          _ ≤ q₀ ^ 3 := Nat.pow_le_pow_left hq₀_ge7 3
      omega
  have he_ne4 : e₀ ≠ 4 := fun h4 ↦ by
    have : (9 : ℕ).Prime := by simpa only [r₀, h4] using hr₀_pr
    exact absurd this (by norm_num)
  exact ⟨hK'_ge3, hr₀_pr, he_ne4⟩

private theorem slice_ii_a0_s1_triple_and_rad_dw5
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 1) (he2 : 2 ≤ P.m.factorization q₀)
    (ha0 : ¬ (q₀ ∣ P.s * P.v ^ 2)) (hs1 : P.s = 1) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    let K' := nonGeneratorExcess P q₀
    let A := g * (q₀ - 1) - 1
    let B := q₀ ^ (2 * e₀ + 1)
    let C := 2 * g * (q₀ - 1) * P.v ^ 2
    0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧ B < C ∧
    5 * (radical (A * B * C)) ^ 2 * K' ^ 6 < 3 * q₀ ^ (2 * e₀ + 12) := by
  intro e₀ g K' A B C
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hK'_ge3 : 3 ≤ K' :=
    (slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 he2).1
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 :=
    ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  have hg_pos : 0 < g := hcof.1
  have hA_ge1 : 1 ≤ A := hcof.2.2.2.2.2.2.2.2.1
  have hsum : A + B = C := by
    have h := hcof.2.2.2.2.2.2.2.2.2.1
    rw [hs1, mul_one] at h
    exact h
  have hq₀_ndvd_g1 : ¬ (q₀ ∣ g + 1) := by
    intro hd
    have hp1 : q₀ ∣ P.p + 1 := hcof.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hd
    rw [alpha_one_half_p_add_one_eq_dw5 P hα1] at hp1
    have hcop2 : Nat.Coprime q₀ 2 := (Nat.odd_iff.mp hq₀_odd |> fun h ↦ by
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hd2 ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hq₀_pr Nat.prime_two).mp hd2; omega)
    exact ha0 (hcop2.dvd_of_dvd_mul_left hp1)
  have hcop : Nat.Coprime A B := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hqA ↦ ?_).symm.pow_right _
    have hsum_gq : A + (g + 1) = g * q₀ := by
      have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos (by omega)
      have h2 : g * (q₀ - 1) + g = g * q₀ := by
        zify [show 1 ≤ q₀ by omega]; ring
      dsimp only [A]; omega
    have hq_dvd_g1 : q₀ ∣ g + 1 :=
      (Nat.dvd_add_right hqA).mp (hsum_gq ▸ dvd_mul_left q₀ g)
    exact hq₀_ndvd_g1 hq_dvd_g1
  have hB_pos : 0 < B := pow_pos hq₀_pr.pos _
  have hB_lt_C : B < C := by omega
  -- Radical bound: `radical (A * B * C) ≤ q₀ * A * (q₀ - 1) * g * P.v`.
  set R_ub : ℕ := q₀ * A * (q₀ - 1) * g * P.v
  have hR_pos : 0 < R_ub :=
    mul_pos (mul_pos (mul_pos (mul_pos hq₀_pr.pos hA_ge1) (by omega)) hg_pos) P.hv_pos
  have hrad_le : radical (A * B * C) ≤ R_ub := by
    have hsub : (A * B * C).primeFactors ⊆ R_ub.primeFactors := by
      intro r hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have hr_dvd := Nat.dvd_of_mem_primeFactors hr
      refine (Nat.mem_primeFactors_of_ne_zero hR_pos.ne').mpr ⟨hr_pr, ?_⟩
      dsimp only [B, C, R_ub] at hr_dvd ⊢
      rcases hr_pr.dvd_mul.mp hr_dvd with hAB | hC
      · rcases hr_pr.dvd_mul.mp hAB with hAd | hqpow
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hAd _) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr_pr.dvd_of_dvd_pow hqpow) _) _) _) _
      · rcases hr_pr.dvd_mul.mp hC with h1 | hv2
        · rcases hr_pr.dvd_mul.mp h1 with h2 | hq1d
          · rcases hr_pr.dvd_mul.mp h2 with h2d | hgd
            · have h2_dvd_q1 : 2 ∣ q₀ - 1 := by rcases hq₀_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans h2d h2_dvd_q1) _) _) _
            · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hgd _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq1d _) _) _
        · exact dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hv2) _
    have h1 : radical (A * B * C) ≤ radical R_ub := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (radical_le_self_dw5 hR_pos)
  have h2rad2 : 2 * (radical (A * B * C)) ^ 2 ≤ q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * C := by
    calc
      2 * (radical (A * B * C)) ^ 2 ≤ 2 * R_ub ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hrad_le 2)
      _ = q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * (2 * g * (q₀ - 1) * P.v ^ 2) := by
          dsimp only [R_ub]; ring
  have hA_lt_qg : A < (q₀ - 1) * g := by
    dsimp only [A]
    rw [mul_comm (q₀ - 1) g]
    exact Nat.sub_lt (Nat.mul_pos hg_pos (by omega)) (by decide)
  have h5C_lt : 5 * C < 6 * B := by
    have h5A_lt_B : 5 * A < B := by
      have h9 : 9 * ((q₀ - 1) * g) < q₀ ^ 3 := by
        have hK9 : 9 ≤ K' ^ 2 := by nlinarith
        exact lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hK9) hpinch
      have hq3_le_B : q₀ ^ 3 ≤ B := Nat.pow_le_pow_right hq₀_pr.pos (by omega)
      omega
    omega
  have h10 : 10 * ((radical (A * B * C)) ^ 2 * K' ^ 6) < 6 * q₀ ^ (2 * e₀ + 12) := by
    have hcube : A ^ 2 * ((q₀ - 1) * g) * K' ^ 6 < q₀ ^ 9 := by
      calc
        A ^ 2 * ((q₀ - 1) * g) * K' ^ 6
          ≤ ((q₀ - 1) * g) ^ 2 * ((q₀ - 1) * g) * K' ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hA_lt_qg.le 2))
        _ = ((q₀ - 1) * g * K' ^ 2) ^ 3 := by ring
        _ < (q₀ ^ 3) ^ 3 := Nat.pow_lt_pow_left hpinch (by decide)
        _ = q₀ ^ 9 := by rw [← pow_mul]
    calc
      10 * ((radical (A * B * C)) ^ 2 * K' ^ 6)
        = 5 * K' ^ 6 * (2 * (radical (A * B * C)) ^ 2) := by ring
      _ ≤ 5 * K' ^ 6 * (q₀ ^ 2 * A ^ 2 * ((q₀ - 1) * g) * C) := Nat.mul_le_mul_left _ h2rad2
      _ = q₀ ^ 2 * (A ^ 2 * ((q₀ - 1) * g) * K' ^ 6) * (5 * C) := by ring
      _ < q₀ ^ 2 * q₀ ^ 9 * (6 * B) :=
          Nat.mul_lt_mul_of_lt_of_le'
            (Nat.mul_lt_mul_of_pos_left hcube (pow_pos hq₀_pr.pos 2)) h5C_lt.le (mul_pos (by decide) (by omega))
      _ = 6 * q₀ ^ (2 * e₀ + 12) := by
          dsimp only [B]
          rw [show 2 * e₀ + 12 = (2 * e₀ + 1) + 2 + 9 by omega, pow_add, pow_add]; ring
  exact ⟨hA_ge1, hB_pos, hsum, hcop, hB_lt_C, by rw [mul_assoc]; omega⟩

/-- **[Block 5 — Theorem 5.2 (Slice (ii) `a = 0` Unbounded-`g` `P.s = 1` Kills & Belyi Bounded-`g` Finiteness)]**:
1. Direct `→ False` for `a = 0, P.s = 1` (ALL unbounded `g`, `3 ∣ n` allowed!) under
   `OchemRaoUpdatedLowerBoundStmt`:
   - `EffectiveABCConjectureStmt K` with `6 ≤ e₀ ∧ K (1 / 24) ≤ 10 ^ 10 → False`;
   - `BakerExplicitABC` with `16 ≤ e₀ ∧ C ≤ 6 / 5 → False`;
2. Total 0-`Poly` finiteness via `granville_rad_sigma_add_const_of_effective_abc` (`LockCZeroPolyDeepClosure`)
   for ANY fixed `2 ≤ e₀`, `1 ≤ G₀`, `θ < (e₀ - 1) / e₀`, and `eulerGeneratorCofactor P q₀ ≤ G₀`
   with `(P.s : ℝ) ≤ (P.p : ℝ) ^ θ` (covering in particular `e₀ = 2, P.s ^ 3 ≤ P.p` and
   `e₀ = 3, P.s ^ 2 ≤ P.p`)! -/
theorem slice_ii_a0_unbounded_g_s1_kills_and_belyi_bounded_g_finite :
    -- (1) Unbounded-g, s = 1 kills (3 ∣ n allowed)
    (OchemRaoUpdatedLowerBoundStmt →
      ∀ {n q₀ : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ % 3 = 1 → ¬ (q₀ ∣ P.s * P.v ^ 2) → P.s = 1 →
        (∀ K : ℝ → ℝ, EffectiveABCConjectureStmt K →
          6 ≤ P.m.factorization q₀ → K (1 / 24) ≤ (10 : ℝ) ^ 10 → False) ∧
        (∀ C : ℝ, 0 < C →
          (∀ ε : ℝ, 0 < ε → ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
            (c : ℝ) < C * ε ^ (-(omega (a * b * c) : ℤ)) * (radical (a * b * c) : ℝ) ^ (1 + ε)) →
          16 ≤ P.m.factorization q₀ → C ≤ 6 / 5 → False)) ∧
    -- (2) Belyi bounded-g total 0-Poly finiteness for ALL `2 ≤ e₀` and `θ < (e₀ - 1) / e₀`
    (∀ (K : ℝ → ℝ), EffectiveABCConjectureStmt K →
      ∀ (e₀ G₀ : ℕ), 2 ≤ e₀ → 1 ≤ G₀ → ∀ (θ : ℝ), θ < ((e₀ : ℝ) - 1) / (e₀ : ℝ) →
      ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
        ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
          P.m.factorization q₀ = e₀ →
          P.p ∣ σ 1 (q₀ ^ (2 * e₀)) →
          eulerGeneratorCofactor P q₀ ≤ G₀ →
          (P.s : ℝ) ≤ (P.p : ℝ) ^ θ → n ≤ B) := by
  constructor
  · -- Part 1: Unbounded-g, s = 1 kills
    intro hORu n q₀ hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 ha0 hs1
    set e₀ : ℕ := P.m.factorization q₀
    set K' : ℕ := nonGeneratorExcess P q₀
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
    have hq₀_ge7 : 7 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    have hK'_lt_q₀ : K' < q₀ :=
      ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
        (not_lt_of_ge htierC)).1
    have hK'_or : 3 ^ (29 - e₀) ≤ K' :=
      (ochem_rao_K_prime_lower_bound_dw5 hORu hodd hperf P hα1 hq₀ hp_dvd).2.1
    constructor
    · -- (1a) `EffectiveABC` at `ε = 1 / 24`, `6 ≤ e₀`, `K (1 / 24) ≤ 10 ^ 10`
      intro K hABC he6 hK10
      obtain ⟨hK'_ge3, _, _⟩ :=
        slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 (by omega)
      obtain ⟨hA_pos, hB_pos, hsum, hcop, hB_lt_C, hrad5⟩ :=
        slice_ii_a0_s1_triple_and_rad_dw5 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 (by omega) ha0 hs1
      set A := eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1
      set B := q₀ ^ (2 * e₀ + 1)
      set C := 2 * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v ^ 2
      have hrad_r : ((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6 < (q₀ : ℝ) ^ (2 * e₀ + 12) := by
        have hrad5' : 5 * (radical (A * B * C) ^ 2 * K' ^ 6) < 3 * q₀ ^ (2 * e₀ + 12) := by
          rw [← mul_assoc]; exact hrad5
        have hnat : (radical (A * B * C)) ^ 2 * K' ^ 6 < q₀ ^ (2 * e₀ + 12) := by omega
        exact_mod_cast hnat
      have hB_lt_r : (q₀ : ℝ) ^ (2 * e₀ + 1) < (C : ℝ) := by exact_mod_cast hB_lt_C
      obtain ⟨hK_pos, hK⟩ := hABC (1 / 24 : ℝ) (by norm_num)
      have habc := lt_trans hB_lt_r (hK A B C hA_pos hB_pos hsum hcop)
      have h48 := pow_lt_pow_left₀ habc (by positivity) (by decide : 48 ≠ 0)
      have hpinch : (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 < (10 : ℝ) ^ 480 := by
        have hmul : ((q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 300) <
            (10 : ℝ) ^ 480 * (q₀ : ℝ) ^ (50 * e₀ + 300) := by
          have hrpow48 := rpow_25_24_pow48_dw5 (radical (A * B * C) : ℝ) (Nat.cast_nonneg _)
          have hrad25 : ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150 <
              (q₀ : ℝ) ^ (50 * e₀ + 300) := by
            calc
              ((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150
                = (((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 25 := by ring
              _ < ((q₀ : ℝ) ^ (2 * e₀ + 12)) ^ 25 := pow_lt_pow_left₀ hrad_r (by positivity) (by decide)
              _ = (q₀ : ℝ) ^ (50 * e₀ + 300) := by rw [← pow_mul]; congr 1; ring
          have hK48 : K (1 / 24) ^ 48 ≤ (10 : ℝ) ^ 480 := by
            calc
              K (1 / 24) ^ 48 ≤ ((10 : ℝ) ^ 10) ^ 48 := pow_le_pow_left₀ hK_pos.le hK10 48
              _ = (10 : ℝ) ^ 480 := by rw [← pow_mul]
          calc
            ((q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150) * (q₀ : ℝ) ^ (50 * e₀ + 300)
              = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 48 * (K' : ℝ) ^ 150 := by
                  rw [mul_right_comm, ← pow_add, ← pow_mul,
                    show (46 * e₀ - 252) + (50 * e₀ + 300) = (2 * e₀ + 1) * 48 by omega]
            _ < (K (1 / 24) * (radical (A * B * C) : ℝ) ^ (1 + (1 / 24 : ℝ))) ^ 48 * (K' : ℝ) ^ 150 :=
                mul_lt_mul_of_pos_right h48 (by positivity)
            _ = K (1 / 24) ^ 48 * (((radical (A * B * C) : ℝ) ^ 2) ^ 25 * (K' : ℝ) ^ 150) := by
                rw [mul_pow, hrpow48]; ring
            _ < (10 : ℝ) ^ 480 * (q₀ : ℝ) ^ (50 * e₀ + 300) :=
                lt_of_le_of_lt (mul_le_mul_of_nonneg_right hK48 (by positivity))
                  (mul_lt_mul_of_pos_left hrad25 (by positivity))
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      by_cases hle27 : e₀ ≤ 27
      · have hquad : 2280 ≤ (46 * e₀ - 102) * (29 - e₀) := by
          zify [show 6 ≤ e₀ by omega, show e₀ ≤ 27 by omega, show 102 ≤ 46 * e₀ by omega,
            show e₀ ≤ 29 by omega]
          nlinarith
        have hLHS_ge : (10 : ℝ) ^ 480 < (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 := by
          have hK'_r : (3 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
          have hK'q_r : (K' : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hK'_lt_q₀.le
          calc
            (10 : ℝ) ^ 480 < (3 : ℝ) ^ ((46 * e₀ - 102) * (29 - e₀)) :=
                pow_ten_lt_pow_three_mul3_dw5 (by decide) (by omega)
            _ = ((3 : ℝ) ^ (29 - e₀)) ^ (46 * e₀ - 102) := by rw [← pow_mul, mul_comm]
            _ ≤ (K' : ℝ) ^ (46 * e₀ - 102) := pow_le_pow_left₀ (by positivity) hK'_r _
            _ = (K' : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 := by
                rw [← pow_add, show (46 * e₀ - 252) + 150 = 46 * e₀ - 102 by omega]
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'q_r _) (by positivity)
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
      · have hLHS_ge : (10 : ℝ) ^ 480 < (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 := by
          have h7_lt : (10 : ℝ) ^ 480 < (7 : ℝ) ^ (46 * e₀ - 252) := by
            have hstep : ∀ k m : ℕ, 0 < k → 2 * k ≤ m → (10 : ℝ) ^ k < (7 : ℝ) ^ m := fun k m hk hm ↦ by
              calc
                (10 : ℝ) ^ k < ((7 : ℝ) ^ 2) ^ k :=
                    pow_lt_pow_left₀ (by norm_num : (10 : ℝ) < (7 : ℝ) ^ 2) (by positivity) hk.ne'
                _ = (7 : ℝ) ^ (2 * k) := by rw [← pow_mul]
                _ ≤ (7 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
            exact hstep 480 (46 * e₀ - 252) (by decide) (by omega)
          have hq7_r : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge7
          have hK'1_r : (1 : ℝ) ≤ (K' : ℝ) ^ 150 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ K'))
          calc
            (10 : ℝ) ^ 480 < (7 : ℝ) ^ (46 * e₀ - 252) := h7_lt
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) := pow_le_pow_left₀ (by positivity) hq7_r _
            _ ≤ (q₀ : ℝ) ^ (46 * e₀ - 252) * (K' : ℝ) ^ 150 := le_mul_of_one_le_right (by positivity) hK'1_r
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
    · -- (1b) `BakerExplicitABC` via `ε = 1 / 2` (`BPF(1/4, 1/4) ≤ 20381853`), `16 ≤ e₀`, `C ≤ 6 / 5`
      intro C_b hC_b hBaker he16 hC65
      obtain ⟨hK'_ge3, hr₀_pr, _⟩ :=
        slice_ii_a0_unconditional_prime_r0_and_Kp_ge_3 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 (by omega)
      obtain ⟨hA_pos, hB_pos, hsum, hcop, hB_lt_C, hrad5⟩ :=
        slice_ii_a0_s1_triple_and_rad_dw5 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 (by omega) ha0 hs1
      set A := eulerGeneratorCofactor P q₀ * (q₀ - 1) - 1
      set B := q₀ ^ (2 * e₀ + 1)
      set C := 2 * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.v ^ 2
      have hrad5_r : 5 * ((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6 < 3 * (q₀ : ℝ) ^ (2 * e₀ + 12) := by
        exact_mod_cast hrad5
      have hB_lt_r : (q₀ : ℝ) ^ (2 * e₀ + 1) < (C : ℝ) := by exact_mod_cast hB_lt_C
      have habc := lt_trans hB_lt_r (baker_to_effective_quarter_quarter_dw5 hC_b hBaker hA_pos hB_pos hsum hcop)
      have h4 := pow_lt_pow_left₀ habc (by positivity) (by decide : 4 ≠ 0)
      have hconst31 : (27 : ℝ) * (20381853 * (6 / 5 : ℝ)) ^ 4 ≤ (10 : ℝ) ^ 31 := by norm_num
      have hpinch : 125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 < (10 : ℝ) ^ 31 := by
        have hmul : (125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 36) <
            (10 : ℝ) ^ 31 * (q₀ : ℝ) ^ (6 * e₀ + 36) := by
          have hrpow4 := rpow_3_2_pow4_dw5 (radical (A * B * C) : ℝ) (Nat.cast_nonneg _)
          have hrad3 : 125 * ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18 <
              27 * (q₀ : ℝ) ^ (6 * e₀ + 36) := by
            calc
              125 * ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18
                = (5 * ((radical (A * B * C) : ℝ) ^ 2) * (K' : ℝ) ^ 6) ^ 3 := by ring
              _ < (3 * (q₀ : ℝ) ^ (2 * e₀ + 12)) ^ 3 := pow_lt_pow_left₀ hrad5_r (by positivity) (by decide)
              _ = 27 * (q₀ : ℝ) ^ (6 * e₀ + 36) := by rw [mul_pow, ← pow_mul]; norm_num; congr 2; ring
          have hC4 : 27 * (20381853 * C_b) ^ 4 ≤ (10 : ℝ) ^ 31 :=
            le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 4)
              (by positivity)) hconst31
          calc
            (125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 36)
              = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 4 * (125 * (K' : ℝ) ^ 18) := by
                  have : (q₀ : ℝ) ^ (2 * e₀ - 32) * (q₀ : ℝ) ^ (6 * e₀ + 36) =
                      ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 4 := by
                    rw [← pow_add, ← pow_mul, show (2 * e₀ - 32) + (6 * e₀ + 36) = (2 * e₀ + 1) * 4 by omega]
                  calc
                    (125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18) * (q₀ : ℝ) ^ (6 * e₀ + 36)
                      = ((q₀ : ℝ) ^ (2 * e₀ - 32) * (q₀ : ℝ) ^ (6 * e₀ + 36)) * (125 * (K' : ℝ) ^ 18) := by ring
                    _ = ((q₀ : ℝ) ^ (2 * e₀ + 1)) ^ 4 * (125 * (K' : ℝ) ^ 18) := by rw [this]
            _ < ((20381853 * C_b) * (radical (A * B * C) : ℝ) ^ ((3 : ℝ) / 2)) ^ 4 * (125 * (K' : ℝ) ^ 18) :=
                mul_lt_mul_of_pos_right h4 (by positivity)
            _ = (20381853 * C_b) ^ 4 * (125 * ((radical (A * B * C) : ℝ) ^ 2) ^ 3 * (K' : ℝ) ^ 18) := by
                rw [mul_pow, hrpow4]; ring
            _ < (20381853 * C_b) ^ 4 * (27 * (q₀ : ℝ) ^ (6 * e₀ + 36)) :=
                mul_lt_mul_of_pos_left hrad3 (by positivity)
            _ = (27 * (20381853 * C_b) ^ 4) * (q₀ : ℝ) ^ (6 * e₀ + 36) := by ring
            _ ≤ (10 : ℝ) ^ 31 * (q₀ : ℝ) ^ (6 * e₀ + 36) :=
                mul_le_mul_of_nonneg_right hC4 (by positivity)
        exact lt_of_mul_lt_mul_right hmul (by positivity)
      by_cases hle26 : e₀ ≤ 26
      · have hquad : 114 ≤ (2 * e₀ - 14) * (29 - e₀) := by
          zify [show 16 ≤ e₀ by omega, show e₀ ≤ 26 by omega, show 14 ≤ 2 * e₀ by omega,
            show e₀ ≤ 29 by omega]
          nlinarith
        have hLHS_ge : (10 : ℝ) ^ 31 < 125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 := by
          have hK'_r : (3 : ℝ) ^ (29 - e₀) ≤ (K' : ℝ) := by exact_mod_cast hK'_or
          have hK'q_r : (K' : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hK'_lt_q₀.le
          calc
            (10 : ℝ) ^ 31 < (3 : ℝ) ^ ((2 * e₀ - 14) * (29 - e₀)) :=
                pow_ten_lt_pow_three_mul3_dw5 (by decide) (by omega)
            _ = ((3 : ℝ) ^ (29 - e₀)) ^ (2 * e₀ - 14) := by rw [← pow_mul, mul_comm]
            _ ≤ (K' : ℝ) ^ (2 * e₀ - 14) := pow_le_pow_left₀ (by positivity) hK'_r _
            _ = (K' : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 := by
                rw [← pow_add, show (2 * e₀ - 32) + 18 = 2 * e₀ - 14 by omega]
            _ ≤ (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK'q_r _) (by positivity)
            _ ≤ 125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 := by
                have hnn : 0 ≤ (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 := by positivity
                linarith
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
      · have hr₀_pr' : (2 * e₀ + 1).Prime := hr₀_pr
        have hne27 : e₀ ≠ 27 := fun h27 ↦ absurd (by simpa only [h27] using hr₀_pr' : (55 : ℕ).Prime) (by norm_num)
        have hne28 : e₀ ≠ 28 := fun h28 ↦ absurd (by simpa only [h28] using hr₀_pr' : (57 : ℕ).Prime) (by norm_num)
        have he29 : 29 ≤ e₀ := by omega
        have hLHS_ge : (10 : ℝ) ^ 31 < 125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 := by
          have hnum : (10 : ℝ) ^ 31 < 125 * (7 : ℝ) ^ 26 * (3 : ℝ) ^ 18 := by norm_num
          have hq7_r : (7 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge7
          have hK3_r : (3 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hK'_ge3
          calc
            (10 : ℝ) ^ 31 < 125 * (7 : ℝ) ^ 26 * (3 : ℝ) ^ 18 := hnum
            _ ≤ 125 * (q₀ : ℝ) ^ (2 * e₀ - 32) * (K' : ℝ) ^ 18 :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left
                    (le_trans (pow_le_pow_left₀ (by positivity) hq7_r 26)
                      (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity))
                  (pow_le_pow_left₀ (by positivity) hK3_r 18) (by positivity) (by positivity)
        exact lt_irrefl _ (lt_trans hLHS_ge hpinch)
  · -- Part 2: Belyi bounded-`g` 0-Poly finiteness via `granville_rad_sigma_add_const_of_effective_abc`
    intro K hABC e₀ G₀ he2 hG1 θ hθ
    set θ' : ℝ := max 0 θ
    have hθ'_nn : 0 ≤ θ' := le_max_left 0 θ
    have he₀_pos_r : (0 : ℝ) < (e₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hθ'_lt : θ' < ((e₀ : ℝ) - 1) / (e₀ : ℝ) := max_lt (by
      have : (2 : ℝ) ≤ (e₀ : ℝ) := by exact_mod_cast he2
      exact div_pos (by linarith) he₀_pos_r) hθ
    have hgap_num : 0 < (e₀ : ℝ) - 1 - (e₀ : ℝ) * θ' := by
      have hmul := (lt_div_iff₀ he₀_pos_r).mp hθ'_lt
      linarith
    set δ : ℝ := ((e₀ : ℝ) - 1 - (e₀ : ℝ) * θ') / 2
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    -- Uniform constant over `g ∈ Finset.Icc 1 G₀` using `granville_rad_sigma_add_const_of_effective_abc`.
    let C_fun : ℕ → ℝ := fun g ↦
      if hg : 1 ≤ g then
        (granville_rad_sigma_add_const_of_effective_abc K hABC e₀ g (by omega) hg δ hδ_pos).choose
      else 1
    have hC_fun_pos : ∀ g, 0 < C_fun g := fun g ↦ by
      dsimp only [C_fun]
      split_ifs with hg
      · exact (granville_rad_sigma_add_const_of_effective_abc K hABC e₀ g (by omega) hg δ hδ_pos).choose_spec.1
      · norm_num
    set C_max : ℝ := 1 + ∑ g ∈ Finset.Icc 1 G₀, C_fun g
    have hC_max_pos : 0 < C_max := by
      have hnn : 0 ≤ ∑ g ∈ Finset.Icc 1 G₀, C_fun g := Finset.sum_nonneg fun g _ ↦ (hC_fun_pos g).le
      dsimp only [C_max]; linarith
    set M_const : ℝ := C_max * (2 * (G₀ : ℝ)) * (2 : ℝ) ^ ((1 + θ') / 2)
    set Q₀ : ℕ := ⌊M_const ^ (1 / δ)⌋₊
    set R : ℕ := 9 * Q₀ ^ (2 * e₀ + 4)
    refine ⟨(R ^ R) ^ 2, ?_⟩
    intro n hodd hperf htierC P hα1 q₀ hq₀ he_eq hp_dvd hg_le hs_le
    have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by rwa [he_eq]
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 (m_odd_dw5 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    set g : ℕ := eulerGeneratorCofactor P q₀
    have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd'
    have hg_pos : 0 < g := hcof.1
    have hpg : P.p * g = ∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i := by
      have h := hcof.2.1
      rw [he_eq, sigma_one_prime_pow_dw5 hq₀_pr] at h
      exact h
    have hsum_eq : (∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g = 2 * g * P.s * P.v ^ 2 := by
      rw [← hpg]
      have hp1 := alpha_one_half_p_add_one_eq_dw5 P hα1
      calc
        P.p * g + g = (P.p + 1) * g := by ring
        _ = (2 * (P.s * P.v ^ 2)) * g := by rw [hp1]
        _ = 2 * g * P.s * P.v ^ 2 := by ring
    have hrad_le_sv : radical ((∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g) ≤ 2 * g * (P.s * P.v) := by
      rw [hsum_eq]
      have hB_pos : 0 < 2 * g * (P.s * P.v) := mul_pos (mul_pos (by decide) hg_pos) (mul_pos P.hs_pos P.hv_pos)
      have hsub : (2 * g * P.s * P.v ^ 2).primeFactors ⊆ (2 * g * (P.s * P.v)).primeFactors := by
        intro r hr
        have hr_pr := Nat.prime_of_mem_primeFactors hr
        have hr_dvd := Nat.dvd_of_mem_primeFactors hr
        refine (Nat.mem_primeFactors_of_ne_zero hB_pos.ne').mpr ⟨hr_pr, ?_⟩
        rcases hr_pr.dvd_mul.mp hr_dvd with h1 | hv2
        · rcases hr_pr.dvd_mul.mp h1 with h2 | hs_d
          · exact dvd_mul_of_dvd_left h2 _
          · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hs_d _) _
        · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (hr_pr.dvd_of_dvd_pow hv2) _) _
      have h1 : radical (2 * g * P.s * P.v ^ 2) ≤ radical (2 * g * (P.s * P.v)) := by
        unfold radical
        exact Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
          (Nat.prime_of_mem_primeFactors hr).one_le
      exact le_trans h1 (radical_le_self_dw5 hB_pos)
    have hBelyi : (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 1 - δ) <
        C_max * (radical ((∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g) : ℝ) := by
      have hspec := (granville_rad_sigma_add_const_of_effective_abc K hABC e₀ g (by omega) hg_pos δ hδ_pos).choose_spec
      have h1 := (hspec.2 q₀ hq₀_ge3).2
      have hCg_le : C_fun g ≤ C_max := by
        have hmem : g ∈ Finset.Icc 1 G₀ := Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩
        have hle := Finset.single_le_sum (fun x _ ↦ (hC_fun_pos x).le) hmem
        dsimp only [C_max]; linarith
      have hCg_eq : C_fun g =
          (granville_rad_sigma_add_const_of_effective_abc K hABC e₀ g (by omega) hg_pos δ hδ_pos).choose := by
        dsimp only [C_fun]
        split_ifs with h
        · rfl
        · exact absurd hg_pos h
      rw [← hCg_eq] at h1
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hCg_le (Nat.cast_nonneg _))
    -- Upper bound on `P.s * P.v` via `(P.s * P.v)^2 < P.s * P.p` and `P.p < 2 * q₀ ^ (2 * e₀)`.
    have hp_lt_2q : P.p < 2 * q₀ ^ (2 * e₀) := by
      have hσ_le : P.p ≤ σ 1 (q₀ ^ (2 * e₀)) :=
        Nat.le_of_dvd (sigma_one_prime_pow_pos_dw5 hq₀_pr _) hp_dvd
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
      have hmul : (q₀ - 1) * P.p < (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by
        calc
          (q₀ - 1) * P.p ≤ (q₀ - 1) * σ 1 (q₀ ^ (2 * e₀)) := Nat.mul_le_mul_left _ hσ_le
          _ < q₀ ^ (2 * e₀ + 1) := by omega
          _ = q₀ * q₀ ^ (2 * e₀) := by rw [pow_succ, mul_comm]
          _ ≤ (2 * (q₀ - 1)) * q₀ ^ (2 * e₀) := Nat.mul_le_mul_right _ (by omega)
          _ = (q₀ - 1) * (2 * q₀ ^ (2 * e₀)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsv_le : ((P.s * P.v : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((1 + θ') / 2) * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ')) := by
      have hp1 := alpha_one_half_p_add_one_eq_dw5 P hα1
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      have hsv_sq_nat : (P.s * P.v) ^ 2 ≤ P.s * P.p := by
        have hsv2_le : P.s * P.v ^ 2 ≤ P.p := by omega
        calc
          (P.s * P.v) ^ 2 = P.s * (P.s * P.v ^ 2) := by ring
          _ ≤ P.s * P.p := Nat.mul_le_mul_left P.s hsv2_le
      have hp_ge1 : (1 : ℝ) ≤ (P.p : ℝ) := Nat.one_le_cast.mpr P.hp_prime.one_le
      have hp_pos_r : (0 : ℝ) < (P.p : ℝ) := Nat.cast_pos.mpr P.hp_prime.pos
      have hs_le' : (P.s : ℝ) ≤ (P.p : ℝ) ^ θ' :=
        le_trans hs_le (Real.rpow_le_rpow_of_exponent_le hp_ge1 (le_max_right 0 θ))
      have hsq_r : ((P.s * P.v : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((1 + θ') / 2) * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ'))) ^ 2 := by
        have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
        have h1 : ((P.s * P.v : ℕ) : ℝ) ^ 2 ≤ (P.s : ℝ) * (P.p : ℝ) := by exact_mod_cast hsv_sq_nat
        have h2 : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * e₀) := by exact_mod_cast hp_lt_2q.le
        calc
          ((P.s * P.v : ℕ) : ℝ) ^ 2 ≤ (P.s : ℝ) * (P.p : ℝ) := h1
          _ ≤ (P.p : ℝ) ^ θ' * (P.p : ℝ) ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hs_le' hp_pos_r.le
          _ = (P.p : ℝ) ^ (1 + θ') := by rw [← Real.rpow_add hp_pos_r, add_comm]
          _ ≤ (2 * (q₀ : ℝ) ^ (2 * e₀)) ^ (1 + θ') :=
              Real.rpow_le_rpow hp_pos_r.le h2 (by linarith)
          _ = (2 : ℝ) ^ (1 + θ') * ((q₀ : ℝ) ^ (2 * e₀)) ^ (1 + θ') :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ ((1 + θ') / 2) * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ'))) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by positivity),
                ← Real.rpow_natCast ((q₀ : ℝ) ^ _) 2, ← Real.rpow_mul hq₀_pos_r.le,
                ← Real.rpow_natCast (q₀ : ℝ) (2 * e₀), ← Real.rpow_mul hq₀_pos_r.le]
              congr 1
              · congr 1; push_cast; ring
              · congr 1; push_cast; ring
      exact le_of_sq_le_sq hsq_r (by positivity)
    have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
    have hq_δ : (q₀ : ℝ) ^ δ < M_const := by
      have hmul : (q₀ : ℝ) ^ δ * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ')) <
          M_const * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ')) := by
        rw [← Real.rpow_add hq₀_pos_r]
        have hexp : δ + (e₀ : ℝ) * (1 + θ') = 2 * (e₀ : ℝ) - 1 - δ := by
          dsimp only [δ]; ring
        rw [hexp]
        have hrad_r : (radical ((∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g) : ℝ) ≤
            (2 * (G₀ : ℝ)) * ((P.s * P.v : ℕ) : ℝ) := by
          have h1 : (radical ((∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g) : ℝ) ≤
              ((2 * g * (P.s * P.v) : ℕ) : ℝ) := by exact_mod_cast hrad_le_sv
          have hg_r : (g : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hg_le
          have h2 : ((2 * g * (P.s * P.v) : ℕ) : ℝ) ≤ (2 * (G₀ : ℝ)) * ((P.s * P.v : ℕ) : ℝ) := by
            rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_r (by positivity)) (Nat.cast_nonneg _)
          exact le_trans h1 h2
        calc
          (q₀ : ℝ) ^ (2 * (e₀ : ℝ) - 1 - δ)
            < C_max * (radical ((∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) + g) : ℝ) := hBelyi
          _ ≤ C_max * ((2 * (G₀ : ℝ)) * ((P.s * P.v : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hrad_r hC_max_pos.le
          _ ≤ C_max * ((2 * (G₀ : ℝ)) * ((2 : ℝ) ^ ((1 + θ') / 2) * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ')))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsv_le (by positivity)) hC_max_pos.le
          _ = M_const * (q₀ : ℝ) ^ ((e₀ : ℝ) * (1 + θ')) := by dsimp only [M_const]; ring
      exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos_r _).le
    have hq_lt_Q₀ : (q₀ : ℝ) < M_const ^ (1 / δ) := by
      have hpow := Real.rpow_lt_rpow (by positivity) hq_δ (one_div_pos.mpr hδ_pos)
      rwa [← Real.rpow_mul hq₀_pos_r.le, mul_one_div_cancel hδ_pos.ne', Real.rpow_one] at hpow
    have hq₀_le : q₀ ≤ Q₀ := Nat.le_floor hq_lt_Q₀.le
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd' hq₀_le he_eq.le

/-! ### Block 6 — Slice (iii) (`q₀ ≡ 2 mod 3, e₀ = 1, a = 0`) Unconditional + 0-`Poly` ABC Crush & Descartes Filter -/

private theorem sigma_one_coprime_proper_div_lt_two_mul_dw5
    {n d : ℕ} (hperf : Nat.Perfect n) (hd_pos : 0 < d) (hd : d ∣ n)
    (hcop : Nat.Coprime d (n / d)) (hproper : d < n) :
    σ 1 d < 2 * d := by
  have hnd : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hq_gt1 : 1 < n / d := by
    by_contra hle
    have : n ≤ d * 1 := by
      have : n / d ≤ 1 := by omega
      calc n = d * (n / d) := hnd.symm
        _ ≤ d * 1 := Nat.mul_le_mul_left d this
    omega
  have hσ_gt : n / d < σ 1 (n / d) := by
    rw [sigma_one_apply]
    have hsub : ({1, n / d} : Finset ℕ) ⊆ (n / d).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ x ∈ ({1, n / d} : Finset ℕ), x ≤ ∑ x ∈ (n / d).divisors, x :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : 1 ≠ n / d)] at hsum_le
    omega
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_pos : 0 < σ 1 d := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) hd_pos)
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, hd_pos.ne'⟩⟩
  have hmul : σ 1 d * (n / d) < (2 * d) * (n / d) := by
    calc
      σ 1 d * (n / d) < σ 1 d * σ 1 (n / d) := Nat.mul_lt_mul_of_pos_left hσ_gt hσ_pos
      _ = σ 1 (d * (n / d)) := (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = σ 1 n := by rw [hnd]
      _ = 2 * n := hσn
      _ = (2 * d) * (n / d) := by
          conv_lhs => rw [← hnd]
          ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private theorem euler_prime_eq_of_odd_val_dw5
    {n p α m : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hp_pr : p.Prime) (hcop : Nat.Coprime p m) (hα_odd : α % 4 = 1)
    (hn_eq : n = p ^ α * m ^ 2) : p = P.p := by
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm'_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [zero_pow (by decide), mul_zero] at hn_eq
      have : 0 < n := by
        rw [alpha_one_hn_eq_dw5 P hα1]
        exact mul_pos P.hp_prime.pos (pow_pos hm_pos 2)
      omega
    · exact hpos
  have hv1 : n.factorization p = α := by
    rw [hn_eq, Nat.factorization_mul (pow_ne_zero α hp_pr.ne_zero) (pow_ne_zero 2 hm'_pos.ne'),
      add_apply, Nat.factorization_pow, smul_apply, smul_eq_mul, hp_pr.factorization_self, mul_one,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (hp_pr.coprime_iff_not_dvd.mp hcop), mul_zero, add_zero]
  have hv2 : n.factorization p = P.p.factorization p + 2 * P.m.factorization p := by
    conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
    rw [Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  by_contra hne
  have hp0 : P.p.factorization p = 0 := by
    rw [P.hp_prime.factorization, Finsupp.single_eq_of_ne hne]
  omega

/-- **[Block 6 — Theorem 6.1 (Slice (iii) Unconditional Anatomy & `53 ≤ q₀`)]**:
For EVERY Exact Tier C OPN (`P.α = 1`, `n ≤ (radical n) ^ 2`) with `q₀ % 3 = 2`:
1. `P.m.factorization q₀ = 1` and `¬ (q₀ ∣ P.s * P.v ^ 2)` (`a = 0`);
2. `K = nonGeneratorExcess P q₀`, `3 ≤ K`, and `K < q₀`;
3. `q₀ ^ 2 ∣ σ 1 (M₂ ^ 2)`;
4. `q₀ ^ 2 < 2 * K ^ 4` and `q₀ ^ 2 < 2 * P.p ^ 2`;
5. **`53 ≤ q₀`** unconditionally;
6. `M₁₂ ≤ M₂` unconditionally (`3 ∣ n` allowed!);
7. When `¬ (3 ∣ n)`: **`n < 2 * P.p ^ 7` and `n < 2 * q₀ ^ 12`**! -/
theorem slice_iii_unconditional_anatomy_and_53_le_q0
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 2) :
    let K := P.m / radical P.m
    let S₁₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 2)
    let S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    let M₁₂ := ∏ s ∈ S₁₂, s
    let M₂ := ∏ r ∈ S₂, r ^ P.m.factorization r
    P.m.factorization q₀ = 1 ∧
    ¬ (q₀ ∣ P.s * P.v ^ 2) ∧
    K = nonGeneratorExcess P q₀ ∧
    3 ≤ K ∧ K < q₀ ∧
    q₀ ^ 2 ∣ σ 1 (M₂ ^ 2) ∧
    q₀ ^ 2 < 2 * K ^ 4 ∧
    q₀ ^ 2 < 2 * P.p ^ 2 ∧
    53 ≤ q₀ ∧
    M₁₂ ≤ M₂ ∧
    (¬ (3 ∣ n) → n < 2 * P.p ^ 7 ∧ n < 2 * q₀ ^ 12) := by
  intro K S₁₂ S₂ M₁₂ M₂
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ne3 : q₀ ≠ 3 := by omega
  -- Step 1: `e₀ = 1` and `a = 0` from `tier_C_crushed_corridor_unconditional_synthesis`.
  have hsynth := (tier_C_crushed_corridor_unconditional_synthesis hodd hperf P hα1 htierC hq₀ hp_dvd).2.2
  have he1_a0 : P.m.factorization q₀ = 1 ∧ ¬ (q₀ ∣ P.s * P.v ^ 2) := by
    rcases hsynth with ⟨hq3, _⟩ | ⟨hq1, _⟩ | ⟨_, he1, ha0⟩
    · omega
    · omega
    · exact ⟨he1, ha0⟩
  rcases he1_a0 with ⟨he1, ha0⟩
  -- Step 2: `K = K'`, `3 ≤ K`, `K < q₀`.
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hK_eq_K' : K = nonGeneratorExcess P q₀ := by
    have h := hng.2.1
    rw [he1, Nat.sub_self, pow_zero, one_mul] at h
    exact h
  have hK_ge3 : 3 ≤ K := by
    rw [hK_eq_K']
    exact nonGeneratorExcess_ge_three_of_ne_three_dw5 hodd hperf P hα1 hq₀ hq₀_ne3
  have hK_lt_q₀ : K < q₀ := by
    rw [hK_eq_K']
    exact (hng.2.2.2.1 (not_lt_of_ge htierC)).1
  -- Step 3: `M₁₂ ≤ M₂` and `q₀ ^ 2 ∣ σ 1 (M₂ ^ 2)` from Block 1.
  obtain ⟨_, _, hM12_le_M₂_imp, hq2_dvd_prod_imp⟩ :=
    alpha_one_max_S11_lt_Q_and_M12_sq_le_Q_unconditional hodd hperf P hα1 hq₀ hp_dvd
  have hM12_le_M₂ : M₁₂ ≤ M₂ := hM12_le_M₂_imp hq₀_mod3
  have hq2_dvd_σM₂ : q₀ ^ 2 ∣ σ 1 (M₂ ^ 2) := by
    have h1 := hq2_dvd_prod_imp hq₀_mod3
    rw [he1, mul_one] at h1
    have hcop_g : Nat.Coprime (eulerGeneratorCofactor P q₀) q₀ :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).2.2.2.1
    have hcop_h : Nat.Coprime q₀ (P.s * P.v ^ 2) := hq₀_pr.coprime_iff_not_dvd.mpr ha0
    have hcop_lhs : Nat.Coprime (q₀ ^ 2) ((P.s * P.v ^ 2) * eulerGeneratorCofactor P q₀) :=
      (hcop_h.mul_right hcop_g.symm).pow_left 2
    exact hcop_lhs.dvd_of_dvd_mul_left h1
  -- Step 4: `M₂ ≤ K ^ 2`, `σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2`, giving `q₀ ^ 2 < 2 * K ^ 4` and `q₀ ^ 2 < 2 * P.p ^ 2`.
  have hM₂_le_K2 : M₂ ≤ K ^ 2 := by
    rw [hK_eq_K']
    exact M2_le_nonGeneratorExcess_sq_dw5 P hq₀
  have hM₂_pos : 0 < M₂ :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hM₂_sq_dvd_n : M₂ ^ 2 ∣ n := by
    have hsub : S₂ ⊆ P.m.primeFactors := fun r hr ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hM₂_dvd_m : M₂ ∣ P.m := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [hfac]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hM₂_dvd_m 2) P.p
  have hM₂_sq_cop : Nat.Coprime (M₂ ^ 2) (n / M₂ ^ 2) := by
    have hsub : S₂ ⊆ P.m.primeFactors := fun r hr ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hM₂_dvd_m : M₂ ∣ P.m := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      conv_rhs => rw [hfac]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hM₂_cop_quot_m : Nat.Coprime M₂ (P.m / M₂) := by
      refine Nat.Coprime.prod_left fun r hr ↦ ?_
      have hr_m := hsub hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr_m
      refine (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left _
      have hpow_dvd : r ^ (P.m.factorization r + 1) ∣ P.m := by
        conv_rhs => rw [← Nat.mul_div_cancel' hM₂_dvd_m]
        rw [pow_succ]
        exact mul_dvd_mul (Finset.dvd_prod_of_mem (fun x ↦ x ^ P.m.factorization x) hr) hd
      have hle := (hr_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp hpow_dvd
      omega
    have hquot_eq : n / M₂ ^ 2 = P.p * (P.m / M₂) ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hM₂_pos 2)
      rw [Nat.mul_div_cancel' hM₂_sq_dvd_n]
      have hmul : M₂ * (P.m / M₂) = P.m := Nat.mul_div_cancel' hM₂_dvd_m
      calc
        n = P.p * P.m ^ 2 := alpha_one_hn_eq_dw5 P hα1
        _ = P.p * (M₂ * (P.m / M₂)) ^ 2 := by rw [hmul]
        _ = M₂ ^ 2 * (P.p * (P.m / M₂) ^ 2) := by ring
    rw [hquot_eq]
    have hcop_p : Nat.Coprime M₂ P.p := (P.hcop.coprime_dvd_right hM₂_dvd_m).symm
    exact (hcop_p.mul_right (hM₂_cop_quot_m.pow_right 2)).pow_left 2
  have hM₂_sq_lt_n : M₂ ^ 2 < n := by
    have hle := Nat.le_of_dvd hperf.2 hM₂_sq_dvd_n
    have hne : M₂ ^ 2 ≠ n := fun heq ↦ by
      have hp_dvd : P.p ∣ M₂ ^ 2 := by
        rw [heq]
        conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
        exact dvd_mul_right _ _
      have hp_dvd_m : P.p ∣ P.m := by
        have hsub : S₂ ⊆ P.m.primeFactors := fun r hr ↦ Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
        have hM₂_dvd_m : M₂ ∣ P.m := by
          have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
          rw [Finsupp.prod, Nat.support_factorization] at hfac
          conv_rhs => rw [hfac]
          exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
        exact dvd_trans (P.hp_prime.dvd_of_dvd_pow hp_dvd) hM₂_dvd_m
      exact P.hp_prime.not_dvd_one (P.hcop.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hp_dvd_m 1))
    omega
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 :=
    sigma_one_coprime_proper_div_lt_two_mul_dw5 hperf (pow_pos hM₂_pos 2) hM₂_sq_dvd_n hM₂_sq_cop hM₂_sq_lt_n
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hx) (pow_pos hM₂_pos 2))
      ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, (pow_pos hM₂_pos 2).ne'⟩⟩
  have hq2_lt_2K4 : q₀ ^ 2 < 2 * K ^ 4 := by
    calc
      q₀ ^ 2 ≤ σ 1 (M₂ ^ 2) := Nat.le_of_dvd hσM₂_pos hq2_dvd_σM₂
      _ < 2 * M₂ ^ 2 := hσM₂_lt
      _ ≤ 2 * (K ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂_le_K2 2)
      _ = 2 * K ^ 4 := by ring
  have hK2_le_p : K ^ 2 ≤ P.p := alpha_one_K_sq_le_p_of_tier_C_dw5 hperf P hα1 htierC
  have hq2_lt_2p2 : q₀ ^ 2 < 2 * P.p ^ 2 := by
    calc
      q₀ ^ 2 < 2 * K ^ 4 := hq2_lt_2K4
      _ = 2 * (K ^ 2) ^ 2 := by ring
      _ ≤ 2 * P.p ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hK2_le_p 2)
  -- Step 5: `53 ≤ q₀` (rules out `{5, 11, 17, 23, 29, 41, 47}`).
  have hp_dvd_geom : P.p ∣ q₀ ^ 2 + q₀ + 1 := by
    have h := hp_dvd
    rw [he1, mul_one, sigma_one_prime_sq_dw5 hq₀_pr] at h
    exact h
  have hq₀_ge53 : 53 ≤ q₀ := by
    by_contra hlt
    have hcases : q₀ = 5 ∨ q₀ = 11 ∨ q₀ = 17 ∨ q₀ = 23 ∨ q₀ = 29 ∨ q₀ = 41 ∨ q₀ = 47 := by
      have h2 := hq₀_pr.two_le
      have hne35 : q₀ ≠ 35 := fun h ↦ absurd (h ▸ hq₀_pr) (by norm_num)
      rcases hq₀_odd with ⟨t, ht⟩
      omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- `q₀ = 5`: `31` is prime and `31 % 4 = 3`
      have hp31 : P.p = 31 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_geom
      have := P.hp4; omega
    · -- `q₀ = 11`: `133 = 7 * 19`
      rcases P.hp_prime.dvd_mul.mp (show P.p ∣ 7 * 19 from hp_dvd_geom) with h7 | h19
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h19; have := P.hp4; omega
    · -- `q₀ = 17`: `307` is prime
      have hp307 : P.p = 307 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_geom
      have := P.hp4; omega
    · -- `q₀ = 23`: `553 = 7 * 79`
      rcases P.hp_prime.dvd_mul.mp (show P.p ∣ 7 * 79 from hp_dvd_geom) with h7 | h79
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h7; have := P.hp4; omega
      · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h79; have := P.hp4; omega
    · -- `q₀ = 29`: `871 = 13 * 67`, so `P.p = 13`, `K ^ 2 ≤ 13 ⇒ K = 3 ⇒ 2 * K ^ 4 = 162 < 841`!
      have hp13 : P.p = 13 := by
        rcases P.hp_prime.dvd_mul.mp (show P.p ∣ 13 * 67 from hp_dvd_geom) with h13 | h67
        · exact (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h67; have := P.hp4; omega
      have hK_le3 : K ≤ 3 := by nlinarith
      have hK3 : K = 3 := by omega
      rw [hK3] at hq2_lt_2K4
      norm_num at hq2_lt_2K4
    · -- `q₀ = 41`: `1723` is prime
      have hp1723 : P.p = 1723 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp hp_dvd_geom
      have := P.hp4; omega
    · -- `q₀ = 47`: `2257 = 37 * 61`, so `P.p ≤ 61`, `K ^ 2 ≤ 61 ⇒ K ≤ 7`; `47 ^ 2 < 2 * K ^ 4 ⇒ K = 7`, `M₂ = 49`, `47 ^ 2 ∤ σ 1 (7 ^ 4) = 2801`!
      have hp_le61 : P.p ≤ 61 := Nat.le_of_dvd (by decide) (show P.p ∣ 37 * 61 from hp_dvd_geom) |> fun _ ↦ by
        rcases P.hp_prime.dvd_mul.mp (show P.p ∣ 37 * 61 from hp_dvd_geom) with h37 | h61
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h37; omega
        · have := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h61; omega
      have hK_le7 : K ≤ 7 := by nlinarith
      have hK_ge6 : 6 ≤ K := by
        by_contra hlt6
        have hK5 : K ≤ 5 := by omega
        have : 2 * K ^ 4 ≤ 2 * 5 ^ 4 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hK5 4)
        omega
      have hK_odd : Odd K := by
        obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
        exact odd_of_dvd_odd_dw5 hm_odd ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
      have hK7 : K = 7 := by rcases hK_odd with ⟨t, ht⟩; omega
      -- Since `K = ∏ r ∈ S₂, r ^ (e_r - 1) = 7` (prime), `S₂ = {7}` and `P.m.factorization 7 = 2`, so `M₂ = 49`!
      have hK_prod : ∏ r ∈ S₂, r ^ (P.m.factorization r - 1) = 7 := by
        rw [← nonGeneratorExcess_eq_prod_S2_dw5 P hq₀, ← hK_eq_K', hK7]
      have h7_in_S₂ : 7 ∈ S₂ := by
        have h7_dvd : 7 ∣ ∏ r ∈ S₂, r ^ (P.m.factorization r - 1) := by rw [hK_prod]
        obtain ⟨r, hr, h7r⟩ := (by norm_num : Nat.Prime 7).prime.exists_mem_finset_dvd h7_dvd
        have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
        have h7_eq : 7 = r :=
          (Nat.prime_dvd_prime_iff_eq (by norm_num) hr_pr).mp ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7r)
        exact h7_eq ▸ hr
      have hS₂_eq : S₂ = {7} := by
        ext r
        simp only [Finset.mem_singleton]
        constructor
        · intro hr
          have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
          have hr_e2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
          have hr_dvd7 : r ∣ 7 := by
            rw [← hK_prod]
            exact dvd_trans (dvd_pow_self r (by omega)) (Finset.dvd_prod_of_mem _ hr)
          exact (Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp hr_dvd7
        · rintro rfl; exact h7_in_S₂
      have he7_eq2 : P.m.factorization 7 = 2 := by
        rw [hS₂_eq, Finset.prod_singleton] at hK_prod
        have he2 : 2 ≤ P.m.factorization 7 := (Finset.mem_filter.mp h7_in_S₂).2
        by_contra hne2
        have h72 : 7 ^ 2 ≤ 7 ^ (P.m.factorization 7 - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hM₂_eq49 : M₂ = 7 ^ 2 := by
        dsimp only [M₂]
        rw [hS₂_eq, Finset.prod_singleton, he7_eq2]
      rw [hM₂_eq49, ← pow_mul, sigma_one_prime_pow_dw5 (by norm_num : Nat.Prime 7)] at hq2_dvd_σM₂
      have hσ74 : ∑ i ∈ Finset.range (2 * 2 + 1), 7 ^ i = 2801 := by decide
      rw [hσ74] at hq2_dvd_σM₂
      exact absurd hq2_dvd_σM₂ (by decide)
  -- Step 6: When `¬ (3 ∣ n)`, `S₁₁ = ∅`, `P.m = q₀ * M₁₂ * M₂`, giving `n < 2 * P.p ^ 7 ∧ n < 2 * q₀ ^ 12`.
  have hnot3 : ¬ (3 ∣ n) → n < 2 * P.p ^ 7 ∧ n < 2 * q₀ ^ 12 := by
    intro h3
    have h3_ndvd_m : ¬ (3 ∣ P.m) := fun h3m ↦ h3 (by
      conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
      exact dvd_mul_of_dvd_right (dvd_pow h3m (by decide)) _)
    set S₁₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1 ∧ r % 3 = 1)
    have hS₁₁_empty : S₁₁ = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr ⟨he1_r, hr1⟩
      have hr_m := Finset.mem_of_mem_erase hr
      have hr_pr := Nat.prime_of_mem_primeFactors hr_m
      have h3_dvd_σr : 3 ∣ σ 1 (r ^ 2) := by
        rw [sigma_one_prime_sq_dw5 hr_pr]
        refine ⟨3 * (r / 3) ^ 2 + 3 * (r / 3) + 1, ?_⟩
        have hr_eq : r = 3 * (r / 3) + 1 := by omega
        conv_lhs => rw [hr_eq]
        ring
      have hr2_dvd_m2 : r ^ 2 ∣ P.m ^ 2 := pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hr_m) 2
      have hcop_r : Nat.Coprime (r ^ 2) (P.m ^ 2 / r ^ 2) := by
        refine (hr_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
        have hr3 : r ^ 3 ∣ P.m ^ 2 := by
          rw [← Nat.mul_div_cancel' hr2_dvd_m2, show r ^ 3 = r ^ 2 * r by ring]
          exact mul_dvd_mul_left (r ^ 2) hd
        have hv := (hr_pr.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm_pos.ne')).mp hr3
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul] at hv
        omega
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      have hσr_dvd_2n : σ 1 (r ^ 2) ∣ 2 * n := by
        rw [← hσn]
        conv_rhs => rw [alpha_one_hn_eq_dw5 P hα1]
        rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
        refine dvd_mul_of_dvd_right ?_ _
        rw [← Nat.mul_div_cancel' hr2_dvd_m2, isMultiplicative_sigma.map_mul_of_coprime hcop_r]
        exact dvd_mul_right _ _
      exact h3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (dvd_trans h3_dvd_σr hσr_dvd_2n))
    have hm_eq : P.m = q₀ * M₁₂ * M₂ := by
      have hfac := (Nat.prod_factorization_pow_eq_self hm_pos.ne').symm
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      have herase : P.m.primeFactors.erase q₀ = S₁₂ ∪ S₂ := by
        ext r
        simp only [Finset.mem_union, S₁₂, S₂, Finset.mem_filter]
        constructor
        · intro hr
          have hr_m := Finset.mem_of_mem_erase hr
          have hr_pr := Nat.prime_of_mem_primeFactors hr_m
          have he1_r : 1 ≤ P.m.factorization r :=
            (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
          by_cases h2 : 2 ≤ P.m.factorization r
          · exact Or.inr ⟨hr, h2⟩
          · have heq1 : P.m.factorization r = 1 := by omega
            have hne0 : r % 3 ≠ 0 := fun h0 ↦ by
              have hr3 : r = 3 :=
                ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
              exact h3_ndvd_m (hr3 ▸ Nat.dvd_of_mem_primeFactors hr_m)
            have hne1 : r % 3 ≠ 1 := fun h1 ↦ by
              have : r ∈ S₁₁ := Finset.mem_filter.mpr ⟨hr, heq1, h1⟩
              rw [hS₁₁_empty] at this; exact Finset.notMem_empty r this
            exact Or.inl ⟨hr, heq1, by omega⟩
        · rintro (⟨hr, _⟩ | ⟨hr, _⟩) <;> exact hr
      have hdisj : Disjoint S₁₂ S₂ :=
        Finset.disjoint_left.mpr fun r h1 h2 ↦ by
          have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2; omega
      rw [hfac, ← Finset.mul_prod_erase P.m.primeFactors _ hq₀, he1, pow_one, herase,
        Finset.prod_union hdisj]
      have h1 : ∏ s ∈ S₁₂, s ^ P.m.factorization s = M₁₂ :=
        Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2.1, pow_one]
      rw [h1, mul_assoc]
    have hM₂_le_p : M₂ ≤ P.p := le_trans hM₂_le_K2 hK2_le_p
    have hM₂_le_q2 : M₂ ≤ q₀ ^ 2 := le_trans hM₂_le_K2 (Nat.pow_le_pow_left hK_lt_q₀.le 2)
    have hp_lt_2q2 : P.p < 2 * q₀ ^ 2 := by
      have hle : P.p ≤ q₀ ^ 2 + q₀ + 1 := Nat.le_of_dvd (by positivity) hp_dvd_geom
      nlinarith
    have hM12_pos : 0 < M₁₂ :=
      Finset.prod_pos fun s hs ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)).pos
    have hn_lt_p7 : n < 2 * P.p ^ 7 := by
      have hM_prod : M₁₂ ^ 2 * M₂ ^ 2 ≤ P.p ^ 4 := by
        calc
          M₁₂ ^ 2 * M₂ ^ 2 ≤ M₂ ^ 2 * M₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM12_le_M₂ 2)
          _ = M₂ ^ 4 := by ring
          _ ≤ P.p ^ 4 := Nat.pow_le_pow_left hM₂_le_p 4
      calc
        n = P.p * (q₀ ^ 2 * (M₁₂ ^ 2 * M₂ ^ 2)) := by
            conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
            rw [hm_eq]; ring
        _ < P.p * ((2 * P.p ^ 2) * P.p ^ 4) :=
            Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_le' hq2_lt_2p2 hM_prod (mul_pos (pow_pos hM12_pos 2) (pow_pos hM₂_pos 2)))
              P.hp_prime.pos
        _ = 2 * P.p ^ 7 := by ring
    have hn_lt_q12 : n < 2 * q₀ ^ 12 := by
      have hM_prod : M₁₂ ^ 2 * M₂ ^ 2 ≤ q₀ ^ 8 := by
        calc
          M₁₂ ^ 2 * M₂ ^ 2 ≤ M₂ ^ 2 * M₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hM12_le_M₂ 2)
          _ = M₂ ^ 4 := by ring
          _ ≤ (q₀ ^ 2) ^ 4 := Nat.pow_le_pow_left hM₂_le_q2 4
          _ = q₀ ^ 8 := by ring
      calc
        n = P.p * (q₀ ^ 2 * (M₁₂ ^ 2 * M₂ ^ 2)) := by
            conv_lhs => rw [alpha_one_hn_eq_dw5 P hα1]
            rw [hm_eq]; ring
        _ < (2 * q₀ ^ 2) * (q₀ ^ 2 * q₀ ^ 8) :=
            Nat.mul_lt_mul_of_lt_of_le' hp_lt_2q2 (Nat.mul_le_mul_left _ hM_prod)
              (mul_pos (pow_pos hq₀_pr.pos 2) (mul_pos (pow_pos hM12_pos 2) (pow_pos hM₂_pos 2)))
        _ = 2 * q₀ ^ 12 := by ring
    exact ⟨hn_lt_p7, hn_lt_q12⟩
  exact ⟨he1, ha0, hK_eq_K', hK_ge3, hK_lt_q₀, hq2_dvd_σM₂, hq2_lt_2K4, hq2_lt_2p2, hq₀_ge53,
    hM12_le_M₂, hnot3⟩

private theorem slice_iii_r_pow_abc_bound_dw5
    {K_abc : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K_abc)
    {ε : ℝ} (hε : 0 < ε) {q₀ r e_r : ℕ}
    (hq₀_pr : q₀.Prime) (hr_pr : r.Prime) (_he2 : 2 ≤ e_r)
    (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ (2 * e_r))) :
    (q₀ : ℝ) ^ (1 + ε) < K_abc ε * (r : ℝ) ^ (1 + (2 * (e_r : ℝ) + 2) * ε) := by
  have hσ_pos : 0 < σ 1 (r ^ (2 * e_r)) := sigma_one_prime_pow_pos_dw5 hr_pr _
  rcases hq2_dvd with ⟨u, hu⟩
  have hu_pos : 0 < u := by
    rcases Nat.eq_zero_or_pos u with rfl | hp
    · rw [mul_zero] at hu; omega
    · exact hp
  set b : ℕ := (r - 1) * q₀ ^ 2 * u
  set c : ℕ := r ^ (2 * e_r + 1)
  have hr2 := hr_pr.two_le
  have hb_pos : 0 < b := mul_pos (mul_pos (by omega) (pow_pos hq₀_pr.pos 2)) hu_pos
  have hsum : 1 + b = c := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hr_pr (2 * e_r)
    rw [hu] at hgeom
    dsimp only [b, c]
    linarith
  -- `q₀ * radical (1 * b * c) < r ^ (2 * e_r + 2)`.
  set R_ub : ℕ := (r - 1) * q₀ * u * r
  have hR_pos : 0 < R_ub := mul_pos (mul_pos (mul_pos (by omega) hq₀_pr.pos) hu_pos) hr_pr.pos
  have hrad_le : radical (1 * b * c) ≤ R_ub := by
    have hsub : (1 * b * c).primeFactors ⊆ R_ub.primeFactors := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp
      refine (Nat.mem_primeFactors_of_ne_zero hR_pos.ne').mpr ⟨hp_pr, ?_⟩
      rw [one_mul] at hp_dvd
      dsimp only [b, c, R_ub] at hp_dvd ⊢
      rcases hp_pr.dvd_mul.mp hp_dvd with hb_d | hc_d
      · rcases hp_pr.dvd_mul.mp hb_d with h1 | hu_d
        · rcases hp_pr.dvd_mul.mp h1 with hr1_d | hq2_d
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr1_d _) _) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp_pr.dvd_of_dvd_pow hq2_d) _) _) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu_d _) _
      · exact dvd_mul_of_dvd_right (hp_pr.dvd_of_dvd_pow hc_d) _
    have h1 : radical (1 * b * c) ≤ radical R_ub := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
        (Nat.prime_of_mem_primeFactors hp).one_le
    exact le_trans h1 (radical_le_self_dw5 hR_pos)
  have hq_rad_lt : q₀ * radical (1 * b * c) < r ^ (2 * e_r + 2) := by
    calc
      q₀ * radical (1 * b * c) ≤ q₀ * R_ub := Nat.mul_le_mul_left q₀ hrad_le
      _ = b * r := by dsimp only [R_ub, b]; ring
      _ < c * r := Nat.mul_lt_mul_of_pos_right (by omega) hr_pr.pos
      _ = r ^ (2 * e_r + 2) := by dsimp only [c]; rw [← pow_succ]
  obtain ⟨hK_pos, hK⟩ := hABC ε hε
  have habc := hK 1 b c (by decide) hb_pos hsum (Nat.coprime_one_left b)
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
  have hrad_div : (radical (1 * b * c) : ℝ) < (r : ℝ) ^ (2 * e_r + 2) / (q₀ : ℝ) := by
    rw [lt_div_iff₀ hq₀_pos_r, mul_comm]
    exact_mod_cast hq_rad_lt
  have hmul : (q₀ : ℝ) ^ (1 + ε) * (r : ℝ) ^ (2 * e_r + 1) <
      (K_abc ε * (r : ℝ) ^ (1 + (2 * (e_r : ℝ) + 2) * ε)) * (r : ℝ) ^ (2 * e_r + 1) := by
    have hrpow_lt : (radical (1 * b * c) : ℝ) ^ (1 + ε) <
        ((r : ℝ) ^ (2 * e_r + 2) / (q₀ : ℝ)) ^ (1 + ε) :=
      Real.rpow_lt_rpow (Nat.cast_nonneg _) hrad_div (by linarith)
    have hstep : (r : ℝ) ^ (2 * e_r + 1) < K_abc ε * ((r : ℝ) ^ (2 * e_r + 2) / (q₀ : ℝ)) ^ (1 + ε) := by
      have hc_cast : (c : ℝ) = (r : ℝ) ^ (2 * e_r + 1) := by dsimp only [c]; push_cast; rfl
      rw [hc_cast] at habc
      exact lt_trans habc (mul_lt_mul_of_pos_left hrpow_lt hK_pos)
    have hmul_q := mul_lt_mul_of_pos_left hstep (Real.rpow_pos_of_pos hq₀_pos_r (1 + ε))
    have hRHS_eq : (q₀ : ℝ) ^ (1 + ε) * (K_abc ε * ((r : ℝ) ^ (2 * e_r + 2) / (q₀ : ℝ)) ^ (1 + ε)) =
        (K_abc ε * (r : ℝ) ^ (1 + (2 * (e_r : ℝ) + 2) * ε)) * (r : ℝ) ^ (2 * e_r + 1) := by
      rw [Real.div_rpow (by positivity) hq₀_pos_r.le]
      have hcancel : (q₀ : ℝ) ^ (1 + ε) * (K_abc ε * (((r : ℝ) ^ (2 * e_r + 2)) ^ (1 + ε) / (q₀ : ℝ) ^ (1 + ε))) =
          K_abc ε * ((r : ℝ) ^ (2 * e_r + 2)) ^ (1 + ε) := by
        have hqne : (q₀ : ℝ) ^ (1 + ε) ≠ 0 := (Real.rpow_pos_of_pos hq₀_pos_r _).ne'
        field_simp [hqne]
      rw [hcancel, ← Real.rpow_natCast (r : ℝ) (2 * e_r + 2), ← Real.rpow_mul hr_pos_r.le,
        mul_assoc, ← Real.rpow_natCast (r : ℝ) (2 * e_r + 1), ← Real.rpow_add hr_pos_r]
      congr 2; push_cast; ring
    rwa [hRHS_eq] at hmul_q
  exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- **[Block 6 — Theorem 6.2 (Slice (iii) Case 1a: Total 0-`Poly` Finiteness & Ochem–Rao Kills)]**:
Whenever a Slice (iii) (`q₀ % 3 = 2, e₀ = 1`) Exact Tier C OPN satisfies Case 1a
(`∃ r ∈ P.m.primeFactors, 3 ≤ P.m.factorization r ∧ q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))`):
1. Constant-1 `EffectiveABC` bound: **`(q₀ : ℝ) ^ (1 / 2 - 3 * ε) < K_abc ε`** for all `0 < ε < 1 / 6`;
2. **Total 0-`Poly` finiteness** under `EffectiveABCConjectureStmt K_abc` (`∃ B, n ≤ B`);
3. **Direct `→ False`** under `OchemRao2014RadicalEulerPrimeStmt` whenever
   `K_abc (1 / 24) ≤ 10 ^ 11 ∨ K_abc (1 / 12) ≤ 3 * 10 ^ 7`! -/
theorem slice_iii_case1a_total_zero_poly_finite_and_or_impossible
    (K_abc : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K_abc) :
    -- (1) Exact constant-1 bound for all `0 < ε < 1 / 6`
    (∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
      r ∈ P.m.primeFactors → 3 ≤ P.m.factorization r →
      q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → (q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * ε) < K_abc ε) ∧
    -- (2) Total 0-Poly finiteness of ALL Slice (iii) Case 1a OPNs
    (∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, 3 ≤ P.m.factorization r ∧
          q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) → n ≤ B) ∧
    -- (3) Direct `→ False` under `OchemRao2014RadicalEulerPrimeStmt`
    (OchemRao2014RadicalEulerPrimeStmt →
      (K_abc (1 / 24) ≤ (10 : ℝ) ^ 11 ∨ K_abc (1 / 12) ≤ 3 * (10 : ℝ) ^ 7) →
      ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → 3 ≤ P.m.factorization r →
        q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) → False) := by
  -- Part 1
  have hpart1 : ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
      r ∈ P.m.primeFactors → 3 ≤ P.m.factorization r →
      q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → (q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * ε) < K_abc ε := by
    intro n q₀ r hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr he_r3 hq2_dvd ε hε _
    have hm_pos : 0 < P.m := m_pos_dw5 P
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    obtain ⟨he1, _, hK_eq_K', _, hK_lt_q₀, _, _, _, _, _, _⟩ :=
      slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
    set e_r : ℕ := P.m.factorization r
    have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by subst h; omega
    -- `r ^ (e_r - 1) ∣ K < q₀`!
    have hr_pow_lt_q₀ : r ^ (e_r - 1) < q₀ := by
      have hr_S2 : r ∈ (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne_q₀, hr⟩, by omega⟩
      have hdvd : r ^ (e_r - 1) ∣ P.m / radical P.m := by
        rw [hK_eq_K', nonGeneratorExcess_eq_prod_S2_dw5 P hq₀]
        exact Finset.dvd_prod_of_mem (fun s ↦ s ^ (P.m.factorization s - 1)) hr_S2
      have hK_pos : 0 < P.m / radical P.m := by omega
      exact lt_of_le_of_lt (Nat.le_of_dvd hK_pos hdvd) hK_lt_q₀
    have hstep := slice_iii_r_pow_abc_bound_dw5 hABC hε hq₀_pr hr_pr (by omega) hq2_dvd
    have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr_pr.one_le
    have hr_rpow_lt : (r : ℝ) ^ (1 + (2 * (e_r : ℝ) + 2) * ε) < (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 4 * ε) := by
      have hexp_le : 1 + (2 * (e_r : ℝ) + 2) * ε ≤ ((1 : ℝ) / 2 + 4 * ε) * ((e_r - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ e_r), Nat.cast_one]
        have he3_r : (3 : ℝ) ≤ (e_r : ℝ) := by exact_mod_cast he_r3
        nlinarith
      have hrpow_lt_q : ((r : ℝ) ^ (e_r - 1)) < (q₀ : ℝ) := by exact_mod_cast hr_pow_lt_q₀
      calc
        (r : ℝ) ^ (1 + (2 * (e_r : ℝ) + 2) * ε)
          ≤ (r : ℝ) ^ (((1 : ℝ) / 2 + 4 * ε) * ((e_r - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hr_ge1 hexp_le
        _ = ((r : ℝ) ^ (e_r - 1)) ^ ((1 : ℝ) / 2 + 4 * ε) := by
            rw [← Real.rpow_natCast (r : ℝ) (e_r - 1), ← Real.rpow_mul hr_pos_r.le, mul_comm]
        _ < (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 4 * ε) :=
            Real.rpow_lt_rpow (by positivity) hrpow_lt_q (by linarith)
    have hK_pos : 0 < K_abc ε := (hABC ε hε).1
    have hmul : (q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * ε) * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 4 * ε) <
        K_abc ε * (q₀ : ℝ) ^ ((1 : ℝ) / 2 + 4 * ε) := by
      rw [← Real.rpow_add hq₀_pos_r]
      have hexp : ((1 : ℝ) / 2 - 3 * ε) + ((1 : ℝ) / 2 + 4 * ε) = 1 + ε := by ring
      rw [hexp]
      exact lt_trans hstep (mul_lt_mul_of_pos_left hr_rpow_lt hK_pos)
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos_r _).le
  -- Part 2: Total finiteness using `ε = 1 / 12` (`q₀ < K_abc (1 / 12) ^ 4`) and Block 1!
  have hpart2 : ∃ B : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → n ≤ (radical n) ^ 2 →
      ∀ P : OddPerfectParams n, P.α = 1 → ∀ q₀ ∈ P.m.primeFactors,
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        (∃ r ∈ P.m.primeFactors, 3 ≤ P.m.factorization r ∧
          q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r))) → n ≤ B := by
    set Q₀ : ℕ := ⌊(K_abc (1 / 12)) ^ 4⌋₊
    set R : ℕ := 9 * Q₀ ^ (2 * 1 + 4)
    refine ⟨(R ^ R) ^ 2, ?_⟩
    intro n hodd hperf htierC P hα1 q₀ hq₀ hp_dvd hq₀_mod3 ⟨r, hr, he3, hq2_dvd⟩
    have he1 : P.m.factorization q₀ = 1 :=
      (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
    have hbd := hpart1 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr he3 hq2_dvd
      (1 / 12 : ℝ) (by norm_num) (by norm_num)
    have hq_lt : (q₀ : ℝ) < (K_abc (1 / 12)) ^ 4 := by
      have h4 := pow_lt_pow_left₀ hbd (by positivity) (by decide : 4 ≠ 0)
      have hL : ((q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * (1 / 12 : ℝ))) ^ (4 : ℕ) = (q₀ : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have : ((1 : ℝ) / 2 - 3 * (1 / 12 : ℝ)) * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [this, Real.rpow_one]
      rwa [hL] at h4
    have hq₀_le : q₀ ≤ Q₀ := Nat.le_floor hq_lt.le
    exact alpha_one_tier_C_n_le_of_q0_e0_bound hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_le he1.le
  -- Part 3: Direct `→ False` under `OchemRao2014RadicalEulerPrimeStmt`
  have hpart3 : OchemRao2014RadicalEulerPrimeStmt →
      (K_abc (1 / 24) ≤ (10 : ℝ) ^ 11 ∨ K_abc (1 / 12) ≤ 3 * (10 : ℝ) ^ 7) →
      ∀ {n q₀ r : ℕ}, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P.α = 1 → n ≤ (radical n) ^ 2 → q₀ ∈ P.m.primeFactors →
        P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) → q₀ % 3 = 2 →
        r ∈ P.m.primeFactors → 3 ≤ P.m.factorization r →
        q₀ ^ 2 ∣ σ 1 (r ^ (2 * P.m.factorization r)) → False := by
    intro hOR14 hK_cases n q₀ r hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr he3 hq2_dvd
    have hm_pos : 0 < P.m := m_pos_dw5 P
    have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
    have he1 : P.m.factorization q₀ = 1 :=
      (slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3).1
    -- Strict `n < (radical n) ^ 2` since `v_{P.p}(n) = 1` (odd) while `v_{P.p}((radical n) ^ 2) = 2` (even)!
    have hn_lt_rad2 : n < (radical n) ^ 2 := by
      refine lt_of_le_of_ne htierC fun heq ↦ ?_
      have hv_n : n.factorization P.p = 1 := by
        have hfac_n := congrArg (fun x ↦ x.factorization P.p) (alpha_one_hn_eq_dw5 P hα1)
        rw [hfac_n, Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'), add_apply,
          P.hp_prime.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
          mul_zero, add_zero]
      have hv_rad2 : ((radical n) ^ 2).factorization P.p = 2 * (radical n).factorization P.p := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hfac_eq := congrArg (fun x ↦ x.factorization P.p) heq
      omega
    obtain ⟨p', α', m', hp'_pr, hcop', _, hα'4, hn_eq', hp'_gt60⟩ := hOR14 n hodd hperf hn_lt_rad2
    have hp'_eq : p' = P.p := euler_prime_eq_of_odd_val_dw5 P hα1 hp'_pr hcop' hα'4 hn_eq'
    have hp_gt60 : 10 ^ 60 < P.p := hp'_eq ▸ hp'_gt60
    -- `10 ^ 60 < P.p ≤ q₀ ^ 2 + q₀ + 1 < (q₀ + 1) ^ 2 ⇒ 10 ^ 30 ≤ q₀`!
    have hq₀_ge30 : 10 ^ 30 ≤ q₀ := by
      have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
        have h := hp_dvd
        rw [he1, mul_one, sigma_one_prime_sq_dw5 hq₀_pr] at h
        exact Nat.le_of_dvd (by positivity) h
      have hsq : (10 ^ 30) ^ 2 < (q₀ + 1) ^ 2 := by
        have h1 : (10 ^ 30) ^ 2 = 10 ^ 60 := by norm_num
        have h2 : q₀ ^ 2 + q₀ + 1 < (q₀ + 1) ^ 2 := by nlinarith [hq₀_pr.two_le]
        omega
      have hlt : 10 ^ 30 < q₀ + 1 := by nlinarith
      omega
    have hq₀_ge30_r : (10 : ℝ) ^ 30 ≤ (q₀ : ℝ) := by exact_mod_cast hq₀_ge30
    rcases hK_cases with hK24 | hK12
    · have hbd := hpart1 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr he3 hq2_dvd
        (1 / 24 : ℝ) (by norm_num) (by norm_num)
      have h8 := pow_lt_pow_left₀ hbd (by positivity) (by decide : 8 ≠ 0)
      have hL : ((q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * (1 / 24 : ℝ))) ^ (8 : ℕ) = (q₀ : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (Nat.cast_nonneg _), ← Real.rpow_natCast (q₀ : ℝ) 3]
        congr 1; norm_num
      rw [hL] at h8
      have h90_lt_88 : (10 : ℝ) ^ 90 < (10 : ℝ) ^ 88 := by
        calc
          (10 : ℝ) ^ 90 = ((10 : ℝ) ^ 30) ^ 3 := by norm_num
          _ ≤ (q₀ : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hq₀_ge30_r 3
          _ < (K_abc (1 / 24)) ^ 8 := h8
          _ ≤ ((10 : ℝ) ^ 11) ^ 8 := pow_le_pow_left₀ (hABC _ (by norm_num)).1.le hK24 8
          _ = (10 : ℝ) ^ 88 := by norm_num
      exact absurd h90_lt_88 (by norm_num)
    · have hbd := hpart1 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3 hr he3 hq2_dvd
        (1 / 12 : ℝ) (by norm_num) (by norm_num)
      have h4 := pow_lt_pow_left₀ hbd (by positivity) (by decide : 4 ≠ 0)
      have hL : ((q₀ : ℝ) ^ ((1 : ℝ) / 2 - 3 * (1 / 12 : ℝ))) ^ (4 : ℕ) = (q₀ : ℝ) := by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        have : ((1 : ℝ) / 2 - 3 * (1 / 12 : ℝ)) * ((4 : ℕ) : ℝ) = 1 := by norm_num
        rw [this, Real.rpow_one]
      rw [hL] at h4
      have hcontra : (10 : ℝ) ^ 30 < (3 * (10 : ℝ) ^ 7) ^ 4 := by
        calc
          (10 : ℝ) ^ 30 ≤ (q₀ : ℝ) := hq₀_ge30_r
          _ < (K_abc (1 / 12)) ^ 4 := h4
          _ ≤ (3 * (10 : ℝ) ^ 7) ^ 4 := pow_le_pow_left₀ (hABC _ (by norm_num)).1.le hK12 4
      exact absurd hcontra (by norm_num)
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **[Block 6 — Theorem 6.3 (Slice (iii) Case 1b: 0-`Poly` Collapse)]**:
Whenever a Slice (iii) (`q₀ % 3 = 2, e₀ = 1`) Exact Tier C OPN satisfies Case 1b
(`r ∈ P.m.primeFactors`, `P.m.factorization r = 2`, `q₀ ^ 2 ∣ σ 1 (r ^ 4)`):
1. **`q₀ % 30 = 11`**;
2. **`r ∣ K` and `3 ≤ K / r`** (with `K = P.m / radical P.m`);
3. Under `EffectiveABCConjectureStmt K_abc`, for EVERY `0 < ε`:
   - **`(q₀ : ℝ) ^ (1 + ε) < K_abc ε * (r : ℝ) ^ (1 + 6 * ε)`**;
   - **`((eulerGeneratorCofactor P q₀ * (K / r) ^ 2 : ℕ) : ℝ) < 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε)`**! -/
theorem slice_iii_case1b_collapse_zero_poly
    {n q₀ r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_mod3 : q₀ % 3 = 2)
    (hr : r ∈ P.m.primeFactors) (hr2 : P.m.factorization r = 2)
    (hq2_dvd : q₀ ^ 2 ∣ σ 1 (r ^ 4)) :
    let K := P.m / radical P.m
    let g := eulerGeneratorCofactor P q₀
    q₀ % 30 = 11 ∧
    r ∣ K ∧ 3 ≤ K / r ∧
    (∀ (K_abc : ℝ → ℝ), EffectiveABCConjectureStmt K_abc → ∀ ε : ℝ, 0 < ε →
      (q₀ : ℝ) ^ (1 + ε) < K_abc ε * (r : ℝ) ^ (1 + 6 * ε) ∧
      ((g * (K / r) ^ 2 : ℕ) : ℝ) < 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε)) := by
  intro K g
  have hm_pos : 0 < P.m := m_pos_dw5 P
  have hm_odd : Odd P.m := m_odd_dw5 hodd P
  have hq₀_pr := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_dw5 hm_odd (Nat.dvd_of_mem_primeFactors hq₀)
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  obtain ⟨he1, _, hK_eq_K', hK_ge3, hK_lt_q₀, _, _, _, hq₀_ge53, _, _⟩ :=
    slice_iii_unconditional_anatomy_and_53_le_q0 hodd hperf P hα1 htierC hq₀ hp_dvd hq₀_mod3
  -- Step 1: `q₀ % 30 = 11` (from `Odd q₀`, `q₀ % 3 = 2`, and `q₀ ∣ Φ_5(r)` with `53 ≤ q₀ ⇒ q₀ % 5 = 1`).
  have hq₀_mod5 : q₀ % 5 = 1 := by
    have hq_dvd_σ : q₀ ∣ ∑ i ∈ Finset.range 5, r ^ i := by
      have h1 : q₀ ∣ σ 1 (r ^ 4) := dvd_trans (dvd_pow_self q₀ (by decide)) hq2_dvd
      rwa [sigma_one_prime_pow_dw5 hr_pr] at h1
    rcases prime_dvd_geom_prime_exp_dw5 (by norm_num : Nat.Prime 5) hq₀_pr hq_dvd_σ with h5 | h1
    · omega
    · exact h1
  have hq₀_mod30 : q₀ % 30 = 11 := by
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- Step 2: `r ∣ K` and `3 ≤ K / r`.
  have hr_ne_q₀ : r ≠ q₀ := fun h ↦ by subst h; omega
  have hr_S2 : r ∈ (P.m.primeFactors.erase q₀).filter (fun s ↦ 2 ≤ P.m.factorization s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hr_ne_q₀, hr⟩, by omega⟩
  have hr_dvd_K : r ∣ K := by
    dsimp only [K]
    rw [hK_eq_K', nonGeneratorExcess_eq_prod_S2_dw5 P hq₀]
    have h := Finset.dvd_prod_of_mem (fun s ↦ s ^ (P.m.factorization s - 1)) hr_S2
    rwa [hr2, show 2 - 1 = 1 by decide, pow_one] at h
  set K₁ : ℕ := K / r
  have hK_fac : r * K₁ = K := Nat.mul_div_cancel' hr_dvd_K
  have hK₁_pos : 0 < K₁ := by
    rcases Nat.eq_zero_or_pos K₁ with h0 | hp
    · rw [h0, mul_zero] at hK_fac; omega
    · exact hp
  have hK₁_odd : Odd K₁ := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_dvd : K ∣ P.m := ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
    exact odd_of_dvd_odd_dw5 hm_odd (dvd_trans ⟨r, by rw [← hK_fac, mul_comm]⟩ hK_dvd)
  have hK₁_ne1 : K₁ ≠ 1 := by
    intro h1
    have hKr : K = r := by rw [← hK_fac, h1, mul_one]
    -- Every `s ∈ P.m.primeFactors` with `s ≠ r` has `P.m.factorization s = 1`, hence `IsOneRestrained n`!
    have hall : ∀ s ∈ P.m.primeFactors, s ≠ r → P.m.factorization s = 1 := by
      intro s hs hsr
      by_cases hsq : s = q₀
      · exact hsq ▸ he1
      · have hs_pr := Nat.prime_of_mem_primeFactors hs
        have he_ge1 : 1 ≤ P.m.factorization s :=
          (hs_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs)
        by_contra hne1
        have hs_S2 : s ∈ (P.m.primeFactors.erase q₀).filter (fun x ↦ 2 ≤ P.m.factorization x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hsq, hs⟩, by omega⟩
        have hs_dvd_K : s ∣ K := by
          dsimp only [K]
          rw [hK_eq_K', nonGeneratorExcess_eq_prod_S2_dw5 P hq₀]
          exact dvd_trans (dvd_pow_self s (by omega))
            (Finset.dvd_prod_of_mem (fun x ↦ x ^ (P.m.factorization x - 1)) hs_S2)
        rw [hKr] at hs_dvd_K
        exact hsr ((Nat.prime_dvd_prime_iff_eq hs_pr hr_pr).mp hs_dvd_K)
    have h1r : IsOneRestrained n := all_other_exp_one_imp_isOneRestrained_dw5 P hα1 hall
    obtain ⟨he3, _, _, _, _, _, _, _⟩ := one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
    have h3_in_m : 3 ∈ P.m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
    have hr_eq3 : r = 3 := by
      by_contra hne3
      have h31 := hall 3 h3_in_m (Ne.symm hne3)
      omega
    rw [hr_eq3, sigma_one_prime_pow_dw5 Nat.prime_three] at hq2_dvd
    have hσ34 : ∑ i ∈ Finset.range (4 + 1), 3 ^ i = 11 ^ 2 := by decide
    rw [hσ34] at hq2_dvd
    have hq_dvd11 : q₀ ∣ 11 :=
      hq₀_pr.dvd_of_dvd_pow (dvd_trans (dvd_pow_self q₀ (by decide)) hq2_dvd)
    have hq11 : q₀ = 11 := (Nat.prime_dvd_prime_iff_eq hq₀_pr (by norm_num)).mp hq_dvd11
    omega
  have hK₁_ge3 : 3 ≤ K₁ := by rcases hK₁_odd with ⟨t, ht⟩; omega
  -- Step 3: `EffectiveABC` bounds for ALL `ε > 0`.
  have hpinch : (q₀ - 1) * g * K ^ 2 < q₀ ^ 3 := by
    have h := ((odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.2.2.1
      (not_lt_of_ge htierC)).2
    dsimp only [g, K]
    rwa [hK_eq_K']
  have hgK1_r2_lt : g * K₁ ^ 2 * r ^ 2 < 2 * q₀ ^ 2 := by
    have hmul : (q₀ - 1) * (g * K₁ ^ 2 * r ^ 2) < (q₀ - 1) * (2 * q₀ ^ 2) := by
      calc
        (q₀ - 1) * (g * K₁ ^ 2 * r ^ 2)
          = (q₀ - 1) * g * (r * K₁) ^ 2 := by ring
        _ = (q₀ - 1) * g * K ^ 2 := by rw [hK_fac]
        _ < q₀ ^ 3 := hpinch
        _ = q₀ * q₀ ^ 2 := by ring
        _ ≤ (2 * (q₀ - 1)) * q₀ ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (q₀ - 1) * (2 * q₀ ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hr_lt_q₀ : r < q₀ := by
    have hr_lt_K : r < K := by
      rw [← hK_fac]
      exact lt_mul_of_one_lt_right hr_pr.pos (by omega)
    exact lt_trans hr_lt_K hK_lt_q₀
  refine ⟨hq₀_mod30, hr_dvd_K, hK₁_ge3, fun K_abc hABC ε hε ↦ ?_⟩
  have hq2_dvd' : q₀ ^ 2 ∣ σ 1 (r ^ (2 * 2)) := hq2_dvd
  have hstep1 : (q₀ : ℝ) ^ (1 + ε) < K_abc ε * (r : ℝ) ^ (1 + 6 * ε) := by
    have h := slice_iii_r_pow_abc_bound_dw5 hABC hε hq₀_pr hr_pr (le_refl 2) hq2_dvd'
    have h6 : (2 * ((2 : ℕ) : ℝ) + 2) = 6 := by norm_num
    rwa [h6] at h
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀_pr.pos
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pr.pos
  have hK_pos : 0 < K_abc ε := (hABC ε hε).1
  have hr_lt_q₀_r : (r : ℝ) < (q₀ : ℝ) := by exact_mod_cast hr_lt_q₀
  -- From `(q₀)^(2 + 2ε) < (K_abc ε)^2 * r^2 * r^(12ε) < (K_abc ε)^2 * r^2 * q₀^(12ε)`,
  -- get `q₀^(2 - 10ε) < (K_abc ε)^2 * r^2`, multiply by `g * K₁^2`, and cancel `q₀^(2 - 10ε)`!
  have hq_2m10 : (q₀ : ℝ) ^ (2 - 10 * ε) < (K_abc ε) ^ 2 * (r : ℝ) ^ 2 := by
    have hsq := pow_lt_pow_left₀ hstep1 (by positivity) (by decide : 2 ≠ 0)
    have hmul : (q₀ : ℝ) ^ (2 - 10 * ε) * (q₀ : ℝ) ^ (12 * ε) <
        ((K_abc ε) ^ 2 * (r : ℝ) ^ 2) * (q₀ : ℝ) ^ (12 * ε) := by
      rw [← Real.rpow_add hq₀_pos_r]
      have hL : (q₀ : ℝ) ^ ((2 - 10 * ε) + 12 * ε) = ((q₀ : ℝ) ^ (1 + ε)) ^ 2 := by
        rw [← Real.rpow_natCast ((q₀ : ℝ) ^ (1 + ε)) 2, ← Real.rpow_mul hq₀_pos_r.le]
        congr 1; push_cast; ring
      have hR : (K_abc ε * (r : ℝ) ^ (1 + 6 * ε)) ^ 2 =
          (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ (12 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((r : ℝ) ^ (1 + 6 * ε)) 2, ← Real.rpow_mul hr_pos_r.le,
          mul_assoc, ← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_add hr_pos_r]
        congr 2; push_cast; ring
      rw [hL]
      calc
        ((q₀ : ℝ) ^ (1 + ε)) ^ 2 < (K_abc ε * (r : ℝ) ^ (1 + 6 * ε)) ^ 2 := hsq
        _ = (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (r : ℝ) ^ (12 * ε) := hR
        _ < (K_abc ε) ^ 2 * (r : ℝ) ^ 2 * (q₀ : ℝ) ^ (12 * ε) :=
            mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hr_pos_r.le hr_lt_q₀_r (by linarith)) (by positivity)
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos_r _).le
  have hg_pos : 0 < g :=
    (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
  have hstep2 : ((g * K₁ ^ 2 : ℕ) : ℝ) < 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε) := by
    have hmul : ((g * K₁ ^ 2 : ℕ) : ℝ) * (q₀ : ℝ) ^ (2 - 10 * ε) <
        (2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε)) * (q₀ : ℝ) ^ (2 - 10 * ε) := by
      have hgK1_pos : (0 : ℝ) < ((g * K₁ ^ 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (mul_pos hg_pos (pow_pos hK₁_pos 2))
      have hcast_lt : ((g * K₁ ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 < 2 * (q₀ : ℝ) ^ 2 := by
        have h : ((g * K₁ ^ 2 * r ^ 2 : ℕ) : ℝ) < ((2 * q₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hgK1_r2_lt
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h
      have hRHS_eq : (2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε)) * (q₀ : ℝ) ^ (2 - 10 * ε) =
          (K_abc ε) ^ 2 * (2 * (q₀ : ℝ) ^ 2) := by
        calc
          (2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε)) * (q₀ : ℝ) ^ (2 - 10 * ε)
            = 2 * (K_abc ε) ^ 2 * ((q₀ : ℝ) ^ (10 * ε) * (q₀ : ℝ) ^ (2 - 10 * ε)) := by ring
          _ = 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (10 * ε + (2 - 10 * ε)) := by rw [← Real.rpow_add hq₀_pos_r]
          _ = 2 * (K_abc ε) ^ 2 * (q₀ : ℝ) ^ (2 : ℕ) := by
              rw [show 10 * ε + (2 - 10 * ε) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ = (K_abc ε) ^ 2 * (2 * (q₀ : ℝ) ^ 2) := by ring
      rw [hRHS_eq]
      calc
        ((g * K₁ ^ 2 : ℕ) : ℝ) * (q₀ : ℝ) ^ (2 - 10 * ε)
          < ((g * K₁ ^ 2 : ℕ) : ℝ) * ((K_abc ε) ^ 2 * (r : ℝ) ^ 2) :=
            mul_lt_mul_of_pos_left hq_2m10 hgK1_pos
        _ = (K_abc ε) ^ 2 * (((g * K₁ ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2) := by ring
        _ < (K_abc ε) ^ 2 * (2 * (q₀ : ℝ) ^ 2) := mul_lt_mul_of_pos_left hcast_lt (by positivity)
    exact lt_of_mul_lt_mul_right hmul (Real.rpow_pos_of_pos hq₀_pos_r _).le
  exact ⟨hstep1, hstep2⟩

/-- **[Block 6 — Theorem 6.4 (Descartes Anti-Spoof Filter & Oracle Guardrail #2 Witness)]**:
Explicitly certifies:
1. Descartes' spoof `N = 198585576189 = 3²·7²·11²·13²·19²·61` is odd, NOT perfect (`¬ Nat.Perfect N`),
   has `radical N = 3480477`, and lies strictly inside Exact Tier C (`N < (radical N) ^ 2`),
   while its spoof Euler component `22021 = 19 ^ 2 * 61` is composite (`¬ Nat.Prime 22021`);
2. Oracle Guardrail #2 witness: `(13, 61)` is a genuine mutual-`Φ₃` prime pair
   (`61 ∣ 13² + 13 + 1`, `13 ∣ 61² + 61 + 1`, `¬ 13² ∣ 61² + 61 + 1`), confirming why
   Theorem 1.1 avoids any false mutual-`Φ₃` claim. -/
theorem descartesSpoof_tierC_final_three_slices_filter :
    let N : ℕ := 198585576189
    Odd N ∧ ¬ Nat.Perfect N ∧
    radical N = 3480477 ∧ N < (radical N) ^ 2 ∧
    22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 ∧
    (Nat.Prime 13 ∧ Nat.Prime 61 ∧
      61 ∣ 13 ^ 2 + 13 + 1 ∧ 13 ∣ 61 ^ 2 + 61 + 1 ∧ ¬ (13 ^ 2 ∣ 61 ^ 2 + 61 + 1)) := by
  intro N
  have hodd : Odd N := ⟨99292788094, by decide⟩
  have hnp : ¬ Nat.Perfect N := descartesSpoof_one_restrained_kill_filter.1
  have hpf : N.primeFactors = {3, 7, 11, 13, 19, 61} := by
    dsimp only [N]
    rw [← descartesSpoofNat_eq]
    exact descartesSpoofNat_primeFactors
  have hrad : radical N = 3480477 := by
    unfold radical
    rw [hpf]
    decide
  have htierC : N < (radical N) ^ 2 := by
    rw [hrad]
    dsimp only [N]
    norm_num
  exact ⟨hodd, hnp, hrad, htierC, by decide, by norm_num,
    ⟨by norm_num, by norm_num, by decide, by decide, by decide⟩⟩

end Strategy.Proofs
