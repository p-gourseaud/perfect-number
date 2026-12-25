module

public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Assumptions.Proofs.Dickson
public import Assumptions.Proofs.Nielsen
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.BigOmegaLinearBounds
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
public import Strategy.Proofs.RadicalRegimeWorldRecord43_72
public import Strategy.Proofs.RadicalTierCConditionalCorridor
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.ResidualLocksTight
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tier C Corridor Crushing & Moonshot Global Conditional `no_odd_perfect` Reductions

This module establishes five major blocks on the Exact Tier C corridor (`n ≤ (radical n) ^ 2`)
and global conditional reductions of `Odd n → Nat.Perfect n → False`:

- **Block 1 (`B-1`)**: 100% unconditional elimination of `q₀ ≡ 2 (mod 3), e₀ ≥ 2` in Exact Tier C
  (`tier_C_q0_mod3_eq2_e0_ge_two_unconditional`), collapsing Slice III to `e₀ = 1, a = 0`.
- **Block 2 (`B-2`)**: 100% unconditional `a = 1` elimination on `e₀ = 1`, full reciprocity
  anatomy (`m ≥ 4`, `g ∣ Φ_{r₀}(m)`, coprime *abc* equation, `3 * K' ^ 2 < q₀` uniformly incl.
  `q₀ = 7`), and Ochem–Rao explosion (`3 ^ 80 < q₀ ∧ 10 ^ 102 < P.p`).
- **Block 3 (`B-3`)**: 100% unconditional 9-prime 3-adic cascade killing `e₃ = 4, p = 757`, and
  complete `q₀ = 3` repunit pinch (`g = 1`, `2p = 3^{r₀} - 1`, `4sv^2 = 3^{r₀} + 1`, `ℓ ≡ 1 (2r₀)`).
- **Block 4 (`B-4`)**: Purely rational separability of `Φ_{r₀}(X) + 1`, unconditional
  `v_{q₀}(σ(M₂^2)) ≤ 4` (including `q₀ = 3`), and pure-`JRB` bounded-`e₀` `ω, K', q₀, p` explosion.
- **Block 5 (`W1-5ab`, `W1-3b`, `W1-4abc`)**: Honest, anti-`IMP-12`-audited global conditional
  reductions (`SelfContainedOddProductABCStmt`, `SmoothnessSafeUniformJRBStmt`), unconditional
  multi-layer Lock B factorial-root obstruction, and anti-`IMP-12` + Descartes spoof safeguards.
-/

public section

namespace Strategy.Proofs

open Assumptions ArithmeticFunction Finset
open scoped sigma

/-! ### Shared Pure-`ℕ` Helpers -/

private theorem m_pos_w7 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  mul_pos (mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_w7 {a b : ℕ} (hb : Odd b) (hdvd : a ∣ b) : Odd a := by
  rcases hdvd with ⟨k, rfl⟩
  exact (Nat.odd_mul.mp hb).1

private theorem m_odd_w7 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.m := by
  have hm2_dvd : P.m ^ 2 ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_left _ _
  have hm_dvd : P.m ∣ n := dvd_trans (dvd_pow_self P.m (by decide)) hm2_dvd
  exact odd_of_dvd_odd_w7 hodd hm_dvd

private theorem alpha_one_hn_eq_w7 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq
  rw [hα1, pow_one] at h
  exact h

private theorem alpha_one_half_p_add_one_eq_w7 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (P.p + 1) / 2 = P.s * P.v ^ 2 := by
  have hσ := P.hsigma_p
  rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
    Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at hσ
  have h2 : 2 * (P.s * P.v ^ 2) = P.p + 1 := by linarith
  omega

private theorem alpha_one_K_sq_le_p_of_tier_C_w7 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2) :
    (P.m / radical P.m) ^ 2 ≤ P.p := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hK2_rad2 : (P.m / radical P.m) ^ 2 * (radical n) ^ 2 = P.p * n := by
    calc
      (P.m / radical P.m) ^ 2 * (radical n) ^ 2
        = P.p ^ 2 * ((P.m / radical P.m) * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p * (P.p * P.m ^ 2) := by rw [hKm]; ring
      _ = P.p * n := by rw [← alpha_one_hn_eq_w7 P hα1]
  have hmul : (P.m / radical P.m) ^ 2 * n ≤ P.p * n := by
    calc
      (P.m / radical P.m) ^ 2 * n
        ≤ (P.m / radical P.m) ^ 2 * (radical n) ^ 2 := Nat.mul_le_mul_left _ htierC
      _ = P.p * n := hK2_rad2
  exact Nat.le_of_mul_le_mul_right hmul hperf.2

private theorem sigma_one_coprime_proper_div_lt_two_mul_w7 {n d : ℕ}
    (hperf : Nat.Perfect n) (hd_pos : 0 < d) (hd : d ∣ n)
    (hcop : Nat.Coprime d (n / d)) (hproper : d < n) :
    σ 1 d < 2 * d := by
  have hnd_eq : d * (n / d) = n := Nat.mul_div_cancel' hd
  have hA_gt1 : 1 < n / d := by
    by_contra hle
    have hnd1 : n / d ≤ 1 := by omega
    have : n ≤ d := by
      calc n = d * (n / d) := hnd_eq.symm
        _ ≤ d * 1 := Nat.mul_le_mul_left d hnd1
        _ = d := mul_one d
    omega
  have hσ_gt : n / d < σ 1 (n / d) := by
    rw [sigma_one_apply]
    have h1 : 1 ∈ (n / d).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hself : n / d ∈ (n / d).divisors := Nat.mem_divisors_self _ (by omega)
    have hsub : ({1, n / d} : Finset ℕ) ⊆ (n / d).divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun x ↦ x) hsub
    rw [Finset.sum_pair (by omega)] at hsum_le
    omega
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσ_mul : σ 1 d * σ 1 (n / d) = 2 * (d * (n / d)) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime hcop, hnd_eq, hσ_n]
  have hσd_pos : 0 < σ 1 d := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx) ⟨1, Nat.one_mem_divisors.mpr hd_pos.ne'⟩
  have hlt : σ 1 d * (n / d) < (2 * d) * (n / d) := by
    calc
      σ 1 d * (n / d) < σ 1 d * σ 1 (n / d) := Nat.mul_lt_mul_of_pos_left hσ_gt hσd_pos
      _ = (2 * d) * (n / d) := by rw [hσ_mul]; ring
  exact Nat.lt_of_mul_lt_mul_right hlt

private theorem sigma_one_prime_pow_w7 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private theorem sigma_one_prod_prime_pows_w7 {S : Finset ℕ} {f : ℕ → ℕ}
    (hpr : ∀ r ∈ S, r.Prime) :
    σ 1 (∏ r ∈ S, r ^ f r) = ∏ r ∈ S, σ 1 (r ^ f r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact isMultiplicative_sigma.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_pr : r.Prime := hs_pr r hr
      have hne : a ≠ r := fun h ↦ ha (h ▸ hr)
      exact ((Nat.coprime_primes ha_pr hr_pr).mpr hne).pow (f a) (f r)
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem sigma_one_eq_prod_primeFactors_w7 {m : ℕ} (hm : m ≠ 0) :
    σ 1 m = ∏ q ∈ m.primeFactors, σ 1 (q ^ (m.factorization q)) := by
  have hfac := Nat.prod_factorization_pow_eq_self hm
  rw [Finsupp.prod] at hfac
  have hsupp : m.factorization.support = m.primeFactors := Nat.support_factorization m
  rw [hsupp] at hfac
  conv_lhs => rw [← hfac]
  exact sigma_one_prod_prime_pows_w7 (fun r hr ↦ Nat.prime_of_mem_primeFactors hr)

private theorem prime_dvd_geom_sum_prime_w7 {q r₀ ℓ : ℕ} (hr₀ : r₀.Prime) (hℓ : ℓ.Prime)
    (hdiv : ℓ ∣ ∑ i ∈ Finset.range r₀, q ^ i) :
    (q % ℓ = 1 ∧ ℓ = r₀) ∨ ℓ % r₀ = 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hsum0 : ((∑ i ∈ Finset.range r₀, q ^ i : ℕ) : ZMod ℓ) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  by_cases hq1 : (q : ZMod ℓ) = 1
  · left
    have hq_mod : q % ℓ = 1 := by
      have h1 : (q : ZMod ℓ) = (1 : ℕ) := by simpa only [Nat.cast_one] using hq1
      have := (ZMod.natCast_eq_natCast_iff' q 1 ℓ).mp h1
      rwa [Nat.mod_eq_of_lt hℓ.one_lt] at this
    have hr₀_zero : (r₀ : ZMod ℓ) = 0 := by
      have hcast : ((∑ i ∈ Finset.range r₀, q ^ i : ℕ) : ZMod ℓ) = (r₀ : ZMod ℓ) := by
        push_cast
        simp only [hq1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hcast, hsum0]
    have hℓ_dvd_r₀ : ℓ ∣ r₀ := (ZMod.natCast_eq_zero_iff r₀ ℓ).mp hr₀_zero
    exact ⟨hq_mod, (Nat.prime_dvd_prime_iff_eq hℓ hr₀).mp hℓ_dvd_r₀⟩
  · right
    have hq_ne0 : (q : ZMod ℓ) ≠ 0 := by
      intro h0
      have hcast : ((∑ i ∈ Finset.range r₀, q ^ i : ℕ) : ZMod ℓ) = 1 := by
        have hr₀_pos : 1 ≤ r₀ := hr₀.one_le
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hr₀_pos
        rw [hk, Finset.sum_range_succ', pow_zero]
        push_cast
        simp only [pow_succ', h0, zero_mul, Finset.sum_const_zero, zero_add]
      rw [hcast] at hsum0
      exact one_ne_zero hsum0
    have hpow1 : (q : ZMod ℓ) ^ r₀ = 1 := by
      have hmul : ((q : ZMod ℓ) - 1) * (∑ i ∈ Finset.range r₀, (q : ZMod ℓ) ^ i) =
          (q : ZMod ℓ) ^ r₀ - 1 := by
        have hgeom := geom_sum_mul (q : ZMod ℓ) r₀
        rw [mul_comm] at hgeom
        exact hgeom
      have hsum_z : ∑ i ∈ Finset.range r₀, (q : ZMod ℓ) ^ i = 0 := by
        simpa only [Nat.cast_sum, Nat.cast_pow] using hsum0
      rw [hsum_z, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    let u : (ZMod ℓ)ˣ := Units.mk0 (q : ZMod ℓ) hq_ne0
    have hu_pow : u ^ r₀ = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      exact hpow1
    have hu_ne1 : u ≠ 1 := by
      intro h1
      apply hq1
      have := congrArg Units.val h1
      simpa only [u, Units.val_mk0, Units.val_one] using this
    have hord_dvd : orderOf u ∣ r₀ := orderOf_dvd_of_pow_eq_one hu_pow
    have hord_ne1 : orderOf u ≠ 1 := by
      intro h1
      exact hu_ne1 (orderOf_eq_one_iff.mp h1)
    have hord_eq : orderOf u = r₀ := (hr₀.eq_one_or_self_of_dvd _ hord_dvd).resolve_left hord_ne1
    have hdvd_card : r₀ ∣ Fintype.card (ZMod ℓ)ˣ := by
      rw [← hord_eq]
      exact orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ] at hdvd_card
    obtain ⟨k, hk⟩ := hdvd_card
    have hℓ_eq : ℓ = r₀ * k + 1 := by have := hℓ.two_le; omega
    rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀.one_lt]

private theorem all_other_exp_one_imp_isOneRestrained_w7 {n q₀ : ℕ}
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hall : ∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1) :
    IsOneRestrained n := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  unfold IsOneRestrained
  have hsub :
      n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) ⊆ {q₀} := by
    intro r hr
    obtain ⟨hr_n, _, hr4⟩ := Finset.mem_filter.mp hr
    rw [(omega_and_radical_eq_of_params n P).1] at hr_n
    rcases Finset.mem_insert.mp hr_n with rfl | hr_m
    · have hfp : n.factorization P.p = 1 := by
        rw [congrArg (fun x ↦ x.factorization P.p) (alpha_one_hn_eq_w7 P hα1),
          Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
          add_apply, P.hp_prime.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
          Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
          mul_zero, add_zero]
      omega
    · rw [Finset.mem_singleton]
      by_contra hrq
      have hfr1 := hall r hr_m hrq
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
      have hr_ne_p : r ≠ P.p := fun h ↦
        (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (h ▸ Nat.dvd_of_mem_primeFactors hr_m)
      have hfn : n.factorization r = 2 * P.m.factorization r := by
        rw [congrArg (fun x ↦ x.factorization r) (alpha_one_hn_eq_w7 P hα1),
          Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_eq_zero_of_not_dvd (fun hd ↦
            hr_ne_p ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hd)),
          zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
      omega
  exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])

private theorem nonGeneratorExcess_eq_prod_w7 {n q₀ : ℕ} (P : OddPerfectParams n)
    (hq₀ : q₀ ∈ P.m.primeFactors) :
    nonGeneratorExcess P q₀ =
      ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
        r ^ (P.m.factorization r - 1) := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hprod_m : ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r) = P.m := by
    have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hK_prod : K = ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) := by
    have hmul : (∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1)) * radical P.m = P.m := by
      unfold radical
      rw [← Finset.prod_mul_distrib]
      have hcongr : ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r - 1) * r =
          ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hr_ge1 : 1 ≤ P.m.factorization r :=
          ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr)
        rw [← pow_succ, Nat.sub_add_cancel hr_ge1]
      rw [hcongr, hprod_m]
    exact Nat.eq_of_mul_eq_mul_right hrad_pos (hKm.trans hmul.symm)
  have hsplit : K = q₀ ^ (P.m.factorization q₀ - 1) *
      ∏ r ∈ P.m.primeFactors.erase q₀, r ^ (P.m.factorization r - 1) := by
    rw [hK_prod, ← Finset.mul_prod_erase _ _ hq₀]
  have hK'_eq : nonGeneratorExcess P q₀ =
      ∏ r ∈ P.m.primeFactors.erase q₀, r ^ (P.m.factorization r - 1) := by
    unfold nonGeneratorExcess
    change K / q₀ ^ (P.m.factorization q₀ - 1) = _
    rw [hsplit, Nat.mul_div_cancel_left _ (pow_pos hq₀_pr.pos _)]
  rw [hK'_eq]
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) fun r hr hr_not ↦ ?_
  have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr
  have hr_ge1 : 1 ≤ P.m.factorization r :=
    ((Nat.prime_of_mem_primeFactors hr_m).dvd_iff_one_le_factorization hm_pos.ne').mp
      (Nat.dvd_of_mem_primeFactors hr_m)
  have hlt2 : ¬ (2 ≤ P.m.factorization r) := fun h2 ↦
    hr_not (Finset.mem_filter.mpr ⟨hr, h2⟩)
  have h1 : P.m.factorization r - 1 = 0 := by omega
  rw [h1, pow_zero]

private theorem M2_le_K'_sq_w7 {n q₀ : ℕ} (P : OddPerfectParams n) (hq₀ : q₀ ∈ P.m.primeFactors) :
    (∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
      r ^ (P.m.factorization r)) ≤ (nonGeneratorExcess P q₀) ^ 2 := by
  rw [nonGeneratorExcess_eq_prod_w7 P hq₀, ← Finset.prod_pow]
  refine Finset.prod_le_prod fun r hr ↦ ?_
  have hr2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
  have hr_pos : 0 < r := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
    (Finset.mem_filter.mp hr).1)).pos
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hr_pos (by omega)

private theorem prime_dvd_finset_prod_w7 {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    {s : Finset α} {f : α → ℕ} (hd : p ∣ ∏ x ∈ s, f x) :
    ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hd
    exact absurd (Nat.le_of_dvd (by decide) hd) (by have := hp.two_le; omega)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem two_mul_sq_lt_nine_mul_pred_sq_w7 {q : ℕ} (hq : 3 ≤ q) :
    2 * q ^ 2 < 9 * (q - 1) ^ 2 := by
  have h1 : q = (q - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  set t := q - 1
  have ht : 2 ≤ t := by omega
  rw [h1]
  nlinarith

/-! ### Block 1 — 100% Unconditional Complete Kill of `q₀ ≡ 2 (mod 3), e₀ ≥ 2` in Tier C (`B-1`) -/

/-- **[Block 1 — Theorem 1.1 (`B-1`, 100% Unconditional)]**:
Every odd perfect number with `P.α = 1`, Euler generator `q₀ ∈ P.m.primeFactors` satisfying
`q₀ % 3 = 2`, and exponent `2 ≤ P.m.factorization q₀` satisfies Exact Tier C `(radical n) ^ 2 < n`
unconditionally (zero conjectures!). In particular, Slice III (`q₀ ≡ 2 (mod 3)`) of the
Exact Tier C corridor collapses unconditionally to `e₀ = 1 ∧ ¬ (q₀ ∣ P.s * P.v ^ 2)`. -/
theorem tier_C_q0_mod3_eq2_e0_ge_two_unconditional
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmod2 : q₀ % 3 = 2) (he0 : 2 ≤ P.m.factorization q₀) :
    (radical n) ^ 2 < n := by
  obtain ⟨hpre, hge3, heq2, _⟩ :=
    alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀ hp_dvd hmod2
  by_cases he3 : 3 ≤ P.m.factorization q₀
  · exact hge3 he3
  have he2 : P.m.factorization q₀ = 2 := by omega
  obtain ⟨hq₀11, hf_ge1, _⟩ := heq2 he2
  by_cases hf : 1 ≤ ((P.p + 1) / 2).factorization q₀
  · exact hf_ge1 hf
  -- Remaining case: `e₀ = 2`, `11 ≤ q₀`, and `q₀ ∤ (P.p + 1) / 2`.
  by_contra hnot
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  set g : ℕ := eulerGeneratorCofactor P q₀
  set K' : ℕ := nonGeneratorExcess P q₀
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = σ 1 (q₀ ^ 4) := by
    have := hcof.2.1; rwa [he2] at this
  have hg_odd : Odd g := hcof.2.2.1
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := (hng.2.2.2.1 hnot).2
  -- Partition `P.m` into `q₀ ^ 2 * M₁ * M₂`.
  set S₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1)
  set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
  set M₁ := ∏ r ∈ S₁, r ^ (P.m.factorization r)
  set M₂ := ∏ r ∈ S₂, r ^ (P.m.factorization r)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro r _ h1 h2; omega
  have hunion : S₁ ∪ S₂ = P.m.primeFactors.erase q₀ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hr
      have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr
      have hge1 : 1 ≤ P.m.factorization r :=
        ((Nat.prime_of_mem_primeFactors hr_m).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors hr_m)
      by_cases h1 : P.m.factorization r = 1
      · exact Or.inl ⟨hr, h1⟩
      · exact Or.inr ⟨hr, by omega⟩
  have hm_split : P.m = q₀ ^ 2 * (M₁ * M₂) := by
    have hprod_m : ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r) = P.m := by
      have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      rwa [Finsupp.prod, Nat.support_factorization] at h
    rw [← hprod_m, ← Finset.mul_prod_erase _ _ hq₀, he2, ← hunion, Finset.prod_union hdisj]
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
  have hcop_q_M₁ : Nat.Coprime (q₀ ^ 4) (M₁ ^ 2) := by
    refine Nat.Coprime.pow 4 2 (Nat.Coprime.prod_right fun r hr ↦ ?_)
    have hr_er := (Finset.mem_filter.mp hr).1
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_er)
    exact ((Nat.coprime_primes hq₀_pr hr_pr).mpr (Finset.ne_of_mem_erase hr_er).symm).pow_right _
  have hcop_q_M₂ : Nat.Coprime (q₀ ^ 4) (M₂ ^ 2) := by
    refine Nat.Coprime.pow 4 2 (Nat.Coprime.prod_right fun r hr ↦ ?_)
    have hr_er := (Finset.mem_filter.mp hr).1
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_er)
    exact ((Nat.coprime_primes hq₀_pr hr_pr).mpr (Finset.ne_of_mem_erase hr_er).symm).pow_right _
  have hcop_M₁_M₂ : Nat.Coprime (M₁ ^ 2) (M₂ ^ 2) := by
    refine Nat.Coprime.pow 2 2 (Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun s hs ↦ ?_)
    have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
    have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
    have hne : r ≠ s := fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ hs)
    exact ((Nat.coprime_primes hr_pr hs_pr).mpr hne).pow _ _
  -- `q₀ ^ 4 ∣ σ 1 (M₂ ^ 2)` because `q₀ ∤ (P.p + 1) / 2`, `q₀ ∤ σ 1 (q₀ ^ 4)`, and `q₀ ∤ σ 1 (M₁ ^ 2)`.
  have hq₀_ndvd_h : ¬ (q₀ ∣ (P.p + 1) / 2) := by
    intro hd
    have hpos : 0 < (P.p + 1) / 2 := by
      rw [alpha_one_half_p_add_one_eq_w7 P hα1]; exact mul_pos P.hs_pos (pow_pos P.hv_pos 2)
    have h1 := (hq₀_pr.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have hq4_dvd_σm2 : q₀ ^ 4 ∣ σ 1 (P.m ^ 2) := by
    have hσ_eq : (P.p + 1) / 2 * σ 1 (P.m ^ 2) = P.p * P.m ^ 2 := by
      have hσ_n : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      have hn1 := alpha_one_hn_eq_w7 P hα1
      have hσp : σ 1 P.p = 2 * ((P.p + 1) / 2) := by
        have hsp := P.hsigma_p
        rw [hα1, pow_one] at hsp
        rw [hsp, alpha_one_half_p_add_one_eq_w7 P hα1]; ring
      have hmul : σ 1 P.p * σ 1 (P.m ^ 2) = 2 * (P.p * P.m ^ 2) := by
        rw [← isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2), ← hn1, hσ_n]
      rw [hσp] at hmul; linarith
    have hq4_dvd_rhs : q₀ ^ 4 ∣ (P.p + 1) / 2 * σ 1 (P.m ^ 2) := by
      rw [hσ_eq, hm_split]
      refine dvd_mul_of_dvd_right ?_ P.p
      rw [mul_pow, ← pow_mul]
      exact dvd_mul_right _ _
    exact (hq₀_pr.coprime_iff_not_dvd.mpr hq₀_ndvd_h).pow_left 4 |>.dvd_of_dvd_mul_left hq4_dvd_rhs
  have hσm2_split : σ 1 (P.m ^ 2) = (σ 1 (q₀ ^ 4) * σ 1 (M₁ ^ 2)) * σ 1 (M₂ ^ 2) := by
    have hm2 : P.m ^ 2 = (q₀ ^ 4 * M₁ ^ 2) * M₂ ^ 2 := by rw [hm_split]; ring
    rw [hm2, isMultiplicative_sigma.map_mul_of_coprime (hcop_q_M₂.mul_left hcop_M₁_M₂),
      isMultiplicative_sigma.map_mul_of_coprime hcop_q_M₁]
  have hσM₁_eq : σ 1 (M₁ ^ 2) = ∏ r ∈ S₁, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hpow : M₁ ^ 2 = ∏ r ∈ S₁, r ^ (2 * P.m.factorization r) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow]
    exact sigma_one_prod_prime_pows_w7 fun r hr ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have hσM₂_eq : σ 1 (M₂ ^ 2) = ∏ r ∈ S₂, σ 1 (r ^ (2 * P.m.factorization r)) := by
    have hpow : M₂ ^ 2 = ∏ r ∈ S₂, r ^ (2 * P.m.factorization r) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
    rw [hpow]
    exact sigma_one_prod_prime_pows_w7 fun r hr ↦
      Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  have hcop_q_σM₁ : Nat.Coprime q₀ (σ 1 (M₁ ^ 2)) := by
    rw [hσM₁_eq]
    refine Nat.Coprime.prod_right fun r hr ↦ hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have hr_er := (Finset.mem_filter.mp hr).1
    have hr1 := (Finset.mem_filter.mp hr).2
    have h2 := hpre r (Finset.mem_of_mem_erase hr_er) (Finset.ne_of_mem_erase hr_er) hd
    omega
  have hcop_q4_left : Nat.Coprime (q₀ ^ 4) (σ 1 (q₀ ^ 4) * σ 1 (M₁ ^ 2)) :=
    ((coprime_prime_sigma_one_prime_pow hq₀_pr 4).mul_right hcop_q_σM₁).pow_left 4
  have hq4_dvd_σM₂ : q₀ ^ 4 ∣ σ 1 (M₂ ^ 2) := by
    rw [hσm2_split] at hq4_dvd_σm2
    exact hcop_q4_left.dvd_of_dvd_mul_left hq4_dvd_σm2
  -- Bound `σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2`.
  have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 := by
    have hn_eq : n = M₂ ^ 2 * (P.p * (q₀ ^ 4 * M₁ ^ 2)) := by
      conv_lhs => rw [alpha_one_hn_eq_w7 P hα1]
      rw [hm_split]; ring
    have hd_dvd : M₂ ^ 2 ∣ n := ⟨P.p * (q₀ ^ 4 * M₁ ^ 2), hn_eq⟩
    have hdiv_eq : n / M₂ ^ 2 = P.p * (q₀ ^ 4 * M₁ ^ 2) := by
      conv_lhs => rw [hn_eq]
      exact Nat.mul_div_cancel_left _ (pow_pos hM₂_pos 2)
    have hcop_p_M₂ : Nat.Coprime P.p (M₂ ^ 2) := by
      have hM₂_dvd_m : M₂ ∣ P.m := by rw [hm_split]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
      exact (P.hcop.coprime_dvd_right hM₂_dvd_m).pow_right 2
    have hcop_nd : Nat.Coprime (M₂ ^ 2) (n / M₂ ^ 2) := by
      rw [hdiv_eq]
      exact hcop_p_M₂.symm.mul_right (hcop_q_M₂.symm.mul_right hcop_M₁_M₂.symm)
    have hproper : M₂ ^ 2 < n := by
      conv_rhs => rw [hn_eq]
      have hgt1 : 1 < P.p * (q₀ ^ 4 * M₁ ^ 2) := by
        have hp2 := P.hp_prime.two_le
        have h1 : 1 ≤ q₀ ^ 4 * M₁ ^ 2 := mul_pos (pow_pos hq₀_pr.pos 4) (pow_pos hM₁_pos 2)
        exact lt_of_lt_of_le (by omega : 1 < P.p) (Nat.le_mul_of_pos_right P.p h1)
      exact lt_mul_of_one_lt_right (pow_pos hM₂_pos 2) hgt1
    exact sigma_one_coprime_proper_div_lt_two_mul_w7 hperf (pow_pos hM₂_pos 2) hd_dvd hcop_nd hproper
  have hM₂_le : M₂ ≤ K' ^ 2 := M2_le_K'_sq_w7 P hq₀
  have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx)
      ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
  have hq4_lt : q₀ ^ 4 < 2 * K' ^ 4 := by
    calc
      q₀ ^ 4 ≤ σ 1 (M₂ ^ 2) := Nat.le_of_dvd hσM₂_pos hq4_dvd_σM₂
      _ < 2 * M₂ ^ 2 := hσM₂_lt
      _ ≤ 2 * (K' ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂_le 2)
      _ = 2 * K' ^ 4 := by ring
  -- Deduce `(q₀ - 1) ^ 2 * g ^ 2 < 2 * q₀ ^ 2`, forcing `g = 1`.
  have hqg_lt : (q₀ - 1) ^ 2 * g ^ 2 < 2 * q₀ ^ 2 := by
    have hmul1 : (q₀ - 1) ^ 2 * g ^ 2 * q₀ ^ 4 < 2 * q₀ ^ 2 * q₀ ^ 4 := by
      calc
        (q₀ - 1) ^ 2 * g ^ 2 * q₀ ^ 4
          < (q₀ - 1) ^ 2 * g ^ 2 * (2 * K' ^ 4) :=
            Nat.mul_lt_mul_of_pos_left hq4_lt (mul_pos (pow_pos (by omega) 2) (pow_pos hg_pos 2))
        _ = 2 * ((q₀ - 1) * g * K' ^ 2) ^ 2 := by ring
        _ < 2 * (q₀ ^ 3) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpinch (by decide)) (by decide)
        _ = 2 * q₀ ^ 2 * q₀ ^ 4 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul1
  have hnine : 2 * q₀ ^ 2 < 9 * (q₀ - 1) ^ 2 := two_mul_sq_lt_nine_mul_pred_sq_w7 (by omega)
  have hg_lt3 : g < 3 := by
    by_contra hge3
    have h9le : 9 ≤ g ^ 2 := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ g ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hle : 9 * (q₀ - 1) ^ 2 ≤ (q₀ - 1) ^ 2 * g ^ 2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ h9le
    exact absurd (lt_of_lt_of_le hnine hle) (not_lt_of_ge (le_of_lt hqg_lt))
  have hg1 : g = 1 := by
    rcases hg_odd with ⟨k, hk⟩
    omega
  -- Deduce every `r ∈ S₂` has `P.m.factorization r = 2`.
  have hS₂_all2 : ∀ r ∈ S₂, P.m.factorization r = 2 := by
    intro r hr
    have hr2 : 2 ≤ P.m.factorization r := (Finset.mem_filter.mp hr).2
    by_contra hne2
    have hr3 : 3 ≤ P.m.factorization r := by omega
    have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hr_odd : Odd r := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) (Nat.dvd_of_mem_primeFactors hr_m)
    have hr_ge3 : 3 ≤ r := by have := hr_pr.two_le; rcases hr_odd with ⟨t, ht⟩; omega
    have h3M₂_le : 3 * M₂ ≤ K' ^ 2 := by
      have hK'_prod : K' ^ 2 = ∏ s ∈ S₂, s ^ (2 * (P.m.factorization s - 1)) := by
        change (nonGeneratorExcess P q₀) ^ 2 = _
        rw [nonGeneratorExcess_eq_prod_w7 P hq₀, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
      rw [hK'_prod, ← Finset.mul_prod_erase S₂ _ hr]
      have hM₂_split : M₂ = r ^ (P.m.factorization r) *
          ∏ s ∈ S₂.erase r, s ^ (P.m.factorization s) := (Finset.mul_prod_erase S₂ _ hr).symm
      rw [hM₂_split, ← mul_assoc]
      refine Nat.mul_le_mul ?_ (Finset.prod_le_prod fun s hs ↦ ?_)
      · calc
          3 * r ^ (P.m.factorization r)
            ≤ r * r ^ (P.m.factorization r) := Nat.mul_le_mul_right _ hr_ge3
          _ = r ^ (P.m.factorization r + 1) := (pow_succ' r _).symm
          _ ≤ r ^ (2 * (P.m.factorization r - 1)) := Nat.pow_le_pow_right hr_pr.pos (by omega)
      · have hs2 : 2 ≤ P.m.factorization s :=
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).2
        have hs_pos : 0 < s := (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_of_mem_erase hs)).1)).pos
        exact Nat.pow_le_pow_right hs_pos (by omega)
    have h9q4 : 9 * q₀ ^ 4 < 2 * K' ^ 4 := by
      calc
        9 * q₀ ^ 4 ≤ 9 * σ 1 (M₂ ^ 2) := Nat.mul_le_mul_left 9 (Nat.le_of_dvd hσM₂_pos hq4_dvd_σM₂)
        _ < 9 * (2 * M₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hσM₂_lt (by decide)
        _ = 2 * (3 * M₂) ^ 2 := by ring
        _ ≤ 2 * (K' ^ 2) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h3M₂_le 2)
        _ = 2 * K' ^ 4 := by ring
    have hpinch1 : (q₀ - 1) * K' ^ 2 < q₀ ^ 3 := by
      simpa only [hg1, mul_one] using hpinch
    have h9mul : 9 * (q₀ - 1) ^ 2 * q₀ ^ 4 < 2 * q₀ ^ 2 * q₀ ^ 4 := by
      calc
        9 * (q₀ - 1) ^ 2 * q₀ ^ 4
          = (q₀ - 1) ^ 2 * (9 * q₀ ^ 4) := by ring
        _ < (q₀ - 1) ^ 2 * (2 * K' ^ 4) := Nat.mul_lt_mul_of_pos_left h9q4 (pow_pos (by omega) 2)
        _ = 2 * ((q₀ - 1) * K' ^ 2) ^ 2 := by ring
        _ < 2 * (q₀ ^ 3) ^ 2 :=
            Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpinch1 (by decide)) (by decide)
        _ = 2 * q₀ ^ 2 * q₀ ^ 4 := by ring
    have h9lt : 9 * (q₀ - 1) ^ 2 < 2 * q₀ ^ 2 := Nat.lt_of_mul_lt_mul_right h9mul
    exact absurd h9lt (not_lt_of_ge (le_of_lt hnine))
  -- Pick `r ∈ S₂` with `q₀ ∣ σ 1 (r ^ 4)`, forcing `q₀ % 5 = 1`, hence `5 ∣ σ 1 (q₀ ^ 4) = P.p`!
  have hq₀_dvd_prod : q₀ ∣ ∏ r ∈ S₂, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [← hσM₂_eq]
    exact dvd_trans (dvd_pow_self q₀ (by decide)) hq4_dvd_σM₂
  obtain ⟨r, hr, hq₀_dvd_σr⟩ := prime_dvd_finset_prod_w7 hq₀_pr hq₀_dvd_prod
  have hr_pr : r.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
  rw [hS₂_all2 r hr, sigma_one_prime_pow_w7 hr_pr] at hq₀_dvd_σr
  have hq₀_mod5 : q₀ % 5 = 1 := by
    rcases prime_dvd_geom_sum_prime_w7 (by decide : Nat.Prime 5) hq₀_pr hq₀_dvd_σr with
      ⟨_, hq5⟩ | hmod
    · omega
    · exact hmod
  -- Since `g = 1`, `P.p = σ 1 (q₀ ^ 4)`, which is divisible by `5` and `> 5`, contradiction!
  have hp_eq : P.p = ∑ i ∈ Finset.range 5, q₀ ^ i := by
    rw [hg1, mul_one, sigma_one_prime_pow_w7 hq₀_pr] at hpg
    exact hpg
  have h5_dvd_p : 5 ∣ P.p := by
    rw [hp_eq]
    have h5mod : (∑ i ∈ Finset.range 5, q₀ ^ i) % 5 = 0 := by
      have h1 : (q₀ : ZMod 5) = 1 := by
        have : (q₀ : ZMod 5) = ((q₀ % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod q₀ 5).symm
        rw [this, hq₀_mod5]; norm_num
      have hsum : ((∑ i ∈ Finset.range 5, q₀ ^ i : ℕ) : ZMod 5) = 0 := by
        push_cast
        simp only [h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        decide
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 5).mp hsum)
    exact Nat.dvd_of_mod_eq_zero h5mod
  have hp5 : P.p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) P.hp_prime).mp h5_dvd_p).symm
  have hp_big : 5 < P.p := by
    rw [hp_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    have : 5 < 1 + q₀ := by omega
    omega
  omega

/-! ### Block 2 — Tier C `a = 1` Elimination on `e₀ = 1`, `m ≥ 4` Reciprocity Anatomy, & Ochem–Rao `p > 10^102` (`B-2`) -/

private theorem two_q_sub_one_sq_gt_geom_w7 {q : ℕ} (hq : 3 ≤ q) :
    q ^ 2 + q + 1 < (2 * q - 1) ^ 2 := by
  have h1 : 2 * q - 1 + 1 = 2 * q := Nat.sub_add_cancel (by omega)
  zify [show 1 ≤ 2 * q by omega]
  nlinarith

private theorem three_mul_sq_lt_pred_mul_four_pred_w7 {q : ℕ} (hq : 5 ≤ q) :
    3 * q ^ 2 < (q - 1) * (4 * q - 1) := by
  zify [show 1 ≤ q by omega, show 1 ≤ 4 * q by omega]
  nlinarith

private theorem mod_eq_one_of_all_prime_dvd_mod_eq_one_w7 {r₀ : ℕ} (hr₀ : 1 < r₀) :
    ∀ g : ℕ, 0 < g → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ % r₀ = 1) → g % r₀ = 1 := by
  intro g
  induction g using Nat.strongRecOn with
  | ind g ih =>
    intro hg_pos hall
    by_cases hg1 : g = 1
    · rw [hg1, Nat.mod_eq_of_lt hr₀]
    · set ℓ := g.minFac
      have hℓ_pr : ℓ.Prime := Nat.minFac_prime hg1
      have hℓ_dvd : ℓ ∣ g := Nat.minFac_dvd g
      have hℓ_mod : ℓ % r₀ = 1 := hall ℓ hℓ_pr hℓ_dvd
      have hdiv_pos : 0 < g / ℓ := Nat.div_pos (Nat.le_of_dvd hg_pos hℓ_dvd) hℓ_pr.pos
      have hdiv_lt : g / ℓ < g := Nat.div_lt_self hg_pos hℓ_pr.one_lt
      have hdiv_mod : (g / ℓ) % r₀ = 1 :=
        ih (g / ℓ) hdiv_lt hdiv_pos fun p hp hpd ↦
          hall p hp (dvd_trans hpd (Nat.div_dvd_of_dvd hℓ_dvd))
      have hmul : ℓ * (g / ℓ) = g := Nat.mul_div_cancel' hℓ_dvd
      rw [← hmul, Nat.mul_mod, hℓ_mod, hdiv_mod, one_mul, Nat.mod_eq_of_lt hr₀]

private theorem geom_sum_reciprocity_dvd_w7 {m q₀ g e₀ : ℕ}
    (hmq : m * q₀ = g + 1)
    (hdvd : g ∣ ∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i) :
    g ∣ ∑ i ∈ Finset.range (2 * e₀ + 1), m ^ i := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hmq_z : (m : ZMod g) * (q₀ : ZMod g) = 1 := by
    have h1 : ((m * q₀ : ℕ) : ZMod g) = ((g + 1 : ℕ) : ZMod g) := congrArg Nat.cast hmq
    push_cast at h1
    simpa only [ZMod.natCast_self, zero_add] using h1
  have hsum_q : ∑ i ∈ Finset.range (2 * e₀ + 1), (q₀ : ZMod g) ^ i = 0 := by
    have h0 := (ZMod.natCast_eq_zero_iff _ g).mpr hdvd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h0
  push_cast
  rw [← Finset.sum_range_reflect (fun i ↦ (m : ZMod g) ^ i) (2 * e₀ + 1)]
  have hcongr :
      ∑ i ∈ Finset.range (2 * e₀ + 1), (m : ZMod g) ^ (2 * e₀ + 1 - 1 - i) =
      ∑ i ∈ Finset.range (2 * e₀ + 1), (m : ZMod g) ^ (2 * e₀) * (q₀ : ZMod g) ^ i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ 2 * e₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : 2 * e₀ + 1 - 1 - i = 2 * e₀ - i := by omega
    rw [hsub]
    calc
      (m : ZMod g) ^ (2 * e₀ - i)
        = (m : ZMod g) ^ (2 * e₀ - i) * ((m : ZMod g) * (q₀ : ZMod g)) ^ i := by
            rw [hmq_z, one_pow, mul_one]
      _ = (m : ZMod g) ^ (2 * e₀ - i) * (m : ZMod g) ^ i * (q₀ : ZMod g) ^ i := by
            rw [mul_pow, mul_assoc]
      _ = (m : ZMod g) ^ (2 * e₀ - i + i) * (q₀ : ZMod g) ^ i := by rw [← pow_add]
      _ = (m : ZMod g) ^ (2 * e₀) * (q₀ : ZMod g) ^ i := by rw [Nat.sub_add_cancel hi_le]
  rw [hcongr, ← Finset.mul_sum, hsum_q, mul_zero]

private theorem list_three_pow_length_le_prod_w7 :
    ∀ L : List ℕ, (∀ p ∈ L, 3 ≤ p) → 3 ^ L.length ≤ L.prod
  | [], _ => by simp only [List.length_nil, pow_zero, List.prod_nil, le_refl]
  | a :: t, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (list_three_pow_length_le_prod_w7 t fun p hp ↦ h p (List.mem_cons_of_mem a hp))

private theorem three_pow_bigOmega_le_of_odd_w7 {k : ℕ} (hk : Odd k) :
    3 ^ bigOmega k ≤ k := by
  have hk0 : k ≠ 0 := by rcases hk with ⟨t, rfl⟩; omega
  unfold bigOmega
  have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList hk0
  conv_rhs => rw [← hprod]
  refine list_three_pow_length_le_prod_w7 k.primeFactorsList fun p hp ↦ ?_
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hp_dvd : p ∣ k := Nat.dvd_of_mem_primeFactorsList hp
  have hp_odd : Odd p := odd_of_dvd_odd_w7 hk hp_dvd
  have := hp_pr.two_le
  rcases hp_odd with ⟨t, ht⟩
  omega

private theorem bigOmega_mul_w7 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_w7 {p : ℕ} (hp : p.Prime) : bigOmega p = 1 := by
  unfold bigOmega
  rw [Nat.primeFactorsList_prime hp, List.length_singleton]

private theorem bigOmega_prime_pow_w7 {p : ℕ} (hp : p.Prime) (e : ℕ) :
    bigOmega (p ^ e) = e := by
  induction e with
  | zero => unfold bigOmega; simp only [pow_zero, Nat.primeFactorsList_one, List.length_nil]
  | succ k ih =>
    rw [pow_succ, bigOmega_mul_w7 (pow_ne_zero k hp.ne_zero) hp.ne_zero, ih, bigOmega_prime_w7 hp]

private theorem bigOmega_prod_primes_w7 {S : Finset ℕ} (hpr : ∀ p ∈ S, p.Prime) :
    bigOmega (∏ p ∈ S, p) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    unfold bigOmega
    simp only [Finset.prod_empty, Nat.primeFactorsList_one, List.length_nil, Finset.card_empty]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp ↦ hpr p (Finset.mem_insert_of_mem hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      (Finset.prod_pos fun p hp ↦ (hs_pr p hp).pos).ne'
    rw [Finset.prod_insert ha, bigOmega_mul_w7 ha_pr.ne_zero hprod_ne,
      bigOmega_prime_w7 ha_pr, ih hs_pr, Finset.card_insert_of_notMem ha, add_comm]

private theorem bigOmega_radical_eq_omega_w7 {m : ℕ} :
    bigOmega (radical m) = omega m := by
  unfold radical omega
  exact bigOmega_prod_primes_w7 fun p hp ↦ Nat.prime_of_mem_primeFactors hp

private theorem alpha_one_bigOmega_K_of_bigOmega_w7 {n : ℕ} (P : OddPerfectParams n)
    (hα1 : P.α = 1) :
    bigOmega n = 1 + 2 * omega P.m + 2 * bigOmega (P.m / radical P.m) ∧
    omega n = 1 + omega P.m := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hbig_m : bigOmega P.m = bigOmega (P.m / radical P.m) + omega P.m := by
    conv_lhs => rw [← hKm]
    rw [bigOmega_mul_w7 hK_pos.ne' hrad_pos.ne', bigOmega_radical_eq_omega_w7]
  have hbig_n : bigOmega n = 1 + 2 * bigOmega P.m := by
    conv_lhs => rw [alpha_one_hn_eq_w7 P hα1]
    rw [bigOmega_mul_w7 P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      bigOmega_prime_w7 P.hp_prime, sq, bigOmega_mul_w7 hm_pos.ne' hm_pos.ne']
    omega
  have hω_n : omega n = 1 + omega P.m := by
    have h := (omega_and_radical_eq_of_params n P).2.2.1
    omega
  exact ⟨by omega, hω_n⟩

private theorem phi5_add_one_le_two_pow4_w7 {m : ℕ} (hm : 4 ≤ m) :
    m ^ 4 + m ^ 3 + m ^ 2 + m + 2 ≤ 2 * m ^ 4 := by
  have h1 : m ^ 3 + m ^ 2 + m + 2 ≤ m ^ 4 := by
    have hm2 : 4 * m ≤ m ^ 2 := by nlinarith
    have hm3 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
    have hm4 : 4 * m ^ 3 ≤ m ^ 4 := by nlinarith
    nlinarith
  omega

private theorem e0_two_a1_q0_cube_lb_w7 {q₀ m K' : ℕ} (hq9 : 9 ≤ q₀) (hm4 : 4 ≤ m)
    (hpinch : (q₀ - 1) * (m * q₀ - 1) * K' ^ 2 < q₀ ^ 3)
    (hrec : m * q₀ - 1 ≤ m ^ 4 + m ^ 3 + m ^ 2 + m + 1) :
    K' ^ 3 < 3 * q₀ := by
  have hq_pos : 0 < q₀ := by omega
  have hm_pos : 0 < m := by omega
  have hmq_ge : 9 ≤ m * q₀ := by nlinarith
  have h8q : 8 * q₀ ≤ 9 * (q₀ - 1) := by omega
  have h8mq : 8 * (m * q₀) ≤ 9 * (m * q₀ - 1) := by omega
  have h64_step : 64 * m * K' ^ 2 * q₀ ^ 2 < 81 * q₀ * q₀ ^ 2 := by
    calc
      64 * m * K' ^ 2 * q₀ ^ 2
        = (8 * q₀) * (8 * (m * q₀)) * K' ^ 2 := by ring
      _ ≤ (9 * (q₀ - 1)) * (9 * (m * q₀ - 1)) * K' ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h8q h8mq)
      _ = 81 * ((q₀ - 1) * (m * q₀ - 1) * K' ^ 2) := by ring
      _ < 81 * q₀ ^ 3 := Nat.mul_lt_mul_of_pos_left hpinch (by decide)
      _ = 81 * q₀ * q₀ ^ 2 := by ring
  have h64 : 64 * m * K' ^ 2 < 81 * q₀ := Nat.lt_of_mul_lt_mul_right h64_step
  have hq_le_2m3 : q₀ ≤ 2 * m ^ 3 := by
    have hmq_le : m * q₀ ≤ m * (2 * m ^ 3) := by
      have h2 := phi5_add_one_le_two_pow4_w7 hm4
      calc
        m * q₀ = (m * q₀ - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
        _ ≤ m ^ 4 + m ^ 3 + m ^ 2 + m + 2 := by omega
        _ ≤ 2 * m ^ 4 := h2
        _ = m * (2 * m ^ 3) := by ring
    exact Nat.le_of_mul_le_mul_left hmq_le hm_pos
  have hcube : (64 * m * K' ^ 2) ^ 3 < (81 * q₀) ^ 3 :=
    Nat.pow_lt_pow_left h64 (by decide)
  have hstep2 : 64 ^ 3 * K' ^ 6 * q₀ < 2 * 81 ^ 3 * q₀ ^ 2 * q₀ := by
    calc
      64 ^ 3 * K' ^ 6 * q₀
        ≤ 64 ^ 3 * K' ^ 6 * (2 * m ^ 3) := Nat.mul_le_mul_left _ hq_le_2m3
      _ = 2 * (64 * m * K' ^ 2) ^ 3 := by ring
      _ < 2 * (81 * q₀) ^ 3 := Nat.mul_lt_mul_of_pos_left hcube (by decide)
      _ = 2 * 81 ^ 3 * q₀ ^ 2 * q₀ := by ring
  have hstep3 : 64 ^ 3 * K' ^ 6 < 2 * 81 ^ 3 * q₀ ^ 2 := Nat.lt_of_mul_lt_mul_right hstep2
  have hconst : 2 * 81 ^ 3 < 9 * 64 ^ 3 := by decide
  have hstep4 : 64 ^ 3 * (K' ^ 3) ^ 2 < 64 ^ 3 * (3 * q₀) ^ 2 := by
    calc
      64 ^ 3 * (K' ^ 3) ^ 2 = 64 ^ 3 * K' ^ 6 := by ring
      _ < 2 * 81 ^ 3 * q₀ ^ 2 := hstep3
      _ < 9 * 64 ^ 3 * q₀ ^ 2 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos hq_pos 2)
      _ = 64 ^ 3 * (3 * q₀) ^ 2 := by ring
  have hsq : (K' ^ 3) ^ 2 < (3 * q₀) ^ 2 := Nat.lt_of_mul_lt_mul_left hstep4
  by_contra hge
  have hle : (3 * q₀) ^ 2 ≤ (K' ^ 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- **[Block 2 — Theorem 2.1 (`B-2`, 100% Unconditional)]**:
For any odd perfect number with `P.α = 1` and Euler generator `q₀ ∈ P.m.primeFactors` having
exponent `P.m.factorization q₀ = 1` (`P.p ∣ σ 1 (q₀ ^ 2)`), `q₀` NEVER divides `P.s * P.v ^ 2`! -/
theorem tier_C_e0_one_not_q0_dvd_h_unconditional
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ 2)) :
    ¬ (q₀ ∣ P.s * P.v ^ 2) := by
  intro hq₀_dvd_h
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    simpa only [he1, mul_one] using hp_dvd
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd'
  set g := eulerGeneratorCofactor P q₀
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = q₀ ^ 2 + q₀ + 1 := by
    have h1 := hcof.2.1
    rw [he1, mul_one, sigma_one_prime_pow_w7 hq₀_pr] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h1
    linarith
  have hq₀_sv : q₀ ∣ P.s ∨ q₀ ∣ P.v := by
    rcases hq₀_pr.dvd_mul.mp hq₀_dvd_h with hs | hv2
    · exact Or.inl hs
    · exact Or.inr (hq₀_pr.dvd_of_dvd_pow hv2)
  have h2q_dvd_g : 2 * q₀ ∣ g + 1 := hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq₀_sv
  have hg_ge : 2 * q₀ - 1 ≤ g := by
    have hle := Nat.le_of_dvd (Nat.succ_pos g) h2q_dvd_g
    omega
  have h2q_dvd_p : 2 * q₀ ∣ P.p + 1 := by
    have h1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
      have hsp := P.hsigma_p
      rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
        Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at hsp
      linarith
    rw [h1]
    exact mul_dvd_mul_left 2 hq₀_dvd_h
  have hp_ge : 2 * q₀ - 1 ≤ P.p := by
    have hle := Nat.le_of_dvd (Nat.succ_pos P.p) h2q_dvd_p
    omega
  have hsq_le : (2 * q₀ - 1) ^ 2 ≤ q₀ ^ 2 + q₀ + 1 := by
    calc
      (2 * q₀ - 1) ^ 2 = (2 * q₀ - 1) * (2 * q₀ - 1) := sq _
      _ ≤ P.p * g := Nat.mul_le_mul hp_ge hg_ge
      _ = q₀ ^ 2 + q₀ + 1 := hpg
  have hsq_gt := two_q_sub_one_sq_gt_geom_w7 hq₀_ge3
  omega

/-- **[Block 2 — Theorem 2.2 (`B-2`, 100% Unconditional, Oracle-2 Repaired)]**:
Complete unconditional anatomy of every Exact Tier C failure (`n ≤ (radical n) ^ 2`) with
`P.α = 1` and `a = 1` (`q₀ ∣ P.s * P.v ^ 2`):
- `q₀ % 3 = 1`, `2 ≤ e₀`, `e₀ ≠ 4`, `(2 * e₀ + 1).Prime`;
- `g = m * q₀ - 1` with `Even m`, `4 ≤ m`, cyclotomic reciprocity `g ∣ ∑ i < r₀, m ^ i`,
  and coprime *abc* identity `q₀ ^ (2 * e₀) + (m * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * h'`;
- uniform excess bound `3 * K' ^ 2 < q₀` across ALL `q₀` (including `q₀ = 7`!). -/
theorem tier_C_a_eq_one_full_anatomy_unconditional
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
    (∃ m : ℕ, Even m ∧ 4 ≤ m ∧ g = m * q₀ - 1 ∧
      g ∣ ∑ i ∈ Finset.range r₀, m ^ i ∧
      (∃ h' : ℕ, 0 < h' ∧ P.s * P.v ^ 2 = q₀ * h' ∧ ¬ q₀ ∣ h' ∧
        q₀ ^ (2 * e₀) + (m * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * h' ∧
        Nat.Coprime (q₀ ^ (2 * e₀)) (m * (q₀ - 1) - 1))) ∧
    3 * K' ^ 2 < q₀ := by
  intro e₀ r₀ g K'
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  -- Step 1: `2 ≤ e₀` (by Theorem 2.1).
  have he₀_ge2 : 2 ≤ e₀ := by
    by_contra hlt
    have he1 : P.m.factorization q₀ = 1 := by omega
    have hp2 : P.p ∣ σ 1 (q₀ ^ 2) := by simpa only [he1, mul_one] using hp_dvd
    exact tier_C_e0_one_not_q0_dvd_h_unconditional hodd hperf P hα1 hq₀ he1 hp2 ha1
  -- Step 2: `q₀ ≠ 3` (else `IsOneRestrained n`, forcing `¬ (3 ∣ P.s * P.v ^ 2)`).
  have hq₀_ne3 : q₀ ≠ 3 := by
    intro hq3
    have hall1 : ∀ r ∈ P.m.primeFactors, r ≠ 3 → P.m.factorization r = 1 := by
      intro r hr hr3
      have hge1 : 1 ≤ P.m.factorization r :=
        ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hm_pos.ne').mp
          (Nat.dvd_of_mem_primeFactors hr)
      by_contra hne1
      exact hnot_lt (hng.2.2.2.2.2 hq3 ⟨r, hr, hr3, by omega⟩)
    have h1r : IsOneRestrained n := all_other_exp_one_imp_isOneRestrained_w7 P hα1 hall1
    obtain ⟨_, _, h3ns, h3nv, _, _, _, _⟩ :=
      one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
    rw [hq3] at ha1
    rcases Nat.prime_three.dvd_mul.mp ha1 with hs | hv2
    · exact h3ns hs
    · exact h3nv (Nat.prime_three.dvd_of_dvd_pow hv2)
  -- Step 3: `q₀ % 3 = 1` (by Theorem 1.1, `q₀ % 3 = 2` is killed unconditionally for `e₀ ≥ 2`).
  have hq₀_mod3 : q₀ % 3 = 1 := by
    have hmod0 : q₀ % 3 ≠ 0 := fun h0 ↦
      hq₀_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    have hmod2 : q₀ % 3 ≠ 2 := fun h2 ↦
      hnot_lt (tier_C_q0_mod3_eq2_e0_ge_two_unconditional hodd hperf P hα1 hq₀ hp_dvd h2 he₀_ge2)
    omega
  have hq₀_ge7 : 7 ≤ q₀ := by
    have := hq₀_pr.two_le
    rcases hq₀_odd with ⟨t, ht⟩
    omega
  -- Step 4: `e₀ ≠ 4`.
  have he₀_ne4 : e₀ ≠ 4 := by
    intro he4
    by_cases hex : ∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r
    · have hp_dvd8 : P.p ∣ σ 1 (q₀ ^ 8) := by
        have h := hp_dvd
        change P.p ∣ σ 1 (q₀ ^ (2 * e₀)) at h
        rwa [he4] at h
      have h4 := odd_perfect_radical_sq_of_euler_gen_exp_four n hodd hperf P.p P.m q₀
        P.hp_prime P.hcop (alpha_one_hn_eq_w7 P hα1) hq₀ he4 hp_dvd8
      exact hnot_lt (h4.2.1 hex)
    · have hall1 : ∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1 := by
        intro r hr hrq
        have hge1 : 1 ≤ P.m.factorization r :=
          ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr)
        by_contra hne1
        exact hex ⟨r, hr, hrq, by omega⟩
      have h1r : IsOneRestrained n := all_other_exp_one_imp_isOneRestrained_w7 P hα1 hall1
      obtain ⟨he₃, _, _, _, _, _, _, _⟩ :=
        one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
      have h3_mem : 3 ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
          ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
      have h3_eq1 := hall1 3 h3_mem (Ne.symm hq₀_ne3)
      omega
  -- Step 5: `r₀.Prime`.
  have hr₀_pr : r₀.Prime := by
    by_contra hcomp
    have h15 : 15 ≤ r₀ := by
      have hne5 : r₀ ≠ 5 := fun h ↦ hcomp (h ▸ (by decide : Nat.Prime 5))
      have hne7 : r₀ ≠ 7 := fun h ↦ hcomp (h ▸ (by decide : Nat.Prime 7))
      have hne11 : r₀ ≠ 11 := fun h ↦ hcomp (h ▸ (by decide : Nat.Prime 11))
      have hne13 : r₀ ≠ 13 := fun h ↦ hcomp (h ▸ (by decide : Nat.Prime 13))
      omega
    exact hnot_lt (odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp n hodd hperf
      P.p P.m q₀ P.hp_prime P.hcop (alpha_one_hn_eq_w7 P hα1) hq₀ hp_dvd hcomp h15)
  -- Step 6: `g = m * q₀ - 1` with `Even m` and `4 ≤ m`, reciprocity, and coprime *abc*.
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = σ 1 (q₀ ^ (2 * e₀)) := hcof.2.1
  have hcop_gq : Nat.Coprime g q₀ := hcof.2.2.2.1
  have hq₀_sv : q₀ ∣ P.s ∨ q₀ ∣ P.v := by
    rcases hq₀_pr.dvd_mul.mp ha1 with hs | hv2
    · exact Or.inl hs
    · exact Or.inr (hq₀_pr.dvd_of_dvd_pow hv2)
  have h2q_dvd_g : 2 * q₀ ∣ g + 1 := hcof.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq₀_sv
  obtain ⟨k, hk⟩ := h2q_dvd_g
  set m : ℕ := 2 * k
  have hm_even : Even m := ⟨k, by omega⟩
  have hmq_eq : m * q₀ = g + 1 := by
    have h1 : m * q₀ = 2 * q₀ * k := by dsimp only [m]; ring
    omega
  have hg_eq : g = m * q₀ - 1 := by omega
  have hm_ge2 : 2 ≤ m := by
    have hk_pos : 0 < k := by
      by_contra h0
      have : k = 0 := by omega
      rw [this, mul_zero] at hk; omega
    omega
  -- Eliminate `m = 2`!
  have hm_ne2 : m ≠ 2 := by
    intro hm2
    have hg_2q : g = 2 * q₀ - 1 := by rw [hg_eq, hm2]
    have hσ_eq : σ 1 (q₀ ^ (2 * e₀)) = ∑ i ∈ Finset.range r₀, q₀ ^ i :=
      sigma_one_prime_pow_w7 hq₀_pr (2 * e₀)
    have hdiv_g : g ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := by
      rw [← hσ_eq]; exact ⟨P.p, by rw [← hpg, mul_comm]⟩
    have hr₀_ge5 : 5 ≤ r₀ := by omega
    by_cases hr₀_dvd_g : r₀ ∣ g
    · have hr₀_dvd_sum : r₀ ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := dvd_trans hr₀_dvd_g hdiv_g
      have hq_mod : q₀ % r₀ = 1 := by
        rcases prime_dvd_geom_sum_prime_w7 hr₀_pr hr₀_pr hr₀_dvd_sum with ⟨h1, _⟩ | hbad
        · exact h1
        · rw [Nat.mod_self] at hbad; omega
      have hg_add : g + 1 = 2 * q₀ := by omega
      have h1 : (g + 1) % r₀ = 2 := by
        rw [hg_add, Nat.mul_mod, hq_mod, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega : 2 < r₀)]
      have hg0 : g % r₀ = 0 := Nat.mod_eq_zero_of_dvd hr₀_dvd_g
      have h2 : (g + 1) % r₀ = 1 := by
        rw [Nat.add_mod, hg0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr₀_pr.one_lt]
      omega
    · have hall_mod1 : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ g → ℓ % r₀ = 1 := by
        intro ℓ hℓ hℓg
        have hℓ_sum : ℓ ∣ ∑ i ∈ Finset.range r₀, q₀ ^ i := dvd_trans hℓg hdiv_g
        rcases prime_dvd_geom_sum_prime_w7 hr₀_pr hℓ hℓ_sum with ⟨_, rfl⟩ | hmod
        · exact absurd hℓg hr₀_dvd_g
        · exact hmod
      have hg_mod1 : g % r₀ = 1 :=
        mod_eq_one_of_all_prime_dvd_mod_eq_one_w7 hr₀_pr.one_lt g hg_pos hall_mod1
      have hr₀_dvd_2q2 : r₀ ∣ 2 * (q₀ - 1) := by
        have hsub : g - 1 = 2 * (q₀ - 1) := by omega
        rw [← hsub]
        have hdm := Nat.div_add_mod g r₀
        rw [hg_mod1] at hdm
        exact ⟨g / r₀, by omega⟩
      have hcop_r₀_2 : Nat.Coprime r₀ 2 := by
        have h2ne : r₀ ≠ 2 := by omega
        exact (Nat.coprime_primes hr₀_pr Nat.prime_two).mpr h2ne
      have hr₀_dvd_q1 : r₀ ∣ q₀ - 1 := hcop_r₀_2.dvd_of_dvd_mul_left hr₀_dvd_2q2
      have hq_mod : q₀ % r₀ = 1 := by
        obtain ⟨t, ht⟩ := hr₀_dvd_q1
        have hq_eq : q₀ = r₀ * t + 1 := by omega
        rw [hq_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₀_pr.one_lt]
      have hr₀_dvd_σ : r₀ ∣ σ 1 (q₀ ^ (2 * e₀)) := by
        rw [hσ_eq, ← ZMod.natCast_eq_zero_iff]
        have hq_z : (q₀ : ZMod r₀) = 1 := by
          rw [← ZMod.natCast_mod q₀ r₀, hq_mod]; simp only [Nat.cast_one]
        push_cast
        simp only [hq_z, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ZMod.natCast_self]
      rw [← hpg] at hr₀_dvd_σ
      have hr₀_dvd_p : r₀ ∣ P.p := (hr₀_pr.dvd_mul.mp hr₀_dvd_σ).resolve_right hr₀_dvd_g
      have hp_eq_r₀ : P.p = r₀ := ((Nat.prime_dvd_prime_iff_eq hr₀_pr P.hp_prime).mp hr₀_dvd_p).symm
      have hq_gt_r₀ : r₀ + 1 ≤ q₀ := by
        have : 0 < q₀ - 1 := by omega
        have := Nat.le_of_dvd this hr₀_dvd_q1
        omega
      have h2q_le_p1 : 2 * q₀ ≤ P.p + 1 := by
        have h1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := by
          have hsp := P.hsigma_p
          rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
            Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at hsp
          linarith
        have h2q_dvd : 2 * q₀ ∣ P.p + 1 := by rw [h1]; exact mul_dvd_mul_left 2 ha1
        exact Nat.le_of_dvd (Nat.succ_pos P.p) h2q_dvd
      omega
  have hm_ge4 : 4 ≤ m := by
    rcases hm_even with ⟨t, ht⟩
    omega
  -- Cyclotomic reciprocity `g ∣ ∑ i ∈ range r₀, m ^ i`.
  have hrec : g ∣ ∑ i ∈ Finset.range r₀, m ^ i := by
    have hdiv_q : g ∣ ∑ i ∈ Finset.range (2 * e₀ + 1), q₀ ^ i := by
      rw [← sigma_one_prime_pow_w7 hq₀_pr (2 * e₀)]
      exact ⟨P.p, by rw [← hpg, mul_comm]⟩
    exact geom_sum_reciprocity_dvd_w7 hmq_eq hdiv_q
  -- Extract `h'` with `¬ q₀ ∣ h'`, coprime *abc* identity, and `3 * K' ^ 2 < q₀`.
  have hnot_sq : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun hsq ↦
    hnot_lt (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd hsq)
  obtain ⟨h', hh'_eq⟩ := ha1
  have hh'_pos : 0 < h' := by
    have hsv_pos : 0 < P.s * P.v ^ 2 := mul_pos P.hs_pos (pow_pos P.hv_pos 2)
    by_contra h0
    have : h' = 0 := by omega
    rw [this, mul_zero] at hh'_eq; omega
  have hq₀_ndvd_h' : ¬ (q₀ ∣ h') := fun hd ↦ hnot_sq (by
    rw [hh'_eq, sq]; exact mul_dvd_mul_left q₀ hd)
  have habc_eq : q₀ ^ (2 * e₀) + (m * (q₀ - 1) - 1) = 2 * (q₀ - 1) * g * h' := by
    have hraw := hcof.2.2.2.2.2.2.2.2.2.1
    have hm_sub : 1 ≤ m * (q₀ - 1) := by
      have : 4 ≤ m := hm_ge4
      have : 6 ≤ q₀ - 1 := by omega
      nlinarith
    have hg_sub : 1 ≤ g * (q₀ - 1) := hcof.2.2.2.2.2.2.2.2.1.trans (Nat.sub_le _ _)
    have hmul_eq : q₀ * (q₀ ^ (2 * e₀) + (m * (q₀ - 1) - 1)) = q₀ * (2 * (q₀ - 1) * g * h') := by
      have hraw_z : (g * (q₀ - 1) - 1 : ℤ) + (q₀ : ℤ) ^ (2 * e₀ + 1) =
          2 * (g : ℤ) * ((q₀ : ℤ) - 1) * (P.s : ℤ) * (P.v : ℤ) ^ 2 := by
        have h1 : ((g * (q₀ - 1) - 1 + q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) =
            ((2 * g * (q₀ - 1) * P.s * P.v ^ 2 : ℕ) : ℤ) := congrArg Nat.cast hraw
        push_cast [Nat.cast_sub hg_sub, Nat.cast_sub (by omega : 1 ≤ q₀)] at h1
        exact h1
      have hsv_z : (P.s : ℤ) * (P.v : ℤ) ^ 2 = (q₀ : ℤ) * (h' : ℤ) := by exact_mod_cast hh'_eq
      have hmq_z : (m : ℤ) * (q₀ : ℤ) = (g : ℤ) + 1 := by exact_mod_cast hmq_eq
      zify [hm_sub, show 1 ≤ q₀ by omega]
      calc
        (q₀ : ℤ) * ((q₀ : ℤ) ^ (2 * e₀) + ((m : ℤ) * ((q₀ : ℤ) - 1) - 1))
          = (q₀ : ℤ) ^ (2 * e₀ + 1) + ((m : ℤ) * (q₀ : ℤ)) * ((q₀ : ℤ) - 1) - (q₀ : ℤ) := by
              rw [pow_succ']; ring
        _ = (q₀ : ℤ) ^ (2 * e₀ + 1) + ((g : ℤ) + 1) * ((q₀ : ℤ) - 1) - (q₀ : ℤ) := by rw [hmq_z]
        _ = ((g : ℤ) * ((q₀ : ℤ) - 1) - 1) + (q₀ : ℤ) ^ (2 * e₀ + 1) := by ring
        _ = 2 * (g : ℤ) * ((q₀ : ℤ) - 1) * ((P.s : ℤ) * (P.v : ℤ) ^ 2) := by linarith
        _ = 2 * (g : ℤ) * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) * (h' : ℤ)) := by rw [hsv_z]
        _ = (q₀ : ℤ) * (2 * ((q₀ : ℤ) - 1) * (g : ℤ) * (h' : ℤ)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hq₀_pr.pos hmul_eq
  have habc_cop : Nat.Coprime (q₀ ^ (2 * e₀)) (m * (q₀ - 1) - 1) := by
    refine (hq₀_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left (2 * e₀)
    have hq_dvd_pow : q₀ ∣ q₀ ^ (2 * e₀) := dvd_pow_self q₀ (by omega)
    have hq_dvd_rhs : q₀ ∣ 2 * (q₀ - 1) * g * h' := by
      rw [← habc_eq]; exact dvd_add hq_dvd_pow hd
    rcases hq₀_pr.dvd_mul.mp hq_dvd_rhs with h1 | hh
    · rcases hq₀_pr.dvd_mul.mp h1 with h2 | hg
      · rcases hq₀_pr.dvd_mul.mp h2 with htwo | hq1
        · exact absurd (Nat.le_of_dvd (by decide) htwo) (by omega)
        · exact absurd (Nat.le_of_dvd (by omega) hq1) (by omega)
      · exact (hq₀_pr.coprime_iff_not_dvd.mp hcop_gq.symm) hg
    · exact hq₀_ndvd_h' hh
  -- Step 7: Uniform `3 * K' ^ 2 < q₀` (Oracle-2 repaired: holds uniformly for ALL `q₀ ≥ 5`, incl. `q₀ = 7`!).
  have hpinch : (q₀ - 1) * g * K' ^ 2 < q₀ ^ 3 := (hng.2.2.2.1 hnot_lt).2
  have hg_ge4 : 4 * q₀ - 1 ≤ g := by
    rw [hg_eq]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right q₀ hm_ge4) 1
  have h3q2_lt : 3 * q₀ ^ 2 < (q₀ - 1) * (4 * q₀ - 1) :=
    three_mul_sq_lt_pred_mul_four_pred_w7 (by omega)
  have h3K2_lt : 3 * K' ^ 2 < q₀ := by
    have hmul : 3 * K' ^ 2 * q₀ ^ 2 < q₀ * q₀ ^ 2 := by
      calc
        3 * K' ^ 2 * q₀ ^ 2 = (3 * q₀ ^ 2) * K' ^ 2 := by ring
        _ ≤ ((q₀ - 1) * (4 * q₀ - 1)) * K' ^ 2 := Nat.mul_le_mul_right _ (le_of_lt h3q2_lt)
        _ ≤ ((q₀ - 1) * g) * K' ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_ge4)
        _ < q₀ ^ 3 := hpinch
        _ = q₀ * q₀ ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  exact ⟨hq₀_mod3, he₀_ge2, he₀_ne4, hr₀_pr,
    ⟨m, hm_even, hm_ge4, hg_eq, hrec, ⟨h', hh'_pos, hh'_eq, hq₀_ndvd_h', habc_eq, habc_cop⟩⟩,
    h3K2_lt⟩

/-- **[Block 2 — Theorem 2.3 (`B-2`, Ochem–Rao `e₀ = 2, a = 1` Explosion)]**:
Under `OchemRaoUpdatedLowerBoundStmt`, any Exact Tier C failure (`n ≤ (radical n) ^ 2`) with
`P.α = 1`, `e₀ = 2`, and `a = 1` (`q₀ ∣ P.s * P.v ^ 2`) satisfies
`3 ^ 80 < q₀ ∧ 10 ^ 102 < P.p`! -/
theorem tier_C_e0_two_a_eq_one_ochem_rao_explosion
    (hORu : OchemRaoUpdatedLowerBoundStmt)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors) (he2 : P.m.factorization q₀ = 2)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ 4)) (ha1 : q₀ ∣ P.s * P.v ^ 2) :
    3 ^ 80 < q₀ ∧ 10 ^ 102 < P.p := by
  have hp_dvd' : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
    simpa only [he2] using hp_dvd
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd'
  obtain ⟨_, _, _, _, ⟨m, _, hm4, hg_eq, hrec, _⟩, h3K2_lt⟩ :=
    tier_C_a_eq_one_full_anatomy_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd' ha1
  set K := P.m / radical P.m
  set K' := nonGeneratorExcess P q₀
  -- Step 1: `28 ≤ bigOmega K` from `hORu`, hence `27 ≤ bigOmega K'` and `3 ^ 27 ≤ K'`.
  have hOR_lin : 2 * omega n + 55 ≤ bigOmega n := (hORu n hodd hperf).2.2
  obtain ⟨hbig_n, hω_n⟩ := alpha_one_bigOmega_K_of_bigOmega_w7 P hα1
  have hbig_K : 28 ≤ bigOmega K := by
    change 28 ≤ bigOmega (P.m / radical P.m)
    omega
  have hK_eq : K = q₀ * K' := by
    have h := hng.2.1
    rw [he2] at h
    simpa only [Nat.reduceSub, pow_one] using h
  have hK'_pos : 0 < K' := by
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
    by_contra h0
    have : K' = 0 := by omega
    rw [this, mul_zero] at hK_eq; omega
  have hbig_K' : 27 ≤ bigOmega K' := by
    have h1 : bigOmega K = 1 + bigOmega K' := by
      rw [hK_eq, bigOmega_mul_w7 hq₀_pr.ne_zero hK'_pos.ne', bigOmega_prime_w7 hq₀_pr]
    omega
  have hK'_odd : Odd K' := by
    obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
    have hK_dvd : K ∣ P.m := ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
    have hK'_dvd : K' ∣ P.m := dvd_trans ⟨q₀, by rw [hK_eq, mul_comm]⟩ hK_dvd
    exact odd_of_dvd_odd_w7 (m_odd_w7 hodd P) hK'_dvd
  have hK'_ge : 3 ^ 27 ≤ K' :=
    le_trans (Nat.pow_le_pow_right (by decide) hbig_K') (three_pow_bigOmega_le_of_odd_w7 hK'_odd)
  -- Step 2: Apply `e0_two_a1_q0_cube_lb_w7` to obtain `K' ^ 3 < 3 * q₀`, hence `3 ^ 80 < q₀`.
  have hq9 : 9 ≤ q₀ := by
    have hK'3 : 3 ≤ K' := le_trans (by decide : 3 ≤ 3 ^ 27) hK'_ge
    have h9le : 27 ≤ 3 * K' ^ 2 := by
      have : 9 ≤ K' ^ 2 := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ K' ^ 2 := Nat.pow_le_pow_left hK'3 2
      omega
    omega
  have hpinch : (q₀ - 1) * (m * q₀ - 1) * K' ^ 2 < q₀ ^ 3 := by
    have h := (hng.2.2.2.1 hnot_lt).2
    rwa [hg_eq] at h
  have hrec_le : m * q₀ - 1 ≤ m ^ 4 + m ^ 3 + m ^ 2 + m + 1 := by
    rw [he2] at hrec
    have hsum : ∑ i ∈ Finset.range 5, m ^ i = m ^ 4 + m ^ 3 + m ^ 2 + m + 1 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rw [hg_eq, hsum] at hrec
    exact Nat.le_of_dvd (by positivity) hrec
  have hcube_lt : K' ^ 3 < 3 * q₀ := e0_two_a1_q0_cube_lb_w7 hq9 hm4 hpinch hrec_le
  have hq0_gt : 3 ^ 80 < q₀ := by
    have h1 : 3 * 3 ^ 80 < 3 * q₀ := by
      calc
        3 * 3 ^ 80 = (3 ^ 27) ^ 3 := by norm_num
        _ ≤ K' ^ 3 := Nat.pow_le_pow_left hK'_ge 3
        _ < 3 * q₀ := hcube_lt
    exact Nat.lt_of_mul_lt_mul_left h1
  -- Step 3: `10 ^ 102 < 3 ^ 214 < K ^ 2 ≤ P.p`.
  have hK2_le_p : K ^ 2 ≤ P.p := alpha_one_K_sq_le_p_of_tier_C_w7 hperf P hα1 htierC
  have hp_gt : 10 ^ 102 < P.p := by
    have hK_gt : 3 ^ 107 < K := by
      calc
        3 ^ 107 = 3 ^ 80 * 3 ^ 27 := by norm_num
        _ < q₀ * 3 ^ 27 := Nat.mul_lt_mul_of_pos_right hq0_gt (by positivity)
        _ ≤ q₀ * K' := Nat.mul_le_mul_left q₀ hK'_ge
        _ = K := hK_eq.symm
    have h102 : 10 ^ 102 < (3 ^ 107) ^ 2 := by norm_num
    have hK2_gt : (3 ^ 107) ^ 2 < K ^ 2 := Nat.pow_lt_pow_left hK_gt (by decide)
    exact lt_of_lt_of_le (lt_trans h102 hK2_gt) hK2_le_p
  exact ⟨hq0_gt, hp_gt⟩

/-! ### Block 3 — 100% Unconditional `q₀ = 3` Repunit Pinch + Oracle-2 9-Prime Cascade Repair (`B-3`) -/

private theorem prime_pow_sigma_dvd_two_mul_n_w7 {n r : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hr_m : r ∈ P.m.primeFactors) :
    σ 1 (r ^ (2 * P.m.factorization r)) ∣ 2 * n := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hσm2_dvd : σ 1 (P.m ^ 2) ∣ 2 * n := by
    rw [← hσ_n]
    conv_rhs => rw [alpha_one_hn_eq_w7 P hα1]
    rw [isMultiplicative_sigma.map_mul_of_coprime (P.hcop.pow_right 2)]
    exact dvd_mul_left _ _
  have hm2_eq : P.m ^ 2 = r ^ (2 * P.m.factorization r) *
      ∏ s ∈ P.m.primeFactors.erase r, s ^ (2 * P.m.factorization s) := by
    have hprod_m : ∏ s ∈ P.m.primeFactors, s ^ (P.m.factorization s) = P.m := by
      have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      rwa [Finsupp.prod, Nat.support_factorization] at h
    calc
      P.m ^ 2 = (∏ s ∈ P.m.primeFactors, s ^ (P.m.factorization s)) ^ 2 := by rw [hprod_m]
      _ = ∏ s ∈ P.m.primeFactors, s ^ (2 * P.m.factorization s) := by
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun s _ ↦ by rw [← pow_mul, mul_comm]
      _ = r ^ (2 * P.m.factorization r) *
          ∏ s ∈ P.m.primeFactors.erase r, s ^ (2 * P.m.factorization s) :=
            (Finset.mul_prod_erase P.m.primeFactors _ hr_m).symm
  have hcop : Nat.Coprime (r ^ (2 * P.m.factorization r))
      (∏ s ∈ P.m.primeFactors.erase r, s ^ (2 * P.m.factorization s)) := by
    refine Nat.Coprime.prod_right fun s hs ↦ ?_
    have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hs)
    exact ((Nat.coprime_primes hr_pr hs_pr).mpr (Finset.ne_of_mem_erase hs).symm).pow _ _
  have hσr_dvd : σ 1 (r ^ (2 * P.m.factorization r)) ∣ σ 1 (P.m ^ 2) := by
    rw [hm2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
    exact dvd_mul_right _ _
  exact dvd_trans hσr_dvd hσm2_dvd

/-- **[Block 3 — Theorem 3.1 (`B-3`, Oracle-2 9-Prime 3-Adic Cascade)]**:
A `1`-restrained odd perfect number with `P.α = 1`, `P.m.factorization 3 = 4` (`3^8 ‖ n`),
and Euler prime `P.p = 757` is impossible unconditionally!
The 5-step cascade `3^8 → 13 → 61 → 97` and `758 → 379 → 787 → {37, 151} → {7, 67}` forces
9 distinct primes `r ≡ 1 (mod 3)` in `P.m.primeFactors`, contradicting `|M₁^(1)| = 2 * e₃ = 8`. -/
theorem one_restrained_e3_eq_four_p_757_impossible
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h1r : IsOneRestrained n)
    (he3 : P.m.factorization 3 = 4) (hp757 : P.p = 757) :
    False := by
  have hm_pos : 0 < P.m := m_pos_w7 P
  obtain ⟨_, _, _, _, _, _, hM11_card, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
  have hM11_eq8 : (n.primeFactors.filter fun r ↦ r ≠ P.p ∧ r % 3 = 1).card = 8 := by
    simpa only [he3] using hM11_card
  have h3_mem : 3 ∈ P.m.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
      ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
  -- Every `r ∈ P.m.primeFactors` with `r ≠ 3` satisfies `P.m.factorization r = 1`.
  have hall_one : ∀ r ∈ P.m.primeFactors, r ≠ 3 → P.m.factorization r = 1 := by
    intro r hr hr3
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ge1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne1
    have hr_ge2 : 2 ≤ P.m.factorization r := by omega
    have hfac_n : ∀ s ∈ P.m.primeFactors, n.factorization s = 2 * P.m.factorization s := by
      intro s hs
      have hs_pr : s.Prime := Nat.prime_of_mem_primeFactors hs
      have hs_ne_p : s ≠ P.p := fun h ↦
        (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (h ▸ Nat.dvd_of_mem_primeFactors hs)
      rw [congrArg (fun x ↦ x.factorization s) (alpha_one_hn_eq_w7 P hα1),
        Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
        add_apply, Nat.factorization_eq_zero_of_not_dvd (fun hd ↦
          hs_ne_p ((Nat.prime_dvd_prime_iff_eq hs_pr P.hp_prime).mp hd)),
        zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
    set F := n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q)
    have h3_in_F : 3 ∈ F := by
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem h3_mem
      · rw [hfac_n 3 h3_mem]; exact even_two_mul _
      · rw [hfac_n 3 h3_mem, he3]; decide
    have hr_in_F : r ∈ F := by
      refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
      · rw [(omega_and_radical_eq_of_params n P).1]; exact Finset.mem_insert_of_mem hr
      · rw [hfac_n r hr]; exact even_two_mul _
      · rw [hfac_n r hr]; omega
    have hsub : ({3, r} : Finset ℕ) ⊆ F := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h2le : 2 ≤ F.card := by
      calc 2 = ({3, r} : Finset ℕ).card := (Finset.card_pair (Ne.symm hr3)).symm
        _ ≤ F.card := Finset.card_le_card hsub
    have hle1 : F.card ≤ 1 := h1r
    omega
  -- Prime divisor of `2 * n` other than `2` and `757` lies in `P.m.primeFactors`.
  have hmem_of_dvd_2n : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 757 → q ∣ 2 * n → q ∈ P.m.primeFactors := by
    intro q hq hq2 hq757 hd
    have hq_dvd_n : q ∣ n := (hq.dvd_mul.mp hd).resolve_left fun h2 ↦
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    have hq_dvd_pm2 : q ∣ P.p * P.m ^ 2 := by rwa [← alpha_one_hn_eq_w7 P hα1]
    have hq_dvd_m2 : q ∣ P.m ^ 2 := (hq.dvd_mul.mp hq_dvd_pm2).resolve_left fun hp ↦
      hq757 (hp757 ▸ (Nat.prime_dvd_prime_iff_eq hq P.hp_prime).mp hp)
    exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq, hq.dvd_of_dvd_pow hq_dvd_m2⟩
  -- Propagation step along `r ^ 2 + r + 1 = σ 1 (r ^ 2) ∣ 2 * n`.
  have hstep : ∀ r ∈ P.m.primeFactors, r ≠ 3 →
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 757 → q ∣ r ^ 2 + r + 1 → q ∈ P.m.primeFactors := by
    intro r hr hr3 q hq hq2 hq757 hqr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr1 : P.m.factorization r = 1 := hall_one r hr hr3
    have hσ_eq : σ 1 (r ^ (2 * P.m.factorization r)) = r ^ 2 + r + 1 := by
      rw [hr1, mul_one, sigma_one_prime_pow_w7 hr_pr]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    have hq_dvd_2n : q ∣ 2 * n :=
      dvd_trans (hσ_eq ▸ hqr) (prime_pow_sigma_dvd_two_mul_n_w7 hperf P hα1 hr)
    exact hmem_of_dvd_2n q hq hq2 hq757 hq_dvd_2n
  -- Seed 1: `13 ∣ σ 1 (3 ^ 8) = 9841 = 13 * 757`.
  have h13 : 13 ∈ P.m.primeFactors := by
    have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 9841 := by
      rw [he3, sigma_one_prime_pow_w7 Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have h13_dvd : 13 ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) := by rw [hσ3]; norm_num
    exact hmem_of_dvd_2n 13 (by norm_num) (by decide) (by decide)
      (dvd_trans h13_dvd (prime_pow_sigma_dvd_two_mul_n_w7 hperf P hα1 h3_mem))
  -- Seed 2: `379 ∣ (P.p + 1) / 2 = P.s * P.v ^ 2 ∣ P.m ^ 2`.
  have h379 : 379 ∈ P.m.primeFactors := by
    have h379_dvd : 379 ∣ P.s * P.v ^ 2 := by
      rw [← alpha_one_half_p_add_one_eq_w7 P hα1, hp757]
    have hsv_dvd : P.s * P.v ^ 2 ∣ P.m ^ 2 := by
      change P.s * P.v ^ 2 ∣ (P.s * P.u * P.v) ^ 2
      exact ⟨P.s * P.u ^ 2, by ring⟩
    exact (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
      ⟨by norm_num, (by norm_num : Nat.Prime 379).dvd_of_dvd_pow (dvd_trans h379_dvd hsv_dvd)⟩
  -- 5-step prime cascade yielding 9 distinct primes `≡ 1 (mod 3)`.
  have h61 : 61 ∈ P.m.primeFactors :=
    hstep 13 h13 (by decide) 61 (by norm_num) (by decide) (by decide) (by norm_num)
  have h787 : 787 ∈ P.m.primeFactors :=
    hstep 379 h379 (by decide) 787 (by norm_num) (by decide) (by decide) (by norm_num)
  have h97 : 97 ∈ P.m.primeFactors :=
    hstep 61 h61 (by decide) 97 (by norm_num) (by decide) (by decide) (by norm_num)
  have h37 : 37 ∈ P.m.primeFactors :=
    hstep 787 h787 (by decide) 37 (by norm_num) (by decide) (by decide) (by norm_num)
  have h151 : 151 ∈ P.m.primeFactors :=
    hstep 787 h787 (by decide) 151 (by norm_num) (by decide) (by decide) (by norm_num)
  have h7 : 7 ∈ P.m.primeFactors :=
    hstep 37 h37 (by decide) 7 (by norm_num) (by decide) (by decide) (by norm_num)
  have h67 : 67 ∈ P.m.primeFactors :=
    hstep 37 h37 (by decide) 67 (by norm_num) (by decide) (by decide) (by norm_num)
  let S₉ : Finset ℕ := {7, 13, 37, 61, 67, 97, 151, 379, 787}
  have hS₉_card : S₉.card = 9 := by decide
  have hS₉_sub : S₉ ⊆ n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · rw [(omega_and_radical_eq_of_params n P).1]
      apply Finset.mem_insert_of_mem
      simp only [S₉, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hp757]
      simp only [S₉, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [S₉, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hle : S₉.card ≤ (n.primeFactors.filter (fun r ↦ r ≠ P.p ∧ r % 3 = 1)).card :=
    Finset.card_le_card hS₉_sub
  omega

/-- **[Block 3 — Theorem 3.2 (`B-3`, 100% Unconditional `q₀ = 3` Repunit Pinch)]**:
Every Exact Tier C failure (`n ≤ (radical n) ^ 2`) with `P.α = 1` and Euler generator `q₀ = 3`
(`P.p ∣ σ 1 (3 ^ (2 * e₃))`) is unconditionally pinned to:
- `IsOneRestrained n`, `K' = 1`, `¬ (3 ∣ P.s * P.v ^ 2)`, `6 ≤ e₃`, `r₀ = 2 * e₃ + 1` prime;
- exact repunit cofactor `g = 1`, `2 * P.p = 3 ^ r₀ - 1`, `4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1`;
- `Squarefree P.v`, `¬ (r₀ ∣ P.s * P.v)`, and `ℓ % (2 * r₀) = 1` for every prime `ℓ ∣ P.s * P.v`! -/
theorem tier_C_q0_three_repunit_pinch_unconditional
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (h3m : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3))) :
    let e₃ := P.m.factorization 3
    let r₀ := 2 * e₃ + 1
    IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1 ∧
    ¬ (3 ∣ P.s * P.v ^ 2) ∧ 6 ≤ e₃ ∧ r₀.Prime ∧
    eulerGeneratorCofactor P 3 = 1 ∧
    2 * P.p = 3 ^ r₀ - 1 ∧
    4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1 ∧
    Squarefree P.v ∧ ¬ (r₀ ∣ P.s * P.v) ∧
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.s * P.v → ℓ % (2 * r₀) = 1) := by
  intro e₃ r₀
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 h3m hp_dvd
  have hcof := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 3 h3m hp_dvd
  -- Step 1: `IsOneRestrained n` and `nonGeneratorExcess P 3 = 1`.
  have hall_one : ∀ r ∈ P.m.primeFactors, r ≠ 3 → P.m.factorization r = 1 := by
    intro r hr hr3
    have hge1 : 1 ≤ P.m.factorization r :=
      ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hm_pos.ne').mp
        (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne1
    exact hnot_lt (hng.2.2.2.2.2 rfl ⟨r, hr, hr3, by omega⟩)
  have h1r : IsOneRestrained n := all_other_exp_one_imp_isOneRestrained_w7 P hα1 hall_one
  have hK'_eq1 : nonGeneratorExcess P 3 = 1 := by
    rw [nonGeneratorExcess_eq_prod_w7 P h3m]
    have hempty : (P.m.primeFactors.erase 3).filter (fun r ↦ 2 ≤ P.m.factorization r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr
      have h1 := hall_one r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr)
      omega
    rw [hempty, Finset.prod_empty]
  -- Step 2: `2 ≤ e₃`, `¬ (3 ∣ P.s * P.v ^ 2)`, `Squarefree P.v`, and `g ≤ 13`.
  obtain ⟨he₃_ge2, _, h3ns, h3nv, _, _, _, _⟩ :=
    one_restrained_alpha_one_three_structure n P hodd hperf h1r hα1
  have h3_ndvd_h : ¬ (3 ∣ P.s * P.v ^ 2) := fun hd ↦ by
    rcases Nat.prime_three.dvd_mul.mp hd with hs | hv2
    · exact h3ns hs
    · exact h3nv (Nat.prime_three.dvd_of_dvd_pow hv2)
  have hsf_v : Squarefree P.v :=
    (one_restrained_three_not_dvd_v n P hodd hperf h1r (by omega)).2.2.1
  set g : ℕ := eulerGeneratorCofactor P 3
  have hg_pos : 0 < g := hcof.1
  have hpg : P.p * g = σ 1 (3 ^ (2 * e₃)) := hcof.2.1
  have hg_odd : Odd g := hcof.2.2.1
  have hg_le13 : g ≤ 13 := by
    have hpinch := (hng.2.2.2.1 hnot_lt).2
    rw [hK'_eq1] at hpinch
    change (3 - 1) * g * 1 ^ 2 < 3 ^ 3 at hpinch
    omega
  -- Step 3: Eliminate `e₃ ∈ {2, 3, 4, 5}`, giving `6 ≤ e₃`.
  have he₃_ne2 : e₃ ≠ 2 := by
    intro he2
    have hσ4 : σ 1 (3 ^ 4) = 11 ^ 2 := by
      rw [sigma_one_prime_pow_w7 Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have hp_dvd11 : P.p ∣ 11 ^ 2 := by
      have h := hp_dvd
      change P.p ∣ σ 1 (3 ^ (2 * e₃)) at h
      rwa [he2, hσ4] at h
    have hp11 : P.p = 11 :=
      (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp (P.hp_prime.dvd_of_dvd_pow hp_dvd11)
    have := P.hp4
    omega
  have he₃_ne3 : e₃ ≠ 3 := by
    intro he3
    have hK_eq : P.m / radical P.m = 9 := by
      have h := hng.2.1
      change P.m / radical P.m = 3 ^ (e₃ - 1) * nonGeneratorExcess P 3 at h
      rw [he3, hK'_eq1] at h
      norm_num at h
      exact h
    obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
    have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
    have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have h15' : 15 * radical P.m ≤ 9 * radical P.m := by
      calc
        15 * radical P.m ≤ P.m := h15
        _ = (P.m / radical P.m) * radical P.m := hKm.symm
        _ = 9 * radical P.m := by rw [hK_eq]
    have := Nat.le_of_mul_le_mul_right h15' hrad_pos
    omega
  have he₃_ne4 : e₃ ≠ 4 := by
    intro he4
    have hσ8 : σ 1 (3 ^ 8) = 13 * 757 := by
      rw [sigma_one_prime_pow_w7 Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have hpg8 : P.p * g = 13 * 757 := by rw [hpg, he4, hσ8]
    have hp_dvd8 : P.p ∣ 13 * 757 := ⟨g, hpg8.symm⟩
    rcases P.hp_prime.dvd_mul.mp hp_dvd8 with h13 | h757
    · have hp13 : P.p = 13 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h13
      rw [hp13] at hpg8
      omega
    · have hp757 : P.p = 757 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h757
      exact one_restrained_e3_eq_four_p_757_impossible hodd hperf P hα1 h1r he4 hp757
  have he₃_ne5 : e₃ ≠ 5 := by
    intro he5
    have hσ10 : σ 1 (3 ^ 10) = 23 * 3851 := by
      rw [sigma_one_prime_pow_w7 Nat.prime_three]
      norm_num [Finset.sum_range_succ]
    have hp_dvd10 : P.p ∣ 23 * 3851 := by
      have h := hp_dvd
      change P.p ∣ σ 1 (3 ^ (2 * e₃)) at h
      rwa [he5, hσ10] at h
    have hp4 := P.hp4
    rcases P.hp_prime.dvd_mul.mp hp_dvd10 with h23 | h3851
    · have hp23 : P.p = 23 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h23
      omega
    · have hp3851 : P.p = 3851 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h3851
      omega
  have he₃_ge6 : 6 ≤ e₃ := by omega
  -- Step 4: `r₀.Prime`.
  have hr₀_pr : r₀.Prime := by
    by_contra hcomp
    have h15 : 15 ≤ r₀ := by
      have hne13 : r₀ ≠ 13 := fun h ↦ hcomp (h ▸ (by decide : Nat.Prime 13))
      omega
    exact hnot_lt (odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp n hodd hperf
      P.p P.m 3 P.hp_prime P.hcop (alpha_one_hn_eq_w7 P hα1) h3m hp_dvd hcomp h15)
  -- Step 5: `g = 1`.
  have hg_eq1 : g = 1 := by
    by_contra hne1
    set ℓ := g.minFac
    have hℓ_pr : ℓ.Prime := Nat.minFac_prime hne1
    have hℓ_dvd_g : ℓ ∣ g := Nat.minFac_dvd g
    have hℓ_le13 : ℓ ≤ 13 := le_trans (Nat.le_of_dvd hg_pos hℓ_dvd_g) hg_le13
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_w7 hg_odd hℓ_dvd_g
    have hℓ_dvd_sum : ℓ ∣ ∑ i ∈ Finset.range r₀, 3 ^ i := by
      rw [← sigma_one_prime_pow_w7 Nat.prime_three (2 * e₃), ← hpg]
      exact dvd_mul_of_dvd_right hℓ_dvd_g P.p
    rcases prime_dvd_geom_sum_prime_w7 hr₀_pr hℓ_pr hℓ_dvd_sum with ⟨h3mod, _⟩ | hmod
    · have h3_ge3 : 3 ≤ ℓ := by have := hℓ_pr.two_le; rcases hℓ_odd with ⟨t, ht⟩; omega
      have h3_lt : 3 < ℓ := by
        by_contra hle
        have h3eq : ℓ = 3 := by omega
        rw [h3eq] at h3mod
        norm_num at h3mod
      have h3m' : 3 % ℓ = 3 := Nat.mod_eq_of_lt h3_lt
      omega
    · have hℓ_gt : r₀ < ℓ := by
        have hdm := Nat.div_add_mod ℓ r₀
        rw [hmod] at hdm
        have hdiv_pos : 1 ≤ ℓ / r₀ := by
          by_contra h0
          have h0' : ℓ / r₀ = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
          rw [h0', mul_zero, zero_add] at hdm
          exact hℓ_pr.ne_one hdm.symm
        have hle_mul : r₀ ≤ r₀ * (ℓ / r₀) := by
          simpa only [mul_one] using Nat.mul_le_mul_left r₀ hdiv_pos
        linarith
      omega
  -- Step 6: `2 * P.p = 3 ^ r₀ - 1` and `4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1`.
  have h2p_eq : 2 * P.p = 3 ^ r₀ - 1 := by
    have hp_eq : P.p = σ 1 (3 ^ (2 * e₃)) := by
      simpa only [hg_eq1, mul_one] using hpg
    have hgeom := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e₃)
    rw [← hp_eq] at hgeom
    change 1 + 2 * P.p = 3 ^ r₀ at hgeom
    omega
  have h4h_eq : 4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1 := by
    have h1 : 2 * (P.s * P.v ^ 2) = P.p + 1 := by
      have hsp := P.hsigma_p
      rw [hα1, pow_one, sigma_one_apply, P.hp_prime.divisors,
        Finset.sum_pair P.hp_prime.ne_one.symm, add_comm] at hsp
      linarith
    have h3pos : 1 ≤ 3 ^ r₀ := Nat.one_le_pow r₀ 3 (by decide)
    omega
  -- Step 7: `¬ (r₀ ∣ P.s * P.v)` and `∀ ℓ, ℓ.Prime → ℓ ∣ P.s * P.v → ℓ % (2 * r₀) = 1`.
  have hr₀_ndvd : ¬ (r₀ ∣ P.s * P.v) := by
    intro hd
    have hd_rhs : r₀ ∣ 3 ^ r₀ + 1 := by
      rw [← h4h_eq]
      have hmul_dvd : P.s * P.v ∣ 4 * (P.s * P.v ^ 2) := ⟨4 * P.v, by ring⟩
      exact dvd_trans hd hmul_dvd
    have : Fact r₀.Prime := ⟨hr₀_pr⟩
    have h0 : ((3 ^ r₀ + 1 : ℕ) : ZMod r₀) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd_rhs
    push_cast at h0
    rw [ZMod.pow_card] at h0
    have h4zero : ((4 : ℕ) : ZMod r₀) = 0 := by
      have : ((4 : ℕ) : ZMod r₀) = (3 : ZMod r₀) + 1 := by norm_num
      rw [this, h0]
    have hr₀_dvd4 : r₀ ∣ 4 := (ZMod.natCast_eq_zero_iff 4 r₀).mp h4zero
    have := Nat.le_of_dvd (by decide) hr₀_dvd4
    omega
  have hall_mod : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ P.s * P.v → ℓ % (2 * r₀) = 1 := by
    intro ℓ hℓ hℓ_sv
    have hℓ_dvd_m : ℓ ∣ P.m := dvd_trans hℓ_sv ⟨P.u, by change P.s * P.u * P.v = P.s * P.v * P.u; ring⟩
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) hℓ_dvd_m
    have hℓ_ne2 : ℓ ≠ 2 := by rcases hℓ_odd with ⟨t, ht⟩; omega
    have hℓ_dvd_3r : ℓ ∣ 3 ^ r₀ + 1 := by
      rw [← h4h_eq]
      exact dvd_trans hℓ_sv ⟨4 * P.v, by ring⟩
    have hℓ_ne3 : ℓ ≠ 3 := by
      intro h3
      rw [h3] at hℓ_dvd_3r
      have h3_dvd_pow : 3 ∣ 3 ^ r₀ := dvd_pow_self 3 (by omega)
      have h3_dvd_1 : 3 ∣ 1 := (Nat.dvd_add_right h3_dvd_pow).mp hℓ_dvd_3r
      exact absurd (Nat.le_of_dvd (by decide) h3_dvd_1) (by decide)
    have : Fact ℓ.Prime := ⟨hℓ⟩
    have h3_ne0 : (3 : ZMod ℓ) ≠ 0 := by
      intro h0
      have hd : ℓ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 ℓ).mp h0
      exact hℓ_ne3 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_three).mp hd)
    have hpow_neg1 : (3 : ZMod ℓ) ^ r₀ = -1 := by
      have h0 : ((3 ^ r₀ + 1 : ℕ) : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hℓ_dvd_3r
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    let u : (ZMod ℓ)ˣ := Units.mk0 (3 : ZMod ℓ) h3_ne0
    have hu_2r : u ^ (2 * r₀) = 1 := by
      ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0]
      rw [mul_comm, pow_mul, hpow_neg1]
      ring
    have hu_r_ne1 : u ^ r₀ ≠ 1 := by
      intro h1
      have hv : (3 : ZMod ℓ) ^ r₀ = 1 := by
        have := congrArg Units.val h1
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using this
      rw [hpow_neg1] at hv
      have h2z : ((2 : ℕ) : ZMod ℓ) = 0 := by
        have : ((2 : ℕ) : ZMod ℓ) = (1 : ZMod ℓ) - (-1 : ZMod ℓ) := by ring
        rw [this, hv, sub_self]
      have hℓ2 : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp h2z
      exact hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2)
    have hord_dvd : orderOf u ∣ 2 * r₀ := orderOf_dvd_of_pow_eq_one hu_2r
    have hord_ndvd_r : ¬ (orderOf u ∣ r₀) := fun hd ↦ hu_r_ne1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hord_ne2 : orderOf u ≠ 2 := by
      intro h2
      have hsq : u ^ 2 = 1 := by rw [← h2]; exact pow_orderOf_eq_one u
      have hv : (3 : ZMod ℓ) ^ 2 = 1 := by
        have := congrArg Units.val hsq
        simpa only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0] using this
      have h8z : ((8 : ℕ) : ZMod ℓ) = 0 := by
        have : ((8 : ℕ) : ZMod ℓ) = (3 : ZMod ℓ) ^ 2 - 1 := by norm_num
        rw [this, hv, sub_self]
      have hℓ8 : ℓ ∣ 8 := (ZMod.natCast_eq_zero_iff 8 ℓ).mp h8z
      have hℓ2 : ℓ ∣ 2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 3 from hℓ8)
      exact hℓ_ne2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hℓ2)
    have hord_eq : orderOf u = 2 * r₀ := by
      by_cases hr_dvd : r₀ ∣ orderOf u
      · obtain ⟨t, ht⟩ := hr_dvd
        have ht_dvd2 : t ∣ 2 := by
          have : r₀ * t ∣ r₀ * 2 := by rw [← ht, mul_comm]; exact hord_dvd
          exact (mul_dvd_mul_iff_left hr₀_pr.ne_zero).mp this
        rcases (Nat.prime_two.eq_one_or_self_of_dvd t ht_dvd2) with rfl | rfl
        · rw [mul_one] at ht; exact absurd (ht ▸ dvd_rfl) hord_ndvd_r
        · rw [ht, mul_comm]
      · have hcop : Nat.Coprime (orderOf u) r₀ := (hr₀_pr.coprime_iff_not_dvd.mpr hr_dvd).symm
        have hd2 : orderOf u ∣ 2 := hcop.dvd_of_dvd_mul_right hord_dvd
        rcases Nat.prime_two.eq_one_or_self_of_dvd _ hd2 with h1 | h2
        · exact absurd (h1 ▸ one_dvd r₀) hord_ndvd_r
        · exact absurd h2 hord_ne2
    have h2r_dvd : 2 * r₀ ∣ ℓ - 1 := by
      have hd := orderOf_dvd_card (x := u)
      rwa [hord_eq, ZMod.card_units_eq_totient, Nat.totient_prime hℓ] at hd
    obtain ⟨k, hk⟩ := h2r_dvd
    have hℓ_eq : ℓ = (2 * r₀) * k + 1 := by have := hℓ.two_le; omega
    rw [hℓ_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * r₀)]
  exact ⟨h1r, hK'_eq1, h3_ndvd_h, he₃_ge6, hr₀_pr, hg_eq1, h2p_eq, h4h_eq, hsf_v, hr₀_ndvd, hall_mod⟩

/-! ### Block 4 — General `Φ_{r₀}(X) + 1` Separability, `v_{q₀}(σ(M₂²)) ≤ 4`, & Pure-`JRB` Bounded-`e₀` Explosion (`B-4`) -/

/-- **[Block 4 — Theorem 4.1 (`B-4`, Purely Rational Separability of `Φ_{r₀}(X) + 1`)]**:
For every prime `r₀ ≥ 5`, the polynomial `(∑ i ∈ Finset.range r₀, X ^ i) + 1 : Polynomial ℚ`
is squarefree over `ℚ`! Proved by an explicit rational Bézout identity showing `IsCoprime Q Q'`
for `Q = (X - 1) * (Φ_{r₀}(X) + 1) = X ^ r₀ + X - 2` (since `r₀ * Q - X * Q' = (r₀ - 1) * X - 2 * r₀`
is linear with positive root `α = 2 * r₀ / (r₀ - 1)` where `Q'(α) = r₀ * α ^ (r₀ - 1) + 1 > 0`). -/
theorem phi_odd_prime_add_one_squarefree_rat
    {r₀ : ℕ} (hr₀ : r₀.Prime) (h5 : 5 ≤ r₀) :
    Squarefree ((∑ i ∈ Finset.range r₀, (Polynomial.X : Polynomial ℚ) ^ i) + 1) := by
  have _ := hr₀
  set P : Polynomial ℚ := (∑ i ∈ Finset.range r₀, Polynomial.X ^ i) + 1
  set Q : Polynomial ℚ := Polynomial.X ^ r₀ + Polynomial.X - 2
  have hPQ : (Polynomial.X - 1) * P = Q := by
    have hgeom : (∑ i ∈ Finset.range r₀, (Polynomial.X : Polynomial ℚ) ^ i) *
        ((Polynomial.X : Polynomial ℚ) - 1) = (Polynomial.X : Polynomial ℚ) ^ r₀ - 1 :=
      geom_sum_mul (Polynomial.X : Polynomial ℚ) r₀
    dsimp only [P, Q]
    calc
      ((Polynomial.X : Polynomial ℚ) - 1) *
          ((∑ i ∈ Finset.range r₀, (Polynomial.X : Polynomial ℚ) ^ i) + 1)
        = (∑ i ∈ Finset.range r₀, (Polynomial.X : Polynomial ℚ) ^ i) *
            ((Polynomial.X : Polynomial ℚ) - 1) + ((Polynomial.X : Polynomial ℚ) - 1) := by ring
      _ = ((Polynomial.X : Polynomial ℚ) ^ r₀ - 1) + ((Polynomial.X : Polynomial ℚ) - 1) := by
            rw [hgeom]
      _ = (Polynomial.X : Polynomial ℚ) ^ r₀ + (Polynomial.X : Polynomial ℚ) - 2 := by ring
  set Q' : Polynomial ℚ := Polynomial.derivative Q
  have hQ'_eq : Q' = Polynomial.C (r₀ : ℚ) * Polynomial.X ^ (r₀ - 1) + 1 := by
    dsimp only [Q', Q]
    rw [map_sub, map_add, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have h2 : Polynomial.derivative (2 : Polynomial ℚ) = 0 := by
      have : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [this, Polynomial.derivative_C]
    rw [h2, sub_zero]
  have hr₀_pos : (0 : ℚ) < (r₀ : ℚ) := by exact_mod_cast (by omega : 0 < r₀)
  have hr₀1_pos : (0 : ℚ) < (r₀ : ℚ) - 1 := by
    have : (5 : ℚ) ≤ (r₀ : ℚ) := by exact_mod_cast h5
    linarith
  have hr₀1_ne : (r₀ : ℚ) - 1 ≠ 0 := hr₀1_pos.ne'
  set α : ℚ := (2 * (r₀ : ℚ)) / ((r₀ : ℚ) - 1)
  have hα_pos : 0 < α := div_pos (by linarith) hr₀1_pos
  have hlin : Polynomial.C (r₀ : ℚ) * Q - Polynomial.X * Q' =
      Polynomial.C ((r₀ : ℚ) - 1) * (Polynomial.X - Polynomial.C α) := by
    have hXpow : Polynomial.X * (Polynomial.X : Polynomial ℚ) ^ (r₀ - 1) = Polynomial.X ^ r₀ := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₀)]
    have hmul_α : ((r₀ : ℚ) - 1) * α = 2 * (r₀ : ℚ) := mul_div_cancel₀ _ hr₀1_ne
    have hCmul : Polynomial.C ((r₀ : ℚ) - 1) * Polynomial.C α = Polynomial.C (2 * (r₀ : ℚ)) := by
      rw [← map_mul, hmul_α]
    have hC2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    rw [hQ'_eq]
    dsimp only [Q]
    calc
      Polynomial.C (r₀ : ℚ) * (Polynomial.X ^ r₀ + Polynomial.X - 2) -
          Polynomial.X * (Polynomial.C (r₀ : ℚ) * Polynomial.X ^ (r₀ - 1) + 1)
        = Polynomial.C (r₀ : ℚ) * Polynomial.X ^ r₀ -
            Polynomial.C (r₀ : ℚ) * (Polynomial.X * Polynomial.X ^ (r₀ - 1)) +
            (Polynomial.C (r₀ : ℚ) - 1) * Polynomial.X -
            Polynomial.C (r₀ : ℚ) * Polynomial.C 2 := by rw [hC2]; ring
      _ = (Polynomial.C (r₀ : ℚ) - 1) * Polynomial.X - Polynomial.C (2 * (r₀ : ℚ)) := by
            rw [hXpow, sub_self, zero_add, ← map_mul, mul_comm (r₀ : ℚ) 2]
      _ = Polynomial.C ((r₀ : ℚ) - 1) * Polynomial.X -
            Polynomial.C ((r₀ : ℚ) - 1) * Polynomial.C α := by
            rw [hCmul, map_sub, map_one]
      _ = Polynomial.C ((r₀ : ℚ) - 1) * (Polynomial.X - Polynomial.C α) := by ring
  set c : ℚ := Q'.eval α
  have hc_pos : 0 < c := by
    dsimp only [c]
    rw [hQ'_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hpow_pos : 0 < α ^ (r₀ - 1) := pow_pos hα_pos (r₀ - 1)
    nlinarith
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hroot : (Q' - Polynomial.C c).IsRoot α := by
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
    exact sub_self c
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hQ_sep : Q.Separable := by
    rw [Polynomial.separable_def']
    refine ⟨- (Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.C (r₀ : ℚ) * H),
      Polynomial.C c⁻¹ + Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.X * H, ?_⟩
    have hcancel_r : Polynomial.C ((r₀ : ℚ) - 1)⁻¹ * Polynomial.C ((r₀ : ℚ) - 1) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hr₀1_ne, map_one]
    have hcancel_c : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
    have hCsplit : Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) =
        Polynomial.C c⁻¹ * Polynomial.C ((r₀ : ℚ) - 1)⁻¹ := map_mul _ _ _
    change - (Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.C (r₀ : ℚ) * H) * Q +
      (Polynomial.C c⁻¹ + Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.X * H) * Q' = 1
    calc
      - (Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.C (r₀ : ℚ) * H) * Q +
          (Polynomial.C c⁻¹ + Polynomial.C (c⁻¹ * ((r₀ : ℚ) - 1)⁻¹) * Polynomial.X * H) * Q'
        = Polynomial.C c⁻¹ * Q' -
            Polynomial.C c⁻¹ * (Polynomial.C ((r₀ : ℚ) - 1)⁻¹ *
              (Polynomial.C (r₀ : ℚ) * Q - Polynomial.X * Q')) * H := by
            rw [hCsplit]; ring
      _ = Polynomial.C c⁻¹ * Q' -
            Polynomial.C c⁻¹ * ((Polynomial.C ((r₀ : ℚ) - 1)⁻¹ * Polynomial.C ((r₀ : ℚ) - 1)) *
              (Polynomial.X - Polynomial.C α)) * H := by
            rw [hlin]; ring
      _ = Polynomial.C c⁻¹ * (Q' - (Polynomial.X - Polynomial.C α) * H) := by
            rw [hcancel_r, one_mul]; ring
      _ = Polynomial.C c⁻¹ * (Q' - (Q' - Polynomial.C c)) := by rw [← hH]
      _ = Polynomial.C c⁻¹ * Polynomial.C c := by ring
      _ = 1 := hcancel_c
  exact hQ_sep.squarefree.squarefree_of_dvd ⟨Polynomial.X - 1, by rw [mul_comm, hPQ]⟩

private theorem two_mul_lt_pred_sq_w7 {q : ℕ} (hq : 5 ≤ q) : 2 * q < (q - 1) ^ 2 := by
  zify [show 1 ≤ q by omega]
  nlinarith

/-- **[Block 4 — Theorem 4.2 (`B-4`, Unconditional `v_{q₀}(σ(M₂²)) ≤ 4`, incl. `q₀ = 3`)]**:
For every Exact Tier C failure (`n ≤ (radical n) ^ 2`) with `P.α = 1` and Euler generator
`q₀ ∈ P.m.primeFactors`, the non-generator higher-power part
`M₂ := ∏_{r ≠ q₀, e_r ≥ 2} r^{e_r}` satisfies `(σ 1 (M₂ ^ 2)).factorization q₀ ≤ 4`
unconditionally (including `q₀ = 3`, where `M₂ = 1`!). -/
theorem tier_C_v_q0_sigma_M2_le_four_unconditional
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let M₂ := ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
      r ^ (P.m.factorization r)
    (σ 1 (M₂ ^ 2)).factorization q₀ ≤ 4 := by
  intro M₂
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
  by_cases hq3 : q₀ = 3
  · subst hq3
    have hempty : (P.m.primeFactors.erase 3).filter (fun r ↦ 2 ≤ P.m.factorization r) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr h2
      exact hnot_lt (hng.2.2.2.2.2 rfl ⟨r, Finset.mem_of_mem_erase hr, Finset.ne_of_mem_erase hr, h2⟩)
    have hM2_eq1 : M₂ = 1 := by dsimp only [M₂]; rw [hempty, Finset.prod_empty]
    rw [hM2_eq1, one_pow, isMultiplicative_sigma.1, Nat.factorization_one]
    simp only [zero_apply, Nat.zero_le]
  · have hq₀5 : 5 ≤ q₀ := by
      have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    set S₁ := (P.m.primeFactors.erase q₀).filter (fun r ↦ P.m.factorization r = 1)
    set S₂ := (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r)
    set M₁ := ∏ r ∈ S₁, r ^ (P.m.factorization r)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
    have hunion : S₁ ∪ S₂ = P.m.primeFactors.erase q₀ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hr
        have hr_m : r ∈ P.m.primeFactors := Finset.mem_of_mem_erase hr
        have hge1 : 1 ≤ P.m.factorization r :=
          ((Nat.prime_of_mem_primeFactors hr_m).dvd_iff_one_le_factorization hm_pos.ne').mp
            (Nat.dvd_of_mem_primeFactors hr_m)
        by_cases h1 : P.m.factorization r = 1
        · exact Or.inl ⟨hr, h1⟩
        · exact Or.inr ⟨hr, by omega⟩
    have hm_split : P.m = q₀ ^ (P.m.factorization q₀) * (M₁ * M₂) := by
      have hprod_m : ∏ r ∈ P.m.primeFactors, r ^ (P.m.factorization r) = P.m := by
        have h := Nat.prod_factorization_pow_eq_self hm_pos.ne'
        rwa [Finsupp.prod, Nat.support_factorization] at h
      conv_lhs => rw [← hprod_m, ← Finset.mul_prod_erase _ _ hq₀, ← hunion, Finset.prod_union hdisj]
    have hM₁_pos : 0 < M₁ := Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
    have hM₂_pos : 0 < M₂ := Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)).pos _
    have hcop_q_M₂ : Nat.Coprime (q₀ ^ (2 * P.m.factorization q₀)) (M₂ ^ 2) := by
      refine Nat.Coprime.pow _ 2 (Nat.Coprime.prod_right fun r hr ↦ ?_)
      have hr_er := (Finset.mem_filter.mp hr).1
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr_er)
      exact ((Nat.coprime_primes hq₀_pr hr_pr).mpr (Finset.ne_of_mem_erase hr_er).symm).pow_right _
    have hcop_M₁_M₂ : Nat.Coprime (M₁ ^ 2) (M₂ ^ 2) := by
      refine Nat.Coprime.pow 2 2 (Nat.Coprime.prod_left fun r hr ↦ Nat.Coprime.prod_right fun s hs ↦ ?_)
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hr).1)
      have hs_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hs).1)
      have hne : r ≠ s := fun h ↦ Finset.disjoint_left.mp hdisj hr (h ▸ hs)
      exact ((Nat.coprime_primes hr_pr hs_pr).mpr hne).pow _ _
    have hσM₂_lt : σ 1 (M₂ ^ 2) < 2 * M₂ ^ 2 := by
      have hn_eq : n = M₂ ^ 2 * (P.p * (q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2)) := by
        conv_lhs => rw [alpha_one_hn_eq_w7 P hα1]
        conv_lhs => rw [hm_split]
        calc
          P.p * (q₀ ^ P.m.factorization q₀ * (M₁ * M₂)) ^ 2
            = M₂ ^ 2 * (P.p * ((q₀ ^ P.m.factorization q₀) ^ 2 * M₁ ^ 2)) := by ring
          _ = M₂ ^ 2 * (P.p * (q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2)) := by
                rw [← pow_mul, mul_comm (P.m.factorization q₀) 2]
      have hd_dvd : M₂ ^ 2 ∣ n := ⟨P.p * (q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2), hn_eq⟩
      have hdiv_eq : n / M₂ ^ 2 = P.p * (q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2) := by
        conv_lhs => rw [hn_eq]
        exact Nat.mul_div_cancel_left _ (pow_pos hM₂_pos 2)
      have hcop_p_M₂ : Nat.Coprime P.p (M₂ ^ 2) := by
        have hM₂_dvd_m : M₂ ∣ P.m := by rw [hm_split]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
        exact (P.hcop.coprime_dvd_right hM₂_dvd_m).pow_right 2
      have hcop_nd : Nat.Coprime (M₂ ^ 2) (n / M₂ ^ 2) := by
        rw [hdiv_eq]
        exact hcop_p_M₂.symm.mul_right (hcop_q_M₂.symm.mul_right hcop_M₁_M₂.symm)
      have hproper : M₂ ^ 2 < n := by
        conv_rhs => rw [hn_eq]
        have hgt1 : 1 < P.p * (q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2) := by
          have hp2 := P.hp_prime.two_le
          have h1 : 1 ≤ q₀ ^ (2 * P.m.factorization q₀) * M₁ ^ 2 :=
            mul_pos (pow_pos hq₀_pr.pos _) (pow_pos hM₁_pos 2)
          exact lt_of_lt_of_le (by omega : 1 < P.p) (Nat.le_mul_of_pos_right P.p h1)
        exact lt_mul_of_one_lt_right (pow_pos hM₂_pos 2) hgt1
      exact sigma_one_coprime_proper_div_lt_two_mul_w7 hperf (pow_pos hM₂_pos 2) hd_dvd hcop_nd hproper
    have hM₂_le : M₂ ≤ (nonGeneratorExcess P q₀) ^ 2 := M2_le_K'_sq_w7 P hq₀
    have hg_pos : 0 < eulerGeneratorCofactor P q₀ :=
      (alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd).1
    have hpinch : (q₀ - 1) * (nonGeneratorExcess P q₀) ^ 2 < q₀ ^ 3 := by
      have h := (hng.2.2.2.1 hnot_lt).2
      have hle : (q₀ - 1) * 1 * (nonGeneratorExcess P q₀) ^ 2 ≤
          (q₀ - 1) * eulerGeneratorCofactor P q₀ * (nonGeneratorExcess P q₀) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg_pos)
      rw [mul_one] at hle
      exact lt_of_le_of_lt hle h
    have hσM₂_lt_q5 : σ 1 (M₂ ^ 2) < q₀ ^ 5 := by
      have hmul : (q₀ - 1) ^ 2 * σ 1 (M₂ ^ 2) < (q₀ - 1) ^ 2 * q₀ ^ 5 := by
        have h2q : 2 * q₀ < (q₀ - 1) ^ 2 := two_mul_lt_pred_sq_w7 hq₀5
        calc
          (q₀ - 1) ^ 2 * σ 1 (M₂ ^ 2)
            < (q₀ - 1) ^ 2 * (2 * M₂ ^ 2) := Nat.mul_lt_mul_of_pos_left hσM₂_lt (pow_pos (by omega) 2)
          _ ≤ (q₀ - 1) ^ 2 * (2 * ((nonGeneratorExcess P q₀) ^ 2) ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hM₂_le 2))
          _ = 2 * ((q₀ - 1) * (nonGeneratorExcess P q₀) ^ 2) ^ 2 := by ring
          _ < 2 * (q₀ ^ 3) ^ 2 :=
              Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpinch (by decide)) (by decide)
          _ = (2 * q₀) * q₀ ^ 5 := by ring
          _ < (q₀ - 1) ^ 2 * q₀ ^ 5 := Nat.mul_lt_mul_of_pos_right h2q (pow_pos hq₀_pr.pos 5)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hσM₂_pos : 0 < σ 1 (M₂ ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx)
        ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero 2 hM₂_pos.ne')⟩
    have hpow_lt : q₀ ^ ((σ 1 (M₂ ^ 2)).factorization q₀) < q₀ ^ 5 :=
      lt_of_le_of_lt (Nat.le_of_dvd hσM₂_pos (Nat.ordProj_dvd _ _)) hσM₂_lt_q5
    have hlt5 : (σ 1 (M₂ ^ 2)).factorization q₀ < 5 :=
      (Nat.pow_lt_pow_iff_right hq₀_pr.one_lt).mp hpow_lt
    omega

/-- **[Block 4 — Theorem 4.3 (`B-4`, Pure-`JRB` Bounded-`e₀` Explosion — ZERO `abc` Needed!)]**:
Under `JointRadicalBoundStmt` alone, for EVERY `E₀ ≥ 1` and `W ≥ 1`, there exist a fixed
nonzero polynomial family `Poly r` (`1 ≤ r ≤ Rmax`) and an effective threshold `N₀` such that
every odd perfect number `n > N₀` failing Exact Tier C (`n ≤ (radical n) ^ 2`) with an Euler
generator `q₀` of bounded exponent `e₀ ≤ E₀` (off `Poly r = 0`) satisfies:
- `W < omega n`;
- `(13 * W) / 38 - 3 < bigOmega (P.m / radical P.m)`;
- `3 ^ ((13 * W) / 38 - E₀ - 2) < K' < q₀` and `3 ^ ((13 * W) / 19 - 2 * E₀ - 4) < P.p`! -/
theorem jrb_tier_C_bounded_e0_omega_q0_p_explosion
    (hJ : JointRadicalBoundStmt) (E₀ W : ℕ) (hE₀ : 1 ≤ E₀) (hW : 1 ≤ W) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ < n → ∀ (P : OddPerfectParams n),
        n ≤ (radical n) ^ 2 →
        (∃ q₀ ∈ P.m.primeFactors,
          P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
          P.m.factorization q₀ ≤ E₀) →
        (W < omega n ∧
          ((13 * (W : ℝ)) / 38 - 3 < (bigOmega (P.m / radical P.m) : ℝ)) ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            (3 : ℝ) ^ ((13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2) < (nonGeneratorExcess P q₀ : ℝ) ∧
            (nonGeneratorExcess P q₀ : ℝ) < (q₀ : ℝ) ∧
            (3 : ℝ) ^ ((13 * (W : ℝ)) / 19 - 2 * (E₀ : ℝ) - 4) < (P.p : ℝ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  have _ := hE₀
  have _ := hW
  set δ : ℝ := 1 / (8 * (E₀ : ℝ) + 4 * (W : ℝ) + 4)
  have hδ : 0 < δ := by positivity
  obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, hvm⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  set A₁ : ℝ := max 1 A
  have hA₁_ge1 : (1 : ℝ) ≤ A₁ := le_max_left 1 A
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one hA₁_ge1
  set C' : ℝ := (2 * A₁ ^ (2 * E₀)) ^ 2 * A₁ ^ (2 * W)
  have hC'_pos : 0 < C' := by positivity
  set N₀ : ℕ := Nat.ceil (C' ^ 2)
  refine ⟨Rmax, Poly, N₀, hPoly_ne, fun n hodd hperf hn_gt P htierC hgen ↦ ?_⟩
  rcases hvm n hodd hperf P with ⟨_, hm_smooth⟩ | hpoly
  · left
    obtain ⟨q₀, hq₀, hp_dvd, he₀_le⟩ := hgen
    have hα1 : P.α = 1 := (odd_perfect_tier_C_unconditional_atlas hodd hperf P).2.2.2.2.2 htierC |>.1
    have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
    have hm_pos : 0 < P.m := m_pos_w7 P
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hq₀_odd : Odd q₀ := odd_of_dvd_odd_w7 (m_odd_w7 hodd P) (Nat.dvd_of_mem_primeFactors hq₀)
    have hq₀_ge3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; rcases hq₀_odd with ⟨t, ht⟩; omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hK2_le_p : (P.m / radical P.m) ^ 2 ≤ P.p :=
      alpha_one_K_sq_le_p_of_tier_C_w7 hperf P hα1 htierC
    -- Step 1: Prove `W < omega n`.
    have hW_lt : W < omega n := by
      by_contra hle_W
      have hω_le : omega n ≤ W := by omega
      have hωm_le : P.m.primeFactors.card ≤ W := by
        have h := (omega_and_radical_eq_of_params n P).2.2.1
        unfold omega at h hω_le
        omega
      -- Bound `P.p ≤ 2 * q₀ ^ (2 * E₀) ≤ 2 * A₁ ^ (2 * E₀) * n ^ (2 * E₀ * δ)`.
      have hp_le_nat : P.p ≤ 2 * q₀ ^ (2 * E₀) := by
        have hσ_lt : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) < 2 * q₀ ^ (2 * P.m.factorization q₀) := by
          have hgeom := one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * P.m.factorization q₀)
          have hmul : (q₀ - 1) * σ 1 (q₀ ^ (2 * P.m.factorization q₀)) <
              (q₀ - 1) * (2 * q₀ ^ (2 * P.m.factorization q₀)) := by
            have hq_le : q₀ ≤ 2 * (q₀ - 1) := by omega
            calc
              (q₀ - 1) * σ 1 (q₀ ^ (2 * P.m.factorization q₀))
                < q₀ ^ (2 * P.m.factorization q₀ + 1) := by omega
              _ = q₀ * q₀ ^ (2 * P.m.factorization q₀) := pow_succ' _ _
              _ ≤ (2 * (q₀ - 1)) * q₀ ^ (2 * P.m.factorization q₀) := Nat.mul_le_mul_right _ hq_le
              _ = (q₀ - 1) * (2 * q₀ ^ (2 * P.m.factorization q₀)) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hσ_pos : 0 < σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := by
          rw [sigma_one_apply]
          exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx)
            ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hq₀_pr.ne_zero)⟩
        have hp_le_σ : P.p ≤ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) := Nat.le_of_dvd hσ_pos hp_dvd
        have hpow_le : q₀ ^ (2 * P.m.factorization q₀) ≤ q₀ ^ (2 * E₀) :=
          Nat.pow_le_pow_right hq₀_pr.pos (by omega)
        omega
      have hq₀_smooth : (q₀ : ℝ) ≤ A₁ * (n : ℝ) ^ δ :=
        le_trans (hm_smooth q₀ hq₀)
          (mul_le_mul_of_nonneg_right (le_max_right 1 A) (Real.rpow_nonneg hn_pos_r.le δ))
      have hp_bound : (P.p : ℝ) ≤ (2 * A₁ ^ (2 * E₀)) * (n : ℝ) ^ (δ * (2 * E₀ : ℕ)) := by
        have h1 : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E₀) := by exact_mod_cast hp_le_nat
        calc
          (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E₀) := h1
          _ ≤ 2 * (A₁ * (n : ℝ) ^ δ) ^ (2 * E₀) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq₀_smooth _) (by positivity)
          _ = (2 * A₁ ^ (2 * E₀)) * ((n : ℝ) ^ δ) ^ (2 * E₀) := by rw [mul_pow]; ring
          _ = (2 * A₁ ^ (2 * E₀)) * (n : ℝ) ^ (δ * (2 * E₀ : ℕ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul hn_pos_r.le]
      -- Bound `radical P.m ≤ A₁ ^ W * n ^ (δ * W)`.
      have hrad_bound : (radical P.m : ℝ) ≤ A₁ ^ W * (n : ℝ) ^ (δ * (W : ℕ)) := by
        have hA₁n_ge1 : (1 : ℝ) ≤ A₁ * (n : ℝ) ^ δ := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn_ge1_r hδ.le
          nlinarith
        have hprod_le : (radical P.m : ℝ) ≤ (A₁ * (n : ℝ) ^ δ) ^ P.m.primeFactors.card := by
          unfold radical
          rw [Nat.cast_prod]
          calc
            ∏ r ∈ P.m.primeFactors, (r : ℝ)
              ≤ ∏ _r ∈ P.m.primeFactors, (A₁ * (n : ℝ) ^ δ) :=
                Finset.prod_le_prod₀ (fun r _ ↦ Nat.cast_nonneg r) fun r hr ↦
                  le_trans (hm_smooth r hr)
                    (mul_le_mul_of_nonneg_right (le_max_right 1 A) (Real.rpow_nonneg hn_pos_r.le δ))
            _ = (A₁ * (n : ℝ) ^ δ) ^ P.m.primeFactors.card := Finset.prod_const _
        calc
          (radical P.m : ℝ) ≤ (A₁ * (n : ℝ) ^ δ) ^ P.m.primeFactors.card := hprod_le
          _ ≤ (A₁ * (n : ℝ) ^ δ) ^ W := pow_le_pow_right₀ hA₁n_ge1 hωm_le
          _ = A₁ ^ W * ((n : ℝ) ^ δ) ^ W := mul_pow _ _ _
          _ = A₁ ^ W * (n : ℝ) ^ (δ * (W : ℕ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ δ), ← Real.rpow_mul hn_pos_r.le]
      -- Combine `n ≤ P.p ^ 2 * (radical P.m) ^ 2 ≤ C' * n ^ (1 / 2)` to get `n ≤ C' ^ 2`, contradicting `N₀ < n`.
      have hn_le_nat : n ≤ P.p ^ 2 * (radical P.m) ^ 2 := by
        obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
        have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
        have hn_eq : n = P.p * (P.m / radical P.m) ^ 2 * (radical P.m) ^ 2 := by
          conv_lhs => rw [alpha_one_hn_eq_w7 P hα1]
          conv_lhs => rw [← hKm]
          ring
        conv_lhs => rw [hn_eq]
        calc
          P.p * (P.m / radical P.m) ^ 2 * (radical P.m) ^ 2
            ≤ P.p * P.p * (radical P.m) ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left P.p hK2_le_p)
          _ = P.p ^ 2 * (radical P.m) ^ 2 := by ring
      have hexp_le : 2 * (δ * (2 * E₀ : ℕ)) + 2 * (δ * (W : ℕ)) ≤ (1 / 2 : ℝ) := by
        dsimp only [δ]
        have hden : (0 : ℝ) < 8 * (E₀ : ℝ) + 4 * (W : ℝ) + 4 := by positivity
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        linarith
      have hn_le_sqrt : (n : ℝ) ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have hnr : (n : ℝ) ≤ (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := by exact_mod_cast hn_le_nat
        calc
          (n : ℝ) ≤ (P.p : ℝ) ^ 2 * (radical P.m : ℝ) ^ 2 := hnr
          _ ≤ ((2 * A₁ ^ (2 * E₀)) * (n : ℝ) ^ (δ * (2 * E₀ : ℕ))) ^ 2 *
              (A₁ ^ W * (n : ℝ) ^ (δ * (W : ℕ))) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hp_bound 2)
                (pow_le_pow_left₀ (by positivity) hrad_bound 2) (by positivity) (by positivity)
          _ = ((2 * A₁ ^ (2 * E₀)) ^ 2 * (A₁ ^ W) ^ 2) *
              (((n : ℝ) ^ (δ * (2 * E₀ : ℕ))) ^ 2 * ((n : ℝ) ^ (δ * (W : ℕ))) ^ 2) := by ring
          _ = C' * ((n : ℝ) ^ (2 * (δ * (2 * E₀ : ℕ))) * (n : ℝ) ^ (2 * (δ * (W : ℕ)))) := by
              have hA : (A₁ ^ W) ^ 2 = A₁ ^ (2 * W) := by rw [← pow_mul, mul_comm]
              have h1 : ((n : ℝ) ^ (δ * (2 * E₀ : ℕ))) ^ 2 = (n : ℝ) ^ (2 * (δ * (2 * E₀ : ℕ))) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos_r.le, Nat.cast_ofNat, mul_comm]
              have h2 : ((n : ℝ) ^ (δ * (W : ℕ))) ^ 2 = (n : ℝ) ^ (2 * (δ * (W : ℕ))) := by
                rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos_r.le, Nat.cast_ofNat, mul_comm]
              dsimp only [C']
              rw [hA, h1, h2]
          _ = C' * (n : ℝ) ^ (2 * (δ * (2 * E₀ : ℕ)) + 2 * (δ * (W : ℕ))) := by
              rw [← Real.rpow_add hn_pos_r]
          _ ≤ C' * (n : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1_r hexp_le) hC'_pos.le
      have hn_sq_le : (n : ℝ) ^ 2 ≤ C' ^ 2 * (n : ℝ) := by
        calc
          (n : ℝ) ^ 2 ≤ (C' * (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hn_pos_r.le hn_le_sqrt 2
          _ = C' ^ 2 * ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
          _ = C' ^ 2 * (n : ℝ) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos_r.le]
              norm_num
      have hn_le_C2 : (n : ℝ) ≤ C' ^ 2 := by
        nlinarith
      have hC2_lt_n : C' ^ 2 < (n : ℝ) := by
        have h1 : C' ^ 2 ≤ (N₀ : ℝ) := Nat.le_ceil (C' ^ 2)
        have h2 : (N₀ : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
        linarith
      linarith
    -- Step 2: Deduce `Ω(K), K', q₀, P.p` lower bounds from `odd_perfect_bigOmega_ge_51_19`.
    have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
    obtain ⟨hbig_n, hω_n⟩ := alpha_one_bigOmega_K_of_bigOmega_w7 P hα1
    have h38K : 13 * W ≤ 64 + 38 * bigOmega (P.m / radical P.m) := by omega
    have hbigK_r : (13 * (W : ℝ)) / 38 - 3 < (bigOmega (P.m / radical P.m) : ℝ) := by
      have h38r : 13 * (W : ℝ) ≤ 64 + 38 * (bigOmega (P.m / radical P.m) : ℝ) := by exact_mod_cast h38K
      linarith
    have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
    set K' := nonGeneratorExcess P q₀
    have hK_eq : P.m / radical P.m = q₀ ^ (P.m.factorization q₀ - 1) * K' := hng.2.1
    have hK'_pos : 0 < K' := by
      obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
      have hK_pos : 0 < P.m / radical P.m := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
      by_contra h0
      have : K' = 0 := by omega
      rw [this, mul_zero] at hK_eq; omega
    have hbigK_split : bigOmega (P.m / radical P.m) = (P.m.factorization q₀ - 1) + bigOmega K' := by
      rw [hK_eq, bigOmega_mul_w7 (pow_ne_zero _ hq₀_pr.ne_zero) hK'_pos.ne',
        bigOmega_prime_pow_w7 hq₀_pr]
    have hbigK'_r : (13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2 < (bigOmega K' : ℝ) := by
      have hsplit_r : (bigOmega (P.m / radical P.m) : ℝ) =
          ((P.m.factorization q₀ - 1 : ℕ) : ℝ) + (bigOmega K' : ℝ) := by exact_mod_cast hbigK_split
      have hsub_le : ((P.m.factorization q₀ - 1 : ℕ) : ℝ) ≤ (E₀ : ℝ) - 1 := by
        have hnat : P.m.factorization q₀ - 1 ≤ E₀ - 1 := by omega
        have hr : ((P.m.factorization q₀ - 1 : ℕ) : ℝ) ≤ ((E₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hE₀, Nat.cast_one] at hr
      linarith
    have hK'_odd : Odd K' := by
      obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
      have hK_dvd : P.m / radical P.m ∣ P.m := ⟨radical P.m, (Nat.div_mul_cancel hrad_dvd).symm⟩
      have hK'_dvd : K' ∣ P.m := dvd_trans ⟨q₀ ^ (P.m.factorization q₀ - 1), by rw [hK_eq, mul_comm]⟩ hK_dvd
      exact odd_of_dvd_odd_w7 (m_odd_w7 hodd P) hK'_dvd
    have h3pow_K' : (3 : ℝ) ^ (bigOmega K' : ℝ) ≤ (K' : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast three_pow_bigOmega_le_of_odd_w7 hK'_odd
    have hK'_lb : (3 : ℝ) ^ ((13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2) < (K' : ℝ) :=
      lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) hbigK'_r) h3pow_K'
    have hK'_lt_q₀ : (K' : ℝ) < (q₀ : ℝ) := by exact_mod_cast (hng.2.2.2.1 hnot_lt).1
    have hp_lb : (3 : ℝ) ^ ((13 * (W : ℝ)) / 19 - 2 * (E₀ : ℝ) - 4) < (P.p : ℝ) := by
      have hK'_le_K : K' ≤ P.m / radical P.m := by
        rw [hK_eq]
        exact Nat.le_mul_of_pos_left K' (pow_pos hq₀_pr.pos _)
      have hK'2_le_p : (K' : ℝ) ^ 2 ≤ (P.p : ℝ) := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left hK'_le_K 2) hK2_le_p
      have hexp2 : (13 * (W : ℝ)) / 19 - 2 * (E₀ : ℝ) - 4 =
          ((13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2) * (2 : ℕ) := by push_cast; ring
      calc
        (3 : ℝ) ^ ((13 * (W : ℝ)) / 19 - 2 * (E₀ : ℝ) - 4)
          = ((3 : ℝ) ^ ((13 * (W : ℝ)) / 38 - (E₀ : ℝ) - 2)) ^ 2 := by
              rw [hexp2, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
        _ < (K' : ℝ) ^ 2 := pow_lt_pow_left₀ hK'_lb (by positivity) (by decide)
        _ ≤ (P.p : ℝ) := hK'2_le_p
    exact ⟨hW_lt, hbigK_r, q₀, hq₀, hp_dvd, hK'_lb, hK'_lt_q₀, hp_lb⟩
  · exact Or.inr hpoly

/-- **[Block 4 — Theorem 4.4 (`B-4`, Unified Crushed Exact Tier C Corridor Synthesis)]**:
Unifies Blocks 1–4 unconditionally (zero conjectures!) for EVERY Exact Tier C failure
(`n ≤ (radical n) ^ 2`) with `P.α = 1` and Euler generator `q₀ ∈ P.m.primeFactors`:
1. `(σ 1 (M₂ ^ 2)).factorization q₀ ≤ 4` always;
2. `¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2)` always;
3. Sharp mod-3 crushed trichotomy:
   - **Slice I (`q₀ = 3`)**: full unconditional repunit pinch (`IsOneRestrained n`, `K' = 1`,
     `6 ≤ e₃`, `r₀.Prime`, `g = 1`, `2 * P.p = 3 ^ r₀ - 1`, `4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1`,
     `Squarefree P.v`, `∀ ℓ prime ∣ P.s * P.v, ℓ % (2 * r₀) = 1`);
   - **Slice II (`q₀ % 3 = 1`)**: either `¬ (q₀ ∣ P.s * P.v ^ 2)` (`a = 0`) OR full `a = 1`
     reciprocity anatomy (`2 ≤ e₀`, `e₀ ≠ 4`, `r₀.Prime`, `4 ≤ m`, `g = m * q₀ - 1 ∣ Φ_{r₀}(m)`,
     `3 * K' ^ 2 < q₀`);
   - **Slice III (`q₀ % 3 = 2`)**: **completely crushed** to `P.m.factorization q₀ = 1 ∧ ¬ (q₀ ∣ P.s * P.v ^ 2)`! -/
theorem tier_C_crushed_corridor_unconditional_synthesis
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (htierC : n ≤ (radical n) ^ 2)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e₀ := P.m.factorization q₀
    let r₀ := 2 * e₀ + 1
    let M₂ := ∏ r ∈ (P.m.primeFactors.erase q₀).filter (fun r ↦ 2 ≤ P.m.factorization r),
      r ^ (P.m.factorization r)
    (σ 1 (M₂ ^ 2)).factorization q₀ ≤ 4 ∧
    ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) ∧
    ((q₀ = 3 ∧ IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1 ∧ 6 ≤ e₀ ∧ r₀.Prime ∧
        eulerGeneratorCofactor P 3 = 1 ∧ 2 * P.p = 3 ^ r₀ - 1 ∧
        4 * (P.s * P.v ^ 2) = 3 ^ r₀ + 1) ∨
      (q₀ % 3 = 1 ∧
        (¬ (q₀ ∣ P.s * P.v ^ 2) ∨
          (2 ≤ e₀ ∧ e₀ ≠ 4 ∧ r₀.Prime ∧ 3 * (nonGeneratorExcess P q₀) ^ 2 < q₀))) ∨
      (q₀ % 3 = 2 ∧ e₀ = 1 ∧ ¬ (q₀ ∣ P.s * P.v ^ 2))) := by
  intro e₀ r₀ M₂
  have hnot_lt : ¬ ((radical n) ^ 2 < n) := not_lt_of_ge htierC
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have he₀_ge1 : 1 ≤ e₀ :=
    (hq₀_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq₀)
  refine ⟨tier_C_v_q0_sigma_M2_le_four_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd,
    fun hsq ↦ hnot_lt (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd hsq),
    ?_⟩
  by_cases hq3 : q₀ = 3
  · left
    subst hq3
    obtain ⟨h1r, hK'1, _, he6, hrp, hg1, h2p, h4h, _, _, _⟩ :=
      tier_C_q0_three_repunit_pinch_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd
    exact ⟨rfl, h1r, hK'1, he6, hrp, hg1, h2p, h4h⟩
  · have hmod_ne0 : q₀ % 3 ≠ 0 := fun h0 ↦
      hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    by_cases hmod1 : q₀ % 3 = 1
    · right; left
      refine ⟨hmod1, ?_⟩
      by_cases ha1 : q₀ ∣ P.s * P.v ^ 2
      · right
        obtain ⟨_, he2, hne4, hrp, _, h3K2⟩ :=
          tier_C_a_eq_one_full_anatomy_unconditional hodd hperf P hα1 htierC hq₀ hp_dvd ha1
        exact ⟨he2, hne4, hrp, h3K2⟩
      · exact Or.inl ha1
    · right; right
      have hmod2 : q₀ % 3 = 2 := by omega
      have he1 : e₀ = 1 := by
        by_contra hne1
        exact hnot_lt (tier_C_q0_mod3_eq2_e0_ge_two_unconditional hodd hperf P hα1 hq₀ hp_dvd
          hmod2 (by omega))
      have hp2 : P.p ∣ σ 1 (q₀ ^ 2) := by
        have h := hp_dvd
        change P.p ∣ σ 1 (q₀ ^ (2 * e₀)) at h
        simpa only [he1, mul_one] using h
      exact ⟨hmod2, he1, tier_C_e0_one_not_q0_dvd_h_unconditional hodd hperf P hα1 hq₀ he1 hp2⟩

/-! ### Block 5 — Wall 1 Global Conditional `no_odd_perfect` Reductions, Multi-Layer Lock B Obstruction, & Anti-`IMP-12` Safeguards (`W1-5ab`, `W1-3b`, `W1-4abc`) -/

/-- **Self-Contained Odd Product-*abc* Conjecture (`SelfContainedOddProductABCStmt η C₀`)**:
Uniform product-*abc* bound restricted strictly to self-contained odd prime-power triples
`1 + (q_i - 1) * w_i = q_i ^ (a_i + 1)` with `Odd q_i`, `q_i.Prime`, pairwise distinct `q_i`,
`w_i = σ 1 (q_i ^ a_i)`, `rad(∏ w_i) ∣ 2 * ∏ q_i`, and global 2-adic cap `v₂(∏ w_i) ≤ 1`
(ruling out `n = 819`, Mersenne products, and smooth-shifted-primes CE-1..CE-4). -/
@[expose] def SelfContainedOddProductABCStmt (η C₀ : ℝ) : Prop :=
  0 < η ∧ 0 < C₀ ∧
  ∀ (S : Finset ℕ) (a : ℕ → ℕ),
    S.Nonempty →
    (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) →
    radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q →
    (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 →
    ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η) ≤
      C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)

/-- **Smoothness-Safe Uniform `JRB` (`SmoothnessSafeUniformJRBStmt C₁ ε`)**:
Uniform-in-rank product-*abc* with growth `exp(C₁ * |S| ^ (2 + ε))`, safely ABOVE the
`exp(Ω(k ^ (2 - o(1))))` lower bound forced by Smooth-Shifted-Primes (CE-1..CE-4). -/
@[expose] def SmoothnessSafeUniformJRBStmt (C₁ ε : ℝ) : Prop :=
  0 < C₁ ∧ 0 < ε ∧
  ∀ (S : Finset ℕ) (a : ℕ → ℕ),
    S.Nonempty →
    (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) →
    radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q →
    (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 →
    ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤
      Real.exp (C₁ * (S.card : ℝ) ^ (2 + ε)) *
        (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)

private theorem odd_perfect_selfContained_hyps_w7 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let S := n.primeFactors
    let a := fun q ↦ n.factorization q
    S.Nonempty ∧
    (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) ∧
    radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q ∧
    (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 ∧
    (∏ q ∈ S, q ^ (a q + 1)) = n * radical n ∧
    radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (radical n) ^ 2 := by
  intro S a
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hS_ne : S.Nonempty := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    exact Finset.card_pos.mp (by change 0 < n.primeFactors.card; unfold omega at h4; omega)
  have hall : ∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    exact ⟨hq_pr, odd_of_dvd_odd_w7 hodd hq_dvd,
      (hq_pr.dvd_iff_one_le_factorization hn0).mp hq_dvd⟩
  have hprod_σ : ∏ q ∈ S, σ 1 (q ^ a q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors_w7 hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2_not_mem : 2 ∉ S := by
    intro h2
    have h2_odd := (hall 2 h2).2.1
    exact (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr dvd_rfl)) h2_odd
  have hrad_2n : radical (2 * n) = 2 * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.prime_two.primeFactors, Finset.singleton_union,
      Finset.prod_insert h2_not_mem]
  have hrad_dvd : radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q := by
    rw [hprod_σ, hrad_2n]
    exact dvd_rfl
  have hv2_le : (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 ≤ 1 := by
    rw [hprod_σ, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2_not_mem
        ((Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_two, h⟩)), add_zero]
  have hprod_pow : ∏ q ∈ S, q ^ (a q + 1) = n * radical n := by
    have hfac : ∏ q ∈ S, q ^ a q = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rwa [Finsupp.prod, Nat.support_factorization] at h
    calc
      ∏ q ∈ S, q ^ (a q + 1) = ∏ q ∈ S, (q ^ a q * q) :=
        Finset.prod_congr rfl fun q _ ↦ pow_succ q (a q)
      _ = (∏ q ∈ S, q ^ a q) * (∏ q ∈ S, q) := Finset.prod_mul_distrib
      _ = n * radical n := by rw [hfac]; rfl
  -- Strict radical bound `radical (∏ (q - 1) * q * σ(q^{a_q})) < (radical n) ^ 2`.
  set A := ∏ q ∈ S, (q - 1)
  have hA_pos : 0 < A := Finset.prod_pos fun q hq ↦ by
    have := (hall q hq).1.two_le; omega
  have hrad_pos : 0 < radical n := (radical_dvd_self hn0).2
  have h2_dvd_A : 2 ∣ A := by
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have hq₁_odd := (hall q₁ hq₁).2.1
    have h2_q₁ : 2 ∣ q₁ - 1 := by rcases hq₁_odd with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact dvd_trans h2_q₁ (Finset.dvd_prod_of_mem (fun q ↦ q - 1) hq₁)
  have hprod_trip : ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) = A * radical n * (2 * n) := by
    calc
      ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)
        = (∏ q ∈ S, (q - 1) * q) * (∏ q ∈ S, σ 1 (q ^ a q)) := Finset.prod_mul_distrib
      _ = (∏ q ∈ S, (q - 1)) * (∏ q ∈ S, q) * (2 * n) := by
            rw [Finset.prod_mul_distrib, hprod_σ]
      _ = A * radical n * (2 * n) := rfl
  have hpf_sub : (A * radical n * (2 * n)).primeFactors ⊆ (A * radical n).primeFactors := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ A * radical n * (2 * n) := Nat.dvd_of_mem_primeFactors hr
    refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hA_pos.ne' hrad_pos.ne')).mpr ⟨hr_pr, ?_⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | h2n
    · exact h1
    · rcases hr_pr.dvd_mul.mp h2n with h2 | hn
      · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2
        rw [hr2]
        exact dvd_mul_of_dvd_left h2_dvd_A _
      · have hr_S : r ∈ S := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hr_pr, hn⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hr_S) A
  have hrad_le_Arad : radical (A * radical n * (2 * n)) ≤ A * radical n := by
    have h1 : radical (A * radical n * (2 * n)) ≤ radical (A * radical n) := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (Nat.le_of_dvd (mul_pos hA_pos hrad_pos)
      (radical_dvd_self (mul_ne_zero hA_pos.ne' hrad_pos.ne')).1)
  have hA_lt_rad : A < radical n := by
    change ∏ q ∈ S, (q - 1) < ∏ q ∈ S, q
    obtain ⟨q₁, hq₁⟩ := hS_ne
    have hq₁_gt : q₁ - 1 < q₁ := Nat.sub_lt (hall q₁ hq₁).1.pos one_pos
    rw [← Finset.mul_prod_erase S (fun q ↦ q - 1) hq₁, ← Finset.mul_prod_erase S (fun q ↦ q) hq₁]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₁, q :=
      Finset.prod_pos fun q hq ↦ (hall q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₁, (q - 1) ≤ ∏ q ∈ S.erase q₁, q :=
      Finset.prod_le_prod fun q _ ↦ Nat.sub_le q 1
    calc
      (q₁ - 1) * ∏ q ∈ S.erase q₁, (q - 1)
        ≤ (q₁ - 1) * ∏ q ∈ S.erase q₁, q := Nat.mul_le_mul_left _ hrest_le
      _ < q₁ * ∏ q ∈ S.erase q₁, q := Nat.mul_lt_mul_of_pos_right hq₁_gt hrest_pos
  have hrad_strict : radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (radical n) ^ 2 := by
    rw [hprod_trip, sq]
    exact lt_of_le_of_lt hrad_le_Arad (Nat.mul_lt_mul_of_pos_right hA_lt_rad hrad_pos)
  exact ⟨hS_ne, hall, hrad_dvd, hv2_le, hprod_pow, hrad_strict⟩

private theorem odd_perfect_pow35_lt_of_product_abc_nine_tenths_w7
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) {C : ℝ} (hC_pos : 0 < C)
    (hbound : ((∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) : ℕ) : ℝ) ^ (9 / 10 : ℝ) ≤
      C * (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ)) :
    (n : ℝ) ^ 35 < C ^ 144 := by
  obtain ⟨_, _, _, _, hprod_pow, hrad_strict⟩ := odd_perfect_selfContained_hyps_w7 hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by
    exact_mod_cast (radical_dvd_self hperf.2.ne').2
  have hrad_strict_r :
      (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ) <
      (radical n : ℝ) ^ 2 := by exact_mod_cast hrad_strict
  rw [hprod_pow, Nat.cast_mul] at hbound
  have hstrict : ((n : ℝ) * (radical n : ℝ)) ^ (9 / 10 : ℝ) < C * (radical n : ℝ) ^ 2 :=
    lt_of_le_of_lt hbound (mul_lt_mul_of_pos_left hrad_strict_r hC_pos)
  have hpow10 : ((n : ℝ) * (radical n : ℝ)) ^ 9 < C ^ 10 * (radical n : ℝ) ^ 20 := by
    have h1 : (((n : ℝ) * (radical n : ℝ)) ^ (9 / 10 : ℝ)) ^ 10 <
        (C * (radical n : ℝ) ^ 2) ^ 10 :=
      pow_lt_pow_left₀ hstrict (by positivity) (by decide)
    have hlhs : (((n : ℝ) * (radical n : ℝ)) ^ (9 / 10 : ℝ)) ^ 10 =
        ((n : ℝ) * (radical n : ℝ)) ^ 9 := by
      rw [← Real.rpow_natCast (((n : ℝ) * (radical n : ℝ)) ^ _),
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hrhs : (C * (radical n : ℝ) ^ 2) ^ 10 = C ^ 10 * (radical n : ℝ) ^ 20 := by ring
    rwa [hlhs, hrhs] at h1
  have hn9 : (n : ℝ) ^ 9 < C ^ 10 * (radical n : ℝ) ^ 11 := by
    have hmul : (n : ℝ) ^ 9 * (radical n : ℝ) ^ 9 <
        (C ^ 10 * (radical n : ℝ) ^ 11) * (radical n : ℝ) ^ 9 := by
      calc
        (n : ℝ) ^ 9 * (radical n : ℝ) ^ 9
          = ((n : ℝ) * (radical n : ℝ)) ^ 9 := (mul_pow _ _ _).symm
        _ < C ^ 10 * (radical n : ℝ) ^ 20 := hpow10
        _ = (C ^ 10 * (radical n : ℝ) ^ 11) * (radical n : ℝ) ^ 9 := by ring
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hrad72 : (radical n : ℝ) ^ 72 < (n : ℝ) ^ 43 := by
    exact_mod_cast odd_perfect_radical_pow_72_lt_pow_43 n hodd hperf
  have hpow72 : (n : ℝ) ^ 648 < C ^ 720 * (n : ℝ) ^ 473 := by
    have h1 : ((n : ℝ) ^ 9) ^ 72 < (C ^ 10 * (radical n : ℝ) ^ 11) ^ 72 :=
      pow_lt_pow_left₀ hn9 (by positivity) (by decide)
    calc
      (n : ℝ) ^ 648 = ((n : ℝ) ^ 9) ^ 72 := by ring
      _ < (C ^ 10 * (radical n : ℝ) ^ 11) ^ 72 := h1
      _ = C ^ 720 * ((radical n : ℝ) ^ 72) ^ 11 := by ring
      _ < C ^ 720 * ((n : ℝ) ^ 43) ^ 11 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hrad72 (by positivity) (by decide)) (by positivity)
      _ = C ^ 720 * (n : ℝ) ^ 473 := by ring
  have hn175 : (n : ℝ) ^ 175 < C ^ 720 := by
    have hmul : (n : ℝ) ^ 175 * (n : ℝ) ^ 473 < C ^ 720 * (n : ℝ) ^ 473 := by
      have : (n : ℝ) ^ 175 * (n : ℝ) ^ 473 = (n : ℝ) ^ 648 := by ring
      rwa [this]
    exact lt_of_mul_lt_mul_right hmul (by positivity)
  have hpow5 : ((n : ℝ) ^ 35) ^ 5 < (C ^ 144) ^ 5 := by
    have h1 : ((n : ℝ) ^ 35) ^ 5 = (n : ℝ) ^ 175 := by ring
    have h2 : (C ^ 144) ^ 5 = C ^ 720 := by ring
    rwa [h1, h2]
  by_contra hle
  push Not at hle
  have h5le : (C ^ 144) ^ 5 ≤ ((n : ℝ) ^ 35) ^ 5 := pow_le_pow_left₀ (by positivity) hle 5
  linarith

/-- **[Block 5 — Theorem 5.2 (`W1-5a`, Moonshot Global Conditional `no_odd_perfect` Reduction)]**:
Under `SelfContainedOddProductABCStmt (1 / 10) C₀` (coupled with our unconditional `43/72`
radical record `odd_perfect_radical_pow_72_lt_pow_43`):
1. Every odd perfect number satisfies `(n : ℝ) ^ 35 < C₀ ^ 144`;
2. `{n : ℕ | Odd n ∧ Nat.Perfect n}` is FINITE;
3. Whenever `C₀ ≤ 10 ^ 534`, combined with `OchemRaoUpdatedLowerBoundStmt` (`n > 10 ^ 2200`),
   NO odd perfect number exists (`∀ n, Odd n → Nat.Perfect n → False`)! -/
theorem odd_perfect_bounded_and_no_odd_perfect_of_selfContainedOddProductABC
    {C₀ : ℝ} (hSC : SelfContainedOddProductABCStmt (1 / 10) C₀) :
    (∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ 35 < C₀ ^ 144) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite ∧
    (C₀ ≤ (10 : ℝ) ^ 534 → OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → False) := by
  obtain ⟨_, hC₀_pos, hABC⟩ := hSC
  have hbound_all : ∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ 35 < C₀ ^ 144 := by
    intro n hodd hperf
    obtain ⟨hS_ne, hall, hrad_dvd, hv2_le, _, _⟩ := odd_perfect_selfContained_hyps_w7 hodd hperf
    have h910 := hABC n.primeFactors (fun q ↦ n.factorization q) hS_ne hall hrad_dvd hv2_le
    have h19 : (1 - 1 / 10 : ℝ) = 9 / 10 := by norm_num
    rw [h19] at h910
    exact odd_perfect_pow35_lt_of_product_abc_nine_tenths_w7 hodd hperf hC₀_pos h910
  have hfin : {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite := by
    refine (Set.finite_lt_nat (Nat.ceil (C₀ ^ 144) + 1)).subset fun n ⟨hodd, hperf⟩ ↦ ?_
    have h35 := hbound_all n hodd hperf
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hn_le_35 : (n : ℝ) ≤ (n : ℝ) ^ 35 := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 35 := pow_le_pow_right₀ hn_ge1 (by decide)
    have hn_lt : (n : ℝ) < (Nat.ceil (C₀ ^ 144) + 1 : ℕ) := by
      have hceil : C₀ ^ 144 ≤ (Nat.ceil (C₀ ^ 144) : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    exact_mod_cast hn_lt
  have hno_opn : C₀ ≤ (10 : ℝ) ^ 534 → OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
    intro hC_le hORu n hodd hperf
    have h35 := hbound_all n hodd hperf
    have hn2200 : (10 : ℝ) ^ 2200 < (n : ℝ) := by exact_mod_cast (hORu n hodd hperf).1
    have h1 : (10 : ℝ) ^ 77000 < (n : ℝ) ^ 35 := by
      have hpow := pow_lt_pow_left₀ hn2200 (by positivity) (by decide : 35 ≠ 0)
      have heq : ((10 : ℝ) ^ 2200) ^ 35 = (10 : ℝ) ^ 77000 := by
        rw [← pow_mul]
      rwa [heq] at hpow
    have h2 : C₀ ^ 144 ≤ (10 : ℝ) ^ 76896 := by
      have hpow := pow_le_pow_left₀ hC₀_pos.le hC_le 144
      have heq : ((10 : ℝ) ^ 534) ^ 144 = (10 : ℝ) ^ 76896 := by
        rw [← pow_mul]
      rwa [heq] at hpow
    have h3 : (10 : ℝ) ^ 76896 < (10 : ℝ) ^ 77000 :=
      pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 10) (by decide : 76896 < 77000)
    exact absurd (lt_trans (lt_trans h1 h35) (lt_of_le_of_lt h2 h3)) (lt_irrefl _)
  exact ⟨hbound_all, hfin, hno_opn⟩

/-- **[Block 5 — Theorem 5.3 (`W1-5b`, Smoothness-Safe Uniform `JRB` Log-Size Bound)]**:
Under `SmoothnessSafeUniformJRBStmt C₁ ε` (strictly above the CE-1..CE-4 `exp(Ω(k^(2-o(1))))`
obstruction barrier!), every odd perfect number satisfies
`Real.log (n : ℝ) < (144 / 35 : ℝ) * C₁ * (omega n : ℝ) ^ (2 + ε)`. -/
theorem odd_perfect_log_lt_omega_sq_of_smoothnessSafeUniformJRB
    {C₁ ε : ℝ} (hSS : SmoothnessSafeUniformJRBStmt C₁ ε)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    Real.log (n : ℝ) < (144 / 35 : ℝ) * C₁ * (omega n : ℝ) ^ (2 + ε) := by
  obtain ⟨_, _, hJ⟩ := hSS
  obtain ⟨hS_ne, hall, hrad_dvd, hv2_le, _, _⟩ := odd_perfect_selfContained_hyps_w7 hodd hperf
  have hbound := hJ n.primeFactors (fun q ↦ n.factorization q) hS_ne hall hrad_dvd hv2_le
  have h35 := odd_perfect_pow35_lt_of_product_abc_nine_tenths_w7 hodd hperf (Real.exp_pos _) hbound
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hlog := Real.log_lt_log (pow_pos hn_pos 35) h35
  rw [Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  change (35 : ℝ) * Real.log (n : ℝ) < (144 : ℝ) * (C₁ * (omega n : ℝ) ^ (2 + ε)) at hlog
  linarith

/-! #### Pure-`ℕ` Helpers for Multi-Layer Lock B Factorial-Root Obstruction (`W1-3b`) -/

private theorem sq_half_add_factorial_le_mul_factorial_w7 (x y : ℕ) :
    ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial := by
  suffices h : ∀ d x y : ℕ, x ≤ y → y - x = d →
      ((x + y) / 2).factorial ^ 2 ≤ x.factorial * y.factorial by
    rcases le_total x y with hxy | hyx
    · exact h (y - x) x y hxy rfl
    · rw [add_comm x y, mul_comm x.factorial y.factorial]
      exact h (x - y) y x hyx rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro x y hxy hd
    match d with
    | 0 =>
      have heq : x = y := by omega
      subst heq
      have hhalf : (x + x) / 2 = x := by omega
      rw [hhalf, sq]
    | 1 =>
      have hy : y = x + 1 := by omega
      subst hy
      have hhalf : (x + (x + 1)) / 2 = x := by omega
      rw [hhalf, sq]
      exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    | t + 2 =>
      have hx1_le : x + 1 ≤ y - 1 := by omega
      have hsub_eq : (y - 1) - (x + 1) = t := by omega
      have hsum_eq : (x + 1) + (y - 1) = x + y := by omega
      have hih := ih t (by omega) (x + 1) (y - 1) hx1_le hsub_eq
      rw [hsum_eq] at hih
      have hstep : (x + 1).factorial * (y - 1).factorial ≤ x.factorial * y.factorial := by
        have hy_eq : y = (y - 1) + 1 := by omega
        calc
          (x + 1).factorial * (y - 1).factorial
            = (x + 1) * x.factorial * (y - 1).factorial := by rw [Nat.factorial_succ]
          _ = (x + 1) * (x.factorial * (y - 1).factorial) := by ring
          _ ≤ y * (x.factorial * (y - 1).factorial) := Nat.mul_le_mul_right _ (by omega)
          _ = x.factorial * (y * (y - 1).factorial) := by ring
          _ = x.factorial * y.factorial := by
              conv_rhs => rw [hy_eq, Nat.factorial_succ, ← hy_eq]
      exact le_trans hih hstep

private theorem finset_spaced_max_ge_w7 {a M : ℕ} :
    ∀ (k : ℕ) (C : Finset ℕ) (hne : C.Nonempty), C.card = k + 1 →
      (∀ q ∈ C, a ≤ q) →
      (∀ q₁ ∈ C, ∀ q₂ ∈ C, q₁ < q₂ → q₁ + 2 * M ≤ q₂) →
      a + k * (2 * M) ≤ C.max' hne := by
  intro k
  induction k with
  | zero =>
    intro C hne _ hge _
    simpa only [zero_mul, add_zero] using hge (C.max' hne) (Finset.max'_mem C hne)
  | succ k ih =>
    intro C hne hcard hge hsp
    set qmax := C.max' hne
    have hqmax_mem : qmax ∈ C := Finset.max'_mem C hne
    set C' := C.erase qmax
    have hC'_card : C'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
    have hC'_ne : C'.Nonempty := Finset.card_pos.mp (by omega)
    set q' := C'.max' hC'_ne
    have hq'_mem' : q' ∈ C' := Finset.max'_mem C' hC'_ne
    have hq'_mem : q' ∈ C := Finset.mem_of_mem_erase hq'_mem'
    have hq'_lt : q' < qmax :=
      lt_of_le_of_ne (Finset.le_max' C q' hq'_mem) (Finset.ne_of_mem_erase hq'_mem')
    have hih := ih C' hC'_ne hC'_card
      (fun q hq ↦ hge q (Finset.mem_of_mem_erase hq))
      (fun q₁ hq₁ q₂ hq₂ hlt ↦
        hsp q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) hlt)
    have hgap : q' + 2 * M ≤ qmax := hsp q' hq'_mem qmax hqmax_mem hq'_lt
    calc
      a + (k + 1) * (2 * M) = (a + k * (2 * M)) + 2 * M := by ring
      _ ≤ q' + 2 * M := Nat.add_le_add_right hih (2 * M)
      _ ≤ qmax := hgap

private theorem finset_spaced_prod_lb_w7 {a M : ℕ} (ha : 1 ≤ a) :
    ∀ (k : ℕ) (C : Finset ℕ), C.card = k + 1 →
      (∀ q ∈ C, a ≤ q) →
      (∀ q₁ ∈ C, ∀ q₂ ∈ C, q₁ < q₂ → q₁ + 2 * M ≤ q₂) →
      a * (2 * M) ^ k * k.factorial ≤ ∏ q ∈ C, q ∧
      (1 ≤ k → a * (2 * M) ^ k * k.factorial < ∏ q ∈ C, q) := by
  intro k
  induction k with
  | zero =>
    intro C hcard hge _
    refine ⟨?_, fun h ↦ by omega⟩
    obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
    simpa only [pow_zero, mul_one, Nat.factorial_zero, Finset.prod_singleton] using
      hge q (Finset.mem_singleton_self q)
  | succ k ih =>
    intro C hcard hge hsp
    have hne : C.Nonempty := Finset.card_pos.mp (by omega)
    set qmax := C.max' hne
    have hqmax_mem : qmax ∈ C := Finset.max'_mem C hne
    set C' := C.erase qmax
    have hC'_card : C'.card = k + 1 := by
      rw [Finset.card_erase_of_mem hqmax_mem, hcard]; omega
    have hih := (ih C' hC'_card
      (fun q hq ↦ hge q (Finset.mem_of_mem_erase hq))
      (fun q₁ hq₁ q₂ hq₂ hlt ↦
        hsp q₁ (Finset.mem_of_mem_erase hq₁) q₂ (Finset.mem_of_mem_erase hq₂) hlt)).1
    have hmax_ge : a + (k + 1) * (2 * M) ≤ qmax :=
      finset_spaced_max_ge_w7 (k + 1) C hne hcard hge hsp
    have hmax_gt : (k + 1) * (2 * M) < qmax := by omega
    have hC'_pos : 0 < ∏ q ∈ C', q := Finset.prod_pos fun q hq ↦ by
      have := hge q (Finset.mem_of_mem_erase hq); omega
    have hstrict : a * (2 * M) ^ (k + 1) * (k + 1).factorial < ∏ q ∈ C, q := by
      rw [← Finset.mul_prod_erase C (fun q ↦ q) hqmax_mem]
      calc
        a * (2 * M) ^ (k + 1) * (k + 1).factorial
          = ((k + 1) * (2 * M)) * (a * (2 * M) ^ k * k.factorial) := by
              rw [pow_succ, Nat.factorial_succ]; ring
        _ ≤ ((k + 1) * (2 * M)) * (∏ q ∈ C', q) := Nat.mul_le_mul_left _ hih
        _ < qmax * (∏ q ∈ C', q) := Nat.mul_lt_mul_of_pos_right hmax_gt hC'_pos
    exact ⟨le_of_lt hstrict, fun _ ↦ hstrict⟩

private theorem finset_prod_lt_prod_of_nonempty_w7 {ι : Type*} [DecidableEq ι]
    {S : Finset ι} {f g : ι → ℕ} (hne : S.Nonempty)
    (hpos : ∀ i ∈ S, 0 < f i) (hlt : ∀ i ∈ S, f i < g i) :
    ∏ i ∈ S, f i < ∏ i ∈ S, g i := by
  obtain ⟨a, ha⟩ := hne
  rw [← Finset.mul_prod_erase S f ha, ← Finset.mul_prod_erase S g ha]
  have hrest_le : ∏ i ∈ S.erase a, f i ≤ ∏ i ∈ S.erase a, g i :=
    Finset.prod_le_prod fun i hi ↦ le_of_lt (hlt i (Finset.mem_of_mem_erase hi))
  have hrest_pos : 0 < ∏ i ∈ S.erase a, g i :=
    Finset.prod_pos fun i hi ↦ lt_trans (hpos i (Finset.mem_of_mem_erase hi))
      (hlt i (Finset.mem_of_mem_erase hi))
  calc
    f a * ∏ i ∈ S.erase a, f i
      ≤ f a * ∏ i ∈ S.erase a, g i := Nat.mul_le_mul_left _ hrest_le
    _ < g a * ∏ i ∈ S.erase a, g i := Nat.mul_lt_mul_of_pos_right (hlt a ha) hrest_pos

/-- Per-layer factorial-root obstruction for a single prime-power modulus `M = p ^ v`
(`p ≥ 5` prime, `v ≥ 1`): any nonempty finite set `A` of odd positive integers satisfying
`p ^ v ∣ q ^ 2 + q + 1` splits into at most 2 residue classes mod `p ^ v` (`a` and `M - 1 - a`
with `a * (M - 1 - a) > M`), forcing
`4 ^ A.card * ((A.card - 2) / 2)! ^ 4 * M ^ (2 * A.card) < 16 * (∏ q ∈ A, q) ^ 2 * M ^ 2`! -/
private theorem lockB_single_layer_root_obstruction_w7 {p v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hv : 1 ≤ v) {A : Finset ℕ} (hne : A.Nonempty)
    (hodd : ∀ q ∈ A, Odd q) (hdvd : ∀ q ∈ A, p ^ v ∣ q ^ 2 + q + 1) :
    4 ^ A.card * ((A.card - 2) / 2).factorial ^ 4 * (p ^ v) ^ (2 * A.card) <
      16 * (∏ q ∈ A, q) ^ 2 * (p ^ v) ^ 2 := by
  set M := p ^ v
  have hM_ge5 : 5 ≤ M := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv
  have hM_pos : 0 < M := by omega
  have hM_odd : Odd M := (hp.odd_of_ne_two (by omega)).pow
  -- Pick a reference element `q₀ ∈ A` and define the two residue classes `a` and `b = M - 1 - a`.
  obtain ⟨q₀, hq₀⟩ := hne
  set a := q₀ % M
  have ha_lt : a < M := Nat.mod_lt q₀ hM_pos
  have ha_dvd : M ∣ a ^ 2 + a + 1 := by
    have hq₀_d := hdvd q₀ hq₀
    have hmod_eq : (a ^ 2 + a + 1) % M = (q₀ ^ 2 + q₀ + 1) % M := by
      dsimp only [a]
      simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
    exact Nat.dvd_of_mod_eq_zero (hmod_eq.trans (Nat.mod_eq_zero_of_dvd hq₀_d))
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at ha_dvd
    have := Nat.le_of_dvd (by decide) ha_dvd
    omega
  have ha_le : a ≤ M - 2 := by
    by_contra hgt
    have haM1 : a = M - 1 := by omega
    have h1 : M ∣ (M - 1) ^ 2 + (M - 1) + 1 := haM1 ▸ ha_dvd
    have heq : (M - 1) ^ 2 + (M - 1) + 1 = M * (M - 1) + 1 := by
      zify [show 1 ≤ M by omega]; ring
    rw [heq] at h1
    have hM1 : M ∣ 1 := (Nat.dvd_add_right (dvd_mul_right M (M - 1))).mp h1
    have := Nat.le_of_dvd (by decide) hM1
    omega
  set b := M - 1 - a
  have hb_pos : 1 ≤ b := by omega
  have hab_sum : a + b = M - 1 := by omega
  -- Key product lower bound `M < a * b`.
  have hab_gt_M : M < a * b := by
    obtain ⟨k, hk⟩ := ha_dvd
    have hrel : a * b + k * M = a * M + 1 := by
      have h1 : a ^ 2 + a + 1 = k * M := by linarith
      have h2 : a + b + 1 = M := by omega
      calc
        a * b + k * M = a * b + (a ^ 2 + a + 1) := by rw [← h1]
        _ = a * (a + b + 1) + 1 := by ring
        _ = a * M + 1 := by rw [h2]
    have hk_lt_a : k < a := by
      by_contra hge
      have h1 : a * M ≤ k * M := Nat.mul_le_mul_right M (by omega)
      have hab_le1 : a * b ≤ 1 := by omega
      have ha1 : a = 1 := by nlinarith
      have hb1 : b = 1 := by nlinarith
      omega
    have h1 : 1 ≤ a - k := by omega
    have hab_eq : a * b = (a - k) * M + 1 := by
      have : (a - k) * M + k * M = a * M := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hk_lt_a)]
      omega
    have hle : M ≤ (a - k) * M := by simpa only [one_mul] using Nat.mul_le_mul_right M h1
    omega
  -- Prove `a ≠ b` and every `q ∈ A` satisfies `q % M = a ∨ q % M = b`.
  have hp_ndvd_2a1 : ¬ (p ∣ 2 * a + 1) := by
    intro hd
    have h4 : 4 * (a ^ 2 + a + 1) = (2 * a + 1) ^ 2 + 3 := by ring
    have hp_dvd_lhs : p ∣ 4 * (a ^ 2 + a + 1) :=
      dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self p (by omega)) ha_dvd) 4
    rw [h4] at hp_dvd_lhs
    have hp_dvd3 : p ∣ 3 := (Nat.dvd_add_right (dvd_pow hd (by decide))).mp hp_dvd_lhs
    have := Nat.le_of_dvd (by decide) hp_dvd3
    omega
  have hab_ne : a ≠ b := by
    intro h
    have h2a1 : 2 * a + 1 = M := by omega
    exact hp_ndvd_2a1 (h2a1 ▸ dvd_pow_self p (by omega))
  have hall_two : ∀ q ∈ A, q % M = a ∨ q % M = b := by
    intro q hq
    set x := q % M
    have hx_lt : x < M := Nat.mod_lt q hM_pos
    have hx_dvd : M ∣ x ^ 2 + x + 1 := by
      have hmod_eq : (x ^ 2 + x + 1) % M = (q ^ 2 + q + 1) % M := by
        dsimp only [x]
        simp only [Nat.add_mod, Nat.pow_mod, Nat.mod_mod]
      exact Nat.dvd_of_mod_eq_zero (hmod_eq.trans (Nat.mod_eq_zero_of_dvd (hdvd q hq)))
    have hprod_dvd : (M : ℤ) ∣ ((x : ℤ) - (a : ℤ)) * ((x : ℤ) + (a : ℤ) + 1) := by
      have h1 : (M : ℤ) ∣ ((x : ℤ) ^ 2 + (x : ℤ) + 1) := by exact_mod_cast hx_dvd
      have h2 : (M : ℤ) ∣ ((a : ℤ) ^ 2 + (a : ℤ) + 1) := by exact_mod_cast ha_dvd
      have hdiff : ((x : ℤ) - (a : ℤ)) * ((x : ℤ) + (a : ℤ) + 1) =
          ((x : ℤ) ^ 2 + (x : ℤ) + 1) - ((a : ℤ) ^ 2 + (a : ℤ) + 1) := by ring
      rw [hdiff]
      exact dvd_sub h1 h2
    -- `p` cannot divide both `(x - a)` and `(x + a + 1)` because their difference is `2 * a + 1`.
    by_cases hp_xa : (p : ℤ) ∣ (x : ℤ) - (a : ℤ)
    · have hp_ndvd_sum : ¬ ((p : ℤ) ∣ (x : ℤ) + (a : ℤ) + 1) := by
        intro hsum
        have h2a : (p : ℤ) ∣ ((2 * a + 1 : ℕ) : ℤ) := by
          have : ((2 * a + 1 : ℕ) : ℤ) = ((x : ℤ) + (a : ℤ) + 1) - ((x : ℤ) - (a : ℤ)) := by
            push_cast; ring
          rw [this]
          exact dvd_sub hsum hp_xa
        exact hp_ndvd_2a1 (Int.ofNat_dvd.mp h2a)
      have hcop : IsCoprime ((p : ℤ) ^ v) ((x : ℤ) + (a : ℤ) + 1) := by
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hp_int.coprime_iff_not_dvd.mpr hp_ndvd_sum).pow_left
      have hM_dvd_diff : (M : ℤ) ∣ (x : ℤ) - (a : ℤ) := by
        have hM_cast : (M : ℤ) = (p : ℤ) ^ v := by dsimp only [M]; push_cast; rfl
        rw [hM_cast] at hprod_dvd ⊢
        exact hcop.dvd_of_dvd_mul_right hprod_dvd
      left
      obtain ⟨k, hk⟩ := hM_dvd_diff
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      have : (x : ℤ) = (a : ℤ) := by linarith
      exact_mod_cast this
    · have hcop : IsCoprime ((p : ℤ) ^ v) ((x : ℤ) - (a : ℤ)) := by
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        exact (hp_int.coprime_iff_not_dvd.mpr hp_xa).pow_left
      have hM_dvd_sum : (M : ℤ) ∣ (x : ℤ) + (a : ℤ) + 1 := by
        have hM_cast : (M : ℤ) = (p : ℤ) ^ v := by dsimp only [M]; push_cast; rfl
        rw [hM_cast] at hprod_dvd ⊢
        exact hcop.dvd_of_dvd_mul_left hprod_dvd
      right
      obtain ⟨k, hk⟩ := hM_dvd_sum
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      have hx_eq : x + a + 1 = M := by exact_mod_cast hk
      omega
  -- Split `A` into `C₁` (`q % M = a`) and `C₂` (`q % M = b`).
  set C₁ := A.filter (fun q ↦ q % M = a)
  set C₂ := A.filter (fun q ↦ q % M = b)
  have hdisj : Disjoint C₁ C₂ := by
    rw [Finset.disjoint_filter]
    intro q _ h1 h2; exact hab_ne (h1.symm.trans h2)
  have hunion : C₁ ∪ C₂ = A := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, C₁, C₂]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hq
      rcases hall_two q hq with h1 | h2
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h2⟩
  have hcard_eq : C₁.card + C₂.card = A.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hprod_eq : (∏ q ∈ C₁, q) * (∏ q ∈ C₂, q) = ∏ q ∈ A, q := by
    rw [← Finset.prod_union hdisj, hunion]
  -- Spacing property: odd numbers in the same mod-`M` class differ by at least `2 * M`.
  have hspacing : ∀ (r₀ : ℕ) (C : Finset ℕ), C ⊆ A → (∀ q ∈ C, q % M = r₀) →
      (∀ q ∈ C, r₀ ≤ q) ∧ (∀ q₁ ∈ C, ∀ q₂ ∈ C, q₁ < q₂ → q₁ + 2 * M ≤ q₂) := by
    intro r₀ C hCA hmod
    refine ⟨fun q hq ↦ by rw [← hmod q hq]; exact Nat.mod_le q M, fun q₁ hq₁ q₂ hq₂ hlt ↦ ?_⟩
    have hM_dvd : M ∣ q₂ - q₁ := by
      have h1 := Nat.div_add_mod q₁ M
      have h2 := Nat.div_add_mod q₂ M
      rw [hmod q₁ hq₁] at h1
      rw [hmod q₂ hq₂] at h2
      refine ⟨q₂ / M - q₁ / M, ?_⟩
      have hdiv_le : q₁ / M ≤ q₂ / M := Nat.div_le_div_right (le_of_lt hlt)
      rw [Nat.mul_sub_left_distrib]
      omega
    have h2_dvd : 2 ∣ q₂ - q₁ := by
      rcases hodd q₁ (hCA hq₁) with ⟨k₁, hk₁⟩
      rcases hodd q₂ (hCA hq₂) with ⟨k₂, hk₂⟩
      exact ⟨k₂ - k₁, by omega⟩
    have hcop2M : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_even_iff_odd.mpr hM_odd ∘ even_iff_two_dvd.mpr)
    have h2M_dvd : 2 * M ∣ q₂ - q₁ := hcop2M.mul_dvd_of_dvd_of_dvd h2_dvd hM_dvd
    have hle := Nat.le_of_dvd (by omega) h2M_dvd
    omega
  -- Dispatch `A.card = 1` vs `2 ≤ A.card`.
  by_cases hcard1 : A.card = 1
  · rw [hcard1]
    have hprod_pos : 0 < ∏ q ∈ A, q :=
      Finset.prod_pos fun q hq ↦ by rcases hodd q hq with ⟨t, ht⟩; omega
    have hsq_pos : 1 ≤ (∏ q ∈ A, q) ^ 2 := by nlinarith
    have h4lt16 : 4 < 16 * (∏ q ∈ A, q) ^ 2 := by omega
    calc
      4 ^ 1 * ((1 - 2) / 2).factorial ^ 4 * M ^ (2 * 1)
        = 4 * M ^ 2 := by norm_num
      _ < (16 * (∏ q ∈ A, q) ^ 2) * M ^ 2 := Nat.mul_lt_mul_of_pos_right h4lt16 (pow_pos hM_pos 2)
  · have hcard_ge2 : 2 ≤ A.card := by
      have := Finset.Nonempty.card_pos ⟨q₀, hq₀⟩; omega
    -- Suffices to prove the square-root form `2 ^ (r - 2) * ((r - 2) / 2)! ^ 2 * M ^ (r - 1) < ∏ q ∈ A, q`.
    suffices hsqrt : 2 ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2 * M ^ (A.card - 1) <
        ∏ q ∈ A, q by
      have hsq := Nat.pow_lt_pow_left hsqrt (by decide : 2 ≠ 0)
      have hlhs : 4 ^ A.card * ((A.card - 2) / 2).factorial ^ 4 * M ^ (2 * A.card) =
          16 * (2 ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2 * M ^ (A.card - 1)) ^ 2 * M ^ 2 := by
        have h4 : 4 ^ A.card = 16 * (2 ^ (A.card - 2)) ^ 2 := by
          have : 16 * (2 ^ (A.card - 2)) ^ 2 = 4 ^ 2 * 4 ^ (A.card - 2) := by
            rw [← pow_mul, mul_comm (A.card - 2) 2, pow_mul]; norm_num
          rw [this, ← pow_add, show 2 + (A.card - 2) = A.card by omega]
        have hM2 : M ^ (2 * A.card) = (M ^ (A.card - 1)) ^ 2 * M ^ 2 := by
          rw [← pow_mul M (A.card - 1) 2, ← pow_add M]
          congr 1; omega
        rw [h4, hM2]; ring
      rw [hlhs]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (pow_pos hM_pos 2)
    -- Case split on whether both `C₁` and `C₂` are nonempty.
    by_cases hc1 : C₁.card = 0
    · have hc2 : C₂.card = A.card := by omega
      have hC2_sub : C₂ ⊆ A := Finset.filter_subset _ _
      have hsp2 := hspacing b C₂ hC2_sub (fun q hq ↦ (Finset.mem_filter.mp hq).2)
      have hlb2 := (finset_spaced_prod_lb_w7 hb_pos (A.card - 1) C₂ (by omega) hsp2.1 hsp2.2).2 (by omega)
      have hC1_empty : C₁ = ∅ := Finset.card_eq_zero.mp hc1
      have hprod_C2 : ∏ q ∈ C₂, q = ∏ q ∈ A, q := by
        rw [← hprod_eq, hC1_empty, Finset.prod_empty, one_mul]
      have hfac_le : ((A.card - 2) / 2).factorial ^ 2 ≤ (A.card - 1).factorial := by
        have h0 := sq_half_add_factorial_le_mul_factorial_w7 0 (A.card - 2)
        rw [zero_add, Nat.factorial_zero, one_mul] at h0
        exact le_trans h0 (Nat.factorial_le (by omega))
      have h2le : 2 ^ (A.card - 2) ≤ 2 ^ (A.card - 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [← hprod_C2]
      calc
        2 ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2 * M ^ (A.card - 1)
          ≤ 2 ^ (A.card - 1) * (A.card - 1).factorial * M ^ (A.card - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2le hfac_le)
        _ = 1 * (2 * M) ^ (A.card - 1) * (A.card - 1).factorial := by rw [mul_pow]; ring
        _ ≤ b * (2 * M) ^ (A.card - 1) * (A.card - 1).factorial :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb_pos)
        _ < ∏ q ∈ C₂, q := hlb2
    · by_cases hc2 : C₂.card = 0
      · have hc1' : C₁.card = A.card := by omega
        have hC1_sub : C₁ ⊆ A := Finset.filter_subset _ _
        have hsp1 := hspacing a C₁ hC1_sub (fun q hq ↦ (Finset.mem_filter.mp hq).2)
        have hlb1 := (finset_spaced_prod_lb_w7 ha_pos (A.card - 1) C₁ (by omega) hsp1.1 hsp1.2).2 (by omega)
        have hC2_empty : C₂ = ∅ := Finset.card_eq_zero.mp hc2
        have hprod_C1 : ∏ q ∈ C₁, q = ∏ q ∈ A, q := by
          rw [← hprod_eq, hC2_empty, Finset.prod_empty, mul_one]
        have hfac_le : ((A.card - 2) / 2).factorial ^ 2 ≤ (A.card - 1).factorial := by
          have h0 := sq_half_add_factorial_le_mul_factorial_w7 0 (A.card - 2)
          rw [zero_add, Nat.factorial_zero, one_mul] at h0
          exact le_trans h0 (Nat.factorial_le (by omega))
        have h2le : 2 ^ (A.card - 2) ≤ 2 ^ (A.card - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [← hprod_C1]
        calc
          2 ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2 * M ^ (A.card - 1)
            ≤ 2 ^ (A.card - 1) * (A.card - 1).factorial * M ^ (A.card - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h2le hfac_le)
          _ = 1 * (2 * M) ^ (A.card - 1) * (A.card - 1).factorial := by rw [mul_pow]; ring
          _ ≤ a * (2 * M) ^ (A.card - 1) * (A.card - 1).factorial :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ha_pos)
          _ < ∏ q ∈ C₁, q := hlb1
      · -- Both `C₁` and `C₂` nonempty!
        have hc1_pos : 1 ≤ C₁.card := by omega
        have hc2_pos : 1 ≤ C₂.card := by omega
        have hsp1 := hspacing a C₁ (Finset.filter_subset _ _) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
        have hsp2 := hspacing b C₂ (Finset.filter_subset _ _) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
        have hlb1 := (finset_spaced_prod_lb_w7 ha_pos (C₁.card - 1) C₁ (by omega) hsp1.1 hsp1.2).1
        have hlb2 := (finset_spaced_prod_lb_w7 hb_pos (C₂.card - 1) C₂ (by omega) hsp2.1 hsp2.2).1
        have hsum_sub : (C₁.card - 1) + (C₂.card - 1) = A.card - 2 := by omega
        have hfac_le : ((A.card - 2) / 2).factorial ^ 2 ≤
            (C₁.card - 1).factorial * (C₂.card - 1).factorial := by
          rw [← hsum_sub]
          exact sq_half_add_factorial_le_mul_factorial_w7 (C₁.card - 1) (C₂.card - 1)
        have hpos_rhs : 0 < (2 * M) ^ (A.card - 2) *
            ((C₁.card - 1).factorial * (C₂.card - 1).factorial) :=
          mul_pos (pow_pos (by omega) _) (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        rw [← hprod_eq]
        calc
          2 ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2 * M ^ (A.card - 1)
            = M * ((2 * M) ^ (A.card - 2) * ((A.card - 2) / 2).factorial ^ 2) := by
                have hMpow : M ^ (A.card - 1) = M * M ^ (A.card - 2) := by
                  rw [← pow_succ', show A.card - 2 + 1 = A.card - 1 by omega]
                rw [hMpow, mul_pow]; ring
          _ ≤ M * ((2 * M) ^ (A.card - 2) *
                ((C₁.card - 1).factorial * (C₂.card - 1).factorial)) :=
              Nat.mul_le_mul_left M (Nat.mul_le_mul_left _ hfac_le)
          _ < (a * b) * ((2 * M) ^ (A.card - 2) *
                ((C₁.card - 1).factorial * (C₂.card - 1).factorial)) :=
              Nat.mul_lt_mul_of_pos_right hab_gt_M hpos_rhs
          _ = (a * (2 * M) ^ (C₁.card - 1) * (C₁.card - 1).factorial) *
                (b * (2 * M) ^ (C₂.card - 1) * (C₂.card - 1).factorial) := by
              rw [← hsum_sub, pow_add]; ring
          _ ≤ (∏ q ∈ C₁, q) * (∏ q ∈ C₂, q) := Nat.mul_le_mul hlb1 hlb2

/-- **[Block 5 — Theorem 5.4 (`W1-3b`, 100% Unconditional Pure-`ℕ` Multi-Layer Lock B Obstruction)]**:
For EVERY odd perfect number `n = p ^ α * m ^ 2`, partitioning the Lock B set
`S₁ = {q ∈ P.m.primeFactors | e_q = 1 ∧ p ∣ q^2 + q + 1}` by exact `p`-adic layer
`v_fn q = v_p(q^2 + q + 1)` yields the sharp unconditional factorial-root inequality:
`4 ^ |S₁| * (∏_{v ∈ V₊} ((r(v) - 2) / 2)! ^ 4) * p ^ (2 * ∑ v * r(v)) < 16 ^ |V₊| * m ^ 2 * p ^ (2 * ∑ v)`! -/
theorem odd_perfect_multi_layer_lockB_factorial_root_obstruction
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    let S₁ := P.m.primeFactors.filter (fun q ↦ P.m.factorization q = 1 ∧ P.p ∣ q ^ 2 + q + 1)
    let v_fn := fun q ↦ (q ^ 2 + q + 1).factorization P.p
    let Vpos := (S₁.image v_fn).filter (fun v ↦ 1 ≤ v)
    let r := fun v : ℕ ↦ (S₁.filter (fun q ↦ v_fn q = v)).card
    4 ^ S₁.card * (∏ v ∈ Vpos, ((r v - 2) / 2).factorial ^ 4) *
        P.p ^ (2 * ∑ v ∈ Vpos, v * r v) <
      16 ^ Vpos.card * P.m ^ 2 * P.p ^ (2 * ∑ v ∈ Vpos, v) := by
  intro S₁ v_fn Vpos r
  have hm_pos : 0 < P.m := m_pos_w7 P
  have hm_odd : Odd P.m := m_odd_w7 hodd P
  have hp5 : 5 ≤ P.p := by
    have := P.hp_prime.two_le; have := P.hp4; omega
  -- Every `q ∈ S₁` has `1 ≤ v_fn q`, so `v_fn q ∈ Vpos`.
  have hv_mem : ∀ q ∈ S₁, v_fn q ∈ Vpos := fun q hq ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem v_fn hq, ?_⟩
    have hp_dvd : P.p ∣ q ^ 2 + q + 1 := (Finset.mem_filter.mp hq).2.2
    exact (P.hp_prime.dvd_iff_one_le_factorization (by positivity)).mp hp_dvd
  by_cases hV_empty : Vpos = ∅
  · have hS₁_empty : S₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      have h := hv_mem q hq
      rw [hV_empty] at h
      exact Finset.notMem_empty _ h
    rw [hV_empty, hS₁_empty]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, Finset.sum_empty, mul_zero,
      mul_one, one_mul]
    have h15 : 15 * radical P.m ≤ P.m := (fifteen_mul_radical_m_le n hodd hperf P).1
    have hrad_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
    have hm_gt1 : 1 < P.m := by nlinarith
    nlinarith
  · have hV_ne : Vpos.Nonempty := Finset.ne_empty_iff_nonempty.mp hV_empty
    -- Fiberwise identities for `S₁.card` and `∏ q ∈ S₁, q`.
    have hcard_sum : S₁.card = ∑ v ∈ Vpos, r v := by
      simpa only [r] using Finset.card_eq_sum_card_fiberwise hv_mem
    have hprod_fib : ∏ v ∈ Vpos, (∏ q ∈ S₁.filter (fun q ↦ v_fn q = v), q) = ∏ q ∈ S₁, q :=
      Finset.prod_fiberwise_of_maps_to hv_mem id
    -- `∏ q ∈ S₁, q ≤ P.m`.
    have hprod_S₁_le : ∏ q ∈ S₁, q ≤ P.m := by
      have hsub : S₁ ⊆ P.m.primeFactors := Finset.filter_subset _ _
      have hdvd : ∏ q ∈ S₁, q ∣ radical P.m := Finset.prod_dvd_prod_of_subset _ _ id hsub
      exact le_trans (Nat.le_of_dvd (radical_dvd_self hm_pos.ne').2 hdvd)
        (Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1)
    -- Apply per-layer obstruction to every `v ∈ Vpos` and multiply across `Vpos`.
    have hlayer : ∀ v ∈ Vpos,
        4 ^ r v * ((r v - 2) / 2).factorial ^ 4 * (P.p ^ v) ^ (2 * r v) <
          16 * (∏ q ∈ S₁.filter (fun q ↦ v_fn q = v), q) ^ 2 * (P.p ^ v) ^ 2 := by
      intro v hv
      have hv1 : 1 ≤ v := (Finset.mem_filter.mp hv).2
      have hv_img : v ∈ S₁.image v_fn := (Finset.mem_filter.mp hv).1
      obtain ⟨q₁, hq₁, hq₁v⟩ := Finset.mem_image.mp hv_img
      have hAv_ne : (S₁.filter (fun q ↦ v_fn q = v)).Nonempty :=
        ⟨q₁, Finset.mem_filter.mpr ⟨hq₁, hq₁v⟩⟩
      refine lockB_single_layer_root_obstruction_w7 P.hp_prime hp5 hv1 hAv_ne ?_ ?_
      · intro q hq
        have hq_m : q ∈ P.m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact odd_of_dvd_odd_w7 hm_odd (Nat.dvd_of_mem_primeFactors hq_m)
      · intro q hq
        have hq_v : v_fn q = v := (Finset.mem_filter.mp hq).2
        rw [← hq_v]
        exact (P.hp_prime.pow_dvd_iff_le_factorization (by positivity)).mpr le_rfl
    have hlayer_pos : ∀ v ∈ Vpos,
        0 < 4 ^ r v * ((r v - 2) / 2).factorial ^ 4 * (P.p ^ v) ^ (2 * r v) := fun v _ ↦
      mul_pos (mul_pos (pow_pos (by decide) _) (pow_pos (Nat.factorial_pos _) 4))
        (pow_pos (pow_pos P.hp_prime.pos v) _)
    have hprod_lt := finset_prod_lt_prod_of_nonempty_w7 hV_ne hlayer_pos hlayer
    have hlhs_eq :
        ∏ v ∈ Vpos, (4 ^ r v * ((r v - 2) / 2).factorial ^ 4 * (P.p ^ v) ^ (2 * r v)) =
        4 ^ S₁.card * (∏ v ∈ Vpos, ((r v - 2) / 2).factorial ^ 4) *
          P.p ^ (2 * ∑ v ∈ Vpos, v * r v) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hcard_sum]
      congr 1
      have hpow_congr : ∏ v ∈ Vpos, (P.p ^ v) ^ (2 * r v) = ∏ v ∈ Vpos, P.p ^ (2 * (v * r v)) :=
        Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul]; congr 1; ring
      rw [hpow_congr, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    have hrhs_eq :
        ∏ v ∈ Vpos, (16 * (∏ q ∈ S₁.filter (fun q ↦ v_fn q = v), q) ^ 2 * (P.p ^ v) ^ 2) =
        16 ^ Vpos.card * (∏ q ∈ S₁, q) ^ 2 * P.p ^ (2 * ∑ v ∈ Vpos, v) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow, hprod_fib]
      congr 1
      have hpow_congr : ∏ v ∈ Vpos, (P.p ^ v) ^ 2 = ∏ v ∈ Vpos, P.p ^ (2 * v) :=
        Finset.prod_congr rfl fun v _ ↦ by rw [← pow_mul, mul_comm]
      rw [hpow_congr, Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
    rw [hlhs_eq, hrhs_eq] at hprod_lt
    exact lt_of_lt_of_le hprod_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprod_S₁_le 2)))

private theorem mersenne_poly_ineq_w7 {t : ℕ} (ht : 8 ≤ t) :
    (t - 2) ^ 3 < t ^ 2 * (t - 1) := by
  zify [show 2 ≤ t by omega, show 1 ≤ t by omega]
  nlinarith

/-- **[Block 5 — Theorem 5.5 (`W1-4abc`, Anti-`IMP-12` Safeguards & Descartes Spoof Filter)]**:
Verifies all three mandatory anti-`IMP-12` calibration checks:
1. Every Mersenne prime `M = 2 ^ p - 1` (`p ≥ 3`) lies on the genus-0 curve
   `(1 / M ^ 2) * (1 - 1 / 2 ^ p) ^ 2 - (1 / 2 ^ p) ^ 2 = 0` AND satisfies the strict
   even-perfect radical inequality `(radical (2 ^ p * M * (M - 1))) ^ 3 < (2 ^ p * M ^ 2) ^ 2`;
2. Odd `819 = 3^2 * 7 * 13` satisfies `radical (σ 1 819) ∣ 2 * 819` but violates the 2-adic cap
   (`4 ∣ σ 1 819 = 1456`), proving the `v₂ ≤ 1` condition in `SelfContainedOddProductABCStmt` is
   sharp and non-vacuous;
3. Descartes' spoof `198585576189` has composite base `22021 = 19 ^ 2 * 61` and is NOT perfect. -/
theorem wall1_anti_imp12_safeguards_and_descartes_filter :
    (∀ p : ℕ, 3 ≤ p → (2 ^ p - 1).Prime →
      let M : ℕ := 2 ^ p - 1
      ((1 : ℚ) / (M : ℚ) ^ 2) * (1 - 1 / (2 : ℚ) ^ p) ^ 2 - (1 / (2 : ℚ) ^ p) ^ 2 = 0 ∧
      (radical (2 ^ p * M * (M - 1))) ^ 3 < (2 ^ p * M ^ 2) ^ 2) ∧
    (Odd 819 ∧ radical (σ 1 819) ∣ 2 * 819 ∧ 4 ∣ σ 1 819) ∧
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp3 hM_pr M
    have ht_ge8 : 8 ≤ 2 ^ p := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp3
    have hM_pos : 0 < M := hM_pr.pos
    constructor
    · have hM_q : (M : ℚ) = (2 : ℚ) ^ p - 1 := by
        dsimp only [M]
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ p), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
      have h2p_ne : ((2 : ℚ) ^ p) ≠ 0 := pow_ne_zero p (by norm_num)
      rw [hM_q] at hM_ne ⊢
      field_simp
      ring
    · -- `radical (2 ^ p * M * (M - 1)) ≤ M * (2 ^ p - 2)`, and `(2 ^ p - 2) ^ 3 < (2 ^ p) ^ 2 * M`.
      have hM1_eq : M - 1 = 2 * (2 ^ (p - 1) - 1) := by
        have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        dsimp only [M]
        omega
      set B := M * (2 ^ p - 2)
      have hB_pos : 0 < B := mul_pos hM_pos (by omega)
      have hB_eq : B = 2 * M * (2 ^ (p - 1) - 1) := by
        have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
        dsimp only [B]
        have : 2 ^ p - 2 = 2 * (2 ^ (p - 1) - 1) := by omega
        rw [this]; ring
      have hpf_sub : (2 ^ p * M * (M - 1)).primeFactors ⊆ B.primeFactors := by
        intro r hr
        have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
        have hr_dvd : r ∣ 2 ^ p * M * (M - 1) := Nat.dvd_of_mem_primeFactors hr
        refine (Nat.mem_primeFactors_of_ne_zero hB_pos.ne').mpr ⟨hr_pr, ?_⟩
        rw [hB_eq]
        rcases hr_pr.dvd_mul.mp hr_dvd with h1 | hM1
        · rcases hr_pr.dvd_mul.mp h1 with h2p | hM
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hr_pr.dvd_of_dvd_pow h2p) M) _
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hM 2) _
        · rw [hM1_eq] at hM1
          rcases hr_pr.dvd_mul.mp hM1 with h2 | hsub
          · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 M) _
          · exact dvd_mul_of_dvd_right hsub _
      have hrad_le_B : radical (2 ^ p * M * (M - 1)) ≤ B := by
        have h1 : radical (2 ^ p * M * (M - 1)) ≤ radical B := by
          unfold radical
          exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
            (Nat.prime_of_mem_primeFactors hr).one_le
        exact le_trans h1 (Nat.le_of_dvd hB_pos (radical_dvd_self hB_pos.ne').1)
      have hpoly := mersenne_poly_ineq_w7 ht_ge8
      calc
        (radical (2 ^ p * M * (M - 1))) ^ 3
          ≤ B ^ 3 := Nat.pow_le_pow_left hrad_le_B 3
        _ = M ^ 3 * (2 ^ p - 2) ^ 3 := mul_pow _ _ _
        _ < M ^ 3 * ((2 ^ p) ^ 2 * (2 ^ p - 1)) :=
            Nat.mul_lt_mul_of_pos_left hpoly (pow_pos hM_pos 3)
        _ = (2 ^ p * M ^ 2) ^ 2 := by dsimp only [M]; ring
  · -- `819 = 3^2 * 7 * 13`, `σ 1 819 = 1456 = 2^4 * 7 * 13`, `radical 1456 = 182 ∣ 1638`.
    have hσ819 : σ 1 819 = 1456 := by
      have h819 : (819 : ℕ) = 3 ^ 2 * (7 ^ 1 * 13 ^ 1) := by norm_num
      rw [h819,
        isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (3 ^ 2) (7 ^ 1 * 13 ^ 1)),
        isMultiplicative_sigma.map_mul_of_coprime (by norm_num : Nat.Coprime (7 ^ 1) (13 ^ 1)),
        sigma_one_prime_pow_w7 Nat.prime_three,
        sigma_one_prime_pow_w7 (by norm_num : Nat.Prime 7),
        sigma_one_prime_pow_w7 (by norm_num : Nat.Prime 13)]
      norm_num [Finset.sum_range_succ]
    have hrad1456 : radical 1456 = 182 := by
      have hpf : (1456 : ℕ).primeFactors = {2, 7, 13} := by
        have hfac : (1456 : ℕ) = 2 ^ 4 * (7 * 13) := by norm_num
        rw [hfac, Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_mul (by norm_num) (by norm_num),
          Nat.primeFactors_prime_pow (by decide : 4 ≠ 0) Nat.prime_two,
          (by norm_num : Nat.Prime 7).primeFactors,
          (by norm_num : Nat.Prime 13).primeFactors]
        rfl
      unfold radical
      rw [hpf]
      decide
    refine ⟨⟨409, by norm_num⟩, ?_, ?_⟩
    · rw [hσ819, hrad1456]; norm_num
    · rw [hσ819]; norm_num
  · refine ⟨?_, ?_, descartesSpoof_true_radical_eq_and_not_perfect.2⟩
    · unfold descartesSpoof spoofValue; norm_num
    · norm_num

end Strategy.Proofs
