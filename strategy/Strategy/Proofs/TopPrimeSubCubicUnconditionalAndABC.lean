module

public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.RadicalAndSpoof

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.LinearForms2Log.Pell7SkolemSieve
import Strategy.Proofs.RadicalWallHalfJointRadical
import Strategy.Proofs.SmallEulerPowerBounds
import Strategy.Proofs.TopPrimesEngine
import Strategy.Proofs.UniversalFixedExponentAndPell7

/-!
# Front 6: Breaking Acquaah–Konyagin `P₁(N) < (3N)^{1/3}` (Unconditional, `EffectiveABC`, and `JointRadicalBound` `1/4 + δ`)

Formalizes completely in Lean `v4.37.0` (zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`,
zero `native_decide`, zero new global `instance` [`IMP-06`]):

- **Block 1 (100% Unconditional Pure `ℕ`)**:
  - `universal_f_congruence_k_lb`: universal `f`-congruence elimination for all odd primes `q₀`
  - `phi5_eq_sq_iff`: uniqueness `r^4 + r^3 + r^2 + r + 1 = y^2 ↔ r = 3 ∧ y = 11`
  - `alpha_one_q0_mod3_eq2_unconditional_radical`: preimage exponent forcing `a_r ≥ 2` and
    unconditional Exact Tier C radical smash for `q₀ ≡ 2 (mod 3)` (all `e ≥ 1`, even when `3 ∣ n`)
  - `alpha_one_e1_q0_mod3_eq2_four_thirteenths`: sharp `P.p ^ 13 < 6561 * n ^ 4` (`4 / 13`)
- **Block 2 (Single-Triple `EffectiveABC` Engine, Zero `Poly = 0`)**:
  - `abc_euler_gen_master_ineq`
  - `abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime`
  - `abc_uniform_global_rupture_e_ge_three_and_mod3_eq2`
- **Block 3 (Pell-7 Closure & Sharp Fixed-`q₀ ≡ 2 (mod 3)` `p^(6 - δ) ≪ n`)**:
  - `pell7_breaks_one_third_three_tenths_of_effective_abc`
  - `abc_fixed_q0_mod3_eq2_euler_prime_sixth`
- **Block 4 (Complete Uniform `P₁(N) ≤ C(δ) N^(1/4 + δ)` Under `JointRadicalBound` Alone)**:
  - `odd_perfect_largest_prime_quarter_plus_delta_of_jrb`
- **Block 5 (Anti-Spoof & Adversary Witnesses)**:
  - `descartesSpoof_front6_filter`
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared Private Helpers (`_f6`) -/

private theorem m_pos_f6 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_f6 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem sigma_pp_pos_f6 {q : ℕ} (hq : q.Prime) (k : ℕ) : 0 < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

private theorem prime_pow_lt_sigma_f6 {q : ℕ} (hq : q.Prime) {k : ℕ} (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem two_mul_sigma_lt_three_mul_f6 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := sigma_one_prime_pow_geom_eq hq k
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [pow_succ'] at hgeom
    omega
  have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : q * (2 * σ 1 (q ^ k)) < q * (3 * q ^ k) := by
    calc
      q * (2 * σ 1 (q ^ k)) = (2 * q) * σ 1 (q ^ k) := by ring
      _ ≤ 3 * (q - 1) * σ 1 (q ^ k) := Nat.mul_le_mul_right _ hq_le
      _ = 3 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 3 * (q * q ^ k) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = q * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_prime_pow_two_eq_f6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem sigma_sq_eq_prod_components_f6 {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ r ∈ M.primeFactors, σ 1 (r ^ (2 * M.factorization r)) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [sigma_one_eq_prod_primeFactors hM2, Nat.primeFactors_pow M (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem sigma_m_sq_lt_two_m_sq_f6 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.m ^ 2) < 2 * P.m ^ 2 := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_lt_σp : P.p ^ P.α < σ 1 (P.p ^ P.α) := prime_pow_lt_sigma_f6 P.hp_prime hα1
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
  have hmul : P.p ^ P.α * σ 1 (P.m ^ 2) < P.p ^ P.α * (2 * P.m ^ 2) := by
    calc
      P.p ^ P.α * σ 1 (P.m ^ 2)
          < σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) := Nat.mul_lt_mul_of_pos_right hp_lt_σp hσm_pos
      _ = (2 * P.s * P.v ^ 2) * (P.p ^ P.α * P.s * P.u ^ 2) := by rw [P.hsigma_p, P.hsigma_m]
      _ = P.p ^ P.α * (2 * P.m ^ 2) := by dsimp only [OddPerfectParams.m]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_dvd_lt_two_sq_f6 {M A B : ℕ} (hM : M = A * B) (hcop : Nat.Coprime A B)
    (hB : 0 < B) (hσM : σ 1 (M ^ 2) < 2 * M ^ 2) :
    σ 1 (A ^ 2) < 2 * A ^ 2 := by
  have hB2_le : B ^ 2 ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hB 2).ne'⟩)
  have hsplit : σ 1 (M ^ 2) = σ 1 (A ^ 2) * σ 1 (B ^ 2) := by
    rw [hM, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2)
  have hmul : B ^ 2 * σ 1 (A ^ 2) < B ^ 2 * (2 * A ^ 2) := by
    calc
      B ^ 2 * σ 1 (A ^ 2) = σ 1 (A ^ 2) * B ^ 2 := by ring
      _ ≤ σ 1 (A ^ 2) * σ 1 (B ^ 2) := Nat.mul_le_mul_left _ hB2_le
      _ = σ 1 (M ^ 2) := hsplit.symm
      _ < 2 * M ^ 2 := hσM
      _ = B ^ 2 * (2 * A ^ 2) := by rw [hM]; ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem prime_dvd_finset_prod_f6 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {r : ℕ} (hr : r.Prime) (hdvd : r ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, r ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hdvd hr.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hri⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hri⟩

private theorem coprime_prod_prime_pow_f6 (T₁ T₂ : Finset ℕ) (f g : ℕ → ℕ)
    (hdisj : Disjoint T₁ T₂)
    (hpr₁ : ∀ r ∈ T₁, r.Prime) (hpr₂ : ∀ r ∈ T₂, r.Prime) :
    Nat.Coprime (∏ r ∈ T₁, r ^ f r) (∏ r ∈ T₂, r ^ g r) := by
  refine Nat.Coprime.prod_left fun r₁ hr₁ ↦ Nat.Coprime.prod_right fun r₂ hr₂ ↦ ?_
  have hne : r₁ ≠ r₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hr₁ (heq ▸ hr₂)
  exact ((Nat.coprime_primes (hpr₁ r₁ hr₁) (hpr₂ r₂ hr₂)).mpr hne).pow (f r₁) (g r₂)

private theorem sigma_one_prod_prime_pow_f6 (T : Finset ℕ) (f : ℕ → ℕ)
    (hpr : ∀ r ∈ T, r.Prime) :
    σ 1 (∏ r ∈ T, r ^ f r) = ∏ r ∈ T, σ 1 (r ^ f r) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ f a) (∏ r ∈ s, r ^ f r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hne : a ≠ r := fun heq ↦ ha (heq ▸ hr)
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr hne).pow (f a) (f r)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_pr]

private theorem thirteen_le_sigma_sq_of_three_le_f6 {B : ℕ} (hB3 : 3 ≤ B) :
    13 ≤ σ 1 (B ^ 2) := by
  have hB2_ne0 : B ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have hB_lt_B2 : B < B ^ 2 := by nlinarith
  have hsub : ({1, B, B ^ 2} : Finset ℕ) ⊆ (B ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hB2_ne0⟩
    rcases hd with hd | hd | hd
    · rw [hd]; exact one_dvd _
    · rw [hd]; exact dvd_pow_self B (by decide)
    · rw [hd]
  have hsum_le : ∑ d ∈ ({1, B, B ^ 2} : Finset ℕ), d ≤ σ 1 (B ^ 2) := by
    rw [sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have hne1 : (1 : ℕ) ∉ ({B, B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hne2 : B ∉ ({B ^ 2} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton] at hsum_le
  have hB2_9 : 9 ≤ B ^ 2 := by nlinarith
  omega

/-- For any odd prime `q₀ ≡ 2 (mod 3)`, `q₀` never divides `r ^ 2 + r + 1`. -/
private theorem not_dvd_sq_add_add_one_of_mod3_eq2_f6 {q₀ r : ℕ}
    (hq₀ : q₀.Prime) (hq₀_odd : Odd q₀) (hmod2 : q₀ % 3 = 2) :
    ¬ q₀ ∣ r ^ 2 + r + 1 := by
  intro hd
  have : Fact q₀.Prime := ⟨hq₀⟩
  have h5 : 5 ≤ q₀ := by
    have := hq₀.two_le
    have := Nat.odd_iff.mp hq₀_odd
    omega
  have h0 : ((r ^ 2 + r + 1 : ℕ) : ZMod q₀) = 0 := (ZMod.natCast_eq_zero_iff _ q₀).mpr hd
  push_cast at h0
  have hr_ne0 : (r : ZMod q₀) ≠ 0 := by
    intro h
    rw [h] at h0
    norm_num at h0
  have hr_ne1 : (r : ZMod q₀) ≠ 1 := by
    intro h
    rw [h] at h0
    have h3 : ((3 : ℕ) : ZMod q₀) = 0 := by push_cast; linear_combination h0
    have h3dvd : q₀ ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q₀).mp h3
    have := Nat.le_of_dvd (by decide) h3dvd
    omega
  have hr3 : (r : ZMod q₀) ^ 3 = 1 := by
    linear_combination ((r : ZMod q₀) - 1) * h0
  have hord_dvd3 : orderOf (r : ZMod q₀) ∣ 3 := orderOf_dvd_of_pow_eq_one hr3
  have hord_ne1 : orderOf (r : ZMod q₀) ≠ 1 := fun h1 ↦
    hr_ne1 (by simpa only [h1, pow_one] using pow_orderOf_eq_one (r : ZMod q₀))
  have hord3 : orderOf (r : ZMod q₀) = 3 :=
    ((Nat.prime_three.dvd_iff_eq hord_ne1).mp hord_dvd3).symm
  have h3_dvd : 3 ∣ q₀ - 1 := hord3 ▸ ZMod.orderOf_dvd_card_sub_one hr_ne0
  omega

/-- Exact identity for the squarefull quotient `M / radical M = ∏ r ∈ M.primeFactors, r ^ (v_r - 1)`. -/
private theorem div_radical_eq_prod_sub_one_f6 {M : ℕ} (hM : 0 < M) :
    M / radical M = ∏ r ∈ M.primeFactors, r ^ (M.factorization r - 1) := by
  obtain ⟨hdvd, hrad_pos⟩ := radical_dvd_self hM.ne'
  have hmul : radical M * (M / radical M) =
      radical M * (∏ r ∈ M.primeFactors, r ^ (M.factorization r - 1)) := by
    rw [Nat.mul_div_cancel' hdvd]
    unfold radical
    rw [← Finset.prod_mul_distrib]
    have hprod : ∏ r ∈ M.primeFactors, r * r ^ (M.factorization r - 1) =
        ∏ r ∈ M.primeFactors, r ^ M.factorization r := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : 1 ≤ M.factorization r :=
        ((Nat.prime_of_mem_primeFactors hr).dvd_iff_one_le_factorization hM.ne').mp
          (Nat.dvd_of_mem_primeFactors hr)
      rw [← pow_succ', Nat.sub_add_cancel hne]
    rw [hprod, ← Nat.support_factorization M]
    exact (Nat.prod_factorization_pow_eq_self hM.ne').symm
  exact Nat.mul_left_cancel hrad_pos hmul

/-! ### Block 1 (`F6A-1` & `L-6A-1..3`, 100% Unconditional Pure `ℕ`) -/

/-- Universal `f`-congruence elimination (all odd primes `q₀ ≥ 3`, all `e₀ ≥ 1`):
`q₀ ^ f ∣ P.p + 1 → q₀ ^ f + 1 ≤ (q₀ - 1) * (σ 1 (q₀ ^ (2 * e₀)) / P.p)`. -/
theorem universal_f_congruence_k_lb
    {n q₀ f : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hf_le : f ≤ 2 * P.m.factorization q₀) (hqf_dvd : q₀ ^ f ∣ P.p + 1) :
    q₀ ^ f + 1 ≤ (q₀ - 1) * (σ 1 (q₀ ^ (2 * P.m.factorization q₀)) / P.p) := by
  obtain ⟨hq₀_pr, _, hq₀3, _, _, _, _, hσq_eq, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  set e := P.m.factorization q₀
  set k := σ 1 (q₀ ^ (2 * e)) / P.p
  have h2_le : 2 ≤ (q₀ - 1) * k := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hk1
  rcases Nat.eq_zero_or_pos f with rfl | hf1
  · simp only [pow_zero]; omega
  · have hgeom : 1 + (q₀ - 1) * (k * P.p) = q₀ ^ (2 * e + 1) := by
      rw [← hσq_eq]
      exact sigma_one_prime_pow_geom_eq hq₀_pr (2 * e)
    have hadd : q₀ ^ (2 * e + 1) + ((q₀ - 1) * k - 1) = (q₀ - 1) * k * (P.p + 1) := by
      have hsub : 1 + ((q₀ - 1) * k - 1) = (q₀ - 1) * k := by omega
      calc
        q₀ ^ (2 * e + 1) + ((q₀ - 1) * k - 1)
          = (1 + (q₀ - 1) * (k * P.p)) + ((q₀ - 1) * k - 1) := by rw [← hgeom]
        _ = (q₀ - 1) * (k * P.p) + (1 + ((q₀ - 1) * k - 1)) := by ring
        _ = (q₀ - 1) * (k * P.p) + (q₀ - 1) * k := by rw [hsub]
        _ = (q₀ - 1) * k * (P.p + 1) := by ring
    have hqf_dvd_pow : q₀ ^ f ∣ q₀ ^ (2 * e + 1) := Nat.pow_dvd_pow q₀ (by omega)
    have hqf_dvd_rhs : q₀ ^ f ∣ (q₀ - 1) * k * (P.p + 1) :=
      dvd_mul_of_dvd_right hqf_dvd ((q₀ - 1) * k)
    have hqf_dvd_sub : q₀ ^ f ∣ (q₀ - 1) * k - 1 :=
      (Nat.dvd_add_right hqf_dvd_pow).mp (hadd.symm ▸ hqf_dvd_rhs)
    have hle : q₀ ^ f ≤ (q₀ - 1) * k - 1 := Nat.le_of_dvd (by omega) hqf_dvd_sub
    omega

/-- Elementary uniqueness of square `Φ₅`: `r^4 + r^3 + r^2 + r + 1 = y^2 ↔ r = 3 ∧ y = 11`. -/
theorem phi5_eq_sq_iff (r y : ℕ) (hr : 1 ≤ r) :
    r ^ 4 + r ^ 3 + r ^ 2 + r + 1 = y ^ 2 ↔ r = 3 ∧ y = 11 := by
  constructor
  · intro heq
    by_cases hr3 : r ≤ 3
    · have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · exfalso
        have h1 : 2 < y := by nlinarith
        have h2 : y < 3 := by nlinarith
        omega
      · exfalso
        have h1 : 5 < y := by nlinarith
        have h2 : y < 6 := by nlinarith
        omega
      · refine ⟨rfl, ?_⟩
        nlinarith
    · exfalso
      have hr4 : 4 ≤ r := by omega
      have hlow : (2 * r ^ 2 + r) ^ 2 < (2 * y) ^ 2 := by nlinarith
      have hhi : (2 * y) ^ 2 < (2 * r ^ 2 + r + 1) ^ 2 := by nlinarith
      have h1 : 2 * r ^ 2 + r < 2 * y := by nlinarith
      have h2 : 2 * y < 2 * r ^ 2 + r + 1 := by nlinarith
      omega
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Unconditional `q₀ ≡ 2 (mod 3)` preimage exponent forcing & Exact Tier C radical smash
(ALL `e ≥ 1`, even when `3 ∣ n`!):
1. Every `r ∈ (P.m / q₀^e).primeFactors` with `q₀ ∣ σ(r^(2 e_r))` satisfies `2 ≤ e_r`;
2. `3 ≤ e → (radical n) ^ 2 < n` (Exact Tier C unconditionally!);
3. `e = 2 → 11 ≤ q₀ ∧ (1 ≤ f → (radical n) ^ 2 < n) ∧ (f = 0 → 50 * (radical n) ^ 4 < 121 * n ^ 2)`;
4. `e = 1 → 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 ∧ 3 ^ 25 * (radical n) ^ 100 < 20 ^ 25 * n ^ 58`. -/
theorem alpha_one_q0_mod3_eq2_unconditional_radical
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmod2 : q₀ % 3 = 2) :
    let e := P.m.factorization q₀
    let f := ((P.p + 1) / 2).factorization q₀
    (∀ r ∈ P.m.primeFactors, r ≠ q₀ → q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) →
      2 ≤ P.m.factorization r) ∧
    (3 ≤ e → (radical n) ^ 2 < n) ∧
    (e = 2 → 11 ≤ q₀ ∧ (1 ≤ f → (radical n) ^ 2 < n) ∧
      (f = 0 → 50 * (radical n) ^ 4 < 121 * n ^ 2)) ∧
    (e = 1 → 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 ∧
      3 ^ 25 * (radical n) ^ 100 < 20 ^ 25 * n ^ 58) := by
  intro e f
  have hm_pos : 0 < P.m := m_pos_f6 P
  obtain ⟨hq₀_pr, hq₀_odd, hq₀3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, _,
    _, _, _, _, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  set b := 2 * e - f
  set m' := P.m / q₀ ^ e
  have hb1 : 1 ≤ b := hqb.1
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hq2p_lt : (q₀ - 2) * P.p < q₀ * q₀ ^ b := hqb.2.2.1
  have hq₀5 : 5 ≤ q₀ := by
    have := Nat.odd_iff.mp hq₀_odd; omega
  -- Part 1: every preimage `r ≠ q₀` has `2 ≤ P.m.factorization r`.
  have hpart1 : ∀ r ∈ P.m.primeFactors, r ≠ q₀ →
      q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) → 2 ≤ P.m.factorization r := by
    intro r hr_m hr_ne hq_dvd
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hfr1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
    by_contra hlt
    have hfr_eq1 : P.m.factorization r = 1 := by omega
    rw [hfr_eq1, mul_one, sigma_prime_pow_two_eq_f6 hr_pr] at hq_dvd
    exact not_dvd_sq_add_add_one_of_mod3_eq2_f6 hq₀_pr hq₀_odd hmod2 hq_dvd
  -- Set up `K := P.m / radical P.m` and prove `q₀ ^ (4 * e - 4 + b) < 2 * K ^ 4`.
  set K := P.m / radical P.m
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd hm_pos hrad_dvd) hrad_pos
  have hK_rad_eq : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hK2_rad2 : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    calc
      K ^ 2 * (radical n) ^ 2 = P.p ^ 2 * (K * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p * (P.p ^ P.α * P.m ^ 2) := by rw [hK_rad_eq, hα1, pow_one]; ring
      _ = P.p * n := by rw [← P.hn_eq]
  have hK4_rad4 : K ^ 4 * (radical n) ^ 4 = P.p ^ 2 * n ^ 2 := by
    have h := congrArg (· ^ 2) hK2_rad2
    simpa only [mul_pow, ← pow_mul] using h
  -- Split `m' = M_hit * M_other` along `S := {r ∈ m'.primeFactors | q₀ ∣ σ 1 (r ^ (2 * a_r))}`.
  set S := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'_fac_eq : ∀ r ∈ m'.primeFactors, r ∈ P.m.primeFactors ∧ r ≠ q₀ ∧
      P.m.factorization r = m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_ne : r ≠ q₀ := fun heq ↦ by
      have hq_dvd_m' : q₀ ∣ m' := by rwa [heq] at hr_dvd_m'
      exact (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') hq_dvd_m'
    have hr_m : r ∈ P.m.primeFactors := by
      have hr_dvd_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _
      exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_m, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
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
    coprime_prod_prime_pow_f6 S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    sigma_dvd_lt_two_sq_f6 (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left e).symm (pow_pos hq₀_pr.pos e)
      (sigma_m_sq_lt_two_m_sq_f6 P)
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    sigma_dvd_lt_two_sq_f6 (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hqb_dvd_hit : q₀ ^ b ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_f6 _ _
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_in : r ∈ m'.primeFactors := (Finset.mem_sdiff.mp hr).1
      have hr_notS : r ∉ S := (Finset.mem_sdiff.mp hr).2
      exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ hr_notS (Finset.mem_filter.mpr ⟨hr_in, hdiv⟩)
    exact (hcop_q_other.pow_left b).dvd_of_dvd_mul_left (hsplit_σ ▸ hqb_dvd)
  have hqb_lt_2hit2 : q₀ ^ b < 2 * M_hit ^ 2 :=
    lt_of_le_of_lt (Nat.le_of_dvd (by
      have : 0 < M_hit ^ 2 := pow_pos hM_hit_pos 2
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr this.ne'⟩) hqb_dvd_hit) hσhit_lt
  have hK2_ge : q₀ ^ (2 * e - 2) * M_hit ≤ K ^ 2 := by
    have hK_eq := div_radical_eq_prod_sub_one_f6 hm_pos
    have hS_sub_m : S ⊆ P.m.primeFactors := fun r hr ↦ (hm'_fac_eq r (hS_sub hr)).1
    have hq₀_notS : q₀ ∉ S := fun hmem ↦ (hm'_fac_eq q₀ (hS_sub hmem)).2.1 rfl
    have hins_sub : insert q₀ S ⊆ P.m.primeFactors :=
      Finset.insert_subset_iff.mpr ⟨hq₀_m, hS_sub_m⟩
    have hK_ge : q₀ ^ (e - 1) * ∏ r ∈ S, r ^ (m'.factorization r - 1) ≤ K := by
      dsimp only [K]
      rw [hK_eq]
      have hprod_ins : q₀ ^ (e - 1) * ∏ r ∈ S, r ^ (m'.factorization r - 1) =
          ∏ r ∈ insert q₀ S, r ^ (P.m.factorization r - 1) := by
        rw [Finset.prod_insert hq₀_notS]
        congr 1
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [(hm'_fac_eq r (hS_sub hr)).2.2]
      rw [hprod_ins]
      exact Finset.prod_le_prod_of_subset_of_one_le hins_sub fun r hr _ ↦
        one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    have hMhit_le : M_hit ≤ (∏ r ∈ S, r ^ (m'.factorization r - 1)) ^ 2 := by
      dsimp only [M_hit]
      rw [← Finset.prod_pow]
      refine Finset.prod_le_prod fun r hr ↦ ?_
      have hr_info := hm'_fac_eq r (hS_sub hr)
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors (hS_sub hr)
      have hq_dvd_r : q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
        rw [hr_info.2.2]; exact (Finset.mem_filter.mp hr).2
      have hge2 : 2 ≤ m'.factorization r := by
        rw [← hr_info.2.2]; exact hpart1 r hr_info.1 hr_info.2.1 hq_dvd_r
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hr_pr.pos (by omega)
    calc
      q₀ ^ (2 * e - 2) * M_hit
          ≤ q₀ ^ (2 * (e - 1)) * (∏ r ∈ S, r ^ (m'.factorization r - 1)) ^ 2 := by
            rw [show 2 * (e - 1) = 2 * e - 2 by omega]
            exact Nat.mul_le_mul_left _ hMhit_le
      _ = (q₀ ^ (e - 1) * ∏ r ∈ S, r ^ (m'.factorization r - 1)) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm (e - 1) 2]
      _ ≤ K ^ 2 := Nat.pow_le_pow_left hK_ge 2
  have hK4_gt : q₀ ^ (4 * e - 4 + b) < 2 * K ^ 4 := by
    have hsq : q₀ ^ (4 * e - 4) * M_hit ^ 2 ≤ K ^ 4 := by
      have h := Nat.pow_le_pow_left hK2_ge 2
      rw [mul_pow, ← pow_mul, ← pow_mul, show (2 * e - 2) * 2 = 4 * e - 4 by omega] at h
      exact h
    calc
      q₀ ^ (4 * e - 4 + b) = q₀ ^ (4 * e - 4) * q₀ ^ b := pow_add q₀ _ _
      _ < q₀ ^ (4 * e - 4) * (2 * M_hit ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hqb_lt_2hit2 (pow_pos hq₀_pr.pos _)
      _ = 2 * (q₀ ^ (4 * e - 4) * M_hit ^ 2) := by ring
      _ ≤ 2 * K ^ 4 := Nat.mul_le_mul_left 2 hsq
  -- Helper: `P.p ^ 2 < K ^ 4 → (radical n) ^ 2 < n`.
  have hrad_of_p2_lt_K4 : P.p ^ 2 < K ^ 4 → (radical n) ^ 2 < n := by
    intro hp2_lt
    have hp_lt_K2 : P.p < K ^ 2 := by
      by_contra hge
      have := Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 2
      have hK4 : (K ^ 2) ^ 2 = K ^ 4 := by ring
      omega
    have hmul : K ^ 2 * (radical n) ^ 2 < K ^ 2 * n := by
      rw [hK2_rad2]
      exact Nat.mul_lt_mul_of_pos_right hp_lt_K2 hperf.2
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 2: `3 ≤ e → (radical n) ^ 2 < n`.
  have hpart2 : 3 ≤ e → (radical n) ^ 2 < n := by
    intro he3
    have hq2_sq : (q₀ - 2) ^ 2 * P.p ^ 2 < q₀ ^ (2 * b + 2) := by
      have h := Nat.pow_lt_pow_left hq2p_lt (by decide : 2 ≠ 0)
      have hL : ((q₀ - 2) * P.p) ^ 2 = (q₀ - 2) ^ 2 * P.p ^ 2 := by ring
      have hR : (q₀ * q₀ ^ b) ^ 2 = q₀ ^ (2 * b + 2) := by
        rw [← pow_succ', ← pow_mul, show (b + 1) * 2 = 2 * b + 2 by ring]
      rwa [hL, hR] at h
    have hexp_le : 2 * b + 2 ≤ 4 * e - 4 + b := by dsimp only [b]; omega
    have h2_le_sq : 2 ≤ (q₀ - 2) ^ 2 := by
      have : 3 ≤ q₀ - 2 := by omega
      nlinarith
    have hp2_lt : 2 * P.p ^ 2 < 2 * K ^ 4 := by
      calc
        2 * P.p ^ 2 ≤ (q₀ - 2) ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ h2_le_sq
        _ < q₀ ^ (2 * b + 2) := hq2_sq
        _ ≤ q₀ ^ (4 * e - 4 + b) := Nat.pow_le_pow_right hq₀_pr.pos hexp_le
        _ < 2 * K ^ 4 := hK4_gt
    exact hrad_of_p2_lt_K4 (Nat.lt_of_mul_lt_mul_left hp2_lt)
  -- Part 3: `e = 2`.
  have hpart3 : e = 2 → 11 ≤ q₀ ∧ (1 ≤ f → (radical n) ^ 2 < n) ∧
      (f = 0 → 50 * (radical n) ^ 4 < 121 * n ^ 2) := by
    intro he2
    have hq₀_ne5 : q₀ ≠ 5 := by
      intro h5
      subst h5
      have hp_dvd_781 : P.p ∣ 781 := by
        have hσ5 : σ 1 (5 ^ (2 * e)) = 781 := by
          rw [he2, sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
          decide
        rwa [hσ5] at hp_dvd
      have h781 : 781 = 11 * 71 := by norm_num
      rw [h781] at hp_dvd_781
      rcases P.hp_prime.dvd_mul.mp hp_dvd_781 with h11 | h71
      · have hp11 : P.p = 11 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h11
        have := P.hp4; omega
      · have hp71 : P.p = 71 := (Nat.prime_dvd_prime_iff_eq P.hp_prime (by norm_num)).mp h71
        have := P.hp4; omega
    have hq₀11 : 11 ≤ q₀ := by
      have := Nat.odd_iff.mp hq₀_odd
      have hne9 : q₀ ≠ 9 := fun h9 ↦ absurd (h9 ▸ hq₀_pr) (by norm_num)
      omega
    refine ⟨hq₀11, ?_, ?_⟩
    · intro hf1
      have hq2_sq : (q₀ - 2) ^ 2 * P.p ^ 2 < q₀ ^ (2 * b + 2) := by
        have h := Nat.pow_lt_pow_left hq2p_lt (by decide : 2 ≠ 0)
        have hL : ((q₀ - 2) * P.p) ^ 2 = (q₀ - 2) ^ 2 * P.p ^ 2 := by ring
        have hR : (q₀ * q₀ ^ b) ^ 2 = q₀ ^ (2 * b + 2) := by
          rw [← pow_succ', ← pow_mul, show (b + 1) * 2 = 2 * b + 2 by ring]
        rwa [hL, hR] at h
      have hexp_le : 2 * b + 2 ≤ 4 * e - 4 + b + 1 := by dsimp only [b]; omega
      have h2q_le : 2 * q₀ ≤ (q₀ - 2) ^ 2 := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hq₀11
        have hid : 2 * (11 + x) + (x ^ 2 + 16 * x + 59) = (11 + x - 2) ^ 2 := by
          rw [show 11 + x - 2 = 9 + x by omega]; ring
        omega
      have hp2_lt : (2 * q₀) * P.p ^ 2 < (2 * q₀) * K ^ 4 := by
        calc
          (2 * q₀) * P.p ^ 2 ≤ (q₀ - 2) ^ 2 * P.p ^ 2 := Nat.mul_le_mul_right _ h2q_le
          _ < q₀ ^ (2 * b + 2) := hq2_sq
          _ ≤ q₀ ^ (4 * e - 4 + b + 1) := Nat.pow_le_pow_right hq₀_pr.pos hexp_le
          _ = q₀ * q₀ ^ (4 * e - 4 + b) := pow_succ' q₀ _
          _ < q₀ * (2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hK4_gt hq₀_pr.pos
          _ = (2 * q₀) * K ^ 4 := by ring
      exact hrad_of_p2_lt_K4 (Nat.lt_of_mul_lt_mul_left hp2_lt)
    · intro hf0
      have hb4 : b = 4 := by dsimp only [b]; omega
      have hq8_lt : q₀ ^ 8 < 2 * K ^ 4 := by
        simpa only [he2, hb4] using hK4_gt
      have hgeom : (q₀ - 1) * σ 1 (q₀ ^ 4) < q₀ ^ 5 := by
        have h := sigma_one_prime_pow_geom_eq hq₀_pr 4
        change 1 + (q₀ - 1) * σ 1 (q₀ ^ 4) = q₀ ^ 5 at h
        omega
      have h10p_lt : 10 * P.p < 11 * q₀ ^ 4 := by
        have hp_le_σ : P.p ≤ σ 1 (q₀ ^ 4) := by
          have hp4 : P.p ∣ σ 1 (q₀ ^ 4) := by
            change P.p ∣ σ 1 (q₀ ^ (2 * e)) at hp_dvd
            rwa [he2] at hp_dvd
          exact Nat.le_of_dvd (sigma_pp_pos_f6 hq₀_pr 4) hp4
        have hmul : q₀ * (10 * P.p) < q₀ * (11 * q₀ ^ 4) := by
          calc
            q₀ * (10 * P.p) = (10 * q₀) * P.p := by ring
            _ ≤ (11 * (q₀ - 1)) * P.p := Nat.mul_le_mul_right P.p (by omega)
            _ = 11 * ((q₀ - 1) * P.p) := by ring
            _ ≤ 11 * ((q₀ - 1) * σ 1 (q₀ ^ 4)) :=
                Nat.mul_le_mul_left 11 (Nat.mul_le_mul_left (q₀ - 1) hp_le_σ)
            _ < 11 * q₀ ^ 5 := Nat.mul_lt_mul_of_pos_left hgeom (by decide)
            _ = q₀ * (11 * q₀ ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h50p2 : 50 * P.p ^ 2 < 121 * K ^ 4 := by
        have hsq : 100 * P.p ^ 2 < 121 * q₀ ^ 8 := by
          have h := Nat.pow_lt_pow_left h10p_lt (by decide : 2 ≠ 0)
          have hL : (10 * P.p) ^ 2 = 100 * P.p ^ 2 := by ring
          have hR : (11 * q₀ ^ 4) ^ 2 = 121 * q₀ ^ 8 := by ring
          rwa [hL, hR] at h
        have h2 : 2 * (50 * P.p ^ 2) < 2 * (121 * K ^ 4) := by
          calc
            2 * (50 * P.p ^ 2) = 100 * P.p ^ 2 := by ring
            _ < 121 * q₀ ^ 8 := hsq
            _ < 121 * (2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hq8_lt (by decide)
            _ = 2 * (121 * K ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left h2
      have hmul : K ^ 4 * (50 * (radical n) ^ 4) < K ^ 4 * (121 * n ^ 2) := by
        calc
          K ^ 4 * (50 * (radical n) ^ 4) = 50 * (K ^ 4 * (radical n) ^ 4) := by ring
          _ = (50 * P.p ^ 2) * n ^ 2 := by rw [hK4_rad4]; ring
          _ < (121 * K ^ 4) * n ^ 2 := Nat.mul_lt_mul_of_pos_right h50p2 (pow_pos hperf.2 2)
          _ = K ^ 4 * (121 * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  -- Part 4: `e = 1`.
  have hpart4 : e = 1 → 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 ∧
      3 ^ 25 * (radical n) ^ 100 < 20 ^ 25 * n ^ 58 := by
    intro he1_eq
    have hqb_lt : q₀ ^ b < 2 * K ^ 4 := by
      rwa [show 4 * e - 4 + b = b by omega] at hK4_gt
    have h3p_lt : 3 * P.p < 10 * K ^ 4 := by
      have hmul : q₀ * (3 * P.p) < q₀ * (5 * q₀ ^ b) := by
        calc
          q₀ * (3 * P.p) = (3 * q₀) * P.p := by ring
          _ ≤ (5 * (q₀ - 2)) * P.p := Nat.mul_le_mul_right P.p (by omega)
          _ = 5 * ((q₀ - 2) * P.p) := by ring
          _ < 5 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
          _ = q₀ * (5 * q₀ ^ b) := by ring
      have h3p_5qb : 3 * P.p < 5 * q₀ ^ b := Nat.lt_of_mul_lt_mul_left hmul
      calc
        3 * P.p < 5 * q₀ ^ b := h3p_5qb
        _ < 5 * (2 * K ^ 4) := Nat.mul_lt_mul_of_pos_left hqb_lt (by decide)
        _ = 10 * K ^ 4 := by ring
    have hrad4 : 3 * (radical n) ^ 4 < 10 * P.p * n ^ 2 := by
      have hmul : K ^ 4 * (3 * (radical n) ^ 4) < K ^ 4 * (10 * P.p * n ^ 2) := by
        calc
          K ^ 4 * (3 * (radical n) ^ 4) = 3 * (K ^ 4 * (radical n) ^ 4) := by ring
          _ = (3 * P.p) * (P.p * n ^ 2) := by rw [hK4_rad4]; ring
          _ < (10 * K ^ 4) * (P.p * n ^ 2) :=
              Nat.mul_lt_mul_of_pos_right h3p_lt (Nat.mul_pos P.hp_prime.pos (pow_pos hperf.2 2))
          _ = K ^ 4 * (10 * P.p * n ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hp_dvd_poly : P.p ∣ q₀ ^ 2 + q₀ + 1 := by
      change P.p ∣ σ 1 (q₀ ^ (2 * e)) at hp_dvd
      rwa [he1_eq, mul_one, sigma_prime_pow_two_eq_f6 hq₀_pr] at hp_dvd
    have hp25 : P.p ^ 25 < 2 ^ 25 * n ^ 8 := by
      by_cases hqp : q₀ < P.p
      · exact (alpha_one_sqfree_gen_bounds hodd hperf P hα1 hq₀_m he1_eq hp_dvd_poly hqp).2.2.2.2
      · have hq₀_ne_p : q₀ ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀_m)
        have hp_lt_q₀ : P.p < q₀ := by omega
        obtain ⟨hm_eq1, _, _, _, _, _, _, _, _, _, hσm'_eq1, ht3, _, hσm'_lt1, _, _⟩ :=
          alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1_eq hp_dvd_poly
        have hq2_lt_m'2 : q₀ ^ 2 < (P.m / q₀) ^ 2 := by
          have h1 : 3 * q₀ ^ 2 ≤ (σ 1 ((P.m / q₀) ^ 2) / q₀ ^ 2) * q₀ ^ 2 :=
            Nat.mul_le_mul_right _ ht3
          omega
        have hp5_lt_n : P.p ^ 5 < n := by
          have hp4_lt : P.p ^ 4 < q₀ ^ 4 := Nat.pow_lt_pow_left hp_lt_q₀ (by decide)
          have hq4_lt_m2 : q₀ ^ 4 < P.m ^ 2 := by
            calc
              q₀ ^ 4 = q₀ ^ 2 * q₀ ^ 2 := by ring
              _ < q₀ ^ 2 * (P.m / q₀) ^ 2 := Nat.mul_lt_mul_of_pos_left hq2_lt_m'2 (pow_pos hq₀_pr.pos 2)
              _ = (q₀ * (P.m / q₀)) ^ 2 := by ring
              _ = P.m ^ 2 := by rw [← hm_eq1]
          calc
            P.p ^ 5 = P.p * P.p ^ 4 := by ring
            _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left (lt_trans hp4_lt hq4_lt_m2) P.hp_prime.pos
            _ = P.p ^ P.α * P.m ^ 2 := by rw [hα1, pow_one]
            _ = n := P.hn_eq.symm
        have hp25_n5 : P.p ^ 25 < n ^ 5 := by
          have h := Nat.pow_lt_pow_left hp5_lt_n (by decide : 5 ≠ 0)
          rwa [← pow_mul] at h
        have hn5_le : n ^ 5 ≤ 2 ^ 25 * n ^ 8 := by
          calc
            n ^ 5 ≤ n ^ 8 := Nat.pow_le_pow_right hperf.2 (by decide)
            _ ≤ 2 ^ 25 * n ^ 8 := Nat.le_mul_of_pos_left _ (by positivity)
        exact lt_of_lt_of_le hp25_n5 hn5_le
    have hrad100 : 3 ^ 25 * (radical n) ^ 100 < 20 ^ 25 * n ^ 58 := by
      have h25 := Nat.pow_lt_pow_left hrad4 (by decide : 25 ≠ 0)
      have hL : (3 * (radical n) ^ 4) ^ 25 = 3 ^ 25 * (radical n) ^ 100 := by ring
      have hR : (10 * P.p * n ^ 2) ^ 25 = 10 ^ 25 * P.p ^ 25 * n ^ 50 := by ring
      rw [hL, hR] at h25
      calc
        3 ^ 25 * (radical n) ^ 100 < 10 ^ 25 * P.p ^ 25 * n ^ 50 := h25
        _ = (10 ^ 25 * n ^ 50) * P.p ^ 25 := by ring
        _ < (10 ^ 25 * n ^ 50) * (2 ^ 25 * n ^ 8) :=
            Nat.mul_lt_mul_of_pos_left hp25 (Nat.mul_pos (pow_pos (by decide) 25) (pow_pos hperf.2 50))
        _ = 20 ^ 25 * n ^ 58 := by ring
    exact ⟨hrad4, hrad100⟩
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-- Sharp Subcase 2 (`|S| = 1`, `a ≥ 2`) parity elimination: proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_elim_case2_sharp_f6 {q r a B t t_B t_C : ℕ}
    (hq3 : 3 ≤ q) (hr_pr : r.Prime) (hr_od : Odd r) (hr3 : 3 ≤ r) (ha2 : 2 ≤ a)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (htC1 : 1 ≤ t_C) (ht_eq : t = t_B * t_C)
    (hσr : σ 1 (r ^ (2 * a)) = t_C * q ^ 2)
    (hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a))
    (hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have htB_le_t : t_B ≤ t := by
    rw [ht_eq]
    simpa only [mul_one] using Nat.mul_le_mul_left t_B htC1
  have ht13 : 13 ≤ t := le_trans htB13 htB_le_t
  set R : ℕ := r ^ (2 * a)
  set sig : ℕ := σ 1 R
  set Δ : ℕ := 2 * B ^ 2 * R - t_B * sig
  have hΔ_eq : 2 * B ^ 2 * R = t_B * sig + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom : 1 + (r - 1) * sig = r * R := by
    have h := sigma_one_prime_pow_geom_eq hr_pr (2 * a)
    rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r - 1) * R + t_B = t_B * r * R + (r - 1) * Δ := by
    calc
      2 * B ^ 2 * (r - 1) * R + t_B = (r - 1) * (2 * B ^ 2 * R) + t_B := by ring
      _ = (r - 1) * (t_B * sig + Δ) + t_B := by rw [hΔ_eq]
      _ = t_B * (1 + (r - 1) * sig) + (r - 1) * Δ := by ring
      _ = t_B * (r * R) + (r - 1) * Δ := by rw [hgeom]
      _ = t_B * r * R + (r - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r - 1) ≠ t_B * r := by
    intro heq
    have hod : Odd (t_B * r) := htB_od.mul hr_od
    have hev : Even (2 * B ^ 2 * (r - 1)) := ⟨B ^ 2 * (r - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  have h2q2_lt_3R : 2 * q ^ 2 < 3 * R := by
    have hq2_le : q ^ 2 ≤ sig := by
      rw [hσr]
      simpa only [one_mul] using Nat.mul_le_mul_right (q ^ 2) htC1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq2_le)
      (two_mul_sigma_lt_three_mul_f6 hr_pr hr3 (2 * a))
  rcases lt_or_gt_of_ne hne with h2A | h2B
  · have hR_lt_tB : R < t_B := by
      have h1 : (2 * B ^ 2 * (r - 1) + 1) * R ≤ t_B * r * R := Nat.mul_le_mul_right R (by omega)
      have h2 : (2 * B ^ 2 * (r - 1) + 1) * R = 2 * B ^ 2 * (r - 1) * R + R := by ring
      have h3 : 0 < (r - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have ht_le_t4 : t ≤ t ^ 4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by decide : 1 ≤ 4)
    have hq2_lt_2t : q ^ 2 < 2 * t := by omega
    omega
  · have hR_lt : R < 2 * r * t * q := by
      have h1 : (t_B * r + 1) * R ≤ 2 * B ^ 2 * (r - 1) * R := Nat.mul_le_mul_right R (by omega)
      have h2 : (t_B * r + 1) * R = t_B * r * R + R := by ring
      have hR_le : R < (r - 1) * Δ := by omega
      calc
        R < (r - 1) * Δ := hR_le
        _ < (r - 1) * (2 * t * q) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by omega)
        _ < r * (2 * t * q) := Nat.mul_lt_mul_of_pos_right (by omega)
            (Nat.mul_pos (by omega) (by omega))
        _ = 2 * r * t * q := by ring
    have hr4_le_R : r ^ 4 ≤ R := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hR3_lt : R ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : R ^ 4 < 16 * r ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hR_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r * t * q) ^ 4 = 16 * r ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hmul : R * R ^ 3 < R * (16 * t ^ 4 * q ^ 4) := by
        calc
          R * R ^ 3 = R ^ 4 := by ring
          _ < 16 * r ^ 4 * t ^ 4 * q ^ 4 := h4
          _ = r ^ 4 * (16 * t ^ 4 * q ^ 4) := by ring
          _ ≤ R * (16 * t ^ 4 * q ^ 4) := Nat.mul_le_mul_right _ hr4_le_R
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h8q6 : 8 * q ^ 6 < 27 * R ^ 3 := by
      have h := Nat.pow_lt_pow_left h2q2_lt_3R (by decide : 3 ≠ 0)
      have hlhs : (2 * q ^ 2) ^ 3 = 8 * q ^ 6 := by ring
      have hrhs : (3 * R) ^ 3 = 27 * R ^ 3 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (8 * q ^ 4) * q ^ 2 < (8 * q ^ 4) * (54 * t ^ 4) := by
      calc
        (8 * q ^ 4) * q ^ 2 = 8 * q ^ 6 := by ring
        _ < 27 * R ^ 3 := h8q6
        _ < 27 * (16 * t ^ 4 * q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
        _ = (8 * q ^ 4) * (54 * t ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul

/-- Sharp Subcase 5A helper: given `R₁ < 2 * t_B * r₂` and `a₂ ≥ 2`, deduces `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_elim_case5A_sharp_f6 {q r₁ a₁ r₂ a₂ t t_B t₁ t₂ : ℕ}
    (_hq3 : 3 ≤ q) (hr1_pr : r₁.Prime) (hr1_3 : 3 ≤ r₁)
    (hr2_pr : r₂.Prime) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hR1_lt : r₁ ^ (2 * a₁) < 2 * t_B * r₂) :
    q ^ 2 < 54 * t ^ 4 := by
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  have hR1_4 : R₁ ^ 4 < 16 * t_B ^ 4 * t₂ * q := by
    have h4 : R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left hR1_lt (by decide : 4 ≠ 0)
      have hrhs : (2 * t_B * r₂) ^ 4 = 16 * t_B ^ 4 * r₂ ^ 4 := by ring
      rwa [hrhs] at h
    have hr2_4_lt : r₂ ^ 4 < t₂ * q := by
      rw [← hσ2]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
        (prime_pow_lt_sigma_f6 hr2_pr (by omega))
    calc
      R₁ ^ 4 < 16 * t_B ^ 4 * r₂ ^ 4 := h4
      _ < 16 * t_B ^ 4 * (t₂ * q) := Nat.mul_lt_mul_of_pos_left hr2_4_lt (by positivity)
      _ = 16 * t_B ^ 4 * t₂ * q := by ring
  have h2q_lt : 2 * q < 3 * R₁ := by
    have hq_le : q ≤ σ 1 R₁ := by
      rw [hσ1]
      simpa only [one_mul] using Nat.mul_le_mul_right q ht1_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hq_le)
      (two_mul_sigma_lt_three_mul_f6 hr1_pr hr1_3 (2 * a₁))
  have hq3_lt : q ^ 3 < 81 * t_B ^ 4 * t₂ := by
    have h4 : 16 * q ^ 4 < 81 * R₁ ^ 4 := by
      have h := Nat.pow_lt_pow_left h2q_lt (by decide : 4 ≠ 0)
      have hlhs : (2 * q) ^ 4 = 16 * q ^ 4 := by ring
      have hrhs : (3 * R₁) ^ 4 = 81 * R₁ ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : (16 * q) * q ^ 3 < (16 * q) * (81 * t_B ^ 4 * t₂) := by
      calc
        (16 * q) * q ^ 3 = 16 * q ^ 4 := by ring
        _ < 81 * R₁ ^ 4 := h4
        _ < 81 * (16 * t_B ^ 4 * t₂ * q) := Nat.mul_lt_mul_of_pos_left hR1_4 (by decide)
        _ = (16 * q) * (81 * t_B ^ 4 * t₂) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have htB_le : t_B ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
    have h2 : t_B * 1 ≤ t_B * (t₁ * t₂) := Nat.mul_le_mul_left t_B h1
    linarith
  have ht2_le : t₂ ≤ t := by
    rw [ht_eq]
    have h1 : 1 ≤ t_B * t₁ := Nat.mul_pos (by omega) ht1_1
    have h2 : 1 * t₂ ≤ (t_B * t₁) * t₂ := Nat.mul_le_mul_right t₂ h1
    linarith
  have hq3_t5 : q ^ 3 < 81 * t ^ 5 := by
    have hle : t_B ^ 4 * t₂ ≤ t ^ 5 := by
      calc
        t_B ^ 4 * t₂ ≤ t ^ 4 * t := Nat.mul_le_mul (Nat.pow_le_pow_left htB_le 4) ht2_le
        _ = t ^ 5 := by ring
    calc
      q ^ 3 < 81 * (t_B ^ 4 * t₂) := by linarith
      _ ≤ 81 * t ^ 5 := Nat.mul_le_mul_left 81 hle
  have h6_lt : (q ^ 2) ^ 3 < (54 * t ^ 4) ^ 3 := by
    have hsq : q ^ 6 < 6561 * t ^ 10 := by
      have h := Nat.pow_lt_pow_left hq3_t5 (by decide : 2 ≠ 0)
      have hlhs : (q ^ 3) ^ 2 = q ^ 6 := by ring
      have hrhs : (81 * t ^ 5) ^ 2 = 6561 * t ^ 10 := by ring
      rwa [hlhs, hrhs] at h
    have ht13 : 13 ≤ t := le_trans htB13 htB_le
    have hconst : 6561 < 157464 * t ^ 2 := by
      have : 169 ≤ t ^ 2 := by nlinarith
      omega
    calc
      (q ^ 2) ^ 3 = q ^ 6 := by ring
      _ < 6561 * t ^ 10 := hsq
      _ < (157464 * t ^ 2) * t ^ 10 := Nat.mul_lt_mul_of_pos_right hconst (pow_pos (by omega) 10)
      _ = (54 * t ^ 4) ^ 3 := by ring
  by_contra hge
  exact not_lt_of_ge (Nat.pow_le_pow_left (Nat.le_of_not_lt hge) 3) h6_lt

/-- Sharp Subcase 5 (`|S| = 2`, `a₁ ≥ 2`, `a₂ ≥ 2`) parity elimination: proves `q ^ 2 < 54 * t ^ 4`. -/
private theorem parity_elim_case5_sharp_f6 {q r₁ a₁ r₂ a₂ B t t_B t₁ t₂ : ℕ}
    (hq3 : 3 ≤ q)
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (htB13 : 13 ≤ t_B) (htB_od : Odd t_B) (ht1_1 : 1 ≤ t₁) (ht2_1 : 1 ≤ t₂)
    (ht_eq : t = t_B * t₁ * t₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q)
    (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q)
    (hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂))
    (hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
      t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q) :
    q ^ 2 < 54 * t ^ 4 := by
  have ht_pos : 0 < t := by
    rw [ht_eq]
    exact Nat.mul_pos (Nat.mul_pos (by omega) ht1_1) ht2_1
  set R₁ : ℕ := r₁ ^ (2 * a₁)
  set R₂ : ℕ := r₂ ^ (2 * a₂)
  set sig₁ : ℕ := σ 1 R₁
  set sig₂ : ℕ := σ 1 R₂
  set Δ : ℕ := 2 * B ^ 2 * R₁ * R₂ - t_B * sig₁ * sig₂
  have hΔ_eq : 2 * B ^ 2 * R₁ * R₂ = t_B * sig₁ * sig₂ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hΔ_lt : Δ < 2 * t * q := by dsimp only [Δ]; omega
  have hgeom1 : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁)
    rwa [pow_succ'] at h
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂)
    rwa [pow_succ'] at h
  have hid : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
      t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) =
      t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by
    calc
      2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
          t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1)
        = (r₁ - 1) * (r₂ - 1) * (2 * B ^ 2 * R₁ * R₂) +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by ring
      _ = (r₁ - 1) * (r₂ - 1) * (t_B * sig₁ * sig₂ + Δ) +
            t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by rw [hΔ_eq]
      _ = t_B * ((1 + (r₁ - 1) * sig₁) * (1 + (r₂ - 1) * sig₂)) +
            (r₁ - 1) * (r₂ - 1) * Δ := by ring
      _ = t_B * ((r₁ * R₁) * (r₂ * R₂)) + (r₁ - 1) * (r₂ - 1) * Δ := by rw [hgeom1, hgeom2]
      _ = t_B * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by ring
  have hne : 2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) ≠ t_B * r₁ * r₂ := by
    intro heq
    have hod : Odd (t_B * r₁ * r₂) := (htB_od.mul hr1_od).mul hr2_od
    have hev : Even (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) := ⟨B ^ 2 * (r₁ - 1) * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with h5A | h5B
  · have hR1R2_lt : R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := by
      have h1 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) ≤
          (t_B * r₁ * r₂) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (t_B * r₁ * r₂) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ := by ring
      have h4 : 0 < (r₁ - 1) * (r₂ - 1) * Δ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hΔ_pos
      have hstep : R₁ * R₂ < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by omega
      have hsum_lt : (r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1 < r₁ * R₁ + r₂ * R₂ := by omega
      exact lt_trans hstep (Nat.mul_lt_mul_of_pos_left hsum_lt (by omega))
    rcases le_total (r₁ * R₁) (r₂ * R₂) with hle | hle
    · have hR1_lt : R₁ < 2 * t_B * r₂ := by
        have hmul : R₂ * R₁ < R₂ * (2 * t_B * r₂) := by
          calc
            R₂ * R₁ = R₁ * R₂ := by ring
            _ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₂ * R₂)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₂ * (2 * t_B * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_elim_case5A_sharp_f6 hq3 hr1_pr hr1_3 hr2_pr ha2_2 htB13 ht1_1 ht2_1
        ht_eq hσ1 hσ2 hR1_lt
    · have hR2_lt : R₂ < 2 * t_B * r₁ := by
        have hmul : R₁ * R₂ < R₁ * (2 * t_B * r₁) := by
          calc
            R₁ * R₂ < t_B * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ t_B * (2 * (r₁ * R₁)) := Nat.mul_le_mul_left t_B (by omega)
            _ = R₁ * (2 * t_B * r₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact parity_elim_case5A_sharp_f6 hq3 hr2_pr hr2_3 hr1_pr ha1_2 htB13 ht2_1 ht1_1
        (by rw [ht_eq]; ring) hσ2 hσ1 hR2_lt
  · have hR1R2_lt : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * (2 * t * q) := by
      have h1 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) ≤
          (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) :=
        Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (t_B * r₁ * r₂ + 1) * (R₁ * R₂) = t_B * r₁ * r₂ * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (2 * B ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) =
          2 * B ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ := by ring
      have hpos : 0 < t_B * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) :=
        Nat.mul_pos (by omega) (by omega)
      have hstep : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * Δ := by omega
      exact lt_trans hstep
        (Nat.mul_lt_mul_of_pos_left hΔ_lt (Nat.mul_pos (by omega) (by omega)))
    have hsig_lt : sig₁ * sig₂ < 2 * r₁ * r₂ * t * q := by
      have hmul : ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂) <
          ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by
        calc
          ((r₁ - 1) * (r₂ - 1)) * (sig₁ * sig₂)
            = ((r₁ - 1) * sig₁) * ((r₂ - 1) * sig₂) := by ring
          _ < (r₁ * R₁) * (r₂ * R₂) := Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
          _ = (r₁ * r₂) * (R₁ * R₂) := by ring
          _ < (r₁ * r₂) * ((r₁ - 1) * (r₂ - 1) * (2 * t * q)) :=
              Nat.mul_lt_mul_of_pos_left hR1R2_lt (Nat.mul_pos hr1_pr.pos hr2_pr.pos)
          _ = ((r₁ - 1) * (r₂ - 1)) * (2 * r₁ * r₂ * t * q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hsig3_lt : (sig₁ * sig₂) ^ 3 < 16 * t ^ 4 * q ^ 4 := by
      have h4 : (sig₁ * sig₂) ^ 4 < 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by
        have h := Nat.pow_lt_pow_left hsig_lt (by decide : 4 ≠ 0)
        have hrhs : (2 * r₁ * r₂ * t * q) ^ 4 = 16 * r₁ ^ 4 * r₂ ^ 4 * t ^ 4 * q ^ 4 := by ring
        rwa [hrhs] at h
      have hr1_4_lt : r₁ ^ 4 < sig₁ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
          (prime_pow_lt_sigma_f6 hr1_pr (by omega))
      have hr2_4_lt : r₂ ^ 4 < sig₂ :=
        lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
          (prime_pow_lt_sigma_f6 hr2_pr (by omega))
      have hprod_lt : r₁ ^ 4 * r₂ ^ 4 < sig₁ * sig₂ :=
        Nat.mul_lt_mul_of_lt_of_lt hr1_4_lt hr2_4_lt
      have hmul : (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) := by
        calc
          (sig₁ * sig₂) * (sig₁ * sig₂) ^ 3 = (sig₁ * sig₂) ^ 4 := by ring
          _ < (r₁ ^ 4 * r₂ ^ 4) * (16 * t ^ 4 * q ^ 4) := by linarith
          _ < (sig₁ * sig₂) * (16 * t ^ 4 * q ^ 4) :=
              Nat.mul_lt_mul_of_pos_right hprod_lt
                (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) 4)) (pow_pos (by omega) 4))
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq2_le : q ^ 2 ≤ sig₁ * sig₂ := by
      rw [hσ1, hσ2]
      have h1 : 1 ≤ t₁ * t₂ := Nat.mul_pos ht1_1 ht2_1
      have h2 : 1 * q ^ 2 ≤ (t₁ * t₂) * q ^ 2 := Nat.mul_le_mul_right (q ^ 2) h1
      linarith
    have hq2_lt : q ^ 2 < 16 * t ^ 4 := by
      have hmul : q ^ 4 * q ^ 2 < q ^ 4 * (16 * t ^ 4) := by
        calc
          q ^ 4 * q ^ 2 = (q ^ 2) ^ 3 := by ring
          _ ≤ (sig₁ * sig₂) ^ 3 := Nat.pow_le_pow_left hq2_le 3
          _ < 16 * t ^ 4 * q ^ 4 := hsig3_lt
          _ = q ^ 4 * (16 * t ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega

/-- Unconditional `e₀ = 1, q₀ ≡ 2 (mod 3)` sharp `4/13` Euler-prime bound (`0.3077 < 8/25 = 0.32`),
valid even when `k = 1` (e.g. `q₀ = 59`) and when `P.p < q₀`! -/
theorem alpha_one_e1_q0_mod3_eq2_four_thirteenths
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (he1 : P.m.factorization q₀ = 1)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hmod2 : q₀ % 3 = 2) :
    P.p ^ 13 < 6561 * n ^ 4 := by
  classical
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
  have hq₀_od : Odd q₀ := by
    have hq_dvd_n : q₀ ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀_m) (by decide)) _
    exact odd_of_dvd_odd_f6 hodd hq_dvd_n
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_pr.two_le; have := Nat.odd_iff.mp hq₀_od; omega
  have hp_dvd_poly : P.p ∣ q₀ ^ 2 + q₀ + 1 := by
    rwa [he1, mul_one, sigma_prime_pow_two_eq_f6 hq₀_pr] at hp_dvd
  obtain ⟨hm_eq, hm'_pos, hcop_qm', _, hω_m', hpk, hk1, hk_od, _, _, hσm'_eq, ht3, ht_od,
    hσm'_lt, h2m'2, h2n⟩ :=
    alpha_one_e_eq_one_decomp hodd hperf P hα1 hq₀_m he1 hp_dvd_poly
  set m' : ℕ := P.m / q₀
  set k : ℕ := (q₀ ^ 2 + q₀ + 1) / P.p
  set t : ℕ := σ 1 (m' ^ 2) / q₀ ^ 2
  by_cases hqp : q₀ < P.p
  · -- Main case `q₀ < P.p`: prove `q₀ ^ 2 < 54 * t ^ 4` via Subcases 2 and 5 only.
    have hq2_lt_54t4 : q₀ ^ 2 < 54 * t ^ 4 := by
      by_cases hq_dvd_t : q₀ ∣ t
      · have hq_le_t : q₀ ≤ t := Nat.le_of_dvd (by omega) hq_dvd_t
        have hq2_le : q₀ ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hq_le_t 2
        have ht2_le : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have ht4_pos : 0 < t ^ 4 := pow_pos (by omega) 4
        omega
      · have hk_le : k ≤ q₀ - 2 := by
          have hp_od : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
          have hqp2 : q₀ + 2 ≤ P.p := by
            have := Nat.odd_iff.mp hq₀_od
            have := Nat.odd_iff.mp hp_od
            omega
          have hk_lt_q : k < q₀ := by
            by_contra hge
            have hprod : (q₀ + 2) * q₀ ≤ P.p * k := Nat.mul_le_mul hqp2 (by omega)
            have h1 : (q₀ + 2) * q₀ = q₀ ^ 2 + 2 * q₀ := by ring
            omega
          have := Nat.odd_iff.mp hk_od
          have := Nat.odd_iff.mp hq₀_od
          omega
        have h2m'2_upper : 2 * m' ^ 2 < σ 1 (m' ^ 2) + 2 * t * q₀ := by
          have h1 : 2 * m' ^ 2 = t * (q₀ ^ 2 + q₀ + 1 + k) := by
            calc
              2 * m' ^ 2 = k * t * (P.p + 1) := h2m'2
              _ = t * (P.p * k + k) := by ring
              _ = t * (q₀ ^ 2 + q₀ + 1 + k) := by rw [hpk]
          have h2 : q₀ ^ 2 + q₀ + 1 + k < q₀ ^ 2 + 2 * q₀ := by omega
          calc
            2 * m' ^ 2 = t * (q₀ ^ 2 + q₀ + 1 + k) := h1
            _ < t * (q₀ ^ 2 + 2 * q₀) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
            _ = t * q₀ ^ 2 + 2 * t * q₀ := by ring
            _ = σ 1 (m' ^ 2) + 2 * t * q₀ := by rw [hσm'_eq]
        set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)))
        have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
        have hm'2_prod : σ 1 (m' ^ 2) = ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
          sigma_sq_eq_prod_components_f6 hm'_pos
        have hS_nonempty : S.Nonempty := by
          have hq_dvd_prod : q₀ ∣ ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) := by
            rw [← hm'2_prod, hσm'_eq]; exact ⟨t * q₀, by ring⟩
          obtain ⟨r, hr_mem, hqr⟩ := prime_dvd_finset_prod_f6 m'.primeFactors _ hq₀_pr hq_dvd_prod
          exact ⟨r, Finset.mem_filter.mpr ⟨hr_mem, hqr⟩⟩
        have hS_card_le2 : S.card ≤ 2 := by
          have hq_card_dvd : q₀ ^ S.card ∣ σ 1 (m' ^ 2) := by
            have h1 : (∏ _r ∈ S, q₀) ∣ ∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r)) :=
              Finset.prod_dvd_prod_of_dvd _ _ fun r hr ↦ (Finset.mem_filter.mp hr).2
            have h2 : (∏ r ∈ S, σ 1 (r ^ (2 * m'.factorization r))) ∣
                ∏ r ∈ m'.primeFactors, σ 1 (r ^ (2 * m'.factorization r)) :=
              ⟨∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)), by
                rw [mul_comm, Finset.prod_sdiff hS_sub]⟩
            rw [Finset.prod_const] at h1
            rw [hm'2_prod]
            exact dvd_trans h1 h2
          have hcop_qt : Nat.Coprime (q₀ ^ S.card) t :=
            (hq₀_pr.coprime_iff_not_dvd.mpr hq_dvd_t).pow_left S.card
          exact (Nat.pow_dvd_pow_iff_le_right hq₀_pr.one_lt).mp
            (hcop_qt.dvd_of_dvd_mul_left (hσm'_eq ▸ hq_card_dvd))
        set B : ℕ := ∏ r ∈ m'.primeFactors \ S, r ^ m'.factorization r
        set C : ℕ := ∏ r ∈ S, r ^ m'.factorization r
        have hm'_BC : m' = B * C := by
          dsimp only [B, C]
          rw [Finset.prod_sdiff hS_sub, ← Nat.support_factorization m']
          exact (Nat.prod_factorization_pow_eq_self hm'_pos.ne').symm
        have hpr_all : ∀ r ∈ m'.primeFactors, r.Prime ∧ Odd r ∧ 3 ≤ r ∧ 1 ≤ m'.factorization r := by
          intro r hr
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
          have hr_dvd_n : r ∣ n := by
            have hr_dvd_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' q₀
            conv_rhs => rw [P.hn_eq]
            exact dvd_mul_of_dvd_right (dvd_pow hr_dvd_m (by decide)) _
          have hr_od : Odd r := odd_of_dvd_odd_f6 hodd hr_dvd_n
          have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
          have hfa : 1 ≤ m'.factorization r :=
            (hr_pr.dvd_iff_one_le_factorization hm'_pos.ne').mp hr_dvd_m'
          exact ⟨hr_pr, hr_od, hr3, hfa⟩
        have hge2_of_S : ∀ r ∈ S, 2 ≤ m'.factorization r := by
          intro r hr
          have hr_in := hS_sub hr
          obtain ⟨hr_pr, _, _, hfa1⟩ := hpr_all r hr_in
          by_contra hlt
          have hfa_eq1 : m'.factorization r = 1 := by omega
          have hq_dvd_r : q₀ ∣ σ 1 (r ^ (2 * m'.factorization r)) := (Finset.mem_filter.mp hr).2
          rw [hfa_eq1, mul_one, sigma_prime_pow_two_eq_f6 hr_pr] at hq_dvd_r
          exact not_dvd_sq_add_add_one_of_mod3_eq2_f6 hq₀_pr hq₀_od hmod2 hq_dvd_r
        have hcop_BC : Nat.Coprime B C :=
          coprime_prod_prime_pow_f6 (m'.primeFactors \ S) S _ _ Finset.sdiff_disjoint
            (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
            (fun r hr ↦ (hpr_all r (hS_sub hr)).1)
        have hB_pos : 0 < B :=
          Finset.prod_pos fun r hr ↦ pow_pos (hpr_all r (Finset.mem_sdiff.mp hr).1).1.pos _
        have hB3 : 3 ≤ B := by
          have hcard_sdiff : (m'.primeFactors \ S).card = omega m' - S.card := by
            unfold omega; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS_sub]
          obtain ⟨b₀, hb_mem⟩ := Finset.card_pos.mp (by omega : 0 < (m'.primeFactors \ S).card)
          obtain ⟨_, _, hb3, hb_e⟩ := hpr_all b₀ (Finset.mem_sdiff.mp hb_mem).1
          exact le_trans hb3 (Nat.le_of_dvd hB_pos
            (dvd_trans (dvd_pow_self b₀ (by omega)) (Finset.dvd_prod_of_mem _ hb_mem)))
        set t_B : ℕ := σ 1 (B ^ 2)
        have htB13 : 13 ≤ t_B := thirteen_le_sigma_sq_of_three_le_f6 hB3
        have hσm'_BC : σ 1 (m' ^ 2) = t_B * σ 1 (C ^ 2) := by
          have hm'2_BC : m' ^ 2 = B ^ 2 * C ^ 2 := by rw [hm'_BC]; ring
          rw [hm'2_BC, isMultiplicative_sigma.map_mul_of_coprime (hcop_BC.pow 2 2)]
        have htB_od : Odd t_B := by
          have hσm'_od : Odd (σ 1 (m' ^ 2)) := by rw [hσm'_eq]; exact ht_od.mul hq₀_od.pow
          exact odd_of_dvd_odd_f6 hσm'_od ⟨σ 1 (C ^ 2), hσm'_BC⟩
        have hcop_q_tB : Nat.Coprime q₀ t_B := by
          have hB2_eq : B ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
            dsimp only [B]; rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
          have htB_prod : t_B = ∏ r ∈ m'.primeFactors \ S, σ 1 (r ^ (2 * m'.factorization r)) := by
            dsimp only [t_B]; rw [hB2_eq]
            exact sigma_one_prod_prime_pow_f6 _ _
              (fun r hr ↦ (hpr_all r (Finset.mem_sdiff.mp hr).1).1)
          rw [htB_prod]
          refine Nat.Coprime.prod_right fun r hr ↦ ?_
          exact hq₀_pr.coprime_iff_not_dvd.mpr fun hdiv ↦
            (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hr).1, hdiv⟩)
        have hS_cases : S.card = 1 ∨ S.card = 2 := by
          have := hS_nonempty.card_pos; omega
        rcases hS_cases with hcard1 | hcard2
        · obtain ⟨r, hS_eq⟩ := Finset.card_eq_one.mp hcard1
          have hr_S : r ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self r
          obtain ⟨hr_pr, hr_od, hr3, _⟩ := hpr_all r (hS_sub hr_S)
          have ha2 : 2 ≤ m'.factorization r := hge2_of_S r hr_S
          set a : ℕ := m'.factorization r
          have hC_eq : C = r ^ a := by dsimp only [C, a]; rw [hS_eq, Finset.prod_singleton]
          have hC2_eq : C ^ 2 = r ^ (2 * a) := by rw [hC_eq, ← pow_mul, mul_comm]
          have hq2_dvd_σC : q₀ ^ 2 ∣ σ 1 (r ^ (2 * a)) :=
            (hcop_q_tB.pow_left 2).dvd_of_dvd_mul_left
              ⟨t, by rw [← hC2_eq, ← hσm'_BC, hσm'_eq]; ring⟩
          set t_C : ℕ := σ 1 (r ^ (2 * a)) / q₀ ^ 2
          have hσr_eq : σ 1 (r ^ (2 * a)) = t_C * q₀ ^ 2 := (Nat.div_mul_cancel hq2_dvd_σC).symm
          have ht_eq : t = t_B * t_C := by
            have hmul : q₀ ^ 2 * t = q₀ ^ 2 * (t_B * t_C) := by
              calc
                q₀ ^ 2 * t = t * q₀ ^ 2 := by ring
                _ = σ 1 (m' ^ 2) := hσm'_eq.symm
                _ = t_B * (t_C * q₀ ^ 2) := by rw [hσm'_BC, hC2_eq, hσr_eq]
                _ = q₀ ^ 2 * (t_B * t_C) := by ring
            exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos 2) hmul
          have htC1 : 1 ≤ t_C := by
            rcases Nat.eq_zero_or_pos t_C with h0 | hpos
            · rw [h0, mul_zero] at ht_eq; omega
            · exact hpos
          have hmaster_gt : t_B * σ 1 (r ^ (2 * a)) < 2 * B ^ 2 * r ^ (2 * a) := by
            have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
            rw [← h1, ← hC2_eq, ← hσm'_BC]; exact hσm'_lt
          have hmaster_lt : 2 * B ^ 2 * r ^ (2 * a) < t_B * σ 1 (r ^ (2 * a)) + 2 * t * q₀ := by
            have h1 : 2 * m' ^ 2 = 2 * B ^ 2 * r ^ (2 * a) := by rw [hm'_BC, mul_pow, hC2_eq]; ring
            rw [← h1, ← hC2_eq, ← hσm'_BC]; exact h2m'2_upper
          exact parity_elim_case2_sharp_f6 hq₀3 hr_pr hr_od hr3 ha2 htB13 htB_od htC1 ht_eq
            hσr_eq hmaster_gt hmaster_lt
        · obtain ⟨r₁, r₂, hr_ne, hS_eq⟩ := Finset.card_eq_two.mp hcard2
          have hr1_S : r₁ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_self r₁ {r₂}
          have hr2_S : r₂ ∈ S := by rw [hS_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self r₂)
          obtain ⟨hr1_pr, hr1_od, hr1_3, _⟩ := hpr_all r₁ (hS_sub hr1_S)
          obtain ⟨hr2_pr, hr2_od, hr2_3, _⟩ := hpr_all r₂ (hS_sub hr2_S)
          have ha1_2 : 2 ≤ m'.factorization r₁ := hge2_of_S r₁ hr1_S
          have ha2_2 : 2 ≤ m'.factorization r₂ := hge2_of_S r₂ hr2_S
          set a₁ : ℕ := m'.factorization r₁
          set a₂ : ℕ := m'.factorization r₂
          have hC_eq : C = r₁ ^ a₁ * r₂ ^ a₂ := by dsimp only [C, a₁, a₂]; rw [hS_eq, Finset.prod_pair hr_ne]
          have hC2_eq : C ^ 2 = r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
            rw [hC_eq, mul_pow, ← pow_mul, ← pow_mul, mul_comm a₁ 2, mul_comm a₂ 2]
          have hcop_r1r2 : Nat.Coprime (r₁ ^ (2 * a₁)) (r₂ ^ (2 * a₂)) :=
            ((Nat.coprime_primes hr1_pr hr2_pr).mpr hr_ne).pow (2 * a₁) (2 * a₂)
          have hσC_eq : σ 1 (C ^ 2) = σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by
            rw [hC2_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_r1r2]
          have hq_dvd_σ1 : q₀ ∣ σ 1 (r₁ ^ (2 * a₁)) := (Finset.mem_filter.mp hr1_S).2
          have hq_dvd_σ2 : q₀ ∣ σ 1 (r₂ ^ (2 * a₂)) := (Finset.mem_filter.mp hr2_S).2
          set t₁ : ℕ := σ 1 (r₁ ^ (2 * a₁)) / q₀
          set t₂ : ℕ := σ 1 (r₂ ^ (2 * a₂)) / q₀
          have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = t₁ * q₀ := (Nat.div_mul_cancel hq_dvd_σ1).symm
          have hσ2_eq : σ 1 (r₂ ^ (2 * a₂)) = t₂ * q₀ := (Nat.div_mul_cancel hq_dvd_σ2).symm
          have ht_eq : t = t_B * t₁ * t₂ := by
            have hmul : q₀ ^ 2 * t = q₀ ^ 2 * (t_B * t₁ * t₂) := by
              calc
                q₀ ^ 2 * t = t * q₀ ^ 2 := by ring
                _ = σ 1 (m' ^ 2) := hσm'_eq.symm
                _ = t_B * ((t₁ * q₀) * (t₂ * q₀)) := by rw [hσm'_BC, hσC_eq, hσ1_eq, hσ2_eq]
                _ = q₀ ^ 2 * (t_B * t₁ * t₂) := by ring
            exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos 2) hmul
          have ht1_1 : 1 ≤ t₁ := by
            rcases Nat.eq_zero_or_pos t₁ with h0 | hpos
            · rw [h0, mul_zero, zero_mul] at ht_eq; omega
            · exact hpos
          have ht2_1 : 1 ≤ t₂ := by
            rcases Nat.eq_zero_or_pos t₂ with h0 | hpos
            · rw [h0, mul_zero] at ht_eq; omega
            · exact hpos
          have hmaster_gt : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
              2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
            have hlhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
              rw [hσm'_BC, hσC_eq]; ring
            have hrhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
              rw [hm'_BC, mul_pow, hC2_eq]; ring
            rw [hlhs, hrhs]; exact hσm'_lt
          have hmaster_lt : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) <
              t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) + 2 * t * q₀ := by
            have hlhs : 2 * B ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) = 2 * m' ^ 2 := by
              rw [hm'_BC, mul_pow, hC2_eq]; ring
            have hrhs : t_B * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) = σ 1 (m' ^ 2) := by
              rw [hσm'_BC, hσC_eq]; ring
            rw [hlhs, hrhs]; exact h2m'2_upper
          exact parity_elim_case5_sharp_f6 hq₀3 hr1_pr hr1_od hr1_3 ha1_2 hr2_pr hr2_od hr2_3 ha2_2
            htB13 htB_od ht1_1 ht2_1 ht_eq hσ1_eq hσ2_eq hmaster_gt hmaster_lt
    -- Assemble `P.p ^ 13 < 6561 * n ^ 4` from `q₀ ^ 2 < 54 * t ^ 4`, `k * t * p^2 * q₀^2 < 2 * n`,
    -- and `2 * p < 3 * q₀ ^ 2`.
    have h2n_gt : t * P.p ^ 2 * q₀ ^ 2 < 2 * n := by
      have hk_le : t * P.p ^ 2 * q₀ ^ 2 ≤ k * t * P.p ^ 2 * q₀ ^ 2 := by
        have h1 : 1 * (t * P.p ^ 2 * q₀ ^ 2) ≤ k * (t * P.p ^ 2 * q₀ ^ 2) :=
          Nat.mul_le_mul_right _ hk1
        linarith
      have hkt : k * t * P.p ^ 2 * q₀ ^ 2 < 2 * n := by
        rw [h2n, ← hpk]
        have hpos : 0 < q₀ ^ 2 * (P.p * k) * t :=
          Nat.mul_pos (Nat.mul_pos (pow_pos hq₀_pr.pos 2) (Nat.mul_pos P.hp_prime.pos hk1)) (by omega)
        calc
          k * t * P.p ^ 2 * q₀ ^ 2 = (q₀ ^ 2 * (P.p * k) * t) * P.p := by ring
          _ < (q₀ ^ 2 * (P.p * k) * t) * (P.p + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos
      exact lt_of_le_of_lt hk_le hkt
    have hp8_q10 : P.p ^ 8 * q₀ ^ 10 < 864 * n ^ 4 := by
      have hpow4 : t ^ 4 * P.p ^ 8 * q₀ ^ 8 < 16 * n ^ 4 := by
        have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
        have hL : (t * P.p ^ 2 * q₀ ^ 2) ^ 4 = t ^ 4 * P.p ^ 8 * q₀ ^ 8 := by ring
        have hR : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
        rwa [hL, hR] at h
      have hmul : t ^ 4 * (P.p ^ 8 * q₀ ^ 10) < t ^ 4 * (864 * n ^ 4) := by
        calc
          t ^ 4 * (P.p ^ 8 * q₀ ^ 10) = (t ^ 4 * P.p ^ 8 * q₀ ^ 8) * q₀ ^ 2 := by ring
          _ < (16 * n ^ 4) * (54 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt hpow4 hq2_lt_54t4
          _ = t ^ 4 * (864 * n ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2p_lt : 2 * P.p < 3 * q₀ ^ 2 := by
      have hp_le : P.p ≤ q₀ ^ 2 + q₀ + 1 := by
        rw [← hpk]; exact Nat.le_mul_of_pos_right P.p hk1
      have h3q : 2 * (q₀ ^ 2 + q₀ + 1) < 3 * q₀ ^ 2 := by
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hq₀3
        have hid : 2 * ((3 + x) ^ 2 + (3 + x) + 1) + (x ^ 2 + 4 * x + 1) = 3 * (3 + x) ^ 2 := by ring
        omega
      omega
    have h32p5 : 32 * P.p ^ 5 < 243 * q₀ ^ 10 := by
      have h := Nat.pow_lt_pow_left h2p_lt (by decide : 5 ≠ 0)
      have hL : (2 * P.p) ^ 5 = 32 * P.p ^ 5 := by ring
      have hR : (3 * q₀ ^ 2) ^ 5 = 243 * q₀ ^ 10 := by ring
      rwa [hL, hR] at h
    have hmul : 32 * P.p ^ 13 < 32 * (6561 * n ^ 4) := by
      calc
        32 * P.p ^ 13 = P.p ^ 8 * (32 * P.p ^ 5) := by ring
        _ < P.p ^ 8 * (243 * q₀ ^ 10) := Nat.mul_lt_mul_of_pos_left h32p5 (pow_pos P.hp_prime.pos 8)
        _ = 243 * (P.p ^ 8 * q₀ ^ 10) := by ring
        _ < 243 * (864 * n ^ 4) := Nat.mul_lt_mul_of_pos_left hp8_q10 (by decide)
        _ = 32 * (6561 * n ^ 4) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  · -- Edge case `P.p < q₀`: `P.p ^ 5 < n` directly!
    have hq₀_ne_p : q₀ ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq₀_m)
    have hp_lt_q₀ : P.p < q₀ := by omega
    have hq2_lt_m'2 : q₀ ^ 2 < m' ^ 2 := by
      have h1 : 3 * q₀ ^ 2 ≤ t * q₀ ^ 2 := Nat.mul_le_mul_right _ ht3
      omega
    have hp5_lt_n : P.p ^ 5 < n := by
      have hp4_lt : P.p ^ 4 < q₀ ^ 4 := Nat.pow_lt_pow_left hp_lt_q₀ (by decide)
      have hq4_lt_m2 : q₀ ^ 4 < P.m ^ 2 := by
        calc
          q₀ ^ 4 = q₀ ^ 2 * q₀ ^ 2 := by ring
          _ < q₀ ^ 2 * m' ^ 2 := Nat.mul_lt_mul_of_pos_left hq2_lt_m'2 (pow_pos hq₀_pr.pos 2)
          _ = (q₀ * m') ^ 2 := by ring
          _ = P.m ^ 2 := by rw [← hm_eq]
      calc
        P.p ^ 5 = P.p * P.p ^ 4 := by ring
        _ < P.p * P.m ^ 2 := Nat.mul_lt_mul_of_pos_left (lt_trans hp4_lt hq4_lt_m2) P.hp_prime.pos
        _ = P.p ^ P.α * P.m ^ 2 := by rw [hα1, pow_one]
        _ = n := P.hn_eq.symm
    have hp15_n3 : P.p ^ 15 < n ^ 3 := by
      have h := Nat.pow_lt_pow_left hp5_lt_n (by decide : 3 ≠ 0)
      rwa [← pow_mul] at h
    have hp13_le : P.p ^ 13 ≤ P.p ^ 15 := Nat.pow_le_pow_right P.hp_prime.pos (by decide)
    have hn3_le : n ^ 3 ≤ 6561 * n ^ 4 := by
      calc
        n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hperf.2 (by decide)
        _ ≤ 6561 * n ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
    exact lt_of_le_of_lt hp13_le (lt_of_lt_of_le hp15_n3 hn3_le)

/-! ### Block 2 (`F6B-1` & `F6C-1`) — Single-Triple `EffectiveABC` Engine (ZERO `Poly = 0`!) -/

private theorem radical_le_of_dvd_f6 {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    radical a ≤ radical b := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono hab hb.ne')
    fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le

private theorem radical_le_self_f6 {a : ℕ} (ha : 0 < a) : radical a ≤ a :=
  Nat.le_of_dvd ha (radical_dvd_self ha.ne').1

private theorem nthLargestPrimeFactor_lt_of_euler_lt_f6 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {C γ : ℝ} (hC1 : 1 ≤ C) (hγ : (1 / 4 : ℝ) ≤ γ)
    (hp : (P.p : ℝ) < C * (n : ℝ) ^ γ) :
    (nthLargestPrimeFactor n 1 : ℝ) < C * (n : ℝ) ^ γ := by
  have hn_pf_ne : n.primeFactors.Nonempty := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact ⟨P.p, Finset.mem_insert_self _ _⟩
  set r₁ : ℕ := nthLargestPrimeFactor n 1
  have hr₁_mem : r₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
  by_cases hr₁_p : r₁ = P.p
  · rwa [hr₁_p]
  · have hr₁_pow4 : r₁ ^ 4 < n :=
      non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr₁_mem hr₁_p
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hr₁_real : (r₁ : ℝ) ^ (4 : ℝ) < (n : ℝ) := by
      have hc : ((r₁ ^ 4 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr₁_pow4
      simpa only [Nat.cast_pow, Real.rpow_ofNat] using hc
    have hr₁_lt_quarter : (r₁ : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_lt_rpow (by positivity) hr₁_real (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_mul (Nat.cast_nonneg r₁)] at h
      norm_num at h
      exact h
    have hmono : (n : ℝ) ^ (1 / 4 : ℝ) ≤ C * (n : ℝ) ^ γ := by
      calc
        (n : ℝ) ^ (1 / 4 : ℝ) = 1 * (n : ℝ) ^ (1 / 4 : ℝ) := (one_mul _).symm
        _ ≤ C * (n : ℝ) ^ γ := mul_le_mul hC1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 hγ)
            (Real.rpow_nonneg hn_pos.le _) (by linarith)
    exact lt_of_lt_of_le hr₁_lt_quarter hmono

/-- Primitive single `abc` triple `(A, B, C)` with double-radical cancellation `rad(k*h') ≤ rad(m')`
for any `α = 1` Euler generator `q₀ ∈ P.m.primeFactors`. -/
private theorem alpha_one_euler_abc_primitive_triple_f6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    let h := (P.p + 1) / 2
    let f := h.factorization q₀
    let h' := h / q₀ ^ f
    let A := q₀ ^ (2 * e + 1 - f)
    let B := (k * (q₀ - 1) - 1) / q₀ ^ f
    let C := 2 * k * (q₀ - 1) * h'
    0 < A ∧ 0 < B ∧ A + B = C ∧ Nat.Coprime A B ∧ Nat.Coprime A C ∧
    2 * k * q₀ * P.p < 3 * (q₀ ^ f * C) ∧
    q₀ ^ f * radical (A * B * C) < 2 * k * q₀ ^ 3 * radical m' ∧
    P.p < A ∧
    2 * k * P.p ^ 2 * m' ^ 2 < 3 * n ∧
    q₀ ^ (2 * e) < k * P.p := by
  intro e k m' h f h' A B C
  obtain ⟨hq₀_pr, _, hq₀3, he1, hm_eq, hm'_pos, hcop_qm', hσq_eq, hk1, _, hcop_qk,
    h2h, _, hd_eq, hm2_hd, _⟩ := alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  set b := 2 * e - f
  have hb1 : 1 ≤ b := hqb.1
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hq2p_lt : (q₀ - 2) * P.p < q₀ * q₀ ^ b := hqb.2.2.1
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
      calc
        q₀ ^ (2 * e) * m' ^ 2 = P.m ^ 2 := by rw [hm_eq]; ring
        _ = h * (k * σ 1 (m' ^ 2)) := by rw [hm2_hd, hd_eq]
        _ = (q₀ ^ f * h') * (k * (t * q₀ ^ b)) := by rw [hh_eq, hσm'_eq]
        _ = (q₀ ^ f * q₀ ^ b) * (h' * k * t) := by ring
        _ = q₀ ^ (2 * e) * (h' * k * t) := by rw [← pow_add, show f + b = 2 * e by dsimp only [b]; omega]
    exact Nat.mul_left_cancel (pow_pos hq₀_pr.pos (2 * e)) hmul
  have hrad_kh' : radical (k * h') ≤ radical m' := by
    have hdvd : k * h' ∣ m' ^ 2 := ⟨t, by rw [hm'2_eq]; ring⟩
    exact le_trans (radical_le_of_dvd_f6 (pow_pos hm'_pos 2) hdvd) (radical_pow_le 2)
  have hgeom : 1 + (q₀ - 1) * (k * P.p) = q₀ ^ (2 * e + 1) := by
    rw [← hσq_eq]; exact sigma_one_prime_pow_geom_eq hq₀_pr (2 * e)
  have h2_le : 2 ≤ k * (q₀ - 1) := Nat.mul_le_mul hk1 (by omega : 2 ≤ q₀ - 1)
  change 2 * h = P.p + 1 at h2h
  have hsum_eq : q₀ ^ (2 * e + 1) + (k * (q₀ - 1) - 1) = q₀ ^ f * C := by
    have hsub : 1 + (k * (q₀ - 1) - 1) = k * (q₀ - 1) := by omega
    calc
      q₀ ^ (2 * e + 1) + (k * (q₀ - 1) - 1)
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
      calc
        q₀ ^ f * (A + B) = q₀ ^ f * q₀ ^ (2 * e + 1 - f) + q₀ ^ f * B := by
            dsimp only [A]; ring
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
  have hcop_AC : Nat.Coprime A C := hcop_qC.pow_left _
  have hcop_AB : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg : Nat.gcd A B ∣ Nat.gcd A C :=
      Nat.dvd_gcd (Nat.gcd_dvd_left A B) (hAB_eq_C ▸ dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B))
    rw [hcop_AC.gcd_eq_one] at hg
    exact Nat.eq_one_of_dvd_one hg
  have hC_lb : 2 * k * q₀ * P.p < 3 * (q₀ ^ f * C) := by
    have hqfC : q₀ ^ f * C = k * (q₀ - 1) * (P.p + 1) := by
      dsimp only [C]; rw [← h2h, hh_eq]; ring
    have h1 : k * (q₀ - 1) * P.p < q₀ ^ f * C := by
      rw [hqfC]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self P.p) (Nat.mul_pos hk1 (by omega))
    calc
      2 * k * q₀ * P.p = (2 * q₀) * (k * P.p) := by ring
      _ ≤ (3 * (q₀ - 1)) * (k * P.p) := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (k * (q₀ - 1) * P.p) := by ring
      _ < 3 * (q₀ ^ f * C) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
  have hrad_ub : q₀ ^ f * radical (A * B * C) < 2 * k * q₀ ^ 3 * radical m' := by
    have hC_pos : 0 < C := by
      change A + B = C at hAB_eq_C
      rw [← hAB_eq_C]
      exact Nat.add_pos_left hA_pos B
    have h2q1_pos : 0 < 2 * (q₀ - 1) := by omega
    have hkh'_pos : 0 < k * h' := Nat.mul_pos hk1 hh'_pos
    have hC_fac : C = (2 * (q₀ - 1)) * (k * h') := by dsimp only [C]; ring
    have hrad_A : radical A ≤ q₀ := le_trans (radical_pow_le _) (radical_le_self_f6 hq₀_pr.pos)
    have hrad_C : radical C ≤ 2 * (q₀ - 1) * radical m' := by
      rw [hC_fac]
      exact le_trans (radical_mul_le h2q1_pos.ne' hkh'_pos.ne')
        (Nat.mul_le_mul (radical_le_self_f6 h2q1_pos) hrad_kh')
    have hrad_ABC : radical (A * B * C) ≤ q₀ * B * (2 * (q₀ - 1) * radical m') := by
      have h1 := radical_mul_le (Nat.mul_pos hA_pos hB_pos).ne' hC_pos.ne'
      have h2 := radical_mul_le hA_pos.ne' hB_pos.ne'
      have h3 := Nat.mul_le_mul hrad_A (radical_le_self_f6 hB_pos)
      exact le_trans h1 (Nat.mul_le_mul (le_trans h2 h3) hrad_C)
    have hrad_m'_pos : 0 < radical m' := (radical_dvd_self hm'_pos.ne').2
    have hsub_lt : (k * (q₀ - 1) - 1) * (q₀ - 1) < k * q₀ ^ 2 := by
      have h1 : k * (q₀ - 1) - 1 < k * q₀ := by
        have : k * (q₀ - 1) ≤ k * q₀ := Nat.mul_le_mul_left k (Nat.sub_le q₀ 1)
        omega
      have h2 : q₀ - 1 < q₀ := by omega
      calc
        (k * (q₀ - 1) - 1) * (q₀ - 1) < (k * q₀) * q₀ := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = k * q₀ ^ 2 := by ring
    calc
      q₀ ^ f * radical (A * B * C)
          ≤ q₀ ^ f * (q₀ * B * (2 * (q₀ - 1) * radical m')) := Nat.mul_le_mul_left _ hrad_ABC
      _ = 2 * q₀ * ((q₀ ^ f * B) * (q₀ - 1)) * radical m' := by ring
      _ = 2 * q₀ * ((k * (q₀ - 1) - 1) * (q₀ - 1)) * radical m' := by rw [hqf_B]
      _ < 2 * q₀ * (k * q₀ ^ 2) * radical m' :=
          Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)) hrad_m'_pos
      _ = 2 * k * q₀ ^ 3 * radical m' := by ring
  have hp_lt_A : P.p < A := by
    have hA_eq : A = q₀ * q₀ ^ b := by
      dsimp only [A, b]
      rw [← pow_succ', show 2 * e - f + 1 = 2 * e + 1 - f by omega]
    rw [hA_eq]
    have h1 : P.p ≤ (q₀ - 2) * P.p := Nat.le_mul_of_pos_left P.p (by omega)
    exact lt_of_le_of_lt h1 hq2p_lt
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n := by
    have h2kp : 2 * (k * P.p) < 3 * q₀ ^ (2 * e) := by
      rw [← hσq_eq]; exact two_mul_sigma_lt_three_mul_f6 hq₀_pr hq₀3 (2 * e)
    calc
      2 * k * P.p ^ 2 * m' ^ 2 = (2 * (k * P.p)) * (P.p * m' ^ 2) := by ring
      _ < (3 * q₀ ^ (2 * e)) * (P.p * m' ^ 2) :=
          Nat.mul_lt_mul_of_pos_right h2kp (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
      _ = 3 * (P.p ^ P.α * (q₀ ^ e * m') ^ 2) := by rw [hα1, pow_one]; ring
      _ = 3 * n := by rw [← hm_eq, ← P.hn_eq]
  have hq2e_lt : q₀ ^ (2 * e) < k * P.p := by
    rw [← hσq_eq]; exact prime_pow_lt_sigma_f6 hq₀_pr (by omega)
  exact ⟨hA_pos, hB_pos, hAB_eq_C, hcop_AB, hcop_AC, hC_lb, hrad_ub, hp_lt_A, h2kp2m'2, hq2e_lt⟩

/-- Pointwise master inequality from a single `abc` bound on the Euler-generator triple `(A, B, C)`
(shared between Block 2 `EffectiveABC` and Block 4 `JointRadicalBound`). -/
private theorem abc_euler_gen_master_of_triple_f6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    {Kval ε : ℝ} (hK : 0 < Kval) (hε : 0 < ε)
    (htriple :
      let e := P.m.factorization q₀
      let k := σ 1 (q₀ ^ (2 * e)) / P.p
      let h := (P.p + 1) / 2
      let f := h.factorization q₀
      let h' := h / q₀ ^ f
      let A := q₀ ^ (2 * e + 1 - f)
      let B := (k * (q₀ - 1) - 1) / q₀ ^ f
      let C := 2 * k * (q₀ - 1) * h'
      (C : ℝ) < Kval * (radical (A * B * C) : ℝ) ^ (1 + ε)) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    (P.p : ℝ) < 3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
  intro e k m'
  obtain ⟨hq₀_pr, _, _, _, _, hm'_pos, _, _, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  set h := (P.p + 1) / 2
  set f := h.factorization q₀
  set h' := h / q₀ ^ f
  set A := q₀ ^ (2 * e + 1 - f)
  set B := (k * (q₀ - 1) - 1) / q₀ ^ f
  set C := 2 * k * (q₀ - 1) * h'
  obtain ⟨hA_pos, hB_pos, hAB_eq_C, _, _, hC_lb, hrad_ub, _, _, _⟩ :=
    alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd
  have hC_pos : 0 < C := by
    change A + B = C at hAB_eq_C
    rw [← hAB_eq_C]
    exact Nat.add_pos_left hA_pos B
  have hqf_pos : (0 : ℝ) < ((q₀ ^ f : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₀_pr.pos f
  have hqf_ge1 : (1 : ℝ) ≤ ((q₀ ^ f : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow f q₀ hq₀_pr.pos
  have hrad_pos : (0 : ℝ) < (radical (A * B * C) : ℝ) := by
    exact_mod_cast (radical_dvd_self (Nat.mul_pos (Nat.mul_pos hA_pos hB_pos) hC_pos).ne').2
  have hrad_m'_pos : (0 : ℝ) < (radical m' : ℝ) := by
    exact_mod_cast (radical_dvd_self hm'_pos.ne').2
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hC_lb_r : (2 : ℝ) * (k : ℝ) * (q₀ : ℝ) * (P.p : ℝ) < 3 * (((q₀ ^ f : ℕ) : ℝ) * (C : ℝ)) := by
    have hc : ((2 * k * q₀ * P.p : ℕ) : ℝ) < ((3 * (q₀ ^ f * C) : ℕ) : ℝ) := Nat.cast_lt.mpr hC_lb
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
  have hrad_ub_r : ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) <
      2 * (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ) := by
    have hc : ((q₀ ^ f * radical (A * B * C) : ℕ) : ℝ) < ((2 * k * q₀ ^ 3 * radical m' : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hrad_ub
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
  have hqf_le_pow : ((q₀ ^ f : ℕ) : ℝ) ≤ ((q₀ ^ f : ℕ) : ℝ) ^ (1 + ε) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hqf_ge1 (by linarith : (1 : ℝ) ≤ 1 + ε)
  have hprod_lt : ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε) <
      (2 * (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) := by
    calc
      ((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε)
          ≤ ((q₀ ^ f : ℕ) : ℝ) ^ (1 + ε) * (radical (A * B * C) : ℝ) ^ (1 + ε) :=
            mul_le_mul_of_nonneg_right hqf_le_pow (Real.rpow_nonneg hrad_pos.le _)
      _ = (((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ)) ^ (1 + ε) :=
            (Real.mul_rpow hqf_pos.le hrad_pos.le).symm
      _ < (2 * (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) :=
            Real.rpow_lt_rpow (mul_pos hqf_pos hrad_pos).le hrad_ub_r (by linarith)
  have hexpand : (2 * (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) =
      (2 * (k : ℝ) * (q₀ : ℝ)) * ((2 : ℝ) ^ ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
        (radical m' : ℝ) ^ (1 + ε)) := by
    rw [Real.mul_rpow (by positivity) hrad_m'_pos.le,
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) hk_pos.le,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
      Real.rpow_add hk_pos, Real.rpow_one,
      ← Real.rpow_natCast (q₀ : ℝ) 3, ← Real.rpow_mul hq₀_pos.le]
    have hq_exp : (q₀ : ℝ) * (q₀ : ℝ) ^ (2 + 3 * ε) = (q₀ : ℝ) ^ ((3 : ℕ) * (1 + ε)) := by
      have h1 : (q₀ : ℝ) ^ (1 + (2 + 3 * ε)) = (q₀ : ℝ) * (q₀ : ℝ) ^ (2 + 3 * ε) := by
        rw [Real.rpow_add hq₀_pos, Real.rpow_one]
      rw [← h1]
      congr 1; push_cast; ring
    rw [← hq_exp]
    ring
  have hmain : (2 * (k : ℝ) * (q₀ : ℝ)) * (P.p : ℝ) <
      (2 * (k : ℝ) * (q₀ : ℝ)) * (3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε *
        (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) := by
    calc
      (2 * (k : ℝ) * (q₀ : ℝ)) * (P.p : ℝ)
          < 3 * (((q₀ ^ f : ℕ) : ℝ) * (C : ℝ)) := by linarith
      _ < 3 * (((q₀ ^ f : ℕ) : ℝ) * (Kval * (radical (A * B * C) : ℝ) ^ (1 + ε))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left htriple hqf_pos) (by norm_num)
      _ = 3 * Kval * (((q₀ ^ f : ℕ) : ℝ) * (radical (A * B * C) : ℝ) ^ (1 + ε)) := by ring
      _ < 3 * Kval * (2 * (k : ℝ) * (q₀ : ℝ) ^ 3 * (radical m' : ℝ)) ^ (1 + ε) :=
          mul_lt_mul_of_pos_left hprod_lt (by positivity)
      _ = (2 * (k : ℝ) * (q₀ : ℝ)) * (3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε *
            (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) := by rw [hexpand]; ring
  exact lt_of_mul_lt_mul_left hmain (by positivity)

/-- Master single-triple `EffectiveABC` inequality with double-radical cancellation
`rad(k*h') ≤ rad(m')`:
`p < 3 * 2^ε * K(ε) * k^ε * q₀^(2 + 3ε) * (radical m')^(1 + ε)`. -/
theorem abc_euler_gen_master_ineq
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (ε : ℝ) (hε : 0 < ε)
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    (P.p : ℝ) < 3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
      (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε) := by
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  obtain ⟨hA_pos, hB_pos, hAB_eq_C, hcop_AB, _, _, _, _, _, _⟩ :=
    alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd
  exact abc_euler_gen_master_of_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd hK_pos hε
    (hABC_tri _ _ _ hA_pos hB_pos hAB_eq_C hcop_AB)

/-- Pure-`ℕ` miracle for `q₀ % 3 = 2`: `2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2`
and `k * P.p ^ 3 < 5 * n`. -/
private theorem mod3_eq2_radical_m'_bound_f6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀))) (hmod2 : q₀ % 3 = 2) :
    let e := P.m.factorization q₀
    let k := σ 1 (q₀ ^ (2 * e)) / P.p
    let m' := P.m / q₀ ^ e
    2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 ∧
    k * P.p ^ 3 < 5 * n := by
  intro e k m'
  have hm_pos : 0 < P.m := m_pos_f6 P
  obtain ⟨hq₀_pr, hq₀_odd, _, _, hm_eq, hm'_pos, hcop_qm', _, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n :=
    (alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.2.2.2.1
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
      have hq_dvd_m' : q₀ ∣ m' := by rwa [heq] at hr_dvd_m'
      exact (hq₀_pr.coprime_iff_not_dvd.mp hcop_qm') hq_dvd_m'
    have hr_m : r ∈ P.m.primeFactors := by
      have hr_dvd_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _
      exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_m, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_pr).mp hd)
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
    coprime_prod_prime_pow_f6 S (m'.primeFactors \ S) _ _ Finset.sdiff_disjoint.symm
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (hS_sub hr))
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1)
  have hσm'_lt : σ 1 (m' ^ 2) < 2 * m' ^ 2 :=
    sigma_dvd_lt_two_sq_f6 (by rw [hm_eq, mul_comm]) (hcop_qm'.pow_left e).symm (pow_pos hq₀_pr.pos e)
      (sigma_m_sq_lt_two_m_sq_f6 P)
  have hσhit_lt : σ 1 (M_hit ^ 2) < 2 * M_hit ^ 2 :=
    sigma_dvd_lt_two_sq_f6 (by rw [hm'_split, mul_comm]) hcop_hit_other hM_other_pos hσm'_lt
  have hqb_dvd_hit : q₀ ^ b ∣ σ 1 (M_hit ^ 2) := by
    have hsplit_σ : σ 1 (m' ^ 2) = σ 1 (M_other ^ 2) * σ 1 (M_hit ^ 2) := by
      rw [hm'_split, mul_pow]
      exact isMultiplicative_sigma.map_mul_of_coprime (hcop_hit_other.symm.pow 2 2)
    have hcop_q_other : Nat.Coprime q₀ (σ 1 (M_other ^ 2)) := by
      have hM2 : M_other ^ 2 = ∏ r ∈ m'.primeFactors \ S, r ^ (2 * m'.factorization r) := by
        dsimp only [M_other]; rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
      rw [hM2, sigma_one_prod_prime_pow_f6 _ _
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
      calc
        q₀ * (3 * P.p) = (3 * q₀) * P.p := by ring
        _ ≤ (5 * (q₀ - 2)) * P.p := Nat.mul_le_mul_right P.p (by omega)
        _ = 5 * ((q₀ - 2) * P.p) := by ring
        _ < 5 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q₀ * (5 * q₀ ^ b) := by ring
    have h3p_5qb : 3 * P.p < 5 * q₀ ^ b := Nat.lt_of_mul_lt_mul_left hmul
    calc
      3 * P.p < 5 * q₀ ^ b := h3p_5qb
      _ < 5 * (2 * M_hit ^ 2) := Nat.mul_lt_mul_of_pos_left hqb_lt_2hit2 (by decide)
      _ = 10 * M_hit ^ 2 := by ring
  have hkp3_M_other : k * P.p ^ 3 * M_other ^ 2 < 5 * n := by
    have hmul : (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2) < (6 * M_hit ^ 2) * (5 * n) := by
      calc
        (6 * M_hit ^ 2) * (k * P.p ^ 3 * M_other ^ 2)
          = (3 * P.p) * (2 * k * P.p ^ 2 * (M_other * M_hit) ^ 2) := by ring
        _ = (3 * P.p) * (2 * k * P.p ^ 2 * m' ^ 2) := by rw [← hm'_split]
        _ < (10 * M_hit ^ 2) * (3 * n) := Nat.mul_lt_mul_of_lt_of_lt h3p_lt h2kp2m'2
        _ = (6 * M_hit ^ 2) * (5 * n) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hkp3_5n : k * P.p ^ 3 < 5 * n := by
    have h1 : k * P.p ^ 3 ≤ k * P.p ^ 3 * M_other ^ 2 :=
      Nat.le_mul_of_pos_right _ (pow_pos hM_other_pos 2)
    exact lt_of_le_of_lt h1 hkp3_M_other
  have hrad_hit_sq : (radical M_hit) ^ 2 ≤ M_hit := by
    have hpf_hit : M_hit.primeFactors ⊆ S := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      obtain ⟨q, hqS, hqr⟩ := prime_dvd_finset_prod_f6 S _ hr_pr (Nat.dvd_of_mem_primeFactors hr)
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors (hS_sub hqS)
      have heq : r = q := (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqr)
      exact heq ▸ hqS
    have hrad_le_prod : radical M_hit ≤ ∏ r ∈ S, r := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_hit fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors (hS_sub hr)).one_le
    calc
      (radical M_hit) ^ 2 ≤ (∏ r ∈ S, r) ^ 2 := Nat.pow_le_pow_left hrad_le_prod 2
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
      calc
        (radical m') ^ 2 ≤ (radical M_other * radical M_hit) ^ 2 := Nat.pow_le_pow_left hrad_mul 2
        _ = (radical M_other) ^ 2 * (radical M_hit) ^ 2 := by ring
        _ ≤ M_other ^ 2 * M_hit :=
            Nat.mul_le_mul (Nat.pow_le_pow_left (radical_le_self_f6 hM_other_pos) 2) hrad_hit_sq
        _ = (M_other * M_hit) * M_other := by ring
        _ = m' * M_other := by rw [← hm'_split]
    have h := Nat.pow_le_pow_left hrad2_le 2
    simpa only [mul_pow, ← pow_mul] using h
  have hmain : 2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 < 15 * n ^ 2 := by
    calc
      2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4
          ≤ 2 * k ^ 2 * P.p ^ 5 * (m' ^ 2 * M_other ^ 2) := Nat.mul_le_mul_left _ hrad4_le
      _ = (2 * k * P.p ^ 2 * m' ^ 2) * (k * P.p ^ 3 * M_other ^ 2) := by ring
      _ < (3 * n) * (5 * n) := Nat.mul_lt_mul_of_lt_of_lt h2kp2m'2 hkp3_M_other
      _ = 15 * n ^ 2 := by ring
  exact ⟨hmain, hkp3_5n⟩

/-- Pointwise `e ≥ 3` uniform Euler-prime bound from the master `abc` inequality
(reused identically in Block 2 and Block 4!). -/
private theorem abc_e_ge_three_of_master_f6
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀_m : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (he3 : 3 ≤ P.m.factorization q₀)
    {Kval ε : ℝ} (hK : 0 < Kval) (hε : 0 < ε) (hε6 : ε < 1 / 6)
    (hmaster :
      let e := P.m.factorization q₀
      let k := σ 1 (q₀ ^ (2 * e)) / P.p
      let m' := P.m / q₀ ^ e
      (P.p : ℝ) < 3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε *
        (q₀ : ℝ) ^ (2 + 3 * ε) * (radical m' : ℝ) ^ (1 + ε)) :
    let eR : ℝ := (P.m.factorization q₀ : ℝ)
    let D : ℝ := 2 - 1 / eR + ε * (1 - 3 / (2 * eR))
    (P.p : ℝ) < max 1 (3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * Kval) *
      (n : ℝ) ^ ((1 + ε) / (2 * D)) := by
  intro eR D
  set e := P.m.factorization q₀
  set k := σ 1 (q₀ ^ (2 * e)) / P.p
  set m' := P.m / q₀ ^ e
  obtain ⟨hq₀_pr, _, _, _, _, hm'_pos, _, _, hk1, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  obtain ⟨_, _, _, _, _, _, _, _, h2kp2m'2, hq2e_lt⟩ :=
    alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
  have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have heR_ge3 : (3 : ℝ) ≤ eR := by dsimp only [eR]; exact_mod_cast he3
  have heR_pos : (0 : ℝ) < eR := by linarith
  -- Bound `(radical m') ^ (1 + ε) ≤ ((3 / 2) * n / (k * p^2)) ^ ((1 + ε) / 2)`.
  have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) := by exact_mod_cast radical_le_self_f6 hm'_pos
  have hm'2_lt : (k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2 < (3 / 2 : ℝ) * (n : ℝ) := by
    have hc : ((2 * k * P.p ^ 2 * m' ^ 2 : ℕ) : ℝ) < ((3 * n : ℕ) : ℝ) := Nat.cast_lt.mpr h2kp2m'2
    push_cast at hc
    linarith
  have hkp2_pos : (0 : ℝ) < (k : ℝ) * (P.p : ℝ) ^ 2 := by positivity
  have hrad_pow_mul :
      (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
        ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
    have h1 : (radical m' : ℝ) ^ (1 + ε) ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
      have hm'_eq : ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) = (m' : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast (m' : ℝ) 2, ← Real.rpow_mul hm'_pos_r.le]
        congr 1; push_cast; ring
      rw [hm'_eq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
    calc
      (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
          ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
      _ = ((m' : ℝ) ^ 2 * ((k : ℝ) * (P.p : ℝ) ^ 2)) ^ ((1 + ε) / 2) :=
            (Real.mul_rpow (sq_nonneg _) hkp2_pos.le).symm
      _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by congr 1; ring
      _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
            Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
  -- Bound `q₀ ^ (2 + 3 * ε) < (k * P.p) ^ ((2 + 3 * ε) / (2 * eR))`.
  have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
      (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by
    have hq2e_r : (q₀ : ℝ) ^ (2 * eR) < (k : ℝ) * (P.p : ℝ) := by
      have hc : ((q₀ ^ (2 * e) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq2e_lt
      simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq2e_r
      (by positivity : (0 : ℝ) < (2 + 3 * ε) / (2 * eR))
    rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at hpow
    have hexp : 2 * eR * ((2 + 3 * ε) / (2 * eR)) = 2 + 3 * ε := by field_simp [heR_pos.ne']
    rwa [hexp] at hpow
  -- Combine into `P.p ^ D < B * n ^ ((1 + ε) / 2)`.
  set B : ℝ := 3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * Kval
  have hB_pos : 0 < B := by positivity
  have hcomb : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
      B * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
        (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hmul1 : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) <
        3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
          ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by
      calc
        (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
            < (3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
                (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
              mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
        _ = (3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
              mul_lt_mul_of_pos_left hrad_pow_mul (by positivity)
        _ = 3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) := by ring
    have hmul2 : 3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
        ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) <
        B * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
          (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) hn_pos.le, Real.rpow_add hk_pos]
      have hfac : 0 < 3 * (2 : ℝ) ^ ε * Kval * (k : ℝ) ^ ε *
          ((3 / 2 : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ ((1 + ε) / 2)) := by positivity
      have hlt := mul_lt_mul_of_pos_right hq₀_lt hfac
      dsimp only [B]; linarith
    exact lt_trans hmul1 hmul2
  -- Simplify LHS to `k ^ ((1 + ε) / 2) * P.p ^ (2 + ε)`.
  have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
      (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
    rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
      ← Real.rpow_mul hp_pos.le]
    have h2 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
    have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
      have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
        rw [Real.rpow_add hp_pos, Real.rpow_one]
      rw [← h1]; congr 1; ring
    rw [h2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε)) =
        (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) by ring, hp_add]
  have hk_exp_le : ε + (2 + 3 * ε) / (2 * eR) ≤ (1 + ε) / 2 := by
    rw [← sub_nonneg]
    have hrew : (1 + ε) / 2 - (ε + (2 + 3 * ε) / (2 * eR)) =
        (eR - 2 - ε * (eR + 3)) / (2 * eR) := by field_simp [heR_pos.ne']; ring
    rw [hrew]
    apply div_nonneg _ (by linarith)
    have hε_bd : ε * (eR + 3) ≤ (1 / 6 : ℝ) * (eR + 3) :=
      mul_le_mul_of_nonneg_right hε6.le (by linarith)
    linarith
  have hk_pow_le : (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp_le
  have hp_D_lt : (P.p : ℝ) ^ D < B * (n : ℝ) ^ ((1 + ε) / 2) := by
    have hp_split : (P.p : ℝ) ^ (2 + ε) = (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D := by
      rw [← Real.rpow_add hp_pos]
      congr 1; dsimp only [D]; field_simp [heR_pos.ne']; ring
    have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by positivity
    have hstep : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D <
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by
      calc
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D
            = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := by
              rw [hlhs_eq, hp_split]; ring
        _ < B * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := hcomb
        _ ≤ B * (k : ℝ) ^ ((1 + ε) / 2) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              gcongr
        _ = (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) *
              (B * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
    exact lt_of_mul_lt_mul_left hstep hfac_pos.le
  have hD_gt1 : (1 : ℝ) < D := by
    have h1 : 1 / eR ≤ 1 / 3 := by rw [div_le_div_iff₀ heR_pos (by norm_num)]; linarith
    have h2 : 3 / (2 * eR) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h3 : (0 : ℝ) ≤ ε * (1 - 3 / (2 * eR)) := mul_nonneg hε.le (by linarith)
    dsimp only [D]; linarith
  have hD_pos : 0 < D := by linarith
  have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_D_lt (one_div_pos.mpr hD_pos)
  rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hD_pos.ne', Real.rpow_one,
    Real.mul_rpow hB_pos.le (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
  have hexp_n : (1 + ε) / 2 * (1 / D) = (1 + ε) / (2 * D) := by ring
  rw [hexp_n] at hroot
  have hB_le : B ^ (1 / D) ≤ max 1 B := by
    calc
      B ^ (1 / D) ≤ (max 1 B) ^ (1 / D) :=
        Real.rpow_le_rpow hB_pos.le (le_max_right 1 B) (one_div_pos.mpr hD_pos).le
      _ ≤ (max 1 B) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B)
          (by rw [div_le_one hD_pos]; exact hD_gt1.le)
      _ = max 1 B := Real.rpow_one _
  exact lt_of_lt_of_le hroot (mul_le_mul_of_nonneg_right hB_le (Real.rpow_nonneg hn_pos.le _))

/-- Fixed-`q₀ ≤ Q₀` rupture to `1/4 + O(ε)` for BOTH `P.p` and `P₁(n)` (ALL `e ≥ 1`, ZERO `Poly = 0`!),
plus for `q₀ % 3 = 2`, `2/9 + O(ε)` **strictly for Euler prime `P.p`** (Oracle 1 Pell adversary fix!). -/
theorem abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) (Q₀ : ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ ≤ Q₀ →
      (P.p : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε)) ∧
      (nthLargestPrimeFactor n 1 : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε))) ∧
    (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ ≤ Q₀ → q₀ % 3 = 2 →
      (P.p : ℝ) < C' * (n : ℝ) ^ ((2 + 2 * ε) / (9 + 5 * ε))) := by
  have hK_pos : 0 < K ε := (hABC ε hε).1
  set Qr : ℝ := ((max Q₀ 1 : ℕ) : ℝ)
  have hQr_pos : 0 < Qr := by positivity
  constructor
  · -- Part 1: ALL `q₀ ≤ Q₀`, ALL `e ≥ 1`: `(1 + ε) / (4 + 2 * ε)`.
    set B : ℝ := 3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K ε * Qr ^ (2 + 3 * ε)
    set C : ℝ := max 1 (B ^ (1 / (2 + ε)))
    refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hq₀_le ↦ ?_⟩
    set e := P.m.factorization q₀
    set k := σ 1 (q₀ ^ (2 * e)) / P.p
    set m' := P.m / q₀ ^ e
    obtain ⟨hq₀_pr, _, _, _, _, hm'_pos, _, _, hk1, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
    have h2kp2m'2 : 2 * k * P.p ^ 2 * m' ^ 2 < 3 * n :=
      (alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.2.2.2.1
    have hmaster := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
    have hm'_pos_r : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast hm'_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hq₀_le_Qr : (q₀ : ℝ) ≤ Qr := by
      dsimp only [Qr]; exact_mod_cast le_trans hq₀_le (le_max_left Q₀ 1)
    have hrad_le_m' : (radical m' : ℝ) ≤ (m' : ℝ) := by exact_mod_cast radical_le_self_f6 hm'_pos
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
        rw [hm'_eq]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_m' (by linarith)
      calc
        (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)
            ≤ ((m' : ℝ) ^ 2) ^ ((1 + ε) / 2) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hkp2_pos.le _)
        _ = ((m' : ℝ) ^ 2 * ((k : ℝ) * (P.p : ℝ) ^ 2)) ^ ((1 + ε) / 2) :=
              (Real.mul_rpow (sq_nonneg _) hkp2_pos.le).symm
        _ = ((k : ℝ) * (P.p : ℝ) ^ 2 * (m' : ℝ) ^ 2) ^ ((1 + ε) / 2) := by congr 1; ring
        _ < ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
              Real.rpow_lt_rpow (by positivity) hm'2_lt (by linarith)
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) := by
      rw [Real.mul_rpow hk_pos.le (sq_nonneg _), ← Real.rpow_natCast (P.p : ℝ) 2,
        ← Real.rpow_mul hp_pos.le]
      have h2 : (2 : ℕ) * ((1 + ε) / 2) = 1 + ε := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) = (P.p : ℝ) ^ (2 + ε) := by
        have h1 : (P.p : ℝ) ^ (1 + (1 + ε)) = (P.p : ℝ) * (P.p : ℝ) ^ (1 + ε) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; ring
      rw [h2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (1 + ε)) =
          (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ (1 + ε)) by ring, hp_add]
    have hp_pow_lt : (P.p : ℝ) ^ (2 + ε) < B * (n : ℝ) ^ ((1 + ε) / 2) := by
      have hk_le : (k : ℝ) ^ ε ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
      have hq_le : (q₀ : ℝ) ^ (2 + 3 * ε) ≤ Qr ^ (2 + 3 * ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hq₀_le_Qr (by linarith)
      have hstep : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε) <
          (k : ℝ) ^ ((1 + ε) / 2) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by
        calc
          (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ (2 + ε)
              = (P.p : ℝ) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) := hlhs_eq.symm
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
                (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2) :=
              mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hkp2_pos _)
          _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) * (P.p : ℝ) ^ 2) ^ ((1 + ε) / 2)) := by ring
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((3 / 2 : ℝ) * (n : ℝ)) ^ ((1 + ε) / 2) :=
              mul_lt_mul_of_pos_left hrad_pow_mul (by positivity)
          _ = (3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K ε) *
                ((k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              rw [Real.mul_rpow (by norm_num) hn_pos.le]; ring
          _ ≤ (3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K ε) *
                ((k : ℝ) ^ ((1 + ε) / 2) * Qr ^ (2 + 3 * ε)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              gcongr
          _ = (k : ℝ) ^ ((1 + ε) / 2) * (B * (n : ℝ) ^ ((1 + ε) / 2)) := by dsimp only [B]; ring
      exact lt_of_mul_lt_mul_left hstep (Real.rpow_pos_of_pos hk_pos _).le
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_pow_lt
      (by positivity : (0 : ℝ) < 1 / (2 + ε))
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel (by linarith : 2 + ε ≠ 0), Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
    have hexp : (1 + ε) / 2 * (1 / (2 + ε)) = (1 + ε) / (4 + 2 * ε) := by
      field_simp [show 2 + ε ≠ 0 by linarith, show 4 + 2 * ε ≠ 0 by linarith]; ring
    rw [hexp] at hroot
    have hp_bd : (P.p : ℝ) < C * (n : ℝ) ^ ((1 + ε) / (4 + 2 * ε)) :=
      lt_of_lt_of_le hroot (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le _))
    have hγ_ge : (1 / 4 : ℝ) ≤ (1 + ε) / (4 + 2 * ε) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    exact ⟨hp_bd, nthLargestPrimeFactor_lt_of_euler_lt_f6 hodd hperf P (le_max_left 1 _) hγ_ge hp_bd⟩
  · -- Part 2: `q₀ ≤ Q₀`, `q₀ % 3 = 2`, Euler prime `P.p`: `(2 + 2 * ε) / (9 + 5 * ε)`.
    set B' : ℝ := 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε * Qr ^ (2 + 3 * ε)
    set C' : ℝ := B' ^ (4 / (9 + 5 * ε))
    refine ⟨C', by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hq₀_le hmod2 ↦ ?_⟩
    set e := P.m.factorization q₀
    set k := σ 1 (q₀ ^ (2 * e)) / P.p
    set m' := P.m / q₀ ^ e
    obtain ⟨_, _, _, _, _, _, _, _, hk1, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
    have hmaster := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd
    have hmod_bd := (mod3_eq2_radical_m'_bound_f6 hodd hperf P hα1 hq₀_m hp_dvd hmod2).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hq₀_le_Qr : (q₀ : ℝ) ≤ Qr := by
      dsimp only [Qr]; exact_mod_cast le_trans hq₀_le (le_max_left Q₀ 1)
    have hrad4_lt : (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hmod_bd
      push_cast at hc; linarith
    have hk2p5_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 := by positivity
    have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) <
        ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) := by
      have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
        rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      rw [h1, ← Real.mul_rpow (by positivity) hk2p5_pos.le]
      have hcomm : (radical m' : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) =
          (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 := by ring
      rw [hcomm]
      exact Real.rpow_lt_rpow (by positivity) hrad4_lt (by linarith)
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le]
      have hk2 : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) =
          (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
        have h1 : (P.p : ℝ) ^ (1 + (5 : ℕ) * ((1 + ε) / 4)) =
            (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; push_cast; ring
      rw [hk2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) =
          (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) by ring, hp_add]
    have hrhs_n : ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
        (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul hn_pos.le]
      congr 2; push_cast; ring
    have hp_pow_lt : (P.p : ℝ) ^ ((9 + 5 * ε) / 4) < B' * (n : ℝ) ^ ((1 + ε) / 2) := by
      have hk_le : (k : ℝ) ^ ε ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hk_ge1 (by linarith)
      have hq_le : (q₀ : ℝ) ^ (2 + 3 * ε) ≤ Qr ^ (2 + 3 * ε) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hq₀_le_Qr (by linarith)
      have hstep : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) <
          (k : ℝ) ^ ((1 + ε) / 2) * (B' * (n : ℝ) ^ ((1 + ε) / 2)) := by
        calc
          (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4)
              = (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) := hlhs_eq.symm
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
                (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) :=
              mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hk2p5_pos _)
          _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4)) := by ring
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) :=
              mul_lt_mul_of_pos_left hrad_mul (by positivity)
          _ = (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε) *
                ((k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              rw [hrhs_n]; ring
          _ ≤ (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε) *
                ((k : ℝ) ^ ((1 + ε) / 2) * Qr ^ (2 + 3 * ε)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              gcongr
          _ = (k : ℝ) ^ ((1 + ε) / 2) * (B' * (n : ℝ) ^ ((1 + ε) / 2)) := by dsimp only [B']; ring
      exact lt_of_mul_lt_mul_left hstep (Real.rpow_pos_of_pos hk_pos _).le
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_pow_lt
      (by positivity : (0 : ℝ) < 4 / (9 + 5 * ε))
    rw [← Real.rpow_mul hp_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hroot
    have hexp1 : (9 + 5 * ε) / 4 * (4 / (9 + 5 * ε)) = 1 := by field_simp [show 9 + 5 * ε ≠ 0 by linarith]
    have hexp2 : (1 + ε) / 2 * (4 / (9 + 5 * ε)) = (2 + 2 * ε) / (9 + 5 * ε) := by ring
    rw [hexp1, Real.rpow_one, hexp2] at hroot
    exact hroot

/-- **Uniform Global Rupture under `EffectiveABC` ALONE (ZERO `Poly = 0`, ZERO Fixed `q₀`!)**:
1. ALL `q₀`, ALL `e ≥ 3`: `P₁(n) ≤ C * n ^ (9 / 29)` (at `ε = 1 / 20`);
2. ALL `q₀ % 3 = 2`, `e = 2`: `P₁(n) ≤ C' * n ^ (47 / 157)` (at `ε = 1 / 20`);
3. ALL `q₀ % 3 = 2`, ALL `e ≥ 3`, `ε ∈ (0, 1 / 6)`:
   - Euler prime: `(P.p : ℝ) ≤ C'' * (n : ℝ) ^ ((2 * e * (1 + ε)) / (9 * e - 4 + ε * (5 * e - 6)))`
   - Largest prime (Oracle 1 Pell cap): capped at `max (1 / 4) expP`;
4. Corollary: ALL `q₀ % 3 = 2`, ALL `e ≥ 1`: `(nthLargestPrimeFactor n 1 : ℝ) ≤ C8 * (n : ℝ) ^ (8 / 25)`. -/
theorem abc_uniform_global_rupture_e_ge_three_and_mod3_eq2
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    (∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ)) ∧
    (∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 → P.m.factorization q₀ = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C' * (n : ℝ) ^ (47 / 157 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 6 → ∃ C'' : ℝ, 0 < C'' ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ % 3 = 2 → 3 ≤ P.m.factorization q₀ →
        let eR : ℝ := (P.m.factorization q₀ : ℝ)
        let expP : ℝ := (2 * eR * (1 + ε)) / (9 * eR - 4 + ε * (5 * eR - 6))
        (P.p : ℝ) ≤ C'' * (n : ℝ) ^ expP ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C'' * (n : ℝ) ^ (max (1 / 4 : ℝ) expP)) ∧
    (∃ C8 : ℝ, 0 < C8 ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C8 * (n : ℝ) ^ (8 / 25 : ℝ)) := by
  -- Part 1: ALL `q₀`, ALL `e ≥ 3` (`9 / 29` at `ε = 1 / 20`).
  have hpart1 : ∃ C : ℝ, 0 < C ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      3 ≤ P.m.factorization q₀ →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (9 / 29 : ℝ) := by
    have hε0 : (0 : ℝ) < 1 / 20 := by norm_num
    have hK_pos : 0 < K (1 / 20) := (hABC (1 / 20) hε0).1
    set C : ℝ := max 1 (3 * (2 : ℝ) ^ (1 / 20 : ℝ) * (3 / 2 : ℝ) ^ ((1 + (1 / 20 : ℝ)) / 2) * K (1 / 20))
    refine ⟨C, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd he3 ↦ ?_⟩
    have hmaster := abc_euler_gen_master_ineq K hABC (1 / 20) hε0 hodd hperf P hα1 hq₀_m hp_dvd
    have hp_lt := abc_e_ge_three_of_master_f6 hodd hperf P hα1 hq₀_m hp_dvd he3 hK_pos hε0 (by norm_num) hmaster
    set eR : ℝ := (P.m.factorization q₀ : ℝ)
    set D : ℝ := 2 - 1 / eR + (1 / 20 : ℝ) * (1 - 3 / (2 * eR))
    have heR3 : (3 : ℝ) ≤ eR := by dsimp only [eR]; exact_mod_cast he3
    have hD_ge : (203 / 120 : ℝ) ≤ D := by
      have h1 : 1 / eR ≤ 1 / 3 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h2 : 3 / (2 * eR) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      dsimp only [D]; linarith
    have hexp_le : (1 + (1 / 20 : ℝ)) / (2 * D) ≤ 9 / 29 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hp_lt9 : (P.p : ℝ) < C * (n : ℝ) ^ (9 / 29 : ℝ) :=
      lt_of_lt_of_le hp_lt (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn_ge1 hexp_le) (by positivity))
    exact (nthLargestPrimeFactor_lt_of_euler_lt_f6 hodd hperf P (le_max_left 1 _) (by norm_num) hp_lt9).le
  -- Part 2: `q₀ % 3 = 2`, `e = 2` (`47 / 157` at `ε = 1 / 20`).
  have hpart2 : ∃ C' : ℝ, 0 < C' ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 → P.m.factorization q₀ = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C' * (n : ℝ) ^ (47 / 157 : ℝ) := by
    set ε : ℝ := 1 / 20
    have hε0 : (0 : ℝ) < ε := by norm_num
    have hK_pos : 0 < K ε := (hABC ε hε0).1
    set B2 : ℝ := 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * K ε
    set C' : ℝ := max 1 (B2 ^ (4 / (7 + 17 * ε)))
    refine ⟨C', by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he2 ↦ ?_⟩
    set e := P.m.factorization q₀
    set k := σ 1 (q₀ ^ (2 * e)) / P.p
    set m' := P.m / q₀ ^ e
    obtain ⟨hq₀_pr, _, _, _, _, _, _, _, hk1, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
    have hmaster := abc_euler_gen_master_ineq K hABC ε hε0 hodd hperf P hα1 hq₀_m hp_dvd
    obtain ⟨hmod_bd, hkp3_5n⟩ := mod3_eq2_radical_m'_bound_f6 hodd hperf P hα1 hq₀_m hp_dvd hmod2
    have hq2e_lt : q₀ ^ (2 * e) < k * P.p :=
      (alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.2.2.2.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    -- `q₀ ^ (2 + 3 * ε) < (k * P.p) ^ ((2 + 3 * ε) / 4)`
    have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
        (k : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) := by
      have hq4 : (q₀ : ℝ) ^ (4 : ℝ) < (k : ℝ) * (P.p : ℝ) := by
        have h4 : q₀ ^ 4 < k * P.p := by rwa [show 2 * e = 4 by omega] at hq2e_lt
        have hc : ((q₀ ^ 4 : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr h4
        simpa only [Nat.cast_pow, Nat.cast_mul, Real.rpow_ofNat] using hc
      have h := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq4 (by positivity : (0 : ℝ) < (2 + 3 * ε) / 4)
      rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at h
      have hexp : (4 : ℝ) * ((2 + 3 * ε) / 4) = 2 + 3 * ε := by ring
      rwa [hexp] at h
    -- `(rad m') ^ (1 + ε) * (k^2 * p^5) ^ ((1 + ε)/4) < ((15/2) * n^2) ^ ((1 + ε)/4)`
    have hrad4_lt : (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hmod_bd
      push_cast at hc; linarith
    have hk2p5_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 := by positivity
    have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) <
        (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
        rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      have h2 : ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
          (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hn_pos.le]
        congr 2; push_cast; ring
      rw [h1, ← Real.mul_rpow (by positivity) hk2p5_pos.le, ← h2]
      have hcomm : (radical m' : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) =
          (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 := by ring
      rw [hcomm]
      exact Real.rpow_lt_rpow (by positivity) hrad4_lt (by linarith)
    -- `(k * p^3) ^ ((5/4)*ε) < (5 * n) ^ ((5/4)*ε)`
    have hkp3_r : (k : ℝ) ^ ((5 / 4 : ℝ) * ε) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) <
        (5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε) := by
      have hc : ((k * P.p ^ 3 : ℕ) : ℝ) < ((5 * n : ℕ) : ℝ) := Nat.cast_lt.mpr hkp3_5n
      push_cast at hc
      have h := Real.rpow_lt_rpow (by positivity) hc (by positivity : (0 : ℝ) < (5 / 4 : ℝ) * ε)
      rw [Real.mul_rpow hk_pos.le (by positivity), Real.mul_rpow (by norm_num) hn_pos.le,
        ← Real.rpow_natCast (P.p : ℝ) 3, ← Real.rpow_mul hp_pos.le] at h
      have hexp : (3 : ℕ) * ((5 / 4 : ℝ) * ε) = (15 / 4 : ℝ) * ε := by push_cast; ring
      rwa [hexp] at h
    -- Combine: `p ^ ((7 + 17 * ε) / 4) < B2 * n ^ ((2 + 7 * ε) / 4)`.
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le]
      have hk2 : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) =
          (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
        have h1 : (P.p : ℝ) ^ (1 + (5 : ℕ) * ((1 + ε) / 4)) =
            (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; push_cast; ring
      rw [hk2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) =
          (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) by ring, hp_add]
    have hcomb1 : (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) <
        3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
          (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) *
          (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      have hk_split : (k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / 4) =
          (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) := by
        rw [← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; congr 1; ring
      calc
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4)
            = (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) := hlhs_eq.symm
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
              (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) :=
            mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hk2p5_pos _)
        _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4)) := by ring
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
              ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) :=
            mul_lt_mul_of_pos_left hrad_mul (by positivity)
        _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
              ((k : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4))) *
              ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) := by gcongr
        _ = 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
              ((k : ℝ) ^ ε * (k : ℝ) ^ ((2 + 3 * ε) / 4)) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by ring
        _ = 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
              (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) *
              (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by rw [hk_split]; ring
    have hp_pow_lt : (P.p : ℝ) ^ ((7 + 17 * ε) / 4) < B2 * (n : ℝ) ^ ((2 + 7 * ε) / 4) := by
      have hp_split1 : (P.p : ℝ) ^ ((9 + 5 * ε) / 4) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) =
          (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (P.p : ℝ) ^ ((7 + 17 * ε) / 4) := by
        rw [← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
      have hn_split : (n : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε) =
          (n : ℝ) ^ ((2 + 7 * ε) / 4) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) := by positivity
      have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
          (P.p : ℝ) ^ ((7 + 17 * ε) / 4) <
          ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
            (B2 * (n : ℝ) ^ ((2 + 7 * ε) / 4)) := by
        calc
          ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) * (P.p : ℝ) ^ ((7 + 17 * ε) / 4)
              = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4)) *
                  (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) := by
                rw [show ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
                    (P.p : ℝ) ^ ((7 + 17 * ε) / 4) =
                    (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
                      (P.p : ℝ) ^ ((7 + 17 * ε) / 4)) by ring, ← hp_split1]; ring
          _ < (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
                (k : ℝ) ^ ((1 + ε) / 2) * (k : ℝ) ^ ((5 / 4 : ℝ) * ε) *
                (P.p : ℝ) ^ ((2 + 3 * ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) *
                (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε) :=
              mul_lt_mul_of_pos_right hcomb1 (Real.rpow_pos_of_pos hp_pos _)
          _ = (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
                (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
                (n : ℝ) ^ ((1 + ε) / 2)) *
                ((k : ℝ) ^ ((5 / 4 : ℝ) * ε) * (P.p : ℝ) ^ ((15 / 4 : ℝ) * ε)) := by ring
          _ < (3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε *
                (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4) *
                (n : ℝ) ^ ((1 + ε) / 2)) *
                ((5 : ℝ) ^ ((5 / 4 : ℝ) * ε) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε)) :=
              mul_lt_mul_of_pos_left hkp3_r (by positivity)
          _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
                (B2 * ((n : ℝ) ^ ((1 + ε) / 2) * (n : ℝ) ^ ((5 / 4 : ℝ) * ε))) := by
              dsimp only [B2]; ring
          _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / 4)) *
                (B2 * (n : ℝ) ^ ((2 + 7 * ε) / 4)) := by rw [hn_split]
      exact lt_of_mul_lt_mul_left hstep hfac_pos.le
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_pow_lt
      (by positivity : (0 : ℝ) < 4 / (7 + 17 * ε))
    rw [← Real.rpow_mul hp_pos.le, Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le] at hroot
    have hexp1 : (7 + 17 * ε) / 4 * (4 / (7 + 17 * ε)) = 1 := by dsimp only [ε]; norm_num
    have hexp2 : (2 + 7 * ε) / 4 * (4 / (7 + 17 * ε)) = 47 / 157 := by dsimp only [ε]; norm_num
    rw [hexp1, Real.rpow_one, hexp2] at hroot
    have hp_lt47 : (P.p : ℝ) < C' * (n : ℝ) ^ (47 / 157 : ℝ) :=
      lt_of_lt_of_le hroot (mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg hn_pos.le _))
    exact (nthLargestPrimeFactor_lt_of_euler_lt_f6 hodd hperf P (le_max_left 1 _) (by norm_num) hp_lt47).le
  -- Part 3: `q₀ % 3 = 2`, ALL `e ≥ 3`, `ε ∈ (0, 1 / 6)`.
  have hpart3 : ∀ ε : ℝ, 0 < ε → ε < 1 / 6 → ∃ C'' : ℝ, 0 < C'' ∧
      ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
        q₀ % 3 = 2 → 3 ≤ P.m.factorization q₀ →
        let eR : ℝ := (P.m.factorization q₀ : ℝ)
        let expP : ℝ := (2 * eR * (1 + ε)) / (9 * eR - 4 + ε * (5 * eR - 6))
        (P.p : ℝ) ≤ C'' * (n : ℝ) ^ expP ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C'' * (n : ℝ) ^ (max (1 / 4 : ℝ) expP) := by
    intro ε hε hε6
    have hK_pos : 0 < K ε := (hABC ε hε).1
    set B3 : ℝ := 3 * (2 : ℝ) ^ ε * (15 / 2 : ℝ) ^ ((1 + ε) / 4) * K ε
    set C'' : ℝ := max 1 B3
    refine ⟨C'', by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he3 ↦ ?_⟩
    intro eR expP
    set e := P.m.factorization q₀
    set k := σ 1 (q₀ ^ (2 * e)) / P.p
    set m' := P.m / q₀ ^ e
    obtain ⟨hq₀_pr, _, _, _, _, _, _, _, hk1, _, _, _, _, _, _, _⟩ :=
      alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
    have hmaster := abc_euler_gen_master_ineq K hABC ε hε hodd hperf P hα1 hq₀_m hp_dvd
    have hmod_bd := (mod3_eq2_radical_m'_bound_f6 hodd hperf P hα1 hq₀_m hp_dvd hmod2).1
    have hq2e_lt : q₀ ^ (2 * e) < k * P.p :=
      (alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd).2.2.2.2.2.2.2.2.2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
    have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pr.pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have heR_ge3 : (3 : ℝ) ≤ eR := by dsimp only [eR]; exact_mod_cast he3
    have heR_pos : (0 : ℝ) < eR := by linarith
    have hq₀_lt : (q₀ : ℝ) ^ (2 + 3 * ε) <
        (k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by
      have hq2e_r : (q₀ : ℝ) ^ (2 * eR) < (k : ℝ) * (P.p : ℝ) := by
        have hc : ((q₀ ^ (2 * e) : ℕ) : ℝ) < ((k * P.p : ℕ) : ℝ) := Nat.cast_lt.mpr hq2e_lt
        simpa only [Nat.cast_pow, Nat.cast_mul, ← Real.rpow_natCast, Nat.cast_ofNat] using hc
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos.le _) hq2e_r
        (by positivity : (0 : ℝ) < (2 + 3 * ε) / (2 * eR))
      rw [← Real.rpow_mul hq₀_pos.le, Real.mul_rpow hk_pos.le hp_pos.le] at hpow
      have hexp : 2 * eR * ((2 + 3 * ε) / (2 * eR)) = 2 + 3 * ε := by field_simp [heR_pos.ne']
      rwa [hexp] at hpow
    have hrad4_lt : (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 < (15 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      have hc : ((2 * k ^ 2 * P.p ^ 5 * (radical m') ^ 4 : ℕ) : ℝ) < ((15 * n ^ 2 : ℕ) : ℝ) :=
        Nat.cast_lt.mpr hmod_bd
      push_cast at hc; linarith
    have hk2p5_pos : (0 : ℝ) < (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 := by positivity
    have hrad_mul : (radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) <
        (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
      have h1 : (radical m' : ℝ) ^ (1 + ε) = ((radical m' : ℝ) ^ 4) ^ ((1 + ε) / 4) := by
        rw [← Real.rpow_natCast (radical m' : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg _)]
        congr 1; push_cast; ring
      have h2 : ((15 / 2 : ℝ) * (n : ℝ) ^ 2) ^ ((1 + ε) / 4) =
          (15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2) := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast (n : ℝ) 2,
          ← Real.rpow_mul hn_pos.le]
        congr 2; push_cast; ring
      rw [h1, ← Real.mul_rpow (by positivity) hk2p5_pos.le, ← h2]
      have hcomm : (radical m' : ℝ) ^ 4 * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) =
          (k : ℝ) ^ 2 * (P.p : ℝ) ^ 5 * (radical m' : ℝ) ^ 4 := by ring
      rw [hcomm]
      exact Real.rpow_lt_rpow (by positivity) hrad4_lt (by linarith)
    have hlhs_eq : (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) =
        (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hk_pos.le,
        ← Real.rpow_natCast (P.p : ℝ) 5, ← Real.rpow_mul hp_pos.le]
      have hk2 : (2 : ℕ) * ((1 + ε) / 4) = (1 + ε) / 2 := by push_cast; ring
      have hp_add : (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) =
          (P.p : ℝ) ^ ((9 + 5 * ε) / 4) := by
        have h1 : (P.p : ℝ) ^ (1 + (5 : ℕ) * ((1 + ε) / 4)) =
            (P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4)) := by
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        rw [← h1]; congr 1; push_cast; ring
      rw [hk2, show (P.p : ℝ) * ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) =
          (k : ℝ) ^ ((1 + ε) / 2) * ((P.p : ℝ) * (P.p : ℝ) ^ ((5 : ℕ) * ((1 + ε) / 4))) by ring, hp_add]
    have hk_exp_le : ε + (2 + 3 * ε) / (2 * eR) ≤ (1 + ε) / 2 := by
      rw [← sub_nonneg]
      have hrew : (1 + ε) / 2 - (ε + (2 + 3 * ε) / (2 * eR)) =
          (eR - 2 - ε * (eR + 3)) / (2 * eR) := by field_simp [heR_pos.ne']; ring
      rw [hrew]; apply div_nonneg _ (by linarith)
      have hε_bd : ε * (eR + 3) ≤ (1 / 6 : ℝ) * (eR + 3) :=
        mul_le_mul_of_nonneg_right hε6.le (by linarith)
      linarith
    have hk_pow_le : (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) ≤ (k : ℝ) ^ ((1 + ε) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hk_ge1 hk_exp_le
    set D3 : ℝ := (9 * eR - 4 + ε * (5 * eR - 6)) / (4 * eR)
    have hD3_gt1 : (1 : ℝ) < D3 := by
      have hpos : (0 : ℝ) ≤ ε * (5 * eR - 6) := mul_nonneg hε.le (by linarith)
      dsimp only [D3]; rw [one_lt_div (by linarith)]; linarith
    have hD3_pos : 0 < D3 := by linarith
    have hp_D3_lt : (P.p : ℝ) ^ D3 < B3 * (n : ℝ) ^ ((1 + ε) / 2) := by
      have hp_split : (P.p : ℝ) ^ ((9 + 5 * ε) / 4) =
          (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ D3 := by
        rw [← Real.rpow_add hp_pos]; congr 1; dsimp only [D3]; field_simp [heR_pos.ne']; ring
      have hfac_pos : 0 < (k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) := by positivity
      have hstep : ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D3 <
          ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) *
            (B3 * (n : ℝ) ^ ((1 + ε) / 2)) := by
        calc
          ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) * (P.p : ℝ) ^ D3
              = (P.p : ℝ) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) := by
                rw [hlhs_eq, hp_split]; ring
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε) *
                (radical m' : ℝ) ^ (1 + ε)) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4) :=
              mul_lt_mul_of_pos_right hmaster (Real.rpow_pos_of_pos hk2p5_pos _)
          _ = (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((radical m' : ℝ) ^ (1 + ε) * ((k : ℝ) ^ 2 * (P.p : ℝ) ^ 5) ^ ((1 + ε) / 4)) := by ring
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε * (q₀ : ℝ) ^ (2 + 3 * ε)) *
                ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) :=
              mul_lt_mul_of_pos_left hrad_mul (by positivity)
          _ < (3 * (2 : ℝ) ^ ε * K ε * (k : ℝ) ^ ε *
                ((k : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)))) *
                ((15 / 2 : ℝ) ^ ((1 + ε) / 4) * (n : ℝ) ^ ((1 + ε) / 2)) := by gcongr
          _ = B3 * (k : ℝ) ^ (ε + (2 + 3 * ε) / (2 * eR)) *
                (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by
              rw [Real.rpow_add hk_pos]; dsimp only [B3]; ring
          _ ≤ B3 * (k : ℝ) ^ ((1 + ε) / 2) *
                (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR)) * (n : ℝ) ^ ((1 + ε) / 2) := by gcongr
          _ = ((k : ℝ) ^ ((1 + ε) / 2) * (P.p : ℝ) ^ ((2 + 3 * ε) / (2 * eR))) *
                (B3 * (n : ℝ) ^ ((1 + ε) / 2)) := by ring
      exact lt_of_mul_lt_mul_left hstep hfac_pos.le
    have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hp_pos.le _) hp_D3_lt (one_div_pos.mpr hD3_pos)
    rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hD3_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _), ← Real.rpow_mul hn_pos.le] at hroot
    have hexp_eq : (1 + ε) / 2 * (1 / D3) = expP := by
      dsimp only [D3, expP]
      have hden : 9 * eR - 4 + ε * (5 * eR - 6) ≠ 0 := by
        have hpos : (0 : ℝ) ≤ ε * (5 * eR - 6) := mul_nonneg hε.le (by linarith)
        linarith
      field_simp [heR_pos.ne', hden]; ring
    rw [hexp_eq] at hroot
    have hB3_le : B3 ^ (1 / D3) ≤ C'' := by
      calc
        B3 ^ (1 / D3) ≤ C'' ^ (1 / D3) :=
          Real.rpow_le_rpow (by positivity) (le_max_right 1 B3) (one_div_pos.mpr hD3_pos).le
        _ ≤ C'' ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 B3)
            (by rw [div_le_one hD3_pos]; exact hD3_gt1.le)
        _ = C'' := Real.rpow_one _
    have hp_lt : (P.p : ℝ) < C'' * (n : ℝ) ^ expP :=
      lt_of_lt_of_le hroot (mul_le_mul_of_nonneg_right hB3_le (Real.rpow_nonneg hn_pos.le _))
    have hp_lt_max : (P.p : ℝ) < C'' * (n : ℝ) ^ (max (1 / 4 : ℝ) expP) :=
      lt_of_lt_of_le hp_lt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_max_right _ _)) (by positivity))
    exact ⟨hp_lt.le,
      (nthLargestPrimeFactor_lt_of_euler_lt_f6 hodd hperf P (le_max_left 1 _) (le_max_left _ _) hp_lt_max).le⟩
  -- Part 4: ALL `q₀ % 3 = 2`, ALL `e ≥ 1`: `8 / 25`.
  have hpart4 : ∃ C8 : ℝ, 0 < C8 ∧ ∀ (n q₀ : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors → P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      q₀ % 3 = 2 →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C8 * (n : ℝ) ^ (8 / 25 : ℝ) := by
    obtain ⟨C1, hC1_pos, h1⟩ := hpart1
    obtain ⟨C2, hC2_pos, h2⟩ := hpart2
    set C8 : ℝ := max (max C1 C2) 6561
    refine ⟨C8, by positivity, fun n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 ↦ ?_⟩
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have he1 : 1 ≤ P.m.factorization q₀ :=
      ((Nat.prime_of_mem_primeFactors hq₀_m).dvd_iff_one_le_factorization (m_pos_f6 P).ne').mp
        (Nat.dvd_of_mem_primeFactors hq₀_m)
    rcases (by omega : P.m.factorization q₀ = 1 ∨ P.m.factorization q₀ = 2 ∨ 3 ≤ P.m.factorization q₀)
      with he_eq1 | he_eq2 | he_ge3
    · have hp13 := alpha_one_e1_q0_mod3_eq2_four_thirteenths hodd hperf P hα1 hq₀_m he_eq1 hp_dvd hmod2
      have hp13_r : (P.p : ℝ) ^ (13 : ℝ) < 6561 * (n : ℝ) ^ (4 : ℝ) := by
        have hc : ((P.p ^ 13 : ℕ) : ℝ) < ((6561 * n ^ 4 : ℕ) : ℝ) := Nat.cast_lt.mpr hp13
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_ofNat] using hc
      have hroot := Real.rpow_lt_rpow (by positivity) hp13_r (by norm_num : (0 : ℝ) < 1 / 13)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), Real.mul_rpow (by norm_num) (by positivity),
        ← Real.rpow_mul hn_pos.le] at hroot
      norm_num at hroot
      have h6561 : (6561 : ℝ) ^ (1 / 13 : ℝ) ≤ 6561 := by
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6561) (by norm_num : (1 / 13 : ℝ) ≤ 1)
      have hp_lt8 : (P.p : ℝ) < C8 * (n : ℝ) ^ (8 / 25 : ℝ) := by
        calc
          (P.p : ℝ) < (6561 : ℝ) ^ (1 / 13 : ℝ) * (n : ℝ) ^ (4 / 13 : ℝ) := hroot
          _ ≤ 6561 * (n : ℝ) ^ (8 / 25 : ℝ) :=
              mul_le_mul h6561 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num))
                (Real.rpow_nonneg hn_pos.le _) (by norm_num)
          _ ≤ C8 * (n : ℝ) ^ (8 / 25 : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hn_pos.le _)
      have hC8_ge1 : (1 : ℝ) ≤ C8 := le_trans (by norm_num) (le_max_right _ _)
      exact (nthLargestPrimeFactor_lt_of_euler_lt_f6 hodd hperf P hC8_ge1 (by norm_num) hp_lt8).le
    · have hbd := h2 n q₀ hodd hperf P hα1 hq₀_m hp_dvd hmod2 he_eq2
      exact le_trans hbd (mul_le_mul (le_trans (le_max_right C1 C2) (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (Real.rpow_nonneg hn_pos.le _) (by positivity))
    · have hbd := h1 n q₀ hodd hperf P hα1 hq₀_m hp_dvd he_ge3
      exact le_trans hbd (mul_le_mul (le_trans (le_max_left C1 C2) (le_max_left _ _))
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)) (Real.rpow_nonneg hn_pos.le _) (by positivity))
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Block 3 (`F6B-2` & `L-6B-1..2`) — Pell-7 Closure & Sharp Fixed-`q₀ ≡ 2 (mod 3)` `p^(6-δ) ≪ n` -/

/-- Local `EffectiveABC` lower bound on Pell-`q₀` triples `r^2 + r + 1 = t_r * q₀^b_r` (`q₀ ≠ 3`),
handling both `3 ∤ 2*r + 1` and `3 ∣ 2*r + 1` with the uniform radical bound `18 * r * t_r * q₀`. -/
private theorem abc_pell_tower_local_lower_f6
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) {ε : ℝ} (hε : 0 < ε)
    {q₀ r b_r t_r : ℕ} (hq₀ : q₀.Prime) (hq₀_ne3 : q₀ ≠ 3) (hr : r.Prime)
    (_hb : 1 ≤ b_r) (ht : 1 ≤ t_r) (heq : r ^ 2 + r + 1 = t_r * q₀ ^ b_r) :
    4 * (t_r : ℝ) * (q₀ : ℝ) ^ b_r < K ε * (18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  have h4eq : 3 + (2 * r + 1) ^ 2 = 4 * t_r * q₀ ^ b_r := by
    have : 3 + (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r + 1) := by ring
    rw [this, heq]; ring
  have hr_pos : 0 < r := hr.pos
  have hrad12 : radical 12 ≤ 6 := by
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [h12]
    calc
      radical (2 ^ 2 * 3) ≤ radical (2 ^ 2) * radical 3 :=
        radical_mul_le (by decide) (by decide)
      _ ≤ 2 * 3 := Nat.mul_le_mul (le_trans (radical_pow_le 2) (radical_le_self_f6 (by decide)))
          (radical_le_self_f6 (by decide))
      _ = 6 := by decide
  by_cases h3 : 3 ∣ 2 * r + 1
  · set u := (2 * r + 1) / 3
    have h3u : 3 * u = 2 * r + 1 := Nat.mul_div_cancel' h3
    have hu_pos : 0 < u := by have := hr.two_le; omega
    have h3_dvd_rhs : 3 ∣ 4 * t_r * q₀ ^ b_r := by
      refine ⟨1 + 3 * u ^ 2, ?_⟩
      calc
        4 * t_r * q₀ ^ b_r = 3 + (2 * r + 1) ^ 2 := h4eq.symm
        _ = 3 + (3 * u) ^ 2 := by rw [← h3u]
        _ = 3 * (1 + 3 * u ^ 2) := by ring
    have h3_dvd_tr : 3 ∣ t_r := by
      have hcop34 : Nat.Coprime 3 4 := by decide
      have hcop3q : Nat.Coprime 3 (q₀ ^ b_r) :=
        ((Nat.coprime_primes Nat.prime_three hq₀).mpr hq₀_ne3.symm).pow_right b_r
      have h1 : 3 ∣ t_r * q₀ ^ b_r := hcop34.dvd_of_dvd_mul_left (by rwa [mul_assoc] at h3_dvd_rhs)
      exact hcop3q.dvd_of_dvd_mul_right h1
    set t' := t_r / 3
    have h3t' : 3 * t' = t_r := Nat.mul_div_cancel' h3_dvd_tr
    have ht'_pos : 0 < t' := by omega
    have htri_eq : 1 + 3 * u ^ 2 = 4 * t' * q₀ ^ b_r := by
      have hmul : 3 * (1 + 3 * u ^ 2) = 3 * (4 * t' * q₀ ^ b_r) := by
        calc
          3 * (1 + 3 * u ^ 2) = 3 + (3 * u) ^ 2 := by ring
          _ = 3 + (2 * r + 1) ^ 2 := by rw [h3u]
          _ = 4 * t_r * q₀ ^ b_r := h4eq
          _ = 4 * (3 * t') * q₀ ^ b_r := by rw [← h3t']
          _ = 3 * (4 * t' * q₀ ^ b_r) := by ring
      exact Nat.mul_left_cancel (by decide : 0 < 3) hmul
    have habc := hABC_tri 1 (3 * u ^ 2) (4 * t' * q₀ ^ b_r) (by decide)
      (Nat.mul_pos (by decide) (pow_pos hu_pos 2)) htri_eq (Nat.coprime_one_left _)
    have hrad_le : radical (1 * (3 * u ^ 2) * (4 * t' * q₀ ^ b_r)) ≤ 2 * r * t_r * q₀ := by
      have hrew : 1 * (3 * u ^ 2) * (4 * t' * q₀ ^ b_r) = 12 * (u ^ 2 * (t' * q₀ ^ b_r)) := by ring
      rw [hrew]
      have h1 := radical_mul_le (by decide : (12 : ℕ) ≠ 0)
        (Nat.mul_pos (pow_pos hu_pos 2) (Nat.mul_pos ht'_pos (pow_pos hq₀.pos b_r))).ne'
      have h2 := radical_mul_le (pow_pos hu_pos 2).ne' (Nat.mul_pos ht'_pos (pow_pos hq₀.pos b_r)).ne'
      have h3' := radical_mul_le ht'_pos.ne' (pow_pos hq₀.pos b_r).ne'
      have hrad_u : radical (u ^ 2) ≤ u := le_trans (radical_pow_le 2) (radical_le_self_f6 hu_pos)
      have hrad_q : radical (q₀ ^ b_r) ≤ q₀ := le_trans (radical_pow_le b_r) (radical_le_self_f6 hq₀.pos)
      have h6_le : radical (12 * (u ^ 2 * (t' * q₀ ^ b_r))) ≤ 6 * u * t' * q₀ := by
        calc
          radical (12 * (u ^ 2 * (t' * q₀ ^ b_r)))
              ≤ radical 12 * radical (u ^ 2 * (t' * q₀ ^ b_r)) := h1
          _ ≤ 6 * (radical (u ^ 2) * radical (t' * q₀ ^ b_r)) :=
              Nat.mul_le_mul hrad12 h2
          _ ≤ 6 * (u * (radical t' * radical (q₀ ^ b_r))) :=
              Nat.mul_le_mul_left 6 (Nat.mul_le_mul hrad_u h3')
          _ ≤ 6 * (u * (t' * q₀)) :=
              Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left u (Nat.mul_le_mul (radical_le_self_f6 ht'_pos) hrad_q))
          _ = 6 * u * t' * q₀ := by ring
      have h9 : 9 * (6 * u * t' * q₀) ≤ 9 * (2 * r * t_r * q₀) := by
        calc
          9 * (6 * u * t' * q₀) = 6 * (3 * u) * (3 * t') * q₀ := by ring
          _ = 6 * (2 * r + 1) * t_r * q₀ := by rw [h3u, h3t']
          _ ≤ 6 * (3 * r) * t_r * q₀ := by
              have h2r : 2 * r + 1 ≤ 3 * r := by omega
              exact Nat.mul_le_mul_right q₀ (Nat.mul_le_mul_right t_r (Nat.mul_le_mul_left 6 h2r))
          _ = 9 * (2 * r * t_r * q₀) := by ring
      exact le_trans h6_le (Nat.le_of_mul_le_mul_left h9 (by decide))
    have hrad_r : (radical (1 * (3 * u ^ 2) * (4 * t' * q₀ ^ b_r)) : ℝ) ≤
        2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ) := by
      have hc : (radical (1 * (3 * u ^ 2) * (4 * t' * q₀ ^ b_r)) : ℝ) ≤ ((2 * r * t_r * q₀ : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    have htr_cast : ((4 * t' * q₀ ^ b_r : ℕ) : ℝ) * 3 = 4 * (t_r : ℝ) * (q₀ : ℝ) ^ b_r := by
      rw [← h3t']; push_cast; ring
    have h3_pow : 3 * (2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) ≤
        (18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
      have hr_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr.pos
      have ht_r : (0 : ℝ) < (t_r : ℝ) := by exact_mod_cast ht
      have hq_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀.pos
      have hrtq_pos : (0 : ℝ) < (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ) := by positivity
      have hL : (2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) =
          (2 : ℝ) ^ (1 + ε) * ((r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
        rw [show 2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ) = 2 * ((r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) by ring,
          Real.mul_rpow (by norm_num) hrtq_pos.le]
      have hR : (18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) =
          (18 : ℝ) ^ (1 + ε) * ((r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) := by
        rw [show 18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ) = 18 * ((r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) by ring,
          Real.mul_rpow (by norm_num) hrtq_pos.le]
      rw [hL, hR, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hrtq_pos.le _)
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
        Real.rpow_add (by norm_num : (0 : ℝ) < 18), Real.rpow_one]
      have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ε := by positivity
      have h2_18 : (2 : ℝ) ^ ε ≤ (18 : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) (by norm_num) hε.le
      linarith
    calc
      4 * (t_r : ℝ) * (q₀ : ℝ) ^ b_r = ((4 * t' * q₀ ^ b_r : ℕ) : ℝ) * 3 := htr_cast.symm
      _ < (K ε * (radical (1 * (3 * u ^ 2) * (4 * t' * q₀ ^ b_r)) : ℝ) ^ (1 + ε)) * 3 :=
          mul_lt_mul_of_pos_right habc (by norm_num)
      _ ≤ (K ε * (2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) * 3 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith)) hK_pos.le)
            (by norm_num)
      _ = K ε * (3 * (2 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε)) := by ring
      _ ≤ K ε * (18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ)) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left h3_pow hK_pos.le
  · have hcop : Nat.Coprime 3 ((2 * r + 1) ^ 2) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_right 2
    have habc := hABC_tri 3 ((2 * r + 1) ^ 2) (4 * t_r * q₀ ^ b_r) (by decide)
      (pow_pos (by omega) 2) h4eq hcop
    have hrad_le : radical (3 * (2 * r + 1) ^ 2 * (4 * t_r * q₀ ^ b_r)) ≤ 18 * r * t_r * q₀ := by
      have hrew : 3 * (2 * r + 1) ^ 2 * (4 * t_r * q₀ ^ b_r) =
          12 * ((2 * r + 1) ^ 2 * (t_r * q₀ ^ b_r)) := by ring
      rw [hrew]
      have h2r1_pos : 0 < 2 * r + 1 := by omega
      have h1 := radical_mul_le (by decide : (12 : ℕ) ≠ 0)
        (Nat.mul_pos (pow_pos h2r1_pos 2) (Nat.mul_pos ht (pow_pos hq₀.pos b_r))).ne'
      have h2 := radical_mul_le (pow_pos h2r1_pos 2).ne' (Nat.mul_pos ht (pow_pos hq₀.pos b_r)).ne'
      have h3' := radical_mul_le (by omega : t_r ≠ 0) (pow_pos hq₀.pos b_r).ne'
      have hrad_2r : radical ((2 * r + 1) ^ 2) ≤ 2 * r + 1 :=
        le_trans (radical_pow_le 2) (radical_le_self_f6 h2r1_pos)
      have hrad_q : radical (q₀ ^ b_r) ≤ q₀ := le_trans (radical_pow_le b_r) (radical_le_self_f6 hq₀.pos)
      have h2r : 2 * r + 1 ≤ 3 * r := by omega
      calc
        radical (12 * ((2 * r + 1) ^ 2 * (t_r * q₀ ^ b_r)))
            ≤ radical 12 * radical ((2 * r + 1) ^ 2 * (t_r * q₀ ^ b_r)) := h1
        _ ≤ 6 * (radical ((2 * r + 1) ^ 2) * radical (t_r * q₀ ^ b_r)) :=
            Nat.mul_le_mul hrad12 h2
        _ ≤ 6 * ((2 * r + 1) * (radical t_r * radical (q₀ ^ b_r))) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul hrad_2r h3')
        _ ≤ 6 * ((3 * r) * (t_r * q₀)) :=
            Nat.mul_le_mul_left 6 (Nat.mul_le_mul h2r (Nat.mul_le_mul (radical_le_self_f6 ht) hrad_q))
        _ = 18 * r * t_r * q₀ := by ring
    have hrad_r : (radical (3 * (2 * r + 1) ^ 2 * (4 * t_r * q₀ ^ b_r)) : ℝ) ≤
        18 * (r : ℝ) * (t_r : ℝ) * (q₀ : ℝ) := by
      have hc : (radical (3 * (2 * r + 1) ^ 2 * (4 * t_r * q₀ ^ b_r)) : ℝ) ≤ ((18 * r * t_r * q₀ : ℕ) : ℝ) :=
        Nat.cast_le.mpr hrad_le
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
    have hcast : ((4 * t_r * q₀ ^ b_r : ℕ) : ℝ) = 4 * (t_r : ℝ) * (q₀ : ℝ) ^ b_r := by
      push_cast; ring
    rw [hcast] at habc
    exact lt_of_lt_of_le habc
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by linarith)) hK_pos.le)

/-- Direct `EffectiveABC` exponent-`7/30` cap on the escape branch of
`pell7_unconditional_three_tenths_dichotomy_b_ge_eight` (`Pell7SkolemSieve.lean`). -/
theorem pell7_dichotomy_escape_cap_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h7_mem : 7 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7))) :
    16875 * P.p ^ 10 < 823543 * n ^ 3 ∨
    ∃ r ∈ P.m.primeFactors, r ≠ 7 ∧ P.m.factorization r = 1 ∧
      let b_r : ℕ := (r ^ 2 + r + 1).factorization 7
      8 ≤ b_r ∧ (7 : ℝ) ^ ((7 / 30 : ℝ) * (b_r : ℝ)) <
        K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ) / 4 := by
  rcases pell7_unconditional_three_tenths_dichotomy_b_ge_eight hodd hperf P hα1 h7_mem hp_dvd
    with hlt | ⟨r, hr_m, hr7, hfac1, hb8, ht37, hcube⟩
  · exact Or.inl hlt
  · right
    refine ⟨r, hr_m, hr7, hfac1, ?_⟩
    set b_r : ℕ := (r ^ 2 + r + 1).factorization 7
    set t_r : ℕ := (r ^ 2 + r + 1) / 7 ^ b_r
    refine ⟨hb8, ?_⟩
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m
    have hmul_eq : r ^ 2 + r + 1 = t_r * 7 ^ b_r := (Nat.div_mul_cancel (Nat.ordProj_dvd _ 7)).symm
    have hloc := abc_pell_tower_local_lower_f6 K hABC (by norm_num : (0 : ℝ) < 1 / 10)
      (by norm_num : Nat.Prime 7) (by decide) hr_pr (by omega) (by omega) hmul_eq
    have hK_pos : 0 < K (1 / 10) := (hABC (1 / 10) (by norm_num)).1
    have ht_pos : (0 : ℝ) < (t_r : ℝ) := by exact_mod_cast (by omega : 0 < t_r)
    have hr_lt : (r : ℝ) < (t_r : ℝ) ^ (1 / 2 : ℝ) * (7 : ℝ) ^ ((b_r : ℝ) / 2) := by
      have hr2 : (r : ℝ) ^ (2 : ℝ) < (t_r : ℝ) * (7 : ℝ) ^ (b_r : ℝ) := by
        have hnat : r ^ 2 < t_r * 7 ^ b_r := by omega
        have hc : ((r ^ 2 : ℕ) : ℝ) < ((t_r * 7 ^ b_r : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
        push_cast at hc
        rw [Real.rpow_ofNat, Real.rpow_natCast]
        exact hc
      have h := Real.rpow_lt_rpow (by positivity) hr2 (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.rpow_mul (Nat.cast_nonneg _), Real.mul_rpow ht_pos.le (Real.rpow_nonneg (by norm_num) _),
        ← Real.rpow_mul (by norm_num)] at h
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      have hb2 : (b_r : ℝ) * (1 / 2) = (b_r : ℝ) / 2 := by ring
      rwa [h2, Real.rpow_one, hb2] at h
    have ht_le : (t_r : ℝ) ≤ (7 : ℝ) ^ ((b_r : ℝ) / 3) := by
      have hnat_r : (t_r : ℝ) ^ (3 : ℝ) ≤ (7 : ℝ) ^ (b_r : ℝ) := by
        have hc : ((t_r ^ 3 : ℕ) : ℝ) ≤ ((7 ^ b_r : ℕ) : ℝ) := Nat.cast_le.mpr hcube
        push_cast at hc
        rw [Real.rpow_ofNat, Real.rpow_natCast]
        exact hc
      have h := Real.rpow_le_rpow (by positivity) hnat_r (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_mul ht_pos.le, ← Real.rpow_mul (by norm_num)] at h
      have h3 : (3 : ℝ) * (1 / 3) = 1 := by norm_num
      have hb3 : (b_r : ℝ) * (1 / 3) = (b_r : ℝ) / 3 := by ring
      rwa [h3, Real.rpow_one, hb3] at h
    have hrad_lt : 18 * (r : ℝ) * (t_r : ℝ) * (7 : ℝ) <
        126 * (t_r : ℝ) ^ (3 / 2 : ℝ) * (7 : ℝ) ^ ((b_r : ℝ) / 2) := by
      have ht_split : (t_r : ℝ) ^ (1 / 2 : ℝ) * (t_r : ℝ) = (t_r : ℝ) ^ (3 / 2 : ℝ) := by
        have h1 : (t_r : ℝ) ^ (1 / 2 + (1 : ℝ)) = (t_r : ℝ) ^ (1 / 2 : ℝ) * (t_r : ℝ) := by
          rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [← h1]; congr 1; norm_num
      calc
        18 * (r : ℝ) * (t_r : ℝ) * (7 : ℝ) = 126 * (t_r : ℝ) * (r : ℝ) := by ring
        _ < 126 * (t_r : ℝ) * ((t_r : ℝ) ^ (1 / 2 : ℝ) * (7 : ℝ) ^ ((b_r : ℝ) / 2)) :=
            mul_lt_mul_of_pos_left hr_lt (by positivity)
        _ = 126 * ((t_r : ℝ) ^ (1 / 2 : ℝ) * (t_r : ℝ)) * (7 : ℝ) ^ ((b_r : ℝ) / 2) := by ring
        _ = 126 * (t_r : ℝ) ^ (3 / 2 : ℝ) * (7 : ℝ) ^ ((b_r : ℝ) / 2) := by rw [ht_split]
    have hstep1 : 4 * (t_r : ℝ) * (7 : ℝ) ^ (b_r : ℝ) <
        K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ) * (t_r : ℝ) ^ (33 / 20 : ℝ) *
          (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ)) := by
      have hpow_lt := Real.rpow_lt_rpow (by positivity) hrad_lt (by norm_num : (0 : ℝ) < 11 / 10)
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by norm_num) _),
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul (by norm_num)] at hpow_lt
      have he1 : (3 / 2 : ℝ) * (11 / 10) = 33 / 20 := by norm_num
      have he2 : (b_r : ℝ) / 2 * (11 / 10) = (11 / 20 : ℝ) * (b_r : ℝ) := by ring
      have he0 : (1 : ℝ) + 1 / 10 = 11 / 10 := by norm_num
      rw [he1, he2] at hpow_lt
      have hloc' : 4 * (t_r : ℝ) * (7 : ℝ) ^ (b_r : ℝ) <
          K (1 / 10) * (18 * (r : ℝ) * (t_r : ℝ) * 7) ^ (11 / 10 : ℝ) := by
        rw [Real.rpow_natCast, ← he0]
        simpa only [Nat.cast_ofNat] using hloc
      calc
        4 * (t_r : ℝ) * (7 : ℝ) ^ (b_r : ℝ)
            < K (1 / 10) * (18 * (r : ℝ) * (t_r : ℝ) * 7) ^ (11 / 10 : ℝ) := hloc'
        _ < K (1 / 10) * ((126 : ℝ) ^ (11 / 10 : ℝ) * (t_r : ℝ) ^ (33 / 20 : ℝ) *
              (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ))) :=
            mul_lt_mul_of_pos_left hpow_lt hK_pos
        _ = K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ) * (t_r : ℝ) ^ (33 / 20 : ℝ) *
              (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ)) := by ring
    have ht_pow : (t_r : ℝ) ^ (33 / 20 : ℝ) ≤ (t_r : ℝ) * (7 : ℝ) ^ ((13 / 60 : ℝ) * (b_r : ℝ)) := by
      have hsplit : (t_r : ℝ) ^ (33 / 20 : ℝ) = (t_r : ℝ) * (t_r : ℝ) ^ (13 / 20 : ℝ) := by
        have h1 : (t_r : ℝ) ^ (1 + (13 / 20 : ℝ)) = (t_r : ℝ) * (t_r : ℝ) ^ (13 / 20 : ℝ) := by
          rw [Real.rpow_add ht_pos, Real.rpow_one]
        rw [← h1]; congr 1; norm_num
      rw [hsplit]
      refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
      have h := Real.rpow_le_rpow ht_pos.le ht_le (by norm_num : (0 : ℝ) ≤ 13 / 20)
      rw [← Real.rpow_mul (by norm_num)] at h
      have he3 : (b_r : ℝ) / 3 * (13 / 20) = (13 / 60 : ℝ) * (b_r : ℝ) := by ring
      rwa [he3] at h
    have h7_split : (7 : ℝ) ^ (b_r : ℝ) =
        (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ)) * (7 : ℝ) ^ ((7 / 30 : ℝ) * (b_r : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 7)]; congr 1; ring
    have h7_rhs : (7 : ℝ) ^ ((13 / 60 : ℝ) * (b_r : ℝ)) * (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ)) =
        (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 7)]; congr 1; ring
    have hcancel : ((t_r : ℝ) * (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ))) *
        (4 * (7 : ℝ) ^ ((7 / 30 : ℝ) * (b_r : ℝ))) <
        ((t_r : ℝ) * (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ))) *
          (K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ)) := by
      calc
        ((t_r : ℝ) * (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ))) *
            (4 * (7 : ℝ) ^ ((7 / 30 : ℝ) * (b_r : ℝ)))
            = 4 * (t_r : ℝ) * (7 : ℝ) ^ (b_r : ℝ) := by rw [h7_split]; ring
        _ < K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ) * (t_r : ℝ) ^ (33 / 20 : ℝ) *
              (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ)) := hstep1
        _ ≤ K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ) *
              ((t_r : ℝ) * (7 : ℝ) ^ ((13 / 60 : ℝ) * (b_r : ℝ))) *
              (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ)) := by gcongr
        _ = (t_r : ℝ) * ((7 : ℝ) ^ ((13 / 60 : ℝ) * (b_r : ℝ)) *
              (7 : ℝ) ^ ((11 / 20 : ℝ) * (b_r : ℝ))) *
              (K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ)) := by ring
        _ = ((t_r : ℝ) * (7 : ℝ) ^ ((23 / 30 : ℝ) * (b_r : ℝ))) *
              (K (1 / 10) * (126 : ℝ) ^ (11 / 10 : ℝ)) := by rw [h7_rhs]
    have h4lt := lt_of_mul_lt_mul_left hcancel (by positivity)
    linarith

/-- Direct `EffectiveABC` sub-cubic `3/10` bound `P.p ^ 10 < C * n ^ 3` for EVERY `α = 1` OPN
with Euler generator `q₀ = 7` (arbitrary `e₀ ≥ 1`, zero `Poly = 0`!). -/
theorem pell7_breaks_one_third_three_tenths_of_effective_abc
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K) :
    ∃ C : ℕ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → 7 ∈ P.m.primeFactors →
      P.p ∣ σ 1 (7 ^ (2 * P.m.factorization 7)) →
      P.p ^ 10 < C * n ^ 3 := by
  obtain ⟨⟨Cr, hCr_pos, hbd⟩, _⟩ :=
    abc_fixed_q0_breaks_to_quarter_and_mod3_euler_prime K hABC 7 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨C, hC_gt⟩ := exists_nat_gt (Cr ^ 10)
  have hC_pos : 0 < C := by
    have : (0 : ℝ) < (C : ℝ) := lt_trans (pow_pos hCr_pos 10) hC_gt
    exact_mod_cast this
  refine ⟨C, hC_pos, fun n hodd hperf P hα1 h7_mem hp_dvd ↦ ?_⟩
  have hp_lt := (hbd n 7 hodd hperf P hα1 h7_mem hp_dvd le_rfl).1
  have hexp : (1 + (1 / 2 : ℝ)) / (4 + 2 * (1 / 2 : ℝ)) = 3 / 10 := by norm_num
  rw [hexp] at hp_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
  have hpow10 : (P.p : ℝ) ^ 10 < Cr ^ 10 * (n : ℝ) ^ 3 := by
    have h := pow_lt_pow_left₀ hp_lt (Nat.cast_nonneg _) (by decide : 10 ≠ 0)
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 10 : ℝ)) 10, ← Real.rpow_mul hn_pos.le] at h
    have h3 : (3 / 10 : ℝ) * (10 : ℕ) = (3 : ℕ) := by push_cast; norm_num
    rwa [h3, Real.rpow_natCast] at h
  have hreal : ((P.p ^ 10 : ℕ) : ℝ) < ((C * n ^ 3 : ℕ) : ℝ) := by
    push_cast
    exact lt_trans hpow10 (mul_lt_mul_of_pos_right hC_gt (pow_pos hn_pos 3))
  exact Nat.cast_lt.mp hreal

/-- Sharp fixed-`q₀ ≡ 2 (mod 3)` zero-`K^s`-blowup Euler-prime bound `P.p ^ (6 - δ) ≪_{q₀, δ} n`
(strictly for Euler prime `P.p`!). -/
theorem abc_fixed_q0_mod3_eq2_euler_prime_sixth
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (q₀ : ℕ) (hq₀_p : q₀.Prime) (hq₀_mod : q₀ % 3 = 2)
    (δ : ℝ) (hδ : 0 < δ) (hδ6 : δ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
      P.α = 1 → q₀ ∈ P.m.primeFactors →
      P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      (P.p : ℝ) ^ (6 - δ) < C * (n : ℝ) := by
  classical
  set ε : ℝ := δ / 100
  have hε : 0 < ε := by positivity
  obtain ⟨hK_pos, hABC_tri⟩ := hABC ε hε
  have hq₀_pos_r : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.pos
  have hq₀_gt1 : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_p.one_lt
  have hlog_q₀ : 0 < Real.log (q₀ : ℝ) := Real.log_pos hq₀_gt1
  set K_eff : ℝ := K ε * (2 * (q₀ : ℝ)) ^ (1 + ε)
  have hKeff_pos : 0 < K_eff := by positivity
  set K_big : ℝ := max 1 (K_eff ^ (4 / (1 + 6 * ε)))
  have hKbig_ge1 : (1 : ℝ) ≤ K_big := le_max_left _ _
  have hKbig_pos : 0 < K_big := by linarith
  obtain ⟨B₀₀, hB₀₀⟩ := exists_nat_gt (Real.log K_big / ((δ / 4) * Real.log (q₀ : ℝ)))
  set B₀ : ℕ := max 1 B₀₀
  have hB₀_ge1 : 1 ≤ B₀ := le_max_left _ _
  have hKbig_le_qB₀ : K_big ≤ (q₀ : ℝ) ^ ((δ / 4) * (B₀ : ℝ)) := by
    have hB₀_gt : Real.log K_big / ((δ / 4) * Real.log (q₀ : ℝ)) < (B₀ : ℝ) :=
      lt_of_lt_of_le hB₀₀ (by exact_mod_cast le_max_right 1 B₀₀)
    have hlog_le : Real.log K_big ≤ (δ / 4) * (B₀ : ℝ) * Real.log (q₀ : ℝ) := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (δ / 4) * Real.log (q₀ : ℝ))).mp hB₀_gt
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log hKbig_pos, mul_comm ((δ / 4) * (B₀ : ℝ)), ← Real.rpow_def_of_pos hq₀_pos_r] at hexp
  set M : ℕ := q₀ ^ B₀
  set C : ℝ := 3 ^ 5 * (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ))
  refine ⟨C, by positivity, fun n hodd hperf P hα1 hq₀_m hp_dvd ↦ ?_⟩
  have hm_pos : 0 < P.m := m_pos_f6 P
  obtain ⟨_, hq₀_odd, hq₀3, he1, hm_eq, hm'_pos, hcop_qm', _, _, _, _, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 hq₀_m hp_dvd
  have hqb := euler_gen_universal_qb_bounds hodd hperf P hα1 hq₀_m hp_dvd
  have hpart1 := (alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd hq₀_mod).1
  set e := P.m.factorization q₀
  set f := ((P.p + 1) / 2).factorization q₀
  set b := 2 * e - f
  set m' := P.m / q₀ ^ e
  have hb1 : 1 ≤ b := hqb.1
  have hqb_dvd : q₀ ^ b ∣ σ 1 (m' ^ 2) := hqb.2.1
  have hq2p_lt : (q₀ - 2) * P.p < q₀ * q₀ ^ b := hqb.2.2.1
  have hp_lt_3qb : P.p < 3 * q₀ ^ b := by
    have hq_le3 : q₀ ≤ 3 * (q₀ - 2) := by omega
    have hmul : q₀ * P.p < q₀ * (3 * q₀ ^ b) := by
      calc
        q₀ * P.p ≤ 3 * (q₀ - 2) * P.p := Nat.mul_le_mul_right P.p hq_le3
        _ = 3 * ((q₀ - 2) * P.p) := by ring
        _ < 3 * (q₀ * q₀ ^ b) := Nat.mul_lt_mul_of_pos_left hq2p_lt (by decide)
        _ = q₀ * (3 * q₀ ^ b) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Preimage decomposition on `m'`.
  set b_fn : ℕ → ℕ := fun r ↦ (σ 1 (r ^ (2 * m'.factorization r))).factorization q₀
  set S : Finset ℕ := m'.primeFactors.filter (fun r ↦ 1 ≤ b_fn r)
  have hS_sub : S ⊆ m'.primeFactors := Finset.filter_subset _ _
  have hm'_fac_eq : ∀ r ∈ m'.primeFactors, r ∈ P.m.primeFactors ∧ r ≠ q₀ ∧
      P.m.factorization r = m'.factorization r := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_m' : r ∣ m' := Nat.dvd_of_mem_primeFactors hr
    have hr_ne : r ≠ q₀ := fun heq ↦ by
      have hq_dvd : q₀ ∣ m' := by rwa [heq] at hr_dvd_m'
      exact (hq₀_p.coprime_iff_not_dvd.mp hcop_qm') hq_dvd
    have hr_m : r ∈ P.m.primeFactors := by
      have hr_dvd_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_m' _
      exact Nat.mem_primeFactors.mpr ⟨hr_pr, hr_dvd_m, hm_pos.ne'⟩
    have hq_fac0 : q₀.factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hd ↦
        hr_ne ((Nat.prime_dvd_prime_iff_eq hr_pr hq₀_p).mp hd)
    have hfac : P.m.factorization r = m'.factorization r := by
      conv_lhs => rw [hm_eq]
      rw [Nat.factorization_mul (pow_ne_zero e hq₀_p.ne_zero) hm'_pos.ne', add_apply,
        Nat.factorization_pow, smul_apply, hq_fac0, smul_zero, zero_add]
    exact ⟨hr_m, hr_ne, hfac⟩
  have hb_le_sum : b ≤ ∑ r ∈ S, b_fn r := by
    have hσm'_pos : 0 < σ 1 (m' ^ 2) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd ↦ Nat.pos_of_mem_divisors hd)
        ⟨1, Nat.one_mem_divisors.mpr (pow_pos hm'_pos 2).ne'⟩
    have hb_le_fac : b ≤ (σ 1 (m' ^ 2)).factorization q₀ :=
      (hq₀_p.pow_dvd_iff_le_factorization hσm'_pos.ne').mp hqb_dvd
    have hfac_prod : (σ 1 (m' ^ 2)).factorization q₀ = ∑ r ∈ m'.primeFactors, b_fn r := by
      rw [sigma_sq_eq_prod_components_f6 hm'_pos]
      exact Nat.factorization_prod_apply fun r hr ↦
        (sigma_pp_pos_f6 (Nat.prime_of_mem_primeFactors hr) _).ne'
    have hsum_eq : ∑ r ∈ S, b_fn r = ∑ r ∈ m'.primeFactors, b_fn r := by
      refine Finset.sum_filter_of_ne fun r _ hne ↦ by omega
    omega
  -- Split `S` into `S_good` (`B₀ ≤ b_r ∨ M ≤ r`) and `S_bad` (`b_r < B₀ ∧ r < M`).
  set S_good := S.filter (fun r ↦ B₀ ≤ b_fn r ∨ M ≤ r)
  set S_bad := S.filter (fun r ↦ ¬ (B₀ ≤ b_fn r ∨ M ≤ r))
  have hS_good_sub : S_good ⊆ m'.primeFactors := (Finset.filter_subset _ _).trans hS_sub
  have hsum_split : (∑ r ∈ S_good, b_fn r) + (∑ r ∈ S_bad, b_fn r) = ∑ r ∈ S, b_fn r :=
    Finset.sum_filter_add_sum_filter_not S (fun r ↦ B₀ ≤ b_fn r ∨ M ≤ r) b_fn
  have hbad_sum_le : ∑ r ∈ S_bad, b_fn r ≤ M * B₀ := by
    have hsub_rng : S_bad ⊆ Finset.range M := by
      intro r hr
      have hnot := (Finset.mem_filter.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    have hcard_le : S_bad.card ≤ M := by
      simpa only [Finset.card_range] using Finset.card_le_card hsub_rng
    calc
      ∑ r ∈ S_bad, b_fn r ≤ ∑ _r ∈ S_bad, B₀ :=
        Finset.sum_le_sum fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega
      _ = S_bad.card * B₀ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ M * B₀ := Nat.mul_le_mul_right B₀ hcard_le
  -- Every `r ∈ S_good` satisfies `(q₀ : ℝ) ^ ((4 - δ / 2) * b_fn r) ≤ r ^ (2 * a_r)`.
  have hgood_local : ∀ r ∈ S_good,
      (q₀ : ℝ) ^ ((4 - δ / 2) * (b_fn r : ℝ)) ≤ ((r ^ (2 * m'.factorization r) : ℕ) : ℝ) := by
    intro r hr_good
    have hr_S : r ∈ S := (Finset.mem_filter.mp hr_good).1
    have hr_m' : r ∈ m'.primeFactors := hS_sub hr_S
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_m'
    have hbr1 : 1 ≤ b_fn r := (Finset.mem_filter.mp hr_S).2
    have hr_info := hm'_fac_eq r hr_m'
    have hq_dvd_σr : q₀ ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      rw [hr_info.2.2]
      exact (hq₀_p.dvd_iff_one_le_factorization (sigma_pp_pos_f6 hr_pr _).ne').mpr hbr1
    have ha_ge2 : 2 ≤ m'.factorization r := by
      rw [← hr_info.2.2]; exact hpart1 r hr_info.1 hr_info.2.1 hq_dvd_σr
    set a_r := m'.factorization r
    set b_r := b_fn r
    by_cases hbr_big : B₀ ≤ b_r
    · -- Branch 1 (`B₀ ≤ b_r`): `EffectiveABC` on `1 + (r - 1) * t_r * q₀^b_r = r^(2*a_r + 1)`.
      have hr_odd : Odd r := by
        have hr_dvd_n : r ∣ n := by
          conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_info.1) (by decide)) _
        exact odd_of_dvd_odd_f6 hodd hr_dvd_n
      have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_odd; omega
      set t_r := σ 1 (r ^ (2 * a_r)) / q₀ ^ b_r
      have hσr_eq : σ 1 (r ^ (2 * a_r)) = t_r * q₀ ^ b_r := (Nat.div_mul_cancel (Nat.ordProj_dvd _ q₀)).symm
      have ht_pos : 1 ≤ t_r := by
        have hpos := sigma_pp_pos_f6 hr_pr (2 * a_r)
        rcases Nat.eq_zero_or_pos t_r with h0 | hp
        · rw [h0, zero_mul] at hσr_eq; omega
        · exact hp
      have hgeom : 1 + (r - 1) * (t_r * q₀ ^ b_r) = r ^ (2 * a_r + 1) := by
        rw [← hσr_eq]; exact sigma_one_prime_pow_geom_eq hr_pr (2 * a_r)
      have habc := hABC_tri 1 ((r - 1) * (t_r * q₀ ^ b_r)) (r ^ (2 * a_r + 1)) (by decide)
        (Nat.mul_pos (by omega) (Nat.mul_pos ht_pos (pow_pos hq₀_p.pos b_r))) hgeom
        (Nat.coprime_one_left _)
      have hrad_ub : q₀ ^ b_r * radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) <
          2 * q₀ * r ^ (2 * a_r + 2) := by
        have h1 := radical_mul_le (Nat.mul_pos (by decide : 0 < 1)
          (Nat.mul_pos (by omega : 0 < r - 1) (Nat.mul_pos ht_pos (pow_pos hq₀_p.pos b_r)))).ne'
          (pow_pos hr_pr.pos (2 * a_r + 1)).ne'
        have h2 := radical_mul_le (by omega : r - 1 ≠ 0) (Nat.mul_pos ht_pos (pow_pos hq₀_p.pos b_r)).ne'
        have h3 := radical_mul_le (by omega : t_r ≠ 0) (pow_pos hq₀_p.pos b_r).ne'
        have hrad_q : radical (q₀ ^ b_r) ≤ q₀ := le_trans (radical_pow_le b_r) (radical_le_self_f6 hq₀_p.pos)
        have hrad_r : radical (r ^ (2 * a_r + 1)) ≤ r :=
          le_trans (radical_pow_le (2 * a_r + 1)) (radical_le_self_f6 hr_pr.pos)
        have hrad_le : radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) ≤
            q₀ * t_r * r ^ 2 := by
          calc
            radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1))
                ≤ radical (1 * ((r - 1) * (t_r * q₀ ^ b_r))) * radical (r ^ (2 * a_r + 1)) := h1
            _ = radical ((r - 1) * (t_r * q₀ ^ b_r)) * radical (r ^ (2 * a_r + 1)) := by rw [one_mul]
            _ ≤ (radical (r - 1) * radical (t_r * q₀ ^ b_r)) * r :=
                Nat.mul_le_mul h2 hrad_r
            _ ≤ ((r - 1) * (radical t_r * radical (q₀ ^ b_r))) * r :=
                Nat.mul_le_mul_right r (Nat.mul_le_mul (radical_le_self_f6 (by omega)) h3)
            _ ≤ (r * (t_r * q₀)) * r :=
                Nat.mul_le_mul_right r (Nat.mul_le_mul (by omega)
                  (Nat.mul_le_mul (radical_le_self_f6 ht_pos) hrad_q))
            _ = q₀ * t_r * r ^ 2 := by ring
        have hσ_lt : σ 1 (r ^ (2 * a_r)) < 2 * r ^ (2 * a_r) := by
          have h := two_mul_sigma_lt_three_mul_f6 hr_pr hr3 (2 * a_r); omega
        calc
          q₀ ^ b_r * radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1))
              ≤ q₀ ^ b_r * (q₀ * t_r * r ^ 2) := Nat.mul_le_mul_left _ hrad_le
          _ = q₀ * (t_r * q₀ ^ b_r) * r ^ 2 := by ring
          _ = q₀ * σ 1 (r ^ (2 * a_r)) * r ^ 2 := by rw [← hσr_eq]
          _ < q₀ * (2 * r ^ (2 * a_r)) * r ^ 2 :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hσ_lt hq₀_p.pos) (pow_pos hr_pr.pos 2)
          _ = 2 * q₀ * r ^ (2 * a_r + 2) := by ring
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pr.pos
      have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pr.one_le
      have hqb_r_pos : (0 : ℝ) < ((q₀ ^ b_r : ℕ) : ℝ) := by exact_mod_cast pow_pos hq₀_p.pos b_r
      have hstep_q : (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ)) <
          K_eff * (r : ℝ) ^ (1 + (2 * (a_r : ℝ) + 2) * ε) := by
        have hmul_abc : ((r ^ (2 * a_r + 1) : ℕ) : ℝ) * (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ)) <
            K ε * (2 * (q₀ : ℝ) * ((r ^ (2 * a_r + 2) : ℕ) : ℝ)) ^ (1 + ε) := by
          have hqbr_pow : ((q₀ ^ b_r : ℕ) : ℝ) ^ (1 + ε) = (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ)) := by
            rw [Nat.cast_pow, ← Real.rpow_natCast (q₀ : ℝ) b_r, ← Real.rpow_mul hq₀_pos_r.le, mul_comm]
          have hrad_r : ((q₀ ^ b_r : ℕ) : ℝ) * (radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) : ℝ) <
              2 * (q₀ : ℝ) * ((r ^ (2 * a_r + 2) : ℕ) : ℝ) := by
            have hc : ((q₀ ^ b_r * radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) : ℕ) : ℝ) <
                ((2 * q₀ * r ^ (2 * a_r + 2) : ℕ) : ℝ) := Nat.cast_lt.mpr hrad_ub
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using hc
          calc
            ((r ^ (2 * a_r + 1) : ℕ) : ℝ) * (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ))
                = ((r ^ (2 * a_r + 1) : ℕ) : ℝ) * ((q₀ ^ b_r : ℕ) : ℝ) ^ (1 + ε) := by rw [hqbr_pow]
            _ < (K ε * (radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) : ℝ) ^ (1 + ε)) *
                  ((q₀ ^ b_r : ℕ) : ℝ) ^ (1 + ε) :=
                mul_lt_mul_of_pos_right habc (Real.rpow_pos_of_pos hqb_r_pos _)
            _ = K ε * (((q₀ ^ b_r : ℕ) : ℝ) *
                  (radical (1 * ((r - 1) * (t_r * q₀ ^ b_r)) * r ^ (2 * a_r + 1)) : ℝ)) ^ (1 + ε) := by
                rw [Real.mul_rpow hqb_r_pos.le (Nat.cast_nonneg _)]; ring
            _ < K ε * (2 * (q₀ : ℝ) * ((r ^ (2 * a_r + 2) : ℕ) : ℝ)) ^ (1 + ε) :=
                mul_lt_mul_of_pos_left
                  (Real.rpow_lt_rpow (by positivity) hrad_r (by linarith)) hK_pos
        have hrhs_eq : K ε * (2 * (q₀ : ℝ) * ((r ^ (2 * a_r + 2) : ℕ) : ℝ)) ^ (1 + ε) =
            ((r ^ (2 * a_r + 1) : ℕ) : ℝ) * (K_eff * (r : ℝ) ^ (1 + (2 * (a_r : ℝ) + 2) * ε)) := by
          rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Nat.cast_pow,
            ← Real.rpow_natCast (r : ℝ) (2 * a_r + 2), ← Real.rpow_mul hr_pos_r.le,
            Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) (2 * a_r + 1)]
          have hsum_r : (r : ℝ) ^ ((2 * a_r + 1 : ℕ) : ℝ) * (r : ℝ) ^ (1 + (2 * (a_r : ℝ) + 2) * ε) =
              (r : ℝ) ^ (((2 * a_r + 2 : ℕ) : ℝ) * (1 + ε)) := by
            rw [← Real.rpow_add hr_pos_r]; congr 1; push_cast; ring
          rw [← hsum_r]; dsimp only [K_eff]; ring
        rw [hrhs_eq] at hmul_abc
        exact lt_of_mul_lt_mul_left hmul_abc (by positivity)
      have hr_exp_le : 1 + (2 * (a_r : ℝ) + 2) * ε ≤ ((2 * a_r : ℕ) : ℝ) * ((1 + 6 * ε) / 4) := by
        have ha_r : (2 : ℝ) ≤ (a_r : ℝ) := by exact_mod_cast ha_ge2
        push_cast
        have h2 : (4 : ℝ) * (1 + 2 * ε) ≤ (2 * (a_r : ℝ)) * (1 + 2 * ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hr_pow_le : (r : ℝ) ^ (1 + (2 * (a_r : ℝ) + 2) * ε) ≤
          ((r ^ (2 * a_r) : ℕ) : ℝ) ^ ((1 + 6 * ε) / 4) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (r : ℝ) (2 * a_r), ← Real.rpow_mul hr_pos_r.le]
        exact Real.rpow_le_rpow_of_exponent_le hr_ge1 hr_exp_le
      have hstep2 : (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ)) <
          K_eff * ((r ^ (2 * a_r) : ℕ) : ℝ) ^ ((1 + 6 * ε) / 4) :=
        lt_of_lt_of_le hstep_q (mul_le_mul_of_nonneg_left hr_pow_le hKeff_pos.le)
      have hroot := Real.rpow_lt_rpow (Real.rpow_nonneg hq₀_pos_r.le _) hstep2
        (by positivity : (0 : ℝ) < 4 / (1 + 6 * ε))
      rw [← Real.rpow_mul hq₀_pos_r.le, Real.mul_rpow hKeff_pos.le (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hroot
      have hexp_r : (1 + 6 * ε) / 4 * (4 / (1 + 6 * ε)) = 1 := by
        field_simp [show 1 + 6 * ε ≠ 0 by positivity]
      rw [hexp_r, Real.rpow_one] at hroot
      have hexp_q : (4 - δ / 4) * (b_r : ℝ) ≤ (1 + ε) * (b_r : ℝ) * (4 / (1 + 6 * ε)) := by
        have hcoef : 4 - δ / 4 ≤ (1 + ε) * (4 / (1 + 6 * ε)) := by
          rw [show (1 + ε) * (4 / (1 + 6 * ε)) = 4 * (1 + ε) / (1 + 6 * ε) by ring,
            le_div_iff₀ (by positivity)]
          have hδsq : 0 ≤ δ * δ := mul_nonneg hδ.le hδ.le
          dsimp only [ε]; linarith
        have := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg b_r)
        linarith
      have hKbig_le : K_big ≤ (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) := by
        refine le_trans hKbig_le_qB₀ (Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le ?_)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hbr_big) (by positivity)
      have hq_split : (q₀ : ℝ) ^ ((4 - δ / 4) * (b_r : ℝ)) =
          (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) * (q₀ : ℝ) ^ ((4 - δ / 2) * (b_r : ℝ)) := by
        rw [← Real.rpow_add hq₀_pos_r]; congr 1; ring
      have hmul_le : (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) * (q₀ : ℝ) ^ ((4 - δ / 2) * (b_r : ℝ)) ≤
          (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) * ((r ^ (2 * a_r) : ℕ) : ℝ) := by
        calc
          (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) * (q₀ : ℝ) ^ ((4 - δ / 2) * (b_r : ℝ))
              = (q₀ : ℝ) ^ ((4 - δ / 4) * (b_r : ℝ)) := hq_split.symm
          _ ≤ (q₀ : ℝ) ^ ((1 + ε) * (b_r : ℝ) * (4 / (1 + 6 * ε))) :=
              Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp_q
          _ ≤ K_eff ^ (4 / (1 + 6 * ε)) * ((r ^ (2 * a_r) : ℕ) : ℝ) := hroot.le
          _ ≤ K_big * ((r ^ (2 * a_r) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right (le_max_right 1 _) (Nat.cast_nonneg _)
          _ ≤ (q₀ : ℝ) ^ ((δ / 4) * (b_r : ℝ)) * ((r ^ (2 * a_r) : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hKbig_le (Nat.cast_nonneg _)
      exact le_of_mul_le_mul_left hmul_le (Real.rpow_pos_of_pos hq₀_pos_r _)
    · -- Branch 2 (`b_r < B₀` and `M ≤ r` with `M = q₀^B₀`):
      have hr_big : M ≤ r := (Finset.mem_filter.mp hr_good).2.resolve_left hbr_big
      have hbr_le : b_r ≤ B₀ := by omega
      have hM4_le : M ^ 4 ≤ r ^ (2 * a_r) := by
        calc
          M ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr_big 4
          _ ≤ r ^ (2 * a_r) := Nat.pow_le_pow_right hr_pr.pos (by omega)
      have hM4_eq : ((M ^ 4 : ℕ) : ℝ) = (q₀ : ℝ) ^ (4 * (B₀ : ℝ)) := by
        dsimp only [M]
        rw [← pow_mul, Nat.cast_pow, ← Real.rpow_natCast (q₀ : ℝ) (B₀ * 4)]
        congr 1; push_cast; ring
      have hexp_le : (4 - δ / 2) * (b_r : ℝ) ≤ 4 * (B₀ : ℝ) := by
        have hb_r_le : (b_r : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hbr_le
        have h1 : (4 - δ / 2) * (b_r : ℝ) ≤ 4 * (b_r : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
        linarith
      calc
        (q₀ : ℝ) ^ ((4 - δ / 2) * (b_r : ℝ))
            ≤ (q₀ : ℝ) ^ (4 * (B₀ : ℝ)) := Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp_le
        _ = ((M ^ 4 : ℕ) : ℝ) := hM4_eq.symm
        _ ≤ ((r ^ (2 * a_r) : ℕ) : ℝ) := by exact_mod_cast hM4_le
  -- Multiply across `S_good`: `(q₀ : ℝ) ^ ((4 - δ / 2) * ∑ S_good b_r) ≤ m' ^ 2`.
  have hprod_good : (q₀ : ℝ) ^ ((4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ)) ≤ ((m' ^ 2 : ℕ) : ℝ) := by
    have hprod_le : (∏ r ∈ S_good, (q₀ : ℝ) ^ ((4 - δ / 2) * (b_fn r : ℝ))) ≤
        ∏ r ∈ S_good, ((r ^ (2 * m'.factorization r) : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun r _ ↦ Real.rpow_nonneg hq₀_pos_r.le _) hgood_local
    have hprod_eq_rpow : ∏ r ∈ S_good, (q₀ : ℝ) ^ ((4 - δ / 2) * (b_fn r : ℝ)) =
        (q₀ : ℝ) ^ ((4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ)) := by
      rw [← Real.rpow_sum_of_pos hq₀_pos_r, ← Finset.mul_sum, Nat.cast_sum]
    have hprod_le_m'2 : ∏ r ∈ S_good, r ^ (2 * m'.factorization r) ≤ m' ^ 2 := by
      have hm'2_prod : ∏ r ∈ m'.primeFactors, r ^ (2 * m'.factorization r) = m' ^ 2 := by
        have hself := Nat.prod_factorization_pow_eq_self hm'_pos.ne'
        rw [Finsupp.prod, Nat.support_factorization] at hself
        calc
          ∏ r ∈ m'.primeFactors, r ^ (2 * m'.factorization r)
              = ∏ r ∈ m'.primeFactors, (r ^ m'.factorization r) ^ 2 := by
                refine Finset.prod_congr rfl fun r _ ↦ by rw [← pow_mul, mul_comm]
          _ = (∏ r ∈ m'.primeFactors, r ^ m'.factorization r) ^ 2 := Finset.prod_pow _ 2 _
          _ = m' ^ 2 := by rw [hself]
      rw [← hm'2_prod]
      exact Finset.prod_le_prod_of_subset_of_one_le hS_good_sub fun r hr _ ↦
        one_le_pow₀ (Nat.prime_of_mem_primeFactors hr).one_le
    calc
      (q₀ : ℝ) ^ ((4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ))
          = ∏ r ∈ S_good, (q₀ : ℝ) ^ ((4 - δ / 2) * (b_fn r : ℝ)) := hprod_eq_rpow.symm
      _ ≤ ∏ r ∈ S_good, ((r ^ (2 * m'.factorization r) : ℕ) : ℝ) := hprod_le
      _ = ((∏ r ∈ S_good, r ^ (2 * m'.factorization r) : ℕ) : ℝ) := (Nat.cast_prod _ _).symm
      _ ≤ ((m' ^ 2 : ℕ) : ℝ) := by exact_mod_cast hprod_le_m'2
  -- Combine with `b ≤ ∑ S_good + M * B₀`, `q₀^b ≤ q₀^(2e)`, and `P.p < 3 * q₀^b`.
  have hqb_m'2 : (q₀ : ℝ) ^ ((4 - δ / 2) * (b : ℝ)) ≤
      (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * ((m' ^ 2 : ℕ) : ℝ) := by
    have hb_le_r : (b : ℝ) ≤ ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ) + ((M * B₀ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : b ≤ (∑ r ∈ S_good, b_fn r) + M * B₀)
    have hexp_le : (4 - δ / 2) * (b : ℝ) ≤
        ((4 * (M * B₀ : ℕ) : ℕ) : ℝ) + (4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ) := by
      have h1 : (4 - δ / 2) * (b : ℝ) ≤
          (4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ) + (4 - δ / 2) * ((M * B₀ : ℕ) : ℝ) := by
        have := mul_le_mul_of_nonneg_left hb_le_r (by linarith : (0 : ℝ) ≤ 4 - δ / 2)
        linarith
      have h2 : (4 - δ / 2) * ((M * B₀ : ℕ) : ℝ) ≤ ((4 * (M * B₀ : ℕ) : ℕ) : ℝ) := by
        have hle := mul_le_mul_of_nonneg_right (by linarith : 4 - δ / 2 ≤ 4) (Nat.cast_nonneg (M * B₀))
        push_cast at hle ⊢
        linarith
      linarith
    calc
      (q₀ : ℝ) ^ ((4 - δ / 2) * (b : ℝ))
          ≤ (q₀ : ℝ) ^ (((4 * (M * B₀ : ℕ) : ℕ) : ℝ) + (4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le hexp_le
      _ = (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * (q₀ : ℝ) ^ ((4 - δ / 2) * ((∑ r ∈ S_good, b_fn r : ℕ) : ℝ)) := by
            rw [Real.rpow_add hq₀_pos_r, Real.rpow_natCast]
      _ ≤ (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * ((m' ^ 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hprod_good (by positivity)
  have hn_ge_pqb : (P.p : ℝ) * (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ)) ≤
      (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * (n : ℝ) := by
    have hn_eq_r : (n : ℝ) = (P.p : ℝ) * ((q₀ ^ (2 * e) : ℕ) : ℝ) * ((m' ^ 2 : ℕ) : ℝ) := by
      have hnat : n = P.p * q₀ ^ (2 * e) * m' ^ 2 := by
        conv_lhs => rw [P.hn_eq]
        change P.p ^ P.α * P.m ^ 2 = _
        rw [hα1, pow_one, hm_eq]; ring
      exact_mod_cast hnat
    have hqb_le_q2e : (q₀ : ℝ) ^ (b : ℝ) ≤ ((q₀ ^ (2 * e) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (q₀ : ℝ) (2 * e)]
      exact Real.rpow_le_rpow_of_exponent_le hq₀_gt1.le (by exact_mod_cast (by dsimp only [b]; omega : b ≤ 2 * e))
    have hq5_eq : (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ)) =
        (q₀ : ℝ) ^ (b : ℝ) * (q₀ : ℝ) ^ ((4 - δ / 2) * (b : ℝ)) := by
      rw [← Real.rpow_add hq₀_pos_r]; congr 1; ring
    calc
      (P.p : ℝ) * (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ))
          = (P.p : ℝ) * (q₀ : ℝ) ^ (b : ℝ) * (q₀ : ℝ) ^ ((4 - δ / 2) * (b : ℝ)) := by rw [hq5_eq]; ring
      _ ≤ (P.p : ℝ) * ((q₀ ^ (2 * e) : ℕ) : ℝ) * ((q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * ((m' ^ 2 : ℕ) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqb_le_q2e (Nat.cast_nonneg _)) hqb_m'2
            (Real.rpow_nonneg hq₀_pos_r.le _) (by positivity)
      _ = (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * ((P.p : ℝ) * ((q₀ ^ (2 * e) : ℕ) : ℝ) * ((m' ^ 2 : ℕ) : ℝ)) := by ring
      _ = (q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * (n : ℝ) := by rw [hn_eq_r]
  have hp_pos : (0 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.pos
  have hp_gt1 : (1 : ℝ) < (P.p : ℝ) := by exact_mod_cast P.hp_prime.one_lt
  have hp_lt_r : (P.p : ℝ) < 3 * (q₀ : ℝ) ^ (b : ℝ) := by
    have hc : (P.p : ℝ) < ((3 * q₀ ^ b : ℕ) : ℝ) := Nat.cast_lt.mpr hp_lt_3qb
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using hc
  have hp_pow5 : (P.p : ℝ) ^ (5 - δ / 2) < 3 ^ 5 * (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ)) := by
    have h := Real.rpow_lt_rpow hp_pos.le hp_lt_r (by linarith : (0 : ℝ) < 5 - δ / 2)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hq₀_pos_r.le _),
      ← Real.rpow_mul hq₀_pos_r.le, mul_comm (b : ℝ)] at h
    have h3_le : (3 : ℝ) ^ (5 - δ / 2) ≤ (3 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (3 : ℝ) 5]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_right h3_le (Real.rpow_nonneg hq₀_pos_r.le _))
  have hp_6_eq : (P.p : ℝ) ^ (6 - δ / 2) = (P.p : ℝ) * (P.p : ℝ) ^ (5 - δ / 2) := by
    have h1 : (P.p : ℝ) ^ (1 + (5 - δ / 2)) = (P.p : ℝ) * (P.p : ℝ) ^ (5 - δ / 2) := by
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    rw [← h1]; congr 1; ring
  calc
    (P.p : ℝ) ^ (6 - δ) < (P.p : ℝ) ^ (6 - δ / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt hp_gt1 (by linarith)
    _ = (P.p : ℝ) * (P.p : ℝ) ^ (5 - δ / 2) := hp_6_eq
    _ < (P.p : ℝ) * (3 ^ 5 * (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ))) :=
        mul_lt_mul_of_pos_left hp_pow5 hp_pos
    _ = 3 ^ 5 * ((P.p : ℝ) * (q₀ : ℝ) ^ ((5 - δ / 2) * (b : ℝ))) := by ring
    _ ≤ 3 ^ 5 * ((q₀ : ℝ) ^ (4 * (M * B₀ : ℕ)) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hn_ge_pqb (by norm_num)
    _ = C * (n : ℝ) := by dsimp only [C]; ring

/-! ### Block 4 (`F6C-2`) — Complete Uniform `P₁(N) ≤ C(δ) N^(1/4 + δ)` Under `JRB` Alone -/

private theorem euler_decomp_unique_f6 {n : ℕ} (P : OddPerfectParams n)
    {p α m : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p m) (hα4 : α % 4 = 1)
    (hn : n = p ^ α * m ^ 2) : p = P.p ∧ α = P.α ∧ m = P.m := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have h0 : m = 0 := by omega
    rw [h0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hn
    have hn_pos : 0 < n := by
      rw [P.hn_eq]
      exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (m_pos_f6 P) 2)
    omega
  have hPm_pos : 0 < P.m := m_pos_f6 P
  have hfact_p : ∀ (p' α' m' : ℕ), p'.Prime → 0 < m' → Nat.Coprime p' m' →
      n = p' ^ α' * m' ^ 2 → n.factorization p' = α' ∧
      ∀ q, q ≠ p' → n.factorization q = 2 * m'.factorization q := by
    intro p' α' m' hp' hm' hcop' hn'
    have h1 : p' ^ α' ≠ 0 := pow_ne_zero α' hp'.ne_zero
    have h2 : m' ^ 2 ≠ 0 := pow_ne_zero 2 hm'.ne'
    have hndvd : ¬ (p' ∣ m') := hp'.coprime_iff_not_dvd.mp hcop'
    constructor
    · rw [hn', Nat.factorization_mul h1 h2, add_apply, hp'.factorization_pow,
        Finsupp.single_eq_same, Nat.factorization_pow, smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd hndvd, mul_zero, add_zero]
    · intro q hqne
      rw [hn', Nat.factorization_mul h1 h2, add_apply, hp'.factorization_pow,
        Finsupp.single_eq_of_ne hqne, zero_add, Nat.factorization_pow,
        smul_apply, smul_eq_mul]
  obtain ⟨hf_p, hf_other⟩ := hfact_p p α m hp hm_pos hcop hn
  obtain ⟨hPf_p, _⟩ := hfact_p P.p P.α P.m P.hp_prime hPm_pos P.hcop P.hn_eq
  have hp_eq : p = P.p := by
    by_contra hne
    have heven := hf_other P.p (Ne.symm hne)
    rw [hPf_p] at heven
    have := P.hα4
    omega
  subst hp_eq
  have hα_eq : α = P.α := by rw [← hf_p, hPf_p]
  subst hα_eq
  have hm2_eq : m ^ 2 = P.m ^ 2 := by
    have hmul : P.p ^ P.α * m ^ 2 = P.p ^ P.α * P.m ^ 2 := by rw [← hn, ← P.hn_eq]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos P.hp_prime.pos P.α) hmul
  exact ⟨rfl, rfl, Nat.pow_left_injective (by decide : 2 ≠ 0) hm2_eq⟩

/-- Rational root numerator bound for any nonzero univariate polynomial `P₁ : MvPolynomial (Fin 1) ℚ`:
if `P₁(A / C) = 0` with `0 < A`, `0 < C`, `Nat.Coprime A C`, then `A ≤ M₀(P₁)`. -/
private theorem mvPoly_fin1_roots_bound_f6 (P₁ : MvPolynomial (Fin 1) ℚ) (hP₁ : P₁ ≠ 0) :
    ∃ M₀ : ℕ, ∀ A C : ℕ, 0 < A → 0 < C → Nat.Coprime A C →
      MvPolynomial.aeval (fun _ : Fin 1 ↦ (A : ℚ) / (C : ℚ)) P₁ = 0 → A ≤ M₀ := by
  classical
  set φ : MvPolynomial (Fin 1) ℚ →ₐ[ℚ] Polynomial ℚ :=
    MvPolynomial.aeval (fun _ : Fin 1 ↦ (Polynomial.X : Polynomial ℚ))
  set Q₁ : Polynomial ℚ := φ P₁
  have hQ₁_ne : Q₁ ≠ 0 := by
    intro h0
    have hcomp : (Polynomial.aeval (MvPolynomial.X (0 : Fin 1))).comp φ =
        AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, AlgHom.id_apply]
      dsimp only [φ]
      rw [MvPolynomial.aeval_X, Polynomial.aeval_X, Subsingleton.elim i 0]
    have hP0 : P₁ = 0 := by
      calc
        P₁ = AlgHom.id ℚ (MvPolynomial (Fin 1) ℚ) P₁ := rfl
        _ = Polynomial.aeval (MvPolynomial.X (0 : Fin 1)) Q₁ := by rw [← hcomp]; rfl
        _ = 0 := by rw [h0, _root_.map_zero]
    exact hP₁ hP0
  set M₀ : ℕ := Q₁.roots.toFinset.sup (fun x : ℚ ↦ x.num.natAbs)
  refine ⟨M₀, fun A C hA hC hcop hzero ↦ ?_⟩
  set r : ℚ := (A : ℚ) / (C : ℚ)
  have heval_eq : Polynomial.eval r Q₁ = MvPolynomial.aeval (fun _ : Fin 1 ↦ r) P₁ := by
    have hcomp : (Polynomial.aeval r).comp φ = MvPolynomial.aeval (fun _ : Fin 1 ↦ r) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply]
      dsimp only [φ]
      rw [MvPolynomial.aeval_X, Polynomial.aeval_X, MvPolynomial.aeval_X]
    rw [← Polynomial.coe_aeval_eq_eval]
    change ((Polynomial.aeval r).comp φ) P₁ = _
    rw [hcomp]
  have hr_root : r ∈ Q₁.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ₁_ne, Polynomial.IsRoot.def, heval_eq]
    exact hzero
  have hr_le_M₀ : r.num.natAbs ≤ M₀ := Finset.le_sup (f := fun x : ℚ ↦ x.num.natAbs) hr_root
  have hA_le_num : A ≤ r.num.natAbs := by
    have hC_ne : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
    have hr_ne : r ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hA.ne') hC_ne
    have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
    have hnum_ne : r.num ≠ 0 := fun h0 ↦ hr_ne (by rw [← r.num_div_den, h0, Int.cast_zero, zero_div])
    have hq_eq : (A : ℚ) * (r.den : ℚ) = (r.num : ℚ) * (C : ℚ) := by
      have h1 : r * (C : ℚ) = (A : ℚ) := div_mul_cancel₀ (A : ℚ) hC_ne
      have h2 : r * (r.den : ℚ) = (r.num : ℚ) := by
        calc
          r * (r.den : ℚ) = ((r.num : ℚ) / (r.den : ℚ)) * (r.den : ℚ) := by rw [r.num_div_den]
          _ = (r.num : ℚ) := div_mul_cancel₀ _ hden_ne
      rw [← h2, ← h1]; ring
    have hz_eq : (A : ℤ) * (r.den : ℤ) = r.num * (C : ℤ) := by exact_mod_cast hq_eq
    have hn_eq : A * r.den = r.num.natAbs * C := by
      have h := congrArg Int.natAbs hz_eq
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hA_dvd : A ∣ r.num.natAbs := hcop.dvd_of_dvd_mul_right ⟨r.den, hn_eq.symm⟩
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hnum_ne) hA_dvd
  exact le_trans hA_le_num hr_le_M₀

/-- One-variable `JointRadicalBound` implies `EffectiveABC` on any coprime triple `A + B = C`
except for finitely many bounded numerators `A ≤ M₀`. -/
private theorem jrb_one_var_implies_abc_off_finite_roots_f6
    (hJ : JointRadicalBoundStmt) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M₀ : ℕ) (K₁ : ℝ), 0 < K₁ ∧
      ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.Coprime A B → Nat.Coprime A C →
        A ≤ M₀ ∨ (C : ℝ) < K₁ * (radical (A * B * C) : ℝ) ^ (1 + ε) := by
  set η : ℝ := ε / (1 + ε)
  have hη : 0 < η := by positivity
  obtain ⟨P₁, C₁, hP₁_ne, hC₁_pos, hJ1⟩ := hJ 1 η hη
  obtain ⟨M₀, hM₀⟩ := mvPoly_fin1_roots_bound_f6 P₁ hP₁_ne
  set K₁ : ℝ := C₁ ^ (1 + ε) + 1
  refine ⟨M₀, K₁, by positivity, fun A B C hA hB hsum hcop_AB hcop_AC ↦ ?_⟩
  have hC : 0 < C := by omega
  by_cases hzero : MvPolynomial.aeval (fun _ : Fin 1 ↦ (A : ℚ) / (C : ℚ)) P₁ = 0
  · exact Or.inl (hM₀ A C hA hC hcop_AC hzero)
  · right
    have hbd := hJ1 (fun _ ↦ A) (fun _ ↦ B) (fun _ ↦ C)
      (fun _ ↦ hA) (fun _ ↦ hB) (fun _ ↦ hsum) (fun _ ↦ hcop_AB) hzero
    simp only [Fin.prod_univ_one] at hbd
    have hrad_pos : (0 : ℝ) < (radical (A * B * C) : ℝ) := by
      exact_mod_cast (radical_dvd_self (Nat.mul_pos (Nat.mul_pos hA hB) hC).ne').2
    have hC_pos_r : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos_r.le _) hbd (by linarith : (0 : ℝ) ≤ 1 + ε)
    rw [← Real.rpow_mul hC_pos_r.le, Real.mul_rpow hC₁_pos.le hrad_pos.le] at hpow
    have hexp : (1 - η) * (1 + ε) = 1 := by
      dsimp only [η]; field_simp [show 1 + ε ≠ 0 by linarith]; ring
    rw [hexp, Real.rpow_one] at hpow
    have hlt : C₁ ^ (1 + ε) * (radical (A * B * C) : ℝ) ^ (1 + ε) <
        K₁ * (radical (A * B * C) : ℝ) ^ (1 + ε) := by
      have hK_gt : C₁ ^ (1 + ε) < K₁ := by dsimp only [K₁]; linarith
      exact mul_lt_mul_of_pos_right hK_gt (Real.rpow_pos_of_pos hrad_pos _)
    exact lt_of_le_of_lt hpow hlt

/-- **COMPLETE UNIFORM `P₁(N) ≤ C(δ) N^(1/4 + δ)` FOR EVERY ODD PERFECT NUMBER UNDER `JRB` ALONE**:
Covers ALL `α ≥ 1`, ALL `q₀`, ALL `e ≥ 1` with ZERO extra `Poly₁ = 0` locus (rational root bound
`Coprime A C ⇒ A ≤ M₀(P₁) ⇒ p < A ≤ M₀(P₁)` eliminates `P₁(A/C) = 0`), off the single fixed
Block 4 hypersurface family of `RadicalWallHalfJointRadical.lean` at `δ' = δ / (2 * E)`. -/
theorem odd_perfect_largest_prime_quarter_plus_delta_of_jrb
    (hJ : JointRadicalBoundStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (C : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ (p α m : ℕ), p.Prime → Nat.Coprime p m → p % 4 = 1 → α % 4 = 1 →
          n = p ^ α * m ^ 2 →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (1 / 4 + δ) ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ m.primeFactors) ∧
              (∃ i₀ : Fin r, p ∣ σ 1 ((q i₀) ^ (2 * m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((p : ℚ) ^ (α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * m.factorization (q i) + 1))))
                (Poly r) = 0 := by
  set δ' : ℝ := min δ (1 / 10)
  have hδ'_pos : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le10 : δ' ≤ 1 / 10 := min_le_right _ _
  obtain ⟨E₀, hE₀⟩ := exists_nat_gt (1 / (2 * δ'))
  set E : ℕ := E₀ + 3
  have hE3 : 3 ≤ E := by omega
  have hE_pos_r : (0 : ℝ) < (E : ℝ) := by exact_mod_cast (by omega : 0 < E)
  set ε : ℝ := min (δ' / 4) (1 / 20)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε_le_δ4 : ε ≤ δ' / 4 := min_le_left _ _
  have hε_lt6 : ε < 1 / 6 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨M₀, K₁, hK₁_pos, hJ1_abc⟩ := jrb_one_var_implies_abc_off_finite_roots_f6 hJ hε_pos
  set C_abc : ℝ := max 1 (3 * (2 : ℝ) ^ ε * (3 / 2 : ℝ) ^ ((1 + ε) / 2) * K₁)
  obtain ⟨Rmax, Poly, A₂, hPoly_ne, hA₂_pos, hJ_idx⟩ :=
    odd_perfect_index_largest_prime_subpoly_of_joint_radical hJ (δ' / (2 * (E : ℝ))) (by positivity)
  set C : ℝ := max (max 1 (M₀ : ℝ)) (max (2 * (max 1 A₂) ^ (2 * E)) C_abc)
  have hC_ge1 : (1 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨Rmax, Poly, C, hPoly_ne, by linarith, fun n hodd hperf p α m hp hcop hp4 hα4 hn_eq ↦ ?_⟩
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨rfl, rfl, rfl⟩ := euler_decomp_unique_f6 P hp hcop hα4 hn_eq
  rcases hJ_idx n hodd hperf P.p P.α P.m hp hcop hp4 hα4 hn_eq with ⟨hidx, _⟩ | hpoly
  · left
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hperf.2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
    have hn_pf_ne : n.primeFactors.Nonempty := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact ⟨P.p, Finset.mem_insert_self _ _⟩
    set r₁ : ℕ := nthLargestPrimeFactor n 1
    have hr₁_mem : r₁ ∈ n.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hn_pf_ne
    by_cases hr₁_p : r₁ = P.p
    · rw [hr₁_p]
      by_cases hα5 : 5 ≤ P.α
      · have hp4_lt_n : P.p ^ 4 < n := by
          have hp5_le : P.p ^ 5 ≤ n := by
            conv_rhs => rw [P.hn_eq]
            exact le_trans (Nat.pow_le_pow_right P.hp_prime.pos hα5)
              (Nat.le_mul_of_pos_right _ (pow_pos (m_pos_f6 P) 2))
          have hp4_lt_p5 : P.p ^ 4 < P.p ^ 5 := by
            have hp2 : 2 ≤ P.p := P.hp_prime.two_le
            have h4 : 0 < P.p ^ 4 := pow_pos P.hp_prime.pos 4
            rw [pow_succ]; nlinarith
          exact lt_of_lt_of_le hp4_lt_p5 hp5_le
        have hp_r4 : (P.p : ℝ) ^ (4 : ℝ) < (n : ℝ) := by
          have hc : ((P.p ^ 4 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hp4_lt_n
          simpa only [Nat.cast_pow, Real.rpow_ofNat] using hc
        have hp_lt_q : (P.p : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
          have h := Real.rpow_lt_rpow (by positivity) hp_r4 (by norm_num : (0 : ℝ) < 1 / 4)
          rw [← Real.rpow_mul (Nat.cast_nonneg _)] at h
          norm_num at h; exact h
        calc
          (P.p : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := hp_lt_q.le
          _ = 1 * (n : ℝ) ^ (1 / 4 : ℝ) := (one_mul _).symm
          _ ≤ C * (n : ℝ) ^ (1 / 4 + δ) :=
              mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                (Real.rpow_nonneg hn_pos.le _) (by linarith)
      · have hα1 : P.α = 1 := by omega
        obtain ⟨q₀, e, _, k, _, hq₀_m, hq₀_pr, _, hq₀3, he1, he_eq, _, _, _, hσq_eq, hk1, _, _, _,
          _, _, _, _⟩ := alpha_one_euler_gen_decomp hodd hperf P hα1
        have hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
          ⟨k, by rw [← he_eq, hσq_eq]; ring⟩
        by_cases he_le : P.m.factorization q₀ ≤ E
        · -- Bounded `e ≤ E`: `q₀ ∣ P.index`, apply `JRB` Block 4 at `δ' / (2 * E)`.
          have hq₀_dvd_idx : q₀ ∣ P.index :=
            (alpha_one_index_dvd_nonGeneratorPart_sq_mul_sigma n hodd hperf P hα1 q₀ hq₀_m hp_dvd).2.2.1
          have hσm_div : σ 1 (P.m ^ 2) / P.p ^ P.α = P.index := by
            have h := P.hsigma_m
            change σ 1 (P.m ^ 2) = P.p ^ P.α * P.s * P.u ^ 2 at h
            have h2 : σ 1 (P.m ^ 2) = P.p ^ P.α * P.index := by
              rw [h]; dsimp only [OddPerfectParams.index]; ring
            rw [h2, Nat.mul_div_cancel_left _ (pow_pos P.hp_prime.pos P.α)]
          have hq₀_bd : (q₀ : ℝ) ≤ max 1 A₂ * (n : ℝ) ^ (δ' / (2 * (E : ℝ))) := by
            have h1 := hidx q₀ hq₀_pr (by rwa [hσm_div])
            exact le_trans h1 (mul_le_mul_of_nonneg_right (le_max_right 1 A₂) (Real.rpow_nonneg hn_pos.le _))
          have hp_le_2q2E : P.p ≤ 2 * q₀ ^ (2 * E) := by
            have h1 : P.p ≤ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) :=
              Nat.le_of_dvd (sigma_pp_pos_f6 hq₀_pr _) hp_dvd
            have h2 : σ 1 (q₀ ^ (2 * P.m.factorization q₀)) < 2 * q₀ ^ (2 * P.m.factorization q₀) := by
              have h := two_mul_sigma_lt_three_mul_f6 hq₀_pr hq₀3 (2 * P.m.factorization q₀)
              omega
            have h3 : q₀ ^ (2 * P.m.factorization q₀) ≤ q₀ ^ (2 * E) :=
              Nat.pow_le_pow_right hq₀_pr.pos (by omega)
            omega
          have hp_r : (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E) := by
            have hc : (P.p : ℝ) ≤ ((2 * q₀ ^ (2 * E) : ℕ) : ℝ) := Nat.cast_le.mpr hp_le_2q2E
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc
          have hq_pow : (q₀ : ℝ) ^ (2 * E) ≤ (max 1 A₂) ^ (2 * E) * (n : ℝ) ^ δ' := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hq₀_bd (2 * E)
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (δ' / (2 * (E : ℝ)))) (2 * E),
              ← Real.rpow_mul hn_pos.le] at h1
            have hexp : δ' / (2 * (E : ℝ)) * ((2 * E : ℕ) : ℝ) = δ' := by
              push_cast; field_simp [hE_pos_r.ne']
            rwa [hexp] at h1
          have hC_ge_2A : 2 * (max 1 A₂) ^ (2 * E) ≤ C :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          calc
            (P.p : ℝ) ≤ 2 * (q₀ : ℝ) ^ (2 * E) := hp_r
            _ ≤ 2 * ((max 1 A₂) ^ (2 * E) * (n : ℝ) ^ δ') := mul_le_mul_of_nonneg_left hq_pow (by norm_num)
            _ = (2 * (max 1 A₂) ^ (2 * E)) * (n : ℝ) ^ δ' := by ring
            _ ≤ C * (n : ℝ) ^ (1 / 4 + δ) :=
                mul_le_mul hC_ge_2A (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
                  (Real.rpow_nonneg hn_pos.le _) (by linarith)
        · -- Large `e > E`: apply 1-variable `JRB` on primitive Euler triple `(A, B, C_tri)`.
          have he_gt : E < P.m.factorization q₀ := by omega
          have he3 : 3 ≤ P.m.factorization q₀ := by omega
          obtain ⟨hA_pos, hB_pos, hAB_eq_C, hcop_AB, hcop_AC, _, _, hp_lt_A, _, _⟩ :=
            alpha_one_euler_abc_primitive_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd
          rcases hJ1_abc _ _ _ hA_pos hB_pos hAB_eq_C hcop_AB hcop_AC with hA_le_M₀ | htri
          · have hp_le_M₀ : (P.p : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast le_trans hp_lt_A.le hA_le_M₀
            have hM₀_le_C : (M₀ : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
            calc
              (P.p : ℝ) ≤ C := le_trans hp_le_M₀ hM₀_le_C
              _ = C * 1 := (mul_one C).symm
              _ ≤ C * (n : ℝ) ^ (1 / 4 + δ) :=
                  mul_le_mul_of_nonneg_left
                    (Real.one_le_rpow hn_ge1 (by linarith)) (by linarith)
          · have hmaster := abc_euler_gen_master_of_triple_f6 hodd hperf P hα1 hq₀_m hp_dvd
              hK₁_pos hε_pos htri
            have hp_lt := abc_e_ge_three_of_master_f6 hodd hperf P hα1 hq₀_m hp_dvd he3
              hK₁_pos hε_pos hε_lt6 hmaster
            set eR : ℝ := (P.m.factorization q₀ : ℝ)
            set D : ℝ := 2 - 1 / eR + ε * (1 - 3 / (2 * eR))
            have heR_ge4 : (4 : ℝ) ≤ eR := by dsimp only [eR]; exact_mod_cast (by omega : 4 ≤ P.m.factorization q₀)
            have heR_gt : 1 / (2 * δ') < eR := by
              have h1 : (E₀ : ℝ) < eR := by dsimp only [eR]; exact_mod_cast (by omega : E₀ < P.m.factorization q₀)
              exact lt_trans hE₀ h1
            have hinv_e : 1 / eR < 2 * δ' := by
              rw [div_lt_iff₀ (by linarith : (0 : ℝ) < eR)]
              have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * δ')).mp heR_gt
              linarith
            have h3_2e : 3 / (2 * eR) ≤ 3 / 8 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
            have hD_lb : 2 - 2 * δ' ≤ D := by
              have hε_term : (0 : ℝ) ≤ ε * (1 - 3 / (2 * eR)) := mul_nonneg hε_pos.le (by linarith)
              dsimp only [D]; linarith
            have hD_pos : 0 < D := by linarith
            have hexp_le : (1 + ε) / (2 * D) ≤ 1 / 4 + δ' := by
              rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * D)]
              have h1 : (1 / 4 + δ') * (2 * (2 - 2 * δ')) ≤ (1 / 4 + δ') * (2 * D) :=
                mul_le_mul_of_nonneg_left (by linarith) (by linarith)
              have hδsq : δ' * δ' ≤ (1 / 10 : ℝ) * δ' := mul_le_mul_of_nonneg_right hδ'_le10 hδ'_pos.le
              linarith
            have hC_ge_abc : C_abc ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
            calc
              (P.p : ℝ) ≤ C_abc * (n : ℝ) ^ ((1 + ε) / (2 * D)) := hp_lt.le
              _ ≤ C * (n : ℝ) ^ (1 / 4 + δ) :=
                  mul_le_mul hC_ge_abc
                    (Real.rpow_le_rpow_of_exponent_le hn_ge1 (le_trans hexp_le (by linarith)))
                    (Real.rpow_nonneg hn_pos.le _) (by linarith)
    · -- Non-Euler prime `r₁ ≠ P.p`: unconditionally `r₁ ^ 4 < n`.
      have hr₁_pow4 : r₁ ^ 4 < n :=
        non_euler_prime_pow_four_lt hodd hperf P.hp_prime P.hp4 P.hα4 P.hn_eq hr₁_mem hr₁_p
      have hr₁_r4 : (r₁ : ℝ) ^ (4 : ℝ) < (n : ℝ) := by
        have hc : ((r₁ ^ 4 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr₁_pow4
        simpa only [Nat.cast_pow, Real.rpow_ofNat] using hc
      have hr₁_lt_q : (r₁ : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.rpow_lt_rpow (by positivity) hr₁_r4 (by norm_num : (0 : ℝ) < 1 / 4)
        rw [← Real.rpow_mul (Nat.cast_nonneg _)] at h
        norm_num at h; exact h
      calc
        (r₁ : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := hr₁_lt_q.le
        _ = 1 * (n : ℝ) ^ (1 / 4 : ℝ) := (one_mul _).symm
        _ ≤ C * (n : ℝ) ^ (1 / 4 + δ) :=
            mul_le_mul hC_ge1 (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
              (Real.rpow_nonneg hn_pos.le _) (by linarith)
  · exact Or.inr hpoly

/-! ### Block 5 — Anti-Spoof & Pell/Counterexample Filter -/

/-- Pure-`ℕ` anti-spoof & adversary witness filter for Front 6:
1. Descartes' spoof (`198585576189 = 3²·7²·11²·13²·22021`) violates `22021^3 < 3 * N` because
   `22021 = 19² · 61` is composite;
2. `Φ₅(3) = 11^2` and `Φ₅(7) = 2801` (prime) witness why naive unconditional sub-cubic bounds
   for unrestricted `e₀ ≥ 2, q₀ ≡ 2 (mod 3)` fail (`F6A-0`);
3. Prime `R = 313` satisfies `313^2 + 313 + 1 = 3 * 181^2`, witnessing Oracle 1's Pell adversary
   capping `P₁(N)` at `1/4` under `EffectiveABC` alone. -/
theorem descartesSpoof_front6_filter :
    ((spoofValue descartesSpoof).natAbs = 198585576189 ∧
      22021 ^ 3 > 3 * (spoofValue descartesSpoof).natAbs ∧ ¬ Nat.Prime 22021) ∧
    (3 ^ 4 + 3 ^ 3 + 3 ^ 2 + 3 + 1 = 11 ^ 2 ∧ Nat.Prime 2801 ∧
      7 ^ 4 + 7 ^ 3 + 7 ^ 2 + 7 + 1 = 2801) ∧
    (Nat.Prime 313 ∧ 313 ^ 2 + 313 + 1 = 3 * 181 ^ 2) := by
  refine ⟨⟨by decide, by decide, by norm_num⟩, ⟨by decide, by norm_num, by decide⟩,
    ⟨by norm_num, by decide⟩⟩

end Strategy.Proofs
