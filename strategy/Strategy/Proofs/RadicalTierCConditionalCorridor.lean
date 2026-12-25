module

public import Strategy.Proofs.GrandCouplingSmoothnessSelberg
public import Strategy.Proofs.OneRestrainedCompleteAttack
public import Strategy.Proofs.LockCOmegaThreeZeroPolyClosure
public import Strategy.Proofs.TopPrimeSubCubicUnconditionalAndABC
public import Strategy.Proofs.Voie5BakerOchemImpossibilities
public import Strategy.Proofs.Voie5OchemRaoWave2Hybrid
public import Strategy.Proofs.RadicalHalfWallUnconditionalRegimes
public import Strategy.Proofs.RadicalWallHalfJointRadical
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Front 5B × Cross-Front Minimal Surviving Tier C Corridor (`rad(n) < √n`)

Unifies the Phase 3A breakthroughs across Fronts 1, 2B, 4B, 5B, 6A/6C, and 7 into the minimal
surviving Exact Tier C (`(radical n) ^ 2 < n`) corridor in Lean `v4.37.0` (100% proved,
standard foundational axioms only, zero new global typeclass instances [`IMP-06`], strictly
anti-`IMP-12`):

1. **Block 1 — Unconditional Exact Tier C Atlas (`odd_perfect_tier_C_of_sq_dvd_h_unconditional`,
   `odd_perfect_tier_C_unconditional_atlas`)**:
   - Proves the brand-new 100% unconditional elimination of `q₀ ^ 2 ∣ P.s * P.v ^ 2` (`a ≥ 2`)
     for ALL `e₀ ≥ 1` and ALL `K' ≥ 1` by coupling the pure-`ℕ` `K' ≥ 2` obstruction with
     `OneRestrainedCompleteAttack.one_restrained_alpha_one_three_structure` (`3 ∤ P.s ∧ 3 ∤ P.v`)!
   - Assembles every unconditional Exact Tier C regime in one master atlas (`α ≥ 5`, non-dominant
     `M₁`, high-`ω` `51/19` and `3 ∤ n` `78/29`, composite `2 * e₀ + 1 ≥ 15`, `e₀ = 4`,
     `q₀ % 3 = 2 ∧ (3 ≤ e₀ ∨ (e₀ = 2 ∧ q₀ ∣ P.s * P.v ^ 2))`, `q₀ ^ 2 ∣ P.s * P.v ^ 2`,
     `q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2`, `q₀ ∈ {P.m.minFac, 3}`, and the Tier C Product Pinch).
2. **Block 2 — Theorem 5B-3(2) (`jrb_ochem_rao_tier_C_R_gt_p_superpoly_omega_explosion`, ZERO `abc`!)**:
   - Combines `RadicalWallHalfJointRadical` Block 5 (`c_L * R ^ (2 * (5/3)^L) < n`),
     `OchemRao2014RadicalEulerPrimeStmt` (`10 ^ 60 < P.p`), and the unconditional Tier C Product
     Pinch (`n < R ^ (2 * omega n)`) to establish BOTH the super-exponential lower bound
     `c_L * ((10 : ℝ) ^ 60) ^ (2 * (5 / 3 : ℝ) ^ L) < (n : ℝ)` AND growing `ω(n)` explosion
     off a single fixed `Poly` family (zero `abc`!).
3. **Block 3 — `1`-Restrained × Tier C Collapse (`one_restrained_tier_C_corridor_and_fermat_q0_three`)**:
   - Unifies `OneRestrainedCompleteAttack` with `GrandCouplingSmoothnessSelberg` (Fermat `q₀ = 3`)
     and `RadicalHalfWallUnconditionalRegimes`.
4. **Block 4 — Headline Master Theorem 5B-5 (`odd_perfect_minimal_tier_C_corridor_master`)**:
   - 12-invariant minimal surviving Tier C corridor merging ALL five `JRB` polynomial families
     into a single nonzero `Poly` family via integral-domain product unification.
5. **Block 5 — Pure-`ℕ` Anti-Spoof Filter (`descartesSpoof_tier_C_corridor_filter`)**.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Structural & Product-Polynomial Helpers -/

private theorem m_pos_tcc {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_tcc {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem alpha_one_hn_eq_tcc {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    n = P.p * P.m ^ 2 := by
  have h := P.hn_eq
  change n = P.p ^ P.α * P.m ^ 2 at h
  rwa [hα1, pow_one] at h

private theorem alpha_one_p_add_one_eq_tcc {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * (P.s * P.v ^ 2) := by
  have h := P.hsigma_p
  rw [hα1, sigma_one_prime_pow P.hp_prime] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at h
  linarith

private theorem alpha_one_half_p_add_one_eq_h_tcc {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    (P.p + 1) / 2 = P.s * P.v ^ 2 := by
  have h := alpha_one_p_add_one_eq_tcc P hα1
  omega

private theorem h_pos_tcc {n : ℕ} (P : OddPerfectParams n) : 0 < P.s * P.v ^ 2 :=
  Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)

private theorem factorization_m_prime_tcc {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    n.factorization q = 2 * P.m.factorization q := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  have hq_ne_p : q ≠ P.p := fun heq ↦ (omega_and_radical_eq_of_params n P).2.1 (heq ▸ hq)
  conv_lhs => rw [P.hn_eq]
  rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
    add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hq_ne_p, zero_add,
    Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem K_factorization_eq_pred_tcc {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) :
    (P.m / radical P.m).factorization q = P.m.factorization q - 1 := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  have hrad_f : (radical P.m).factorization q = 1 := by
    unfold radical
    rw [Nat.factorization_prod_apply fun s hs ↦ (Nat.prime_of_mem_primeFactors hs).ne_zero]
    have hs : ∑ s ∈ P.m.primeFactors, s.factorization q =
        ∑ s ∈ P.m.primeFactors, if q = s then 1 else 0 :=
      Finset.sum_congr rfl fun s hs ↦ by
        rw [(Nat.prime_of_mem_primeFactors hs).factorization, Finsupp.single_apply]
    rw [hs, Finset.sum_ite_eq]
    simp only [hq, ↓reduceIte]
  have hmul : (K * radical P.m).factorization q =
      K.factorization q + (radical P.m).factorization q := by
    rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
  rw [hKm, hrad_f] at hmul
  omega

private theorem nonGeneratorExcess_eq_one_imp_isOneRestrained_tcc
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hK'1 : nonGeneratorExcess P q₀ = 1) :
    (∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1) ∧ IsOneRestrained n := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hK_eq : P.m / radical P.m = q₀ ^ (P.m.factorization q₀ - 1) := by
    have h := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
    rw [hK'1, mul_one] at h
    exact h
  have hall_one : ∀ r ∈ P.m.primeFactors, r ≠ q₀ → P.m.factorization r = 1 := by
    intro r hr hr_ne
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ge1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    have hKf := K_factorization_eq_pred_tcc P hr
    rw [hK_eq, hq₀_pr.factorization_pow, Finsupp.single_eq_of_ne hr_ne] at hKf
    omega
  have h1rest : IsOneRestrained n := by
    unfold IsOneRestrained
    have hsub :
        n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) ⊆ {q₀} := by
      intro r hr
      obtain ⟨hr_n, _, hr4⟩ := Finset.mem_filter.mp hr
      rw [(omega_and_radical_eq_of_params n P).1] at hr_n
      rcases Finset.mem_insert.mp hr_n with rfl | hr_m
      · have hfp : n.factorization P.p = 1 := by
          rw [congrArg (fun x ↦ x.factorization P.p) (alpha_one_hn_eq_tcc P hα1),
            Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
            add_apply, P.hp_prime.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
            mul_zero, add_zero]
        omega
      · rw [Finset.mem_singleton]
        by_contra hr_ne
        have hfr1 := hall_one r hr_m hr_ne
        have hfn := factorization_m_prime_tcc P hr_m
        omega
    exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
  exact ⟨hall_one, h1rest⟩

private theorem tier_C_of_sq_dvd_h_and_K'_ge_two_tcc
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2) (hK'2 : 2 ≤ nonGeneratorExcess P q₀) :
    (radical n) ^ 2 < n := by
  by_contra hnot
  have hm_pos : 0 < P.m := m_pos_tcc P
  have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_dvd_n : q₀ ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq₀) (by decide)) _
  have hq₀_odd : Odd q₀ := odd_of_dvd_odd_tcc hodd hq₀_dvd_n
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
  have hp1 : P.p + 1 = 2 * (P.s * P.v ^ 2) := alpha_one_p_add_one_eq_tcc P hα1
  have hgeom : 1 + (q₀ - 1) * (P.p * g) = q₀ ^ (2 * e₀ + 1) := by
    rw [hpg]; exact one_add_pred_mul_sigma_one_prime_pow hq₀_pr (2 * e₀)
  have hqg_ge2 : 2 ≤ (q₀ - 1) * g := Nat.mul_le_mul (by omega : 2 ≤ q₀ - 1) hg_pos
  have hsum_eq : q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1) = 2 * (q₀ - 1) * g * (P.s * P.v ^ 2) := by
    have hsub : 1 + ((q₀ - 1) * g - 1) = (q₀ - 1) * g := by omega
    calc
      q₀ ^ (2 * e₀ + 1) + ((q₀ - 1) * g - 1)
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
    calc
      4 * (q₀ - 1) * g = (q₀ - 1) * g * 4 := by ring
      _ ≤ (q₀ - 1) * g * K' ^ 2 := Nat.mul_le_mul_left _ h4K
  have hlt : 4 * (q₀ - 1) * g < q₀ ^ 3 := lt_of_le_of_lt h4_le hcube
  zify [show 1 ≤ q₀ by omega] at hg_ge hlt
  have hq3_z : (3 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀_ge3
  have hg_z : (q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1 ≤ (g : ℤ) := by linarith
  have h1 : 4 * ((q₀ : ℤ) - 1) * ((q₀ : ℤ) ^ 2 - (q₀ : ℤ) - 1) ≤ 4 * ((q₀ : ℤ) - 1) * (g : ℤ) :=
    mul_le_mul_of_nonneg_left hg_z (by linarith)
  nlinarith

private noncomputable def combinePoly2 (R₁ R₂ : ℕ)
    (Poly₁ Poly₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) :
    ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ :=
  fun r ↦ (if r ≤ R₁ then Poly₁ r else 1) * (if r ≤ R₂ then Poly₂ r else 1)

private theorem combinePoly2_ne_zero {R₁ R₂ : ℕ}
    {Poly₁ Poly₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ}
    (h₁ : ∀ r, 1 ≤ r → r ≤ R₁ → Poly₁ r ≠ 0)
    (h₂ : ∀ r, 1 ≤ r → r ≤ R₂ → Poly₂ r ≠ 0) :
    ∀ r, 1 ≤ r → r ≤ max R₁ R₂ → combinePoly2 R₁ R₂ Poly₁ Poly₂ r ≠ 0 := by
  intro r hr1 _
  dsimp only [combinePoly2]
  refine mul_ne_zero ?_ ?_
  · split_ifs with h
    · exact h₁ r hr1 h
    · exact one_ne_zero
  · split_ifs with h
    · exact h₂ r hr1 h
    · exact one_ne_zero

private theorem poly_vanish_combine2_left {n R₁ R₂ : ℕ} {P : OddPerfectParams n}
    {Poly₁ Poly₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ}
    (h : ∃ (r : ℕ), 1 ≤ r ∧ r ≤ R₁ ∧
      ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly₁ r) = 0) :
    ∃ (r : ℕ), 1 ≤ r ∧ r ≤ max R₁ R₂ ∧
      ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (combinePoly2 R₁ R₂ Poly₁ Poly₂ r) = 0 := by
  rcases h with ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
  refine ⟨r, hr1, le_trans hr2 (le_max_left R₁ R₂), q, hq_inj, hq_mem, hq_ex, ?_⟩
  dsimp only [combinePoly2]
  simp only [hr2, ↓reduceIte, map_mul, hzero, zero_mul]

private theorem poly_vanish_combine2_right {n R₁ R₂ : ℕ} {P : OddPerfectParams n}
    {Poly₁ Poly₂ : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ}
    (h : ∃ (r : ℕ), 1 ≤ r ∧ r ≤ R₂ ∧
      ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (Poly₂ r) = 0) :
    ∃ (r : ℕ), 1 ≤ r ∧ r ≤ max R₁ R₂ ∧
      ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
        (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
        MvPolynomial.aeval
          (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
            (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
          (combinePoly2 R₁ R₂ Poly₁ Poly₂ r) = 0 := by
  rcases h with ⟨r, hr1, hr2, q, hq_inj, hq_mem, hq_ex, hzero⟩
  refine ⟨r, hr1, le_trans hr2 (le_max_right R₁ R₂), q, hq_inj, hq_mem, hq_ex, ?_⟩
  dsimp only [combinePoly2]
  simp only [hr2, ↓reduceIte, map_mul, hzero, mul_zero]

/-! ### Block 1 — Unconditional Exact Tier C Elimination of `a ≥ 2` & Complete Unconditional Atlas -/

/-- **NEW 100% Unconditional Exact Tier C Elimination of `q₀ ^ 2 ∣ P.s * P.v ^ 2` (`a ≥ 2`, ALL `e₀ ≥ 1`)**:
Coupling the pure-`ℕ` `K' ≥ 2` obstruction with `OneRestrainedCompleteAttack.one_restrained_alpha_one_three_structure`:
- if `2 ≤ K'`, then `(radical n) ^ 2 < n` directly;
- if `K' = 1`, then `n` is `1`-restrained (`IsOneRestrained n`), forcing `2 ≤ P.m.factorization 3`
  (hence `q₀ = 3`) AND `¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v)`, contradicting `q₀ ^ 2 ∣ P.s * P.v ^ 2`!
Therefore EVERY OPN with `P.α = 1` and `2 ≤ v_{q₀}(h)` satisfies `(radical n) ^ 2 < n`
unconditionally (zero `K' ≥ 3` condition, zero conjectures!). -/
theorem odd_perfect_tier_C_of_sq_dvd_h_unconditional
    {n q₀ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2) :
    (radical n) ^ 2 < n := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  have hKm : (P.m / radical P.m) * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_eq := (odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd).2.1
  have hK'_pos : 0 < nonGeneratorExcess P q₀ := by
    rcases Nat.eq_zero_or_pos (nonGeneratorExcess P q₀) with h0 | hpos
    · rw [h0, mul_zero] at hK_eq; rw [hK_eq, zero_mul] at hKm; omega
    · exact hpos
  by_cases hK'2 : 2 ≤ nonGeneratorExcess P q₀
  · exact tier_C_of_sq_dvd_h_and_K'_ge_two_tcc hodd hperf P hα1 hq₀ hp_dvd ha2 hK'2
  · exfalso
    have hK'1 : nonGeneratorExcess P q₀ = 1 := by omega
    obtain ⟨hall_one, h1rest⟩ :=
      nonGeneratorExcess_eq_one_imp_isOneRestrained_tcc hodd hperf P hα1 hq₀ hp_dvd hK'1
    obtain ⟨he₃, _, h3ns, h3nv, _, _, _, _⟩ :=
      one_restrained_alpha_one_three_structure n P hodd hperf h1rest hα1
    have h3_dvd_m : 3 ∣ P.m :=
      (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)
    have h3_mem : 3 ∈ P.m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨Nat.prime_three, h3_dvd_m⟩
    have hq₀_eq3 : q₀ = 3 := by
      by_contra hne
      have h1 := hall_one 3 h3_mem (Ne.symm hne)
      omega
    rw [hq₀_eq3] at ha2
    have h3_dvd_h : 3 ∣ P.s * P.v ^ 2 := dvd_trans (dvd_pow_self 3 (by decide)) ha2
    rcases Nat.prime_three.dvd_mul.mp h3_dvd_h with h3s | h3v2
    · exact h3ns h3s
    · exact h3nv (Nat.prime_three.dvd_of_dvd_pow h3v2)

/-- **Complete Unconditional Exact Tier C Atlas (`(radical n) ^ 2 < n`, ZERO Conjectures!)**:
Unifies ALL unconditional Exact Tier C regimes for any odd perfect number `n` with canonical
`P : OddPerfectParams n`:
1. `5 ≤ P.α → (radical n) ^ 2 < n`;
2. Non-dominant squarefree part `P.p ^ 3 * M₁ ^ 2 < n → (radical n) ^ 2 < n`;
3. High-`ω` general (`51/19`): `77 < 13 * omega n → P.p ^ 19 < n.minFac ^ (13 * omega n - 77) → (radical n) ^ 2 < n`;
4. High-`ω` with `3 ∤ n` (`78/29`): `¬ (3 ∣ n) → P.p ^ 29 < n.minFac ^ (20 * omega n - 40) → (radical n) ^ 2 < n`;
5. For `P.α = 1` and any Euler generator `q₀ ∈ P.m.primeFactors` (`P.p ∣ σ(q₀^(2 e₀))`):
   - composite `2 * e₀ + 1 ≥ 15 → (radical n) ^ 2 < n`;
   - `e₀ = 4` (`(radical n) ^ 2 < 2 * n`, and strict Tier C if `∃ r ≠ q₀, 2 ≤ e_r` or `15 ≤ omega n`);
   - W8 `q₀ % 3 = 2` smash: `(3 ≤ e₀ ∨ (e₀ = 2 ∧ 1 ≤ (P.s * P.v ^ 2).factorization q₀)) → (radical n) ^ 2 < n`;
   - NEW universal `a ≥ 2` elimination: `q₀ ^ 2 ∣ P.s * P.v ^ 2 → (radical n) ^ 2 < n` (and in particular `2 ≤ (P.s * P.v ^ 2).factorization q₀ → (radical n) ^ 2 < n`);
   - non-generator cofactor obstruction: `q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n`
     and `(q₀ = P.m.minFac ∨ q₀ = 3) → (∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n`;
6. Complete Product Pinch on any Tier C failure (`n ≤ (radical n) ^ 2`). -/
theorem odd_perfect_tier_C_unconditional_atlas
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (5 ≤ P.α → (radical n) ^ 2 < n) ∧
    (P.p ^ 3 * (∏ q ∈ P.m.primeFactors.filter (fun q ↦ P.m.factorization q = 1), q) ^ 2 < n →
      (radical n) ^ 2 < n) ∧
    (77 < 13 * omega n → P.p ^ 19 < n.minFac ^ (13 * omega n - 77) → (radical n) ^ 2 < n) ∧
    (¬ (3 ∣ n) → P.p ^ 29 < n.minFac ^ (20 * omega n - 40) → (radical n) ^ 2 < n) ∧
    (P.α = 1 → ∀ q₀ ∈ P.m.primeFactors, P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) →
      let e₀ := P.m.factorization q₀
      let K' := nonGeneratorExcess P q₀
      let g := eulerGeneratorCofactor P q₀
      (¬ (2 * e₀ + 1).Prime → 15 ≤ 2 * e₀ + 1 → (radical n) ^ 2 < n) ∧
      (e₀ = 4 → (radical n) ^ 2 < 2 * n ∧
        ((∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n) ∧
        (15 ≤ omega n → (radical n) ^ 2 < n)) ∧
      (q₀ % 3 = 2 →
        (3 ≤ e₀ ∨ (e₀ = 2 ∧ 1 ≤ (P.s * P.v ^ 2).factorization q₀)) → (radical n) ^ 2 < n) ∧
      (2 ≤ (P.s * P.v ^ 2).factorization q₀ → (radical n) ^ 2 < n) ∧
      (q₀ ^ 2 ∣ P.s * P.v ^ 2 → 3 ≤ K' → (radical n) ^ 2 < n) ∧
      (q₀ ^ 3 ≤ (q₀ - 1) * g * K' ^ 2 → (radical n) ^ 2 < n) ∧
      ((q₀ = P.m.minFac ∨ q₀ = 3) →
        (∃ r ∈ P.m.primeFactors, r ≠ q₀ ∧ 2 ≤ P.m.factorization r) → (radical n) ^ 2 < n)) ∧
    (n ≤ (radical n) ^ 2 →
      P.α = 1 ∧
      n ≤ P.p ^ 2 * (nthLargestPrimeFactor P.m 1) ^ (2 * omega P.m) ∧
      n.minFac ^ (13 * omega P.m) ≤ P.p ^ 19 * n.minFac ^ 64 ∧
      (13 : ℝ) * (omega P.m : ℝ) ≤ 19 * (Real.log (P.p : ℝ) / Real.log (n.minFac : ℝ)) + 64 ∧
      Real.log (n : ℝ) ≤ 2 * Real.log (P.p : ℝ) +
        ((38 : ℝ) / 13 * (Real.log (P.p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
          Real.log (nthLargestPrimeFactor P.m 1 : ℝ) ∧
      (P.p = nthLargestPrimeFactor n 1 →
        Real.sqrt ((13 : ℝ) / 38 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤
          Real.log (P.p : ℝ) + 3 * Real.log (n.minFac : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hα5
    by_contra hnot
    have h1 := (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop
      P.hα4 P.hn_eq (Nat.le_of_not_lt hnot)).1
    omega
  · exact odd_perfect_radical_sq_lt_self_of_non_dominant_sqfree_part n hodd hperf P.p P.α P.m
      P.hp_prime P.hcop P.hα4 P.hn_eq
  · exact odd_perfect_radical_sq_lt_self_of_high_omega n hodd hperf P.p P.α P.m
      P.hp_prime P.hcop P.hα4 P.hn_eq
  · intro hnot3
    exact odd_perfect_not_three_dvd_radical_sq_lt_self_of_high_omega n hodd hperf hnot3 P.p P.α P.m
      P.hp_prime P.hcop P.hα4 P.hn_eq
  · intro hα1 q₀ hq₀ hp_dvd
    have hn1 : n = P.p * P.m ^ 2 := alpha_one_hn_eq_tcc P hα1
    have hh_eq : (P.p + 1) / 2 = P.s * P.v ^ 2 := alpha_one_half_p_add_one_eq_h_tcc P hα1
    have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
    have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 hq₀ hp_dvd
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp n hodd hperf P.p P.m q₀
        P.hp_prime P.hcop hn1 hq₀ hp_dvd
    · intro he4
      have hp_dvd8 : P.p ∣ σ 1 (q₀ ^ 8) := by
        simpa only [he4] using hp_dvd
      have h4 := odd_perfect_radical_sq_of_euler_gen_exp_four n hodd hperf P.p P.m q₀
        P.hp_prime P.hcop hn1 hq₀ he4 hp_dvd8
      exact ⟨h4.1, h4.2.1, h4.2.2.1⟩
    · intro hmod2 hcase
      have hmod := alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀ hp_dvd hmod2
      rcases hcase with he3 | ⟨he2, hf1⟩
      · exact hmod.2.1 he3
      · rw [← hh_eq] at hf1
        exact (hmod.2.2.1 he2).2.1 hf1
    · intro hf2
      have ha2 : q₀ ^ 2 ∣ P.s * P.v ^ 2 :=
        (hq₀_pr.pow_dvd_iff_le_factorization (h_pos_tcc P).ne').mpr hf2
      exact odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2
    · intro ha2 _
      exact odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀ hp_dvd ha2
    · exact hng.2.2.1
    · rintro (hmin | h3) hex
      · exact hng.2.2.2.2.1 hmin hex
      · exact hng.2.2.2.2.2 h3 (h3 ▸ hex)
  · exact odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop P.hα4 P.hn_eq

/-! ### Block 2 — Theorem 5B-3(2): Pure-`JRB` + Ochem–Rao Super-Exponential & `ω(n)` Explosion (`R > p`, ZERO `abc`!) -/

private theorem ne_radical_sq_of_params_tcc {n : ℕ} (P : OddPerfectParams n) :
    n ≠ (radical n) ^ 2 := by
  intro heq
  have hm_pos : 0 < P.m := m_pos_tcc P
  have hrad_m_pos : 0 < radical P.m := (radical_dvd_self hm_pos.ne').2
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hp_ndvd_radm : ¬ (P.p ∣ radical P.m) := fun h ↦
    (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (dvd_trans h (radical_dvd_self hm_pos.ne').1)
  have hL : n.factorization P.p = P.α := by
    rw [congrArg (fun x ↦ x.factorization P.p) P.hn_eq,
      Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
      mul_zero, add_zero]
  have hR : ((radical n) ^ 2).factorization P.p = 2 := by
    rw [hrad_n, Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_mul P.hp_prime.ne_zero hrad_m_pos.ne', add_apply,
      P.hp_prime.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_radm, add_zero, mul_one]
  have hfac := congrArg (fun x ↦ x.factorization P.p) heq
  rw [hL, hR] at hfac
  have := P.hα4
  omega

private theorem euler_prime_gt_ten_pow_60_of_ochem_rao_tcc
    (hORp : OchemRao2014RadicalEulerPrimeStmt) {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hfail : n ≤ (radical n) ^ 2) :
    10 ^ 60 < P.p := by
  have hlt : n < (radical n) ^ 2 := lt_of_le_of_ne hfail (ne_radical_sq_of_params_tcc P)
  obtain ⟨p, α, m, hp, hcop, _, hα4, hn_eq, hp60⟩ := hORp n hodd hperf hlt
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_pow (by decide), mul_zero] at hn_eq; have := hperf.2; omega
    · exact hm
  have hfp_odd : n.factorization p = α := by
    rw [congrArg (fun x ↦ x.factorization p) hn_eq,
      Nat.factorization_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop),
      mul_zero, add_zero]
  have hp_eq : p = P.p := by
    by_contra hne
    have hp_dvd_n : p ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    have hp_mem_n : p ∈ n.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hp, hp_dvd_n⟩
    rw [(omega_and_radical_eq_of_params n P).1] at hp_mem_n
    have hp_mem_m : p ∈ P.m.primeFactors := (Finset.mem_insert.mp hp_mem_n).resolve_left hne
    have hfp_even := factorization_m_prime_tcc P hp_mem_m
    omega
  rwa [← hp_eq]

private theorem nthLargestPrimeFactor_one_mem_of_pos_tcc {m : ℕ}
    (hpos : 0 < nthLargestPrimeFactor m 1) :
    nthLargestPrimeFactor m 1 ∈ m.primeFactors := by
  unfold nthLargestPrimeFactor at hpos ⊢
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self] at hpos ⊢
  cases hL : m.primeFactors.sort (· ≥ ·) with
  | nil =>
    rw [hL] at hpos
    simp only [List.getD_nil] at hpos
    omega
  | cons a rest =>
    simp only [List.getD_cons_zero]
    exact (Finset.mem_sort (s := m.primeFactors) (r := (· ≥ ·))).mp (hL ▸ List.mem_cons_self)

/-- **Theorem 5B-3(2) — Pure-`JRB` + Ochem–Rao Super-Exponential & `ω(n)` Explosion (`R := P₁(m) > P.p`, ZERO `abc`!)**:
Under `JointRadicalBoundStmt` + `OchemRao2014RadicalEulerPrimeStmt` (ZERO `abc`!), for every
depth `L ≥ 1`, there exist nonzero polynomials `Poly r` (`1 ≤ r ≤ 2 ^ (L + 2) - 2`), `cL > 0`,
and `N₀ : ℕ` such that every OPN failing Tier C (`n ≤ (radical n) ^ 2`) with
`P.p < nthLargestPrimeFactor P.m 1` satisfies (off `Poly r = 0`):
1. `P.α = 1` and `10 ^ 60 < P.p`;
2. super-exponential lower bound `cL * ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ)`
   (and `cL * (P₁(m) : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ)`);
3. unconditional product-pinch upper bound `(n : ℝ) < (P₁(m) : ℝ) ^ (2 * omega n)`;
4. growing `ω(n)` explosion: `N₀ ≤ n → ((5 : ℝ) / 3) ^ L - 1 / 2 < (omega n : ℝ)`;
5. `OchemRaoUpdatedLowerBoundStmt → 28 ≤ bigOmega (P.m / radical P.m)`. -/
theorem jrb_ochem_rao_tier_C_R_gt_p_superpoly_omega_explosion
    (hJ : JointRadicalBoundStmt) (hORp : OchemRao2014RadicalEulerPrimeStmt)
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (cL : ℝ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ 2 ^ (L + 2) - 2 → Poly r ≠ 0) ∧ 0 < cL ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → ∀ (P : OddPerfectParams n),
        n ≤ (radical n) ^ 2 → P.p < nthLargestPrimeFactor P.m 1 →
        (P.α = 1 ∧ 10 ^ 60 < P.p ∧
          cL * ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ) ∧
          cL * (nthLargestPrimeFactor P.m 1 : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ) ∧
          (n : ℝ) < (nthLargestPrimeFactor P.m 1 : ℝ) ^ (2 * omega n) ∧
          (N₀ ≤ n → ((5 : ℝ) / 3) ^ L - 1 / 2 < (omega n : ℝ)) ∧
          (OchemRaoUpdatedLowerBoundStmt → 28 ≤ bigOmega (P.m / radical P.m))) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (L + 2) - 2 ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  obtain ⟨Poly, cL, hPoly_ne, hcL_pos, hgap⟩ :=
    odd_perfect_superpoly_of_rad_ge_sqrt_and_P1_gt_p hJ L hL
  set B : ℝ := max 1 cL⁻¹
  have hB_ge1 : (1 : ℝ) ≤ B := le_max_left 1 cL⁻¹
  set W_ceil : ℕ := ⌈((5 : ℝ) / 3) ^ L⌉₊
  set N₀ : ℕ := ⌈B ^ (2 * W_ceil)⌉₊ + 1
  refine ⟨Poly, cL, N₀, hPoly_ne, hcL_pos, fun n hodd hperf P hfail hp_lt_R ↦ ?_⟩
  have hpinch := odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop
    P.hα4 P.hn_eq hfail
  have hα1 : P.α = 1 := hpinch.1
  have hn1 : n = P.p * P.m ^ 2 := alpha_one_hn_eq_tcc P hα1
  set R : ℕ := nthLargestPrimeFactor P.m 1
  have hR_pos_nat : 0 < R := lt_trans P.hp_prime.pos hp_lt_R
  have hR_mem : R ∈ P.m.primeFactors := nthLargestPrimeFactor_one_mem_of_pos_tcc hR_pos_nat
  rcases hgap n hodd hperf hfail P.p P.m R P.hp_prime P.hcop P.hp4 hn1 hR_mem hp_lt_R with
      hR_gap | hpoly
  · left
    have hp60 : 10 ^ 60 < P.p :=
      euler_prime_gt_ten_pow_60_of_ochem_rao_tcc hORp hodd hperf P hfail
    have hR60 : 10 ^ 60 < R := lt_trans hp60 hp_lt_R
    have hR60_r : ((10 : ℝ) ^ 60) < (R : ℝ) := by exact_mod_cast hR60
    have hR_gt1 : (1 : ℝ) < (R : ℝ) := by
      have : (1 : ℝ) < (10 : ℝ) ^ 60 := by norm_num
      linarith
    have hR_pos : (0 : ℝ) < (R : ℝ) := zero_lt_one.trans hR_gt1
    have hexp_pos : (0 : ℝ) < 2 * ((5 : ℝ) / 3) ^ L := by positivity
    have h10_gap : cL * ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ L) < (n : ℝ) := by
      have hpow_lt : ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ L) <
          (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) :=
        Real.rpow_lt_rpow (by positivity) hR60_r hexp_pos
      exact lt_trans (mul_lt_mul_of_pos_left hpow_lt hcL_pos) hR_gap
    have hn_lt_R2ω_nat : n < R ^ (2 * omega n) := by
      have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
      have hp2_lt : P.p ^ 2 < R ^ 2 := Nat.pow_lt_pow_left hp_lt_R (by decide)
      calc
        n ≤ P.p ^ 2 * R ^ (2 * omega P.m) := hpinch.2.1
        _ < R ^ 2 * R ^ (2 * omega P.m) :=
            Nat.mul_lt_mul_of_pos_right hp2_lt (pow_pos hR_pos_nat _)
        _ = R ^ (2 + 2 * omega P.m) := (pow_add R 2 (2 * omega P.m)).symm
        _ = R ^ (2 * omega n) := by rw [hω_eq]; congr 1; ring
    have hn_lt_R2ω : (n : ℝ) < (R : ℝ) ^ (2 * omega n) := by exact_mod_cast hn_lt_R2ω_nat
    have hω_expl : N₀ ≤ n → ((5 : ℝ) / 3) ^ L - 1 / 2 < (omega n : ℝ) := by
      intro hN₀_le
      by_contra hle
      push Not at hle
      by_cases hR_big : cL⁻¹ ≤ (R : ℝ)
      · have h1_le_cLR : (1 : ℝ) ≤ cL * (R : ℝ) := by
          have := mul_le_mul_of_nonneg_left hR_big hcL_pos.le
          rwa [mul_inv_cancel₀ hcL_pos.ne'] at this
        have hR_split :
            (R : ℝ) * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1) =
              (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) := by
          calc
            (R : ℝ) * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1)
                = (R : ℝ) ^ (1 : ℝ) * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1) := by rw [Real.rpow_one]
            _ = (R : ℝ) ^ ((1 : ℝ) + (2 * ((5 : ℝ) / 3) ^ L - 1)) := (Real.rpow_add hR_pos _ _).symm
            _ = (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) := by congr 1; ring
        have hpow_lt :
            (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1) < (R : ℝ) ^ (((2 * omega n : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast]
          calc
            (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1)
                = 1 * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1) := (one_mul _).symm
            _ ≤ (cL * (R : ℝ)) * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1) :=
                mul_le_mul_of_nonneg_right h1_le_cLR (Real.rpow_nonneg hR_pos.le _)
            _ = cL * ((R : ℝ) * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L - 1)) := by ring
            _ = cL * (R : ℝ) ^ (2 * ((5 : ℝ) / 3) ^ L) := by rw [hR_split]
            _ < (n : ℝ) := hR_gap
            _ < (R : ℝ) ^ (2 * omega n) := hn_lt_R2ω
        have hexp_lt := (Real.rpow_lt_rpow_left_iff hR_gt1).mp hpow_lt
        push_cast at hexp_lt
        linarith
      · push Not at hR_big
        have hR_le_B : (R : ℝ) ≤ B := hR_big.le.trans (le_max_right 1 cL⁻¹)
        have hω_le_ceil : omega n ≤ W_ceil := by
          have h1 : (omega n : ℝ) ≤ ((5 : ℝ) / 3) ^ L := by linarith
          have h2 : (omega n : ℝ) ≤ (W_ceil : ℝ) := h1.trans (Nat.le_ceil _)
          exact_mod_cast h2
        have hn_lt_B : (n : ℝ) < B ^ (2 * W_ceil) := by
          calc
            (n : ℝ) < (R : ℝ) ^ (2 * omega n) := hn_lt_R2ω
            _ ≤ B ^ (2 * omega n) := pow_le_pow_left₀ hR_pos.le hR_le_B _
            _ ≤ B ^ (2 * W_ceil) := pow_le_pow_right₀ hB_ge1 (by omega)
        have hB_lt_N₀ : B ^ (2 * W_ceil) < (N₀ : ℝ) := by
          have h1 : B ^ (2 * W_ceil) ≤ (⌈B ^ (2 * W_ceil)⌉₊ : ℝ) := Nat.le_ceil _
          dsimp only [N₀]; push_cast; linarith
        have hN₀_r : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hN₀_le
        linarith
    have hORu_28 : OchemRaoUpdatedLowerBoundStmt → 28 ≤ bigOmega (P.m / radical P.m) := fun hORu ↦
      ((odd_perfect_tier_C_ochem_rao_super_corridor hodd hperf P).2 hORp hORu).2
        (Nat.not_lt.mpr hfail) |>.2.2.2.1
    exact ⟨hα1, hp60, h10_gap, hR_gap, hn_lt_R2ω, hω_expl, hORu_28⟩
  · exact Or.inr hpoly

/-- **Corollary (`Theorem 5B-3(2)`, Arbitrary `W : ℕ` `ω(n)` Explosion, ZERO `abc`!)**:
For EVERY `W : ℕ`, choosing `L = 2 * W + 2` proves `W < omega n` (and the super-exponential lower
bound) for every sufficiently large OPN failing Tier C with `P.p < nthLargestPrimeFactor P.m 1`,
off a single fixed `Poly` family (ZERO `abc`, ZERO Nielsen!). -/
theorem jrb_ochem_rao_tier_C_R_gt_p_omega_gt_any_W
    (hJ : JointRadicalBoundStmt) (hORp : OchemRao2014RadicalEulerPrimeStmt) (W : ℕ) :
    ∃ (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (cL : ℝ) (N₀ : ℕ),
      (∀ r, 1 ≤ r → r ≤ 2 ^ (2 * W + 4) - 2 → Poly r ≠ 0) ∧ 0 < cL ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ ≤ n → ∀ (P : OddPerfectParams n),
        n ≤ (radical n) ^ 2 → P.p < nthLargestPrimeFactor P.m 1 →
        (W < omega n ∧
          cL * ((10 : ℝ) ^ 60) ^ (2 * ((5 : ℝ) / 3) ^ (2 * W + 2)) < (n : ℝ)) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ 2 ^ (2 * W + 4) - 2 ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p + 1 : ℕ) : ℚ))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  set L : ℕ := 2 * W + 2
  have hL : 1 ≤ L := by omega
  obtain ⟨Poly, cL, N₀, hPoly_ne, hcL_pos, hmain⟩ :=
    jrb_ochem_rao_tier_C_R_gt_p_superpoly_omega_explosion hJ hORp L hL
  have hL_eq : L + 2 = 2 * W + 4 := by omega
  refine ⟨Poly, cL, N₀, fun r hr1 hr2 ↦ hPoly_ne r hr1 (by rwa [hL_eq]), hcL_pos,
    fun n hodd hperf hN₀ P hfail hp_lt_R ↦ ?_⟩
  rcases hmain n hodd hperf P hfail hp_lt_R with ⟨_, _, h10_gap, _, _, hω_expl, _⟩ | hpoly
  · left
    have hbern : (W : ℝ) + 1 ≤ ((5 : ℝ) / 3) ^ L := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ (2 : ℝ) / 3 by norm_num) L
      have h53 : (1 : ℝ) + (2 : ℝ) / 3 = (5 : ℝ) / 3 := by norm_num
      rw [h53] at h1
      have hL_cast : (L : ℝ) = 2 * (W : ℝ) + 2 := by dsimp only [L]; push_cast; ring
      rw [hL_cast] at h1
      linarith
    have hω_gt_r : (W : ℝ) < (omega n : ℝ) := by
      have h1 := hω_expl hN₀
      linarith
    exact ⟨by exact_mod_cast hω_gt_r, h10_gap⟩
  · right
    simpa only [hL_eq] using hpoly

/-! ### Block 3 — `1`-Restrained × Tier C Collapse & Unconditional Fermat `q₀ = 3` Pinch -/

private theorem one_restrained_K_eq_three_pow_tcc
    {n : ℕ} (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) :
    P.m / radical P.m = 3 ^ (P.m.factorization 3 - 1) := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hp
    · rw [h0, zero_mul] at hKm; omega
    · exact hp
  obtain ⟨he₃, hp12, _, _, _, _, _, _, _, _, _⟩ :=
    one_restrained_three_structure_all_alpha n P hodd hperf h1
  set e₃ : ℕ := P.m.factorization 3
  have h3_dvd_m : 3 ∣ P.m :=
    (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)
  have h3_mem_m : 3 ∈ P.m.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨Nat.prime_three, h3_dvd_m⟩
  have h3_mem_n : 3 ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem h3_mem_m
  set S : Finset ℕ :=
    n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q)
  have h3_mem_S : 3 ∈ S := by
    refine Finset.mem_filter.mpr ⟨h3_mem_n, ?_, ?_⟩
    · rw [factorization_m_prime_tcc P h3_mem_m]; exact even_two_mul _
    · rw [factorization_m_prime_tcc P h3_mem_m]; omega
  have hother_one : ∀ q ∈ P.m.primeFactors, q ≠ 3 → P.m.factorization q = 1 := by
    intro q hq hq3
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_ge1 : 1 ≤ P.m.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
    by_contra hne1
    have hq_ge2 : 2 ≤ P.m.factorization q := by omega
    have hq_mem_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_of_mem hq
    have hq_mem_S : q ∈ S := by
      refine Finset.mem_filter.mpr ⟨hq_mem_n, ?_, ?_⟩
      · rw [factorization_m_prime_tcc P hq]; exact even_two_mul _
      · rw [factorization_m_prime_tcc P hq]; omega
    have hpair_sub : ({3, q} : Finset ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact h3_mem_S
      · exact hq_mem_S
    have hcard2 : 2 ≤ S.card := by
      have h := Finset.card_le_card hpair_sub
      rwa [Finset.card_pair (Ne.symm hq3)] at h
    unfold IsOneRestrained at h1
    dsimp only [S] at hcard2
    omega
  refine Nat.eq_of_factorization_eq hK_pos.ne' (pow_ne_zero _ (by decide)) fun r ↦ ?_
  rw [Nat.prime_three.factorization_pow]
  by_cases hr3 : r = 3
  · subst hr3
    rw [Finsupp.single_eq_same]
    exact K_factorization_eq_pred_tcc P h3_mem_m
  · rw [Finsupp.single_eq_of_ne hr3]
    by_cases hrm : r ∈ P.m.primeFactors
    · rw [K_factorization_eq_pred_tcc P hrm, hother_one r hrm hr3]
      rfl
    · by_cases hrp : r.Prime
      · have hr_ndvd_m : ¬ (r ∣ P.m) := fun hd ↦
          hrm ((Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hrp, hd⟩)
        have hr_ndvd_K : ¬ (r ∣ K) := fun hd ↦
          hr_ndvd_m (dvd_trans hd ⟨radical P.m, hKm.symm⟩)
        exact Nat.factorization_eq_zero_of_not_dvd hr_ndvd_K
      · exact Nat.factorization_eq_zero_of_not_prime K hrp

private theorem K_sq_lt_p_of_tier_C_fail_tcc
    {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hfail : n ≤ (radical n) ^ 2) :
    (P.m / radical P.m) ^ 2 < P.p := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  set K : ℕ := P.m / radical P.m
  have hKm : K * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hrad_n : radical n = P.p * radical P.m := (omega_and_radical_eq_of_params n P).2.2.2
  have hn1 : n = P.p * P.m ^ 2 := alpha_one_hn_eq_tcc P hα1
  have hK2_id : K ^ 2 * (radical n) ^ 2 = P.p * n := by
    calc
      K ^ 2 * (radical n) ^ 2 = P.p ^ 2 * (K * radical P.m) ^ 2 := by rw [hrad_n]; ring
      _ = P.p ^ 2 * P.m ^ 2 := by rw [hKm]
      _ = P.p * (P.p * P.m ^ 2) := by ring
      _ = P.p * n := by rw [← hn1]
  have hle : K ^ 2 ≤ P.p := by
    have hmul : K ^ 2 * n ≤ P.p * n := by
      calc
        K ^ 2 * n ≤ K ^ 2 * (radical n) ^ 2 := Nat.mul_le_mul_left _ hfail
        _ = P.p * n := hK2_id
    exact Nat.le_of_mul_le_mul_right hmul hperf.2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rcases P.hp_prime.eq_one_or_self_of_dvd K ⟨K, by rw [← sq, heq]⟩ with hK1 | hKp
  · rw [hK1, one_pow] at heq; exact P.hp_prime.ne_one heq.symm
  · rw [hKp] at heq; have := P.hp_prime.two_le; nlinarith

/-- **Cross-Front Coupling: `1`-Restrained × Tier C Collapse & Unconditional Fermat `q₀ = 3` Pinch**:
Combines `OneRestrainedCompleteAttack`, `GrandCouplingSmoothnessSelberg` (unconditional Fermat
`q₀ = 3` sub-polynomial bound), and `RadicalHalfWallUnconditionalRegimes`:
1. In ANY `1`-restrained OPN failing Tier C (`n ≤ (radical n) ^ 2`):
   `P.α = 1`, `2 ≤ e₃`, `P.p % 12 = 1`, `3 ∣ P.u`, `3 ^ e₃ ∣ P.u`, `3 ∤ P.s`, `3 ∤ P.v`,
   `3 ∤ (P.p + 1)`, `P.m / radical P.m = 3 ^ (e₃ - 1)`, `3 ^ (2 * (e₃ - 1)) = K ^ 2 < P.p`,
   `2 * e₃ + 2 ≤ omega n`, factorial lower bound `3 ^ (2 * e₃) * (6 ^ (2 * e₃) * (2 * e₃)!) ^ 2 ≤ n`,
   and under Ochem–Zelinsky (`23 * 10 ^ 9 ≤ n.factorization 3`), `(10 : ℝ) ^ (503 * 10 ^ 9) < n`,
   `23 * 10 ^ 9 + 1 ≤ omega n`, and `P.p ∣ σ(3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < n`!
2. **UNIFORM 100% UNCONDITIONAL Fermat `q₀ = 3` double-sided pinch**: for every `δ > 0`, there
   exists `C > 0` (independent of `n, P, e₃`) such that every `1`-restrained OPN failing Tier C
   with `P.p ∣ σ 1 (3 ^ (2 * e₃))` satisfies
   `((3 : ℝ) ^ (2 * (e₃ - 1))) < (P.p : ℝ) ∧ (P.p : ℝ) ≤ C * (n : ℝ) ^ δ`!
3. Under `JointRadicalBoundStmt` alone, full smoothness `(nthLargestPrimeFactor n 1 : ℝ) ≤ A * n ^ δ`
   holds on ALL `1`-restrained OPNs failing Tier C (off fixed `Poly r = 0`). -/
theorem one_restrained_tier_C_corridor_and_fermat_q0_three :
    (∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
      n ≤ (radical n) ^ 2 →
      let e₃ := P.m.factorization 3
      P.α = 1 ∧ 2 ≤ e₃ ∧ P.p % 12 = 1 ∧
      3 ∣ P.u ∧ 3 ^ e₃ ∣ P.u ∧ ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ P.p + 1) ∧
      P.m / radical P.m = 3 ^ (e₃ - 1) ∧
      (P.m / radical P.m) ^ 2 < P.p ∧
      3 ^ (2 * (e₃ - 1)) < P.p ∧
      2 * e₃ + 2 ≤ omega n ∧
      3 ^ (2 * e₃) * (6 ^ (2 * e₃) * Nat.factorial (2 * e₃)) ^ 2 ≤ n ∧
      (23 * 10 ^ 9 ≤ n.factorization 3 →
        (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) ∧
        23 * 10 ^ 9 + 1 ≤ omega n ∧
        (P.p ∣ σ 1 (3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < (n : ℝ)))) ∧
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        n ≤ (radical n) ^ 2 → P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)) →
        (3 : ℝ) ^ (2 * (P.m.factorization 3 - 1)) < (P.p : ℝ) ∧
        (P.p : ℝ) ≤ C * (n : ℝ) ^ δ) ∧
    (JointRadicalBoundStmt → ∀ δ : ℝ, 0 < δ →
      ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ) (A : ℝ),
        (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧ 0 < A ∧
        ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
          n ≤ (radical n) ^ 2 →
          (nthLargestPrimeFactor n 1 : ℝ) ≤ A * (n : ℝ) ^ δ ∨
          ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
            ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
              (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
              MvPolynomial.aeval
                (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                  (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
                (Poly r) = 0) := by
  have hpart1 :
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → IsOneRestrained n →
        n ≤ (radical n) ^ 2 →
        let e₃ := P.m.factorization 3
        P.α = 1 ∧ 2 ≤ e₃ ∧ P.p % 12 = 1 ∧
        3 ∣ P.u ∧ 3 ^ e₃ ∣ P.u ∧ ¬ (3 ∣ P.s) ∧ ¬ (3 ∣ P.v) ∧ ¬ (3 ∣ P.p + 1) ∧
        P.m / radical P.m = 3 ^ (e₃ - 1) ∧
        (P.m / radical P.m) ^ 2 < P.p ∧
        3 ^ (2 * (e₃ - 1)) < P.p ∧
        2 * e₃ + 2 ≤ omega n ∧
        3 ^ (2 * e₃) * (6 ^ (2 * e₃) * Nat.factorial (2 * e₃)) ^ 2 ≤ n ∧
        (23 * 10 ^ 9 ≤ n.factorization 3 →
          (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) ∧
          23 * 10 ^ 9 + 1 ≤ omega n ∧
          (P.p ∣ σ 1 (3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < (n : ℝ))) := by
    intro n P hodd hperf h1 hfail e₃
    have hα1 : P.α = 1 :=
      (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop P.hα4
        P.hn_eq hfail).1
    obtain ⟨he₃, hp12, h3ns, h3nv, h3e_u, h3np1, _, hω2⟩ :=
      one_restrained_alpha_one_three_structure n P hodd hperf h1 hα1
    have h3_u : 3 ∣ P.u := dvd_trans (dvd_pow_self 3 (by omega)) h3e_u
    have hK_eq : P.m / radical P.m = 3 ^ (e₃ - 1) :=
      one_restrained_K_eq_three_pow_tcc P hodd hperf h1
    have hK2_lt : (P.m / radical P.m) ^ 2 < P.p :=
      K_sq_lt_p_of_tier_C_fail_tcc hperf P hα1 hfail
    have h3pow_lt : 3 ^ (2 * (e₃ - 1)) < P.p := by
      have hsq : 3 ^ (2 * (e₃ - 1)) = (3 ^ (e₃ - 1)) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [hsq, ← hK_eq]
      exact hK2_lt
    obtain ⟨hfac_core, _, hoz_all⟩ :=
      one_restrained_factorial_lower_and_ochem_zelinsky n P hodd hperf h1
    have hv3_2 : (P.α + 1).factorization 3 = 0 := by
      rw [hα1]; exact Nat.factorization_eq_zero_of_not_dvd (by decide)
    have hfac_eq : 3 ^ (2 * e₃) * (6 ^ (2 * e₃) * Nat.factorial (2 * e₃)) ^ 2 ≤ n := by
      rwa [hv3_2, Nat.sub_zero] at hfac_core
    have hoz : 23 * 10 ^ 9 ≤ n.factorization 3 →
        (10 : ℝ) ^ (503 * 10 ^ 9 : ℕ) < (n : ℝ) ∧
        23 * 10 ^ 9 + 1 ≤ omega n ∧
        (P.p ∣ σ 1 (3 ^ (2 * e₃)) → (P.p : ℝ) ^ 45 < (n : ℝ)) := by
      intro h23
      obtain ⟨hn10, hω23, hp45⟩ := hoz_all h23
      exact ⟨hn10, hω23 (by omega), hp45 hα1⟩
    exact ⟨hα1, he₃, hp12, h3_u, h3e_u, h3ns, h3nv, h3np1, hK_eq, hK2_lt, h3pow_lt, hω2, hfac_eq, hoz⟩
  refine ⟨hpart1, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨C, hC_pos, hferm⟩ := opn_fermat_q0_euler_prime_subpoly_unconditional δ hδ
    refine ⟨C, hC_pos, fun n P hodd hperf h1 hfail hp_dvd3 ↦ ?_⟩
    obtain ⟨hα1, he₃, _, _, _, _, _, _, _, _, h3pow_lt, _, _, _⟩ := hpart1 n P hodd hperf h1 hfail
    have hm_pos : 0 < P.m := m_pos_tcc P
    have h3_mem : 3 ∈ P.m.primeFactors :=
      (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
        ⟨Nat.prime_three, (Nat.prime_three.dvd_iff_one_le_factorization hm_pos.ne').mpr (by omega)⟩
    have h3_r : (3 : ℝ) ^ (2 * (P.m.factorization 3 - 1)) < (P.p : ℝ) := by
      exact_mod_cast h3pow_lt
    have hp_le : (P.p : ℝ) ≤ C * (n : ℝ) ^ δ :=
      hferm n hodd hperf P hα1 3 h3_mem hp_dvd3 1 (by decide)
    exact ⟨h3_r, hp_le⟩
  · intro hJ δ hδ
    obtain ⟨Rmax, Poly, A, hPoly_ne, hA_pos, h1_jrb⟩ :=
      one_restrained_alpha_one_P1_subpoly_of_jrb hJ δ hδ
    refine ⟨Rmax, Poly, A, hPoly_ne, hA_pos, fun n P hodd hperf h1 hfail ↦ ?_⟩
    have hα1 : P.α = 1 :=
      (odd_perfect_tier_C_product_pinch n P.p P.α P.m hodd hperf P.hp_prime P.hcop P.hα4
        P.hn_eq hfail).1
    exact h1_jrb n hodd hperf h1 P hα1

/-! ### Block 4 — Headline Master Theorem 5B-5: 12-Invariant Minimal Surviving Tier C Corridor -/

private theorem effectiveABC_of_abc_tcc (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then Classical.choose (hABC ε h) else 1, fun ε hε ↦ ?_⟩
  simp only [hε, ↓reduceDIte]
  exact Classical.choose_spec (hABC ε hε)

private theorem le_nthLargestPrimeFactor_one_tcc {n r : ℕ} (hr : r ∈ n.primeFactors) :
    r ≤ nthLargestPrimeFactor n 1 := by
  have hne : n.primeFactors.Nonempty := ⟨r, hr⟩
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil =>
    have hlen := Finset.length_sort (s := n.primeFactors) (r := (· ≥ ·))
    rw [hL, List.length_nil] at hlen
    exact absurd hlen.symm hne.card_pos.ne'
  | cons a rest =>
    simp only [List.getD_cons_zero]
    have hmem : r ∈ a :: rest := by
      rw [← hL]
      exact (Finset.mem_sort (s := n.primeFactors) (r := (· ≥ ·))).mpr hr
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · have hpair : (a :: rest).Pairwise (· ≥ ·) := by
        rw [← hL]
        exact Finset.pairwise_sort n.primeFactors (· ≥ ·)
      exact (List.pairwise_cons.mp hpair).1 r hrest

private theorem q0_eq_three_tier_C_fail_imp_one_restrained_tcc
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (h3_mem : 3 ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (3 ^ (2 * P.m.factorization 3)))
    (hfail : n ≤ (radical n) ^ 2) :
    IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1 := by
  have hm_pos : 0 < P.m := m_pos_tcc P
  have hng := odd_perfect_tier_C_of_nonGeneratorExcess_cofactor hodd hperf P hα1 h3_mem hp_dvd
  have hall_one : ∀ r ∈ P.m.primeFactors, r ≠ 3 → P.m.factorization r = 1 := by
    intro r hr hr3
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_ge1 : 1 ≤ P.m.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne1
    have hlt := hng.2.2.2.2.2 rfl ⟨r, hr, hr3, by omega⟩
    omega
  have h1rest : IsOneRestrained n := by
    unfold IsOneRestrained
    have hsub :
        n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) ⊆ {3} := by
      intro r hr
      obtain ⟨hr_n, _, hr4⟩ := Finset.mem_filter.mp hr
      rw [(omega_and_radical_eq_of_params n P).1] at hr_n
      rcases Finset.mem_insert.mp hr_n with rfl | hr_m
      · have hfp : n.factorization P.p = 1 := by
          rw [congrArg (fun x ↦ x.factorization P.p) (alpha_one_hn_eq_tcc P hα1),
            Nat.factorization_mul P.hp_prime.ne_zero (pow_ne_zero 2 hm_pos.ne'),
            add_apply, P.hp_prime.factorization_self, Nat.factorization_pow, smul_apply, smul_eq_mul,
            Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop),
            mul_zero, add_zero]
        omega
      · rw [Finset.mem_singleton]
        by_contra hr3
        have hfr1 := hall_one r hr_m hr3
        have hfn := factorization_m_prime_tcc P hr_m
        omega
    exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])
  have hK_eq1 : P.m / radical P.m = 3 ^ (P.m.factorization 3 - 1) :=
    one_restrained_K_eq_three_pow_tcc P hodd hperf h1rest
  have hK_eq2 : P.m / radical P.m = 3 ^ (P.m.factorization 3 - 1) * nonGeneratorExcess P 3 :=
    hng.2.1
  have hK'_eq1 : nonGeneratorExcess P 3 = 1 := by
    have hmul : 3 ^ (P.m.factorization 3 - 1) * nonGeneratorExcess P 3 =
        3 ^ (P.m.factorization 3 - 1) * 1 := by
      rw [mul_one, ← hK_eq2, hK_eq1]
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 3) _) hmul
  exact ⟨h1rest, hK'_eq1⟩

/-- **HEADLINE MASTER — Theorem 5B-5: 12-Invariant Minimal Surviving Exact Tier C Corridor**:
Under `ABCConjectureStmt`, `JointRadicalBoundStmt`, `OchemRaoUpdatedLowerBoundStmt`,
`OchemRao2014RadicalEulerPrimeStmt`, and `SuperNortonHighExpCountStmt`, for EVERY fixed
`W ≥ 5`, `δ > 0`, `M > 0`, `e₀_a0 ≥ 5`, and `η > 0`, there exist ONE unified nonzero fixed
polynomial family `Poly r` (`1 ≤ r ≤ Rmax`, merging ALL five `JRB` calls via integral-domain
product unification!) and uniform thresholds `N₀, P₀ : ℕ`, `A₁, A₂, A₃, C_a0 > 0` such that
EVERY odd perfect number `n > N₀` failing Exact Tier C (`n ≤ (radical n) ^ 2`, off `Poly r = 0`)
is simultaneously pinned into ALL 12 invariants:
1. `P.α = 1` (unconditional);
2. `3 ∣ n` (W9 `not_three_dvd_tier_C_of_abc_and_jrb`);
3. Euler generator `q₀ ∈ P.m.primeFactors` with `(2 * e₀ + 1).Prime`, `K' < q₀`, and complete
   mod-3 trichotomy (`q₀ = 3 ∧ IsOneRestrained n ∧ K' = 1`, OR `q₀ % 3 = 1`, OR
   `q₀ % 3 = 2 ∧ e₀ ≤ 2 ∧ (e₀ = 2 → ¬ (q₀ ∣ P.s * P.v ^ 2))`, W8 + Block 3);
4. `10 ^ 60 < P.p ∧ 10 ^ 60 < nthLargestPrimeFactor n 1` (Ochem–Rao 2014);
5. `28 ≤ bigOmega (P.m / radical P.m)` (Ochem–Rao Updated);
6. `¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) ∧ (P.s * P.v ^ 2).factorization q₀ ≤ 1` (NEW unconditional
   elimination of `a ≥ 2` from Block 1 — zero `1`-restrained exception!);
7. `W < omega n ∧ 1 / (7 * δ) ≤ (P.m.primeFactors.card : ℝ)` (W9 + W1);
8. `P₀ ≤ n.minFac → Real.exp (2 * M * (n.minFac : ℝ) ^ 2) < (P.p : ℝ)` (W9 Super-Norton);
9. `((P.v : ℝ) ≤ A₁ * n ^ δ ∧ ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A₁ * n ^ δ)` AND
   `(∀ r ∈ n.primeFactors, (r : ℝ) ≤ A₂ * n ^ (1 / 4 + δ))` (W1 + W8);
10. `H1` `a = 1` doubled parabolic window & `a = 0, e₀ = e₀_a0` sub-quarter Euler bound
    `(P.p : ℝ) < C_a0 * n ^ (1 / (4 - 4 / e₀_a0) + η)` (W9);
11. `H1` `e₀ = 2, g = 1` sharp `(radical n : ℝ) ≤ A₃ * n ^ (4 / 7 + δ)` and
    `(radical n : ℝ) ^ 7 ≤ A₃ ^ 7 * n ^ (4 + δ)` (W6);
12. Tier D upper-bound criterion (W1 `opn_tier_D_of_P1_subpoly_and_K_rpow`). -/
theorem odd_perfect_minimal_tier_C_corridor_master
    (hABC : ABCConjectureStmt) (hJ : JointRadicalBoundStmt)
    (hORu : OchemRaoUpdatedLowerBoundStmt) (hORp : OchemRao2014RadicalEulerPrimeStmt)
    (hSN : SuperNortonHighExpCountStmt)
    (W : ℕ) (hW : 5 ≤ W) (δ : ℝ) (hδ : 0 < δ) (M : ℝ) (hM : 0 < M)
    (e₀_a0 : ℕ) (he₀5 : 5 ≤ e₀_a0) (η : ℝ) (hη : 0 < η) :
    ∃ (Rmax : ℕ) (Poly : ∀ r : ℕ, MvPolynomial (Fin (r + 1)) ℚ)
      (N₀ P₀ : ℕ) (A₁ A₂ A₃ C_a0 : ℝ),
      (∀ r, 1 ≤ r → r ≤ Rmax → Poly r ≠ 0) ∧
      0 < A₁ ∧ 0 < A₂ ∧ 0 < A₃ ∧ 0 < C_a0 ∧
      ∀ (n : ℕ), Odd n → Nat.Perfect n → N₀ < n → ∀ (P : OddPerfectParams n),
        n ≤ (radical n) ^ 2 →
        (P.α = 1 ∧
          3 ∣ n ∧
          10 ^ 60 < P.p ∧
          10 ^ 60 < nthLargestPrimeFactor n 1 ∧
          28 ≤ bigOmega (P.m / radical P.m) ∧
          W < omega n ∧
          1 / (7 * δ) ≤ (P.m.primeFactors.card : ℝ) ∧
          (P₀ ≤ n.minFac → Real.exp (2 * M * (n.minFac : ℝ) ^ 2) < (P.p : ℝ)) ∧
          ((P.v : ℝ) ≤ A₁ * (n : ℝ) ^ δ ∧
            ∀ r ∈ P.m.primeFactors, (r : ℝ) ≤ A₁ * (n : ℝ) ^ δ) ∧
          (∀ r ∈ n.primeFactors, (r : ℝ) ≤ A₂ * (n : ℝ) ^ (1 / 4 + δ)) ∧
          (∀ B γ : ℝ, 0 < B →
            B * (n : ℝ) ^ (γ + (1 / 4 + δ) / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
            (radical n : ℝ) ≤ (Real.sqrt A₂ / B) * (n : ℝ) ^ (1 / 2 - γ)) ∧
          (∀ A_p B δ_p γ : ℝ, 0 < A_p → 0 < B →
            (P.p : ℝ) ≤ A_p * (n : ℝ) ^ δ_p →
            B * (n : ℝ) ^ (γ + δ_p / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
            (radical n : ℝ) ≤ (Real.sqrt A_p / B) * (n : ℝ) ^ (1 / 2 - γ)) ∧
          ∃ q₀ ∈ P.m.primeFactors,
            P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)) ∧
            (2 * P.m.factorization q₀ + 1).Prime ∧
            nonGeneratorExcess P q₀ < q₀ ∧
            ((q₀ = 3 ∧ IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1) ∨
              q₀ % 3 = 1 ∨
              (q₀ % 3 = 2 ∧ P.m.factorization q₀ ≤ 2 ∧
                (P.m.factorization q₀ = 2 → ¬ (q₀ ∣ P.s * P.v ^ 2)))) ∧
            ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) ∧
            (P.s * P.v ^ 2).factorization q₀ ≤ 1 ∧
            (2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≤ 28 →
              q₀ ∣ P.s * P.v ^ 2 →
              n.minFac ^ (2 * (29 - P.m.factorization q₀)) < q₀ ∧
              n.minFac ^ ((4 * P.m.factorization q₀ - 2) * (29 - P.m.factorization q₀)) < P.p) ∧
            (P.m.factorization q₀ = e₀_a0 → ¬ (q₀ ∣ P.s * P.v ^ 2) →
              (P.p : ℝ) < C_a0 * (n : ℝ) ^ (1 / (4 - 4 / (e₀_a0 : ℝ)) + η)) ∧
            (P.m.factorization q₀ = 2 → eulerGeneratorCofactor P q₀ = 1 →
              (radical n : ℝ) ≤ A₃ * (n : ℝ) ^ (4 / 7 + δ) ∧
              (radical n : ℝ) ^ 7 ≤ A₃ ^ 7 * (n : ℝ) ^ (4 + δ))) ∨
        ∃ (r : ℕ), 1 ≤ r ∧ r ≤ Rmax ∧
          ∃ (q : Fin r → ℕ), Function.Injective q ∧ (∀ i, q i ∈ P.m.primeFactors) ∧
            (∃ i₀ : Fin r, P.p ∣ σ 1 ((q i₀) ^ (2 * P.m.factorization (q i₀)))) ∧
            MvPolynomial.aeval
              (Fin.cases ((1 : ℚ) / ((P.p : ℚ) ^ (P.α + 1)))
                (fun i ↦ (1 : ℚ) / ((q i : ℚ) ^ (2 * P.m.factorization (q i) + 1))))
              (Poly r) = 0 := by
  -- Extract all five `JRB` witnesses and merge them into ONE nonzero polynomial family `Poly`.
  obtain ⟨R₁, Poly₁, N₁, hPoly₁_ne, hnot3_jrb⟩ := not_three_dvd_tier_C_of_abc_and_jrb hABC hJ
  obtain ⟨R₂, Poly₂, N₂, hPoly₂_ne, hbdω_jrb⟩ := bounded_omega_tier_C_of_abc_and_jrb hABC hJ W hW
  obtain ⟨R₃, Poly₃, N₃, hPoly₃_ne, hinvδ_jrb⟩ := opn_tier_C_violation_omega_ge_inv_delta_of_jrb hJ δ hδ
  obtain ⟨R₄, Poly₄, A₁, hPoly₄_ne, hA₁_pos, hvm_jrb⟩ :=
    opn_v_and_m_largest_prime_subpoly_of_joint_radical hJ δ hδ
  obtain ⟨R₅, Poly₅, A₂, hPoly₅_ne, hA₂_pos, hqtr_jrb⟩ :=
    odd_perfect_largest_prime_quarter_plus_delta_of_jrb hJ δ hδ
  let R₁₂ : ℕ := max R₁ R₂
  let Poly₁₂ := combinePoly2 R₁ R₂ Poly₁ Poly₂
  have hPoly₁₂_ne := combinePoly2_ne_zero hPoly₁_ne hPoly₂_ne
  let R₃₄ : ℕ := max R₃ R₄
  let Poly₃₄ := combinePoly2 R₃ R₄ Poly₃ Poly₄
  have hPoly₃₄_ne := combinePoly2_ne_zero hPoly₃_ne hPoly₄_ne
  let R₁₄ : ℕ := max R₁₂ R₃₄
  let Poly₁₄ := combinePoly2 R₁₂ R₃₄ Poly₁₂ Poly₃₄
  have hPoly₁₄_ne := combinePoly2_ne_zero hPoly₁₂_ne hPoly₃₄_ne
  let Rmax : ℕ := max R₁₄ R₅
  let Poly := combinePoly2 R₁₄ R₅ Poly₁₄ Poly₅
  have hPoly_ne := combinePoly2_ne_zero hPoly₁₄_ne hPoly₅_ne
  -- Extract non-`JRB` witnesses (Super-Norton, `H1 a = 0`, W6 `e₀ = 2, g = 1`).
  obtain ⟨P₀, hSN_bnd⟩ := large_minFac_tier_C_of_super_norton_and_grh.1 hSN M hM
  obtain ⟨C_a0, hCa0_pos, ha0_bnd⟩ := (h1_tier_C_a2_a1_a0_closures hABC).2.2 e₀_a0 he₀5 η hη
  obtain ⟨K_eff, hEff⟩ := effectiveABC_of_abc_tcc hABC
  obtain ⟨A₃, hA₃_pos, he02_g1_bnd⟩ :=
    odd_perfect_h1_e0_two_g1_radical_four_sevenths_zero_poly K_eff hEff (δ / 7) (by positivity)
  set N₀ : ℕ := max N₁ (max N₂ N₃)
  refine ⟨Rmax, Poly, N₀, P₀, A₁, A₂, A₃, C_a0, hPoly_ne, hA₁_pos, hA₂_pos, hA₃_pos, hCa0_pos,
    fun n hodd hperf hN₀ P hfail ↦ ?_⟩
  have hN₁ : N₁ < n := lt_of_le_of_lt (le_max_left _ _) hN₀
  have hN₂ : N₂ < n := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN₀
  have hN₃ : N₃ ≤ n := le_of_lt (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN₀)
  have hnot : ¬ ((radical n) ^ 2 < n) := Nat.not_lt.mpr hfail
  -- Dispatch all 5 `JRB` witnesses, routing any hypersurface hit to `Or.inr`.
  rcases hvm_jrb n hodd hperf P with hvm | hpoly4
  · rcases hqtr_jrb n hodd hperf P.p P.α P.m P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq with
        hP1_qtr | hpoly5
    · rcases hinvδ_jrb n hodd hperf hN₃ P hfail with hωm_inv | hpoly3
      · by_cases h3_dvd : 3 ∣ n
        · by_cases hωW : W < omega n
          · left
            -- Extract Ochem–Rao super-corridor invariants (`α = 1`, `p > 10^60`, `Ω(K) ≥ 28`, `q₀`).
            obtain ⟨hα1, hp60, hP1_60, hboK28, _, q₀, hq₀_m, hp_dvd, h2e1_pr, hK'_lt, _⟩ :=
              ((odd_perfect_tier_C_ochem_rao_super_corridor hodd hperf P).2 hORp hORu).2 hnot
            -- Invariant 8: Super-Norton lower bound on `P.p`.
            have hSN_p : P₀ ≤ n.minFac → Real.exp (2 * M * (n.minFac : ℝ) ^ 2) < (P.p : ℝ) := by
              intro hmin
              by_contra hle
              push Not at hle
              exact hnot (hSN_bnd n P hodd hperf hmin hle)
            -- Invariant 9b: every `r ∈ n.primeFactors` satisfies `(r : ℝ) ≤ A₂ * n ^ (1/4 + δ)`.
            have hqtr_all : ∀ r ∈ n.primeFactors, (r : ℝ) ≤ A₂ * (n : ℝ) ^ (1 / 4 + δ) := fun r hr ↦
              le_trans (Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_tcc hr)) hP1_qtr
            -- Invariant 12a & 12b: Tier D criterion.
            have hp_mem_n : P.p ∈ n.primeFactors := by
              rw [(omega_and_radical_eq_of_params n P).1]
              exact Finset.mem_insert_self _ _
            have hp_qtr : (P.p : ℝ) ≤ A₂ * (n : ℝ) ^ (1 / 4 + δ) := hqtr_all P.p hp_mem_n
            have htierD_qtr : ∀ B γ : ℝ, 0 < B →
                B * (n : ℝ) ^ (γ + (1 / 4 + δ) / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
                (radical n : ℝ) ≤ (Real.sqrt A₂ / B) * (n : ℝ) ^ (1 / 2 - γ) :=
              fun B γ hB hK ↦ opn_tier_D_of_P1_subpoly_and_K_rpow P hα1 hA₂_pos hB hp_qtr hK
            have htierD_gen : ∀ A_p B δ_p γ : ℝ, 0 < A_p → 0 < B →
                (P.p : ℝ) ≤ A_p * (n : ℝ) ^ δ_p →
                B * (n : ℝ) ^ (γ + δ_p / 2) ≤ ((P.m / radical P.m : ℕ) : ℝ) →
                (radical n : ℝ) ≤ (Real.sqrt A_p / B) * (n : ℝ) ^ (1 / 2 - γ) :=
              fun _ _ _ _ hAp hB hP hK ↦ opn_tier_D_of_P1_subpoly_and_K_rpow P hα1 hAp hB hP hK
            -- Invariant 3: complete mod-3 trichotomy on `q₀`.
            have hq₀_pr : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
            have hq₀_mod3 :
                (q₀ = 3 ∧ IsOneRestrained n ∧ nonGeneratorExcess P 3 = 1) ∨
                q₀ % 3 = 1 ∨
                (q₀ % 3 = 2 ∧ P.m.factorization q₀ ≤ 2 ∧
                  (P.m.factorization q₀ = 2 → ¬ (q₀ ∣ P.s * P.v ^ 2))) := by
              have hcases : q₀ % 3 = 0 ∨ q₀ % 3 = 1 ∨ q₀ % 3 = 2 := by omega
              rcases hcases with h0 | h1 | h2
              · left
                have h3_dvd_q₀ : 3 ∣ q₀ := Nat.dvd_of_mod_eq_zero h0
                have hq₀_eq3 : q₀ = 3 :=
                  ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq₀_pr).mp h3_dvd_q₀).symm
                subst hq₀_eq3
                obtain ⟨h1r, hK'1⟩ :=
                  q0_eq_three_tier_C_fail_imp_one_restrained_tcc hodd hperf P hα1 hq₀_m hp_dvd hfail
                exact ⟨rfl, h1r, hK'1⟩
              · exact Or.inr (Or.inl h1)
              · right; right
                have hmod :=
                  alpha_one_q0_mod3_eq2_unconditional_radical hodd hperf P hα1 hq₀_m hp_dvd h2
                have he_le2 : P.m.factorization q₀ ≤ 2 := by
                  by_contra hgt
                  exact hnot (hmod.2.1 (by omega))
                have he2_nh : P.m.factorization q₀ = 2 → ¬ (q₀ ∣ P.s * P.v ^ 2) := by
                  intro he2 hq_h
                  have hf1 : 1 ≤ ((P.p + 1) / 2).factorization q₀ := by
                    rw [alpha_one_half_p_add_one_eq_h_tcc P hα1]
                    exact (hq₀_pr.dvd_iff_one_le_factorization (h_pos_tcc P).ne').mp hq_h
                  exact hnot ((hmod.2.2.1 he2).2.1 hf1)
                exact ⟨h2, he_le2, he2_nh⟩
            -- Invariant 6: unconditional `a ≤ 1` (`¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2)`).
            have hna2 : ¬ (q₀ ^ 2 ∣ P.s * P.v ^ 2) := fun ha2 ↦
              hnot (odd_perfect_tier_C_of_sq_dvd_h_unconditional hodd hperf P hα1 hq₀_m hp_dvd ha2)
            have hfa_le1 : (P.s * P.v ^ 2).factorization q₀ ≤ 1 := by
              by_contra hgt
              exact hna2 ((hq₀_pr.pow_dvd_iff_le_factorization (h_pos_tcc P).ne').mpr (by omega))
            -- Invariant 10a: `H1` `a = 1` doubled parabolic window.
            have ha1_win :
                2 ≤ P.m.factorization q₀ → P.m.factorization q₀ ≤ 28 → q₀ ∣ P.s * P.v ^ 2 →
                n.minFac ^ (2 * (29 - P.m.factorization q₀)) < q₀ ∧
                n.minFac ^ ((4 * P.m.factorization q₀ - 2) * (29 - P.m.factorization q₀)) < P.p :=
              fun he2 he28 ha1 ↦
                (h1_tier_C_a2_a1_a0_closures hABC).2.1 hORu n q₀ hodd hperf P hα1 hq₀_m hp_dvd
                  he2 he28 ha1 hna2 hfail
            -- Invariant 10b: `H1` `a = 0, e₀ = e₀_a0` sub-quarter Euler bound.
            have ha0_lt :
                P.m.factorization q₀ = e₀_a0 → ¬ (q₀ ∣ P.s * P.v ^ 2) →
                (P.p : ℝ) < C_a0 * (n : ℝ) ^ (1 / (4 - 4 / (e₀_a0 : ℝ)) + η) := by
              intro heq ha0
              by_contra hle
              push Not at hle
              exact hnot (ha0_bnd n q₀ hodd hperf P hα1 hq₀_m hp_dvd heq ha0 hle)
            -- Invariant 11: W6 `H1` `e₀ = 2, g = 1` sharp `4/7 + δ` radical bound.
            have he02_g1 :
                P.m.factorization q₀ = 2 → eulerGeneratorCofactor P q₀ = 1 →
                (radical n : ℝ) ≤ A₃ * (n : ℝ) ^ (4 / 7 + δ) ∧
                (radical n : ℝ) ^ 7 ≤ A₃ ^ 7 * (n : ℝ) ^ (4 + δ) := by
              intro he2 hg1
              have hbase := he02_g1_bnd n hodd hperf P hα1 q₀ hq₀_m hp_dvd he2 hg1
              have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hperf.2
              have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
              have hle1 : (radical n : ℝ) ≤ A₃ * (n : ℝ) ^ (4 / 7 + δ) :=
                hbase.trans (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)) hA₃_pos.le)
              have hle7 : (radical n : ℝ) ^ 7 ≤ A₃ ^ 7 * (n : ℝ) ^ (4 + δ) := by
                have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 7
                rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (4 / 7 + δ / 7)) 7,
                  ← Real.rpow_mul hn_pos.le] at hpow
                have hexp : (4 / 7 + δ / 7) * ((7 : ℕ) : ℝ) = 4 + δ := by push_cast; ring
                rwa [hexp] at hpow
              exact ⟨hle1, hle7⟩
            exact ⟨hα1, h3_dvd, hp60, hP1_60, hboK28, hωW, hωm_inv, hSN_p, hvm, hqtr_all,
              htierD_qtr, htierD_gen,
              q₀, hq₀_m, hp_dvd, h2e1_pr, hK'_lt, hq₀_mod3, hna2, hfa_le1, ha1_win, ha0_lt,
              he02_g1⟩
          · rcases hbdω_jrb n hodd hperf (by omega : omega n ≤ W) hN₂ P.p P.α P.m
                P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq with hlt | hpoly2
            · exact absurd hlt hnot
            · exact Or.inr (poly_vanish_combine2_left
                (poly_vanish_combine2_left (poly_vanish_combine2_right hpoly2)))
        · rcases hnot3_jrb n hodd hperf h3_dvd hN₁ P.p P.α P.m
              P.hp_prime P.hcop P.hp4 P.hα4 P.hn_eq with hlt | hpoly1
          · exact absurd hlt hnot
          · exact Or.inr (poly_vanish_combine2_left
              (poly_vanish_combine2_left (poly_vanish_combine2_left hpoly1)))
      · exact Or.inr (poly_vanish_combine2_left
          (poly_vanish_combine2_right (poly_vanish_combine2_left hpoly3)))
    · exact Or.inr (poly_vanish_combine2_right hpoly5)
  · exact Or.inr (poly_vanish_combine2_left
      (poly_vanish_combine2_right (poly_vanish_combine2_right hpoly4)))

/-! ### Block 5 — Mandatory Pure-`ℕ` Anti-Spoof Filter (`descartesSpoof`) -/

private theorem radical_3003_eq_tcc : radical 3003 = 3003 := by
  have h3 : Nat.Prime 3 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h11 : Nat.Prime 11 := by decide
  have h13 : Nat.Prime 13 := by decide
  have hpf : (3003 : ℕ).primeFactors = {3, 7, 11, 13} := by
    rw [show (3003 : ℕ) = 3 * (7 * (11 * 13)) by norm_num,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      h3.primeFactors, h7.primeFactors, h11.primeFactors, h13.primeFactors]
    rfl
  unfold radical
  rw [hpf]
  norm_num

/-- **Pure-`ℕ` Anti-Spoof Filter on `descartesSpoof` (`N = 198585576189 = 22021 * 3003^2`)**:
Certifies with zero conjectures that Descartes' spoof `N = 198585576189`:
1. is spoof-perfect with composite spoof Euler base `22021 = 19 ^ 2 * 61` and `¬ Nat.Perfect N`;
2. has square part `3003 = 3 * 7 * 11 * 13` with squarefree `K_spoof = 3003 / radical 3003 = 1`;
3. has true radical `3480477`, strictly violating Exact Tier C (`3480477 ^ 2 = 12113720147529 > N`);
4. is `1`-restrained (`IsOneRestrained N`), divisible by `3`, has `N.minFac = 3`, and satisfies
   `N < 10 ^ 12` (so below `10 ^ 1500` / `10 ^ 2200` and all asymptotic thresholds — zero contradiction!). -/
theorem descartesSpoof_tier_C_corridor_filter :
    IsSpoofPerfect descartesSpoof ∧
    spoofValue descartesSpoof = 198585576189 ∧
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Perfect 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    22021 = 19 ^ 2 * 61 ∧
    198585576189 = 22021 * 3003 ^ 2 ∧
    3003 = 3 * 7 * 11 * 13 ∧
    radical 3003 = 3003 ∧
    3003 / radical 3003 = 1 ∧
    radical 198585576189 = 3480477 ∧
    3480477 ^ 2 = 12113720147529 ∧
    198585576189 < (radical 198585576189) ^ 2 ∧
    IsOneRestrained 198585576189 ∧
    3 ∣ 198585576189 ∧
    (198585576189 : ℕ).minFac = 3 ∧
    198585576189 < 10 ^ 12 := by
  obtain ⟨hsp, hval, hnot_p22021, hnot_perf, hrad, hrad_sq_gt, _, hminFac⟩ :=
    descartesSpoof_grand_coupling_filter
  have hnatAbs : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    rw [hval]; norm_num
  have h1rest : IsOneRestrained 198585576189 := by
    have h := descartesSpoof_violates_one_restrained_linear.1
    rwa [hnatAbs] at h
  have hrad3003 : radical 3003 = 3003 := radical_3003_eq_tcc
  have hK1 : 3003 / radical 3003 = 1 := by rw [hrad3003]
  have htierC_fail : 198585576189 < (radical 198585576189) ^ 2 := by
    rw [hrad]; exact hrad_sq_gt
  have h3_dvd : 3 ∣ 198585576189 := ⟨66195192063, by norm_num⟩
  exact ⟨hsp, hval, hnatAbs, hnot_perf, hnot_p22021, by norm_num, by norm_num, by norm_num,
    hrad3003, hK1, hrad, by norm_num, htierC_fail, h1rest, h3_dvd, hminFac, by norm_num⟩

end Strategy.Proofs
