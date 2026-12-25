module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Assumptions.ExternalConjectures
public import Strategy.CanonicalForm

import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.PrimalityAblation
import Strategy.Proofs.TopPrimeZeroPolyE0TwoAndResidual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pillar 1A — Minimal 4-Term Exception & Top-Prime `4/13` Micro-Poche Crushing (`2/7 + ε`)

Formalizes the 4-term `σ`-pivot identity, exact `q₀ ^ e₀` radical cancellation, `2/7 + ε`
micro-poche crushing under `MinimalFourTermExceptionStmt`, combined `4/13 + δ` curve dichotomy
with `top_prime_four_thirteenths_zero_poly_residual_isolation`, and concrete witness /
Descartes–Voight anti-spoof certification (pure Mathlib `v4.37.0`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new `instance`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Arithmetic & Radical Helpers (`_f4`) -/

private theorem m_pos_f4 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem sigma_sq_eq_prod_components_f4 {M : ℕ} (hM : 0 < M) :
    σ 1 (M ^ 2) = ∏ r ∈ M.primeFactors, σ 1 (r ^ (2 * M.factorization r)) := by
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hM.ne'), Nat.primeFactors_pow M (by decide)]
  exact Finset.prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem odd_sigma_one_prime_pow_even_f4 {r : ℕ} (hr : r.Prime) (k : ℕ) :
    Odd (σ 1 (r ^ (2 * k))) := by
  rw [sigma_one_prime_pow hr]
  induction k with
  | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
    obtain ⟨a, ha⟩ := ih
    rw [add_assoc, ha, show r ^ (2 * k + 1) + r ^ (2 * k + 1 + 1) = r ^ (2 * k) * (r * (r + 1)) by ring]
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨a + r ^ (2 * k) * (t * (r + 1)), by rw [ht]; ring⟩
    · exact ⟨a + r ^ (2 * k) * (r * (t + 1)), by rw [ht]; ring⟩

private theorem odd_sigma_one_sq_f4 {M : ℕ} (hM : 0 < M) : Odd (σ 1 (M ^ 2)) := by
  rw [sigma_sq_eq_prod_components_f4 hM]
  exact Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun r hr ↦
    odd_sigma_one_prime_pow_even_f4 (Nat.prime_of_mem_primeFactors hr) (M.factorization r)

private theorem odd_of_dvd_odd_f4 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a :=
  (Nat.even_or_odd a).resolve_left fun ha ↦
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha) hab))

private theorem sigma_p_alpha_one_eq_f4 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    P.p + 1 = 2 * P.s * P.v ^ 2 := by
  have h := P.hsigma_p; rw [hα1, sigma_one_prime_pow P.hp_prime 1] at h
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one,
    zero_add, add_comm] using h

private theorem odd_m_of_params_alpha_one_f4 {n : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1) :
    Odd P.m := by
  have hsu : Odd (P.s * P.u ^ 2) := odd_of_dvd_odd_f4 (odd_sigma_one_sq_f4 (m_pos_f4 P))
    (by rw [P.hsigma_m]; exact ⟨P.p ^ P.α, by ring⟩)
  have hv : Odd P.v := by
    have hp1' : P.p + 1 = 2 * (P.s * P.v ^ 2) := by rw [sigma_p_alpha_one_eq_f4 P hα1]; ring
    have hp4 := P.hp4; have hsv2 : Odd (P.s * P.v ^ 2) := Nat.odd_iff.mpr (by omega)
    exact odd_of_dvd_odd_f4 hsv2 (dvd_mul_of_dvd_right (dvd_pow_self P.v (by decide)) P.s)
  exact ((odd_of_dvd_odd_f4 hsu (dvd_mul_right P.s (P.u ^ 2))).mul
    (odd_of_dvd_odd_f4 hsu (dvd_mul_of_dvd_right (dvd_pow_self P.u (by decide)) P.s))).mul hv

private theorem radical_le_of_prime_dvd_f4 {a M : ℕ} (hM : 0 < M)
    (h : ∀ r, r.Prime → r ∣ a → r ∣ M) : radical a ≤ M := by
  have hdvd : radical a ∣ radical M := by
    unfold radical
    exact Finset.prod_dvd_prod_of_subset _ _ _ fun r hr ↦ Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hr, h r (Nat.prime_of_mem_primeFactors hr)
        (Nat.dvd_of_mem_primeFactors hr), hM.ne'⟩
  have hself : radical M ∣ M := by
    unfold radical
    calc ∏ p ∈ M.primeFactors, p = ∏ p ∈ M.primeFactors, p ^ 1 :=
          Finset.prod_congr rfl fun p _ ↦ (pow_one p).symm
      _ ∣ ∏ p ∈ M.primeFactors, p ^ M.factorization p :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have hne : M.factorization p ≠ 0 :=
              Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
            exact pow_dvd_pow p (by omega)
      _ = M := Nat.prod_factorization_pow_eq_self hM.ne'
  exact Nat.le_of_dvd hM (dvd_trans hdvd hself)

private theorem sigma_four_lt_two_mul_pow_four_f4 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) :
    σ 1 (q ^ 4) < 2 * q ^ 4 := by
  have h1 : 1 + (q - 1) * σ 1 (q ^ 4) = q ^ 5 := one_add_pred_mul_sigma_one_prime_pow hq 4
  have hstep : q ^ 5 ≤ (q - 1) * (2 * q ^ 4) := by
    calc q ^ 5 = q * q ^ 4 := by ring
      _ ≤ (2 * (q - 1)) * q ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = (q - 1) * (2 * q ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left (by omega : (q - 1) * σ 1 (q ^ 4) < (q - 1) * (2 * q ^ 4))

private theorem exists_primeFactor_dvd_sigma_sq_f4 {M p : ℕ} (hM : 0 < M) (hp : p.Prime)
    (hdvd : p ∣ σ 1 (M ^ 2)) :
    ∃ q ∈ M.primeFactors, p ∣ σ 1 (q ^ (2 * M.factorization q)) := by
  rw [sigma_sq_eq_prod_components_f4 hM] at hdvd
  classical
  have hprod : ∀ S : Finset ℕ, p ∣ ∏ r ∈ S, σ 1 (r ^ (2 * M.factorization r)) →
      ∃ r ∈ S, p ∣ σ 1 (r ^ (2 * M.factorization r)) := fun S ↦ by
    induction S using Finset.induction_on with
    | empty => intro h1; simp only [Finset.prod_empty] at h1; exact absurd h1 hp.not_dvd_one
    | insert a s ha ih =>
      intro h; rw [Finset.prod_insert ha] at h
      rcases hp.dvd_mul.mp h with ha_dvd | hs_dvd
      · exact ⟨a, Finset.mem_insert_self a s, ha_dvd⟩
      · obtain ⟨r, hr, hr_dvd⟩ := ih hs_dvd; exact ⟨r, Finset.mem_insert_of_mem hr, hr_dvd⟩
  exact hprod M.primeFactors hdvd

/-! ### Part 1 — Unconditional 4-Term Identity, Coprimality & Zero Vanishing Subsums -/

/-- **Unconditional 4-Term `σ`-Pivot Identity, Global Coprimality, and Non-Vanishing Subsums**:
for primes `q₀ ≥ 3`, `p`, exponents `e₀ ≥ 1`, cofactor `g ≥ 1` with `g * p = σ 1 (q₀ ^ (2 * e₀))`
and `¬ q₀ ∣ p + 1`, the 4-tuple `(q₀^(2e₀+1), g*q₀, -(g+1), -g*(q₀-1)*(p+1))` is primitive,
sums to `0`, and has no vanishing proper subsum. -/
theorem four_term_sigma_pivot_identity_and_coprime
    {q₀ e₀ g p : ℕ} (hq₀ : q₀.Prime) (hq₀3 : 3 ≤ q₀) (he₀ : 1 ≤ e₀)
    (hg : 1 ≤ g) (hp : p.Prime) (hgp : g * p = σ 1 (q₀ ^ (2 * e₀)))
    (hndvd : ¬ q₀ ∣ p + 1) :
    let x₀ : ℤ := (q₀ ^ (2 * e₀ + 1) : ℕ)
    let x₁ : ℤ := (g * q₀ : ℕ)
    let x₂ : ℤ := -((g + 1 : ℕ) : ℤ)
    let x₃ : ℤ := -((g * (q₀ - 1) * (p + 1) : ℕ) : ℤ)
    x₀ ≠ 0 ∧ x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ x₃ ≠ 0 ∧
    x₀ + x₁ + x₂ + x₃ = 0 ∧
    Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 ∧
    x₀ + x₁ ≠ 0 ∧ x₀ + x₂ ≠ 0 ∧ x₀ + x₃ ≠ 0 := by
  intro x₀ x₁ x₂ x₃
  have h2e_ne : 2 * e₀ + 1 ≠ 0 := by omega
  have hgeom : 1 + (q₀ - 1) * (g * p) = q₀ ^ (2 * e₀ + 1) := by
    rw [hgp]; exact one_add_pred_mul_sigma_one_prime_pow hq₀ (2 * e₀)
  have hnat_sum : q₀ ^ (2 * e₀ + 1) + g * q₀ = (g + 1) + g * (q₀ - 1) * (p + 1) := by
    have hq_sub : g * (q₀ - 1) + g = g * q₀ := by
      rw [show g * (q₀ - 1) + g = g * ((q₀ - 1) + 1) by ring, Nat.sub_add_cancel (by omega)]
    calc q₀ ^ (2 * e₀ + 1) + g * q₀
        = 1 + (q₀ - 1) * (g * p) + (g * (q₀ - 1) + g) := by rw [← hgeom, hq_sub]
      _ = (g + 1) + g * (q₀ - 1) * (p + 1) := by ring
  have hsum : x₀ + x₁ + x₂ + x₃ = 0 := by
    have hcast : ((q₀ ^ (2 * e₀ + 1) + g * q₀ : ℕ) : ℤ) =
        (((g + 1) + g * (q₀ - 1) * (p + 1) : ℕ) : ℤ) := congrArg Nat.cast hnat_sum
    push_cast at hcast; dsimp only [x₀, x₁, x₂, x₃]; push_cast; linarith
  have hx0_pos : (0 : ℤ) < x₀ := by dsimp only [x₀]; exact_mod_cast pow_pos hq₀.pos (2 * e₀ + 1)
  have hx1_pos : (0 : ℤ) < x₁ := by dsimp only [x₁]; exact_mod_cast Nat.mul_pos (by omega) hq₀.pos
  have hx2_neg : x₂ < 0 := by
    dsimp only [x₂]; linarith [show (0 : ℤ) < ((g + 1 : ℕ) : ℤ) by exact_mod_cast Nat.succ_pos g]
  have hx3_neg : x₃ < 0 := by
    dsimp only [x₃]
    have : (0 : ℤ) < ((g * (q₀ - 1) * (p + 1) : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by omega) (by omega : 0 < q₀ - 1)) (Nat.succ_pos p)
    linarith
  have hgcd : Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs)) = 1 := by
    have hcop_qσ := coprime_prime_sigma_one_prime_pow hq₀ (2 * e₀)
    have hndvd_g : ¬ q₀ ∣ g := fun hdg ↦ hq₀.not_dvd_one
      (Nat.dvd_gcd dvd_rfl (hgp ▸ dvd_mul_of_dvd_left hdg p) |>.trans (by rw [hcop_qσ.gcd_eq_one]))
    have hndvd_qm1 : ¬ q₀ ∣ q₀ - 1 := fun hdm ↦ by
      have := Nat.le_of_dvd (by omega : 0 < q₀ - 1) hdm; omega
    have hndvd_x3 : ¬ q₀ ∣ g * (q₀ - 1) * (p + 1) := fun hd ↦ by
      rcases hq₀.dvd_mul.mp hd with hdgq | hdp1
      · rcases hq₀.dvd_mul.mp hdgq with hdg | hdm
        · exact hndvd_g hdg
        · exact hndvd_qm1 hdm
      · exact hndvd hdp1
    have hcop03 : Nat.Coprime x₀.natAbs x₃.natAbs := by
      dsimp only [x₀, x₃]
      rw [Int.natAbs_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact (hq₀.coprime_iff_not_dvd.mpr hndvd_x3).pow_left (2 * e₀ + 1)
    set d := Nat.gcd x₀.natAbs (Nat.gcd x₁.natAbs (Nat.gcd x₂.natAbs x₃.natAbs))
    have hd3 : d ∣ x₃.natAbs := dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
    exact Nat.dvd_one.mp (hcop03.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd3)
  have hx02_ne : x₀ + x₂ ≠ 0 := by
    have hgp_ge : 4 * g ≤ (q₀ - 1) * (g * p) := by
      have h4 : 4 ≤ (q₀ - 1) * p :=
        le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) hp.two_le)
      calc 4 * g ≤ ((q₀ - 1) * p) * g := Nat.mul_le_mul_right g h4
        _ = (q₀ - 1) * (g * p) := by ring
    have hlt_z : ((g + 1 : ℕ) : ℤ) < ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) := Nat.cast_lt.mpr (by omega)
    dsimp only [x₀, x₂]; linarith
  have hx03_ne : x₀ + x₃ ≠ 0 := by
    have h3g : 3 * g ≤ g * q₀ := by
      calc 3 * g = g * 3 := by ring
        _ ≤ g * q₀ := Nat.mul_le_mul_left g hq₀3
    have hlt_z : ((g + 1 : ℕ) : ℤ) < ((g * q₀ : ℕ) : ℤ) := Nat.cast_lt.mpr (by omega)
    have hx12_pos : (0 : ℤ) < x₁ + x₂ := by dsimp only [x₁, x₂]; linarith
    exact ne_of_lt (by linarith : x₀ + x₃ < 0)
  have _ := h2e_ne
  exact ⟨ne_of_gt hx0_pos, ne_of_gt hx1_pos, ne_of_lt hx2_neg, ne_of_lt hx3_neg,
    hsum, hgcd, ne_of_gt (add_pos hx0_pos hx1_pos), hx02_ne, hx03_ne⟩

/-! ### Part 2 — Unconditional Magic `q₀ ^ e₀` Radical Cancellation -/

/-- **Unconditional Magic `q₀ ^ e₀` Radical Cancellation**:
for any OPN parametrization `P` with `P.α = 1`, `q₀ ∈ P.m.primeFactors`,
`e₀ := P.m.factorization q₀`, `P.p ∣ σ 1 (q₀ ^ (2 * e₀))`, `g := σ 1 (q₀ ^ (2 * e₀)) / P.p`,
and `¬ q₀ ∣ P.p + 1`, we have `q₀ ^ e₀ * rad(x₀ x₁ x₂ x₃) < q₀ ^ 2 * (g + 1) * P.m`,
and at `e₀ = 2`: `rad(x₀ x₁ x₂ x₃) < (g + 1) * P.m`. -/
theorem four_term_sigma_pivot_radical_cancellation
    {n q₀ : ℕ} (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hndvd : ¬ q₀ ∣ P.p + 1) :
    let e₀ : ℕ := P.m.factorization q₀
    let g : ℕ := σ 1 (q₀ ^ (2 * e₀)) / P.p
    let x₀ : ℤ := (q₀ ^ (2 * e₀ + 1) : ℕ)
    let x₁ : ℤ := (g * q₀ : ℕ)
    let x₂ : ℤ := -((g + 1 : ℕ) : ℤ)
    let x₃ : ℤ := -((g * (q₀ - 1) * (P.p + 1) : ℕ) : ℤ)
    q₀ ^ e₀ * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) <
      q₀ ^ 2 * (g + 1) * P.m ∧
    (e₀ = 2 → radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) < (g + 1) * P.m) := by
  intro e₀ g x₀ x₁ x₂ x₃
  have hm_pos : 0 < P.m := m_pos_f4 P
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ :=
    odd_of_dvd_odd_f4 (odd_m_of_params_alpha_one_f4 P hα1) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have h2_dvd_qm1 : 2 ∣ q₀ - 1 := by obtain ⟨k, hk⟩ := hq₀_odd; exact ⟨k, by omega⟩
  have hq₀e_dvd : q₀ ^ e₀ ∣ P.m := (hq₀_p.pow_dvd_iff_le_factorization hm_pos.ne').mpr le_rfl
  set m' : ℕ := P.m / q₀ ^ e₀
  have hm_split : q₀ ^ e₀ * m' = P.m := Nat.mul_div_cancel' hq₀e_dvd
  have hm'_pos : 0 < m' := Nat.div_pos (Nat.le_of_dvd hm_pos hq₀e_dvd) (pow_pos hq₀_p.pos e₀)
  have hcop_q₀_m' : Nat.Coprime q₀ m' := hq₀_p.coprime_iff_not_dvd.mpr fun hd ↦ by
    have hd_succ : q₀ ^ (e₀ + 1) ∣ P.m := by
      rw [pow_succ, ← hm_split]; exact mul_dvd_mul_left (q₀ ^ e₀) hd
    have := (hq₀_p.pow_dvd_iff_le_factorization hm_pos.ne').mp hd_succ; omega
  have hgp : g * P.p = σ 1 (q₀ ^ (2 * e₀)) := Nat.div_mul_cancel hp_dvd
  have hσm_split : σ 1 (P.m ^ 2) = σ 1 (q₀ ^ (2 * e₀)) * σ 1 (m' ^ 2) := by
    rw [show P.m ^ 2 = q₀ ^ (2 * e₀) * m' ^ 2 by rw [← hm_split, mul_pow, ← pow_mul, mul_comm e₀ 2]]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcop_q₀_m'.pow (2 * e₀) 2)
  have hg_dvd_idx : g ∣ P.s * P.u ^ 2 := by
    have hbal : P.p * (g * σ 1 (m' ^ 2)) = P.p * (P.s * P.u ^ 2) := by
      calc P.p * (g * σ 1 (m' ^ 2)) = (g * P.p) * σ 1 (m' ^ 2) := by ring
        _ = σ 1 (P.m ^ 2) := by rw [hgp, hσm_split]
        _ = P.p * (P.s * P.u ^ 2) := by rw [P.hsigma_m, hα1, pow_one]; ring
    exact ⟨σ 1 (m' ^ 2), (Nat.mul_left_cancel P.hp_prime.pos hbal).symm⟩
  have hcop_q₀_σ := coprime_prime_sigma_one_prime_pow hq₀_p (2 * e₀)
  have hp1_eq : P.p + 1 = 2 * P.s * P.v ^ 2 := sigma_p_alpha_one_eq_f4 P hα1
  set M : ℕ := q₀ * (q₀ - 1) * (g + 1) * m'
  have hM_pos : 0 < M :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq₀_p.pos (by omega)) (Nat.succ_pos g)) hm'_pos
  have hprime_dvd_M : ∀ r : ℕ, r.Prime →
      r ∣ x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs → r ∣ M := by
    intro r hr hrA
    have hr_m_to_m' : r ∣ P.m → r ≠ q₀ → r ∣ m' := fun hrm hne ↦ by
      rw [← hm_split] at hrm
      exact (((Nat.coprime_primes hr hq₀_p).mpr hne).pow_right e₀).dvd_of_dvd_mul_left hrm
    have hr_g_dvd_m' : r ∣ g → r ∣ m' := fun hrg ↦ by
      have hne : r ≠ q₀ := fun heq ↦ hq₀_p.not_dvd_one
        (Nat.dvd_gcd dvd_rfl (hgp ▸ dvd_mul_of_dvd_left (heq ▸ hrg) P.p) |>.trans
          (by rw [hcop_q₀_σ.gcd_eq_one]))
      have hrm2 : r ∣ P.m ^ 2 :=
        dvd_trans (dvd_trans hrg hg_dvd_idx) ⟨P.s * P.v ^ 2, by dsimp [OddPerfectParams.m]; ring⟩
      exact hr_m_to_m' (hr.dvd_of_dvd_pow hrm2) hne
    have hrA' : r ∣ q₀ ^ (2 * e₀ + 1) * (g * q₀) * (g + 1) * (g * (q₀ - 1) * (P.p + 1)) := by
      simpa only [x₀, x₁, x₂, x₃, Int.natAbs_natCast, Int.natAbs_neg] using hrA
    have hq_M : r ∣ q₀ → r ∣ M := fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _) _
    have hqm_M : r ∣ q₀ - 1 → r ∣ M := fun h ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _) _
    rcases hr.dvd_mul.mp hrA' with hr012 | hr3
    · rcases hr.dvd_mul.mp hr012 with hr01 | hr2
      · rcases hr.dvd_mul.mp hr01 with hr0 | hr1
        · exact hq_M (hr.dvd_of_dvd_pow hr0)
        · rcases hr.dvd_mul.mp hr1 with hrg | hrq
          · exact dvd_mul_of_dvd_right (hr_g_dvd_m' hrg) _
          · exact hq_M hrq
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr2 _) _
    · rcases hr.dvd_mul.mp hr3 with hrgq | hrp1
      · rcases hr.dvd_mul.mp hrgq with hrg | hrqm1
        · exact dvd_mul_of_dvd_right (hr_g_dvd_m' hrg) _
        · exact hqm_M hrqm1
      · rw [hp1_eq] at hrp1
        rcases hr.dvd_mul.mp (by simpa only [mul_assoc] using hrp1 : r ∣ 2 * (P.s * P.v ^ 2))
            with hr2 | hrsv
        · exact hqm_M ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2 ▸ h2_dvd_qm1)
        · have hne : r ≠ q₀ := fun heq ↦ hndvd (by rw [← heq, hp1_eq]; exact hrp1)
          have hrm2 : r ∣ P.m ^ 2 :=
            dvd_trans hrsv ⟨P.s * P.u ^ 2, by dsimp [OddPerfectParams.m]; ring⟩
          exact dvd_mul_of_dvd_right (hr_m_to_m' (hr.dvd_of_dvd_pow hrm2) hne) _
  have hmain : q₀ ^ e₀ * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) <
      q₀ ^ 2 * (g + 1) * P.m := by
    have hmul := Nat.mul_lt_mul_of_pos_right (by omega : q₀ - 1 < q₀)
      (Nat.mul_pos hq₀_p.pos (Nat.mul_pos (Nat.succ_pos g) hm_pos))
    calc q₀ ^ e₀ * radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs)
        ≤ q₀ ^ e₀ * M := Nat.mul_le_mul_left _ (radical_le_of_prime_dvd_f4 hM_pos hprime_dvd_M)
      _ = q₀ * (q₀ - 1) * (g + 1) * (q₀ ^ e₀ * m') := by dsimp only [M]; ring
      _ = (q₀ - 1) * (q₀ * ((g + 1) * P.m)) := by rw [hm_split]; ring
      _ < q₀ * (q₀ * ((g + 1) * P.m)) := hmul
      _ = q₀ ^ 2 * (g + 1) * P.m := by ring
  refine ⟨hmain, fun he2 ↦ Nat.lt_of_mul_lt_mul_left (a := q₀ ^ 2) ?_⟩
  rw [he2] at hmain; simpa only [mul_assoc] using hmain

/-! ### Part 3 — Conditional `2/7 + ε` Crushing & `4/13 + δ` Curve Dichotomy -/

private theorem two_sevenths_rpow_elimination_f4 {p q g m n C₀ c δ ε : ℝ}
    (hδ_pos : 0 < δ) (hδ_le_q : δ ≤ 1 / 4) (hδ_le_ε : δ ≤ ε) (hc : c = 1 + δ)
    (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hg1 : 1 ≤ g) (hp : 0 < p) (hm : 0 < m) (hn1 : 1 ≤ n)
    (hn_eq : n = p * m ^ 2) (hgp : g * p ≤ 2 * q ^ 4)
    (hq5 : q ^ 5 ≤ C₀ * (2 * g * m) ^ c) :
    p ≤ (32 * C₀ ^ 4 * (2 : ℝ) ^ (4 * c)) ^ (1 / (5 + 2 * c)) * n ^ ((2 : ℝ) / 7 + ε) := by
  have h4c_le5 : 4 * c ≤ 5 := by linarith
  have h5_2c : 0 < 5 + 2 * c := by linarith
  set K₀ : ℝ := 32 * C₀ ^ 4 * (2 : ℝ) ^ (4 * c)
  have hK₀ : 0 < K₀ := by positivity
  have hq20 : q ^ 20 ≤ C₀ ^ 4 * (2 : ℝ) ^ (4 * c) * g ^ (4 * c) * m ^ (4 * c) := by
    have hrhs : (C₀ * (2 * g * m) ^ c) ^ 4 =
        C₀ ^ 4 * (2 : ℝ) ^ (4 * c) * g ^ (4 * c) * m ^ (4 * c) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 * g * m) ^ c) 4, ← Real.rpow_mul (by positivity),
        mul_comm c (4 : ℕ), Nat.cast_ofNat, Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]; ring
    calc q ^ 20 = (q ^ 5) ^ 4 := by ring
      _ ≤ (C₀ * (2 * g * m) ^ c) ^ 4 := pow_le_pow_left₀ (by positivity) hq5 4
      _ = _ := hrhs
  have hg4c : g ^ (4 * c) ≤ g ^ 5 := by
    have h5 : g ^ (4 * c) ≤ g ^ ((5 : ℕ) : ℝ) := by
      simpa only [Nat.cast_ofNat] using Real.rpow_le_rpow_of_exponent_le hg1 h4c_le5
    rwa [Real.rpow_natCast] at h5
  have hp5 : p ^ 5 ≤ K₀ * m ^ (4 * c) := by
    have hmul : g ^ 5 * p ^ 5 ≤ g ^ 5 * (K₀ * m ^ (4 * c)) := by
      calc g ^ 5 * p ^ 5 = (g * p) ^ 5 := by ring
        _ ≤ (2 * q ^ 4) ^ 5 := pow_le_pow_left₀ (by positivity) hgp 5
        _ = 32 * q ^ 20 := by ring
        _ ≤ 32 * (C₀ ^ 4 * (2 : ℝ) ^ (4 * c) * g ^ (4 * c) * m ^ (4 * c)) :=
            mul_le_mul_of_nonneg_left hq20 (by norm_num)
        _ = g ^ (4 * c) * (K₀ * m ^ (4 * c)) := by dsimp only [K₀]; ring
        _ ≤ g ^ 5 * (K₀ * m ^ (4 * c)) := mul_le_mul_of_nonneg_right hg4c (by positivity)
    exact le_of_mul_le_mul_left hmul (pow_pos (by linarith : 0 < g) 5)
  have hp_rpow : p ^ (5 + 2 * c) ≤ K₀ * n ^ (2 * c) := by
    have hm4c : p ^ (2 * c) * m ^ (4 * c) = n ^ (2 * c) := by
      rw [hn_eq, Real.mul_rpow hp.le (by positivity), ← Real.rpow_natCast m 2,
        ← Real.rpow_mul hm.le]; congr 2; push_cast; ring
    calc p ^ (5 + 2 * c) = p ^ 5 * p ^ (2 * c) := by
          rw [Real.rpow_add hp 5 (2 * c), ← Real.rpow_natCast p 5]; norm_num
      _ ≤ (K₀ * m ^ (4 * c)) * p ^ (2 * c) := mul_le_mul_of_nonneg_right hp5 (by positivity)
      _ = K₀ * n ^ (2 * c) := by rw [← hm4c]; ring
  have hp_root := Real.rpow_le_rpow (by positivity) hp_rpow (one_div_nonneg.mpr h5_2c.le)
  rw [← Real.rpow_mul hp.le, mul_one_div_cancel h5_2c.ne', Real.rpow_one,
    Real.mul_rpow hK₀.le (by positivity), ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ n)] at hp_root
  have hexp : 2 * c * (1 / (5 + 2 * c)) ≤ (2 : ℝ) / 7 + ε := by
    have hstep : 2 * c / (5 + 2 * c) ≤ (2 : ℝ) / 7 + δ := by rw [div_le_iff₀ h5_2c, hc]; nlinarith
    linarith [show 2 * c * (1 / (5 + 2 * c)) = 2 * c / (5 + 2 * c) by ring]
  exact le_trans hp_root (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity))

/-- **Conditional Crushing of the `4/13` Micro-Poche to `2/7 + ε`**:
under `MinimalFourTermExceptionStmt`, for every `ε > 0`, there exist `P_exc ≠ 0` and `C > 0`
such that every OPN parametrization with `P.α = 1`, `q₀ ∈ P.m.primeFactors`,
`P.m.factorization q₀ = 2`, `P.p ∣ σ 1 (q₀ ^ 4)`, `¬ q₀ ∣ P.p + 1`, and lying outside
`P_exc(g / q₀^4, -(g + 1) / q₀^5) = 0` satisfies `(P.p : ℝ) ≤ C * (n : ℝ) ^ (2 / 7 + ε)`. -/
theorem four_term_minimal_exception_e0_two_two_sevenths
    (hM4 : MinimalFourTermExceptionStmt) (ε : ℝ) (hε : 0 < ε) :
    ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ (n q₀ : ℕ) (P : OddPerfectParams n),
        P.α = 1 →
        q₀ ∈ P.m.primeFactors →
        P.m.factorization q₀ = 2 →
        P.p ∣ σ 1 (q₀ ^ 4) →
        ¬ q₀ ∣ P.p + 1 →
        let g : ℕ := σ 1 (q₀ ^ 4) / P.p
        MvPolynomial.aeval (fun i : Fin 2 ↦
          if i = 0 then (g : ℚ) / (q₀ : ℚ) ^ 4 else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 5) P_exc ≠ 0 →
        (P.p : ℝ) ≤ C * (n : ℝ) ^ ((2 : ℝ) / 7 + ε) := by
  set δ : ℝ := min (1 / 4 : ℝ) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε
  set c : ℝ := 1 + δ
  obtain ⟨P_exc, C₀, hP_ne0, hC₀_pos, hM4_bd⟩ := hM4 c (by linarith)
  refine ⟨P_exc, (32 * C₀ ^ 4 * (2 : ℝ) ^ (4 * c)) ^ (1 / (5 + 2 * c)), hP_ne0,
    by positivity, fun n q₀ P hα1 hq₀ he₀ hp_dvd hndvd hP_nz ↦ ?_⟩
  set g : ℕ := σ 1 (q₀ ^ 4) / P.p
  have hm_pos : 0 < P.m := m_pos_f4 P
  have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_odd : Odd q₀ :=
    odd_of_dvd_odd_f4 (odd_m_of_params_alpha_one_f4 P hα1) (Nat.dvd_of_mem_primeFactors hq₀)
  have hq₀3 : 3 ≤ q₀ := by have := hq₀_p.two_le; have := Nat.odd_iff.mp hq₀_odd; omega
  have hgp : g * P.p = σ 1 (q₀ ^ 4) := Nat.div_mul_cancel hp_dvd
  have hσ_pos : 0 < σ 1 (q₀ ^ 4) := by
    rw [sigma_one_prime_pow hq₀_p]
    exact Finset.sum_pos (fun j _ ↦ pow_pos hq₀_p.pos j) ⟨0, Finset.mem_range.mpr (by decide)⟩
  have hg_pos : 1 ≤ g := by rcases Nat.eq_zero_or_pos g with h0 | hp; (rw [h0, zero_mul] at hgp; omega); exact hp
  set x₀ : ℤ := ((q₀ ^ (2 * 2 + 1) : ℕ) : ℤ)
  set x₁ : ℤ := ((g * q₀ : ℕ) : ℤ)
  set x₂ : ℤ := -((g + 1 : ℕ) : ℤ)
  set x₃ : ℤ := -((g * (q₀ - 1) * (P.p + 1) : ℕ) : ℤ)
  have h4t := four_term_sigma_pivot_identity_and_coprime hq₀_p hq₀3 (by decide : 1 ≤ 2)
    hg_pos P.hp_prime hgp hndvd
  have haeval_eq :
      (fun i : Fin 2 ↦ if i = 0 then (x₁ : ℚ) / (x₀ : ℚ) else (x₂ : ℚ) / (x₀ : ℚ)) =
      (fun i : Fin 2 ↦
        if i = 0 then (g : ℚ) / (q₀ : ℚ) ^ 4 else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 5) := by
    funext i; have hq_ne : (q₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀_p.ne_zero
    split_ifs
    · dsimp only [x₀, x₁]; push_cast; field_simp [hq_ne]
    · dsimp only [x₀, x₂]; push_cast; ring
  have hbd := hM4_bd x₀ x₁ x₂ x₃ h4t.1 h4t.2.1 h4t.2.2.1 h4t.2.2.2.1
    h4t.2.2.2.2.2.1 h4t.2.2.2.2.1 h4t.2.2.2.2.2.2.1 h4t.2.2.2.2.2.2.2.1
    h4t.2.2.2.2.2.2.2.2 (haeval_eq ▸ hP_nz)
  have hrad_lt : radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) < (g + 1) * P.m := by
    simpa only [he₀, g, x₀, x₁, x₂, x₃] using
      (four_term_sigma_pivot_radical_cancellation P hα1 hq₀ (by rwa [he₀]) hndvd).2 he₀
  have hrad_le_2gm : (radical (x₀.natAbs * x₁.natAbs * x₂.natAbs * x₃.natAbs) : ℝ) ≤
      2 * (g : ℝ) * (P.m : ℝ) := by
    exact_mod_cast le_trans hrad_lt.le (Nat.mul_le_mul_right P.m (by omega : g + 1 ≤ 2 * g))
  have hq5_le : (q₀ : ℝ) ^ 5 ≤ C₀ * (2 * (g : ℝ) * (P.m : ℝ)) ^ c := by
    have hx0_le_max : (q₀ : ℝ) ^ 5 ≤
        (max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) : ℝ) := by
      have hnat : q₀ ^ 5 ≤ max (max x₀.natAbs x₁.natAbs) (max x₂.natAbs x₃.natAbs) := by
        have hx0_eq : x₀.natAbs = q₀ ^ 5 := by dsimp only [x₀]; exact Int.natAbs_natCast _
        rw [← hx0_eq]; exact le_trans (le_max_left _ _) (le_max_left _ _)
      exact_mod_cast hnat
    exact le_trans hx0_le_max (le_trans hbd (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le_2gm (by linarith)) hC₀_pos.le))
  have hn_nat : n = P.p * P.m ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P.p * P.m ^ 2
    rw [hα1, pow_one]
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (hn_nat ▸ Nat.mul_pos P.hp_prime.pos (pow_pos hm_pos 2) : 1 ≤ n)
  exact two_sevenths_rpow_elimination_f4 hδ_pos (min_le_left _ _) (min_le_right _ _) rfl hC₀_pos
    (Nat.cast_nonneg q₀) (Nat.one_le_cast.mpr hg_pos) (Nat.cast_pos.mpr P.hp_prime.pos)
    (Nat.cast_pos.mpr hm_pos) hn_ge1 (by exact_mod_cast hn_nat)
    (by exact_mod_cast (hgp ▸ sigma_four_lt_two_mul_pow_four_f4 hq₀_p hq₀3).le) hq5_le

/-- **Combined `4/13 + δ` Curve Dichotomy under `EffectiveABC` and `MinimalFourTermException`**:
for every `δ > 0`, there exist `P_exc ≠ 0` and `C > 0` such that every OPN either satisfies
`(nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ (4 / 13 + δ)` or lands on the fixed plane curve
`P_exc(g / q₀^4, -(g + 1) / q₀^5) = 0`. -/
theorem odd_perfect_largest_prime_four_thirteenths_of_abc_and_minimal_four_term
    (K : ℝ → ℝ) (hABC : EffectiveABCConjectureStmt K)
    (hM4 : MinimalFourTermExceptionStmt) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (P_exc : MvPolynomial (Fin 2) ℚ) (C : ℝ), P_exc ≠ 0 ∧ 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n : ℝ) ^ ((4 : ℝ) / 13 + δ) ∨
        (∃ P : OddPerfectParams n, ∃ q₀ ∈ P.m.primeFactors,
          nthLargestPrimeFactor n 1 = P.p ∧ P.α = 1 ∧
          P.m.factorization q₀ = 2 ∧ P.p ∣ σ 1 (q₀ ^ 4) ∧ ¬ q₀ ∣ P.p + 1 ∧
          let g : ℕ := σ 1 (q₀ ^ 4) / P.p
          MvPolynomial.aeval (fun i : Fin 2 ↦
            if i = 0 then (g : ℚ) / (q₀ : ℚ) ^ 4 else -((g + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 5)
            P_exc = 0) := by
  obtain ⟨C_iso, hCiso_pos, h_iso⟩ :=
    top_prime_four_thirteenths_zero_poly_residual_isolation K hABC 1 le_rfl δ hδ
  obtain ⟨P_exc, C_m4, hP_ne0, hCm4_pos, h_m4⟩ :=
    four_term_minimal_exception_e0_two_two_sevenths hM4 ((2 : ℝ) / 91) (by norm_num)
  set C : ℝ := max C_iso C_m4
  have hC_pos : 0 < C := lt_of_lt_of_le hCiso_pos (le_max_left _ _)
  refine ⟨P_exc, C, hP_ne0, hC_pos, fun n hodd hperf ↦ ?_⟩
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  rcases h_iso n hodd hperf with hbd | ⟨P, hP1, hα1, hres⟩
  · exact Or.inl (le_trans hbd (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hp_dvd_σm : P.p ∣ σ 1 (P.m ^ 2) := by
      rw [P.hsigma_m, hα1, pow_one]; exact ⟨P.s * P.u ^ 2, by ring⟩
    obtain ⟨q₀, hq₀_m, hp_dvd_q₀⟩ :=
      exists_primeFactor_dvd_sigma_sq_f4 (m_pos_f4 P) P.hp_prime hp_dvd_σm
    obtain ⟨he₀, _, _, _, hf0, _, _⟩ := hres q₀ hq₀_m hp_dvd_q₀
    have hp_dvd4 : P.p ∣ σ 1 (q₀ ^ 4) := by simpa only [he₀] using hp_dvd_q₀
    have hq₀_p : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀_m
    have hq₀_odd : Odd q₀ :=
      odd_of_dvd_odd_f4 (odd_m_of_params_alpha_one_f4 P hα1) (Nat.dvd_of_mem_primeFactors hq₀_m)
    have hndvd : ¬ q₀ ∣ P.p + 1 := fun hd ↦ by
      have hp4 := P.hp4; have hp2 := P.hp_prime.two_le
      have h2half : 2 * ((P.p + 1) / 2) = P.p + 1 := by omega
      have hq_ne2 : q₀ ≠ 2 := by obtain ⟨k, hk⟩ := hq₀_odd; omega
      have hq_half : q₀ ∣ (P.p + 1) / 2 :=
        ((Nat.coprime_primes hq₀_p Nat.prime_two).mpr hq_ne2).dvd_of_dvd_mul_left (h2half.symm ▸ hd)
      have := (hq₀_p.dvd_iff_one_le_factorization (by omega : (P.p + 1) / 2 ≠ 0)).mp hq_half
      omega
    by_cases hP_zero :
        MvPolynomial.aeval (fun i : Fin 2 ↦
          if i = 0 then ((σ 1 (q₀ ^ 4) / P.p : ℕ) : ℚ) / (q₀ : ℚ) ^ 4
          else -((σ 1 (q₀ ^ 4) / P.p + 1 : ℕ) : ℚ) / (q₀ : ℚ) ^ 5) P_exc = 0
    · exact Or.inr ⟨P, q₀, hq₀_m, hP1, hα1, he₀, hp_dvd4, hndvd, hP_zero⟩
    · left
      have h27 := h_m4 n q₀ P hα1 hq₀_m he₀ hp_dvd4 hndvd hP_zero
      rw [hP1]
      exact le_trans h27 (mul_le_mul (le_max_right C_iso C_m4)
        (Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith))
        (Real.rpow_nonneg (by positivity) _) hC_pos.le)

/-! ### Part 4 — Anti-Spoof & Concrete Witness Certificate -/

/-- **Concrete 4-Term Witness & Anti-Spoof Filter**:
certifies the concrete witness `q₀ = 5, e₀ = 2, σ 1 (5^4) = 781 = 11 * 71`,
Descartes's spoof (`¬ Nat.Prime 22021`), and Voight's signed spoof (`(-127 : ℤ) + 1 < 0`). -/
theorem descartes_and_voight_four_term_filter :
    (Nat.Prime 5 ∧ Nat.Prime 71 ∧ σ 1 (5 ^ 4) = 781 ∧ 11 * 71 = 781 ∧ ¬ (5 ∣ 71 + 1)) ∧
    ((5 : ℤ) ^ 5 + (11 * 5 : ℤ) + (-(12 : ℤ)) + (-(11 * 4 * 72 : ℤ)) = 0 ∧
      Nat.gcd ((5 : ℤ) ^ 5).natAbs
        (Nat.gcd ((11 * 5 : ℤ)).natAbs
          (Nat.gcd (-(12 : ℤ)).natAbs (-(11 * 4 * 72 : ℤ)).natAbs)) = 1 ∧
      (5 : ℤ) ^ 5 + (11 * 5 : ℤ) ≠ 0 ∧
      (5 : ℤ) ^ 5 + (-(12 : ℤ)) ≠ 0 ∧
      (5 : ℤ) ^ 5 + (-(11 * 4 * 72 : ℤ)) ≠ 0) ∧
    (IsSpoofPerfect descartesSpoof ∧ ¬ Nat.Prime 22021 ∧ 22021 = 19 ^ 2 * 61) ∧
    ((1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) =
        2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) + 1 < 0) := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hp71 : Nat.Prime 71 := by norm_num
  have hσ54 : σ 1 (5 ^ 4) = 781 := by
    rw [sigma_one_prime_pow hp5]; simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
  have hndvd5 : ¬ (5 ∣ 71 + 1) := by decide
  have hw := four_term_sigma_pivot_identity_and_coprime (q₀ := 5) (e₀ := 2) (g := 11) (p := 71)
    hp5 (by decide) (by decide) (by decide) hp71 (by rw [hσ54]) hndvd5
  dsimp only at hw
  rw [show ((5 ^ (2 * 2 + 1) : ℕ) : ℤ) = (5 : ℤ) ^ 5 by push_cast,
    show ((11 * 5 : ℕ) : ℤ) = (11 * 5 : ℤ) by push_cast,
    show -((11 + 1 : ℕ) : ℤ) = -(12 : ℤ) by norm_num,
    show -((11 * (5 - 1) * (71 + 1) : ℕ) : ℤ) = -(11 * 4 * 72 : ℤ) by norm_num] at hw
  exact ⟨⟨hp5, hp71, hσ54, by decide, hndvd5⟩,
    ⟨hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2⟩,
    ⟨descartesSpoof_isSpoofPerfect, by norm_num, by decide⟩,
    ⟨voight_spoof.1, by decide⟩⟩

end Strategy.Proofs
