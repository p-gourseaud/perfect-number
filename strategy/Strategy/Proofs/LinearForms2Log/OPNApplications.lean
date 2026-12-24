module

public import Strategy.Proofs.LinearForms2Log.TwistedLattice
public import Strategy.Proofs.AssemblyStatus
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional OPN Applications of `p`-adic 2-Logarithm Linear Forms (`LinearForms2Log`)

This module derives explicit, 100% unconditional bounds for odd perfect number (OPN)
obstructions directly from our unconditional Laurent (1994) / Bugeaud–Laurent (1996)
`p`-adic 2-logarithm stack (`AlgHeight`, `GaussValuation`, `ZeroEstimate`, `TwistedLattice`),
combined with the flat residual structures in `Strategy.Proofs.AssemblyStatus`.

## Contents

1. **Part 0 — Generic `p`-adic divisibility bridges** (`padic_pow_dvd_diff_bound`,
   `padic_pow_dvd_add_bound`): convert `p ^ k ∣ (a₁^b₁ c₂^b₂ ± a₂^b₂ c₁^b₁)` into an explicit
   unconditional upper bound on `k` via `laurentLowerBound`.
2. **Part 1 — Pell tower `q = 7` (and general split primes `p` in `ℤ[(1 + √(-3))/2]`)**:
   - `exists_sqrt_neg_three_padic`: Hensel lift of `X^2 + 3 = 0` in `ℤ_[p]` for any prime `p`
     with `p ∣ a^2 + 3` and `¬ p ∣ 2 * a` (in particular `p = 7, a = 2`).
   - `pell_tower_padic_unit_splitting` & `pell_tower_split_prime_ratio_not_unit`: exact `p`-adic
     splitting showing `π / π̄` (e.g. `p = 7, π = (5 + √(-3))/2`) has `‖π / π̄‖_p ∈ {p⁻¹, p}`,
     hence is **NOT** a `p`-adic unit (verifying the Probe 2 mechanism distinction!).
   - `pell_tower_q7_complex_distance`: exact Archimedean (complex) linear form identity
     `‖z / starRingEnd ℂ z - 1‖ = √3 / √(t · 7^b)` for `z = (2r + 1 + i√3)/2`.
   - `pell_tower_q7_pow_bound` & `pell_tower_q7_three_smooth_bound`: explicit unconditional
     `7`-adic 2-log bounds on `b` for genuine `7`-adic unit Pell-tower instances
     (`2r + 1 = a ^ u` and `2r + 1 = 3 ^ x · a ^ u`).
3. **Part 2 — Lock B (`ResLockBNot3`, `ResLockBAlphaGe17`)**:
   - Explicit unconditional `p`-adic 2-log bounds on `k = (α + 1)/2` and `k₀ = (α + 1)/6`
     for prime-power and 2-prime smooth factors in `p ^ k + 1 = 2 s_B y ^ 2` and
     `σ₁(p ^ (k - 1)) = s_A x ^ 2`, specialized directly to `ResLockBNot3` and
     `ResLockBAlphaGe17`.
4. **Part 3 — Lock C (`ω(d) = 3`, `e₀ ∈ {2, 3}`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`)**:
   - Coupled `ℓ`-adic valuation upper bounds on `v_ℓ(2 g (q₀ - 1) s v^2)` for every prime `ℓ ≠ q₀`
     and `q₀`-adic upper bounds on `2 e₀ + 1` when `v = r ^ e`, specialized directly to
     `ResLockCOmegaGe3G1` (`e₀ = 2`) and `ResLockCOmegaGe3GGt1` (`e₀ ∈ {2, 3}`).

Every theorem is strictly unconditional (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance`).
-/

public section

namespace Strategy.Proofs.LinearForms2Log

open ArithmeticFunction Assumptions
open scoped ArithmeticFunction.sigma

/-! ### Part 0 — Generic `p`-adic Divisibility Bridges -/

/-- If `p ^ k` divides the nonzero integer `a₁^b₁ c₂^b₂ - a₂^b₂ c₁^b₁` with `p ∤ a₁ c₁ a₂ c₂`,
then `k ≤ -log(laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂) / log p`. -/
theorem padic_pow_dvd_diff_bound (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ k : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂)
    (hdvd : p ^ k ∣ ((a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁).natAbs) :
    (k : ℝ) ≤ -Real.log (laurentLowerBound p (max a₁ c₁) (max a₂ c₂) b₁ b₂) / Real.log (p : ℝ) := by
  set D : ℤ := (a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁
  have hDne : D ≠ 0 := by
    intro h0
    apply hne
    have hq : (a₁ : ℚ) ^ b₁ * (c₂ : ℚ) ^ b₂ = (a₂ : ℚ) ^ b₂ * (c₁ : ℚ) ^ b₁ := by
      have : (D : ℚ) = 0 := by exact_mod_cast h0
      simp only [D, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at this
      linarith
    rw [div_pow, div_pow,
      div_eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₁.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc₂.ne'))]
    exact hq
  have hfin : FiniteMultiplicity p D.natAbs :=
    Nat.finiteMultiplicity_iff.mpr ⟨hp.out.ne_one, Int.natAbs_pos.mpr hDne⟩
  have hk_le : k ≤ multiplicity p D.natAbs := hfin.le_multiplicity_of_pow_dvd hdvd
  have hk_r : (k : ℝ) ≤ (multiplicity p D.natAbs : ℝ) := by exact_mod_cast hk_le
  exact hk_r.trans (padic_pow_diff_valuation_upper p ha₁ hc₁ ha₂ hc₂ hb₁ hb₂ hpa₁ hpc₁ hpa₂ hpc₂ hne)

/-- If `p ^ k` divides `a₁^b₁ c₂^b₂ + a₂^b₂ c₁^b₁` with `p ∤ a₁ c₁ a₂ c₂` and
`(a₁/c₁)^b₁ ≠ (a₂/c₂)^b₂`, squaring via `(A + B)(A - B) = A^2 - B^2` gives
`k ≤ -log(laurentLowerBound p (max a₁ c₁) (max a₂ c₂) (2 * b₁) (2 * b₂)) / log p`. -/
theorem padic_pow_dvd_add_bound (p : ℕ) [hp : Fact p.Prime]
    {a₁ c₁ a₂ c₂ b₁ b₂ k : ℕ}
    (ha₁ : 0 < a₁) (hc₁ : 0 < c₁) (ha₂ : 0 < a₂) (hc₂ : 0 < c₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hpa₁ : ¬ p ∣ a₁) (hpc₁ : ¬ p ∣ c₁) (hpa₂ : ¬ p ∣ a₂) (hpc₂ : ¬ p ∣ c₂)
    (hne : ((a₁ : ℚ) / c₁) ^ b₁ ≠ ((a₂ : ℚ) / c₂) ^ b₂)
    (hdvd : p ^ k ∣ a₁ ^ b₁ * c₂ ^ b₂ + a₂ ^ b₂ * c₁ ^ b₁) :
    (k : ℝ) ≤
      -Real.log (laurentLowerBound p (max a₁ c₁) (max a₂ c₂) (2 * b₁) (2 * b₂)) /
        Real.log (p : ℝ) := by
  have hne2 : ((a₁ : ℚ) / c₁) ^ (2 * b₁) ≠ ((a₂ : ℚ) / c₂) ^ (2 * b₂) := by
    intro heq
    apply hne
    set x : ℚ := ((a₁ : ℚ) / c₁) ^ b₁
    set y : ℚ := ((a₂ : ℚ) / c₂) ^ b₂
    have hx : 0 < x := pow_pos (div_pos (Nat.cast_pos.mpr ha₁) (Nat.cast_pos.mpr hc₁)) _
    have hy : 0 < y := pow_pos (div_pos (Nat.cast_pos.mpr ha₂) (Nat.cast_pos.mpr hc₂)) _
    have hsq : x ^ 2 = y ^ 2 := by
      dsimp only [x, y]
      rw [← pow_mul, ← pow_mul, mul_comm b₁ 2, mul_comm b₂ 2]
      exact heq
    have hmul : (x - y) * (x + y) = 0 := by nlinarith
    rcases mul_eq_zero.mp hmul with hxy | hxy
    · linarith
    · linarith
  have hdvd_diff :
      p ^ k ∣ ((a₁ : ℤ) ^ (2 * b₁) * (c₂ : ℤ) ^ (2 * b₂) -
        (a₂ : ℤ) ^ (2 * b₂) * (c₁ : ℤ) ^ (2 * b₁)).natAbs := by
    refine hdvd.trans ?_
    rw [← Int.natCast_dvd]
    refine ⟨(a₁ : ℤ) ^ b₁ * (c₂ : ℤ) ^ b₂ - (a₂ : ℤ) ^ b₂ * (c₁ : ℤ) ^ b₁, ?_⟩
    push_cast
    rw [mul_comm 2 b₁, mul_comm 2 b₂, pow_mul, pow_mul, pow_mul, pow_mul]
    ring
  exact padic_pow_dvd_diff_bound p ha₁ hc₁ ha₂ hc₂ (by omega) (by omega)
    hpa₁ hpc₁ hpa₂ hpc₂ hne2 hdvd_diff

/-! ### Part 1 — Pell Tower `q = 7` (and General Split Primes in `ℤ[(1 + √(-3))/2]`)

**Crucial Mathematical Distinction (Probe 2 Mechanism Catch)**:
In `ℤ[(1 + √(-3))/2]`, `7 = π · π̄` splits (`π = (5 + √(-3))/2`). At the `7`-adic completion
`√(-3) ∈ ℚ_[7]` (`θ ≡ 2 (mod 7)`), `v_7(π) = 1` and `v_7(π̄) = 0`, so `v_7(π / π̄) = ±1 ≠ 0`
(`π / π̄` is **NOT** a `7`-adic unit!). Therefore:
- The exponential linear form `|(α/ᾱ)(π/π̄)^b - 1| = √3 / √(t · 7^b)` lives at the **Archimedean
  (complex)** place (2-log complex for `t ∈ {1, 3}`, 3-log for general `t`), NOT at the `7`-adic
  place (`Padic.log` must NOT be applied to `π / π̄` at `p = 7`).
- Conversely, our unconditional `7`-adic 2-log theorem DOES apply cleanly to genuine `7`-adic
  **unit** Pell-tower regimes such as `2r + 1 = a ^ u` and `2r + 1 = 3 ^ x · a ^ u`.
-/

/-- Hensel lift of `X ^ 2 + 3 = 0` in `ℤ_[p]` for any prime `p` admitting `a : ℕ` with
`p ∣ a ^ 2 + 3` and `¬ p ∣ 2 * a` (in particular `p = 7, a = 2`, or any prime `p ≡ 1 (mod 3)`).
Yields `θ ∈ ℚ_[p]` with `θ ^ 2 = -3`, `‖θ‖_p = 1`, and `‖θ - a‖_p < 1`. -/
theorem exists_sqrt_neg_three_padic (p : ℕ) [hp : Fact p.Prime]
    {a : ℕ} (hdvd : p ∣ a ^ 2 + 3) (hndvd : ¬ p ∣ 2 * a) :
    ∃ θ : ℚ_[p], θ ^ 2 = -3 ∧ ‖θ‖ = 1 ∧ ‖θ - (a : ℚ_[p])‖ < 1 := by
  let F : Polynomial ℤ_[p] := Polynomial.X ^ 2 + Polynomial.C 3
  let a_z : ℤ_[p] := (a : ℤ_[p])
  have hFa : F.aeval a_z = ((a ^ 2 + 3 : ℕ) : ℤ_[p]) := by
    simp only [F, a_z, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have hF'a : F.derivative.aeval a_z = ((2 * a : ℕ) : ℤ_[p]) := by
    simp only [F, a_z, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_pow, _root_.map_zero, _root_.map_one,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hnorm_Fa_lt : ‖F.aeval a_z‖ < 1 := by
    rw [hFa]
    change ‖((a ^ 2 + 3 : ℕ) : ℚ_[p])‖ < 1
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.cast_mul, norm_mul, Padic.norm_p]
    have hk_le : ‖(k : ℚ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] k
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hinv : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    calc
      (p : ℝ)⁻¹ * ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hk_le (by positivity)
      _ = (p : ℝ)⁻¹ := mul_one _
      _ < 1 := hinv
  have hnorm_F'a : ‖F.derivative.aeval a_z‖ = 1 := by
    rw [hF'a]
    change ‖((2 * a : ℕ) : ℚ_[p])‖ = 1
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hndvd)
  have hhensel : ‖F.aeval a_z‖ < ‖F.derivative.aeval a_z‖ ^ 2 := by
    rw [hnorm_F'a, one_pow]
    exact hnorm_Fa_lt
  obtain ⟨z, hz0, hz_dist, _, _⟩ := hensels_lemma hhensel
  have hdist : ‖(z : ℚ_[p]) - (a : ℚ_[p])‖ < 1 := by
    rw [hnorm_F'a] at hz_dist
    change ‖((z - a_z : ℤ_[p]) : ℚ_[p])‖ < 1 at hz_dist
    simpa only [a_z, PadicInt.coe_sub, PadicInt.coe_natCast] using hz_dist
  refine ⟨(z : ℚ_[p]), ?_, ?_, hdist⟩
  · have hzz : z ^ 2 + 3 = 0 := by
      simpa only [F, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Algebra.algebraMap_self, RingHom.id_apply] using hz0
    have hq := congrArg (algebraMap ℤ_[p] ℚ_[p]) hzz
    simp only [map_add, map_pow, map_ofNat, _root_.map_zero] at hq
    change (z : ℚ_[p]) ^ 2 + 3 = 0 at hq
    linear_combination hq
  · have hpa : ¬ p ∣ a := fun h ↦ hndvd (dvd_mul_of_dvd_right h 2)
    have hnorm_a : ‖(a : ℚ_[p])‖ = 1 :=
      Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hpa)
    have heq_add : (z : ℚ_[p]) = (a : ℚ_[p]) + ((z : ℚ_[p]) - (a : ℚ_[p])) := by ring
    rw [heq_add, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnorm_a]; exact hdist.ne')]
    rw [hnorm_a]
    exact max_eq_left hdist.le

/-- Exact `p`-adic unit/valuation splitting for `(2r + 1)^2 + 3 = 4 * t * p ^ b` at any odd
prime `p` where `√(-3) ∈ ℚ_[p]`: one of `(2r + 1) ± θ` is a `p`-adic unit (`‖·‖_p = 1`) and
the other carries the full `p`-adic norm `‖t‖_p · p ^ (-b)`. -/
theorem pell_tower_padic_unit_splitting (p : ℕ) [hp : Fact p.Prime]
    (hp2 : ¬ p ∣ 2) {r t b : ℕ}
    (heq : (2 * r + 1) ^ 2 + 3 = 4 * t * p ^ b)
    {θ : ℚ_[p]} (hθ2 : θ ^ 2 = -3) (hθ_norm : ‖θ‖ = 1) :
    (‖((2 * r + 1 : ℕ) : ℚ_[p]) + θ‖ = 1 ∧
      ‖((2 * r + 1 : ℕ) : ℚ_[p]) - θ‖ = ‖(t : ℚ_[p])‖ * (p : ℝ)⁻¹ ^ b) ∨
    (‖((2 * r + 1 : ℕ) : ℚ_[p]) - θ‖ = 1 ∧
      ‖((2 * r + 1 : ℕ) : ℚ_[p]) + θ‖ = ‖(t : ℚ_[p])‖ * (p : ℝ)⁻¹ ^ b) := by
  set x : ℚ_[p] := ((2 * r + 1 : ℕ) : ℚ_[p])
  have hx_le : ‖x‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℚ_[p] _
  have hplus_le : ‖x + θ‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max x θ).trans (max_le hx_le hθ_norm.le)
  have hminus_le : ‖x - θ‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-θ)).trans
      (max_le hx_le (by rw [norm_neg]; exact hθ_norm.le))
  have hprod_eq : (x + θ) * (x - θ) = 4 * (t : ℚ_[p]) * (p : ℚ_[p]) ^ b := by
    have hsq : x ^ 2 + 3 = 4 * (t : ℚ_[p]) * (p : ℚ_[p]) ^ b := by
      have hcast : (((2 * r + 1) ^ 2 + 3 : ℕ) : ℚ_[p]) = ((4 * t * p ^ b : ℕ) : ℚ_[p]) := by
        exact_mod_cast heq
      simpa only [x, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using hcast
    calc
      (x + θ) * (x - θ) = x ^ 2 - θ ^ 2 := by ring
      _ = x ^ 2 + 3 := by rw [hθ2]; ring
      _ = 4 * (t : ℚ_[p]) * (p : ℚ_[p]) ^ b := hsq
  have h2_norm : ‖(2 : ℚ_[p])‖ = 1 := by
    change ‖((2 : ℕ) : ℚ_[p])‖ = 1
    exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hp2)
  have hnorm_prod : ‖x + θ‖ * ‖x - θ‖ = ‖(t : ℚ_[p])‖ * (p : ℝ)⁻¹ ^ b := by
    rw [← norm_mul, hprod_eq, norm_mul, norm_mul, norm_pow]
    have h4 : ‖(4 : ℚ_[p])‖ = 1 := by
      have : (4 : ℚ_[p]) = 2 * 2 := by norm_num
      rw [this, norm_mul, h2_norm, one_mul]
    rw [h4, Padic.norm_p, one_mul]
  have hnot_both_lt : ¬ (‖x + θ‖ < 1 ∧ ‖x - θ‖ < 1) := by
    rintro ⟨h1, h2⟩
    have hdiff : (x + θ) + -(x - θ) = 2 * θ := by ring
    have h2θ_lt : ‖2 * θ‖ < 1 := by
      rw [← hdiff]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt h1 (by rw [norm_neg]; exact h2))
    rw [norm_mul, h2_norm, hθ_norm, one_mul] at h2θ_lt
    exact lt_irrefl 1 h2θ_lt
  by_cases h1 : ‖x + θ‖ = 1
  · left
    refine ⟨h1, ?_⟩
    rw [h1, one_mul] at hnorm_prod
    exact hnorm_prod
  · right
    have h1lt : ‖x + θ‖ < 1 := lt_of_le_of_ne hplus_le h1
    have h2 : ‖x - θ‖ = 1 := by
      by_contra h2ne
      exact hnot_both_lt ⟨h1lt, lt_of_le_of_ne hminus_le h2ne⟩
    refine ⟨h2, ?_⟩
    rw [h2, mul_one] at hnorm_prod
    exact hnorm_prod

/-- **Probe 2 Mechanism Verification**: for any odd prime `p` splitting as
`((2r + 1) + θ)/2 · ((2r + 1) - θ)/2 = p` in `ℚ_[p]` (in particular `p = 7, r = 2`,
`π = (5 + √(-3))/2`), `‖π / π̄‖_p ∈ {p⁻¹, p}`, hence `π / π̄` is **NOT** a `p`-adic unit
(so `Padic.log` does NOT apply to `π / π̄` at `p`). -/
theorem pell_tower_split_prime_ratio_not_unit (p : ℕ) [hp : Fact p.Prime]
    (hp2 : ¬ p ∣ 2) {r : ℕ} (heq : (2 * r + 1) ^ 2 + 3 = 4 * p)
    {θ : ℚ_[p]} (hθ2 : θ ^ 2 = -3) (hθ_norm : ‖θ‖ = 1) :
    let pi : ℚ_[p] := (((2 * r + 1 : ℕ) : ℚ_[p]) + θ) / 2
    let piBar : ℚ_[p] := (((2 * r + 1 : ℕ) : ℚ_[p]) - θ) / 2
    (‖pi / piBar‖ = (p : ℝ)⁻¹ ∨ ‖pi / piBar‖ = (p : ℝ)) ∧ ‖pi / piBar‖ ≠ 1 := by
  have heq1 : (2 * r + 1) ^ 2 + 3 = 4 * 1 * p ^ 1 := by simpa using heq
  have hsplit := pell_tower_padic_unit_splitting p hp2 heq1 hθ2 hθ_norm
  have h2ne : (2 : ℚ_[p]) ≠ 0 := by
    intro h0
    have hnorm0 : ‖(2 : ℚ_[p])‖ = 0 := by rw [h0, norm_zero]
    have hnorm1 : ‖(2 : ℚ_[p])‖ = 1 := by
      change ‖((2 : ℕ) : ℚ_[p])‖ = 1
      exact Padic.norm_natCast_eq_one_iff.mpr (hp.out.coprime_iff_not_dvd.mpr hp2)
    linarith
  have hdiv_eq :
      ((((2 * r + 1 : ℕ) : ℚ_[p]) + θ) / 2) / ((((2 * r + 1 : ℕ) : ℚ_[p]) - θ) / 2) =
        (((2 * r + 1 : ℕ) : ℚ_[p]) + θ) / (((2 * r + 1 : ℕ) : ℚ_[p]) - θ) :=
    div_div_div_cancel_right₀ h2ne _ _
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  simp only [Nat.cast_one, norm_one, one_mul, pow_one] at hsplit
  dsimp only
  rw [hdiv_eq, norm_div]
  rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨Or.inr ?_, ?_⟩
    · rw [h1, h2, one_div, inv_inv]
    · rw [h1, h2, one_div, inv_inv]; exact hp1.ne'
  · refine ⟨Or.inl ?_, ?_⟩
    · rw [h1, h2, div_one]
    · rw [h1, h2, div_one]; exact (inv_lt_one_of_one_lt₀ hp1).ne

/-- **Exact Archimedean (Complex) Linear Form for Pell Tower `q = 7`**:
for `(2r + 1)^2 + 3 = 4 t · 7 ^ b` (`t > 0`) and `z = ((2r + 1) + i√3) / 2 ∈ ℂ`,
`‖z / starRingEnd ℂ z - 1‖ = √3 / √(t · 7 ^ b)`. -/
theorem pell_tower_q7_complex_distance {r t b : ℕ} (ht : 0 < t)
    (heq : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ b) :
    let z : ℂ := (((2 * r + 1 : ℕ) : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
    ‖z / starRingEnd ℂ z - 1‖ = Real.sqrt 3 / Real.sqrt ((t : ℝ) * (7 : ℝ) ^ b) := by
  dsimp only
  set a : ℝ := ((2 * r + 1 : ℕ) : ℝ)
  set z : ℂ := ((a : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2
  have hz_eq : (((2 * r + 1 : ℕ) : ℂ) + Complex.I * ((Real.sqrt 3 : ℝ) : ℂ)) / 2 = z := by
    simp [z, a]
  rw [hz_eq]
  have hre : z.re = a / 2 := by simp [z]
  have him : z.im = Real.sqrt 3 / 2 := by simp [z]
  have hnormSq : Complex.normSq z = (t : ℝ) * (7 : ℝ) ^ b := by
    rw [Complex.normSq_apply, hre, him]
    have hcast : a ^ 2 + 3 = 4 * (t : ℝ) * (7 : ℝ) ^ b := by
      have : (((2 * r + 1) ^ 2 + 3 : ℕ) : ℝ) = ((4 * t * 7 ^ b : ℕ) : ℝ) := by exact_mod_cast heq
      simpa only [a, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] using this
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc
      a / 2 * (a / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)
        = (a ^ 2 + Real.sqrt 3 * Real.sqrt 3) / 4 := by ring
      _ = (a ^ 2 + 3) / 4 := by rw [hsq3]
      _ = (4 * (t : ℝ) * (7 : ℝ) ^ b) / 4 := by rw [hcast]
      _ = (t : ℝ) * (7 : ℝ) ^ b := by ring
  have hnorm_z : ‖z‖ = Real.sqrt ((t : ℝ) * (7 : ℝ) ^ b) := by
    rw [Complex.norm_def, hnormSq]
  have hnorm_conj : ‖starRingEnd ℂ z‖ = Real.sqrt ((t : ℝ) * (7 : ℝ) ^ b) := by
    rw [Complex.norm_conj, hnorm_z]
  have hconj_ne : starRingEnd ℂ z ≠ 0 := by
    intro h0
    have hnorm0 : ‖starRingEnd ℂ z‖ = 0 := by rw [h0, norm_zero]
    rw [hnorm_conj] at hnorm0
    have hpos : 0 < Real.sqrt ((t : ℝ) * (7 : ℝ) ^ b) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hsub : z - starRingEnd ℂ z = Complex.I * ((Real.sqrt 3 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [hre]
    · simp [him]
  rw [div_sub_one hconj_ne, norm_div, hsub, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 3), hnorm_conj]

/-- **Unconditional `7`-adic 2-Log Bound for Pure-Power Pell-Tower Solutions**:
if `(2r + 1)^2 + 3 = 4 t · 7 ^ b` (`1 ≤ b`) and `2r + 1 = a ^ u` (`a, u > 0`), then `7 ∤ a`,
`a ^ (2 u) ≠ 3`, and unconditionally:
`b ≤ -log(laurentLowerBound 7 a 3 (4 * u) 2) / log 7`. -/
theorem pell_tower_q7_pow_bound {r t b a u : ℕ}
    (hb : 1 ≤ b) (ha : 0 < a) (hu : 0 < u)
    (heq : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ b)
    (hpow : 2 * r + 1 = a ^ u) :
    (b : ℝ) ≤ -Real.log (laurentLowerBound 7 a 3 (4 * u) 2) / Real.log 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hdvd : 7 ^ b ∣ a ^ (2 * u) * 1 ^ 1 + 3 ^ 1 * 1 ^ (2 * u) := by
    refine ⟨4 * t, ?_⟩
    simp only [one_pow, pow_one, mul_one]
    rw [mul_comm 2 u, pow_mul, ← hpow, heq]
    ring
  have h7a : ¬ 7 ∣ a := by
    intro h7
    have h7pow : 7 ∣ a ^ (2 * u) := dvd_pow h7 (by omega)
    have h7sum : 7 ∣ a ^ (2 * u) + 3 := by
      have : 7 ∣ 7 ^ b := dvd_pow_self 7 (by omega)
      simpa only [one_pow, mul_one, pow_one] using this.trans hdvd
    have h73 : 7 ∣ 3 := (Nat.dvd_add_right h7pow).mp h7sum
    omega
  have hne : ((a : ℚ) / (1 : ℕ)) ^ (2 * u) ≠ ((3 : ℚ) / (1 : ℕ)) ^ 1 := by
    intro h
    have hnat : (a ^ u) ^ 2 = 3 := by
      have hq : ((a ^ u : ℕ) : ℚ) ^ 2 = (3 : ℚ) := by
        simpa only [Nat.cast_one, div_one, pow_one, mul_comm 2 u, pow_mul, Nat.cast_pow] using h
      exact_mod_cast hq
    rcases le_or_gt (a ^ u) 1 with hle | hgt
    · nlinarith
    · nlinarith
  have hbound := padic_pow_dvd_add_bound 7 ha (by decide : 0 < 1) (by decide : 0 < 3)
    (by decide : 0 < 1) (by omega : 0 < 2 * u) (by decide : 0 < 1)
    h7a (by decide) (by decide) (by decide) hne hdvd
  have hmax1 : max a 1 = a := Nat.max_eq_left ha
  have hmax2 : max 3 1 = 3 := by decide
  have h4u : 2 * (2 * u) = 4 * u := by ring
  simpa only [hmax1, hmax2, h4u, mul_one, Nat.cast_ofNat] using hbound

/-- **Unconditional `7`-adic 2-Log Bound for `{3, a}`-Smooth Pell-Tower Solutions**:
if `(2r + 1)^2 + 3 = 4 t · 7 ^ b` (`1 ≤ b`) and `2r + 1 = 3 ^ x · a ^ u` (`x, u ≥ 1`, `a > 0`),
then `7 ^ b ∣ 3 ^ (2x - 1) · a ^ (2u) + 1`, `7 ∤ a`, and unconditionally:
`b ≤ -log(laurentLowerBound 7 3 a (2 * (2 * x - 1)) (4 * u)) / log 7`. -/
theorem pell_tower_q7_three_smooth_bound {r t b a x u : ℕ}
    (hb : 1 ≤ b) (ha : 0 < a) (hx : 1 ≤ x) (hu : 1 ≤ u)
    (heq : (2 * r + 1) ^ 2 + 3 = 4 * t * 7 ^ b)
    (hsmooth : 2 * r + 1 = 3 ^ x * a ^ u) :
    (b : ℝ) ≤
      -Real.log (laurentLowerBound 7 3 a (2 * (2 * x - 1)) (4 * u)) / Real.log 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hfac : 3 * (3 ^ (2 * x - 1) * a ^ (2 * u) + 1) = 4 * t * 7 ^ b := by
    have h2x : 2 * x = (2 * x - 1) + 1 := by omega
    calc
      3 * (3 ^ (2 * x - 1) * a ^ (2 * u) + 1)
        = 3 ^ ((2 * x - 1) + 1) * a ^ (2 * u) + 3 := by rw [pow_succ]; ring
      _ = 3 ^ (2 * x) * a ^ (2 * u) + 3 := by rw [← h2x]
      _ = (3 ^ x * a ^ u) ^ 2 + 3 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm x 2, mul_comm u 2]
      _ = (2 * r + 1) ^ 2 + 3 := by rw [hsmooth]
      _ = 4 * t * 7 ^ b := heq
  have hdvd : 7 ^ b ∣ 3 ^ (2 * x - 1) * a ^ (2 * u) + 1 ^ (2 * u) * 1 ^ (2 * x - 1) := by
    have hcop : Nat.Coprime (7 ^ b) 3 := (by decide : Nat.Coprime 7 3).pow_left b
    have h7prod : 7 ^ b ∣ 3 * (3 ^ (2 * x - 1) * a ^ (2 * u) + 1) := ⟨4 * t, by linarith⟩
    simpa only [one_pow, mul_one] using hcop.dvd_of_dvd_mul_left h7prod
  have h7a : ¬ 7 ∣ a := by
    intro h7
    have h7pow : 7 ∣ 3 ^ (2 * x - 1) * a ^ (2 * u) :=
      dvd_mul_of_dvd_right (dvd_pow h7 (by omega)) _
    have h7sum : 7 ∣ 3 ^ (2 * x - 1) * a ^ (2 * u) + 1 := by
      have : 7 ∣ 7 ^ b := dvd_pow_self 7 (by omega)
      simpa only [one_pow, mul_one] using this.trans hdvd
    have h71 : 7 ∣ 1 := (Nat.dvd_add_right h7pow).mp h7sum
    omega
  have hne : ((3 : ℚ) / (1 : ℕ)) ^ (2 * x - 1) ≠ (((1 : ℕ) : ℚ) / a) ^ (2 * u) := by
    intro h
    have hnat : 3 ^ (2 * x - 1) * a ^ (2 * u) = 1 := by
      have ha_ne : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
      have hq : (3 : ℚ) ^ (2 * x - 1) * (a : ℚ) ^ (2 * u) = 1 := by
        simp only [Nat.cast_one, div_one, one_div, inv_pow] at h
        rw [h, inv_mul_cancel₀ (pow_ne_zero _ ha_ne)]
      exact_mod_cast hq
    have hge3 : 3 ≤ 3 ^ (2 * x - 1) * a ^ (2 * u) := by
      have h3 : 3 ≤ 3 ^ (2 * x - 1) := by
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (2 * x - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have ha1 : 1 ≤ a ^ (2 * u) := Nat.one_le_pow _ _ ha
      exact h3.trans (Nat.le_mul_of_pos_right _ ha1)
    omega
  have hbound := padic_pow_dvd_add_bound 7 (by decide : 0 < 3) (by decide : 0 < 1)
    (by decide : 0 < 1) ha (by omega : 0 < 2 * x - 1) (by omega : 0 < 2 * u)
    (by decide) (by decide) (by decide) h7a hne hdvd
  have hmax1 : max 3 1 = 3 := by decide
  have hmax2 : max 1 a = a := Nat.max_eq_right ha
  have h4u : 2 * (2 * u) = 4 * u := by ring
  simpa only [hmax1, hmax2, h4u, Nat.cast_ofNat] using hbound

/-! ### Part 2 — Lock B (`ResLockBNot3`, `ResLockBAlphaGe17`) -/

/-- **Unconditional Lock B `s_B` Prime-Power Bound**:
for any prime `p` and `p ^ k + 1 = 2 * sB * (q ^ e) ^ 2` (`k, sB, q, e > 0`),
`p ∤ 2 sB` and `p ∤ q` hold automatically, and unconditionally:
`k ≤ -log(laurentLowerBound p (2 * sB) q 1 (2 * e)) / log p`. -/
theorem lockB_sB_prime_pow_bound {p k sB q e : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hsB : 0 < sB) (hq : 0 < q) (he : 0 < e)
    (heq : p ^ k + 1 = 2 * sB * (q ^ e) ^ 2) :
    (k : ℝ) ≤ -Real.log (laurentLowerBound p (2 * sB) q 1 (2 * e)) / Real.log (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiff : (((2 * sB : ℕ) : ℤ) ^ 1 * (q : ℤ) ^ (2 * e) - ((1 : ℕ) : ℤ) ^ (2 * e) * ((1 : ℕ) : ℤ) ^ 1) =
      ((p ^ k : ℕ) : ℤ) := by
    have hz : ((p ^ k + 1 : ℕ) : ℤ) = ((2 * sB * (q ^ e) ^ 2 : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at hz ⊢
    rw [mul_comm 2 e, pow_mul]
    simp only [pow_one, one_pow, mul_one]
    linarith
  have hdvd : p ^ k ∣ (((2 * sB : ℕ) : ℤ) ^ 1 * (q : ℤ) ^ (2 * e) -
      ((1 : ℕ) : ℤ) ^ (2 * e) * ((1 : ℕ) : ℤ) ^ 1).natAbs := by
    rw [hdiff, Int.natAbs_natCast]
  have hp_sB : ¬ p ∣ 2 * sB := by
    intro h
    have h1 : p ∣ p ^ k + 1 := by rw [heq]; exact dvd_mul_of_dvd_left h _
    have h2 : p ∣ p ^ k := dvd_pow_self p hk.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hp_q : ¬ p ∣ q := by
    intro h
    have h1 : p ∣ p ^ k + 1 := by
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_pow h he.ne') (by decide)) _
    have h2 : p ∣ p ^ k := dvd_pow_self p hk.ne'
    exact hp.not_dvd_one ((Nat.dvd_add_right h2).mp h1)
  have hne : (((2 * sB : ℕ) : ℚ) / (1 : ℕ)) ^ 1 ≠ (((1 : ℕ) : ℚ) / q) ^ (2 * e) := by
    intro h
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hmul1 : ((2 * sB : ℕ) : ℚ) * (q : ℚ) ^ (2 * e) = 1 := by
      simp only [Nat.cast_one, div_one, pow_one, one_div, inv_pow] at h
      rw [h, inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
    have hnat : 2 * sB * (q ^ e) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm e 2]
      exact_mod_cast hmul1
    have hpk0 : p ^ k = 0 := by omega
    exact (pow_pos hp.pos k).ne' hpk0
  have hbound := padic_pow_dvd_diff_bound p (by omega : 0 < 2 * sB) (by decide : 0 < 1)
    (by decide : 0 < 1) hq (by decide : 0 < 1) (by omega : 0 < 2 * e)
    hp_sB (by intro h; exact hp.not_dvd_one h) (by intro h; exact hp.not_dvd_one h) hp_q hne hdvd
  have hmax1 : max (2 * sB) 1 = 2 * sB := Nat.max_eq_left (by omega)
  have hmax2 : max 1 q = q := Nat.max_eq_right hq
  simpa only [hmax1, hmax2] using hbound

/-- **Unconditional Lock B 2-Prime Smooth `p ^ k + 1 = q₁ ^ e₁ * q₂ ^ e₂` Bound**:
for any prime `p` and `p ^ k + 1 = q₁ ^ e₁ * q₂ ^ e₂` (`k, q₁, q₂, e₁, e₂ > 0`),
unconditionally `k ≤ -log(laurentLowerBound p q₁ q₂ e₁ e₂) / log p`. -/
theorem lockB_sB_two_prime_smooth_bound {p k q₁ q₂ e₁ e₂ : ℕ}
    (hp : p.Prime) (hk : 0 < k) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (heq : p ^ k + 1 = q₁ ^ e₁ * q₂ ^ e₂) :
    (k : ℝ) ≤ -Real.log (laurentLowerBound p q₁ q₂ e₁ e₂) / Real.log (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdiff : ((q₁ : ℤ) ^ e₁ * (q₂ : ℤ) ^ e₂ - ((1 : ℕ) : ℤ) ^ e₂ * ((1 : ℕ) : ℤ) ^ e₁) =
      ((p ^ k : ℕ) : ℤ) := by
    have hz : ((p ^ k + 1 : ℕ) : ℤ) = ((q₁ ^ e₁ * q₂ ^ e₂ : ℕ) : ℤ) := by exact_mod_cast heq
    push_cast at hz ⊢
    simp only [one_pow, mul_one]
    linarith
  have hdvd : p ^ k ∣ ((q₁ : ℤ) ^ e₁ * (q₂ : ℤ) ^ e₂ -
      ((1 : ℕ) : ℤ) ^ e₂ * ((1 : ℕ) : ℤ) ^ e₁).natAbs := by
    rw [hdiff, Int.natAbs_natCast]
  have hp_q₁ : ¬ p ∣ q₁ := by
    intro h
    have h1 : p ∣ p ^ k + 1 := by rw [heq]; exact dvd_mul_of_dvd_left (dvd_pow h he₁.ne') _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hk.ne')).mp h1)
  have hp_q₂ : ¬ p ∣ q₂ := by
    intro h
    have h1 : p ∣ p ^ k + 1 := by rw [heq]; exact dvd_mul_of_dvd_right (dvd_pow h he₂.ne') _
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p hk.ne')).mp h1)
  have hne : ((q₁ : ℚ) / (1 : ℕ)) ^ e₁ ≠ (((1 : ℕ) : ℚ) / q₂) ^ e₂ := by
    intro h
    have hq₂_ne : (q₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq₂.ne'
    have hmul1 : (q₁ : ℚ) ^ e₁ * (q₂ : ℚ) ^ e₂ = 1 := by
      simp only [Nat.cast_one, div_one, one_div, inv_pow] at h
      rw [h, inv_mul_cancel₀ (pow_ne_zero _ hq₂_ne)]
    have hnat : q₁ ^ e₁ * q₂ ^ e₂ = 1 := by exact_mod_cast hmul1
    have hpk0 : p ^ k = 0 := by omega
    exact (pow_pos hp.pos k).ne' hpk0
  have hbound := padic_pow_dvd_diff_bound p hq₁ (by decide : 0 < 1) (by decide : 0 < 1) hq₂
    he₁ he₂ hp_q₁ (by intro h; exact hp.not_dvd_one h) (by intro h; exact hp.not_dvd_one h) hp_q₂
    hne hdvd
  have hmax1 : max q₁ 1 = q₁ := Nat.max_eq_left hq₁
  have hmax2 : max 1 q₂ = q₂ := Nat.max_eq_right hq₂
  simpa only [hmax1, hmax2] using hbound

/-- **Unconditional Lock B `s_A` Prime-Power Bound**:
for any odd prime `p` (`3 ≤ p`) and `σ₁(p ^ (k - 1)) = sA * (q ^ e) ^ 2` (`1 ≤ k`, `sA, q, e > 0`),
`(p - 1) * sA * q ^ (2e) + 1 = p ^ k`, so unconditionally:
`k ≤ -log(laurentLowerBound p ((p - 1) * sA) q 2 (4 * e)) / log p`. -/
theorem lockB_sA_prime_pow_bound {p k sA q e : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hk : 1 ≤ k) (hsA : 0 < sA) (hq : 0 < q) (he : 0 < e)
    (heq : σ 1 (p ^ (k - 1)) = sA * (q ^ e) ^ 2) :
    (k : ℝ) ≤
      -Real.log (laurentLowerBound p ((p - 1) * sA) q 2 (4 * e)) / Real.log (p : ℝ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hgeom : (p - 1) * σ 1 (p ^ (k - 1)) + 1 = p ^ k := by
    rw [ArithmeticFunction.sigma_apply_prime_pow hp, Nat.sub_add_cancel hk]
    have hsum1 : ∑ j ∈ Finset.range k, p ^ (j * 1) = ∑ j ∈ Finset.range k, p ^ j := by
      simp only [mul_one]
    rw [hsum1]
    have hgm := geom_sum_mul (p : ℤ) k
    have hcast : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := Nat.cast_sub (by omega)
    have hz : ((p - 1 : ℕ) : ℤ) * ((∑ i ∈ Finset.range k, p ^ i : ℕ) : ℤ) + 1 =
        ((p ^ k : ℕ) : ℤ) := by
      rw [hcast, Nat.cast_sum]
      simp only [Nat.cast_pow]
      linarith
    exact_mod_cast hz
  have hlin : (p - 1) * sA * q ^ (2 * e) + 1 = p ^ k := by
    rw [heq, ← pow_mul, mul_comm e 2] at hgeom
    linarith
  have hdvd : p ^ k ∣ ((p - 1) * sA) ^ 1 * q ^ (2 * e) + 1 ^ (2 * e) * 1 ^ 1 := by
    rw [pow_one, one_pow, one_pow, mul_one, hlin]
  have hp_sA : ¬ p ∣ (p - 1) * sA := by
    intro h
    have h1 : p ∣ (p - 1) * sA * q ^ (2 * e) := dvd_mul_of_dvd_left h _
    have h2 : p ∣ p ^ k := dvd_pow_self p (by omega)
    rw [← hlin] at h2
    exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hp_q : ¬ p ∣ q := by
    intro h
    have h1 : p ∣ (p - 1) * sA * q ^ (2 * e) := dvd_mul_of_dvd_right (dvd_pow h (by omega)) _
    have h2 : p ∣ p ^ k := dvd_pow_self p (by omega)
    rw [← hlin] at h2
    exact hp.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  have hne : ((((p - 1) * sA : ℕ) : ℚ) / (1 : ℕ)) ^ 1 ≠ (((1 : ℕ) : ℚ) / q) ^ (2 * e) := by
    intro h
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hmul1 : (((p - 1) * sA : ℕ) : ℚ) * (q : ℚ) ^ (2 * e) = 1 := by
      simp only [Nat.cast_one, div_one, pow_one, one_div, inv_pow] at h
      rw [h, inv_mul_cancel₀ (pow_ne_zero _ hq_ne)]
    have hnat : (p - 1) * sA * q ^ (2 * e) = 1 := by exact_mod_cast hmul1
    have hpk2 : p ^ k = 2 := by omega
    have hpk3 : 3 ≤ p ^ k := by
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    omega
  have hbound := padic_pow_dvd_add_bound p (Nat.mul_pos (by omega) hsA) (by decide : 0 < 1)
    (by decide : 0 < 1) hq (by decide : 0 < 1) (by omega : 0 < 2 * e)
    hp_sA (by intro h; exact hp.not_dvd_one h) (by intro h; exact hp.not_dvd_one h) hp_q hne hdvd
  have hmax1 : max ((p - 1) * sA) 1 = (p - 1) * sA := Nat.max_eq_left (Nat.mul_pos (by omega) hsA)
  have hmax2 : max 1 q = q := Nat.max_eq_right hq
  have h4e : 2 * (2 * e) = 4 * e := by ring
  simpa only [hmax1, hmax2, h4e, mul_one] using hbound

/-- **Specialization to `ResLockBNot3` (`9 ≤ α`, `¬ 3 ∣ (α + 1)/2`)**:
for any residual Lock B1 OPN witness `(sA, sB, x, y)`, whenever `y = q ^ e` or `x = q ^ e` is a
prime power (or any `q ^ e` with `q, e > 0`), the Euler half-exponent `k = (α + 1) / 2` satisfies
our explicit unconditional `P.p`-adic 2-log upper bound. -/
theorem resLockBNot3_half_exponent_bounds {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBNot3 a b R S n P) :
    ∃ sA sB x y : ℕ,
      0 < sA ∧ 0 < sB ∧ 0 < x ∧ 0 < y ∧
      σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
      P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
      (∀ q e : ℕ, 0 < q → 0 < e → y = q ^ e →
        (((P.α + 1) / 2 : ℕ) : ℝ) ≤
          -Real.log (laurentLowerBound P.p (2 * sB) q 1 (2 * e)) / Real.log (P.p : ℝ)) ∧
      (∀ q e : ℕ, 0 < q → 0 < e → x = q ^ e →
        (((P.α + 1) / 2 : ℕ) : ℝ) ≤
          -Real.log (laurentLowerBound P.p ((P.p - 1) * sA) q 2 (4 * e)) / Real.log (P.p : ℝ)) := by
  obtain ⟨sA, sB, x, y, hsA, hsB, hx, hy, _, _, hσA, hσB, _⟩ := hB.hhalf
  have hk_pos : 0 < (P.α + 1) / 2 := by have := hB.hα9; omega
  have hp3 : 3 ≤ P.p := by
    have h2 := P.hp_prime.two_le
    have h12 := hB.hp_mod12.1
    omega
  refine ⟨sA, sB, x, y, hsA, hsB, hx, hy, hσA, hσB, ?_, ?_⟩
  · intro q e hq he hyq
    rw [hyq] at hσB
    exact lockB_sB_prime_pow_bound P.hp_prime hk_pos hsB hq he hσB
  · intro q e hq he hxq
    rw [hxq] at hσA
    exact lockB_sA_prime_pow_bound P.hp_prime hp3 hk_pos hsA hq he hσA

/-- **Specialization to `ResLockBAlphaGe17` (`17 ≤ α`, `3 ∣ (α + 1)/2`)**:
for any residual Lock B3 OPN witness `(s₀, s₁, s₂, y₀, z₁, z₂, sA, sB, x, y)`, whenever any of
`y`, `x`, or `y₀` is a power `q ^ e` (`q, e > 0`), the Euler half-exponent `k = (α + 1)/2`
(and the third-exponent `k₀ = (α + 1)/6`) satisfies our explicit unconditional `P.p`-adic
2-log upper bound. -/
theorem resLockBAlphaGe17_exponent_bounds {a b R S n : ℕ} {P : OddPerfectParams n}
    (hB : ResLockBAlphaGe17 a b R S n P) :
    ∃ s₀ sA sB y₀ x y : ℕ,
      0 < s₀ ∧ 0 < sA ∧ 0 < sB ∧ 0 < y₀ ∧ 0 < x ∧ 0 < y ∧
      (P.p ^ ((P.α + 1) / 2 / 3) + 1) / 2 = s₀ * y₀ ^ 2 ∧
      σ 1 (P.p ^ ((P.α + 1) / 2 - 1)) = sA * x ^ 2 ∧
      P.p ^ ((P.α + 1) / 2) + 1 = 2 * sB * y ^ 2 ∧
      (∀ q e : ℕ, 0 < q → 0 < e → y = q ^ e →
        (((P.α + 1) / 2 : ℕ) : ℝ) ≤
          -Real.log (laurentLowerBound P.p (2 * sB) q 1 (2 * e)) / Real.log (P.p : ℝ)) ∧
      (∀ q e : ℕ, 0 < q → 0 < e → x = q ^ e →
        (((P.α + 1) / 2 : ℕ) : ℝ) ≤
          -Real.log (laurentLowerBound P.p ((P.p - 1) * sA) q 2 (4 * e)) / Real.log (P.p : ℝ)) ∧
      (∀ q e : ℕ, 0 < q → 0 < e → y₀ = q ^ e →
        (((P.α + 1) / 2 / 3 : ℕ) : ℝ) ≤
          -Real.log (laurentLowerBound P.p (2 * s₀) q 1 (2 * e)) / Real.log (P.p : ℝ)) := by
  obtain ⟨s₀, _s₁, _s₂, y₀, _z₁, _z₂, sA, sB, x, y,
    hs₀, _, _, hy₀, _, _, hsA, hsB, hx, hy,
    _, _, _, _, _, hσ₀, _, _, hσA, hσB, _⟩ := hB.hthree
  have hk_pos : 0 < (P.α + 1) / 2 := by have := hB.hα17; omega
  have hk0_pos : 0 < (P.α + 1) / 2 / 3 := by have := hB.hα17; omega
  have hp3 : 3 ≤ P.p := by have := hB.hp13; omega
  refine ⟨s₀, sA, sB, y₀, x, y, hs₀, hsA, hsB, hy₀, hx, hy, hσ₀, hσA, hσB, ?_, ?_, ?_⟩
  · intro q e hq he hyq
    rw [hyq] at hσB
    exact lockB_sB_prime_pow_bound P.hp_prime hk_pos hsB hq he hσB
  · intro q e hq he hxq
    rw [hxq] at hσA
    exact lockB_sA_prime_pow_bound P.hp_prime hp3 hk_pos hsA hq he hσA
  · intro q e hq he hy0q
    have hp_odd : Odd P.p := P.hp_prime.odd_of_ne_two (by omega)
    have h2dvd : 2 ∣ P.p ^ ((P.α + 1) / 2 / 3) + 1 := by
      rcases hp_odd.pow (n := (P.α + 1) / 2 / 3) with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    have hσ₀' : P.p ^ ((P.α + 1) / 2 / 3) + 1 = 2 * s₀ * (q ^ e) ^ 2 := by
      rw [← Nat.mul_div_cancel' h2dvd, hσ₀, hy0q]
      ring
    exact lockB_sB_prime_pow_bound P.hp_prime hk0_pos hs₀ hq he hσ₀'

/-! ### Part 3 — Lock C (`α = 1`, `ω(d) = 3`, `e₀ ∈ {2, 3}`, `ResLockCOmegaGe3G1`, `ResLockCOmegaGe3GGt1`) -/

private theorem prime_factor_m_ge_three {n q₀ : ℕ}
    (hodd : Odd n) (P : OddPerfectParams n) (hq₀ : q₀ ∈ P.m.primeFactors) :
    3 ≤ q₀ := by
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hm_dvd_n : P.m ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow_self P.m (by decide)) _
  have hq₀_odd : Odd q₀ := hodd.of_dvd_nat ((Nat.dvd_of_mem_primeFactors hq₀).trans hm_dvd_n)
  have hq₀_ge2 : 2 ≤ q₀ := hq₀_prime.two_le
  rcases hq₀_odd with ⟨t, ht⟩
  omega

/-- **Unconditional Lock C Coupled `ℓ`-adic Valuation Bound**:
for any OPN `(hodd, hperf, P)` with `P.α = 1`, `q₀ ∈ P.m.primeFactors`,
`P.p ∣ σ₁(q₀ ^ (2 e₀))`, and `g = eulerGeneratorCofactor P q₀`, the coupled identity
`(g (q₀ - 1) - 1) + q₀ ^ (2 e₀ + 1) = 2 g (q₀ - 1) P.s P.v ^ 2` gives, for EVERY prime
`ℓ ≠ q₀` and `k ≥ 1` with `ℓ ^ k ∣ 2 g (q₀ - 1) P.s P.v ^ 2`, the unconditional bound:
`k ≤ -log(laurentLowerBound ℓ q₀ (g * (q₀ - 1) - 1) (2 * (2 * e₀ + 1)) 2) / log ℓ`. -/
theorem lockC_coupled_ell_valuation_bound {n q₀ ℓ k : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hℓ : ℓ.Prime) (hℓ_ne : ℓ ≠ q₀) (hk : 1 ≤ k)
    (hdvd : ℓ ^ k ∣ 2 * eulerGeneratorCofactor P q₀ * (q₀ - 1) * P.s * P.v ^ 2) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (k : ℝ) ≤
      -Real.log (laurentLowerBound ℓ q₀ (g * (q₀ - 1) - 1) (2 * (2 * e₀ + 1)) 2) /
        Real.log (ℓ : ℝ) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  set e₀ := P.m.factorization q₀
  set g := eulerGeneratorCofactor P q₀
  set c := g * (q₀ - 1) - 1
  obtain ⟨hg_pos, _, _, _, _, _, _, h3g_lt, hc_ge1, hident, _⟩ := hstruct
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₀_pos : 0 < q₀ := hq₀_prime.pos
  have hdvd_sum : ℓ ^ k ∣ q₀ ^ (2 * e₀ + 1) * 1 ^ 1 + c ^ 1 * 1 ^ (2 * e₀ + 1) := by
    simpa only [one_pow, mul_one, pow_one, add_comm] using
      (show ℓ ^ k ∣ c + q₀ ^ (2 * e₀ + 1) by rw [hident]; exact hdvd)
  have hℓ_q₀ : ¬ ℓ ∣ q₀ := by
    intro h
    exact hℓ_ne ((Nat.prime_dvd_prime_iff_eq hℓ hq₀_prime).mp h)
  have hℓ_c : ¬ ℓ ∣ c := by
    intro h
    have h1 : ℓ ∣ c + q₀ ^ (2 * e₀ + 1) := by
      rw [hident]
      exact (dvd_pow_self ℓ (Nat.pos_of_ne_zero (by omega)).ne').trans hdvd
    have h2 : ℓ ∣ q₀ ^ (2 * e₀ + 1) := (Nat.dvd_add_right h).mp h1
    exact hℓ_q₀ (hℓ.dvd_of_dvd_pow h2)
  have hc_lt : c < q₀ ^ (2 * e₀ + 1) := by
    have h1 : c < g * (q₀ - 1) := Nat.sub_lt (Nat.mul_pos hg_pos (Nat.sub_pos_of_lt hq₀_prime.one_lt)) Nat.one_pos
    have h2 : g * (q₀ - 1) ≤ g * q₀ := Nat.mul_le_mul_left g (Nat.sub_le q₀ 1)
    have h3 : g * q₀ < 3 * g * q₀ :=
      Nat.mul_lt_mul_of_pos_right (lt_mul_of_one_lt_left hg_pos (by decide)) hq₀_pos
    have h4 : 3 * g * q₀ < q₀ ^ (2 * e₀) * q₀ := Nat.mul_lt_mul_of_pos_right h3g_lt hq₀_pos
    calc
      c < g * (q₀ - 1) := h1
      _ ≤ g * q₀ := h2
      _ < 3 * g * q₀ := h3
      _ < q₀ ^ (2 * e₀) * q₀ := h4
      _ = q₀ ^ (2 * e₀ + 1) := (pow_succ q₀ (2 * e₀)).symm
  have hne : ((q₀ : ℚ) / (1 : ℕ)) ^ (2 * e₀ + 1) ≠ ((c : ℚ) / (1 : ℕ)) ^ 1 := by
    intro h
    have hnat : q₀ ^ (2 * e₀ + 1) = c := by
      simp only [Nat.cast_one, div_one, pow_one] at h
      exact_mod_cast h
    exact hc_lt.ne' hnat
  have hbound := padic_pow_dvd_add_bound ℓ hq₀_pos (by decide : 0 < 1)
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hc_ge1) (by decide : 0 < 1)
    (by omega : 0 < 2 * e₀ + 1) (by decide : 0 < 1)
    hℓ_q₀ (by intro h; exact hℓ.not_dvd_one h) hℓ_c (by intro h; exact hℓ.not_dvd_one h) hne hdvd_sum
  have hmax1 : max q₀ 1 = q₀ := Nat.max_eq_left hq₀_pos
  have hmax2 : max (g * (q₀ - 1) - 1) 1 = g * (q₀ - 1) - 1 := Nat.max_eq_left hc_ge1
  simpa only [hmax1, hmax2, mul_one] using hbound

/-- **Unconditional Lock C `q₀`-adic Exponent Bound when `P.v = r ^ e`**:
for any OPN `(hodd, hperf, P)` with `P.α = 1`, `q₀ ∈ P.m.primeFactors`,
`P.p ∣ σ₁(q₀ ^ (2 e₀))`, `¬ q₀ ∣ g + 1` (automatic whenever `g = 1`!), and `P.v = r ^ e`
(`r, e > 0`), `q₀ ^ (2 e₀ + 1) = (2 g (q₀ - 1) P.s) r ^ (2 e) - (g (q₀ - 1) - 1)` is a
`q₀`-adic unit power difference, yielding the unconditional bound:
`2 * e₀ + 1 ≤ -log(laurentLowerBound q₀ (2 * g * (q₀ - 1) * P.s) r 1 (2 * e)) / log q₀`. -/
theorem lockC_coupled_q0_exponent_bound_of_v_prime_pow {n q₀ r e : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hq₀ : q₀ ∈ P.m.primeFactors)
    (hp_dvd : P.p ∣ σ 1 (q₀ ^ (2 * P.m.factorization q₀)))
    (hq₀_ndvd_g1 : ¬ q₀ ∣ eulerGeneratorCofactor P q₀ + 1)
    (hr : 0 < r) (he : 0 < e) (hv : P.v = r ^ e) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    ((2 * e₀ + 1 : ℕ) : ℝ) ≤
      -Real.log (laurentLowerBound q₀ (2 * g * (q₀ - 1) * P.s) r 1 (2 * e)) /
        Real.log (q₀ : ℝ) := by
  have hstruct := alpha_one_euler_generator_cofactor_structure n hodd hperf P hα1 q₀ hq₀ hp_dvd
  set e₀ := P.m.factorization q₀
  set g := eulerGeneratorCofactor P q₀
  set c := g * (q₀ - 1) - 1
  set a₁ := 2 * g * (q₀ - 1) * P.s
  obtain ⟨hg_pos, _, _, hcop_g_q₀, _, _, _, _, hc_ge1, hident, _, _, _, hndvd_sv, _⟩ := hstruct
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have : Fact q₀.Prime := ⟨hq₀_prime⟩
  have hq₀_ge3 : 3 ≤ q₀ := prime_factor_m_ge_three hodd P hq₀
  obtain ⟨hq₀_ns, hq₀_nv⟩ := hndvd_sv hq₀_ndvd_g1
  have hq1_pos : 0 < q₀ - 1 := Nat.sub_pos_of_lt hq₀_prime.one_lt
  have ha₁_pos : 0 < a₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hg_pos) hq1_pos) P.hs_pos
  have hc_pos : 0 < c := Nat.lt_of_lt_of_le Nat.zero_lt_one hc_ge1
  have hc_le_a₁ : c ≤ a₁ := by
    have h1 : c ≤ g * (q₀ - 1) := Nat.sub_le _ 1
    have h2 : g * (q₀ - 1) ≤ 2 * g * (q₀ - 1) := by
      have : 1 * (g * (q₀ - 1)) ≤ 2 * (g * (q₀ - 1)) :=
        Nat.mul_le_mul_right _ (by decide)
      simpa only [one_mul, mul_assoc] using this
    exact h1.trans (h2.trans (Nat.le_mul_of_pos_right _ P.hs_pos))
  have heq_nat : c + q₀ ^ (2 * e₀ + 1) = a₁ * r ^ (2 * e) := by
    rw [hident, hv, ← pow_mul, mul_comm e 2]
  have hdiff : ((a₁ : ℤ) ^ 1 * (r : ℤ) ^ (2 * e) - ((1 : ℕ) : ℤ) ^ (2 * e) * (c : ℤ) ^ 1) =
      ((q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) := by
    have hz : ((c + q₀ ^ (2 * e₀ + 1) : ℕ) : ℤ) = ((a₁ * r ^ (2 * e) : ℕ) : ℤ) := by
      exact_mod_cast heq_nat
    push_cast at hz ⊢
    simp only [pow_one, one_pow, one_mul]
    linarith
  have hdvd : q₀ ^ (2 * e₀ + 1) ∣
      ((a₁ : ℤ) ^ 1 * (r : ℤ) ^ (2 * e) - ((1 : ℕ) : ℤ) ^ (2 * e) * (c : ℤ) ^ 1).natAbs := by
    rw [hdiff, Int.natAbs_natCast]
  have hq₀_a₁ : ¬ q₀ ∣ a₁ := by
    intro h
    have hq₀_n2 : ¬ q₀ ∣ 2 := fun h2 ↦ Nat.not_le_of_gt (by omega : 2 < q₀) (Nat.le_of_dvd (by decide) h2)
    have hq₀_ng : ¬ q₀ ∣ g := fun hg ↦
      hq₀_prime.not_dvd_one (by simpa [hcop_g_q₀.gcd_eq_one] using Nat.dvd_gcd hg dvd_rfl)
    have hq₀_nq1 : ¬ q₀ ∣ (q₀ - 1) := fun h1 ↦
      Nat.not_le_of_gt (Nat.sub_lt hq₀_prime.pos Nat.one_pos) (Nat.le_of_dvd hq1_pos h1)
    rcases hq₀_prime.dvd_mul.mp h with h1 | h2
    · rcases hq₀_prime.dvd_mul.mp h1 with h11 | h12
      · rcases hq₀_prime.dvd_mul.mp h11 with h2d | hgd
        · exact hq₀_n2 h2d
        · exact hq₀_ng hgd
      · exact hq₀_nq1 h12
    · exact hq₀_ns h2
  have hq₀_c : ¬ q₀ ∣ c := by
    intro hc_d
    have h1 : 1 ≤ g * (q₀ - 1) := Nat.mul_pos hg_pos hq1_pos
    have h2 : g * (q₀ - 1) + g = g * q₀ := by
      calc
        g * (q₀ - 1) + g = g * ((q₀ - 1) + 1) := (Nat.mul_succ g (q₀ - 1)).symm
        _ = g * q₀ := by rw [Nat.sub_add_cancel hq₀_prime.pos]
    have heq_cg : c + (g + 1) = g * q₀ := by
      calc
        c + (g + 1) = (g * (q₀ - 1) - 1 + 1) + g := by dsimp only [c]; ring
        _ = g * (q₀ - 1) + g := by rw [Nat.sub_add_cancel h1]
        _ = g * q₀ := h2
    have hq₀_gq : q₀ ∣ g * q₀ := dvd_mul_left q₀ g
    rw [← heq_cg] at hq₀_gq
    exact hq₀_ndvd_g1 ((Nat.dvd_add_right hc_d).mp hq₀_gq)
  have hq₀_r : ¬ q₀ ∣ r := by
    intro hr_d
    exact hq₀_nv (by rw [hv]; exact dvd_pow hr_d he.ne')
  have hne : ((a₁ : ℚ) / c) ^ 1 ≠ (((1 : ℕ) : ℚ) / r) ^ (2 * e) := by
    intro h
    have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
    have hmul : (a₁ : ℚ) * (r : ℚ) ^ (2 * e) = (c : ℚ) := by
      simp only [Nat.cast_one, pow_one, one_div, inv_pow] at h
      have h1 := (div_eq_iff hc_ne).mp h
      calc
        (a₁ : ℚ) * (r : ℚ) ^ (2 * e)
          = (((r : ℚ) ^ (2 * e))⁻¹ * (c : ℚ)) * (r : ℚ) ^ (2 * e) := by rw [h1]
        _ = (c : ℚ) * (((r : ℚ) ^ (2 * e))⁻¹ * (r : ℚ) ^ (2 * e)) := by ring
        _ = (c : ℚ) := by rw [inv_mul_cancel₀ (pow_ne_zero _ hr_ne), mul_one]
    have hnat : a₁ * r ^ (2 * e) = c := by exact_mod_cast hmul
    have hqpow0 : q₀ ^ (2 * e₀ + 1) = 0 := by
      have hadd : c + q₀ ^ (2 * e₀ + 1) = c + 0 := by rw [heq_nat, hnat, add_zero]
      exact Nat.add_left_cancel hadd
    exact (pow_pos hq₀_prime.pos _).ne' hqpow0
  have hbound := padic_pow_dvd_diff_bound q₀ ha₁_pos hc_pos (by decide : 0 < 1) hr
    (by decide : 0 < 1) (Nat.mul_pos (by decide) he)
    hq₀_a₁ hq₀_c (by intro h; exact hq₀_prime.not_dvd_one h) hq₀_r hne hdvd
  have hmax1 : max a₁ c = a₁ := Nat.max_eq_left hc_le_a₁
  have hmax2 : max 1 r = r := Nat.max_eq_right hr
  simpa only [hmax1, hmax2] using hbound

/-- **Specialization to `ResLockCOmegaGe3G1` at `ω(d) = 3, q₀ = q_max` (`g = 1`, `e₀ = 2`)**:
for any residual Lock C2 witness with `omega P.index = 3` and `q₀` maximal among prime factors
of `P.index`, we have `e₀ = 2`, `q₀ ^ 5 + (q₀ - 2) = 2 (q₀ - 1) P.s P.v ^ 2`, an explicit
unconditional `ℓ`-adic valuation bound for every prime `ℓ ≠ q₀`, AND (with zero extra
coprimality hypothesis since `g = 1` implies `q₀ ∤ g + 1 = 2`!) an explicit unconditional
`q₀`-adic bound whenever `P.v = r ^ e`. -/
theorem resLockCOmegaGe3G1_omega3_qmax_bounds {R K_d M n q₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) {P : OddPerfectParams n}
    (hC : ResLockCOmegaGe3G1 R K_d M n P q₀)
    (hω3 : omega P.index = 3) (hqmax : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    P.m.factorization q₀ = 2 ∧
    (∀ ℓ k : ℕ, ℓ.Prime → ℓ ≠ q₀ → 1 ≤ k →
      ℓ ^ k ∣ 2 * (q₀ - 1) * P.s * P.v ^ 2 →
      (k : ℝ) ≤ -Real.log (laurentLowerBound ℓ q₀ (q₀ - 2) 10 2) / Real.log (ℓ : ℝ)) ∧
    (∀ r e : ℕ, 0 < r → 0 < e → P.v = r ^ e →
      (5 : ℝ) ≤ -Real.log (laurentLowerBound q₀ (2 * (q₀ - 1) * P.s) r 1 (2 * e)) /
        Real.log (q₀ : ℝ)) := by
  have he₂ : P.m.factorization q₀ = 2 := hC.hω3_qmax_eq2 hω3 hqmax
  have hg1 : eulerGeneratorCofactor P q₀ = 1 := hC.hg1
  refine ⟨he₂, ?_, ?_⟩
  · intro ℓ k hℓ hℓ_ne hk hdvd
    have hb := lockC_coupled_ell_valuation_bound hodd hperf P hC.hα1 hC.hq₀_m hC.hp_dvd
      hℓ hℓ_ne hk (by simpa only [hg1, mul_one] using hdvd)
    have hq2 : 1 * (q₀ - 1) - 1 = q₀ - 2 := by omega
    simpa only [he₂, hg1, hq2] using hb
  · intro r e hr he hv
    have hq₀_ge3 : 3 ≤ q₀ := prime_factor_m_ge_three hodd P hC.hq₀_m
    have hq₀_ndvd_2 : ¬ q₀ ∣ eulerGeneratorCofactor P q₀ + 1 := by
      rw [hg1]
      intro h2
      have := Nat.le_of_dvd (by decide) h2
      omega
    have hb := lockC_coupled_q0_exponent_bound_of_v_prime_pow hodd hperf P hC.hα1 hC.hq₀_m
      hC.hp_dvd hq₀_ndvd_2 hr he hv
    have h5 : ((2 * 2 + 1 : ℕ) : ℝ) = 5 := by norm_num
    simpa only [he₂, hg1, mul_one, h5] using hb

/-- **Specialization to `ResLockCOmegaGe3GGt1` at `ω(d) = 3, q₀ = q_max` (`1 < g`, `e₀ ∈ {2, 3}`)**:
for any residual Lock C3 witness with `omega P.index = 3` and `q₀` maximal among prime factors
of `P.index`, we have `e₀ ∈ {2, 3}`, an explicit unconditional `ℓ`-adic valuation bound on
`v_ℓ(2 g (q₀ - 1) P.s P.v ^ 2)` for every prime `ℓ ≠ q₀` (with `b₁ ∈ {10, 14}`), AND an
explicit unconditional `q₀`-adic bound whenever `¬ q₀ ∣ g + 1` and `P.v = r ^ e`. -/
theorem resLockCOmegaGe3GGt1_omega3_qmax_bounds {R K_d M n q₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) {P : OddPerfectParams n}
    (hC : ResLockCOmegaGe3GGt1 R K_d M n P q₀)
    (hω3 : omega P.index = 3) (hqmax : ∀ q ∈ P.index.primeFactors, q ≤ q₀) :
    let e₀ := P.m.factorization q₀
    let g := eulerGeneratorCofactor P q₀
    (e₀ = 2 ∨ e₀ = 3) ∧
    (∀ ℓ k : ℕ, ℓ.Prime → ℓ ≠ q₀ → 1 ≤ k →
      ℓ ^ k ∣ 2 * g * (q₀ - 1) * P.s * P.v ^ 2 →
      (k : ℝ) ≤
        -Real.log (laurentLowerBound ℓ q₀ (g * (q₀ - 1) - 1) (2 * (2 * e₀ + 1)) 2) /
          Real.log (ℓ : ℝ)) ∧
    (¬ q₀ ∣ g + 1 → ∀ r e : ℕ, 0 < r → 0 < e → P.v = r ^ e →
      ((2 * e₀ + 1 : ℕ) : ℝ) ≤
        -Real.log (laurentLowerBound q₀ (2 * g * (q₀ - 1) * P.s) r 1 (2 * e)) /
          Real.log (q₀ : ℝ)) := by
  refine ⟨hC.hω3_qmax_eq23 hω3 hqmax, ?_, ?_⟩
  · intro ℓ k hℓ hℓ_ne hk hdvd
    exact lockC_coupled_ell_valuation_bound hodd hperf P hC.hα1 hC.hq₀_m hC.hp_dvd
      hℓ hℓ_ne hk hdvd
  · intro hndvd r e hr he hv
    exact lockC_coupled_q0_exponent_bound_of_v_prime_pow hodd hperf P hC.hα1 hC.hq₀_m
      hC.hp_dvd hndvd hr he hv

end Strategy.Proofs.LinearForms2Log

end
