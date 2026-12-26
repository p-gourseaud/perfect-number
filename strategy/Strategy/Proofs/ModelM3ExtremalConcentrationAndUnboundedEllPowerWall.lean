module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.BakerWigertAndReducedTauCriticalWall
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.PrimePowerCyclotomicConservation
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.UniformAndBoundedExpFiniteness
import Strategy.Proofs.Voie5BakerSharpBridge

/-!
# Model M3 Extremal Concentration & Unbounded `ℓ`-Power Conservation Wall

Pure-Mathlib `v4.37.0` formalization (complete, self-contained, zero `Poly = 0` in any public
theorem, zero GRH) establishing five interlocking walls covering Model M3 (`p₁ ∈ {3, 5, 7}` included!):

1. **Block 1 (`opn_subpoly_three_halves_all_exp_of_jointRadical`,
   `opn_reduced_tau_partial_sum_little_o_three_halves_of_jointRadical`)**:
   All-OPN sub-polynomial `3/2` wall and partial-sum `reducedTau ≤ T₀` little-`o(Y^{3/2})` bound
   from `JointRadicalBoundStmt` ALONE (zero `EffectiveABC`, zero GRH, zero `Poly`).
2. **Block 2 (`finite_sublinear_high_reduced_tau_critical_two_thirds_of_jointRadical`,
   `opn_critical_two_thirds_triple_extremal_concentration_of_jointRadical`)**:
   Critical `θ = 2/3` sublinear-exception kill (`#{q : T₀ < reducedTau(v_q + 1)} ≤ C₁ Y^β`, `β < 1`)
   and triple-extremal mass/cardinality concentration forcing `(1 - ε) log n` mass on primes with
   `q > Y^{1 - η}`, `v_q > Y^{1/2 - η}`, `reducedTau(v_q + 1) > T₀`, `|S_ext| ≥ Y / exp(C₂ log Y / log log Y)`,
   and `2 ≤ ω(v_q + 1)`.
3. **Block 3 (`opn_unbounded_ell_power_conservation_pure_nat`,
   `opn_not_dvd_ell_unbounded_divisible_omega_conservation_pure_nat`)**:
   100% unconditional pure-`ℕ` mass/valuation conservation for unbounded `ℓ`-power exponents
   `v_q + 1 = ℓ^m` (`m ≥ 1`) and `ℓ ∤ n` unbounded `ℓ`-divisible `ω(n)` conservation for ALL odd
   primes `ℓ ≥ 3`.
4. **Block 4 (`opn_unbounded_ell_power_log_wall_uniform_of_abc`,
   `finite_unbounded_ell_power_gt_two_thirds_uniform_of_abc`,
   `finite_not_dvd_ell_unbounded_ell_power_gt_two_thirds_uniform_of_abc`,
   `finite_not_dvd_ell_unbounded_divisible_gt_two_thirds_of_abc`)**:
   Uniform-in-`ℓ` smoothness breakthroughs strictly beyond `θ = 2/3` (up to `θ < 1` in general and
   `θ < 2` when `ℓ ∤ n`, with `∃ ℓ` INSIDE the finiteness set!) from `EffectiveABC` ALONE.
5. **Block 5 (`descartes_and_model_m3_antispoof_filter`)**:
   Pure-`ℕ` anti-spoof certification on Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Analytic & Structural Helpers (`_m3`) -/

private theorem exp_one_lt_eleven_fourths_m3 : Real.exp 1 < (11 / 4 : ℝ) := by
  have h1 : (44 / 45 : ℝ) ≤ Real.exp (-(1 / 45 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 45 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 45 : ℝ) := Real.exp_pos _
  have hmul : (44 / 45 : ℝ) * Real.exp (1 / 45 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at h
  have hle : Real.exp (1 / 45 : ℝ) ≤ 45 / 44 := by linarith
  have hpow : Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := by
    rw [← Real.exp_natCast_mul]; norm_num
  calc
    Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := hpow
    _ ≤ (45 / 44 : ℝ) ^ (45 : ℕ) := pow_le_pow_left₀ hexp_pos.le hle 45
    _ < 11 / 4 := by norm_num

private theorem exp_one_lt_three_m3 : Real.exp 1 < 3 :=
  lt_trans exp_one_lt_eleven_fourths_m3 (by norm_num)

private theorem one_lt_log_three_m3 : (1 : ℝ) < Real.log 3 := by
  have h := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three_m3
  rwa [Real.log_exp] at h

private theorem three_lt_log_21_m3 : (3 : ℝ) < Real.log 21 := by
  have hexp3 : Real.exp 3 < 21 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by
      rw [← Real.exp_natCast_mul]; norm_num
    calc
      Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := hpow
      _ < (11 / 4 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ exp_one_lt_eleven_fourths_m3 (Real.exp_pos 1).le (by decide)
      _ < 21 := by norm_num
  have h := Real.log_lt_log (Real.exp_pos 3) hexp3
  rwa [Real.log_exp] at h

private theorem one_lt_log_log_21_m3 : (1 : ℝ) < Real.log (Real.log 21) := by
  have h := Real.log_lt_log (Real.exp_pos 1) (lt_trans exp_one_lt_three_m3 three_lt_log_21_m3)
  rwa [Real.log_exp] at h

private theorem log_two_le_one_m3 : Real.log 2 ≤ 1 := by
  have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by
    linarith [Real.add_one_le_exp (1 : ℝ)])
  rwa [Real.log_exp] at h

private theorem div_log_le_div_log_m3 {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga_ge1 : 1 ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos 1) ha; rwa [Real.log_exp] at h
  have hloga_pos : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga_ge1
  have hlogb_pos : 0 < Real.log b := lt_of_lt_of_le hloga_pos (Real.log_le_log ha_pos hab)
  rw [div_le_div_iff₀ hloga_pos hlogb_pos]
  have hdiv : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hdiv
  have hmul : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
    mul_le_mul_of_nonneg_left hdiv ha_pos.le
  have hba : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
  have hsub : b - a ≤ (b - a) * Real.log a := le_mul_of_one_le_right (by linarith) hloga_ge1
  linarith

private theorem two_le_div_log_m3 {u : ℝ} (hu : 1 < u) : (2 : ℝ) ≤ u / Real.log u := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  have hdiv : Real.log (u / Real.exp 1) ≤ u / Real.exp 1 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
  rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hdiv
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hmul : Real.exp 1 * Real.log u ≤ u := by
    have h := mul_le_mul_of_nonneg_left (show Real.log u ≤ u / Real.exp 1 by linarith)
      (Real.exp_pos 1).le
    rwa [mul_div_cancel₀ _ (Real.exp_pos 1).ne'] at h
  rw [le_div_iff₀ hlogu_pos]
  nlinarith

private theorem log_le_four_mul_div_log_m3 {u : ℝ} (hu : 1 < u) :
    Real.log u ≤ 4 * u / Real.log u := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  have hsqrt : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)]
  rw [Real.log_sqrt hu_pos.le] at hsqrt
  have hsq : (Real.log u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 :=
    pow_le_pow_left₀ hlogu_pos.le (by linarith) 2
  rw [mul_pow, Real.sq_sqrt hu_pos.le] at hsq
  rw [le_div_iff₀ hlogu_pos]
  nlinarith

private theorem log_le_inv_mul_rpow_m3 {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem exp_subpoly_le_rpow_m3 {K₁ θ Y : ℝ} (_hK₁ : 0 < K₁) (hθ : 0 < θ)
    (hY21 : 21 ≤ Y) (hYbig : Real.exp (Real.exp (K₁ / θ)) ≤ Y) :
    Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) ≤ Y ^ θ := by
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt3 : 3 < Real.log Y :=
    lt_of_lt_of_le three_lt_log_21_m3 (Real.log_le_log (by norm_num) hY21)
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hloglogY_pos : 0 < Real.log (Real.log Y) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_log_21_m3
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_m3)
        (Real.log_le_log (by norm_num) hY21)))
  have h1 : Real.exp (K₁ / θ) ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos _) hYbig
    rwa [Real.log_exp] at h
  have h2 : K₁ / θ ≤ Real.log (Real.log Y) := by
    have h := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h
  have h3 : K₁ / Real.log (Real.log Y) ≤ θ := by
    rw [div_le_iff₀ hloglogY_pos]
    have h := (div_le_iff₀ hθ).mp h2
    linarith
  have h4 : K₁ * Real.log Y / Real.log (Real.log Y) ≤ θ * Real.log Y := by
    have h := mul_le_mul_of_nonneg_right h3 hlogY_pos.le
    simpa only [div_mul_eq_mul_div] using h
  rw [Real.rpow_def_of_pos hY_pos, mul_comm (Real.log Y) θ]
  exact Real.exp_le_exp.mpr h4

private theorem radical_prod_le_m3 {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    radical (∏ i ∈ s, f i) ≤ ∏ i ∈ s, radical (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, radical, Nat.primeFactors_one, le_refl]
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : (∏ i ∈ s, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (radical_mul_le hfa hprod_ne).trans (Nat.mul_le_mul_left _ (ih hfs))

private theorem opn_smooth_props_m3 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let Y := nthLargestPrimeFactor n 1
    3 ≤ n ∧ 3 ≤ Y ∧ Y ≤ n ∧
    ∀ q ∈ n.primeFactors,
      q.Prime ∧ 3 ≤ q ∧ 1 ≤ n.factorization q ∧ q ≤ Y ∧
      (∀ r ∈ (σ 1 (q ^ n.factorization q)).primeFactors, r ≤ Y) := by
  intro Y
  have hn_pos : 0 < n := hperf.2
  have hn_ne0 : n ≠ 0 := hn_pos.ne'
  have hn_ne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ
    omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn_ne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hmf_pr, hmf_dvd⟩
  have hodd_ge3 : ∀ q : ℕ, q.Prime → q ∣ n → 3 ≤ q := by
    intro q hq hqd
    have hq_ne2 : q ≠ 2 := by
      intro h2; rw [h2] at hqd; rcases hodd with ⟨k, hk⟩; rcases hqd with ⟨m, hm⟩; omega
    have := hq.two_le; omega
  have hmf3 : 3 ≤ n.minFac := hodd_ge3 n.minFac hmf_pr hmf_dvd
  have hn3 : 3 ≤ n := le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd)
  have hY3 : 3 ≤ Y := le_trans hmf3 (le_nthLargestPrimeFactor_one_of_mem hmf_mem)
  have hY_le_n : Y ≤ n := by
    dsimp only [Y]; unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    cases hL : n.primeFactors.sort (· ≥ ·) with
    | nil => simp only [List.getD_nil, Nat.zero_le]
    | cons a t =>
      simp only [List.getD_cons_zero]
      have ha_mem : a ∈ n.primeFactors :=
        (Finset.mem_sort (· ≥ ·)).mp (by rw [hL]; exact List.mem_cons_self)
      exact Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors ha_mem)
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  refine ⟨hn3, hY3, hY_le_n, fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := hodd_ge3 q hq_pr hq_dvd
  have he1 : 1 ≤ n.factorization q := (hq_pr.dvd_iff_one_le_factorization hn_ne0).mp hq_dvd
  have hq_le_Y : q ≤ Y := le_nthLargestPrimeFactor_one_of_mem hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne0]
    exact Finset.dvd_prod_of_mem _ hq
  refine ⟨hq_pr, hq3, he1, hq_le_Y, fun r hr ↦ ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_2n : r ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ_dvd
  rcases hr_pr.dvd_mul.mp hr_2n with h2 | hn
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) h2; omega
  · exact le_nthLargestPrimeFactor_one_of_mem
      ((Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hr_pr, hn⟩)

private theorem component_abc_rad_le_m3 {q e : ℕ} (hq : q.Prime) :
    let b := (q - 1) * σ 1 (q ^ e)
    let c := q ^ (e + 1)
    0 < b ∧ 1 + b = c ∧ radical (b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
  intro b c
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
  have hb_pos : 0 < b := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + b = c := one_add_pred_mul_sigma_one_prime_pow hq e
  have hrad_le : radical (b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    have h1 := radical_mul_le hb_pos.ne' (pow_ne_zero (e + 1) hq.ne_zero)
    have h2 := radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q :=
      (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le q 1)
    have h4 : radical c = q := by
      unfold radical
      rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero e) hq, Finset.prod_singleton]
    calc
      radical (b * c) ≤ radical b * radical c := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ e))) * q := by
        rw [h4]; exact Nat.mul_le_mul_right q h2
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ h3)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  exact ⟨hb_pos, hadd, hrad_le⟩

private theorem component_log_abc_of_abc_one_m3 {K₀ : ℝ} (hK₀_pos : 0 < K₀)
    (habc1 : ∀ b c : ℕ, 0 < b → 1 + b = c → (c : ℝ) ≤ K₀ * (radical (b * c) : ℝ) ^ ((3 : ℝ) / 2))
    {q e : ℕ} (hq : q.Prime) :
    ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      Real.log K₀ + 3 * Real.log (q : ℝ) + (3 / 2) * Real.log (radical (σ 1 (q ^ e)) : ℝ) := by
  obtain ⟨hb_pos, hadd, hrad_le⟩ := component_abc_rad_le_m3 (e := e) hq
  have habc := habc1 ((q - 1) * σ 1 (q ^ e)) (q ^ (e + 1)) hb_pos hadd
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ e)) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (((q - 1) * σ 1 (q ^ e)) * q ^ (e + 1)) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ) := by exact_mod_cast hrad_le
  have hpow_le : ((q ^ (e + 1) : ℕ) : ℝ) ≤
      K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ)) ^ ((3 : ℝ) / 2) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)) hK₀_pos.le)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq.pos (e + 1))) hpow_le
  rw [Nat.cast_pow, Real.log_pow,
    Real.log_mul hK₀_pos.ne'
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
    Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
    Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
    Real.log_pow] at hlog
  push_cast at hlog ⊢
  linarith

private theorem log_radical_sigma_prime_pow_le_reduced_tau_split_m3 {q L Y : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : 2 ≤ L) (hY : q ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        4 * (reducedTau L : ℝ) * Real.sqrt (Real.log (q : ℝ) * (Y : ℝ) * Real.log (Y : ℝ)) := by
  have h := log_radical_prod_sigma_same_L_le_reduced_tau_split (k := 1) (by decide)
    (q := fun _ : Fin 1 ↦ q) (fun i j _ ↦ Subsingleton.elim i j)
    (fun _ ↦ ⟨hq, hq3, hY⟩) hL (fun _ ↦ hSmooth)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
    Finset.sum_const, nsmul_eq_mul, Nat.cast_one, one_mul] using h

private theorem opn_frequent_exponent_cap_reduced_tau_m3
    (hJR : JointRadicalBoundStmt) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) :
    ∃ M : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ L : ℕ, 2 ≤ L →
          M ≤ (n.primeFactors.filter (fun q : ℕ ↦
            α * Real.log (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.log (q : ℝ) ∧
            n.factorization q + 1 = L)).card →
          (L : ℝ) ≤ C₀ + 8 * (reducedTau L : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) / ((k : ℝ) * α)) := by
  classical
  obtain ⟨P, C, hP, hC_pos, hbound⟩ := hJR k ((1 : ℝ) / 4) (by norm_num)
  let M : ℕ := P.totalDegree + k
  let C₀ : ℝ := 2 * (max 0 (Real.log C) + 2 + Real.log 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ max 0 (Real.log C) := le_max_left _ _; dsimp only [C₀]; linarith
  refine ⟨M, C₀, hC₀_pos, fun n hodd hperf L hL hcard ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  set S := n.primeFactors.filter
    (fun q : ℕ ↦ α * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L)
  let φ : ℕ → ℚ := fun q ↦ (1 : ℚ) / ((q ^ L : ℕ) : ℚ)
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro q₁ _ q₂ _ heq
    dsimp only [φ] at heq; rw [one_div, one_div, inv_inj] at heq
    exact Nat.pow_left_injective (by omega : L ≠ 0) (by exact_mod_cast heq)
  let A : Finset ℚ := S.image φ
  have hA_card : P.totalDegree + k ≤ A.card := by
    rw [Finset.card_image_of_injOn hφ_inj]; exact hcard
  obtain ⟨x, hx_inj, hx_mem, hx_ne0⟩ :=
    exists_inj_mvPolynomial_aeval_ne_zero k P hP A hA_card
  have hex_q : ∀ i : Fin k, ∃ q ∈ S, φ q = x i := fun i ↦ Finset.mem_image.mp (hx_mem i)
  let q : Fin k → ℕ := fun i ↦ Classical.choose (hex_q i)
  have hq_memS : ∀ i : Fin k, q i ∈ S := fun i ↦ (Classical.choose_spec (hex_q i)).1
  have hq_φ : ∀ i : Fin k, φ (q i) = x i := fun i ↦ (Classical.choose_spec (hex_q i)).2
  have hq_inj : Function.Injective q := fun i j hij ↦
    hx_inj (by rw [← hq_φ i, ← hq_φ j, hij])
  have hq_all : ∀ i : Fin k, (q i).Prime ∧ 3 ≤ q i ∧ q i ≤ Y_nat ∧
      α * Real.log Y ≤ Real.log (q i : ℝ) ∧ n.factorization (q i) = L - 1 ∧
      ∀ r ∈ (σ 1 ((q i) ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    intro i
    obtain ⟨hmem_n, hlog_i, hL_i⟩ := Finset.mem_filter.mp (hq_memS i)
    obtain ⟨hpr, h3, _, hleY, hSm⟩ := hq_props (q i) hmem_n
    have heq : n.factorization (q i) = L - 1 := by omega
    refine ⟨hpr, h3, hleY, hlog_i, heq, ?_⟩; rwa [← heq]
  let a_fn : Fin k → ℕ := fun _ ↦ 1
  let b_fn : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (L - 1))
  let c_fn : Fin k → ℕ := fun i ↦ (q i) ^ L
  have habc_i : ∀ i : Fin k, 0 < b_fn i ∧ 1 + b_fn i = c_fn i := by
    intro i
    have h := component_abc_rad_le_m3 (e := L - 1) (hq_all i).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
    exact ⟨h.1, h.2.1⟩
  have haeval_ne0 : MvPolynomial.aeval (fun i ↦ (a_fn i : ℚ) / (c_fn i : ℚ)) P ≠ 0 := by
    have hfun : (fun i : Fin k ↦ (a_fn i : ℚ) / (c_fn i : ℚ)) = x := by
      ext i; simpa only [a_fn, c_fn, Nat.cast_one, φ] using hq_φ i
    rwa [hfun]
  have hjr := hbound a_fn b_fn c_fn
    (fun _ ↦ Nat.one_pos) (fun i ↦ (habc_i i).1) (fun i ↦ (habc_i i).2)
    (fun i ↦ Nat.coprime_one_left (b_fn i)) haeval_ne0
  have hprod_split :
      ∏ i : Fin k, a_fn i * b_fn i * c_fn i =
        (∏ i : Fin k, ((q i - 1) * (q i) ^ L)) * ∏ i : Fin k, σ 1 ((q i) ^ (L - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [a_fn, b_fn, c_fn]; ring
  have hfac1_ne0 : ∀ i : Fin k, (q i - 1) * (q i) ^ L ≠ 0 := fun i ↦ by
    have hq3 := (hq_all i).2.1
    exact (Nat.mul_pos (by omega) (pow_pos (hq_all i).1.pos L)).ne'
  have hσ_ne0 : ∀ i : Fin k, σ 1 ((q i) ^ (L - 1)) ≠ 0 := fun i ↦ by
    rw [sigma_one_prime_pow (hq_all i).1]
    exact (Finset.sum_pos (fun j _ ↦ pow_pos (hq_all i).1.pos j)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).ne'
  have hrad_joint_le :
      radical (∏ i : Fin k, a_fn i * b_fn i * c_fn i) ≤
        (∏ i : Fin k, (q i) ^ 2) * radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) := by
    rw [hprod_split]
    have hne_fac1 : (∏ i : Fin k, ((q i - 1) * (q i) ^ L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hfac1_ne0 i
    have hne_σ : (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hσ_ne0 i
    have h1 := radical_mul_le hne_fac1 hne_σ
    have h2 : radical (∏ i : Fin k, ((q i - 1) * (q i) ^ L)) ≤ ∏ i : Fin k, (q i) ^ 2 := by
      calc
        radical (∏ i : Fin k, ((q i - 1) * (q i) ^ L))
            ≤ ∏ i : Fin k, radical ((q i - 1) * (q i) ^ L) :=
              radical_prod_le_m3 Finset.univ _ fun i _ ↦ hfac1_ne0 i
        _ ≤ ∏ i : Fin k, (q i) ^ 2 := by
              refine Finset.prod_le_prod fun i _ ↦ ?_
              have hq1_pos : 0 < q i - 1 := by have := (hq_all i).2.1; omega
              have hr1 := radical_mul_le hq1_pos.ne' (pow_ne_zero L (hq_all i).1.ne_zero)
              have hr2 : radical (q i - 1) ≤ q i :=
                (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le _ 1)
              have hr3 : radical ((q i) ^ L) = q i := by
                unfold radical
                rw [Nat.primeFactors_prime_pow (by omega : L ≠ 0) (hq_all i).1,
                  Finset.prod_singleton]
              rw [hr3] at hr1; rw [sq]
              exact hr1.trans (Nat.mul_le_mul_right _ hr2)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  set Slog : ℝ := ∑ i : Fin k, Real.log (q i : ℝ)
  have hSlog_ge_kα : (k : ℝ) * α * Real.log Y ≤ Slog := by
    calc
      (k : ℝ) * α * Real.log Y = ∑ _i : Fin k, (α * Real.log Y) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin k, Real.log (q i : ℝ) := Finset.sum_le_sum fun i _ ↦ (hq_all i).2.2.2.1
  have hSlog_ge_one : 1 ≤ Slog := by
    calc
      (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      _ = ∑ _i : Fin k, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin k, Real.log (q i : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact (lt_of_lt_of_le one_lt_log_three_m3
              (Real.log_le_log (by norm_num) (by exact_mod_cast (hq_all i).2.1))).le
  have hSlog_pos : 0 < Slog := by linarith
  have hprod_c_pos : (0 : ℝ) < ∏ i : Fin k, (c_fn i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (pow_pos (hq_all i).1.pos L)
  have hrad_σ_pos : (0 : ℝ) < (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hσ_ne0 i)).2
  have hq2_prod_pos : (0 : ℝ) < ∏ i : Fin k, ((q i : ℝ) ^ 2) :=
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hq_all i).1.pos) 2
  have hjr_le : (∏ i : Fin k, (c_fn i : ℝ)) ^ (1 - (1 : ℝ) / 4) ≤
      C * ((∏ i : Fin k, ((q i : ℝ) ^ 2)) *
        (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ)) := by
    have hcast : (radical (∏ i : Fin k, a_fn i * b_fn i * c_fn i) : ℝ) ≤
        (∏ i : Fin k, ((q i : ℝ) ^ 2)) *
          (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ) := by
      have h : ((radical (∏ i : Fin k, a_fn i * b_fn i * c_fn i) : ℕ) : ℝ) ≤
          (((∏ i : Fin k, (q i) ^ 2) * radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℕ) : ℝ) := by
        exact_mod_cast hrad_joint_le
      simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] using h
    exact hjr.trans (mul_le_mul_of_nonneg_left hcast hC_pos.le)
  have hlog_jr := Real.log_le_log (Real.rpow_pos_of_pos hprod_c_pos _) hjr_le
  rw [Real.log_rpow hprod_c_pos,
    Real.log_prod fun i _ ↦ Nat.cast_ne_zero.mpr (pow_ne_zero L (hq_all i).1.ne_zero),
    Real.log_mul hC_pos.ne' (mul_pos hq2_prod_pos hrad_σ_pos).ne',
    Real.log_mul hq2_prod_pos.ne' hrad_σ_pos.ne',
    Real.log_prod fun i _ ↦ (pow_pos (Nat.cast_pos.mpr (hq_all i).1.pos) 2).ne'] at hlog_jr
  have hLHS_log : ∑ i : Fin k, Real.log (c_fn i : ℝ) = (L : ℝ) * Slog := by
    have hcongr : ∑ i : Fin k, Real.log (c_fn i : ℝ) =
        ∑ i : Fin k, (L : ℝ) * Real.log (q i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [c_fn]; rw [Nat.cast_pow, Real.log_pow]
    rw [hcongr, ← Finset.mul_sum]
  have hq2_log : ∑ i : Fin k, Real.log ((q i : ℝ) ^ 2) = 2 * Slog := by
    have hcongr : ∑ i : Fin k, Real.log ((q i : ℝ) ^ 2) =
        ∑ i : Fin k, 2 * Real.log (q i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_pow]; push_cast; ring
    rw [hcongr, ← Finset.mul_sum]
  rw [hLHS_log, hq2_log] at hlog_jr
  have hsplit := log_radical_prod_sigma_same_L_le_reduced_tau_split hk hq_inj
    (fun i ↦ ⟨(hq_all i).1, (hq_all i).2.1, (hq_all i).2.2.1⟩) hL
    (fun i ↦ (hq_all i).2.2.2.2.2)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogL_le : Real.log (L : ℝ) ≤ (1 / 4) * (L : ℝ) + Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 4))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith
  have hsqrt_le : Real.sqrt (Slog * Y * Real.log Y) ≤ Real.sqrt (Y / ((k : ℝ) * α)) * Slog := by
    have hmul : Slog * Y * Real.log Y ≤ (Y / ((k : ℝ) * α)) * Slog ^ 2 := by
      have hkα_pos : 0 < (k : ℝ) * α := by positivity
      have h1 : Y * Real.log Y ≤ (Y / ((k : ℝ) * α)) * Slog := by
        calc
          Y * Real.log Y = (Y / ((k : ℝ) * α)) * ((k : ℝ) * α * Real.log Y) := by
            field_simp [hkα_pos.ne']
          _ ≤ (Y / ((k : ℝ) * α)) * Slog :=
            mul_le_mul_of_nonneg_left hSlog_ge_kα (div_nonneg hY_pos.le hkα_pos.le)
      have h3 := mul_le_mul_of_nonneg_left h1 hSlog_pos.le
      nlinarith
    calc
      Real.sqrt (Slog * Y * Real.log Y)
          ≤ Real.sqrt ((Y / ((k : ℝ) * α)) * Slog ^ 2) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (Y / ((k : ℝ) * α)) * Real.sqrt (Slog ^ 2) := Real.sqrt_mul (by positivity) _
      _ = Real.sqrt (Y / ((k : ℝ) * α)) * Slog := by rw [Real.sqrt_sq hSlog_pos.le]
  have hC_term : Real.log C ≤ max 0 (Real.log C) * Slog :=
    (le_max_right 0 (Real.log C)).trans (le_mul_of_one_le_right (le_max_left 0 _) hSlog_ge_one)
  have hlogL_term : Real.log (L : ℝ) ≤ ((1 / 4) * (L : ℝ) + Real.log 4) * Slog :=
    hlogL_le.trans (le_mul_of_one_le_right (by positivity) hSlog_ge_one)
  have hred_term : 4 * (reducedTau L : ℝ) * Real.sqrt (Slog * Y * Real.log Y) ≤
      (4 * (reducedTau L : ℝ) * Real.sqrt (Y / ((k : ℝ) * α))) * Slog := by
    have h := mul_le_mul_of_nonneg_left hsqrt_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (Nat.cast_nonneg (reducedTau L)))
    linarith
  have hmul_Slog : (1 / 2) * (L : ℝ) * Slog ≤
      (max 0 (Real.log C) + 2 + Real.log 4 +
        4 * (reducedTau L : ℝ) * Real.sqrt (Y / ((k : ℝ) * α))) * Slog := by
    dsimp only [Y, Slog] at hsplit hred_term hlog_jr ⊢; linarith
  have hdiv_Slog := le_of_mul_le_mul_right hmul_Slog hSlog_pos
  dsimp only [C₀, Y] at hdiv_Slog ⊢; linarith

private theorem opn_baseline_exp_bound_reduced_tau_m3 (hJR : JointRadicalBoundStmt) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) ≤
          A₁ + 12 * (reducedTau (n.factorization q + 1) : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
              Real.log (nthLargestPrimeFactor n 1 : ℝ)) := by
  obtain ⟨K₀, hK₀_pos, habc1⟩ := abc_one_of_jointRadicalBound hJR
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_m3
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _; dsimp only [A₁]; linarith
  refine ⟨A₁, hA₁_pos, fun n hodd hperf q hq ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
  set e : ℕ := n.factorization q
  set L : ℕ := e + 1
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) hYR3))
  have hlog_abc := component_log_abc_of_abc_one_m3 hK₀_pos habc1 (e := e) hq_pr
  have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    have : L - 1 = e := by omega
    rwa [this]
  have hsplit := log_radical_sigma_prime_pow_le_reduced_tau_split_m3 hq_pr hq3 hL2 hq_le_Y hSmooth'
  have he_eq : L - 1 = e := by omega
  rw [he_eq] at hsplit
  have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith
  have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
    (le_max_right 0 (Real.log K₀)).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
  have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
      ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
    hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
  have hsqrt_q_le : Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤
      Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ) := by
    rw [show Real.log (q : ℝ) * Y * Real.log Y = (Y * Real.log Y) * Real.log (q : ℝ) by ring,
      Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
    have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
      (Real.sqrt_le_left hlogq_pos.le).mpr
        (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hmul : (L : ℝ) * Real.log (q : ℝ) ≤
      (A₁ + 12 * (reducedTau L : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
    have h6 : 6 * (reducedTau L : ℝ) * Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤
        6 * (reducedTau L : ℝ) * (Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_q_le (by positivity)
    dsimp only [A₁, Y, L] at h6 hsplit hlog_abc hlogL_term ⊢; linarith
  exact le_of_mul_le_mul_right hmul hlogq_pos

/-! ### Block 1 — All-OPN Sub-Polynomial `3/2` Wall & Partial-Sum `reducedTau` Little-`o(Y^{3/2})` -/

/-- **All-OPN sub-polynomial `3/2` wall from `JointRadicalBoundStmt` ALONE**
(ZERO `EffectiveABC`, ZERO GRH, ZERO `Poly`!):
replacing the `EffectiveABC` call in `opn_subpoly_three_halves_all_exp_of_abc` by
`abc_one_of_jointRadicalBound hJR` yields the full sub-polynomial `3/2` wall for ALL OPNs. -/
theorem opn_subpoly_three_halves_all_exp_of_jointRadical
    (hJR : JointRadicalBoundStmt) :
    ∃ Y₀ : ℕ, ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → Y₀ ≤ nthLargestPrimeFactor n 1 →
        (∀ q ∈ n.primeFactors,
          ((n.factorization q + 1 : ℕ) : ℝ) ≤
            Real.sqrt (nthLargestPrimeFactor n 1 : ℝ) *
              Real.exp (C₁ * Real.log (nthLargestPrimeFactor n 1 : ℝ) /
                Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ)))) ∧
        Real.log (n : ℝ) ≤
          (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) *
            Real.exp (C₁ * Real.log (nthLargestPrimeFactor n 1 : ℝ) /
              Real.log (Real.log (nthLargestPrimeFactor n 1 : ℝ))) ∧
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
          Real.exp (-(C₂ * Real.log (Real.log (n : ℝ)) /
            Real.log (Real.log (Real.log (n : ℝ))))) ≤
          (nthLargestPrimeFactor n 1 : ℝ) := by
  obtain ⟨K₀, hK₀_pos, habc1⟩ := abc_one_of_jointRadicalBound hJR
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / 2) (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_m3
  let A₀ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₀_pos : 0 < A₀ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _; dsimp only [A₀]; linarith
  let C₁' : ℝ := max 0 (Real.log (A₀ + 3)) + 440
  let C₁ : ℝ := C₁' + 2
  have hC₁'_pos : 0 < C₁' := by
    have : 0 ≤ max 0 (Real.log (A₀ + 3)) := le_max_left _ _; dsimp only [C₁']; linarith
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  let Y₀ : ℕ := max 21 (Nat.ceil (((A₀ + 3) * Cτ) ^ 2))
  refine ⟨Y₀, C₁, C₁, hC₁_pos, hC₁_pos, fun n hodd hperf hY₀ ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨hn3, _, hY_le_n, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  have hY21 : 21 ≤ Y_nat := le_trans (le_max_left 21 _) hY₀
  have hYR21 : (21 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY21
  have hY_pos : 0 < Y := by linarith
  have hAC_le_Y : ((A₀ + 3) * Cτ) ^ 2 ≤ Y := by
    have h1 : (Nat.ceil (((A₀ + 3) * Cτ) ^ 2) : ℝ) ≤ Y := by
      dsimp only [Y]; exact_mod_cast le_trans (le_max_right 21 _) hY₀
    exact (Nat.le_ceil _).trans h1
  set u : ℝ := Real.log Y
  set X : ℝ := Real.log u
  have hu_gt3 : 3 < u := lt_of_lt_of_le three_lt_log_21_m3 (Real.log_le_log (by norm_num) hYR21)
  have hu_pos : 0 < u := by linarith
  have hX_gt1 : 1 < X :=
    lt_of_lt_of_le one_lt_log_log_21_m3
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_m3)
        (Real.log_le_log (by norm_num) hYR21))
  have hX_pos : 0 < X := lt_trans zero_lt_one hX_gt1
  have hu_div_X_ge2 : 2 ≤ u / X := two_le_div_log_m3 (by linarith)
  have hsqrt_Yu_ge1 : 1 ≤ Real.sqrt (Y * u) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hL_bound' : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ Real.sqrt Y * Real.exp (C₁' * u / X) := by
    intro q hq
    obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    set e : ℕ := n.factorization q
    set L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) (by exact_mod_cast hq3))
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
    have hlog_abc := component_log_abc_of_abc_one_m3 hK₀_pos habc1 (e := e) hq_pr
    have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
      have : L - 1 = e := by omega
      rwa [this]
    have hsplit := log_radical_sigma_prime_pow_le_order_split hq_pr hq3 hL2 hq_le_Y hSmooth'
    have he_eq : L - 1 = e := by omega
    rw [he_eq] at hsplit
    have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h; linarith
    have hsqrt_q_le : Real.sqrt (Y * u * Real.log (q : ℝ)) ≤
        Real.sqrt (Y * u) * Real.log (q : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg hY_pos.le hu_pos.le)]
      have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
        (Real.sqrt_le_left hlogq_pos.le).mpr
          (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
      (le_max_right 0 (Real.log K₀)).trans (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
    have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
        ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
      hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
    have hmul_logq : (L : ℝ) * Real.log (q : ℝ) ≤
        (max 0 (Real.log K₀) + 3 + (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 +
          (3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * u)) * Real.log (q : ℝ) := by
      have h32 : (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * u * Real.log (q : ℝ))) ≤
          ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * u)) * Real.log (q : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsqrt_q_le
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) (Nat.cast_nonneg L.divisors.card))
        linarith
      dsimp only [Y, u, L] at h32 hsplit hlog_abc hlogL_term ⊢; linarith
    have hL_lin : (L : ℝ) ≤ A₀ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * u) := by
      have h := le_of_mul_le_mul_right hmul_logq hlogq_pos
      dsimp only [A₀]; linarith
    have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
      exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩ : 1 ≤ L.divisors.card)
    have hL_prod : (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * u) := by
      have hA_mul : A₀ ≤ A₀ * ((L.divisors.card : ℝ) * Real.sqrt (Y * u)) :=
        le_mul_of_one_le_right hA₀_pos.le (one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_Yu_ge1)
      linarith
    -- Crude polynomial cap `L ≤ Y ^ 3` from `τ(L) ≤ Cτ * √L`
    have hL_le_Ycube : (L : ℝ) ≤ Y ^ (3 : ℕ) := by
      have htau_sqrt : (L.divisors.card : ℝ) ≤ Cτ * Real.sqrt (L : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact hτ L (by omega)
      have hL_sqrt : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) ≤
          ((A₀ + 3) * Cτ * Real.sqrt (Y * u)) * Real.sqrt (L : ℝ) := by
        rw [Real.mul_self_sqrt hL_pos.le]
        calc
          (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * u) := hL_prod
          _ ≤ (A₀ + 3) * (Cτ * Real.sqrt (L : ℝ)) * Real.sqrt (Y * u) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htau_sqrt (by linarith)) (Real.sqrt_nonneg _)
          _ = ((A₀ + 3) * Cτ * Real.sqrt (Y * u)) * Real.sqrt (L : ℝ) := by ring
      have hsqrt_L : Real.sqrt (L : ℝ) ≤ (A₀ + 3) * Cτ * Real.sqrt (Y * u) :=
        le_of_mul_le_mul_right hL_sqrt (Real.sqrt_pos.mpr hL_pos)
      have hsq : (L : ℝ) ≤ ((A₀ + 3) * Cτ) ^ 2 * (Y * u) := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_L 2
        rw [Real.sq_sqrt hL_pos.le, mul_pow, Real.sq_sqrt (mul_nonneg hY_pos.le hu_pos.le)] at h
        exact h
      have hu_le_Y : u ≤ Y := by linarith [Real.log_le_sub_one_of_pos hY_pos]
      have hYu_le : Y * u ≤ Y ^ (2 : ℕ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hu_le_Y hY_pos.le
      calc
        (L : ℝ) ≤ ((A₀ + 3) * Cτ) ^ 2 * (Y * u) := hsq
        _ ≤ Y * Y ^ (2 : ℕ) := mul_le_mul hAC_le_Y hYu_le (mul_nonneg hY_pos.le hu_pos.le) hY_pos.le
        _ = Y ^ (3 : ℕ) := by ring
    have hlog_tau_le : Real.log (L.divisors.card : ℝ) ≤ 438 * u / X := by
      by_cases hL21 : 21 ≤ L
      · have hwig := log_tau_le_wigert_explicit hL21
        have hlogL_gt3 : 3 < Real.log (L : ℝ) :=
          lt_of_lt_of_le three_lt_log_21_m3 (Real.log_le_log (by norm_num) (by exact_mod_cast hL21))
        have hlogL_le : Real.log (L : ℝ) ≤ 3 * u := by
          have h := Real.log_le_log hL_pos hL_le_Ycube
          rw [Real.log_pow] at h; push_cast at h; exact h
        have hmono : Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤
            (3 * u) / Real.log (3 * u) :=
          div_log_le_div_log_m3 (lt_trans exp_one_lt_three_m3 hlogL_gt3).le hlogL_le
        have hstep : (3 * u) / Real.log (3 * u) ≤ (3 * u) / X :=
          div_le_div_of_nonneg_left (by positivity) hX_pos (Real.log_le_log hu_pos (by linarith))
        have h146 : 146 * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            146 * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
        have h438 : 146 * ((3 * u) / X) = 438 * u / X := by ring
        rw [h146] at hwig
        linarith [mul_le_mul_of_nonneg_left (hmono.trans hstep) (by norm_num : (0 : ℝ) ≤ 146)]
      · have htau_le21 : (L.divisors.card : ℝ) ≤ 21 := by
          have h1 := Nat.card_divisors_le_self L; exact_mod_cast (show L.divisors.card ≤ 21 by omega)
        have hlog_le : Real.log (L.divisors.card : ℝ) ≤ 20 :=
          (Real.log_le_log (by linarith) htau_le21).trans
            (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21)])
        have h438 : 438 * u / X = 438 * (u / X) := by ring
        linarith
    have hlog_div : Real.log ((L : ℝ) / Real.sqrt Y) ≤ C₁' * u / X := by
      have hsqrtY_pos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY_pos
      have hdiv_le : (L : ℝ) / Real.sqrt Y ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt u := by
        rw [div_le_iff₀ hsqrtY_pos, mul_assoc,
          show Real.sqrt u * Real.sqrt Y = Real.sqrt (Y * u) by
            rw [Real.sqrt_mul hY_pos.le, mul_comm]]
        exact hL_prod
      have hlog := Real.log_le_log (div_pos hL_pos hsqrtY_pos) hdiv_le
      rw [Real.log_mul (mul_pos (by linarith) (by linarith)).ne' (Real.sqrt_pos.mpr hu_pos).ne',
        Real.log_mul (by linarith : (A₀ + 3 : ℝ) ≠ 0) (by linarith : (L.divisors.card : ℝ) ≠ 0),
        Real.log_sqrt hu_pos.le] at hlog
      have hA_term : Real.log (A₀ + 3) ≤ max 0 (Real.log (A₀ + 3)) * (u / X) :=
        (le_max_right 0 _).trans (le_mul_of_one_le_right (le_max_left 0 _) (by linarith))
      have hX_term : X / 2 ≤ 2 * (u / X) := by
        have h := log_le_four_mul_div_log_m3 (by linarith : 1 < u)
        have h4 : 4 * u / X = 4 * (u / X) := by ring
        linarith
      have h438 : 438 * u / X = 438 * (u / X) := by ring
      have hC1' : C₁' * u / X = (max 0 (Real.log (A₀ + 3)) + 440) * (u / X) := by
        dsimp only [C₁']; ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_div
    rw [Real.exp_log (div_pos hL_pos (Real.sqrt_pos.mpr hY_pos)),
      div_le_iff₀ (Real.sqrt_pos.mpr hY_pos)] at hexp
    linarith
  have hpart1 : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ Real.sqrt Y * Real.exp (C₁ * u / X) := by
    intro q hq
    have hexp_mono : Real.exp (C₁' * u / X) ≤ Real.exp (C₁ * u / X) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp only [C₁]; linarith) hu_pos.le) hX_pos.le)
    exact (hL_bound' q hq).trans (mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg Y))
  have hpart2 : Real.log (n : ℝ) ≤ Y ^ ((3 : ℝ) / 2) * Real.exp (C₁ * u / X) := by
    have hsub : n.primeFactors ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
    have hcard_le : (n.primeFactors.card : ℝ) ≤ 4 * Y / u :=
      le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (primeCounting_le_four_mul_div_log (by omega))
    have h4_le_exp : (4 : ℝ) ≤ Real.exp (2 * u / X) := by
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; push_cast
        linarith [log_two_le_one_m3]
      have h2_le : (2 : ℝ) ≤ 2 * u / X := by
        have h1 : 2 * u / X = 2 * (u / X) := by ring
        linarith
      have h := Real.exp_le_exp.mpr (hlog4.trans h2_le)
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 4)] at h
    have hY32 : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,
        show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hY_pos]; congr 1; norm_num
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ n.primeFactors, (Real.sqrt Y * Real.exp (C₁' * u / X) * u) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
            have h1 : (n.factorization q : ℝ) ≤ Real.sqrt Y * Real.exp (C₁' * u / X) :=
              le_trans (by exact_mod_cast Nat.le_succ _) (hL_bound' q hq)
            have h2 : Real.log (q : ℝ) ≤ u :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) (by dsimp only [Y]; exact_mod_cast hq_le_Y)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (n.primeFactors.card : ℝ) * (Real.sqrt Y * Real.exp (C₁' * u / X) * u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Y / u) * (Real.sqrt Y * Real.exp (C₁' * u / X) * u) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (Y * Real.sqrt Y) * (4 * Real.exp (C₁' * u / X)) := by field_simp [hu_pos.ne']
      _ ≤ Y ^ ((3 : ℝ) / 2) * (Real.exp (2 * u / X) * Real.exp (C₁' * u / X)) := by
            rw [hY32]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h4_le_exp (Real.exp_pos _).le)
              (Real.rpow_nonneg hY_pos.le _)
      _ = Y ^ ((3 : ℝ) / 2) * Real.exp (C₁ * u / X) := by
            rw [← Real.exp_add]; congr 2; dsimp only [C₁]; ring
  have hpart3 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
      Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
        Real.log (Real.log (Real.log (n : ℝ))))) ≤ Y := by
    have hn21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hY21 hY_le_n
    have hlogn_gt3 : 3 < Real.log (n : ℝ) :=
      lt_of_lt_of_le three_lt_log_21_m3 (Real.log_le_log (by norm_num) hn21)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglogn_gt1 : 1 < Real.log (Real.log (n : ℝ)) :=
      lt_of_lt_of_le one_lt_log_log_21_m3
        (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_m3)
          (Real.log_le_log (by norm_num) hn21))
    have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one hloglogn_gt1
    have hlogloglogn_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) := Real.log_pos hloglogn_gt1
    by_cases hY_ge : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ Y
    · have hexp_le1 : Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
          Real.log (Real.log (Real.log (n : ℝ))))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ C₁ * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) := by
          positivity
        linarith
      calc
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
            Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
              Real.log (Real.log (Real.log (n : ℝ)))))
            ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (Real.rpow_nonneg hlogn_pos.le _)
        _ ≤ Y := by rwa [mul_one]
    · push Not at hY_ge
      have hY_le_logn : Y ≤ Real.log (n : ℝ) := by
        have hpow_le : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ Real.log (n : ℝ) := by
          calc
            (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (n : ℝ) := Real.rpow_one _
        linarith
      have hmono : u / X ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) :=
        div_log_le_div_log_m3 (lt_trans exp_one_lt_three_m3 hu_gt3).le (Real.log_le_log hY_pos hY_le_logn)
      have hrpow := Real.rpow_le_rpow hlogn_pos.le hpart2 (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [Real.mul_rpow (Real.rpow_nonneg hY_pos.le _) (Real.exp_pos _).le,
        ← Real.rpow_mul hY_pos.le, show ((3 : ℝ) / 2) * (2 / 3) = 1 by norm_num, Real.rpow_one,
        ← Real.exp_mul] at hrpow
      have hexp_arg : (C₁ * u / X) * (2 / 3) ≤
          C₁ * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) := by
        have h1 : (C₁ * u / X) * (2 / 3) ≤ C₁ * (u / X) := by
          have : 0 ≤ C₁ * (u / X) := by positivity
          have heq : (C₁ * u / X) * (2 / 3) = (2 / 3) * (C₁ * (u / X)) := by ring
          linarith
        have h2 := mul_le_mul_of_nonneg_left hmono hC₁_pos.le
        have heq2 : C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) =
            C₁ * Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) := by ring
        linarith
      have hstep : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤
          Y * Real.exp (C₁ * Real.log (Real.log (n : ℝ)) /
            Real.log (Real.log (Real.log (n : ℝ)))) :=
        hrpow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) hY_pos.le)
      set E : ℝ := Real.exp (C₁ * Real.log (Real.log (n : ℝ)) /
        Real.log (Real.log (Real.log (n : ℝ))))
      have hE_pos : 0 < E := Real.exp_pos _
      rw [Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hE_pos.le)
      rwa [mul_assoc, mul_inv_cancel₀ hE_pos.ne', mul_one] at hmul
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Partial-sum `reducedTau ≤ T₀` little-`o(Y^{3/2})` wall from `JointRadicalBoundStmt` ALONE**
(ZERO global `reducedTau` hypothesis, ZERO `EffectiveABC`, ZERO GRH, ZERO `Poly`!):
for every `T₀ ≥ 1` and `ε > 0`, there exists `Y₀ : ℕ` such that every OPN `n` with
`Y₀ ≤ P₁(n)` satisfies
`∑_{q ∈ n.primeFactors, reducedTau (v_q + 1) ≤ T₀} v_q * log q ≤ ε * P₁(n) ^ (3 / 2)`. -/
theorem opn_reduced_tau_partial_sum_little_o_three_halves_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (_hT₀ : 1 ≤ T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n →
      Y₀ ≤ nthLargestPrimeFactor n 1 →
      ∑ q ∈ n.primeFactors.filter (fun q ↦ reducedTau (n.factorization q + 1) ≤ T₀),
        (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ε * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_reduced_tau_m3 hJR
  let k : ℕ := Nat.ceil ((256 * (T₀ : ℝ) / ε) ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨M, C₀, hC₀_pos, hfreq⟩ :=
    opn_frequent_exponent_cap_reduced_tau_m3 hJR hk1 (α := (1 : ℝ) / 4) (by norm_num)
  let B₀ : ℝ := A₁ + 12 * (T₀ : ℝ)
  have hB₀_pos : 0 < B₀ := by positivity
  let Y₁ : ℕ := Nat.ceil ((256 * B₀ / ε) ^ 2) + 1
  let Y₂ : ℕ := Nat.ceil ((256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4) + 1
  let Y₃ : ℕ := Nat.ceil ((16 * C₀ / ε) ^ 2) + 1
  let Y₀ : ℕ := max 3 (max Y₁ (max Y₂ Y₃))
  refine ⟨Y₀, fun n hodd hperf hY₀ ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  have hlogY_sq_le : (Real.log Y) ^ 2 ≤ 64 * Y ^ ((1 : ℝ) / 4) := by
    have hlogY_le_8 : Real.log Y ≤ 8 * Y ^ ((1 : ℝ) / 8) := by
      have h := log_le_inv_mul_rpow_m3 hY_pos (by norm_num : (0 : ℝ) < 1 / 8)
      simpa only [one_div, inv_inv] using h
    have hsq := pow_le_pow_left₀ hlogY_pos.le hlogY_le_8 2
    have hrhs : (8 * Y ^ ((1 : ℝ) / 8)) ^ 2 = 64 * Y ^ ((1 : ℝ) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hY_pos.le]
      norm_num
    linarith
  let L_max : ℝ := B₀ * Real.sqrt (Y * Real.log Y)
  have hLmax_pos : 0 < L_max := mul_pos hB₀_pos (Real.sqrt_pos.mpr (mul_pos hY_pos hlogY_pos))
  set S_good := n.primeFactors.filter (fun q ↦ reducedTau (n.factorization q + 1) ≤ T₀)
  have hbase_L : ∀ q ∈ S_good, ((n.factorization q + 1 : ℕ) : ℝ) ≤ L_max := by
    intro q hq
    obtain ⟨hqm, hred_nat⟩ := Finset.mem_filter.mp hq
    have h2 := hbase n hodd hperf q hqm
    have hred_q : (reducedTau (n.factorization q + 1) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hred_nat
    have hA_mul : A₁ ≤ A₁ * Real.sqrt (Y * Real.log Y) :=
      le_mul_of_one_le_right hA₁_pos.le hsqrt_YlogY_ge1
    have hT_mul : 12 * (reducedTau (n.factorization q + 1) : ℝ) * Real.sqrt (Y * Real.log Y) ≤
        12 * (T₀ : ℝ) * Real.sqrt (Y * Real.log Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hred_q (by norm_num)) (Real.sqrt_nonneg _)
    dsimp only [L_max, B₀, Y] at hA_mul hT_mul ⊢; linarith
  set S_small := S_good.filter (fun q : ℕ ↦ Real.log (q : ℝ) < (1 / 4) * Real.log Y)
  set S_big := S_good.filter (fun q : ℕ ↦ (1 / 4) * Real.log Y ≤ Real.log (q : ℝ))
  set S_rare := S_big.filter (fun q ↦
    (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M)
  set S_freq := S_big.filter (fun q ↦
    M ≤ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card)
  -- Piece 1: Small primes (`≤ (ε / 4) * Y ^ (3 / 2)`)
  have hsmall_bound :
      ∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_le : (S_small.card : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := by
      have hsub : S_small ⊆ Finset.Icc 1 (Nat.floor (Y ^ ((1 : ℝ) / 4))) := by
        intro q hq
        obtain ⟨hqg, hlt⟩ := Finset.mem_filter.mp hq
        have hq_pr := (hq_props q (Finset.mem_filter.mp hqg).1).1
        have hlt_rpow : (q : ℝ) < Y ^ ((1 : ℝ) / 4) := by
          rw [← Real.log_rpow hY_pos] at hlt
          have hexp := Real.exp_lt_exp.mpr hlt
          rwa [Real.exp_log (Nat.cast_pos.mpr hq_pr.pos),
            Real.exp_log (Real.rpow_pos_of_pos hY_pos _)] at hexp
        exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, Nat.le_floor hlt_rpow.le⟩
      have hnat : S_small.card ≤ Nat.floor (Y ^ ((1 : ℝ) / 4)) := by
        calc
          S_small.card ≤ (Finset.Icc 1 (Nat.floor (Y ^ ((1 : ℝ) / 4)))).card :=
            Finset.card_le_card hsub
          _ = Nat.floor (Y ^ ((1 : ℝ) / 4)) := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.rpow_nonneg hY_pos.le _))
    have hsqrt_le : Real.sqrt (Y * Real.log Y) * Real.log Y ≤ Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2 := by
      rw [Real.sqrt_mul hY_pos.le, Real.sqrt_eq_rpow]
      have hsr : Real.sqrt (Real.log Y) ≤ Real.log Y :=
        (Real.sqrt_le_left hlogY_pos.le).mpr
          (by rw [sq]; exact le_mul_of_one_le_right hlogY_pos.le hlogY_gt1.le)
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsr (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))) hlogY_pos.le
      nlinarith
    have hsqrtY_ge : 256 * B₀ / ε ≤ Y ^ ((1 : ℝ) / 2) := by
      have hY_ge_Y1 : (256 * B₀ / ε) ^ 2 ≤ Y := by
        have h2 : (Y₁ : ℝ) ≤ Y := by
          dsimp only [Y]; exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY₀
        dsimp only [Y₁] at h2; push_cast at h2; linarith [Nat.le_ceil ((256 * B₀ / ε) ^ 2)]
      rw [← Real.sqrt_eq_rpow]; exact (Real.le_sqrt (by positivity) hY_pos.le).mpr hY_ge_Y1
    calc
      ∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_small, (L_max * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqg := (Finset.mem_filter.mp hq).1
            have hqm := (Finset.mem_filter.mp hqg).1
            have hq_pr := (hq_props q hqm).1
            exact mul_le_mul (le_trans (by exact_mod_cast Nat.le_succ _) (hbase_L q hqg))
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLmax_pos.le
      _ = (S_small.card : ℝ) * (L_max * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2)) :=
            mul_le_mul hcard_le (by dsimp only [L_max]; nlinarith)
              (by positivity) (Real.rpow_nonneg hY_pos.le _)
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (64 * Y ^ ((1 : ℝ) / 4)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlogY_sq_le (Real.rpow_nonneg hY_pos.le _)) hB₀_pos.le)
              (Real.rpow_nonneg hY_pos.le _)
      _ = 64 * B₀ * (Y ^ ((1 : ℝ) / 4) * Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * B₀ * Y := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos,
              show (1 : ℝ) / 4 + 1 / 2 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      _ ≤ (ε / 4) * (Y ^ ((1 : ℝ) / 2) * Y) := by
            have h1 : 64 * B₀ ≤ (ε / 4) * Y ^ ((1 : ℝ) / 2) := by
              have h2 := mul_le_mul_of_nonneg_left hsqrtY_ge (by positivity : (0 : ℝ) ≤ ε / 4)
              have h3 : (ε / 4) * (256 * B₀ / ε) = 64 * B₀ := by field_simp [hε.ne']; ring
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hY_pos.le; linarith
      _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
            congr 1
            rw [show Y ^ ((1 : ℝ) / 2) * Y = Y ^ ((1 : ℝ) / 2) * Y ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hY_pos]; congr 1; norm_num
  -- Piece 2: Large primes with rare exponents (`≤ (ε / 4) * Y ^ (3 / 2)`)
  have hrare_bound :
      ∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_rare : (S_rare.card : ℝ) ≤ (M : ℝ) * L_max := by
      have hmaps : ∀ q ∈ S_rare, n.factorization q + 1 ∈ Finset.Icc 1 (Nat.floor L_max) := by
        intro q hq
        have hqg := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.le_floor (hbase_L q hqg)⟩
      have hfib_le : ∀ L ∈ Finset.Icc 1 (Nat.floor L_max),
          (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).card ≤ M := by
        intro L _
        by_cases hne : (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).Nonempty
        · obtain ⟨q₀, hq₀⟩ := hne
          obtain ⟨hq₀_rare, hq₀_L⟩ := Finset.mem_filter.mp hq₀
          have hlt := (Finset.mem_filter.mp hq₀_rare).2
          rw [hq₀_L] at hlt
          have hsub : S_rare.filter (fun q ↦ n.factorization q + 1 = L) ⊆
              S_big.filter (fun r ↦ n.factorization r + 1 = L) := fun r hr ↦ by
            obtain ⟨hr_rare, hrL⟩ := Finset.mem_filter.mp hr
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr_rare).1, hrL⟩
          exact le_trans (Finset.card_le_card hsub) hlt.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le M
      have hnat : S_rare.card ≤ Nat.floor L_max * M := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc
          ∑ L ∈ Finset.Icc 1 (Nat.floor L_max),
              (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).card
              ≤ ∑ _L ∈ Finset.Icc 1 (Nat.floor L_max), M := Finset.sum_le_sum hfib_le
          _ = Nat.floor L_max * M := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      calc
        (S_rare.card : ℝ) ≤ (Nat.floor L_max : ℝ) * (M : ℝ) := by exact_mod_cast hnat
        _ ≤ L_max * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le hLmax_pos.le) (Nat.cast_nonneg M)
        _ = (M : ℝ) * L_max := mul_comm _ _
    have hY14_ge : 256 * (M : ℝ) * B₀ ^ 2 / ε ≤ Y ^ ((1 : ℝ) / 4) := by
      have hY_ge_Y2 : (256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4 ≤ Y := by
        have h2 : (Y₂ : ℝ) ≤ Y := by
          dsimp only [Y]
          exact_mod_cast le_trans (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))) hY₀
        dsimp only [Y₂] at h2; push_cast at h2
        linarith [Nat.le_ceil ((256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4)]
      have h1 := Real.rpow_le_rpow (by positivity) hY_ge_Y2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hLmax_sq : L_max ^ 2 = B₀ ^ 2 * (Y * Real.log Y) := by
      dsimp only [L_max]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hY_pos.le hlogY_pos.le)]
    calc
      ∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_rare, (L_max * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqg := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            have hqm := (Finset.mem_filter.mp hqg).1
            have hq_pr := (hq_props q hqm).1
            exact mul_le_mul (le_trans (by exact_mod_cast Nat.le_succ _) (hbase_L q hqg))
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLmax_pos.le
      _ = (S_rare.card : ℝ) * (L_max * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M : ℝ) * L_max) * (L_max * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_rare (by positivity)
      _ = (M : ℝ) * B₀ ^ 2 * Y * (Real.log Y) ^ 2 := by
            rw [show (M : ℝ) * L_max * (L_max * Real.log Y) = (M : ℝ) * L_max ^ 2 * Real.log Y by ring,
              hLmax_sq]; ring
      _ ≤ (M : ℝ) * B₀ ^ 2 * Y * (64 * Y ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hlogY_sq_le (by positivity)
      _ = 64 * (M : ℝ) * B₀ ^ 2 * (Y * Y ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ (ε / 4) * Y ^ ((1 : ℝ) / 4) * (Y * Y ^ ((1 : ℝ) / 4)) := by
            have h1 : 64 * (M : ℝ) * B₀ ^ 2 ≤ (ε / 4) * Y ^ ((1 : ℝ) / 4) := by
              have h2 := mul_le_mul_of_nonneg_left hY14_ge (by positivity : (0 : ℝ) ≤ ε / 4)
              have h3 : (ε / 4) * (256 * (M : ℝ) * B₀ ^ 2 / ε) = 64 * (M : ℝ) * B₀ ^ 2 := by
                field_simp [hε.ne']; ring
              linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
            rw [show (ε / 4) * Y ^ ((1 : ℝ) / 4) * (Y * Y ^ ((1 : ℝ) / 4)) =
              (ε / 4) * (Y ^ ((1 : ℝ) / 4) * Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 4)) by
                rw [Real.rpow_one]; ring,
              ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 2; norm_num
  -- Piece 3: Large primes with frequent exponents (`≤ (ε / 2) * Y ^ (3 / 2)`)
  have hfreq_bound :
      ∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ (ε / 2) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_freq : (S_freq.card : ℝ) ≤ 4 * Y / Real.log Y := by
      have hsub : S_freq ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
        intro q hq
        have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hqm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (primeCounting_le_four_mul_div_log (by omega))
    have hterm_freq : ∀ q ∈ S_freq,
        (n.factorization q : ℝ) ≤ C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
      intro q hq
      obtain ⟨hq_big, hM_card⟩ := Finset.mem_filter.mp hq
      have hqg := (Finset.mem_filter.mp hq_big).1
      obtain ⟨hqm, hred_nat⟩ := Finset.mem_filter.mp hqg
      set L := n.factorization q + 1
      have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.1; omega
      have hsub_all : S_big.filter (fun r : ℕ ↦ n.factorization r + 1 = L) ⊆
          n.primeFactors.filter (fun r : ℕ ↦
            (1 / 4) * Real.log Y ≤ Real.log (r : ℝ) ∧ n.factorization r + 1 = L) := by
        intro r hr
        obtain ⟨hr_big, hrL⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr_good, hr_log⟩ := Finset.mem_filter.mp hr_big
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr_good).1, hr_log, hrL⟩
      have hcap := hfreq n hodd hperf L hL2 (le_trans hM_card (Finset.card_le_card hsub_all))
      have hred_q : (reducedTau L : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hred_nat
      have hsqrt_eq : Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 4))) =
          (2 / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show Y / ((k : ℝ) * ((1 : ℝ) / 4)) = (4 / (k : ℝ)) * Y by field_simp [hk_pos.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h1 : (n.factorization q : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_succ _
      have h2 : 8 * (reducedTau L : ℝ) * Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 4))) ≤
          (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
        rw [hsqrt_eq]
        calc
          8 * (reducedTau L : ℝ) * ((2 / Real.sqrt (k : ℝ)) * Real.sqrt Y)
              ≤ 8 * (T₀ : ℝ) * ((2 / Real.sqrt (k : ℝ)) * Real.sqrt Y) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hred_q (by norm_num)) (by positivity)
          _ = (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by ring
      dsimp only [Y] at hcap h2 ⊢; linarith
    have h64_le : 64 * (T₀ : ℝ) / Real.sqrt (k : ℝ) ≤ ε / 4 := by
      have hk_ge : (256 * (T₀ : ℝ) / ε) ^ 2 ≤ (k : ℝ) := by
        dsimp only [k]; push_cast; linarith [Nat.le_ceil ((256 * (T₀ : ℝ) / ε) ^ 2)]
      have hsqrtk_ge := (Real.le_sqrt (by positivity) (Nat.cast_nonneg k)).mpr hk_ge
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
      have h1 := mul_le_mul_of_nonneg_left hsqrtk_ge (by positivity : (0 : ℝ) ≤ ε / 4)
      have h2 : (ε / 4) * (256 * (T₀ : ℝ) / ε) = 64 * (T₀ : ℝ) := by field_simp [hε.ne']; ring
      linarith
    have hYsqrtY : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,
        show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hY_pos]; congr 1; norm_num
    have h4C₀_le : 4 * C₀ * Y ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
      have hY_ge_Y3 : (16 * C₀ / ε) ^ 2 ≤ Y := by
        have h2 : (Y₃ : ℝ) ≤ Y := by
          dsimp only [Y]
          exact_mod_cast le_trans (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _))) hY₀
        dsimp only [Y₃] at h2; push_cast at h2; linarith [Nat.le_ceil ((16 * C₀ / ε) ^ 2)]
      have hsqrtY_ge3 := (Real.le_sqrt (by positivity) hY_pos.le).mpr hY_ge_Y3
      have h1 : 4 * C₀ ≤ (ε / 4) * Real.sqrt Y := by
        have h2 := mul_le_mul_of_nonneg_left hsqrtY_ge3 (by positivity : (0 : ℝ) ≤ ε / 4)
        have h3 : (ε / 4) * (16 * C₀ / ε) = 4 * C₀ := by field_simp [hε.ne']; ring
        linarith
      calc
        4 * C₀ * Y ≤ ((ε / 4) * Real.sqrt Y) * Y := mul_le_mul_of_nonneg_right h1 hY_pos.le
        _ = (ε / 4) * (Y * Real.sqrt Y) := by ring
        _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by rw [hYsqrtY]
    calc
      ∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_freq,
              ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
            have hq_pr := (hq_props q hqm).1
            exact mul_le_mul (hterm_freq q hq)
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (S_freq.card : ℝ) *
            ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Y / Real.log Y) *
            ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_freq (by positivity)
      _ = 4 * C₀ * Y + (64 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Y ^ ((3 : ℝ) / 2) := by
            rw [← hYsqrtY]; field_simp [hlogY_pos.ne']; ring
      _ ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) + (ε / 4) * Y ^ ((3 : ℝ) / 2) :=
            add_le_add h4C₀_le (mul_le_mul_of_nonneg_right h64_le (Real.rpow_nonneg hY_pos.le _))
      _ = (ε / 2) * Y ^ ((3 : ℝ) / 2) := by ring
  have hsum_good :
      ∑ q ∈ S_good, (n.factorization q : ℝ) * Real.log (q : ℝ) =
        (∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S_good
      (fun q : ℕ ↦ Real.log (q : ℝ) < (1 / 4) * Real.log Y)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hbig_eq :
        S_good.filter (fun q : ℕ ↦ ¬ Real.log (q : ℝ) < (1 / 4) * Real.log Y) = S_big := by
      ext q; simp only [S_big, Finset.mem_filter, not_lt]
    have h2 := (Finset.sum_filter_add_sum_filter_not S_big
      (fun q ↦ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hfreq_eq : S_big.filter
        (fun q ↦ ¬ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M) =
        S_freq := by
      ext q; simp only [S_freq, Finset.mem_filter, not_lt]
    rw [h1, hbig_eq, h2, hfreq_eq, add_assoc]
  rw [hsum_good]
  linarith

/-! ### Block 2 — Model M3 Critical `θ = 2/3` Sublinear-Exception Kill & Triple-Extremal Concentration -/

/-- **Model M3 critical `θ = 2/3` sublinear-exception kill (`JointRadicalBoundStmt` alone)**:
for every `T₀ ≥ 1`, `0 ≤ β < 1`, `C₁ > 0`, and `c > 0`, only finitely many odd perfect numbers
(including all of Model M3 `p₁ ∈ {3, 5, 7}`) have at most `C₁ * P₁(n) ^ β` prime factors with
`T₀ < reducedTau (v_q(n) + 1)` and satisfy `P₁(n) ≤ c * (log n) ^ (2 / 3)`. -/
theorem finite_sublinear_high_reduced_tau_critical_two_thirds_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (hT₀ : 1 ≤ T₀)
    {β C₁ c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC₁ : 0 < C₁) (hc : 0 < c) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      ((n.primeFactors.filter (fun q ↦ T₀ < reducedTau (n.factorization q + 1))).card : ℝ) ≤
        C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)}.Finite := by
  have _ := hβ0
  let ε : ℝ := 1 / (4 * c ^ ((3 : ℝ) / 2))
  have hε : 0 < ε := by positivity
  let γ : ℝ := (1 - β) / 2
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  obtain ⟨Y₁, hpart_good⟩ :=
    opn_reduced_tau_partial_sum_little_o_three_halves_of_jointRadical hJR T₀ hT₀ hε
  obtain ⟨Y₂, K₁, _, hK₁_pos, _, hsubpoly⟩ := opn_subpoly_three_halves_all_exp_of_jointRadical hJR
  let Y₃ : ℕ := Nat.ceil (Real.exp (Real.exp (2 * K₁ / γ))) + 1
  let Y₄ : ℕ := Nat.ceil (((2 * C₁) / (γ * ε)) ^ (1 / γ)) + 1
  let Y₀ : ℕ := max 21 (max Y₁ (max Y₂ (max Y₃ Y₄)))
  refine (dickson_odd_perfect_omega_le_finite Y₀).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hcard_bad, hP1_le⟩
  obtain ⟨hn3, _, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_m3
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
  have hY_lt : Y_nat < Y₀ := by
    by_contra hge
    push Not at hge
    have hY21 : (21 : ℝ) ≤ Y := by
      dsimp only [Y]; exact_mod_cast le_trans (le_max_left 21 _) hge
    have hY_pos : 0 < Y := by linarith
    have hY_ge1 : Y₁ ≤ Y_nat := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    have hY_ge2 : Y₂ ≤ Y_nat :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hge
    have hY_ge3 : Real.exp (Real.exp (2 * K₁ / γ)) ≤ Y := by
      have h1 : (Y₃ : ℝ) ≤ Y := by
        dsimp only [Y]
        exact_mod_cast le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hge
      dsimp only [Y₃] at h1; push_cast at h1; linarith [Nat.le_ceil (Real.exp (Real.exp (2 * K₁ / γ)))]
    have hY_ge4 : ((2 * C₁) / (γ * ε)) ^ (1 / γ) ≤ Y := by
      have h1 : (Y₄ : ℝ) ≤ Y := by
        dsimp only [Y]
        exact_mod_cast le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hge
      dsimp only [Y₄] at h1; push_cast at h1; linarith [Nat.le_ceil (((2 * C₁) / (γ * ε)) ^ (1 / γ))]
    have hgood := hpart_good n hodd hperf hY_ge1
    have hexp_all := (hsubpoly n hodd hperf hY_ge2).1
    have hsubpoly_le : Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) ≤ Y ^ (γ / 2) := by
      have hdiv : K₁ / (γ / 2) = 2 * K₁ / γ := by field_simp [hγ.ne']
      exact exp_subpoly_le_rpow_m3 hK₁_pos (by positivity) hY21 (hdiv ▸ hY_ge3)
    have hlogY_le : Real.log Y ≤ (2 / γ) * Y ^ (γ / 2) := by
      have h := log_le_inv_mul_rpow_m3 hY_pos (by positivity : 0 < γ / 2)
      rwa [show 1 / (γ / 2) = 2 / γ by field_simp [hγ.ne']] at h
    have hYγ_ge : 2 * C₁ / γ ≤ ε * Y ^ γ := by
      have h := Real.rpow_le_rpow (by positivity) hY_ge4 hγ.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h
      have hmul := mul_le_mul_of_nonneg_left h hε.le
      have hsimp : ε * ((2 * C₁) / (γ * ε)) = 2 * C₁ / γ := by field_simp [hε.ne', hγ.ne']
      linarith
    set S_bad := n.primeFactors.filter (fun q ↦ T₀ < reducedTau (n.factorization q + 1))
    have hbad : ∑ q ∈ S_bad, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ε * Y ^ ((3 : ℝ) / 2) := by
      calc
        ∑ q ∈ S_bad, (n.factorization q : ℝ) * Real.log (q : ℝ)
            ≤ ∑ _q ∈ S_bad, (Real.sqrt Y *
                Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) * Real.log Y) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hqm := (Finset.mem_filter.mp hq).1
              have hq_pr := (hq_props q hqm).1
              exact mul_le_mul (le_trans (by exact_mod_cast Nat.le_succ _) (hexp_all q hqm))
                (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                  (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
                (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
        _ = (S_bad.card : ℝ) *
              (Real.sqrt Y * Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) * Real.log Y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ * Y ^ β) * (Y ^ ((1 : ℝ) / 2) * Y ^ (γ / 2) * ((2 / γ) * Y ^ (γ / 2))) := by
              rw [Real.sqrt_eq_rpow]
              have h1 := mul_le_mul hsubpoly_le hlogY_le
                (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hY_pos.le _)
              have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))
              have h3 : Y ^ ((1 : ℝ) / 2) * (Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) *
                  Real.log Y) =
                  Y ^ ((1 : ℝ) / 2) * Real.exp (K₁ * Real.log Y / Real.log (Real.log Y)) *
                    Real.log Y := by ring
              have h4 : Y ^ ((1 : ℝ) / 2) * (Y ^ (γ / 2) * ((2 / γ) * Y ^ (γ / 2))) =
                  Y ^ ((1 : ℝ) / 2) * Y ^ (γ / 2) * ((2 / γ) * Y ^ (γ / 2)) := by ring
              rw [h3, h4] at h2
              exact mul_le_mul hcard_bad h2 (by positivity) (by positivity)
        _ = (2 * C₁ / γ) * (Y ^ β * Y ^ ((1 : ℝ) / 2) * Y ^ (γ / 2) * Y ^ (γ / 2)) := by ring
        _ ≤ (ε * Y ^ γ) * (Y ^ β * Y ^ ((1 : ℝ) / 2) * Y ^ (γ / 2) * Y ^ (γ / 2)) :=
              mul_le_mul_of_nonneg_right hYγ_ge (by positivity)
        _ = ε * Y ^ ((3 : ℝ) / 2) := by
              rw [mul_assoc, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos,
                ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
              congr 2; dsimp only [γ]; ring
    have hsplit_sum :
        Real.log (n : ℝ) =
          (∑ q ∈ n.primeFactors.filter (fun q ↦ reducedTau (n.factorization q + 1) ≤ T₀),
            (n.factorization q : ℝ) * Real.log (q : ℝ)) +
          (∑ q ∈ S_bad, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
      rw [opn_log_eq_sum_factorization hperf]
      have h1 := (Finset.sum_filter_add_sum_filter_not n.primeFactors
        (fun q ↦ reducedTau (n.factorization q + 1) ≤ T₀)
        (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
      have hbad_eq : n.primeFactors.filter (fun q ↦ ¬ reducedTau (n.factorization q + 1) ≤ T₀) =
          S_bad := by
        ext q; simp only [S_bad, Finset.mem_filter, not_le]
      rw [h1, hbad_eq]
    have hY32_le : Y ^ ((3 : ℝ) / 2) ≤ c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hP1_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rwa [Real.mul_rpow hc.le (Real.rpow_nonneg hlogn_pos.le _),
        ← Real.rpow_mul hlogn_pos.le, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num,
        Real.rpow_one] at h
    have hhalf : 2 * ε * Y ^ ((3 : ℝ) / 2) ≤ (1 / 2) * Real.log (n : ℝ) := by
      calc
        2 * ε * Y ^ ((3 : ℝ) / 2) ≤ 2 * ε * (c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hY32_le (by positivity)
        _ = (1 / 2) * Real.log (n : ℝ) := by
          dsimp only [ε]; field_simp [(Real.rpow_pos_of_pos hc ((3 : ℝ) / 2)).ne']; ring
    linarith
  have homega_le : omega n ≤ Y₀ := by
    unfold omega
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y₀ := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, le_trans hq_le_Y hY_lt.le⟩
    calc
      n.primeFactors.card ≤ (Finset.Icc 1 Y₀).card := Finset.card_le_card hsub
      _ = Y₀ := by rw [Nat.card_Icc]; omega
  exact ⟨hodd, hperf, homega_le⟩

open Classical in
/-- **Triple-extremal mass & cardinality concentration at critical `θ = 2/3`
(`JointRadicalBoundStmt` alone)**:
for every `T₀ ≥ 1`, `η ∈ (0, 1/2)`, `ε ∈ (0, 1)`, and `c > 0`, every sufficiently large OPN
satisfying `P₁(n) ≤ c * (log n) ^ (2 / 3)` concentrates at least `(1 - ε) * log n` of its
logarithmic mass on primes `q ∈ S_ext` simultaneously satisfying:
- `Y ^ (1 - η) < q`,
- `Y ^ (1 / 2 - η) < v_q(n)`,
- `T₀ < reducedTau (v_q(n) + 1)` (hence `2 ≤ omega (v_q(n) + 1)`),
and `Y / exp(C₂ * log Y / log log Y) ≤ |S_ext|`. -/
theorem opn_critical_two_thirds_triple_extremal_concentration_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (hT₀ : 1 ≤ T₀)
    {η ε c : ℝ} (hη0 : 0 < η) (hη : η < 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) :
    ∃ Y₀ : ℕ, ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        Y₀ ≤ nthLargestPrimeFactor n 1 →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) →
        let Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
        let S_ext := n.primeFactors.filter (fun q : ℕ ↦
          Y ^ (1 - η) < (q : ℝ) ∧
          Y ^ ((1 : ℝ) / 2 - η) < (n.factorization q : ℝ) ∧
          T₀ < reducedTau (n.factorization q + 1))
        (1 - ε) * Real.log (n : ℝ) ≤
          ∑ q ∈ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) ∧
        Y / Real.exp (C₂ * Real.log Y / Real.log (Real.log Y)) ≤ (S_ext.card : ℝ) ∧
        (∀ q ∈ S_ext, 2 ≤ omega (n.factorization q + 1)) := by
  have _ := hη
  let δm : ℝ := ε / (3 * c ^ ((3 : ℝ) / 2))
  have hδm : 0 < δm := by positivity
  obtain ⟨Y_red, hpart_red⟩ :=
    opn_reduced_tau_partial_sum_little_o_three_halves_of_jointRadical hJR T₀ hT₀ hδm
  obtain ⟨Y_sub, K₁, _, hK₁_pos, _, hsubpoly⟩ := opn_subpoly_three_halves_all_exp_of_jointRadical hJR
  let D : ℝ := max 1 (c ^ ((3 : ℝ) / 2) / (1 - ε))
  have hD_ge1 : 1 ≤ D := le_max_left _ _
  have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD_ge1
  let C₂ : ℝ := K₁ + Real.log D + 4
  have hC₂_pos : 0 < C₂ := by dsimp only [C₂]; linarith
  let Y₁ : ℕ := Nat.ceil (Real.exp (Real.exp (4 * K₁ / η))) + 1
  let Y₂ : ℕ := Nat.ceil ((4 / (η * δm)) ^ (2 / η)) + 1
  let Y₃ : ℕ := Nat.ceil ((4 / δm) ^ (1 / η)) + 1
  let Y₀ : ℕ := max 21 (max Y_red (max Y_sub (max Y₁ (max Y₂ Y₃))))
  refine ⟨Y₀, C₂, hC₂_pos, fun n hodd hperf hY₀ hP1_le ↦ ?_⟩
  dsimp only
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨hn3, _, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  have hY21_nat : 21 ≤ Y_nat := le_trans (le_max_left 21 _) hY₀
  have hY21 : (21 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY21_nat
  have hY_pos : 0 < Y := by linarith
  set u : ℝ := Real.log Y
  set X : ℝ := Real.log u
  have hu_gt3 : 3 < u := lt_of_lt_of_le three_lt_log_21_m3 (Real.log_le_log (by norm_num) hY21)
  have hu_pos : 0 < u := by linarith
  have hX_pos : 0 < X :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_log_21_m3
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_m3)
        (Real.log_le_log (by norm_num) hY21)))
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_m3
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
  have hY32_le : Y ^ ((3 : ℝ) / 2) ≤ c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
    have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hP1_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [Real.mul_rpow hc.le (Real.rpow_nonneg hlogn_pos.le _),
      ← Real.rpow_mul hlogn_pos.le, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num,
      Real.rpow_one] at h
  have hY_ge_red : Y_red ≤ Y_nat := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY₀
  have hY_ge_sub : Y_sub ≤ Y_nat :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hY₀
  have hY_ge1 : Real.exp (Real.exp (4 * K₁ / η)) ≤ Y := by
    have h1 : (Y₁ : ℝ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hY₀
    dsimp only [Y₁] at h1; push_cast at h1; linarith [Nat.le_ceil (Real.exp (Real.exp (4 * K₁ / η)))]
  have hY_ge2 : (4 / (η * δm)) ^ (2 / η) ≤ Y := by
    have h1 : (Y₂ : ℝ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast le_trans (le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hY₀
    dsimp only [Y₂] at h1; push_cast at h1; linarith [Nat.le_ceil ((4 / (η * δm)) ^ (2 / η))]
  have hY_ge3 : (4 / δm) ^ (1 / η) ≤ Y := by
    have h1 : (Y₃ : ℝ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))))) hY₀
    dsimp only [Y₃] at h1; push_cast at h1; linarith [Nat.le_ceil ((4 / δm) ^ (1 / η))]
  have hexp_all := (hsubpoly n hodd hperf hY_ge_sub).1
  set S_ext := n.primeFactors.filter (fun q : ℕ ↦
    Y ^ (1 - η) < (q : ℝ) ∧ Y ^ ((1 : ℝ) / 2 - η) < (n.factorization q : ℝ) ∧
      T₀ < reducedTau (n.factorization q + 1))
  set S₁ := n.primeFactors.filter (fun q : ℕ ↦ (q : ℝ) ≤ Y ^ (1 - η))
  set S₂ := n.primeFactors.filter (fun q : ℕ ↦ (n.factorization q : ℝ) ≤ Y ^ ((1 : ℝ) / 2 - η))
  set S₃ := n.primeFactors.filter (fun q : ℕ ↦ reducedTau (n.factorization q + 1) ≤ T₀)
  -- Bound S₁ (`q ≤ Y ^ (1 - η)`)
  have hS₁ : ∑ q ∈ S₁, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ δm * Y ^ ((3 : ℝ) / 2) := by
    have hcard₁ : (S₁.card : ℝ) ≤ Y ^ (1 - η) := by
      have hsub : S₁ ⊆ Finset.Icc 1 (Nat.floor (Y ^ (1 - η))) := by
        intro q hq
        obtain ⟨hqm, hqle⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_Icc.mpr ⟨(hq_props q hqm).1.one_le, Nat.le_floor hqle⟩
      have hnat : S₁.card ≤ Nat.floor (Y ^ (1 - η)) := by
        calc
          S₁.card ≤ (Finset.Icc 1 (Nat.floor (Y ^ (1 - η)))).card := Finset.card_le_card hsub
          _ = Nat.floor (Y ^ (1 - η)) := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.rpow_nonneg hY_pos.le _))
    have hsub_rpow : Real.exp (K₁ * u / X) ≤ Y ^ (η / 4) := by
      have hdiv : K₁ / (η / 4) = 4 * K₁ / η := by field_simp [hη0.ne']
      exact exp_subpoly_le_rpow_m3 hK₁_pos (by positivity) hY21 (hdiv ▸ hY_ge1)
    have hlogY_le : u ≤ (4 / η) * Y ^ (η / 4) := by
      have h := log_le_inv_mul_rpow_m3 hY_pos (by positivity : 0 < η / 4)
      rwa [show 1 / (η / 4) = 4 / η by field_simp [hη0.ne']] at h
    have h4_le : 4 / η ≤ δm * Y ^ (η / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hY_ge2 (by positivity : 0 ≤ η / 2)
      rw [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη0.ne'],
        Real.rpow_one] at h
      have hmul := mul_le_mul_of_nonneg_left h hδm.le
      have hsimp : δm * (4 / (η * δm)) = 4 / η := by field_simp [hδm.ne', hη0.ne']
      linarith
    calc
      ∑ q ∈ S₁, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S₁, (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp hq).1
            have hq_pr := (hq_props q hqm).1
            exact mul_le_mul (le_trans (by exact_mod_cast Nat.le_succ _) (hexp_all q hqm))
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (S₁.card : ℝ) * (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y ^ (1 - η) * (Y ^ ((1 : ℝ) / 2) * Y ^ (η / 4) * ((4 / η) * Y ^ (η / 4))) := by
            rw [Real.sqrt_eq_rpow]
            have h1 := mul_le_mul hsub_rpow hlogY_le hu_pos.le (Real.rpow_nonneg hY_pos.le _)
            have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))
            have h3 : Y ^ ((1 : ℝ) / 2) * (Real.exp (K₁ * u / X) * u) =
                Y ^ ((1 : ℝ) / 2) * Real.exp (K₁ * u / X) * u := by ring
            have h4 : Y ^ ((1 : ℝ) / 2) * (Y ^ (η / 4) * ((4 / η) * Y ^ (η / 4))) =
                Y ^ ((1 : ℝ) / 2) * Y ^ (η / 4) * ((4 / η) * Y ^ (η / 4)) := by ring
            rw [h3, h4] at h2
            exact mul_le_mul hcard₁ h2 (by positivity) (Real.rpow_nonneg hY_pos.le _)
      _ = (4 / η) * (Y ^ (1 - η) * Y ^ ((1 : ℝ) / 2) * Y ^ (η / 4) * Y ^ (η / 4)) := by ring
      _ ≤ (δm * Y ^ (η / 2)) * (Y ^ (1 - η) * Y ^ ((1 : ℝ) / 2) * Y ^ (η / 4) * Y ^ (η / 4)) :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = δm * Y ^ ((3 : ℝ) / 2) := by
            rw [mul_assoc, ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos,
              ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 2; ring
  -- Bound S₂ (`v_q ≤ Y ^ (1/2 - η)`)
  have hS₂ : ∑ q ∈ S₂, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ δm * Y ^ ((3 : ℝ) / 2) := by
    have hcard₂ : (S₂.card : ℝ) ≤ 4 * Y / u := by
      have hsub : S₂ ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
        intro q hq
        have hqm := (Finset.mem_filter.mp hq).1
        obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hqm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
        (primeCounting_le_four_mul_div_log (by omega))
    have h4_le : 4 ≤ δm * Y ^ η := by
      have h := Real.rpow_le_rpow (by positivity) hY_ge3 hη0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη0.ne', Real.rpow_one] at h
      have hmul := mul_le_mul_of_nonneg_left h hδm.le
      have hsimp : δm * (4 / δm) = 4 := by field_simp [hδm.ne']
      linarith
    calc
      ∑ q ∈ S₂, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S₂, (Y ^ ((1 : ℝ) / 2 - η) * u) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨hqm, hvq⟩ := Finset.mem_filter.mp hq
            have hq_pr := (hq_props q hqm).1
            exact mul_le_mul hvq
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (Real.rpow_nonneg hY_pos.le _)
      _ = (S₂.card : ℝ) * (Y ^ ((1 : ℝ) / 2 - η) * u) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Y / u) * (Y ^ ((1 : ℝ) / 2 - η) * u) :=
            mul_le_mul_of_nonneg_right hcard₂ (by positivity)
      _ = 4 * (Y * Y ^ ((1 : ℝ) / 2 - η)) := by field_simp [hu_pos.ne']
      _ ≤ (δm * Y ^ η) * (Y * Y ^ ((1 : ℝ) / 2 - η)) :=
            mul_le_mul_of_nonneg_right h4_le (by positivity)
      _ = δm * Y ^ ((3 : ℝ) / 2) := by
            rw [mul_assoc,
              show Y ^ η * (Y * Y ^ ((1 : ℝ) / 2 - η)) =
                Y ^ η * Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2 - η) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 2; ring
  -- Bound S₃ (`reducedTau (v_q + 1) ≤ T₀`)
  have hS₃ : ∑ q ∈ S₃, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ δm * Y ^ ((3 : ℝ) / 2) :=
    hpart_red n hodd hperf hY_ge_red
  -- Combine complement mass bound -> Conjunct 1
  have hterm_nn : ∀ q ∈ n.primeFactors, 0 ≤ (n.factorization q : ℝ) * Real.log (q : ℝ) := fun q hq ↦
    mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by exact_mod_cast (hq_props q hq).1.one_le))
  have hcomp_le : ∑ q ∈ n.primeFactors \ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
      ε * Real.log (n : ℝ) := by
    have hcov : n.primeFactors \ S_ext ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro q hq
      obtain ⟨hqm, hnot⟩ := Finset.mem_sdiff.mp hq
      simp only [S_ext, Finset.mem_filter, hqm, true_and] at hnot
      by_cases h1 : (q : ℝ) ≤ Y ^ (1 - η)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqm, h1⟩)
      · by_cases h2 : (n.factorization q : ℝ) ≤ Y ^ ((1 : ℝ) / 2 - η)
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqm, h2⟩))
        · push Not at h1 h2
          have h3 : reducedTau (n.factorization q + 1) ≤ T₀ := by
            by_contra hgt; push Not at hgt; exact hnot ⟨h1, h2, hgt⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqm, h3⟩))
    have hsum_un1 : ∀ A B : Finset ℕ, A ⊆ n.primeFactors → B ⊆ n.primeFactors →
        ∑ q ∈ A ∪ B, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
          (∑ q ∈ A, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
          (∑ q ∈ B, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
      intro A B hA _
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B)
        (f := fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))
      have hinter : 0 ≤ ∑ q ∈ A ∩ B, (n.factorization q : ℝ) * Real.log (q : ℝ) :=
        Finset.sum_nonneg fun q hq ↦ hterm_nn q (hA (Finset.mem_inter.mp hq).1)
      linarith
    have hsub1 : S₁ ⊆ n.primeFactors := Finset.filter_subset _ _
    have hsub2 : S₂ ⊆ n.primeFactors := Finset.filter_subset _ _
    have hsub3 : S₃ ⊆ n.primeFactors := Finset.filter_subset _ _
    have hsub23 : S₂ ∪ S₃ ⊆ n.primeFactors := Finset.union_subset hsub2 hsub3
    have hsum_comp_le : ∑ q ∈ n.primeFactors \ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        3 * δm * Y ^ ((3 : ℝ) / 2) := by
      calc
        ∑ q ∈ n.primeFactors \ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ)
            ≤ ∑ q ∈ S₁ ∪ (S₂ ∪ S₃), (n.factorization q : ℝ) * Real.log (q : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov fun q hq _ ↦
                hterm_nn q ((Finset.union_subset hsub1 hsub23) hq)
        _ ≤ (∑ q ∈ S₁, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
              (∑ q ∈ S₂ ∪ S₃, (n.factorization q : ℝ) * Real.log (q : ℝ)) :=
              hsum_un1 S₁ (S₂ ∪ S₃) hsub1 hsub23
        _ ≤ (∑ q ∈ S₁, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
              ((∑ q ∈ S₂, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
                (∑ q ∈ S₃, (n.factorization q : ℝ) * Real.log (q : ℝ))) :=
              add_le_add le_rfl (hsum_un1 S₂ S₃ hsub2 hsub3)
        _ ≤ 3 * δm * Y ^ ((3 : ℝ) / 2) := by linarith
    calc
      ∑ q ∈ n.primeFactors \ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ 3 * δm * Y ^ ((3 : ℝ) / 2) := hsum_comp_le
      _ ≤ 3 * δm * (c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hY32_le (by positivity)
      _ = ε * Real.log (n : ℝ) := by
            dsimp only [δm]; field_simp [(Real.rpow_pos_of_pos hc ((3 : ℝ) / 2)).ne']
  have hmass : (1 - ε) * Real.log (n : ℝ) ≤
      ∑ q ∈ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
    have htot := Finset.sum_sdiff (s₁ := S_ext) (s₂ := n.primeFactors)
      (f := fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ)) (Finset.filter_subset _ _)
    rw [← opn_log_eq_sum_factorization hperf] at htot
    linarith
  -- Conjunct 2: Lower bound on `S_ext.card`
  have hcard_ext : Y / Real.exp (C₂ * u / X) ≤ (S_ext.card : ℝ) := by
    have hsum_ub : ∑ q ∈ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (S_ext.card : ℝ) * (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
      calc
        ∑ q ∈ S_ext, (n.factorization q : ℝ) * Real.log (q : ℝ)
            ≤ ∑ _q ∈ S_ext, (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hqm := (Finset.mem_filter.mp hq).1
              have hq_pr := (hq_props q hqm).1
              exact mul_le_mul (le_trans (by exact_mod_cast Nat.le_succ _) (hexp_all q hqm))
                (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                  (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1))
                (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
        _ = (S_ext.card : ℝ) * (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hY32_eq : Y ^ ((3 : ℝ) / 2) = Y * Real.sqrt Y := by
      rw [Real.sqrt_eq_rpow,
        show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hY_pos]; congr 1; norm_num
    have hD_ge_ratio : c ^ ((3 : ℝ) / 2) / (1 - ε) ≤ D := le_max_right _ _
    have h1subε_pos : 0 < 1 - ε := by linarith
    have hc32_pos : 0 < c ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    have hY_le_D : Y * Real.sqrt Y ≤
        D * (S_ext.card : ℝ) * (Real.sqrt Y * Real.exp (K₁ * u / X) * u) := by
      have h1 : Y ^ ((3 : ℝ) / 2) ≤
          (c ^ ((3 : ℝ) / 2) / (1 - ε)) * ((1 - ε) * Real.log (n : ℝ)) := by
        have hsimp : (c ^ ((3 : ℝ) / 2) / (1 - ε)) * ((1 - ε) * Real.log (n : ℝ)) =
            c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by field_simp [h1subε_pos.ne']
        linarith
      have h2 : (c ^ ((3 : ℝ) / 2) / (1 - ε)) * ((1 - ε) * Real.log (n : ℝ)) ≤
          D * ((S_ext.card : ℝ) * (Real.sqrt Y * Real.exp (K₁ * u / X) * u)) :=
        mul_le_mul hD_ge_ratio (hmass.trans hsum_ub) (by positivity) (by linarith)
      rw [← hY32_eq]; linarith
    have hY_le_card : Y ≤ (S_ext.card : ℝ) * (D * u * Real.exp (K₁ * u / X)) := by
      have hmul : Y * Real.sqrt Y ≤
          ((S_ext.card : ℝ) * (D * u * Real.exp (K₁ * u / X))) * Real.sqrt Y := by linarith
      exact le_of_mul_le_mul_right hmul (Real.sqrt_pos.mpr hY_pos)
    have hDu_le_exp : D * u * Real.exp (K₁ * u / X) ≤ Real.exp (C₂ * u / X) := by
      have hDu_eq : D * u = Real.exp (Real.log D + X) := by
        rw [Real.exp_add, Real.exp_log (by linarith), Real.exp_log hu_pos]
      rw [hDu_eq, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have huX_ge2 : 2 ≤ u / X := two_le_div_log_m3 (by linarith)
      have hlogD_le : Real.log D ≤ Real.log D * (u / X) :=
        le_mul_of_one_le_right hlogD_nn (by linarith)
      have hX_le : X ≤ 4 * (u / X) := by
        have h := log_le_four_mul_div_log_m3 (by linarith : 1 < u)
        have h4 : 4 * u / X = 4 * (u / X) := by ring
        linarith
      have hC2_eq : C₂ * u / X = K₁ * u / X + Real.log D * (u / X) + 4 * (u / X) := by
        dsimp only [C₂]; ring
      linarith
    rw [div_le_iff₀ (Real.exp_pos _)]
    exact hY_le_card.trans (mul_le_mul_of_nonneg_left hDu_le_exp (Nat.cast_nonneg _))
  -- Conjunct 3: `∀ q ∈ S_ext, 2 ≤ omega (n.factorization q + 1)`
  have homega2 : ∀ q ∈ S_ext, 2 ≤ omega (n.factorization q + 1) := by
    intro q hq
    have hred_gt : T₀ < reducedTau (n.factorization q + 1) := (Finset.mem_filter.mp hq).2.2.2
    set L : ℕ := n.factorization q + 1
    have hL0 : L ≠ 0 := Nat.succ_ne_zero _
    by_contra hlt
    push Not at hlt
    unfold omega at hlt
    have hcard_le1 : L.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
    · have hemp : L.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      have hL1 : L = 1 := by
        have hprod := Nat.prod_factorization_pow_eq_self hL0
        rw [Finsupp.prod, Nat.support_factorization, hemp, Finset.prod_empty] at hprod
        exact hprod.symm
      have hred1 : reducedTau L = 1 := by
        rw [hL1]; unfold reducedTau; simp only [le_refl, ↓reduceIte]
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; exact Finset.mem_singleton_self p)
      have hL_pow : L = p ^ L.factorization p := by
        have hprod := Nat.prod_factorization_pow_eq_self hL0
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hprod
        exact hprod.symm
      have hred1 : reducedTau L = 1 := by
        rw [hL_pow]; exact reducedTau_prime_pow hp_pr (L.factorization p)
      omega
  exact ⟨hmass, hcard_ext, homega2⟩

/-! ### Block 3 — Unconditional Pure-`ℕ` Unbounded `ℓ`-Power & `ℓ ∤ n` Conservation -/

open Classical in
/-- **Unconditional pure-`ℕ` unbounded `ℓ`-power conservation (ALL odd primes `ℓ ≥ 3`)**:
for every odd perfect number `n` and every odd prime `ℓ`, setting
`D_pow := {q ∈ n.primeFactors : ∃ m ≥ 1, v_q(n) + 1 = ℓ ^ m}`,
`B₁ := {q ∈ D_pow : q % ℓ = 1}`, `B_ne1 := {q ∈ D_pow : q % ℓ ≠ 1}`, and
`H := n.primeFactors \ D_pow`:
1. `|B₁| ≤ ∑_{q ∈ B₁} v_ℓ(v_q(n) + 1) ≤ v_ℓ(n)`;
2. `∏_{q ∈ B_ne1} q^{v_q(n)} ≤ ℓ^{v_ℓ(n)} * ∏_{r ∈ H, r % ℓ = 1} r^{v_r(n)}` (and strictly `<`
   whenever `D_pow.Nonempty`). -/
theorem opn_unbounded_ell_power_conservation_pure_nat
    {n ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    let D_pow := n.primeFactors.filter (fun q ↦ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
    let B₁ := D_pow.filter (fun q ↦ q % ℓ = 1)
    let B_ne1 := D_pow.filter (fun q ↦ q % ℓ ≠ 1)
    let H := n.primeFactors \ D_pow
    B₁.card ≤ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) ∧
    (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) ≤ n.factorization ℓ ∧
    ∏ q ∈ B_ne1, q ^ n.factorization q ≤
      ℓ ^ n.factorization ℓ * ∏ r ∈ H.filter (fun r ↦ r % ℓ = 1), r ^ n.factorization r ∧
    (D_pow.Nonempty →
      ∏ q ∈ B_ne1, q ^ n.factorization q <
        ℓ ^ n.factorization ℓ * ∏ r ∈ H.filter (fun r ↦ r % ℓ = 1), r ^ n.factorization r) := by
  have _ := hodd
  intro D_pow B₁ B_ne1 H
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hD_spec : ∀ q ∈ D_pow, q.Prime ∧ 1 ≤ n.factorization q ∧
      1 ≤ (n.factorization q + 1).factorization ℓ ∧
      n.factorization q + 1 = ℓ ^ ((n.factorization q + 1).factorization ℓ) ∧
      ℓ ∣ n.factorization q + 1 := by
    intro q hq
    obtain ⟨hqm, m, hm1, hmeq⟩ := Finset.mem_filter.mp hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have he1 : 1 ≤ n.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hqm)
    have hfact_eq : (n.factorization q + 1).factorization ℓ = m := by
      rw [hmeq, hℓ.factorization_pow, Finsupp.single_eq_same]
    have hdvd : ℓ ∣ n.factorization q + 1 := by
      rw [hmeq]; exact dvd_pow_self ℓ (by omega)
    exact ⟨hq_pr, he1, hfact_eq ▸ hm1, hfact_eq ▸ hmeq, hdvd⟩
  have hcard_le_sum : B₁.card ≤ ∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun q hq ↦ (hD_spec q (Finset.mem_filter.mp hq).1).2.2.1
  have hsum_le_vℓ : ∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ ≤ n.factorization ℓ := by
    have hsub : B₁ ⊆ n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1 ∧ q % ℓ = 1) := by
      intro q hq
      obtain ⟨hqD, hmod⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqD).1, (hD_spec q hqD).2.2.2.2, hmod⟩
    exact le_trans (Finset.sum_le_sum_of_subset hsub)
      (odd_perfect_ell_valuation_cap_multi_level (k := 1) hperf hℓ hℓ_odd le_rfl).1
  set M := n.primeFactors.filter (fun r ↦ r % ℓ = 1)
  set H₁ := H.filter (fun r ↦ r % ℓ = 1)
  set P_psi : ℕ :=
    ∏ q ∈ D_pow, ∏ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ), psiPrimePow ℓ j q
  have hdisj_BH : Disjoint B₁ H₁ := Finset.disjoint_left.mpr fun q hq1 hq2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq2).1).2 (Finset.mem_filter.mp hq1).1
  have hM_eq : M = B₁ ∪ H₁ := by
    ext r
    simp only [M, B₁, H₁, H, Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hrm, hmod⟩
      by_cases hrD : r ∈ D_pow
      · exact Or.inl ⟨hrD, hmod⟩
      · exact Or.inr ⟨⟨hrm, hrD⟩, hmod⟩
    · rintro (⟨hrD, hmod⟩ | ⟨⟨hrm, _⟩, hmod⟩)
      · exact ⟨(Finset.mem_filter.mp hrD).1, hmod⟩
      · exact ⟨hrm, hmod⟩
  have hM_prod : ∏ r ∈ M, r ^ n.factorization r =
      (∏ q ∈ B₁, q ^ n.factorization q) * ∏ r ∈ H₁, r ^ n.factorization r := by
    rw [hM_eq, Finset.prod_union hdisj_BH]
  have hM_pos : 0 < ∏ r ∈ M, r ^ n.factorization r :=
    Finset.prod_pos fun r hr ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hB₁_pos : 0 < ∏ q ∈ B₁, q ^ n.factorization q :=
    Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos _
  have hP_psi_dvd : P_psi ∣ ∏ r ∈ M, r ^ n.factorization r := by
    have hmt := (odd_perfect_prime_pow_mass_transfer_dvd (k := 1) hperf hℓ hℓ_odd le_rfl).1
    simp only [pow_one] at hmt
    have hsub : D_pow ⊆ n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1) := fun q hq ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (hD_spec q hq).2.2.2.2⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub) hmt
  have hσ_D_eq :
      ∏ q ∈ D_pow, σ 1 (q ^ n.factorization q) =
        ℓ ^ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) * P_psi := by
    have hterm : ∀ q ∈ D_pow,
        σ 1 (q ^ n.factorization q) =
          (if q % ℓ = 1 then ℓ else 1) ^ ((n.factorization q + 1).factorization ℓ) *
            ∏ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ), psiPrimePow ℓ j q := by
      intro q hq
      obtain ⟨hq_pr, _, _, hmeq, _⟩ := hD_spec q hq
      conv_lhs => rw [sigma_one_prime_pow hq_pr, hmeq, ← prod_phiPrimePow_Icc_one]
      have hcongr :
          ∏ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q =
            ∏ j ∈ Finset.Icc 1 ((n.factorization q + 1).factorization ℓ),
              ((if q % ℓ = 1 then ℓ else 1) * psiPrimePow ℓ j q) :=
        Finset.prod_congr rfl fun j _ ↦ phiPrimePow_eq_mul_psiPrimePow hℓ
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not D_pow (fun q ↦ q % ℓ = 1)
      (fun q ↦ (if q % ℓ = 1 then ℓ else 1) ^ ((n.factorization q + 1).factorization ℓ))]
    have h1 : ∏ q ∈ B₁, (if q % ℓ = 1 then ℓ else 1) ^ ((n.factorization q + 1).factorization ℓ) =
        ℓ ^ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      split_ifs with h
      · rfl
      · exact absurd (Finset.mem_filter.mp hq).2 h
    have h2 : ∏ q ∈ D_pow.filter (fun q ↦ ¬ q % ℓ = 1),
        (if q % ℓ = 1 then ℓ else 1) ^ ((n.factorization q + 1).factorization ℓ) = 1 := by
      refine Finset.prod_eq_one fun q hq ↦ ?_
      split_ifs with h
      · exact absurd h (Finset.mem_filter.mp hq).2
      · rw [one_pow]
    rw [h1, h2, mul_one]
  have hσ_le_rhs :
      ∏ q ∈ D_pow, σ 1 (q ^ n.factorization q) ≤
        (∏ q ∈ B₁, q ^ n.factorization q) *
          (ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r) := by
    rw [hσ_D_eq]
    have h1 : ℓ ^ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) ≤ ℓ ^ n.factorization ℓ :=
      Nat.pow_le_pow_right hℓ.pos hsum_le_vℓ
    have h2 : P_psi ≤ ∏ r ∈ M, r ^ n.factorization r := Nat.le_of_dvd hM_pos hP_psi_dvd
    calc
      ℓ ^ (∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ) * P_psi
          ≤ ℓ ^ n.factorization ℓ * ∏ r ∈ M, r ^ n.factorization r := Nat.mul_le_mul h1 h2
      _ = (∏ q ∈ B₁, q ^ n.factorization q) *
            (ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r) := by
          rw [hM_prod]; ring
  have hqpow_lt_σ : ∀ q ∈ D_pow, q ^ n.factorization q < σ 1 (q ^ n.factorization q) := by
    intro q hq
    obtain ⟨hq_pr, he1, _, _, _⟩ := hD_spec q hq
    rw [sigma_one_prime_pow hq_pr, Finset.sum_range_succ]
    have h0_mem : 0 ∈ Finset.range (n.factorization q) := Finset.mem_range.mpr (by omega)
    have h1_le : 1 ≤ ∑ i ∈ Finset.range (n.factorization q), q ^ i := by
      simpa only [pow_zero] using
        Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) h0_mem
    omega
  have hD_split_pow :
      ∏ q ∈ D_pow, q ^ n.factorization q =
        (∏ q ∈ B₁, q ^ n.factorization q) * ∏ q ∈ B_ne1, q ^ n.factorization q :=
    (Finset.prod_filter_mul_prod_filter_not D_pow (fun q ↦ q % ℓ = 1)
      (fun q ↦ q ^ n.factorization q)).symm
  have hle_main :
      ∏ q ∈ B_ne1, q ^ n.factorization q ≤
        ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r := by
    have hmul :
        (∏ q ∈ B₁, q ^ n.factorization q) * ∏ q ∈ B_ne1, q ^ n.factorization q ≤
          (∏ q ∈ B₁, q ^ n.factorization q) *
            (ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r) := by
      rw [← hD_split_pow]
      exact (Finset.prod_le_prod fun q hq ↦ (hqpow_lt_σ q hq).le).trans hσ_le_rhs
    exact Nat.le_of_mul_le_mul_left hmul hB₁_pos
  have hlt_main :
      D_pow.Nonempty →
        ∏ q ∈ B_ne1, q ^ n.factorization q <
          ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r := by
    intro hne
    obtain ⟨q₀, hq₀⟩ := hne
    have hrest_pos : 0 < ∏ q ∈ D_pow.erase q₀, q ^ n.factorization q :=
      Finset.prod_pos fun q hq ↦
        pow_pos (hD_spec q (Finset.mem_of_mem_erase hq)).1.pos _
    have hstrict_prod :
        ∏ q ∈ D_pow, q ^ n.factorization q < ∏ q ∈ D_pow, σ 1 (q ^ n.factorization q) := by
      rw [← Finset.mul_prod_erase D_pow (fun q ↦ q ^ n.factorization q) hq₀,
        ← Finset.mul_prod_erase D_pow (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀]
      calc
        q₀ ^ n.factorization q₀ * ∏ q ∈ D_pow.erase q₀, q ^ n.factorization q
            < σ 1 (q₀ ^ n.factorization q₀) * ∏ q ∈ D_pow.erase q₀, q ^ n.factorization q :=
              Nat.mul_lt_mul_of_pos_right (hqpow_lt_σ q₀ hq₀) hrest_pos
        _ ≤ σ 1 (q₀ ^ n.factorization q₀) * ∏ q ∈ D_pow.erase q₀, σ 1 (q ^ n.factorization q) :=
              Nat.mul_le_mul_left _ (Finset.prod_le_prod fun q hq ↦
                (hqpow_lt_σ q (Finset.mem_of_mem_erase hq)).le)
    have hmul_lt :
        (∏ q ∈ B₁, q ^ n.factorization q) * ∏ q ∈ B_ne1, q ^ n.factorization q <
          (∏ q ∈ B₁, q ^ n.factorization q) *
            (ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r) := by
      rw [← hD_split_pow]
      exact lt_of_lt_of_le hstrict_prod hσ_le_rhs
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  exact ⟨hcard_le_sum, hsum_le_vℓ, hle_main, hlt_main⟩

/-- **Unconditional pure-`ℕ` `ℓ ∤ n` unbounded `ℓ`-divisible `ω(n)` conservation (ALL odd primes
`ℓ ≥ 3`)**: if `ℓ ∤ n`, then setting
`H_rough := {q ∈ n.primeFactors : ¬ (ℓ ∣ v_q(n) + 1)}`, we have
`omega n ≤ H_rough.card + ∑_{r ∈ H_rough, r % ℓ = 1} v_r(n)` and `H_rough.Nonempty`. -/
theorem opn_not_dvd_ell_unbounded_divisible_omega_conservation_pure_nat
    {n ℓ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hndvd : ¬ (ℓ ∣ n)) :
    let H_rough := n.primeFactors.filter (fun q ↦ ¬ (ℓ ∣ n.factorization q + 1))
    omega n ≤ H_rough.card + ∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), n.factorization r ∧
    H_rough.Nonempty := by
  intro H_rough
  set D := n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1)
  have hsplit : D.card + H_rough.card = omega n := by
    unfold omega
    exact Finset.card_filter_add_card_filter_not (s := n.primeFactors)
      (p := fun q ↦ ℓ ∣ n.factorization q + 1)
  have hflux : D.card ≤ ∑ r ∈ n.primeFactors.filter (fun r ↦ r % ℓ = 1), n.factorization r := by
    have h := (odd_perfect_universal_ell_flux (k := 1) hodd hperf hℓ hℓ_odd le_rfl).2
    simpa only [pow_one] using h
  have hcap0 :
      ((n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1)).filter
        (fun q ↦ q % ℓ = 1)).card = 0 := by
    have h := (odd_perfect_ell_valuation_cap_multi_level (k := 1) hperf hℓ hℓ_odd le_rfl).2
    have hv0 : n.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
    simp only [pow_one, one_mul, hv0] at h
    omega
  have hM_sub : n.primeFactors.filter (fun r ↦ r % ℓ = 1) ⊆ H_rough.filter (fun r ↦ r % ℓ = 1) := by
    intro r hr
    obtain ⟨hrm, hmod⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrm, fun hdvd ↦ ?_⟩, hmod⟩
    have hmem : r ∈ (n.primeFactors.filter (fun q ↦ ℓ ∣ n.factorization q + 1)).filter
        (fun q ↦ q % ℓ = 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hrm, hdvd⟩, hmod⟩
    have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
    omega
  have homega_le :
      omega n ≤ H_rough.card + ∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), n.factorization r := by
    have hsum_le : ∑ r ∈ n.primeFactors.filter (fun r ↦ r % ℓ = 1), n.factorization r ≤
        ∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), n.factorization r :=
      Finset.sum_le_sum_of_subset hM_sub
    omega
  have hne : H_rough.Nonempty := by
    by_contra hemp
    have hE : H_rough = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
    have h0 : omega n ≤ 0 := by
      simpa only [hE, Finset.card_empty, Finset.filter_empty, Finset.sum_empty, add_zero] using
        homega_le
    obtain ⟨hn3, _, _, _⟩ := opn_smooth_props_m3 hodd hperf
    have hpos : 0 < omega n := by
      unfold omega
      exact Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
    omega
  exact ⟨homega_le, hne⟩

/-! ### Block 4 — Uniform-in-`ℓ` Smoothness Breakthrough Strictly Beyond `2/3` (`EffectiveABC` Alone) -/

private theorem finite_of_log_le_const_rpow_and_P1_le_m3
    {γ M C₀ θ : ℝ} (hγ0 : 0 < γ) (hM : 0 < M) (hC₀ : 0 < C₀) (_hθ0 : 0 < θ) (hγθ : γ * θ < 1)
    {P : ℕ → Prop}
    (hwall : ∀ n : ℕ, Odd n → Nat.Perfect n → P n →
      Real.log (n : ℝ) ≤ M * (nthLargestPrimeFactor n 1 : ℝ) ^ γ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ P n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  let α : ℝ := γ * θ
  have h1subα_pos : 0 < 1 - α := by dsimp only [α]; linarith
  let M' : ℝ := M * C₀ ^ γ
  have hM'_pos : 0 < M' := mul_pos hM (Real.rpow_pos_of_pos hC₀ γ)
  let B : ℝ := Real.exp (M' ^ (1 / (1 - α)))
  refine (Set.finite_lt_nat (Nat.ceil B + 1)).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hPn, hP1_le⟩
  obtain ⟨hn3, _, _, _⟩ := opn_smooth_props_m3 hodd hperf
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn3))
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hlogn_self : Real.log (n : ℝ) ≤ M' * (Real.log (n : ℝ)) ^ α := by
    calc
      Real.log (n : ℝ) ≤ M * (nthLargestPrimeFactor n 1 : ℝ) ^ γ := hwall n hodd hperf hPn
      _ ≤ M * (C₀ * (Real.log (n : ℝ)) ^ θ) ^ γ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (Nat.cast_nonneg _) hP1_le hγ0.le) hM.le
      _ = M' * (Real.log (n : ℝ)) ^ α := by
            rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hlogn_pos.le _),
              ← Real.rpow_mul hlogn_pos.le, mul_comm θ γ]
            dsimp only [M', α]; ring
  have hlogn_sub : (Real.log (n : ℝ)) ^ (1 - α) ≤ M' := by
    have hsplit : Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ α := by
      rw [← Real.rpow_add hlogn_pos, sub_add_cancel, Real.rpow_one]
    have hmul : (Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ α ≤
        M' * (Real.log (n : ℝ)) ^ α := by rwa [← hsplit]
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hlogn_pos α)
  have hlogn_bd : Real.log (n : ℝ) ≤ M' ^ (1 / (1 - α)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hlogn_pos.le _) hlogn_sub
      (one_div_pos.mpr h1subα_pos).le
    rwa [← Real.rpow_mul hlogn_pos.le, mul_one_div_cancel h1subα_pos.ne', Real.rpow_one] at h
  have hn_le_B : (n : ℝ) ≤ B := by
    have h := Real.exp_le_exp.mpr hlogn_bd
    rwa [Real.exp_log hn_pos] at h
  change n < Nat.ceil B + 1
  have hlt : (n : ℝ) < ((Nat.ceil B + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil B]
  exact_mod_cast hlt

open Classical in
/-- **Uniform-in-`ℓ` unbounded `ℓ`-power logarithmic wall (`EffectiveABC` alone, ZERO `JRB`,
ZERO GRH!)**:
for every `δ > 0`, there exists `C > 0` (completely INDEPENDENT of `ℓ`!) such that for EVERY
odd perfect number `n` and EVERY odd prime `ℓ` (even `ℓ > P₁(n)`!), setting
`H := {q ∈ n.primeFactors : ¬ ∃ m ≥ 1, v_q(n) + 1 = ℓ ^ m}` and `Y := P₁(n)`:
1. `log n ≤ C * (Y ^ (1 + δ) + |H| * Y ^ (1/2 + δ) * log Y)`;
2. If `¬ (ℓ ∣ n)`, then `log n ≤ C * (1 + |H|) * Y ^ (1/2 + δ) * log Y`. -/
theorem opn_unbounded_ell_power_log_wall_uniform_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ ℓ : ℕ, ℓ.Prime → Odd ℓ →
          let H := n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
          let Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
          Real.log (n : ℝ) ≤
            C * (Y ^ (1 + δ) + (H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) ∧
          (¬ (ℓ ∣ n) →
            Real.log (n : ℝ) ≤
              C * (1 + (H.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
  obtain ⟨C₁, hC₁_pos, habc⟩ :=
    opn_exponent_and_largest_prime_two_thirds_of_abc hABC (δ := δ / 3) (by positivity)
  let C : ℝ := max (C₁ * (3 / δ) + C₁ ^ 2 * (3 / δ)) (2 * C₁)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hC_ge1 : C₁ * (3 / δ) + C₁ ^ 2 * (3 / δ) ≤ C := le_max_left _ _
  have hC_ge2 : 2 * C₁ ≤ C := le_max_right _ _
  refine ⟨C, hC_pos, fun n hodd hperf ℓ hℓ hℓ_odd ↦ ?_⟩
  dsimp only
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hY_ge1 : 1 ≤ Y := by linarith
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_m3 (Real.log_le_log (by norm_num) hYR3))
  have hlogY_le : Real.log Y ≤ (3 / δ) * Y ^ (δ / 3) := by
    have h := log_le_inv_mul_rpow_m3 hY_pos (by positivity : 0 < δ / 3)
    rwa [show 1 / (δ / 3) = 3 / δ by field_simp [hδ.ne']] at h
  have habc_n := (habc n hodd hperf).1
  set D_pow := n.primeFactors.filter (fun q ↦ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
  set B₁ := D_pow.filter (fun q ↦ q % ℓ = 1)
  set B_ne1 := D_pow.filter (fun q ↦ q % ℓ ≠ 1)
  set H := n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
  have hH_eq : H = n.primeFactors \ D_pow := by
    ext q
    simp only [H, D_pow, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hqm, hnot⟩; exact ⟨hqm, fun h ↦ hnot h.2⟩
    · rintro ⟨hqm, hnot⟩; exact ⟨hqm, fun h ↦ hnot ⟨hqm, h⟩⟩
  have hterm_abc3 : ∀ q ∈ n.primeFactors,
      (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * Real.log Y := by
    intro q hq
    have hq_pr := (hq_props q hq).1
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
    have h1 : (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _) hlogq_nn
    exact h1.trans (habc_n q hq).2
  have hterm_abc : ∀ q ∈ n.primeFactors,
      (n.factorization q : ℝ) * Real.log (q : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
    intro q hq
    have hrpow_le : Y ^ ((1 : ℝ) / 2 + δ / 3) ≤ Y ^ ((1 : ℝ) / 2 + δ) :=
      Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
    exact (hterm_abc3 q hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_le hC₁_pos.le) hlogY_pos.le)
  have hsum_H : ∑ q ∈ H, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
      C₁ * (H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
    calc
      ∑ q ∈ H, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ H, (C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
            Finset.sum_le_sum fun q hq ↦ hterm_abc q (Finset.mem_filter.mp hq).1
      _ = (H.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = C₁ * (H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by ring
  set H₁ := (n.primeFactors \ D_pow).filter (fun r ↦ r % ℓ = 1)
  have hcons := opn_unbounded_ell_power_conservation_pure_nat hodd hperf hℓ hℓ_odd
  dsimp only at hcons
  have hB₁_card_le : B₁.card ≤ ∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ := hcons.1
  have hB₁_sum_le : ∑ q ∈ B₁, (n.factorization q + 1).factorization ℓ ≤ n.factorization ℓ :=
    hcons.2.1
  have hBne1_nat : ∏ q ∈ B_ne1, q ^ n.factorization q ≤
      ℓ ^ n.factorization ℓ * ∏ r ∈ H₁, r ^ n.factorization r := hcons.2.2.1
  have hsum_Bne1 : ∑ q ∈ B_ne1, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
      (n.factorization ℓ : ℝ) * Real.log (ℓ : ℝ) +
        ∑ r ∈ H, (n.factorization r : ℝ) * Real.log (r : ℝ) := by
    have hpos_lhs : 0 < ∏ q ∈ B_ne1, q ^ n.factorization q :=
      Finset.prod_pos fun q hq ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos _
    have hpos_H1 : 0 < ∏ r ∈ H₁, r ^ n.factorization r :=
      Finset.prod_pos fun r hr ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).pos _
    have hlog_ineq := Real.log_le_log (Nat.cast_pos.mpr hpos_lhs) (Nat.cast_le.mpr hBne1_nat)
    rw [Nat.cast_prod, Real.log_prod fun q hq ↦
        Nat.cast_ne_zero.mpr (pow_ne_zero _
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).ne_zero),
      Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (pow_ne_zero _ hℓ.ne_zero))
        (Nat.cast_ne_zero.mpr hpos_H1.ne'),
      Nat.cast_pow, Real.log_pow, Nat.cast_prod, Real.log_prod fun r hr ↦
        Nat.cast_ne_zero.mpr (pow_ne_zero _
          (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp (Finset.mem_filter.mp hr).1).1).ne_zero)]
      at hlog_ineq
    have hlhs_eq : ∑ q ∈ B_ne1, Real.log ((q ^ n.factorization q : ℕ) : ℝ) =
        ∑ q ∈ B_ne1, (n.factorization q : ℝ) * Real.log (q : ℝ) :=
      Finset.sum_congr rfl fun q _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    have hrhs_eq : ∑ r ∈ H₁, Real.log ((r ^ n.factorization r : ℕ) : ℝ) =
        ∑ r ∈ H₁, (n.factorization r : ℝ) * Real.log (r : ℝ) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [Nat.cast_pow, Real.log_pow]
    rw [hlhs_eq, hrhs_eq] at hlog_ineq
    have hH1_sub : H₁ ⊆ H := by
      rw [hH_eq]; exact Finset.filter_subset _ _
    have hsum_H1_le : ∑ r ∈ H₁, (n.factorization r : ℝ) * Real.log (r : ℝ) ≤
        ∑ r ∈ H, (n.factorization r : ℝ) * Real.log (r : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hH1_sub fun r hr _ ↦
        mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (hq_props r (Finset.mem_filter.mp hr).1).1.one_le))
    linarith
  have hlog_split : Real.log (n : ℝ) =
      (∑ q ∈ B₁, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ B_ne1, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
      (∑ q ∈ H, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
    rw [opn_log_eq_sum_factorization hperf]
    have h1 := (Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun q ↦ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have h2 := (Finset.sum_filter_add_sum_filter_not D_pow
      (fun q ↦ q % ℓ = 1)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    rw [h1, h2]
  by_cases hℓ_dvd : ℓ ∣ n
  · have hℓ_mem : ℓ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓ_dvd, hperf.2.ne'⟩
    have hvℓ_logℓ : (n.factorization ℓ : ℝ) * Real.log (ℓ : ℝ) ≤
        C₁ * (3 / δ) * Y ^ (1 + δ) := by
      calc
        (n.factorization ℓ : ℝ) * Real.log (ℓ : ℝ)
            ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * Real.log Y := hterm_abc3 ℓ hℓ_mem
        _ ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * ((3 / δ) * Y ^ (δ / 3)) :=
              mul_le_mul_of_nonneg_left hlogY_le (by positivity)
        _ = C₁ * (3 / δ) * (Y ^ ((1 : ℝ) / 2 + δ / 3) * Y ^ (δ / 3)) := by ring
        _ = C₁ * (3 / δ) * Y ^ ((1 : ℝ) / 2 + 2 * δ / 3) := by
              rw [← Real.rpow_add hY_pos]; congr 2; ring
        _ ≤ C₁ * (3 / δ) * Y ^ (1 + δ) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)) (by positivity)
    have hsum_B₁ : ∑ q ∈ B₁, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        C₁ ^ 2 * (3 / δ) * Y ^ (1 + δ) := by
      have hcard_B₁ : (B₁.card : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) := by
        have h1 : (B₁.card : ℝ) ≤ (n.factorization ℓ : ℝ) := by
          exact_mod_cast le_trans hB₁_card_le hB₁_sum_le
        have h2 : (n.factorization ℓ : ℝ) ≤ ((n.factorization ℓ + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        exact h1.trans (h2.trans (habc_n ℓ hℓ_mem).1)
      calc
        ∑ q ∈ B₁, (n.factorization q : ℝ) * Real.log (q : ℝ)
            ≤ ∑ _q ∈ B₁, (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * Real.log Y) :=
              Finset.sum_le_sum fun q hq ↦
                hterm_abc3 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        _ = (B₁.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * Real.log Y) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3)) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * Real.log Y) :=
              mul_le_mul_of_nonneg_right hcard_B₁ (by positivity)
        _ ≤ (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3)) *
              (C₁ * Y ^ ((1 : ℝ) / 2 + δ / 3) * ((3 / δ) * Y ^ (δ / 3))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogY_le (by positivity))
                (by positivity)
        _ = C₁ ^ 2 * (3 / δ) *
              (Y ^ ((1 : ℝ) / 2 + δ / 3) * Y ^ ((1 : ℝ) / 2 + δ / 3) * Y ^ (δ / 3)) := by ring
        _ = C₁ ^ 2 * (3 / δ) * Y ^ (1 + δ) := by
              rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 2; ring
    refine ⟨?_, fun hndvd ↦ absurd hℓ_dvd hndvd⟩
    have h1 : (C₁ * (3 / δ) + C₁ ^ 2 * (3 / δ)) * Y ^ (1 + δ) ≤ C * Y ^ (1 + δ) :=
      mul_le_mul_of_nonneg_right hC_ge1 (Real.rpow_nonneg hY_pos.le _)
    have h2 : 2 * C₁ * ((H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) ≤
        C * ((H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
      mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
    linarith
  · have hvℓ0 : n.factorization ℓ = 0 := Nat.factorization_eq_zero_of_not_dvd hℓ_dvd
    have hB₁_empty : B₁ = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsum_B₁_zero : ∑ q ∈ B₁, (n.factorization q : ℝ) * Real.log (q : ℝ) = 0 := by
      rw [hB₁_empty, Finset.sum_empty]
    have hlog_ndvd : Real.log (n : ℝ) ≤
        2 * C₁ * ((H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
      rw [hvℓ0, Nat.cast_zero, zero_mul, zero_add] at hsum_Bne1
      linarith
    have hC_H : 2 * C₁ * ((H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) ≤
        C * ((H.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
      mul_le_mul_of_nonneg_right hC_ge2 (by positivity)
    have hY1δ_nn : 0 ≤ C * Y ^ (1 + δ) := mul_nonneg hC_pos.le (Real.rpow_nonneg hY_pos.le _)
    have hC_1_nn : 0 ≤ C * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by positivity
    refine ⟨by linarith, fun _ ↦ by linarith⟩

open Classical in
/-- **Uniform-in-`ℓ` Model M3 smoothness breakthrough strictly beyond `θ = 2/3` (up to `θ < 1`!,
with `∃ ℓ` INSIDE the finiteness set, from `EffectiveABC` ALONE)**:
for `0 ≤ β < 1`, `C₀, C₁ > 0`, `0 < θ < 1`, and `θ < 1 / (1 / 2 + β)`, only finitely many OPNs
(including `ℓ ∣ n` and ALL of Model M3 `p₁ ∈ {3, 5, 7}`) possess an odd prime `ℓ` with at most
`C₁ * P₁(n) ^ β` non-`ℓ`-power shifted exponents and satisfy `P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_unbounded_ell_power_gt_two_thirds_uniform_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {β C₀ C₁ θ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hθ : θ < 1 / ((1 : ℝ) / 2 + β)) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧
        ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) ≤
          C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  have _ := hβ1
  let γ₀ : ℝ := max 1 ((1 : ℝ) / 2 + β)
  have hγ₀_pos : 0 < γ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hγ₀θ : γ₀ * θ < 1 := by
    have h2 : ((1 : ℝ) / 2 + β) * θ < 1 := by
      have hpos : 0 < (1 : ℝ) / 2 + β := by linarith
      have h := (lt_div_iff₀ hpos).mp hθ
      linarith
    rcases le_total (1 : ℝ) ((1 : ℝ) / 2 + β) with hle | hle
    · rw [show γ₀ = (1 : ℝ) / 2 + β from max_eq_right hle]; exact h2
    · rw [show γ₀ = 1 from max_eq_left hle, one_mul]; exact hθ1
  let δ : ℝ := (1 - γ₀ * θ) / (4 * θ)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let γ : ℝ := γ₀ + 2 * δ
  have hγ0 : 0 < γ := by positivity
  have hγθ : γ * θ < 1 := by
    have hcalc : γ * θ = (1 + γ₀ * θ) / 2 := by
      dsimp only [γ, δ]; field_simp [hθ0.ne']; ring
    linarith
  obtain ⟨C, hC_pos, hwall⟩ := opn_unbounded_ell_power_log_wall_uniform_of_abc hABC hδ
  let M : ℝ := C * (1 + C₁ / δ)
  have hM : 0 < M := by positivity
  refine finite_of_log_le_const_rpow_and_P1_le_m3 hγ0 hM hC₀ hθ0 hγθ fun n hodd hperf hEx ↦ ?_
  rcases hEx with ⟨ℓ, hℓ, hℓ_odd, hH_card⟩
  obtain ⟨_, hY3, _, _⟩ := opn_smooth_props_m3 hodd hperf
  set Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
  have hY_ge1 : 1 ≤ Y := by
    have : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
    linarith
  have hY_pos : 0 < Y := by linarith
  have hlog_le := (hwall n hodd hperf ℓ hℓ hℓ_odd).1
  have hlogY_le : Real.log Y ≤ (1 / δ) * Y ^ δ := log_le_inv_mul_rpow_m3 hY_pos hδ
  have hterm1 : Y ^ (1 + δ) ≤ Y ^ γ :=
    Real.rpow_le_rpow_of_exponent_le hY_ge1 (by
      have : 1 ≤ γ₀ := le_max_left _ _; dsimp only [γ]; linarith)
  have hterm2 :
      ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) *
        Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y ≤ (C₁ / δ) * Y ^ γ := by
    calc
      ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) *
          Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y
          ≤ (C₁ * Y ^ β) * Y ^ ((1 : ℝ) / 2 + δ) * ((1 / δ) * Y ^ δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hH_card (Real.rpow_nonneg hY_pos.le _))
              hlogY_le (Real.log_nonneg hY_ge1) (by positivity)
      _ = (C₁ / δ) * (Y ^ β * Y ^ ((1 : ℝ) / 2 + δ) * Y ^ δ) := by ring
      _ = (C₁ / δ) * Y ^ ((1 : ℝ) / 2 + β + 2 * δ) := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 2; ring
      _ ≤ (C₁ / δ) * Y ^ γ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY_ge1 (by
              have : (1 : ℝ) / 2 + β ≤ γ₀ := le_max_right _ _; dsimp only [γ]; linarith))
              (by positivity)
  calc
    Real.log (n : ℝ) ≤ C * (Y ^ (1 + δ) +
        ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) *
          Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := hlog_le
    _ ≤ C * (Y ^ γ + (C₁ / δ) * Y ^ γ) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC_pos.le
    _ = M * Y ^ γ := by dsimp only [M]; ring

open Classical in
/-- **Uniform-in-`ℓ` `¬ (ℓ ∣ n)` unbounded `ℓ`-power smoothness breakthrough all the way to `θ < 2`
at `β = 0` (`EffectiveABC` ALONE, `∃ ℓ` INSIDE the set)**:
for `0 ≤ β < 1`, `C₀, C₁ > 0`, `0 < θ < 1 / (1 / 2 + β)`, only finitely many OPNs possess an odd
prime `ℓ ∤ n` with at most `C₁ * P₁(n) ^ β` non-`ℓ`-power shifted exponents and satisfy
`P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_not_dvd_ell_unbounded_ell_power_gt_two_thirds_uniform_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {β C₀ C₁ θ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hθ0 : 0 < θ) (hθ : θ < 1 / ((1 : ℝ) / 2 + β)) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ¬ (ℓ ∣ n) ∧
        ((n.primeFactors.filter (fun q ↦ ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) ≤
          C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  have _ := hβ1
  let γ₀ : ℝ := (1 : ℝ) / 2 + β
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; linarith
  have hγ₀θ : γ₀ * θ < 1 := by
    have h := (lt_div_iff₀ hγ₀_pos).mp hθ; linarith
  let δ : ℝ := (1 - γ₀ * θ) / (4 * θ)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let γ : ℝ := γ₀ + 2 * δ
  have hγ0 : 0 < γ := by positivity
  have hγθ : γ * θ < 1 := by
    have hcalc : γ * θ = (1 + γ₀ * θ) / 2 := by
      dsimp only [γ, δ]; field_simp [hθ0.ne']; ring
    linarith
  obtain ⟨C, hC_pos, hwall⟩ := opn_unbounded_ell_power_log_wall_uniform_of_abc hABC hδ
  let M : ℝ := C * (1 + C₁) / δ
  have hM : 0 < M := by positivity
  refine finite_of_log_le_const_rpow_and_P1_le_m3 hγ0 hM hC₀ hθ0 hγθ fun n hodd hperf hEx ↦ ?_
  rcases hEx with ⟨ℓ, hℓ, hℓ_odd, hndvd, hH_card⟩
  obtain ⟨_, hY3, _, _⟩ := opn_smooth_props_m3 hodd hperf
  set Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
  have hY_ge1 : 1 ≤ Y := by
    have : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
    linarith
  have hY_pos : 0 < Y := by linarith
  have hlog_le := (hwall n hodd hperf ℓ hℓ hℓ_odd).2 hndvd
  have hlogY_le : Real.log Y ≤ (1 / δ) * Y ^ δ := log_le_inv_mul_rpow_m3 hY_pos hδ
  have h1_le_Yβ : 1 ≤ Y ^ β := Real.one_le_rpow hY_ge1 hβ0
  have h1H_le : 1 + ((n.primeFactors.filter (fun q ↦
      ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ) ≤ (1 + C₁) * Y ^ β := by
    linarith
  calc
    Real.log (n : ℝ) ≤ C * (1 + ((n.primeFactors.filter (fun q ↦
        ¬ ∃ m : ℕ, 1 ≤ m ∧ n.factorization q + 1 = ℓ ^ m)).card : ℝ)) *
        Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := hlog_le
    _ ≤ C * ((1 + C₁) * Y ^ β) * Y ^ ((1 : ℝ) / 2 + δ) * ((1 / δ) * Y ^ δ) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1H_le hC_pos.le) (Real.rpow_nonneg hY_pos.le _))
            hlogY_le (Real.log_nonneg hY_ge1) (by positivity)
    _ = M * (Y ^ β * Y ^ ((1 : ℝ) / 2 + δ) * Y ^ δ) := by dsimp only [M]; ring
    _ = M * Y ^ γ := by
          rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 2; dsimp only [γ, γ₀]; ring

/-- **Uniform-in-`ℓ` `¬ (ℓ ∣ n)` unbounded `ℓ`-divisible smoothness breakthrough up to `θ < 1`
at `β = 0` (`EffectiveABC` ALONE, `∃ ℓ` INSIDE the set)**:
for `0 ≤ β < 1 / 2`, `C₀, C₁ > 0`, `0 < θ < 1 / (1 + β)`, only finitely many OPNs possess an odd
prime `ℓ ∤ n` with at most `C₁ * P₁(n) ^ β` primes failing `ℓ ∣ v_q(n) + 1` and satisfy
`P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_not_dvd_ell_unbounded_divisible_gt_two_thirds_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {β C₀ C₁ θ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (hθ0 : 0 < θ) (hθ : θ < 1 / (1 + β)) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∃ ℓ : ℕ, ℓ.Prime ∧ Odd ℓ ∧ ¬ (ℓ ∣ n) ∧
        ((n.primeFactors.filter (fun q ↦ ¬ (ℓ ∣ n.factorization q + 1))).card : ℝ) ≤
          C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  have _ := hβ1
  let γ₀ : ℝ := 1 + β
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; linarith
  have hγ₀θ : γ₀ * θ < 1 := by
    have h := (lt_div_iff₀ hγ₀_pos).mp hθ; linarith
  let δ : ℝ := (1 - γ₀ * θ) / (6 * θ)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let γ : ℝ := γ₀ + 3 * δ
  have hγ0 : 0 < γ := by positivity
  have hγθ : γ * θ < 1 := by
    have hcalc : γ * θ = (1 + γ₀ * θ) / 2 := by
      dsimp only [γ, δ]; field_simp [hθ0.ne']; ring
    linarith
  obtain ⟨C_abc, hCabc_pos, habc⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ
  let M : ℝ := C₁ * (1 + C_abc) * C_abc / δ
  have hM : 0 < M := by positivity
  refine finite_of_log_le_const_rpow_and_P1_le_m3 hγ0 hM hC₀ hθ0 hγθ fun n hodd hperf hEx ↦ ?_
  rcases hEx with ⟨ℓ, hℓ, hℓ_odd, hndvd, hH_card⟩
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_m3 hodd hperf
  set Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
  have hY_ge1 : 1 ≤ Y := by
    have : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
    linarith
  have hY_pos : 0 < Y := by linarith
  have hlogY_le : Real.log Y ≤ (1 / δ) * Y ^ δ := log_le_inv_mul_rpow_m3 hY_pos hδ
  have habc_n := (habc n hodd hperf).1
  set H_rough := n.primeFactors.filter (fun q ↦ ¬ (ℓ ∣ n.factorization q + 1))
  have homega_nat :=
    (opn_not_dvd_ell_unbounded_divisible_omega_conservation_pure_nat hodd hperf hℓ hℓ_odd hndvd).1
  have hsum_rough :
      (∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), (n.factorization r : ℝ)) ≤
        (H_rough.card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ)) := by
    have hcard_le : ((H_rough.filter (fun r ↦ r % ℓ = 1)).card : ℝ) ≤ (H_rough.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc
      ∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), (n.factorization r : ℝ)
          ≤ ∑ _r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), (C_abc * Y ^ ((1 : ℝ) / 2 + δ)) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrm := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
            exact le_trans (by exact_mod_cast Nat.le_succ _) (habc_n r hrm).1
      _ = ((H_rough.filter (fun r ↦ r % ℓ = 1)).card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H_rough.card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
  have homega_le : (n.primeFactors.card : ℝ) ≤
      C₁ * (1 + C_abc) * Y ^ ((1 : ℝ) / 2 + β + δ) := by
    have hcast : (n.primeFactors.card : ℝ) ≤
        (H_rough.card : ℝ) + ∑ r ∈ H_rough.filter (fun r ↦ r % ℓ = 1), (n.factorization r : ℝ) := by
      unfold omega at homega_nat
      exact_mod_cast homega_nat
    have h1_le_Yhalf : 1 ≤ Y ^ ((1 : ℝ) / 2 + δ) := Real.one_le_rpow hY_ge1 (by positivity)
    have hH_mul1 : (H_rough.card : ℝ) ≤ (H_rough.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) h1_le_Yhalf
    calc
      (n.primeFactors.card : ℝ)
          ≤ (H_rough.card : ℝ) * ((1 + C_abc) * Y ^ ((1 : ℝ) / 2 + δ)) := by linarith
      _ ≤ (C₁ * Y ^ β) * ((1 + C_abc) * Y ^ ((1 : ℝ) / 2 + δ)) :=
            mul_le_mul_of_nonneg_right hH_card (by positivity)
      _ = C₁ * (1 + C_abc) * (Y ^ β * Y ^ ((1 : ℝ) / 2 + δ)) := by ring
      _ = C₁ * (1 + C_abc) * Y ^ ((1 : ℝ) / 2 + β + δ) := by
            rw [← Real.rpow_add hY_pos]; congr 2; ring
  rw [opn_log_eq_sum_factorization hperf]
  calc
    ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
        ≤ ∑ _q ∈ n.primeFactors, (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hq_pr := (hq_props q hq).1
          have h1 : (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
              ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ _)
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le))
          exact h1.trans (habc_n q hq).2
    _ = (n.primeFactors.card : ℝ) * (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (C₁ * (1 + C_abc) * Y ^ ((1 : ℝ) / 2 + β + δ)) *
          (C_abc * Y ^ ((1 : ℝ) / 2 + δ) * ((1 / δ) * Y ^ δ)) :=
          mul_le_mul homega_le
            (mul_le_mul_of_nonneg_left hlogY_le (by positivity))
            (mul_nonneg (by positivity) (Real.log_nonneg hY_ge1)) (by positivity)
    _ = M * (Y ^ ((1 : ℝ) / 2 + β + δ) * Y ^ ((1 : ℝ) / 2 + δ) * Y ^ δ) := by
          dsimp only [M]; ring
    _ = M * Y ^ γ := by
          rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]; congr 2; dsimp only [γ, γ₀]; ring

/-! ### Block 5 — Pure-`ℕ` Anti-Spoof Certification -/

open Classical in
/-- **Pure-`ℕ` anti-spoof certification on Descartes' spoof `198585576189`**:
certifies `descartesSpoofNat = 198585576189`, `P₁ = 61`, `reducedTau 3 = 1`, `127 ∣ σ 1 (19 ^ 2)`,
`61 < 127`, `¬ Nat.Perfect 198585576189`, AND that
`{q ∈ descartesSpoofNat.primeFactors : q % 3 = 1 ∧ ∃ m ≥ 1, v_q + 1 = 3 ^ m} = {7, 13, 19}`
has cardinality `3 > 2 = descartesSpoofNat.factorization 3` (explicitly violating
`opn_unbounded_ell_power_conservation_pure_nat` at `ℓ = 3`). -/
theorem descartes_and_model_m3_antispoof_filter :
    descartesSpoofNat = 198585576189 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    reducedTau 3 = 1 ∧
    Nat.Prime 127 ∧
    127 ∣ σ 1 (19 ^ 2) ∧
    61 < 127 ∧
    ¬ Nat.Perfect 198585576189 ∧
    (descartesSpoofNat.primeFactors.filter (fun q ↦
      q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m)).card = 3 ∧
    descartesSpoofNat.factorization 3 = 2 ∧
    descartesSpoofNat.factorization 3 <
      (descartesSpoofNat.primeFactors.filter (fun q ↦
        q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m)).card := by
  obtain ⟨hEq, hP1, _, _, h127_pr, h127_dvd, h61_lt⟩ := descartesSpoof_joint_radical_critical_anti_spoof
  have hred3 : reducedTau 3 = 1 := by
    simpa only [pow_one] using reducedTau_prime_pow (by decide : Nat.Prime 3) 1
  have hnot_perf : ¬ Nat.Perfect 198585576189 := by
    rw [← descartesSpoof_cyclotomic_order_anti_spoof.1]
    exact descartesSpoof_true_radical_eq_and_not_perfect.2
  have hfact : descartesSpoofNat.factorization =
      Finsupp.single 3 2 + Finsupp.single 7 2 + Finsupp.single 11 2 +
      Finsupp.single 13 2 + Finsupp.single 19 2 + Finsupp.single 61 1 := by
    unfold descartesSpoofNat
    have hp3 : Nat.Prime 3 := by decide
    have hp7 : Nat.Prime 7 := by decide
    have hp11 : Nat.Prime 11 := by decide
    have hp13 : Nat.Prime 13 := by decide
    have hp19 : Nat.Prime 19 := by decide
    have hp61 : Nat.Prime 61 := by decide
    rw [Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        Nat.factorization_mul (by norm_num) (by norm_num),
        hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow,
        hp13.factorization_pow, hp19.factorization_pow, hp61.factorization]
  have hv3 : descartesSpoofNat.factorization 3 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv7 : descartesSpoofNat.factorization 7 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv13 : descartesSpoofNat.factorization 13 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv19 : descartesSpoofNat.factorization 19 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv61 : descartesSpoofNat.factorization 61 = 1 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hfilt : descartesSpoofNat.primeFactors.filter (fun q ↦
      q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m) = {7, 13, 19} := by
    rw [descartesSpoofNat_primeFactors]
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hmod, m, hm1, hpow⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at hmod
      · exact Or.inl rfl
      · norm_num at hmod
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hv61] at hpow
        have h3_le : 3 ≤ 3 ^ m := by
          simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hm1
        omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide, 1, le_rfl, by rw [hv7]; decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, 1, le_rfl, by rw [hv13]; decide⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide, 1, le_rfl,
          by rw [hv19]; decide⟩
  have hcard : (descartesSpoofNat.primeFactors.filter (fun q ↦
      q % 3 = 1 ∧ ∃ m : ℕ, 1 ≤ m ∧ descartesSpoofNat.factorization q + 1 = 3 ^ m)).card = 3 := by
    rw [hfilt]; decide
  exact ⟨hEq, hP1, hred3, h127_pr, h127_dvd, h61_lt, hnot_perf, hcard, hv3, by rw [hcard, hv3]; decide⟩

end Strategy.Proofs
