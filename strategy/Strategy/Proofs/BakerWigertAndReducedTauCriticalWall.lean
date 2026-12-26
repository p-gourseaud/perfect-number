module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.JointRadicalCriticalTwoThirdsWall
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Grand Moonshot 2C: Baker–Wigert Sub-Polynomial `3/2` Wall & Reduced-`τ` Critical `θ = 2/3` Kill

Pure-Mathlib `v4.37.0` formalization (zero `sorry`, zero `axiom`, zero `native_decide`, zero new
global `instance`, zero `MeasureTheory`/`Complex` direct imports) establishing:

1. **Elementary explicit Wigert bound (zero `primorial`)** (`log_tau_le_wigert_explicit`):
   for all `L ≥ 21`, `log τ(L) ≤ 146 * log L / log (log L)`.
2. **Explicit `ω` bound in terms of `rad(N)` (Prober Guard #5: `21 ≤ rad(N)`)**
   (`omega_le_eight_log_rad_div_loglog`):
   for all `N` with `21 ≤ radical N`, `ω(N) ≤ 8 * log rad(N) / log (log rad(N))`.
3. **First exploitation of `BakerExplicitABCStmt` on the `3/2` wall**
   (`baker_explicit_abc_one_plus_o_one`, `effective_abc_of_baker_explicit_abc`):
   under `BakerExplicitABCStmt`, every coprime `a + b = c` with `21 ≤ R := rad(a * b * c)` satisfies
   `log c < log C + (1 + (1 + 8 log log log R) / log log R) * log R`, and `BakerExplicitABCStmt`
   implies `EffectiveABCConjectureStmt`.
4. **All-OPN sub-polynomial `3/2` wall (ZERO `τ` bound, ZERO `ω` bound, ZERO `+δ`)**
   (`opn_subpoly_three_halves_all_exp_of_abc`, `opn_subpoly_three_halves_all_exp_of_baker_abc`):
   under `EffectiveABCConjectureStmt` (and hence `BakerExplicitABCStmt`), every OPN with large
   `Y = P₁(n)` satisfies
   - `v_q(n) + 1 ≤ √Y * exp(C₁ log Y / log log Y)`,
   - `log n ≤ Y^{3/2} * exp(C₁ log Y / log log Y)`, and
   - `P₁(n) ≥ (log n)^{2/3} * exp(-C₂ log log n / log log log n)`.
5. **Reduced divisor count `reducedTau` & geometric-sum prime-power splitting**
   (`reducedTau`, `reducedTau_prime_pow`, `reducedTau_two_mul_prime_pow`,
   `geom_sum_min_prime_pow_le_four_sqrt`):
   factoring out the largest prime-power divisor collapses `τ(p^a) = a + 1` (unbounded!) down to
   `reducedTau (p ^ a) = 1` and `reducedTau (2 * p ^ a) ≤ 2`, with geometric-sum bound
   `∑_{j=0}^a min(p^j A, B / p^j) ≤ 4 √(A B)`.
6. **Joint cyclotomic-order reduced-`τ` radical splitting**
   (`log_radical_prod_sigma_same_L_le_reduced_tau_split`):
   `log rad(∏ᵢ σ₁(qᵢ^{L-1})) ≤ log L + 4 * reducedTau L * √((∑ᵢ log qᵢ) * Y * log Y)`.
7. **Exact `3/2` wall from `EffectiveABC` ALONE (ZERO `JRB`, ZERO `log` loss, ZERO `+δ`)**
   (`opn_reduced_tau_exact_three_halves_of_abc`):
   for bounded `reducedTau (v_q + 1) ≤ T₀` (with unbounded `τ(v_q + 1)`), `log n ≤ C * P₁(n)^{3/2}`.
8. **Killing critical `θ = 2/3` for ALL `c > 0` with UNBOUNDED `τ(v_q + 1)`**
   (`opn_reduced_tau_log_little_o_three_halves_of_jointRadical`,
   `finite_reduced_tau_critical_two_thirds_opn_of_jointRadical`,
   `finite_prime_pow_exp_critical_two_thirds_opn_of_jointRadical`):
   under `JointRadicalBoundStmt` alone (ZERO GRH, ZERO `Poly = 0`!), `log n = o(P₁(n)^{3/2})` and
   finiteness holds at exact `θ = 2/3` for all bounded-`reducedTau` OPNs (in particular all prime-power
   and `2 * p^a` shifted exponents of completely unbounded height).
9. **Anti-spoof & concrete checks** (`descartesSpoof_baker_wigert_reduced_tau_anti_spoof`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Private Elementary Analytic & Arithmetic Helpers (`_bwrt`) -/

private theorem exp_one_lt_eleven_fourths_bwrt : Real.exp 1 < (11 / 4 : ℝ) := by
  have h1 : (44 / 45 : ℝ) ≤ Real.exp (-(1 / 45 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 45 : ℝ))]
  rw [Real.exp_neg] at h1
  have hexp_pos : 0 < Real.exp (1 / 45 : ℝ) := Real.exp_pos _
  have hmul : (44 / 45 : ℝ) * Real.exp (1 / 45 : ℝ) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right h1 hexp_pos.le
    rwa [inv_mul_cancel₀ hexp_pos.ne'] at h
  have hle : Real.exp (1 / 45 : ℝ) ≤ 45 / 44 := by linarith
  have hpow : Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h45 : (45 / 44 : ℝ) ^ (45 : ℕ) < 11 / 4 := by norm_num
  calc
    Real.exp 1 = Real.exp (1 / 45 : ℝ) ^ (45 : ℕ) := hpow
    _ ≤ (45 / 44 : ℝ) ^ (45 : ℕ) := pow_le_pow_left₀ hexp_pos.le hle 45
    _ < 11 / 4 := h45

private theorem exp_one_lt_three_bwrt : Real.exp 1 < 3 :=
  lt_trans exp_one_lt_eleven_fourths_bwrt (by norm_num)

private theorem one_lt_log_three_bwrt : (1 : ℝ) < Real.log 3 := by
  have h := Real.log_lt_log (Real.exp_pos 1) exp_one_lt_three_bwrt
  rwa [Real.log_exp] at h

private theorem three_lt_log_21_bwrt : (3 : ℝ) < Real.log 21 := by
  have hexp3 : Real.exp 3 < 21 := by
    have hpow : Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h11 : (11 / 4 : ℝ) ^ (3 : ℕ) < 21 := by norm_num
    calc
      Real.exp 3 = Real.exp 1 ^ (3 : ℕ) := hpow
      _ < (11 / 4 : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ exp_one_lt_eleven_fourths_bwrt (Real.exp_pos 1).le (by decide)
      _ < 21 := h11
  have h := Real.log_lt_log (Real.exp_pos 3) hexp3
  rwa [Real.log_exp] at h

private theorem one_lt_log_log_21_bwrt : (1 : ℝ) < Real.log (Real.log 21) := by
  have h := Real.log_lt_log (Real.exp_pos 1) (lt_trans exp_one_lt_three_bwrt three_lt_log_21_bwrt)
  rwa [Real.log_exp] at h

private theorem log_two_le_one_bwrt : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h := Real.log_le_log (by norm_num) h2
  rwa [Real.log_exp] at h

private theorem half_le_log_two_bwrt : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h1 : Real.exp 1 < (2 : ℝ) ^ (2 : ℕ) := lt_trans exp_one_lt_three_bwrt (by norm_num)
  have h := Real.log_lt_log (Real.exp_pos 1) h1
  rw [Real.log_exp, Real.log_pow] at h
  push_cast at h
  linarith

private theorem div_log_le_div_log_bwrt {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a / Real.log a ≤ b / Real.log b := by
  have ha_pos : 0 < a := lt_of_lt_of_le (Real.exp_pos 1) ha
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hloga_ge1 : 1 ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos 1) ha
    rwa [Real.log_exp] at h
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

private theorem two_le_div_log_bwrt {u : ℝ} (hu : 1 < u) : (2 : ℝ) ≤ u / Real.log u := by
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

private theorem log_le_four_mul_div_log_bwrt {u : ℝ} (hu : 1 < u) :
    Real.log u ≤ 4 * u / Real.log u := by
  have hu_pos : 0 < u := lt_trans zero_lt_one hu
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu
  have hsqrt : Real.log (Real.sqrt u) ≤ Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)]
  rw [Real.log_sqrt hu_pos.le] at hsqrt
  have h2 : Real.log u ≤ 2 * Real.sqrt u := by linarith
  have hsq : (Real.log u) ^ 2 ≤ (2 * Real.sqrt u) ^ 2 :=
    pow_le_pow_left₀ hlogu_pos.le h2 2
  rw [mul_pow, Real.sq_sqrt hu_pos.le] at hsq
  rw [le_div_iff₀ hlogu_pos]
  nlinarith

private theorem primeCounting_le_eight_mul_div_log_bwrt {N : ℕ} (hN : 2 ≤ N) :
    (((Finset.Icc 1 N).filter Nat.Prime).card : ℝ) ≤ 8 * (N : ℝ) / Real.log (N : ℝ) := by
  have hNR2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set S := (Finset.Icc 1 N).filter Nat.Prime
  set S₁ := S.filter (fun p ↦ p ^ 2 ≤ N)
  set S₂ := S.filter (fun p ↦ ¬ p ^ 2 ≤ N)
  have hcard_split : S₁.card + S₂.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun p ↦ p ^ 2 ≤ N)
  have hS₁_le : (S₁.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hsub : S₁ ⊆ Finset.Icc 1 (Nat.floor (Real.sqrt (N : ℝ))) := by
      intro p hp
      obtain ⟨hpS, hpsq⟩ := Finset.mem_filter.mp hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hpS).1).1
      have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg p) hN_pos.le]
        exact_mod_cast hpsq
      exact Finset.mem_Icc.mpr ⟨hp1, Nat.le_floor hp_le_sqrt⟩
    have hnat : S₁.card ≤ Nat.floor (Real.sqrt (N : ℝ)) := by
      calc
        S₁.card ≤ (Finset.Icc 1 (Nat.floor (Real.sqrt (N : ℝ)))).card := Finset.card_le_card hsub
        _ = Nat.floor (Real.sqrt (N : ℝ)) := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.sqrt_nonneg _))
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlogN_pos]
    have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)]
    rw [Real.log_sqrt hN_pos.le] at hlog_sqrt
    have hmul : Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 2) ≤
        Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_sqrt (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hN_pos.le] at hmul
    linarith
  have hS₂_le : (S₂.card : ℝ) ≤ 6 * (N : ℝ) / Real.log (N : ℝ) := by
    have hprod_le_prim : ∏ p ∈ S₂, p ≤ primorial N := by
      unfold primorial
      have hsub : S₂ ⊆ (Finset.range (N + 1)).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpS, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpIcc, hp_pr⟩ := Finset.mem_filter.mp hpS
        have hp_le := (Finset.mem_Icc.mp hpIcc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
      exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ ↦
        (Finset.mem_filter.mp hp).2.one_le
    have hprod_le_4 : ∏ p ∈ S₂, p ≤ 4 ^ N := hprod_le_prim.trans (primorial_le_four_pow N)
    have hprod_pos : 0 < ∏ p ∈ S₂, p :=
      Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
    have hlog_prod : ∑ p ∈ S₂, Real.log (p : ℝ) ≤ (N : ℝ) * Real.log 4 := by
      have h1 : Real.log ((∏ p ∈ S₂, p : ℕ) : ℝ) ≤ Real.log ((4 ^ N : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hprod_pos) (by exact_mod_cast hprod_le_4)
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦
        Nat.cast_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.ne_zero,
        Nat.cast_pow, Real.log_pow] at h1
      simpa only [Nat.cast_ofNat] using h1
    have hlog_lb : (S₂.card : ℝ) * (Real.log (N : ℝ) / 2) ≤ ∑ p ∈ S₂, Real.log (p : ℝ) := by
      calc
        (S₂.card : ℝ) * (Real.log (N : ℝ) / 2)
            = ∑ _p ∈ S₂, (Real.log (N : ℝ) / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S₂, Real.log (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hgt : N < p ^ 2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hp).2
              have hgtR : (N : ℝ) < ((p : ℝ) ^ 2) := by exact_mod_cast hgt
              have hlog_lt := Real.log_lt_log hN_pos hgtR
              rw [Real.log_pow] at hlog_lt
              push_cast at hlog_lt
              linarith
    have hlog4_le3 : Real.log 4 ≤ 3 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [le_div_iff₀ hlogN_pos]
    have hNlog4 : (N : ℝ) * Real.log 4 ≤ 3 * (N : ℝ) := by nlinarith
    linarith
  have hcast : (S.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hcard_split.symm
  rw [hcast]
  have hsum : 2 * (N : ℝ) / Real.log (N : ℝ) + 6 * (N : ℝ) / Real.log (N : ℝ) =
      8 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private theorem finset_prod_rpow_bwrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ y = ∏ i ∈ s, (f i) ^ y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem finset_prod_le_one_bwrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
         (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem opn_smooth_props_bwrt {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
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
      intro h2
      rw [h2] at hqd
      rcases hodd with ⟨k, hk⟩
      rcases hqd with ⟨m, hm⟩
      omega
    have := hq.two_le
    omega
  have hmf3 : 3 ≤ n.minFac := hodd_ge3 n.minFac hmf_pr hmf_dvd
  have hn3 : 3 ≤ n := le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd)
  have hY3 : 3 ≤ Y := le_trans hmf3 (le_nthLargestPrimeFactor_one_of_mem hmf_mem)
  have hY_le_n : Y ≤ n := by
    dsimp only [Y]
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    cases hL : n.primeFactors.sort (· ≥ ·) with
    | nil => simp only [List.getD_nil, Nat.zero_le]
    | cons a t =>
      simp only [List.getD_cons_zero]
      have ha_mem : a ∈ n.primeFactors :=
        (Finset.mem_sort (· ≥ ·)).mp (by rw [hL]; exact List.mem_cons_self)
      exact Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors ha_mem)
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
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
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  · exact le_nthLargestPrimeFactor_one_of_mem
      ((Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hr_pr, hn⟩)

private theorem component_abc_rad_le_bwrt {q e : ℕ} (hq : q.Prime) :
    let b := (q - 1) * σ 1 (q ^ e)
    let c := q ^ (e + 1)
    0 < b ∧ 1 + b = c ∧ Nat.Coprime 1 b ∧
    radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
  intro b c
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := by
    rw [sigma_one_prime_pow hq]
    exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩
  have hb_pos : 0 < b := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + b = c := one_add_pred_mul_sigma_one_prime_pow hq e
  have hrad_le : radical (1 * b * c) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have h1 : radical (b * c) ≤ radical b * radical c :=
      radical_mul_le hb_pos.ne' (pow_ne_zero (e + 1) hq.ne_zero)
    have h2 : radical b ≤ radical (q - 1) * radical (σ 1 (q ^ e)) :=
      radical_mul_le hq1_pos.ne' hσ_pos.ne'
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
  exact ⟨hb_pos, hadd, Nat.coprime_one_left b, hrad_le⟩

/-! ### Block 1 — Explicit Elementary Wigert Bound & `ω(N)` via `rad(N)` (ZERO `primorial`) -/

/-- **Elementary explicit Wigert divisor bound (zero `primorial`)**:
for every `L : ℕ` with `21 ≤ L`,
`Real.log (L.divisors.card : ℝ) ≤ 146 * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))`. -/
theorem log_tau_le_wigert_explicit {L : ℕ} (hL : 21 ≤ L) :
    Real.log (L.divisors.card : ℝ) ≤
      146 * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by
  have hL0 : L ≠ 0 := by omega
  have hLR21 : (21 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  set u : ℝ := Real.log (L : ℝ)
  set X : ℝ := Real.log u
  have hu_gt3 : 3 < u := lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hLR21)
  have hu_pos : 0 < u := by linarith
  have hX_gt1 : 1 < X :=
    lt_of_lt_of_le one_lt_log_log_21_bwrt
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_bwrt)
        (Real.log_le_log (by norm_num) hLR21))
  have hX_pos : 0 < X := lt_trans zero_lt_one hX_gt1
  set δ : ℝ := 2 / X
  have hδ_pos : 0 < δ := by positivity
  set M : ℕ := Nat.floor (Real.sqrt u)
  have hlog_tau : Real.log (L.divisors.card : ℝ) =
      ∑ p ∈ L.primeFactors, Real.log ((L.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hL0, Nat.cast_prod,
      Real.log_prod fun p _ ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)]
  have hlog_L : u = ∑ p ∈ L.primeFactors, (L.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod : L = ∏ p ∈ L.primeFactors, p ^ L.factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hL0).symm
    dsimp only [u]
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  have hsplit := (Finset.sum_filter_add_sum_filter_not L.primeFactors (fun p ↦ p ≤ M)
    (fun p ↦ Real.log ((L.factorization p + 1 : ℕ) : ℝ))).symm
  -- Big primes `p > M`: `2 ^ (1 / δ) ≤ √u < p`, so `log (e_p + 1) ≤ δ * e_p * log p`
  have hbig : ∑ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M),
      Real.log ((L.factorization p + 1 : ℕ) : ℝ) ≤ 2 * u / X := by
    have h2_le_sqrt : (2 : ℝ) ^ (1 / δ) ≤ Real.sqrt u := by
      have h1 : 1 / δ = X / 2 := by dsimp only [δ]; field_simp [hX_pos.ne']
      rw [h1, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hmul_le : Real.log 2 * (X / 2) ≤ X / 2 := by
        have := mul_le_mul_of_nonneg_right log_two_le_one_bwrt (by positivity : (0 : ℝ) ≤ X / 2)
        linarith
      calc
        Real.exp (Real.log 2 * (X / 2)) ≤ Real.exp (X / 2) := Real.exp_le_exp.mpr hmul_le
        _ = Real.sqrt u := by
              rw [← Real.sqrt_sq (Real.exp_pos (X / 2)).le, ← Real.exp_natCast_mul]
              push_cast
              rw [show (2 : ℝ) * (X / 2) = X by ring, Real.exp_log hu_pos]
    have hterm : ∀ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M),
        Real.log ((L.factorization p + 1 : ℕ) : ℝ) ≤
          δ * ((L.factorization p : ℝ) * Real.log (p : ℝ)) := by
      intro p hp
      obtain ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hsqrt_lt_p : Real.sqrt u < (p : ℝ) := by
        have h1 : Real.sqrt u < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt u)
        have h2 : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show M + 1 ≤ p by omega)
        linarith
      have h2_le_p : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := le_trans h2_le_sqrt hsqrt_lt_p.le
      have he_nn : 0 ≤ δ * (L.factorization p : ℝ) := mul_nonneg hδ_pos.le (Nat.cast_nonneg _)
      have hpow_le : ((L.factorization p + 1 : ℕ) : ℝ) ≤
          (p : ℝ) ^ (δ * (L.factorization p : ℝ)) := by
        have hnat : L.factorization p + 1 ≤ 2 ^ L.factorization p := Nat.lt_two_pow_self
        have hpow_eq : ((2 ^ L.factorization p : ℕ) : ℝ) =
            ((2 : ℝ) ^ (1 / δ)) ^ (δ * (L.factorization p : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            show (1 / δ) * (δ * (L.factorization p : ℝ)) = (L.factorization p : ℝ) by
              field_simp [hδ_pos.ne'],
            Real.rpow_natCast]
          norm_cast
        calc
          ((L.factorization p + 1 : ℕ) : ℝ) ≤ ((2 ^ L.factorization p : ℕ) : ℝ) := by
            exact_mod_cast hnat
          _ = ((2 : ℝ) ^ (1 / δ)) ^ (δ * (L.factorization p : ℝ)) := hpow_eq
          _ ≤ (p : ℝ) ^ (δ * (L.factorization p : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2_le_p he_nn
      calc
        Real.log ((L.factorization p + 1 : ℕ) : ℝ)
            ≤ Real.log ((p : ℝ) ^ (δ * (L.factorization p : ℝ))) :=
              Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) hpow_le
        _ = (δ * (L.factorization p : ℝ)) * Real.log (p : ℝ) := Real.log_rpow hp_pos _
        _ = δ * ((L.factorization p : ℝ) * Real.log (p : ℝ)) := mul_assoc _ _ _
    calc
      ∑ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M),
          Real.log ((L.factorization p + 1 : ℕ) : ℝ)
          ≤ ∑ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M),
              δ * ((L.factorization p : ℝ) * Real.log (p : ℝ)) := Finset.sum_le_sum hterm
      _ = δ * ∑ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M),
              (L.factorization p : ℝ) * Real.log (p : ℝ) := (Finset.mul_sum ..).symm
      _ ≤ δ * ∑ p ∈ L.primeFactors, (L.factorization p : ℝ) * Real.log (p : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ ?_)
              hδ_pos.le
            exact mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
      _ = 2 * u / X := by rw [← hlog_L]; dsimp only [δ]; ring
  -- Small primes `p ≤ M`: at most `√u` primes, each with `log (e_p + 1) ≤ 3 * X`
  have hsmall : ∑ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M),
      Real.log ((L.factorization p + 1 : ℕ) : ℝ) ≤ 48 * u / X := by
    have hterm : ∀ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M),
        Real.log ((L.factorization p + 1 : ℕ) : ℝ) ≤ 3 * X := by
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have h2pow_le : 2 ^ L.factorization p ≤ L := by
        have h1 : 2 ^ L.factorization p ≤ p ^ L.factorization p :=
          Nat.pow_le_pow_left hp_pr.two_le _
        have h2 : p ^ L.factorization p ≤ L :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd L p)
        exact le_trans h1 h2
      have he_log2 : (L.factorization p : ℝ) * Real.log 2 ≤ u := by
        have h := Real.log_le_log (Nat.cast_pos.mpr (pow_pos (by decide) _))
          (show ((2 ^ L.factorization p : ℕ) : ℝ) ≤ (L : ℝ) by exact_mod_cast h2pow_le)
        rwa [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h
      have he_le : (L.factorization p : ℝ) ≤ 2 * u := by
        have h := mul_le_mul_of_nonneg_left half_le_log_two_bwrt
          (Nat.cast_nonneg (L.factorization p))
        linarith
      have he1_le : ((L.factorization p + 1 : ℕ) : ℝ) ≤ 3 * u := by
        push_cast; linarith
      have hlog3_le2 : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      calc
        Real.log ((L.factorization p + 1 : ℕ) : ℝ)
            ≤ Real.log (3 * u) := Real.log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _)) he1_le
        _ = Real.log 3 + X := Real.log_mul (by norm_num) hu_pos.ne'
        _ ≤ 3 * X := by linarith
    have hcard_le : ((L.primeFactors.filter (fun p ↦ p ≤ M)).card : ℝ) ≤ Real.sqrt u := by
      have hsub : L.primeFactors.filter (fun p ↦ p ≤ M) ⊆ Finset.Icc 1 M := by
        intro p hp
        obtain ⟨hp_mem, hp_le⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).one_le, hp_le⟩
      have hnat : (L.primeFactors.filter (fun p ↦ p ≤ M)).card ≤ M := by
        calc
          (L.primeFactors.filter (fun p ↦ p ≤ M)).card ≤ (Finset.Icc 1 M).card :=
            Finset.card_le_card hsub
          _ = M := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.sqrt_nonneg u))
    have hX_le : X ≤ 4 * u ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hu_pos] at h1
      linarith
    have hXsq_le : X ^ 2 ≤ 16 * Real.sqrt u := by
      have hsq : X ^ 2 ≤ (4 * u ^ ((1 : ℝ) / 4)) ^ 2 := pow_le_pow_left₀ hX_pos.le hX_le 2
      have hrhs : (4 * u ^ ((1 : ℝ) / 4)) ^ 2 = 16 * Real.sqrt u := by
        rw [mul_pow, ← Real.rpow_natCast (u ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul hu_pos.le,
          show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        norm_num
      linarith
    have hsqrt_X : Real.sqrt u * (3 * X) ≤ 48 * u / X := by
      rw [le_div_iff₀ hX_pos]
      have hmul := mul_le_mul_of_nonneg_left hXsq_le (Real.sqrt_nonneg u)
      have hsq_u : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith
    calc
      ∑ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M),
          Real.log ((L.factorization p + 1 : ℕ) : ℝ)
          ≤ ∑ _p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), (3 * X) := Finset.sum_le_sum hterm
      _ = ((L.primeFactors.filter (fun p ↦ p ≤ M)).card : ℝ) * (3 * X) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt u * (3 * X) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ 48 * u / X := hsqrt_X
  have h50_le : 50 * u / X ≤ 146 * u / X :=
    div_le_div_of_nonneg_right (by linarith) hX_pos.le
  have hsum_eq : 48 * u / X + 2 * u / X = 50 * u / X := by ring
  rw [hlog_tau, hsplit]
  linarith

/-- **Explicit `ω(N)` bound in terms of `radical N` (Prober Guard #5: requires `21 ≤ radical N`)**:
for every `N : ℕ` with `21 ≤ radical N`,
`(omega N : ℝ) ≤ 8 * Real.log (radical N : ℝ) / Real.log (Real.log (radical N : ℝ))`. -/
theorem omega_le_eight_log_rad_div_loglog {N : ℕ} (hR : 21 ≤ radical N) :
    (omega N : ℝ) ≤
      8 * Real.log (radical N : ℝ) / Real.log (Real.log (radical N : ℝ)) := by
  set R : ℕ := radical N
  have hRR21 : (21 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  set u : ℝ := Real.log (R : ℝ)
  set X : ℝ := Real.log u
  have hu_gt3 : 3 < u := lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hRR21)
  have hu_pos : 0 < u := by linarith
  have hX_gt1 : 1 < X :=
    lt_of_lt_of_le one_lt_log_log_21_bwrt
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_bwrt)
        (Real.log_le_log (by norm_num) hRR21))
  have hX_pos : 0 < X := lt_trans zero_lt_one hX_gt1
  set M : ℕ := Nat.floor (Real.sqrt u)
  set S_small := N.primeFactors.filter (fun p ↦ p ≤ M)
  set S_big := N.primeFactors.filter (fun p ↦ ¬ p ≤ M)
  have hcard_split : S_small.card + S_big.card = omega N := by
    unfold omega
    exact Finset.card_filter_add_card_filter_not (s := N.primeFactors) (p := fun p ↦ p ≤ M)
  have hlogR_eq : u = ∑ p ∈ N.primeFactors, Real.log (p : ℝ) := by
    dsimp only [u, R]
    unfold radical
    rw [Nat.cast_prod, Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsmall_le : (S_small.card : ℝ) ≤ 2 * u / X := by
    have hsub : S_small ⊆ Finset.Icc 1 M := by
      intro p hp
      obtain ⟨hp_mem, hp_le⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).one_le, hp_le⟩
    have hnat : S_small.card ≤ M := by
      calc
        S_small.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
        _ = M := by rw [Nat.card_Icc]; omega
    have hcard_sqrt : (S_small.card : ℝ) ≤ Real.sqrt u :=
      le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.sqrt_nonneg u))
    have hX_le : X ≤ 2 * Real.sqrt u := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hu_pos)
      rw [Real.log_sqrt hu_pos.le] at h
      linarith
    have hsqrt_le : Real.sqrt u ≤ 2 * u / X := by
      rw [le_div_iff₀ hX_pos]
      have hmul := mul_le_mul_of_nonneg_left hX_le (Real.sqrt_nonneg u)
      have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu_pos.le
      nlinarith
    exact hcard_sqrt.trans hsqrt_le
  have hbig_le : (S_big.card : ℝ) ≤ 2 * u / X := by
    have hterm : ∀ p ∈ S_big, X / 2 ≤ Real.log (p : ℝ) := by
      intro p hp
      have hp_gt : ¬ p ≤ M := (Finset.mem_filter.mp hp).2
      have hsqrt_lt_p : Real.sqrt u < (p : ℝ) := by
        have h1 : Real.sqrt u < (M : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt u)
        have h2 : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show M + 1 ≤ p by omega)
        linarith
      have hlog := Real.log_le_log (Real.sqrt_pos.mpr hu_pos) hsqrt_lt_p.le
      rwa [Real.log_sqrt hu_pos.le] at hlog
    have hsum_lb : (S_big.card : ℝ) * (X / 2) ≤ u := by
      calc
        (S_big.card : ℝ) * (X / 2)
            = ∑ _p ∈ S_big, (X / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ S_big, Real.log (p : ℝ) := Finset.sum_le_sum hterm
        _ ≤ ∑ p ∈ N.primeFactors, Real.log (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
                Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)
        _ = u := hlogR_eq.symm
    rw [le_div_iff₀ hX_pos]
    linarith
  have hcast : (omega N : ℝ) = (S_small.card : ℝ) + (S_big.card : ℝ) := by
    exact_mod_cast hcard_split.symm
  have h4_le8 : 4 * u / X ≤ 8 * u / X :=
    div_le_div_of_nonneg_right (by linarith) hX_pos.le
  have hsum_eq : 2 * u / X + 2 * u / X = 4 * u / X := by ring
  rw [hcast]
  linarith

/-! ### Block 2 — First Exploitation of `BakerExplicitABCStmt` (`1 + o(1)` + `EffectiveABC`) -/

/-- **Baker explicit *abc* `1 + o(1)` logarithmic bound**:
under `BakerExplicitABCStmt`, there exists `C > 0` such that for every coprime triple
`a + b = c` (`a, b > 0`) with `R := radical (a * b * c)` satisfying `21 ≤ R`,
`log c < log C + (1 + (1 + 8 log log log R) / log log R) * log R`. -/
theorem baker_explicit_abc_one_plus_o_one (hBaker : BakerExplicitABCStmt) :
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
        21 ≤ radical (a * b * c) →
        let R : ℝ := (radical (a * b * c) : ℝ)
        Real.log (c : ℝ) < Real.log C +
          (1 + (1 + 8 * Real.log (Real.log (Real.log R))) / Real.log (Real.log R)) * Real.log R := by
  obtain ⟨C, hC_pos, hB⟩ := hBaker
  refine ⟨C, hC_pos, fun a b c ha hb hadd hcop hR21 ↦ ?_⟩
  dsimp only
  set R_nat : ℕ := radical (a * b * c)
  set R : ℝ := (R_nat : ℝ)
  have hRR21 : (21 : ℝ) ≤ R := by dsimp only [R]; exact_mod_cast hR21
  have hR_pos : 0 < R := by linarith
  have hlogR_gt3 : 3 < Real.log R :=
    lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hRR21)
  have hlogR_pos : 0 < Real.log R := by linarith
  have hloglogR_gt1 : 1 < Real.log (Real.log R) :=
    lt_of_lt_of_le one_lt_log_log_21_bwrt
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_bwrt)
        (Real.log_le_log (by norm_num) hRR21))
  have hloglogR_pos : 0 < Real.log (Real.log R) := lt_trans zero_lt_one hloglogR_gt1
  have hlogloglogR_pos : 0 < Real.log (Real.log (Real.log R)) := Real.log_pos hloglogR_gt1
  set ε : ℝ := 1 / Real.log (Real.log R)
  have hε_pos : 0 < ε := one_div_pos.mpr hloglogR_pos
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt := hB ε hε_pos a b c ha hb hadd hcop
  have hzpow : ε ^ (-(omega (a * b * c) : ℤ)) =
      (Real.log (Real.log R)) ^ (omega (a * b * c)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    dsimp only [ε]
    rw [one_div, inv_inv]
  rw [hzpow] at hlt
  have hrhs_pos : 0 < C * (Real.log (Real.log R)) ^ (omega (a * b * c)) * R ^ (1 + ε) :=
    mul_pos (mul_pos hC_pos (pow_pos hloglogR_pos _)) (Real.rpow_pos_of_pos hR_pos _)
  have hlog_lt := Real.log_lt_log hc_pos hlt
  rw [Real.log_mul (mul_pos hC_pos (pow_pos hloglogR_pos _)).ne'
      (Real.rpow_pos_of_pos hR_pos _).ne',
    Real.log_mul hC_pos.ne' (pow_pos hloglogR_pos _).ne',
    Real.log_pow, Real.log_rpow hR_pos] at hlog_lt
  have homega_le : (omega (a * b * c) : ℝ) ≤ 8 * Real.log R / Real.log (Real.log R) :=
    omega_le_eight_log_rad_div_loglog hR21
  have homega_term :
      (omega (a * b * c) : ℝ) * Real.log (Real.log (Real.log R)) ≤
        (8 * Real.log R / Real.log (Real.log R)) * Real.log (Real.log (Real.log R)) :=
    mul_le_mul_of_nonneg_right homega_le hlogloglogR_pos.le
  have hcombine :
      (8 * Real.log R / Real.log (Real.log R)) * Real.log (Real.log (Real.log R)) +
        (1 + ε) * Real.log R =
      (1 + (1 + 8 * Real.log (Real.log (Real.log R))) / Real.log (Real.log R)) * Real.log R := by
    dsimp only [ε]
    field_simp [hloglogR_pos.ne']
    ring
  linarith

/-- **Clean bridge `BakerExplicitABCStmt → ∃ K, EffectiveABCConjectureStmt K`**:
absorbing `(2 / η) ^ ω(a * b * c)` into `rad(a * b * c) ^ (η / 2)` by splitting primes at
`(2 / η) ^ (2 / η)`. -/
theorem effective_abc_of_baker_explicit_abc (hBaker : BakerExplicitABCStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  obtain ⟨C, hC_pos, hB⟩ := hBaker
  let K : ℝ → ℝ := fun η ↦
    C * (max 1 (2 / η)) ^ (Nat.ceil ((max 1 (2 / η)) ^ (2 / η)))
  refine ⟨K, fun η hη ↦ ?_⟩
  let A : ℝ := max 1 (2 / η)
  let B : ℕ := Nat.ceil (A ^ (2 / η))
  have hA_ge1 : 1 ≤ A := le_max_left 1 (2 / η)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hK_pos : 0 < K η := mul_pos hC_pos (pow_pos hA_pos B)
  refine ⟨hK_pos, fun a b c ha hb hadd hcop ↦ ?_⟩
  have hε_pos : 0 < η / 2 := by linarith
  have hlt := hB (η / 2) hε_pos a b c ha hb hadd hcop
  set N : ℕ := a * b * c
  have hN_ne0 : N ≠ 0 := (Nat.mul_pos (Nat.mul_pos ha hb) (by omega)).ne'
  have hrad_pos : (0 : ℝ) < (radical N : ℝ) := Nat.cast_pos.mpr (radical_dvd_self hN_ne0).2
  have hzpow : (η / 2) ^ (-(omega N : ℤ)) = (2 / η) ^ (omega N) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    congr 1
    field_simp [hη.ne']
  rw [hzpow] at hlt
  have hratio : ((2 / η) ^ (omega N)) / (radical N : ℝ) ^ (η / 2) ≤ A ^ B := by
    have hrad_rpow : (radical N : ℝ) ^ (η / 2) =
        ∏ p ∈ N.primeFactors, (p : ℝ) ^ (η / 2) := by
      unfold radical
      rw [Nat.cast_prod, finset_prod_rpow_bwrt _ _ _ fun p _ ↦ Nat.cast_nonneg p]
    have hnum_eq : (2 / η) ^ (omega N) = ∏ _p ∈ N.primeFactors, (2 / η) := by
      unfold omega
      rw [Finset.prod_const]
    rw [hnum_eq, hrad_rpow, ← Finset.prod_div_distrib]
    let f : ℕ → ℝ := fun p ↦ (2 / η) / (p : ℝ) ^ (η / 2)
    have hf_nn : ∀ p ∈ N.primeFactors, 0 ≤ f p := fun p _ ↦
      div_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    change ∏ p ∈ N.primeFactors, f p ≤ A ^ B
    rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p ↦ p ≤ B) f]
    have hbig : ∏ p ∈ N.primeFactors.filter (fun p ↦ ¬ p ≤ B), f p ≤ 1 := by
      refine finset_prod_le_one_bwrt _ _ (fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1) ?_
      intro p hp
      obtain ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp_mem).pos
      rw [div_le_one (Real.rpow_pos_of_pos hp_pos _)]
      have hA_le_p : A ^ (2 / η) ≤ (p : ℝ) := by
        have h1 : A ^ (2 / η) ≤ (B : ℝ) := Nat.le_ceil _
        have h2 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show B ≤ p by omega)
        linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hA_le_p hε_pos.le
      rw [← Real.rpow_mul hA_pos.le, show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'],
        Real.rpow_one] at hpow
      exact (le_max_right 1 (2 / η)).trans hpow
    have hsmall : ∏ p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), f p ≤ A ^ B := by
      have hterm : ∀ p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), f p ≤ A := by
        intro p hp
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
        have hden_ge1 : 1 ≤ (p : ℝ) ^ (η / 2) := Real.one_le_rpow hp_ge1 hε_pos.le
        have h1 : f p ≤ 2 / η := div_le_self (by positivity) hden_ge1
        exact h1.trans (le_max_right 1 (2 / η))
      have hprod_le : ∏ p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), f p ≤
          A ^ (N.primeFactors.filter (fun p ↦ p ≤ B)).card := by
        calc
          ∏ p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), f p
              ≤ ∏ _p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), A :=
                Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1) hterm
          _ = A ^ (N.primeFactors.filter (fun p ↦ p ≤ B)).card := Finset.prod_const A
      have hcard_le : (N.primeFactors.filter (fun p ↦ p ≤ B)).card ≤ B := by
        have hsub : N.primeFactors.filter (fun p ↦ p ≤ B) ⊆ Finset.Icc 1 B := by
          intro p hp
          obtain ⟨hp_mem, hp_le⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).one_le, hp_le⟩
        calc
          (N.primeFactors.filter (fun p ↦ p ≤ B)).card ≤ (Finset.Icc 1 B).card :=
            Finset.card_le_card hsub
          _ = B := by rw [Nat.card_Icc]; omega
      exact hprod_le.trans (pow_le_pow_right₀ hA_ge1 hcard_le)
    have hsmall_nn : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p ↦ p ≤ B), f p :=
      Finset.prod_nonneg fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1
    nlinarith
  have hmul_le : (2 / η) ^ (omega N) ≤ A ^ B * (radical N : ℝ) ^ (η / 2) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hrad_pos _)).mp hratio
  calc
    (c : ℝ) < C * (2 / η) ^ (omega N) * (radical N : ℝ) ^ (1 + η / 2) := hlt
    _ ≤ C * (A ^ B * (radical N : ℝ) ^ (η / 2)) * (radical N : ℝ) ^ (1 + η / 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmul_le hC_pos.le)
            (Real.rpow_nonneg hrad_pos.le _)
    _ = K η * ((radical N : ℝ) ^ (η / 2) * (radical N : ℝ) ^ (1 + η / 2)) := by
          dsimp only [K, A, B]; ring
    _ = K η * (radical N : ℝ) ^ (1 + η) := by
          rw [← Real.rpow_add hrad_pos, show η / 2 + (1 + η / 2) = 1 + η by ring]

/-! ### Block 3 — All-OPN Sub-Polynomial `3/2` Wall (ZERO `τ`, ZERO `ω`, ZERO `+δ`!) -/

/-- **All-OPN sub-polynomial `3/2` wall under `EffectiveABCConjectureStmt`**
(ZERO `τ` bound, ZERO `ω` bound, ZERO `+δ`!):
there exist `Y₀ : ℕ` and `C₁, C₂ > 0` such that EVERY odd perfect number `n` with
`Y₀ ≤ P₁(n)` satisfies:
- `v_q(n) + 1 ≤ √(P₁(n)) * exp(C₁ log P₁(n) / log log P₁(n))` for all `q ∈ n.primeFactors`;
- `log n ≤ P₁(n)^{3/2} * exp(C₁ log P₁(n) / log log P₁(n))`;
- `(log n)^{2/3} * exp(-C₂ log log n / log log log n) ≤ P₁(n)`. -/
theorem opn_subpoly_three_halves_all_exp_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) :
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
  obtain ⟨hK_pos, hK_abc⟩ := hABC (1 / 2) (by norm_num)
  let K₀ : ℝ := K (1 / 2)
  obtain ⟨C_crude, hCcrude_pos, hcrude⟩ :=
    opn_exponent_and_largest_prime_two_thirds_of_abc hABC (δ := (1 : ℝ) / 2) (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_bwrt
  let A₀ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₀_pos : 0 < A₀ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₀]; linarith
  let C₁' : ℝ := max 0 (Real.log (A₀ + 3)) + 294
  let C₁ : ℝ := C₁' + 3
  have hC₁'_pos : 0 < C₁' := by
    have : 0 ≤ max 0 (Real.log (A₀ + 3)) := le_max_left _ _
    dsimp only [C₁']; linarith
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; linarith
  let Y₀ : ℕ := max 21 (Nat.ceil C_crude)
  refine ⟨Y₀, C₁, C₁, hC₁_pos, hC₁_pos, fun n hodd hperf hY₀ ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨hn3, hY3, hY_le_n, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  have hY21 : 21 ≤ Y_nat := le_trans (le_max_left 21 _) hY₀
  have hYR21 : (21 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY21
  have hY_pos : 0 < Y := by linarith
  have hCcrude_le_Y : C_crude ≤ Y := by
    have h1 : Nat.ceil C_crude ≤ Y_nat := le_trans (le_max_right 21 _) hY₀
    have h2 : (Nat.ceil C_crude : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast h1
    exact (Nat.le_ceil C_crude).trans h2
  set u : ℝ := Real.log Y
  set X : ℝ := Real.log u
  have hu_gt3 : 3 < u := lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hYR21)
  have hu_pos : 0 < u := by linarith
  have hX_gt1 : 1 < X :=
    lt_of_lt_of_le one_lt_log_log_21_bwrt
      (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_bwrt)
        (Real.log_le_log (by norm_num) hYR21))
  have hX_pos : 0 < X := lt_trans zero_lt_one hX_gt1
  have hu_div_X_ge2 : 2 ≤ u / X := two_le_div_log_bwrt (by linarith)
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * u) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  -- Part 1: Every exponent satisfies `L ≤ √Y * exp(C₁' * u / X)` (hence also with `C₁`)
  have hL_bound' : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ Real.sqrt Y * Real.exp (C₁' * u / X) := by
    intro q hq
    obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    set e : ℕ := n.factorization q
    set L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hqR3)
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
    -- Component `abc` at `ε = 1 / 2` + cyclotomic-order splitting
    obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_bwrt (e := e) hq_pr
    have habc_lt := hK_abc 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hadd hcop
    have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      unfold radical
      exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
    have hrad_leR : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
        (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have : L - 1 = e := by omega
      rw [this]
      exact_mod_cast hrad_le
    have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
        K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hrad_rpow : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
          ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)
      exact habc_lt.le.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
    have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
        Real.log K₀ + 3 * Real.log (q : ℝ) +
          (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
      rw [Nat.cast_pow, Real.log_pow,
        Real.log_mul hK_pos.ne'
          (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
        Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
        Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
        Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
      have : L - 1 = e := by omega
      rwa [this]
    have hsplit := log_radical_sigma_prime_pow_le_order_split hq_pr hq3 hL2 hq_le_Y hSmooth'
    have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith
    have hsqrt_q_le : Real.sqrt (Y * u * Real.log (q : ℝ)) ≤
        Real.sqrt (Y * u) * Real.log (q : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg hY_pos.le hu_pos.le)]
      have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
        (Real.sqrt_le_left hlogq_pos.le).mpr
          (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
      exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
    have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
      (le_max_right 0 (Real.log K₀)).trans
        (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
    have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
        ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
      hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
    have hmul_logq : (L : ℝ) * Real.log (q : ℝ) ≤
        (max 0 (Real.log K₀) + 3 + (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 +
          (3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * u)) * Real.log (q : ℝ) := by
      have htau_nn : (0 : ℝ) ≤ (L.divisors.card : ℝ) := Nat.cast_nonneg _
      have h32 : (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * u * Real.log (q : ℝ))) ≤
          ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * u)) * Real.log (q : ℝ) := by
        calc
          (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * u * Real.log (q : ℝ)))
              ≤ (3 / 2) * ((L.divisors.card : ℝ) * (Real.sqrt (Y * u) * Real.log (q : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_q_le htau_nn) (by norm_num)
          _ = ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * u)) * Real.log (q : ℝ) := by ring
      dsimp only [Y, u] at h32 ⊢
      linarith
    have hL_lin : (L : ℝ) ≤ A₀ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * u) := by
      have h := le_of_mul_le_mul_right hmul_logq hlogq_pos
      dsimp only [A₀]; linarith
    have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
      have : 1 ≤ L.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hL_prod : (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * u) := by
      have h1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) * Real.sqrt (Y * u) :=
        one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_YlogY_ge1
      have hA_mul : A₀ ≤ A₀ * ((L.divisors.card : ℝ) * Real.sqrt (Y * u)) :=
        le_mul_of_one_le_right hA₀_pos.le h1
      linarith
    -- Crude bound `L ≤ C_crude * Y ≤ Y ^ 2` gives Wigert bound `log τ(L) ≤ 292 * u / X`
    have hL_le_Ysq : (L : ℝ) ≤ Y ^ (2 : ℕ) := by
      have hc := ((hcrude n hodd hperf).1 q hq).1
      rw [show ((1 : ℝ) / 2 + 1 / 2) = 1 by norm_num, Real.rpow_one] at hc
      have h1 : C_crude * Y ≤ Y * Y := mul_le_mul_of_nonneg_right hCcrude_le_Y hY_pos.le
      dsimp only [Y] at h1 ⊢
      nlinarith
    have hlog_tau_le : Real.log (L.divisors.card : ℝ) ≤ 292 * u / X := by
      by_cases hL21 : 21 ≤ L
      · have hwig := log_tau_le_wigert_explicit hL21
        have hLR21 : (21 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL21
        have hlogL_gt3 : 3 < Real.log (L : ℝ) :=
          lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hLR21)
        have hlogL_le : Real.log (L : ℝ) ≤ 2 * u := by
          have h := Real.log_le_log hL_pos hL_le_Ysq
          rw [Real.log_pow] at h
          push_cast at h
          exact h
        have hmono : Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤
            (2 * u) / Real.log (2 * u) :=
          div_log_le_div_log_bwrt (lt_trans exp_one_lt_three_bwrt hlogL_gt3).le hlogL_le
        have hden_le : Real.log (2 * u) ≥ X := Real.log_le_log hu_pos (by linarith)
        have hstep : (2 * u) / Real.log (2 * u) ≤ (2 * u) / X :=
          div_le_div_of_nonneg_left (by positivity) hX_pos hden_le
        have h146 : 146 * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
            146 * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
        have h292 : 146 * ((2 * u) / X) = 292 * u / X := by ring
        rw [h146] at hwig
        linarith [mul_le_mul_of_nonneg_left (hmono.trans hstep) (by norm_num : (0 : ℝ) ≤ 146)]
      · have htau_le21 : (L.divisors.card : ℝ) ≤ 21 := by
          have h1 : L.divisors.card ≤ L := Nat.card_divisors_le_self L
          exact_mod_cast (show L.divisors.card ≤ 21 by omega)
        have hlog21_le20 : Real.log 21 ≤ 20 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21)]
        have hlog_le : Real.log (L.divisors.card : ℝ) ≤ 20 :=
          (Real.log_le_log (by linarith) htau_le21).trans hlog21_le20
        have h292_ge : 20 ≤ 292 * u / X := by
          have h1 : 292 * u / X = 292 * (u / X) := by ring
          linarith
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
        have h := log_le_four_mul_div_log_bwrt (by linarith : 1 < u)
        have h4 : 4 * u / X = 4 * (u / X) := by ring
        linarith
      have h292 : 292 * u / X = 292 * (u / X) := by ring
      have hC1' : C₁' * u / X = (max 0 (Real.log (A₀ + 3)) + 294) * (u / X) := by
        dsimp only [C₁']; ring
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_div
    rw [Real.exp_log (div_pos hL_pos (Real.sqrt_pos.mpr hY_pos)),
      div_le_iff₀ (Real.sqrt_pos.mpr hY_pos)] at hexp
    linarith
  have hpart1 : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ Real.sqrt Y * Real.exp (C₁ * u / X) := by
    intro q hq
    have hexp_mono : Real.exp (C₁' * u / X) ≤ Real.exp (C₁ * u / X) := by
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hX_pos.le)
      have : C₁' ≤ C₁ := by dsimp only [C₁]; linarith
      exact mul_le_mul_of_nonneg_right this hu_pos.le
    exact (hL_bound' q hq).trans (mul_le_mul_of_nonneg_left hexp_mono (Real.sqrt_nonneg Y))
  -- Part 2: `log n ≤ Y^{3/2} * exp(C₁ * u / X)` via `π(Y) ≤ 8 Y / log Y`
  have hpart2 : Real.log (n : ℝ) ≤ Y ^ ((3 : ℝ) / 2) * Real.exp (C₁ * u / X) := by
    have hsub : n.primeFactors ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
    have hcard_le : (n.primeFactors.card : ℝ) ≤ 8 * Y / u := by
      calc
        (n.primeFactors.card : ℝ) ≤ (((Finset.Icc 1 Y_nat).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ 8 * Y / u := primeCounting_le_eight_mul_div_log_bwrt (by omega)
    have h8_le_exp : (8 : ℝ) ≤ Real.exp (3 * u / X) := by
      have hlog8 : Real.log 8 ≤ 3 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
        push_cast
        linarith [log_two_le_one_bwrt]
      have h3_le : (3 : ℝ) ≤ 3 * u / X := by
        have h1 : 3 * u / X = 3 * (u / X) := by ring
        linarith
      have h := Real.exp_le_exp.mpr (hlog8.trans h3_le)
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at h
    have hY32 : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,
        show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hY_pos]
      congr 1; norm_num
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ n.primeFactors, (Real.sqrt Y * Real.exp (C₁' * u / X) * u) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
            have h1 : (n.factorization q : ℝ) ≤ Real.sqrt Y * Real.exp (C₁' * u / X) :=
              le_trans (by exact_mod_cast Nat.le_succ _) (hL_bound' q hq)
            have h2 : Real.log (q : ℝ) ≤ u :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (by dsimp only [Y]; exact_mod_cast hq_le_Y)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (n.primeFactors.card : ℝ) * (Real.sqrt Y * Real.exp (C₁' * u / X) * u) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * Y / u) * (Real.sqrt Y * Real.exp (C₁' * u / X) * u) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (Y * Real.sqrt Y) * (8 * Real.exp (C₁' * u / X)) := by
            field_simp [hu_pos.ne']
      _ ≤ Y ^ ((3 : ℝ) / 2) * (Real.exp (3 * u / X) * Real.exp (C₁' * u / X)) := by
            rw [hY32]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right h8_le_exp (Real.exp_pos _).le)
              (Real.rpow_nonneg hY_pos.le _)
      _ = Y ^ ((3 : ℝ) / 2) * Real.exp (C₁ * u / X) := by
            rw [← Real.exp_add]
            congr 2
            dsimp only [C₁]
            ring
  -- Part 3: Invert Part 2 cleanly by splitting on `(log n)^(2/3) ≤ Y` vs `Y < (log n)^(2/3)`
  have hpart3 : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
      Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
        Real.log (Real.log (Real.log (n : ℝ))))) ≤ Y := by
    have hn21 : (21 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans hY21 hY_le_n
    have hlogn_gt3 : 3 < Real.log (n : ℝ) :=
      lt_of_lt_of_le three_lt_log_21_bwrt (Real.log_le_log (by norm_num) hn21)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hloglogn_gt1 : 1 < Real.log (Real.log (n : ℝ)) :=
      lt_of_lt_of_le one_lt_log_log_21_bwrt
        (Real.log_le_log (lt_trans (by norm_num) three_lt_log_21_bwrt)
          (Real.log_le_log (by norm_num) hn21))
    have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := lt_trans zero_lt_one hloglogn_gt1
    have hlogloglogn_pos : 0 < Real.log (Real.log (Real.log (n : ℝ))) :=
      Real.log_pos hloglogn_gt1
    by_cases hY_ge : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ Y
    · have hexp_le1 : Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
          Real.log (Real.log (Real.log (n : ℝ))))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hpos : 0 ≤ C₁ * Real.log (Real.log (n : ℝ)) /
            Real.log (Real.log (Real.log (n : ℝ))) := by positivity
        linarith
      calc
        (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) *
            Real.exp (-(C₁ * Real.log (Real.log (n : ℝ)) /
              Real.log (Real.log (Real.log (n : ℝ)))))
            ≤ (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) * 1 :=
              mul_le_mul_of_nonneg_left hexp_le1 (Real.rpow_nonneg hlogn_pos.le _)
        _ = (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) := mul_one _
        _ ≤ Y := hY_ge
    · push Not at hY_ge
      have hY_le_logn : Y ≤ Real.log (n : ℝ) := by
        have hpow_le : (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ Real.log (n : ℝ) := by
          calc
            (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3) ≤ (Real.log (n : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Real.log (n : ℝ) := Real.rpow_one _
        linarith
      have hu_le_lln : u ≤ Real.log (Real.log (n : ℝ)) := Real.log_le_log hY_pos hY_le_logn
      have hmono : u / X ≤ Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ))) :=
        div_log_le_div_log_bwrt (lt_trans exp_one_lt_three_bwrt hu_gt3).le hu_le_lln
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
        have h2 : C₁ * (u / X) ≤
            C₁ * (Real.log (Real.log (n : ℝ)) / Real.log (Real.log (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmono hC₁_pos.le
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

/-- **All-OPN sub-polynomial `3/2` wall under `BakerExplicitABCStmt`**
(direct corollary combining `effective_abc_of_baker_explicit_abc` and
`opn_subpoly_three_halves_all_exp_of_abc`). -/
theorem opn_subpoly_three_halves_all_exp_of_baker_abc (hBaker : BakerExplicitABCStmt) :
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
  obtain ⟨K, hABC⟩ := effective_abc_of_baker_explicit_abc hBaker
  exact opn_subpoly_three_halves_all_exp_of_abc hABC

/-! ### Block 4 — `reducedTau` & Geometric-Sum Prime-Power Splitting -/

/-- **Reduced divisor count `reducedTau L`**:
divides `τ(L)` by `(max_{p ∣ L} v_p(L)) + 1` (returning `1` for `L ≤ 1`).
In particular, `reducedTau (p ^ a) = 1` and `reducedTau (2 * p ^ a) ≤ 2` for ALL `a : ℕ`,
even as `τ(p ^ a) = a + 1 → ∞`! -/
@[expose] noncomputable def reducedTau (L : ℕ) : ℕ :=
  if L ≤ 1 then 1
  else L.divisors.card / (L.primeFactors.sup (fun p ↦ L.factorization p) + 1)

/-- For every prime `p` and EVERY `a : ℕ` (completely unbounded `τ(p ^ a) = a + 1`),
`reducedTau (p ^ a) = 1`. -/
theorem reducedTau_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    reducedTau (p ^ a) = 1 := by
  by_cases ha : a = 0
  · subst ha
    unfold reducedTau
    simp only [pow_zero, le_refl, ↓reduceIte]
  · have hpa2 : 2 ≤ p ^ a := le_trans hp.two_le (Nat.le_self_pow ha p)
    unfold reducedTau
    split_ifs with hle
    · omega
    · have hpf : (p ^ a).primeFactors = {p} := Nat.primeFactors_prime_pow ha hp
      have hsup : (p ^ a).primeFactors.sup (fun r ↦ (p ^ a).factorization r) = a := by
        rw [hpf, Finset.sup_singleton, hp.factorization_pow, Finsupp.single_eq_same]
      have hcard : (p ^ a).divisors.card = a + 1 := by
        rw [Nat.card_divisors (pow_ne_zero a hp.ne_zero), hpf, Finset.prod_singleton,
          hp.factorization_pow, Finsupp.single_eq_same]
      rw [hcard, hsup, Nat.div_self (Nat.succ_pos a)]

/-- For every prime `p` (in particular every odd prime `p`) and EVERY `a : ℕ` (completely unbounded
`τ(2 * p ^ a)`), `reducedTau (2 * p ^ a) ≤ 2`. -/
theorem reducedTau_two_mul_prime_pow {p : ℕ} (hp : p.Prime) (a : ℕ) :
    reducedTau (2 * p ^ a) ≤ 2 := by
  by_cases ha : a = 0
  · subst ha
    rw [pow_zero, mul_one]
    have h2 : reducedTau (2 ^ 1) = 1 := reducedTau_prime_pow Nat.prime_two 1
    rw [pow_one] at h2
    omega
  · by_cases hp2 : p = 2
    · subst hp2
      rw [show 2 * 2 ^ a = 2 ^ (a + 1) by ring, reducedTau_prime_pow Nat.prime_two (a + 1)]
      omega
    · have ha1 : 1 ≤ a := by omega
      have hgt1 : 2 ≤ 2 * p ^ a := by have := pow_pos hp.pos a; omega
      unfold reducedTau
      split_ifs with hle
      · omega
      · have hpf : (2 * p ^ a).primeFactors = {2, p} := by
          rw [Nat.primeFactors_mul (by decide) (pow_ne_zero a hp.ne_zero),
            Nat.prime_two.primeFactors, Nat.primeFactors_prime_pow ha hp,
            Finset.singleton_union]
        have hfact2 : (2 * p ^ a).factorization 2 = 1 := by
          rw [Nat.factorization_mul (by decide) (pow_ne_zero a hp.ne_zero), add_apply,
            Nat.prime_two.factorization_self, hp.factorization_pow, Finsupp.single_apply]
          split_ifs with h
          · exact absurd h.symm hp2
          · rfl
        have hfactp : (2 * p ^ a).factorization p = a := by
          rw [Nat.factorization_mul (by decide) (pow_ne_zero a hp.ne_zero), add_apply,
            Nat.prime_two.factorization, Finsupp.single_apply, hp.factorization_pow,
            Finsupp.single_eq_same]
          simp only [hp2, ↓reduceIte, zero_add]
        have hsup : (2 * p ^ a).primeFactors.sup (fun r ↦ (2 * p ^ a).factorization r) = a := by
          rw [hpf, Finset.sup_insert, Finset.sup_singleton, hfact2, hfactp]
          change max 1 a = a
          omega
        have hcard : (2 * p ^ a).divisors.card = 2 * (a + 1) := by
          rw [Nat.card_divisors (Nat.mul_ne_zero (by decide) (pow_ne_zero a hp.ne_zero)),
            hpf, Finset.prod_pair (Ne.symm hp2), hfact2, hfactp]
        rw [hcard, hsup, Nat.mul_div_cancel _ (Nat.succ_pos a)]

private theorem geom_sum_pow_le_two_mul_bwrt {r : ℝ} (hr : 2 ≤ r) :
    ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), r ^ j ≤ 2 * r ^ m
  | 0 => by simp only [pow_zero, mul_one]; norm_num
  | m + 1 => by
    rw [Finset.sum_range_succ]
    have ih := geom_sum_pow_le_two_mul_bwrt hr m
    have hrm_nn : 0 ≤ r ^ m := pow_nonneg (by linarith) m
    have h2r : 2 * r ^ m ≤ r ^ (m + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right hr hrm_nn
    linarith

private theorem geom_sum_inv_pow_le_two_bwrt {r : ℝ} (hr : 2 ≤ r) :
    ∀ m : ℕ, ∑ t ∈ Finset.range m, (1 / r) ^ t ≤ 2 := by
  have hhalf : ∀ m : ℕ, ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t + 2 * (1 / 2 : ℝ) ^ m = 2 := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, mul_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  intro m
  have hr_pos : 0 < r := by linarith
  have hinv_le : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hr
  have hsum_le : ∑ t ∈ Finset.range m, (1 / r) ^ t ≤ ∑ t ∈ Finset.range m, (1 / 2 : ℝ) ^ t :=
    Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (by positivity) hinv_le t
  have htail_nn : 0 ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith [hhalf m]

/-- **Geometric-sum prime-power splitting**:
for every prime `p`, every `a : ℕ`, and all `0 < A`, `0 < B`,
`∑ j ∈ Finset.range (a + 1), min ((p ^ j : ℝ) * A) (B / (p ^ j : ℝ)) ≤ 4 * Real.sqrt (A * B)`. -/
theorem geom_sum_min_prime_pow_le_four_sqrt {p : ℕ} (hp : p.Prime) (a : ℕ)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∑ j ∈ Finset.range (a + 1), min ((p ^ j : ℝ) * A) (B / (p ^ j : ℝ)) ≤
      4 * Real.sqrt (A * B) := by
  classical
  set r : ℝ := (p : ℝ)
  have hr2 : 2 ≤ r := by dsimp only [r]; exact_mod_cast hp.two_le
  have hr_pos : 0 < r := by linarith
  have hsqrt_pos : 0 < Real.sqrt (A * B) := Real.sqrt_pos.mpr (mul_pos hA hB)
  set S := Finset.range (a + 1)
  set S₁ := S.filter (fun j ↦ r ^ j * A ≤ Real.sqrt (A * B))
  set S₂ := S.filter (fun j ↦ ¬ r ^ j * A ≤ Real.sqrt (A * B))
  have hsplit := (Finset.sum_filter_add_sum_filter_not S
    (fun j ↦ r ^ j * A ≤ Real.sqrt (A * B))
    (fun j ↦ min (r ^ j * A) (B / r ^ j))).symm
  -- First half `S₁`: geometric sum bounded by `2 * √(A * B)`
  have hsum1 : ∑ j ∈ S₁, min (r ^ j * A) (B / r ^ j) ≤ 2 * Real.sqrt (A * B) := by
    by_cases hne : S₁.Nonempty
    · set j₁ := S₁.max' hne
      have hj₁_mem : j₁ ∈ S₁ := Finset.max'_mem S₁ hne
      have hj₁_le : r ^ j₁ * A ≤ Real.sqrt (A * B) := (Finset.mem_filter.mp hj₁_mem).2
      have hS₁_sub : S₁ ⊆ Finset.range (j₁ + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S₁ j hj))
      calc
        ∑ j ∈ S₁, min (r ^ j * A) (B / r ^ j)
            ≤ ∑ j ∈ S₁, (r ^ j * A) := Finset.sum_le_sum fun j _ ↦ min_le_left _ _
        _ ≤ ∑ j ∈ Finset.range (j₁ + 1), (r ^ j * A) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun j _ _ ↦ by positivity
        _ = (∑ j ∈ Finset.range (j₁ + 1), r ^ j) * A := (Finset.sum_mul ..).symm
        _ ≤ (2 * r ^ j₁) * A :=
              mul_le_mul_of_nonneg_right (geom_sum_pow_le_two_mul_bwrt hr2 j₁) hA.le
        _ = 2 * (r ^ j₁ * A) := by ring
        _ ≤ 2 * Real.sqrt (A * B) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  -- Second half `S₂`: geometric decay bounded by `2 * √(A * B)`
  have hsum2 : ∑ j ∈ S₂, min (r ^ j * A) (B / r ^ j) ≤ 2 * Real.sqrt (A * B) := by
    by_cases hne : S₂.Nonempty
    · set j₂ := S₂.min' hne
      have hj₂_mem : j₂ ∈ S₂ := Finset.min'_mem S₂ hne
      have hj₂_gt : Real.sqrt (A * B) < r ^ j₂ * A :=
        lt_of_not_ge (Finset.mem_filter.mp hj₂_mem).2
      have hB_div_le : B / r ^ j₂ ≤ Real.sqrt (A * B) := by
        rw [div_le_iff₀ (pow_pos hr_pos j₂)]
        have hmul := mul_le_mul_of_nonneg_left hj₂_gt.le hsqrt_pos.le
        rw [Real.mul_self_sqrt (mul_pos hA hB).le] at hmul
        have hmul2 : A * B ≤ A * (Real.sqrt (A * B) * r ^ j₂) := by linarith
        exact le_of_mul_le_mul_left hmul2 hA
      have hS₂_sub : S₂ ⊆ (Finset.range (a + 1)).image (fun t ↦ j₂ + t) := by
        intro j hj
        have hj_ge : j₂ ≤ j := Finset.min'_le S₂ j hj
        have hj_lt : j < a + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact Finset.mem_image.mpr ⟨j - j₂, Finset.mem_range.mpr (by omega), by omega⟩
      have hinj : Set.InjOn (fun t : ℕ ↦ j₂ + t) (Finset.range (a + 1) : Set ℕ) :=
        fun t₁ _ t₂ _ h ↦ Nat.add_left_cancel h
      calc
        ∑ j ∈ S₂, min (r ^ j * A) (B / r ^ j)
            ≤ ∑ j ∈ S₂, (B / r ^ j) := Finset.sum_le_sum fun j _ ↦ min_le_right _ _
        _ ≤ ∑ j ∈ (Finset.range (a + 1)).image (fun t ↦ j₂ + t), (B / r ^ j) :=
              Finset.sum_le_sum_of_subset_of_nonneg hS₂_sub fun j _ _ ↦ by positivity
        _ = ∑ t ∈ Finset.range (a + 1), (B / r ^ (j₂ + t)) := Finset.sum_image hinj
        _ = ∑ t ∈ Finset.range (a + 1), ((B / r ^ j₂) * (1 / r) ^ t) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [pow_add, one_div_pow]
              field_simp [(pow_pos hr_pos j₂).ne', (pow_pos hr_pos t).ne']
        _ = (B / r ^ j₂) * ∑ t ∈ Finset.range (a + 1), (1 / r) ^ t := (Finset.mul_sum ..).symm
        _ ≤ (B / r ^ j₂) * 2 :=
              mul_le_mul_of_nonneg_left (geom_sum_inv_pow_le_two_bwrt hr2 (a + 1)) (by positivity)
        _ ≤ 2 * Real.sqrt (A * B) := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  have hcast : ∀ j : ℕ,
      min ((p ^ j : ℝ) * A) (B / (p ^ j : ℝ)) = min (r ^ j * A) (B / r ^ j) := fun _ ↦ rfl
  calc
    ∑ j ∈ Finset.range (a + 1), min ((p ^ j : ℝ) * A) (B / (p ^ j : ℝ))
        = ∑ j ∈ S, min (r ^ j * A) (B / r ^ j) := Finset.sum_congr rfl fun j _ ↦ hcast j
    _ = (∑ j ∈ S₁, min (r ^ j * A) (B / r ^ j)) +
        (∑ j ∈ S₂, min (r ^ j * A) (B / r ^ j)) := hsplit
    _ ≤ 4 * Real.sqrt (A * B) := by linarith

private theorem reducedTau_factorization_bwrt {L : ℕ} (hL : 2 ≤ L) :
    ∃ p₀ a M : ℕ, p₀.Prime ∧ 1 ≤ a ∧ 1 ≤ M ∧ Nat.Coprime M p₀ ∧
      L = M * p₀ ^ a ∧ M.divisors.card = reducedTau L ∧
      ∀ d ∈ L.divisors, ∃ m ∈ M.divisors, ∃ j ∈ Finset.range (a + 1), d = m * p₀ ^ j := by
  have hL0 : L ≠ 0 := by omega
  have hne : L.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p₀, hp₀_mem, hp₀_sup⟩ :=
    Finset.exists_mem_eq_sup L.primeFactors hne (fun p ↦ L.factorization p)
  set a : ℕ := L.factorization p₀
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have ha1 : 1 ≤ a :=
    (hp₀_pr.dvd_iff_one_le_factorization hL0).mp (Nat.dvd_of_mem_primeFactors hp₀_mem)
  set M : ℕ := ∏ p ∈ L.primeFactors.erase p₀, p ^ L.factorization p
  have hM_pos : 0 < M :=
    Finset.prod_pos fun p hp ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _
  have hL_eq : L = M * p₀ ^ a := by
    have hprod : L = ∏ p ∈ L.primeFactors, p ^ L.factorization p := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hL0).symm
    rw [hprod, ← Finset.mul_prod_erase L.primeFactors (fun p ↦ p ^ L.factorization p) hp₀_mem,
      mul_comm]
  have hcop_M_p₀ : Nat.Coprime M p₀ := by
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    have hp_ne : p ≠ p₀ := Finset.ne_of_mem_erase hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    exact ((Nat.coprime_primes hp_pr hp₀_pr).mpr hp_ne).pow_left _
  have hM_pf : M.primeFactors = L.primeFactors.erase p₀ := by
    ext q
    rw [Nat.mem_primeFactors_of_ne_zero hM_pos.ne', Finset.mem_erase,
      Nat.mem_primeFactors_of_ne_zero hL0]
    constructor
    · rintro ⟨hq_pr, hq_dvd_M⟩
      have hq_ne : q ≠ p₀ := fun h ↦ hp₀_pr.not_dvd_one
        (by rw [← hcop_M_p₀.gcd_eq_one]; exact Nat.dvd_gcd (h ▸ hq_dvd_M) dvd_rfl)
      exact ⟨hq_ne, hq_pr, dvd_trans hq_dvd_M ⟨p₀ ^ a, hL_eq⟩⟩
    · rintro ⟨hq_ne, hq_pr, hq_dvd_L⟩
      rw [hL_eq] at hq_dvd_L
      have hcop_q : Nat.Coprime q (p₀ ^ a) :=
        ((Nat.coprime_primes hq_pr hp₀_pr).mpr hq_ne).pow_right a
      exact ⟨hq_pr, hcop_q.dvd_of_dvd_mul_right hq_dvd_L⟩
  have hM_fact : ∀ q ∈ L.primeFactors.erase p₀, M.factorization q = L.factorization q := by
    intro q hq
    have hq_ne : q ≠ p₀ := Finset.ne_of_mem_erase hq
    have h1 := congrArg (fun x ↦ x.factorization q) hL_eq
    rw [Nat.factorization_mul hM_pos.ne' (pow_ne_zero a hp₀_pr.ne_zero), add_apply,
      hp₀_pr.factorization_pow, Finsupp.single_apply] at h1
    split_ifs at h1 with h
    · exact absurd h hq_ne
    · omega
  have hL_card : L.divisors.card = (a + 1) * M.divisors.card := by
    rw [Nat.card_divisors hL0, Nat.card_divisors hM_pos.ne',
      ← Finset.mul_prod_erase L.primeFactors (fun p ↦ L.factorization p + 1) hp₀_mem, hM_pf]
    congr 1
    exact Finset.prod_congr rfl fun q hq ↦ by rw [hM_fact q hq]
  have hred_eq : M.divisors.card = reducedTau L := by
    unfold reducedTau
    split_ifs with h
    · omega
    · rw [hp₀_sup, hL_card, mul_comm, Nat.mul_div_cancel _ (Nat.succ_pos a)]
  have hdecomp : ∀ d ∈ L.divisors,
      ∃ m ∈ M.divisors, ∃ j ∈ Finset.range (a + 1), d = m * p₀ ^ j := by
    intro d hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : d ≠ 0 := fun h0 ↦ hL0 (zero_dvd_iff.mp (h0 ▸ hd_dvd))
    set j : ℕ := d.factorization p₀
    have hj_le : j ≤ a := (Nat.factorization_le_iff_dvd hd0 hL0).mpr hd_dvd p₀
    have hpj_dvd : p₀ ^ j ∣ d := Nat.ordProj_dvd d p₀
    set m : ℕ := d / p₀ ^ j
    have hd_eq : d = m * p₀ ^ j := (Nat.div_mul_cancel hpj_dvd).symm
    have hm0 : m ≠ 0 := fun h0 ↦ hd0 (by rw [hd_eq, h0, zero_mul])
    have hp₀_ndvd_m : ¬ p₀ ∣ m := by
      intro hdvd
      have h1 : p₀ ^ (j + 1) ∣ d := by
        rw [hd_eq, pow_succ]
        rcases hdvd with ⟨w, hw⟩
        exact ⟨w, by rw [hw]; ring⟩
      have h2 := (hp₀_pr.pow_dvd_iff_le_factorization hd0).mp h1
      omega
    have hcop_m : Nat.Coprime m (p₀ ^ a) :=
      (hp₀_pr.coprime_iff_not_dvd.mpr hp₀_ndvd_m).symm.pow_right a
    have hm_dvd_M : m ∣ M :=
      hcop_m.dvd_of_dvd_mul_right (hL_eq ▸ dvd_trans ⟨p₀ ^ j, hd_eq⟩ hd_dvd)
    exact ⟨m, Nat.mem_divisors.mpr ⟨hm_dvd_M, hM_pos.ne'⟩, j, Finset.mem_range.mpr (by omega), hd_eq⟩
  exact ⟨p₀, a, M, hp₀_pr, ha1, hM_pos, hcop_M_p₀, hL_eq, hred_eq, hdecomp⟩

/-! ### Block 5 — Joint Cyclotomic-Order Reduced-`τ` Radical Splitting -/

private theorem prod_primes_dvd_of_dvd_bwrt {S : Finset ℕ} {m : ℕ}
    (hpr : ∀ r ∈ S, r.Prime) (hdvd : ∀ r ∈ S, r ∣ m) :
    ∏ r ∈ S, r ∣ m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, one_dvd]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hS_pr : ∀ r ∈ S, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime a (∏ r ∈ S, r) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact (Nat.coprime_primes ha_pr (hS_pr r hr)).mpr (fun heq ↦ ha (heq ▸ hr))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a S))
      (ih hS_pr fun r hr ↦ hdvd r (Finset.mem_insert_of_mem hr))

private theorem prod_biUnion_le_prod_bwrt {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) (hf : ∀ a ∈ s, ∀ b ∈ t a, 1 ≤ f b) :
    ∏ b ∈ s.biUnion t, f b ≤ ∏ a ∈ s, ∏ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert ha]
    have hunion : ∏ b ∈ t a ∪ s.biUnion t, f b ≤ (∏ b ∈ t a, f b) * ∏ b ∈ s.biUnion t, f b := by
      have h := Finset.prod_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 1 ≤ ∏ b ∈ t a ∩ s.biUnion t, f b :=
        Finset.one_le_prod fun b hb ↦ hf a (Finset.mem_insert_self a s) b (Finset.mem_inter.mp hb).1
      calc
        ∏ b ∈ t a ∪ s.biUnion t, f b
            = (∏ b ∈ t a ∪ s.biUnion t, f b) * 1 := (mul_one _).symm
        _ ≤ (∏ b ∈ t a ∪ s.biUnion t, f b) * ∏ b ∈ t a ∩ s.biUnion t, f b :=
              Nat.mul_le_mul_left _ hinter
        _ = (∏ b ∈ t a, f b) * ∏ b ∈ s.biUnion t, f b := h
    exact hunion.trans (Nat.mul_le_mul_left _
      (ih fun x hx b hb ↦ hf x (Finset.mem_insert_of_mem hx) b hb))

private theorem sum_biUnion_le_of_nonneg_bwrt {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ b ∈ t a ∪ s.biUnion t, f b ≤
        (∑ b ∈ t a, f b) + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
      linarith
    linarith

private theorem prime_dvd_finset_prod_exists_bwrt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem radical_prod_le_bwrt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

/-- **Joint cyclotomic-order reduced-`τ` radical splitting wall**:
for any `k ≥ 1`, injective `q : Fin k → ℕ` (`∀ i, (q i).Prime ∧ 3 ≤ q i ∧ q i ≤ Y`), `2 ≤ L`,
and `Y`-smooth `σ 1 (q i ^ (L - 1))`, factoring out the largest prime power dividing `L` and
summing geometrically over its powers gives
`log rad(∏ i, σ 1 (q i ^ (L - 1))) ≤ log L + 4 * reducedTau L * √((∑ i, log (q i)) * Y * log Y)`. -/
theorem log_radical_prod_sigma_same_L_le_reduced_tau_split {k L Y : ℕ}
    (hk : 1 ≤ k) {q : Fin k → ℕ} (_hq_inj : Function.Injective q)
    (hq : ∀ i, (q i).Prime ∧ 3 ≤ q i ∧ q i ≤ Y) (hL : 2 ≤ L)
    (hSmooth : ∀ i, ∀ r ∈ (σ 1 ((q i) ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        4 * (reducedTau L : ℝ) *
          Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) := by
  classical
  let i0 : Fin k := ⟨0, by omega⟩
  have hY3 : 3 ≤ Y := le_trans (hq i0).2.1 (hq i0).2.2
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_bwrt
      (Real.log_le_log (by norm_num) (by exact_mod_cast hY3)))
  set A₀ : ℝ := ∑ i : Fin k, Real.log (q i : ℝ)
  set B₀ : ℝ := (Y : ℝ) * Real.log (Y : ℝ)
  have hA₀_pos : 0 < A₀ := by
    have hterm_pos : 0 < Real.log (q i0 : ℝ) :=
      lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_bwrt
        (Real.log_le_log (by norm_num) (by exact_mod_cast (hq i0).2.1)))
    have hsingle : Real.log (q i0 : ℝ) ≤ A₀ :=
      Finset.single_le_sum (f := fun i : Fin k ↦ Real.log (q i : ℝ))
        (fun i _ ↦ Real.log_nonneg (by exact_mod_cast (hq i).1.one_le)) (Finset.mem_univ i0)
    linarith
  have hB₀_pos : 0 < B₀ := mul_pos hY_pos hlogY_pos
  set M_prod : ℕ := ∏ i : Fin k, σ 1 ((q i) ^ (L - 1))
  set S := M_prod.primeFactors
  set S_bad := S.filter (fun r ↦ r ∣ L)
  set S_good := S.filter (fun r ↦ ¬ r ∣ L)
  have hrad_split : radical M_prod = (∏ r ∈ S_bad, r) * (∏ r ∈ S_good, r) := by
    unfold radical
    exact (Finset.prod_filter_mul_prod_filter_not S (fun r ↦ r ∣ L) id).symm
  have hbad_pos : 0 < ∏ r ∈ S_bad, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hgood_pos : 0 < ∏ r ∈ S_good, r :=
    Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
  have hbad_le_L : ∏ r ∈ S_bad, r ≤ L := by
    have hsub : S_bad ⊆ L.primeFactors := by
      intro r hr
      obtain ⟨hr_mem, hr_dvd⟩ := Finset.mem_filter.mp hr
      exact (Nat.mem_primeFactors_of_ne_zero (by omega)).mpr
        ⟨Nat.prime_of_mem_primeFactors hr_mem, hr_dvd⟩
    have hle_rad : ∏ r ∈ S_bad, r ≤ radical L :=
      Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact hle_rad.trans (Nat.le_of_dvd (by omega) (radical_dvd_self (by omega)).1)
  have hlog_bad : Real.log ((∏ r ∈ S_bad, r : ℕ) : ℝ) ≤ Real.log (L : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hbad_pos) (by exact_mod_cast hbad_le_L)
  let T : ℕ → Finset ℕ := fun d ↦
    S_good.filter (fun r ↦ ∃ i : Fin k, r ∣ σ 1 ((q i) ^ (L - 1)) ∧ orderOf (q i : ZMod r) = d)
  have hcover : S_good ⊆ L.divisors.biUnion T := by
    intro r hr
    obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_M : r ∣ M_prod := Nat.dvd_of_mem_primeFactors hr_mem
    obtain ⟨i, _, hr_dvd_i⟩ := prime_dvd_finset_prod_exists_bwrt Finset.univ _ hr_pr hr_dvd_M
    have hres := prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL hr_pr hr_dvd_i hndvd
    refine Finset.mem_biUnion.mpr ⟨orderOf (q i : ZMod r),
      Nat.mem_divisors.mpr ⟨hres.2.2.2.1, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hr, ⟨i, hr_dvd_i, rfl⟩⟩
  have hgood_le_prod : ∏ r ∈ S_good, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r := by
    have h1 : ∏ r ∈ S_good, r ≤ ∏ r ∈ L.divisors.biUnion T, r :=
      Finset.prod_le_prod_of_subset_of_one_le hcover fun r hr _ ↦ by
        obtain ⟨_, _, hrT⟩ := Finset.mem_biUnion.mp hr
        exact (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_filter.mp hrT).1).1).one_le
    have h2 : ∏ r ∈ L.divisors.biUnion T, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r :=
      prod_biUnion_le_prod_bwrt L.divisors T id fun d _ r hr ↦
        (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).one_le
    exact h1.trans h2
  have hbucket_pos : ∀ d : ℕ, 0 < ∏ r ∈ T d, r := fun d ↦
    Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).pos
  -- Dual upper bound on each order-`d` bucket: `log P_d ≤ min (d * A₀) (B₀ / d)`
  have hbucket_min : ∀ d ∈ L.divisors,
      Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) ≤ min ((d : ℝ) * A₀) (B₀ / (d : ℝ)) := by
    intro d _
    by_cases hd2 : d < 2
    · have hT_empty : T d = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r hr ⟨i, hr_dvd_i, hord⟩
        obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr
        have hge2 := (prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL
          (Nat.prime_of_mem_primeFactors hr_mem) hr_dvd_i hndvd).2.2.1
        omega
      rw [hT_empty, Finset.prod_empty, Nat.cast_one, Real.log_one]
      exact le_min (mul_nonneg (Nat.cast_nonneg d) hA₀_pos.le)
        (div_nonneg hB₀_pos.le (Nat.cast_nonneg d))
    · push Not at hd2
      have hd_pos : 0 < d := by omega
      set P_d : ℕ := ∏ r ∈ T d, r
      have hP_posR : (0 : ℝ) < (P_d : ℝ) := Nat.cast_pos.mpr (hbucket_pos d)
      have hP_dvd : P_d ∣ ∏ i : Fin k, ((q i) ^ d - 1) := by
        refine prod_primes_dvd_of_dvd_bwrt
          (fun r hr ↦ Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
          fun r hr ↦ ?_
        obtain ⟨hr_good, i, hr_dvd_i, hord⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr_good
        have hres := prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL
          (Nat.prime_of_mem_primeFactors hr_mem) hr_dvd_i hndvd
        have hr_dvd_qd : r ∣ (q i) ^ d - 1 := hord ▸ hres.2.2.2.2.2
        exact dvd_trans hr_dvd_qd
          (Finset.dvd_prod_of_mem (fun j : Fin k ↦ (q j) ^ d - 1) (Finset.mem_univ i))
      have hprod_sub_pos : 0 < ∏ i : Fin k, ((q i) ^ d - 1) := by
        refine Finset.prod_pos fun i _ ↦ ?_
        have hpow : 3 ≤ (q i) ^ d := le_trans (hq i).2.1 (Nat.le_self_pow (by omega) (q i))
        omega
      have hP_le_qpow : P_d ≤ ∏ i : Fin k, (q i) ^ d :=
        (Nat.le_of_dvd hprod_sub_pos hP_dvd).trans
          (Finset.prod_le_prod fun i _ ↦ Nat.sub_le ((q i) ^ d) 1)
      have hlog_bound1 : Real.log (P_d : ℝ) ≤ (d : ℝ) * A₀ := by
        calc
          Real.log (P_d : ℝ) ≤ Real.log ((∏ i : Fin k, (q i) ^ d : ℕ) : ℝ) :=
            Real.log_le_log hP_posR (by exact_mod_cast hP_le_qpow)
          _ = ∑ i : Fin k, Real.log (((q i) ^ d : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun i _ ↦
              Nat.cast_ne_zero.mpr (pow_ne_zero d (hq i).1.ne_zero)]
          _ = ∑ i : Fin k, (d : ℝ) * Real.log (q i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Nat.cast_pow, Real.log_pow]
          _ = (d : ℝ) * A₀ := (Finset.mul_sum ..).symm
      have hr_props : ∀ r ∈ T d, 3 ≤ r ∧ d ∣ r - 1 ∧ r ≤ Y := by
        intro r hr
        obtain ⟨hr_good, i, hr_dvd_i, hord⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr_good
        have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
        have hres := prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL hr_pr hr_dvd_i hndvd
        have hσ_ne0 : σ 1 ((q i) ^ (L - 1)) ≠ 0 := by
          rw [sigma_one_prime_pow (hq i).1]
          exact (Finset.sum_pos (fun j _ ↦ pow_pos (hq i).1.pos j)
            ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩).ne'
        have hr_mem_i : r ∈ (σ 1 ((q i) ^ (L - 1))).primeFactors :=
          (Nat.mem_primeFactors_of_ne_zero hσ_ne0).mpr ⟨hr_pr, hr_dvd_i⟩
        exact ⟨hres.2.1, hord ▸ hres.2.2.2.2.1, hSmooth i r hr_mem_i⟩
      have hcard_nat : (T d).card ≤ Y / d := by
        have hinj : (T d).card ≤ (Finset.Icc 1 (Y / d)).card := by
          refine Finset.card_le_card_of_injOn (fun r ↦ (r - 1) / d) ?_ ?_
          · intro r hr
            obtain ⟨hr3, hd_dvd, hr_le_Y⟩ := hr_props r hr
            have hdiv_pos : 1 ≤ (r - 1) / d :=
              Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
            have hdiv_le : (r - 1) / d ≤ Y / d := Nat.div_le_div_right (by omega)
            exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩)
          · intro r₁ hr₁ r₂ hr₂ heq
            obtain ⟨hr₁3, hd₁, _⟩ := hr_props r₁ hr₁
            obtain ⟨hr₂3, hd₂, _⟩ := hr_props r₂ hr₂
            have h1 : d * ((r₁ - 1) / d) = r₁ - 1 := Nat.mul_div_cancel' hd₁
            have h2 : d * ((r₂ - 1) / d) = r₂ - 1 := Nat.mul_div_cancel' hd₂
            dsimp only at heq
            have hsub_eq : r₁ - 1 = r₂ - 1 := by rw [← h1, ← h2, heq]
            omega
        simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hinj
      have hcard_real : ((T d).card : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
        calc
          ((T d).card : ℝ) ≤ ((Y / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
          _ ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
      have hP_le_Ypow : P_d ≤ Y ^ (T d).card := by
        calc
          P_d = ∏ r ∈ T d, r := rfl
          _ ≤ ∏ _r ∈ T d, Y := Finset.prod_le_prod fun r hr ↦ (hr_props r hr).2.2
          _ = Y ^ (T d).card := Finset.prod_const Y
      have hlog_bound2 : Real.log (P_d : ℝ) ≤ B₀ / (d : ℝ) := by
        calc
          Real.log (P_d : ℝ) ≤ Real.log ((Y ^ (T d).card : ℕ) : ℝ) :=
            Real.log_le_log hP_posR (by exact_mod_cast hP_le_Ypow)
          _ = ((T d).card : ℝ) * Real.log (Y : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
          _ ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_real hlogY_pos.le
          _ = B₀ / (d : ℝ) := by dsimp only [B₀]; ring
      exact le_min hlog_bound1 hlog_bound2
  -- Factor `L = M * p₀ ^ a` and apply `geom_sum_min_prime_pow_le_four_sqrt` to each `m ∈ M.divisors`
  obtain ⟨p₀, a, M, hp₀_pr, _, _, _, _, hM_card, hdecomp⟩ := reducedTau_factorization_bwrt hL
  let g : ℕ → ℝ := fun d ↦ min ((d : ℝ) * A₀) (B₀ / (d : ℝ))
  have hg_nn : ∀ d : ℕ, 0 ≤ g d := fun d ↦
    le_min (mul_nonneg (Nat.cast_nonneg d) hA₀_pos.le) (div_nonneg hB₀_pos.le (Nat.cast_nonneg d))
  have hsub_div : L.divisors ⊆
      M.divisors.biUnion (fun m ↦ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j)) := by
    intro d hd
    obtain ⟨m, hm, j, hj, hd_eq⟩ := hdecomp d hd
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨j, hj, hd_eq.symm⟩⟩
  have hsum_div : ∑ d ∈ L.divisors, g d ≤ 4 * (reducedTau L : ℝ) * Real.sqrt (A₀ * B₀) := by
    calc
      ∑ d ∈ L.divisors, g d
          ≤ ∑ d ∈ M.divisors.biUnion
              (fun m ↦ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j)), g d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun d _ _ ↦ hg_nn d
      _ ≤ ∑ m ∈ M.divisors, ∑ d ∈ (Finset.range (a + 1)).image (fun j ↦ m * p₀ ^ j), g d :=
            sum_biUnion_le_of_nonneg_bwrt M.divisors _ g hg_nn
      _ ≤ ∑ _m ∈ M.divisors, (4 * Real.sqrt (A₀ * B₀)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
            have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            have hinj : Set.InjOn (fun j : ℕ ↦ m * p₀ ^ j) (Finset.range (a + 1) : Set ℕ) := by
              intro j₁ _ j₂ _ heq
              exact Nat.pow_right_injective hp₀_pr.two_le (Nat.eq_of_mul_eq_mul_left hm_pos heq)
            rw [Finset.sum_image hinj]
            have hcongr : ∑ j ∈ Finset.range (a + 1), g (m * p₀ ^ j) =
                ∑ j ∈ Finset.range (a + 1),
                  min ((p₀ ^ j : ℝ) * ((m : ℝ) * A₀)) ((B₀ / (m : ℝ)) / (p₀ ^ j : ℝ)) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [g]
              rw [Nat.cast_mul, Nat.cast_pow, div_div, mul_comm (m : ℝ) ((p₀ : ℝ) ^ j), mul_assoc]
            rw [hcongr]
            have hgeom := geom_sum_min_prime_pow_le_four_sqrt hp₀_pr a
              (mul_pos hm_posR hA₀_pos) (div_pos hB₀_pos hm_posR)
            have hcancel : ((m : ℝ) * A₀) * (B₀ / (m : ℝ)) = A₀ * B₀ := by
              field_simp [hm_posR.ne']
            rwa [hcancel] at hgeom
      _ = (M.divisors.card : ℝ) * (4 * Real.sqrt (A₀ * B₀)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (reducedTau L : ℝ) * Real.sqrt (A₀ * B₀) := by rw [hM_card]; ring
  have hlog_good : Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ) ≤
      4 * (reducedTau L : ℝ) * Real.sqrt (A₀ * B₀) := by
    calc
      Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ)
          ≤ Real.log ((∏ d ∈ L.divisors, ∏ r ∈ T d, r : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hgood_pos) (by exact_mod_cast hgood_le_prod)
      _ = ∑ d ∈ L.divisors, Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun d _ ↦ Nat.cast_ne_zero.mpr (hbucket_pos d).ne']
      _ ≤ ∑ d ∈ L.divisors, g d := Finset.sum_le_sum hbucket_min
      _ ≤ 4 * (reducedTau L : ℝ) * Real.sqrt (A₀ * B₀) := hsum_div
  rw [hrad_split, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hbad_pos.ne')
    (Nat.cast_ne_zero.mpr hgood_pos.ne')]
  have hAB : A₀ * B₀ = (∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ) := by
    dsimp only [A₀, B₀]; ring
  rw [← hAB]
  linarith

private theorem log_radical_sigma_prime_pow_le_reduced_tau_split_bwrt {q L Y : ℕ}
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

/-! ### Block 6 — Exact `3/2` Wall under `EffectiveABC` ALONE (ZERO `JRB`, ZERO `log` loss!) -/

/-- **Exact `3/2` wall under `EffectiveABC` alone (ZERO `JRB`, ZERO `log` loss, ZERO `+δ`!)**:
under `EffectiveABCConjectureStmt K`, for every `T₀ ≥ 1` there exists `C > 0` such that EVERY
odd perfect number `n` with `∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀`
(allowing completely UNBOUNDED `τ(v_q(n) + 1)`) satisfies
`Real.log (n : ℝ) ≤ C * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2)`. -/
theorem opn_reduced_tau_exact_three_halves_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) (T₀ : ℕ) (_hT₀ : 1 ≤ T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀) →
      Real.log (n : ℝ) ≤ C * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨hK_pos, hK_abc⟩ := hABC (1 / 2) (by norm_num)
  let K₀ : ℝ := K (1 / 2)
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_bwrt
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]; linarith
  let C : ℝ := 8 * (A₁ + 12 * (T₀ : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hodd hperf hRed ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrtY_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hterm : ∀ q ∈ n.primeFactors,
      (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (A₁ + 12 * (T₀ : ℝ)) * Real.sqrt Y * Real.log Y := by
    intro q hq
    obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    set e : ℕ := n.factorization q
    set L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hqR3)
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
    have hlogq_le_Y : Real.log (q : ℝ) ≤ Real.log Y :=
      Real.log_le_log hq_pos (by dsimp only [Y]; exact_mod_cast hq_le_Y)
    obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_bwrt (e := e) hq_pr
    have habc_lt := hK_abc 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hadd hcop
    have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      unfold radical
      exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
    have hrad_leR : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
        (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have : L - 1 = e := by omega
      rw [this]
      exact_mod_cast hrad_le
    have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
        K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hrad_rpow : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
          ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)
      exact habc_lt.le.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
    have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
        Real.log K₀ + 3 * Real.log (q : ℝ) +
          (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
      rw [Nat.cast_pow, Real.log_pow,
        Real.log_mul hK_pos.ne'
          (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
        Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
        Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
        Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
      have : L - 1 = e := by omega
      rwa [this]
    have hsplit := log_radical_sigma_prime_pow_le_reduced_tau_split_bwrt hq_pr hq3 hL2 hq_le_Y hSmooth'
    have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
      have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h
      linarith
    have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
      (le_max_right 0 (Real.log K₀)).trans
        (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
    have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
        ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
      hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
    have hsqrt_le : Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤ Real.sqrt Y * Real.log Y := by
      have hinner : Real.log (q : ℝ) * Y * Real.log Y ≤ Y * (Real.log Y) ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hlogq_le_Y (mul_nonneg hY_pos.le hlogY_pos.le)
        linarith
      calc
        Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y)
            ≤ Real.sqrt (Y * (Real.log Y) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = Real.sqrt Y * Real.sqrt ((Real.log Y) ^ 2) := Real.sqrt_mul hY_pos.le _
        _ = Real.sqrt Y * Real.log Y := by rw [Real.sqrt_sq hlogY_pos.le]
    have hred_le : (reducedTau L : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hRed q hq
    have h6_term : 6 * (reducedTau L : ℝ) * Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤
        6 * (T₀ : ℝ) * (Real.sqrt Y * Real.log Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hred_le (by norm_num)) hsqrt_le
        (Real.sqrt_nonneg _) (by positivity)
    have hLlogq : (L : ℝ) * Real.log (q : ℝ) ≤
        A₁ * Real.log (q : ℝ) + 12 * (T₀ : ℝ) * Real.sqrt Y * Real.log Y := by
      dsimp only [A₁, Y] at h6_term hsplit ⊢
      linarith
    have hA_term : A₁ * Real.log (q : ℝ) ≤ A₁ * Real.sqrt Y * Real.log Y := by
      have h1 : Real.log (q : ℝ) ≤ Real.sqrt Y * Real.log Y :=
        hlogq_le_Y.trans (le_mul_of_one_le_left hlogY_pos.le hsqrtY_ge1)
      have h2 := mul_le_mul_of_nonneg_left h1 hA₁_pos.le
      linarith
    have he_le_L : (e : ℝ) * Real.log (q : ℝ) ≤ (L : ℝ) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ e) hlogq_pos.le
    linarith
  have hcard_le : (n.primeFactors.card : ℝ) ≤ 8 * Y / Real.log Y := by
    have hsub : n.primeFactors ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
    calc
      (n.primeFactors.card : ℝ) ≤ (((Finset.Icc 1 Y_nat).filter Nat.Prime).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      _ ≤ 8 * Y / Real.log Y := primeCounting_le_eight_mul_div_log_bwrt (by omega)
  have hY32 : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow,
      show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
      ← Real.rpow_add hY_pos]
    congr 1; norm_num
  rw [opn_log_eq_sum_factorization hperf]
  calc
    ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
        ≤ ∑ _q ∈ n.primeFactors, ((A₁ + 12 * (T₀ : ℝ)) * Real.sqrt Y * Real.log Y) :=
          Finset.sum_le_sum hterm
    _ = (n.primeFactors.card : ℝ) * ((A₁ + 12 * (T₀ : ℝ)) * Real.sqrt Y * Real.log Y) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (8 * Y / Real.log Y) * ((A₁ + 12 * (T₀ : ℝ)) * Real.sqrt Y * Real.log Y) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = C * (Y * Real.sqrt Y) := by
          dsimp only [C]
          field_simp [hlogY_pos.ne']
    _ = C * Y ^ ((3 : ℝ) / 2) := by rw [hY32]

/-! ### Block 7 — Killing Critical `θ = 2/3` for ALL `c > 0` with UNBOUNDED `τ(v_q + 1)` -/

private theorem log_le_inv_mul_rpow_bwrt {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem opn_frequent_exponent_cap_reduced_tau_of_jointRadical_bwrt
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
    have : 0 ≤ max 0 (Real.log C) := le_max_left _ _
    dsimp only [C₀]; linarith
  refine ⟨M, C₀, hC₀_pos, fun n hodd hperf L hL hcard ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hYR3)
  set S := n.primeFactors.filter
    (fun q : ℕ ↦ α * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L)
  let φ : ℕ → ℚ := fun q ↦ (1 : ℚ) / ((q ^ L : ℕ) : ℚ)
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only [φ] at heq
    rw [one_div, one_div, inv_inj] at heq
    have hpow_eq : q₁ ^ L = q₂ ^ L := by exact_mod_cast heq
    exact Nat.pow_left_injective (by omega : L ≠ 0) hpow_eq
  let A : Finset ℚ := S.image φ
  have hA_card : P.totalDegree + k ≤ A.card := by
    rw [Finset.card_image_of_injOn hφ_inj]
    exact hcard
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
    refine ⟨hpr, h3, hleY, hlog_i, heq, ?_⟩
    rwa [← heq]
  let a_fn : Fin k → ℕ := fun _ ↦ 1
  let b_fn : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (L - 1))
  let c_fn : Fin k → ℕ := fun i ↦ (q i) ^ L
  have habc_i : ∀ i : Fin k, 0 < b_fn i ∧ 1 + b_fn i = c_fn i := by
    intro i
    have h := component_abc_rad_le_bwrt (e := L - 1) (hq_all i).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
    exact ⟨h.1, h.2.1⟩
  have haeval_ne0 : MvPolynomial.aeval (fun i ↦ (a_fn i : ℚ) / (c_fn i : ℚ)) P ≠ 0 := by
    have hfun : (fun i : Fin k ↦ (a_fn i : ℚ) / (c_fn i : ℚ)) = x := by
      ext i
      simpa only [a_fn, c_fn, Nat.cast_one, φ] using hq_φ i
    rwa [hfun]
  have hjr := hbound a_fn b_fn c_fn
    (fun _ ↦ Nat.one_pos) (fun i ↦ (habc_i i).1) (fun i ↦ (habc_i i).2)
    (fun i ↦ Nat.coprime_one_left (b_fn i)) haeval_ne0
  have hprod_split :
      ∏ i : Fin k, a_fn i * b_fn i * c_fn i =
        (∏ i : Fin k, ((q i - 1) * (q i) ^ L)) * ∏ i : Fin k, σ 1 ((q i) ^ (L - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [a_fn, b_fn, c_fn]; ring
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
              radical_prod_le_bwrt Finset.univ _ fun i _ ↦ hfac1_ne0 i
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
              rw [hr3] at hr1
              rw [sq]
              exact hr1.trans (Nat.mul_le_mul_right _ hr2)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  set Slog : ℝ := ∑ i : Fin k, Real.log (q i : ℝ)
  have hSlog_ge_kα : (k : ℝ) * α * Real.log Y ≤ Slog := by
    calc
      (k : ℝ) * α * Real.log Y
          = ∑ _i : Fin k, (α * Real.log Y) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ i : Fin k, Real.log (q i : ℝ) := Finset.sum_le_sum fun i _ ↦ (hq_all i).2.2.2.1
  have hSlog_ge_one : 1 ≤ Slog := by
    calc
      (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      _ = ∑ _i : Fin k, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ∑ i : Fin k, Real.log (q i : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hq3 : (3 : ℝ) ≤ (q i : ℝ) := by exact_mod_cast (hq_all i).2.1
            exact (lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hq3)).le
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
      have h := (show ((radical (∏ i : Fin k, a_fn i * b_fn i * c_fn i) : ℕ) : ℝ) ≤
          (((∏ i : Fin k, (q i) ^ 2) * radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℕ) : ℝ) by
        exact_mod_cast hrad_joint_le)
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
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h
    linarith
  have hsqrt_le : Real.sqrt (Slog * Y * Real.log Y) ≤ Real.sqrt (Y / ((k : ℝ) * α)) * Slog := by
    have hmul : Slog * Y * Real.log Y ≤ (Y / ((k : ℝ) * α)) * Slog ^ 2 := by
      have hkα_pos : 0 < (k : ℝ) * α := by positivity
      have h1 : Y * Real.log Y ≤ (Y / ((k : ℝ) * α)) * Slog := by
        have h2 := mul_le_mul_of_nonneg_left hSlog_ge_kα (div_nonneg hY_pos.le hkα_pos.le)
        calc
          Y * Real.log Y = (Y / ((k : ℝ) * α)) * ((k : ℝ) * α * Real.log Y) := by
            field_simp [hkα_pos.ne']
          _ ≤ (Y / ((k : ℝ) * α)) * Slog := h2
      have h3 := mul_le_mul_of_nonneg_left h1 hSlog_pos.le
      nlinarith
    calc
      Real.sqrt (Slog * Y * Real.log Y)
          ≤ Real.sqrt ((Y / ((k : ℝ) * α)) * Slog ^ 2) := Real.sqrt_le_sqrt hmul
      _ = Real.sqrt (Y / ((k : ℝ) * α)) * Real.sqrt (Slog ^ 2) :=
            Real.sqrt_mul (by positivity) _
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
    dsimp only [Y, Slog] at hsplit hred_term hlog_jr ⊢
    linarith
  have hdiv_Slog := le_of_mul_le_mul_right hmul_Slog hSlog_pos
  dsimp only [C₀, Y] at hdiv_Slog ⊢
  linarith

private theorem opn_baseline_exp_bound_reduced_tau_of_jointRadical_bwrt
    (hJR : JointRadicalBoundStmt) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) ≤
          A₁ + 12 * (reducedTau (n.factorization q + 1) : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
              Real.log (nthLargestPrimeFactor n 1 : ℝ)) := by
  obtain ⟨K₀, hK₀_pos, habc1⟩ := abc_one_of_jointRadicalBound hJR
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_bwrt
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]; linarith
  refine ⟨A₁, hA₁_pos, fun n hodd hperf q hq ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
  set e : ℕ := n.factorization q
  set L : ℕ := e + 1
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hqR3)
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hYR3))
  obtain ⟨hb_pos, hadd, _, hrad_le⟩ := component_abc_rad_le_bwrt (e := e) hq_pr
  have habc := habc1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) hb_pos hadd
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have : L - 1 = e := by omega
    rw [this]
    simpa only [one_mul] using (show (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ (e + 1)) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ) by exact_mod_cast hrad_le)
  have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
      K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) :=
    habc.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)) hK₀_pos.le)
  have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
      Real.log K₀ + 3 * Real.log (q : ℝ) +
        (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
    rw [Nat.cast_pow, Real.log_pow,
      Real.log_mul hK₀_pos.ne'
        (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
      Real.log_rpow (mul_pos (pow_pos hq_pos 2) hrad_σ_pos),
      Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne',
      Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    have : L - 1 = e := by omega
    rwa [this]
  have hsplit := log_radical_sigma_prime_pow_le_reduced_tau_split_bwrt hq_pr hq3 hL2 hq_le_Y hSmooth'
  have hlogL_le : (3 / 2) * Real.log (L : ℝ) ≤ (1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3 := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL_pos (by norm_num : (0 : ℝ) < 3))
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h
    linarith
  have hK_term : Real.log K₀ ≤ max 0 (Real.log K₀) * Real.log (q : ℝ) :=
    (le_max_right 0 (Real.log K₀)).trans
      (le_mul_of_one_le_right (le_max_left 0 _) hlogq_gt1.le)
  have hlogL_term : (3 / 2) * Real.log (L : ℝ) ≤
      ((1 / 2) * (L : ℝ) + (3 / 2) * Real.log 3) * Real.log (q : ℝ) :=
    hlogL_le.trans (le_mul_of_one_le_right (by positivity) hlogq_gt1.le)
  have hsqrt_q_le : Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤
      Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ) := by
    have hcomm : Real.log (q : ℝ) * Y * Real.log Y = (Y * Real.log Y) * Real.log (q : ℝ) := by ring
    rw [hcomm, Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
    have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
      (Real.sqrt_le_left hlogq_pos.le).mpr
        (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hmul : (L : ℝ) * Real.log (q : ℝ) ≤
      (A₁ + 12 * (reducedTau L : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
    have h6 : 6 * (reducedTau L : ℝ) * Real.sqrt (Real.log (q : ℝ) * Y * Real.log Y) ≤
        6 * (reducedTau L : ℝ) * (Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_q_le (by positivity)
    dsimp only [A₁, Y] at h6 hsplit ⊢
    linarith
  exact le_of_mul_le_mul_right hmul hlogq_pos

/-- **Little-`o(Y^{3/2})` logarithmic bound for bounded-`reducedTau` OPNs (UNBOUNDED `τ(v_q + 1)`)**:
under `JointRadicalBoundStmt` alone (ZERO GRH, ZERO `Poly = 0`!), for every `T₀ ≥ 1` and `ε > 0`,
there exists `Y₀ : ℕ` such that every OPN `n` with `Y₀ ≤ P₁(n)` and
`∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀` satisfies
`Real.log (n : ℝ) ≤ ε * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2)`. -/
theorem opn_reduced_tau_log_little_o_three_halves_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (_hT₀ : 1 ≤ T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n →
      Y₀ ≤ nthLargestPrimeFactor n 1 →
      (∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀) →
      Real.log (n : ℝ) ≤ ε * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_reduced_tau_of_jointRadical_bwrt hJR
  let k : ℕ := Nat.ceil ((512 * (T₀ : ℝ) / ε) ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨M, C₀, hC₀_pos, hfreq⟩ :=
    opn_frequent_exponent_cap_reduced_tau_of_jointRadical_bwrt hJR hk1 (α := (1 : ℝ) / 4)
      (by norm_num)
  let B₀ : ℝ := A₁ + 12 * (T₀ : ℝ)
  have hB₀_pos : 0 < B₀ := by positivity
  let Y₁ : ℕ := Nat.ceil ((256 * B₀ / ε) ^ 2) + 1
  let Y₂ : ℕ := Nat.ceil ((256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4) + 1
  let Y₃ : ℕ := Nat.ceil ((32 * C₀ / ε) ^ 2) + 1
  let Y₀ : ℕ := max 3 (max Y₁ (max Y₂ Y₃))
  refine ⟨Y₀, fun n hodd hperf hY₀ hRed ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, _, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_bwrt (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  have hlogY_le_8 : Real.log Y ≤ 8 * Y ^ ((1 : ℝ) / 8) := by
    have h := log_le_inv_mul_rpow_bwrt hY_pos (by norm_num : (0 : ℝ) < 1 / 8)
    simpa only [one_div, inv_inv] using h
  have hlogY_sq_le : (Real.log Y) ^ 2 ≤ 64 * Y ^ ((1 : ℝ) / 4) := by
    have hsq : (Real.log Y) ^ 2 ≤ (8 * Y ^ ((1 : ℝ) / 8)) ^ 2 :=
      pow_le_pow_left₀ hlogY_pos.le hlogY_le_8 2
    have hrhs : (8 * Y ^ ((1 : ℝ) / 8)) ^ 2 = 64 * Y ^ ((1 : ℝ) / 4) := by
      rw [mul_pow, ← Real.rpow_natCast (Y ^ ((1 : ℝ) / 8)) 2, ← Real.rpow_mul hY_pos.le]
      norm_num
    linarith
  let L_max : ℝ := B₀ * Real.sqrt (Y * Real.log Y)
  have hLmax_pos : 0 < L_max := mul_pos hB₀_pos (Real.sqrt_pos.mpr (mul_pos hY_pos hlogY_pos))
  have hbase_L : ∀ q ∈ n.primeFactors, ((n.factorization q + 1 : ℕ) : ℝ) ≤ L_max := by
    intro q hq
    have h2 := hbase n hodd hperf q hq
    have hred_q : (reducedTau (n.factorization q + 1) : ℝ) ≤ (T₀ : ℝ) := by
      exact_mod_cast hRed q hq
    have hA_mul : A₁ ≤ A₁ * Real.sqrt (Y * Real.log Y) :=
      le_mul_of_one_le_right hA₁_pos.le hsqrt_YlogY_ge1
    have hT_mul : 12 * (reducedTau (n.factorization q + 1) : ℝ) * Real.sqrt (Y * Real.log Y) ≤
        12 * (T₀ : ℝ) * Real.sqrt (Y * Real.log Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hred_q (by norm_num)) (Real.sqrt_nonneg _)
    dsimp only [L_max, B₀, Y] at hA_mul hT_mul ⊢
    linarith
  set S_small := n.primeFactors.filter (fun q : ℕ ↦ Real.log (q : ℝ) < (1 / 4) * Real.log Y)
  set S_big := n.primeFactors.filter (fun q : ℕ ↦ (1 / 4) * Real.log Y ≤ Real.log (q : ℝ))
  set S_rare := S_big.filter (fun q ↦
    (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M)
  set S_freq := S_big.filter (fun q ↦
    M ≤ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card)
  -- Piece 1: Small primes (`≤ (ε / 4) * Y ^ (3 / 2)`)
  have hsmall_bound :
      ∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_le : (S_small.card : ℝ) ≤ Y ^ ((1 : ℝ) / 4) := by
      have hsub : S_small ⊆ Finset.Icc 1 (Nat.floor (Y ^ ((1 : ℝ) / 4))) := by
        intro q hq
        obtain ⟨hqm, hlt⟩ := Finset.mem_filter.mp hq
        have hq_pr := (hq_props q hqm).1
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
        have hlt_rpow : (q : ℝ) < Y ^ ((1 : ℝ) / 4) := by
          have hlog_eq : (1 / 4) * Real.log Y = Real.log (Y ^ ((1 : ℝ) / 4)) := by
            rw [Real.log_rpow hY_pos]
          rw [hlog_eq] at hlt
          have hexp := Real.exp_lt_exp.mpr hlt
          rwa [Real.exp_log hq_pos, Real.exp_log (Real.rpow_pos_of_pos hY_pos _)] at hexp
        exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, Nat.le_floor hlt_rpow.le⟩
      have hnat : S_small.card ≤ Nat.floor (Y ^ ((1 : ℝ) / 4)) := by
        calc
          S_small.card ≤ (Finset.Icc 1 (Nat.floor (Y ^ ((1 : ℝ) / 4)))).card :=
            Finset.card_le_card hsub
          _ = Nat.floor (Y ^ ((1 : ℝ) / 4)) := by rw [Nat.card_Icc]; omega
      exact le_trans (by exact_mod_cast hnat) (Nat.floor_le (Real.rpow_nonneg hY_pos.le _))
    have hsqrt_le : Real.sqrt (Y * Real.log Y) * Real.log Y ≤
        Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2 := by
      rw [Real.sqrt_mul hY_pos.le, Real.sqrt_eq_rpow]
      have hsr : Real.sqrt (Real.log Y) ≤ Real.log Y :=
        (Real.sqrt_le_left hlogY_pos.le).mpr
          (by rw [sq]; exact le_mul_of_one_le_right hlogY_pos.le hlogY_gt1.le)
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsr (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))) hlogY_pos.le
      nlinarith
    have hY_ge_Y1 : (256 * B₀ / ε) ^ 2 ≤ Y := by
      have h1 : Y₁ ≤ Y_nat := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY₀
      have h2 : (Y₁ : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast h1
      have h3 : (256 * B₀ / ε) ^ 2 ≤ (Nat.ceil ((256 * B₀ / ε) ^ 2) : ℝ) := Nat.le_ceil _
      dsimp only [Y₁] at h2
      push_cast at h2
      linarith
    have hsqrtY_ge : 256 * B₀ / ε ≤ Y ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hY_pos.le).mpr hY_ge_Y1
    calc
      ∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_small, (L_max * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp hq).1
            have hq_pr := (hq_props q hqm).1
            have h1 : (n.factorization q : ℝ) ≤ L_max :=
              le_trans (by exact_mod_cast Nat.le_succ _) (hbase_L q hqm)
            have h2 : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLmax_pos.le
      _ = (S_small.card : ℝ) * (L_max * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2)) := by
            have h1 : L_max * Real.log Y ≤ B₀ * (Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2) := by
              dsimp only [L_max]; nlinarith
            exact mul_le_mul hcard_le h1 (by positivity) (Real.rpow_nonneg hY_pos.le _)
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (64 * Y ^ ((1 : ℝ) / 4)))) := by
            have h1 := mul_le_mul_of_nonneg_left hlogY_sq_le
              (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))
            have h2 := mul_le_mul_of_nonneg_left h1 hB₀_pos.le
            exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hY_pos.le _)
      _ = 64 * B₀ * (Y ^ ((1 : ℝ) / 4) * Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 4)) := by ring
      _ = 64 * B₀ * Y := by
            rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos,
              show (1 : ℝ) / 4 + 1 / 2 + 1 / 4 = 1 by norm_num, Real.rpow_one]
      _ ≤ (ε / 4) * (Y ^ ((1 : ℝ) / 2) * Y) := by
            have h1 : 64 * B₀ ≤ (ε / 4) * Y ^ ((1 : ℝ) / 2) := by
              have h2 := mul_le_mul_of_nonneg_left hsqrtY_ge (by positivity : (0 : ℝ) ≤ ε / 4)
              have h3 : (ε / 4) * (256 * B₀ / ε) = 64 * B₀ := by field_simp [hε.ne']; ring
              linarith
            have h2 := mul_le_mul_of_nonneg_right h1 hY_pos.le
            linarith
      _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
            congr 1
            rw [show Y ^ ((1 : ℝ) / 2) * Y = Y ^ ((1 : ℝ) / 2) * Y ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hY_pos]
            congr 1; norm_num
  -- Piece 2: Large primes with rare exponents (`≤ (ε / 4) * Y ^ (3 / 2)`)
  have hrare_bound :
      ∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_rare : (S_rare.card : ℝ) ≤ (M : ℝ) * L_max := by
      have hmaps : ∀ q ∈ S_rare, n.factorization q + 1 ∈ Finset.Icc 1 (Nat.floor L_max) := by
        intro q hq
        have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.le_floor (hbase_L q hqm)⟩
      have hfiber : S_rare.card =
          ∑ L ∈ Finset.Icc 1 (Nat.floor L_max),
            (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      have hfib_le : ∀ L ∈ Finset.Icc 1 (Nat.floor L_max),
          (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).card ≤ M := by
        intro L _
        by_cases hne : (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).Nonempty
        · obtain ⟨q₀, hq₀⟩ := hne
          obtain ⟨hq₀_rare, hq₀_L⟩ := Finset.mem_filter.mp hq₀
          have hlt : (S_big.filter (fun r ↦ n.factorization r + 1 = L)).card < M := by
            rw [← hq₀_L]
            exact (Finset.mem_filter.mp hq₀_rare).2
          have hsub : S_rare.filter (fun q ↦ n.factorization q + 1 = L) ⊆
              S_big.filter (fun r ↦ n.factorization r + 1 = L) :=
            fun q hq ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩
          exact le_trans (Finset.card_le_card hsub) hlt.le
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le M
      have hnat : S_rare.card ≤ Nat.floor L_max * M := by
        rw [hfiber]
        calc
          ∑ L ∈ Finset.Icc 1 (Nat.floor L_max),
              (S_rare.filter (fun q ↦ n.factorization q + 1 = L)).card
              ≤ ∑ _L ∈ Finset.Icc 1 (Nat.floor L_max), M := Finset.sum_le_sum hfib_le
          _ = (Finset.Icc 1 (Nat.floor L_max)).card * M := by rw [Finset.sum_const, smul_eq_mul]
          _ = Nat.floor L_max * M := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc
        (S_rare.card : ℝ) ≤ (Nat.floor L_max : ℝ) * (M : ℝ) := by exact_mod_cast hnat
        _ ≤ L_max * (M : ℝ) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le hLmax_pos.le) (Nat.cast_nonneg M)
        _ = (M : ℝ) * L_max := mul_comm _ _
    have hY_ge_Y2 : (256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4 ≤ Y := by
      have h1 : Y₂ ≤ Y_nat :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hY₀
      have h2 : (Y₂ : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast h1
      have h3 : (256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4 ≤
          (Nat.ceil ((256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4) : ℝ) := Nat.le_ceil _
      dsimp only [Y₂] at h2
      push_cast at h2
      linarith
    have hY14_ge : 256 * (M : ℝ) * B₀ ^ 2 / ε ≤ Y ^ ((1 : ℝ) / 4) := by
      have h1 := Real.rpow_le_rpow (by positivity) hY_ge_Y2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity),
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hLmax_sq : L_max ^ 2 = B₀ ^ 2 * (Y * Real.log Y) := by
      dsimp only [L_max]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hY_pos.le hlogY_pos.le)]
    calc
      ∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_rare, (L_max * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            have hq_pr := (hq_props q hqm).1
            have h1 : (n.factorization q : ℝ) ≤ L_max :=
              le_trans (by exact_mod_cast Nat.le_succ _) (hbase_L q hqm)
            have h2 : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLmax_pos.le
      _ = (S_rare.card : ℝ) * (L_max * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((M : ℝ) * L_max) * (L_max * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_rare (by positivity)
      _ = (M : ℝ) * L_max ^ 2 * Real.log Y := by ring
      _ = (M : ℝ) * B₀ ^ 2 * Y * (Real.log Y) ^ 2 := by rw [hLmax_sq]; ring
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
      _ = (ε / 4) * (Y ^ ((1 : ℝ) / 4) * Y * Y ^ ((1 : ℝ) / 4)) := by ring
      _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
            congr 1
            rw [show Y ^ ((1 : ℝ) / 4) * Y * Y ^ ((1 : ℝ) / 4) =
                Y ^ ((1 : ℝ) / 4) * Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 4) by rw [Real.rpow_one],
              ← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
            congr 1; norm_num
  -- Piece 3: Large primes with frequent exponents (`≤ (ε / 2) * Y ^ (3 / 2)`)
  have hfreq_bound :
      ∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ) ≤
        (ε / 2) * Y ^ ((3 : ℝ) / 2) := by
    have hcard_freq : (S_freq.card : ℝ) ≤ 8 * Y / Real.log Y := by
      have hsub : S_freq ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
        intro q hq
        have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hqm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
      calc
        (S_freq.card : ℝ) ≤ (((Finset.Icc 1 Y_nat).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ 8 * Y / Real.log Y := primeCounting_le_eight_mul_div_log_bwrt (by omega)
    have hterm_freq : ∀ q ∈ S_freq,
        (n.factorization q : ℝ) ≤ C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
      intro q hq
      obtain ⟨hq_big, hM_card⟩ := Finset.mem_filter.mp hq
      have hqm := (Finset.mem_filter.mp hq_big).1
      set L := n.factorization q + 1
      have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.1; omega
      have hfilt_eq : S_big.filter (fun r : ℕ ↦ n.factorization r + 1 = L) =
          n.primeFactors.filter (fun r : ℕ ↦
            (1 / 4) * Real.log Y ≤ Real.log (r : ℝ) ∧ n.factorization r + 1 = L) := by
        ext r
        simp only [S_big, Finset.mem_filter, and_assoc]
      rw [hfilt_eq] at hM_card
      have hcap := hfreq n hodd hperf L hL2 hM_card
      have hred_q : (reducedTau L : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hRed q hqm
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
      dsimp only [Y] at hcap h2 ⊢
      linarith
    have hk_ge : (512 * (T₀ : ℝ) / ε) ^ 2 ≤ (k : ℝ) := by
      have h1 : (512 * (T₀ : ℝ) / ε) ^ 2 ≤ (Nat.ceil ((512 * (T₀ : ℝ) / ε) ^ 2) : ℝ) :=
        Nat.le_ceil _
      dsimp only [k]
      push_cast
      linarith
    have hsqrtk_ge : 512 * (T₀ : ℝ) / ε ≤ Real.sqrt (k : ℝ) :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg k)).mpr hk_ge
    have h128_le : 128 * (T₀ : ℝ) / Real.sqrt (k : ℝ) ≤ ε / 4 := by
      have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [div_le_iff₀ hsqrtk_pos]
      have h1 := mul_le_mul_of_nonneg_left hsqrtk_ge (by positivity : (0 : ℝ) ≤ ε / 4)
      have h2 : (ε / 4) * (512 * (T₀ : ℝ) / ε) = 128 * (T₀ : ℝ) := by field_simp [hε.ne']; ring
      linarith
    have hY_ge_Y3 : (32 * C₀ / ε) ^ 2 ≤ Y := by
      have h1 : Y₃ ≤ Y_nat :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hY₀
      have h2 : (Y₃ : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast h1
      have h3 : (32 * C₀ / ε) ^ 2 ≤ (Nat.ceil ((32 * C₀ / ε) ^ 2) : ℝ) := Nat.le_ceil _
      dsimp only [Y₃] at h2
      push_cast at h2
      linarith
    have hsqrtY_ge3 : 32 * C₀ / ε ≤ Real.sqrt Y :=
      (Real.le_sqrt (by positivity) hY_pos.le).mpr hY_ge_Y3
    have h8C₀_le : 8 * C₀ * Y ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) := by
      have h1 : 8 * C₀ ≤ (ε / 4) * Real.sqrt Y := by
        have h2 := mul_le_mul_of_nonneg_left hsqrtY_ge3 (by positivity : (0 : ℝ) ≤ ε / 4)
        have h3 : (ε / 4) * (32 * C₀ / ε) = 8 * C₀ := by field_simp [hε.ne']; ring
        linarith
      have hY32 : Real.sqrt Y * Y = Y ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow,
          show Y ^ ((1 : ℝ) / 2) * Y = Y ^ ((1 : ℝ) / 2) * Y ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hY_pos]
        congr 1; norm_num
      calc
        8 * C₀ * Y ≤ ((ε / 4) * Real.sqrt Y) * Y := mul_le_mul_of_nonneg_right h1 hY_pos.le
        _ = (ε / 4) * (Real.sqrt Y * Y) := mul_assoc _ _ _
        _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by rw [hY32]
    have hYsqrtY : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow,
        show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by rw [Real.rpow_one],
        ← Real.rpow_add hY_pos]
      congr 1; norm_num
    calc
      ∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_freq,
              ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            have hq_pr := (hq_props q hqm).1
            have h2 : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.1)
            exact mul_le_mul (hterm_freq q hq) h2
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (S_freq.card : ℝ) *
            ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * Y / Real.log Y) *
            ((C₀ + (16 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_freq (by positivity)
      _ = 8 * C₀ * Y + (128 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * (Y * Real.sqrt Y) := by
            field_simp [hlogY_pos.ne']; ring
      _ = 8 * C₀ * Y + (128 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Y ^ ((3 : ℝ) / 2) := by
            rw [hYsqrtY]
      _ ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) + (ε / 4) * Y ^ ((3 : ℝ) / 2) :=
            add_le_add h8C₀_le (mul_le_mul_of_nonneg_right h128_le (Real.rpow_nonneg hY_pos.le _))
      _ = (ε / 2) * Y ^ ((3 : ℝ) / 2) := by ring
  have hsum_all :
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ) =
        (∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun q : ℕ ↦ Real.log (q : ℝ) < (1 / 4) * Real.log Y)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hbig_eq :
        n.primeFactors.filter (fun q : ℕ ↦ ¬ Real.log (q : ℝ) < (1 / 4) * Real.log Y) = S_big := by
      ext q; simp only [S_big, Finset.mem_filter, not_lt]
    have h2 := (Finset.sum_filter_add_sum_filter_not S_big
      (fun q ↦ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hfreq_eq : S_big.filter
        (fun q ↦ ¬ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M) =
        S_freq := by
      ext q; simp only [S_freq, Finset.mem_filter, not_lt]
    rw [h1, hbig_eq, h2, hfreq_eq, add_assoc]
  rw [opn_log_eq_sum_factorization hperf, hsum_all]
  linarith

/-- **Killing critical `θ = 2/3` for ALL `c > 0` with UNBOUNDED `τ(v_q + 1)`**:
under `JointRadicalBoundStmt` alone (ZERO GRH, ZERO `Poly = 0`!), for every `T₀ ≥ 1` and `c > 0`,
only finitely many odd perfect numbers satisfy `∀ q ∈ n.primeFactors, reducedTau (v_q(n) + 1) ≤ T₀`
and `P₁(n) ≤ c * (log n) ^ (2 / 3)`. -/
theorem finite_reduced_tau_critical_two_thirds_opn_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (hT₀ : 1 ≤ T₀) {c : ℝ} (hc : 0 < c) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∀ q ∈ n.primeFactors, reducedTau (n.factorization q + 1) ≤ T₀) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)}.Finite := by
  let ε : ℝ := 1 / (2 * c ^ ((3 : ℝ) / 2))
  have hε : 0 < ε := by positivity
  obtain ⟨Y₀, hY₀_bound⟩ := opn_reduced_tau_log_little_o_three_halves_of_jointRadical hJR T₀ hT₀ hε
  refine (dickson_odd_perfect_omega_le_finite Y₀).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hRed, hP1_le⟩
  obtain ⟨hn3, _, _, hq_props⟩ := opn_smooth_props_bwrt hodd hperf
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_bwrt
      (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
  have hY_lt : Y_nat < Y₀ := by
    by_contra hge
    push Not at hge
    have hlog_le := hY₀_bound n hodd hperf hge hRed
    have hY32_le : Y ^ ((3 : ℝ) / 2) ≤ c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ) := by
      have h := Real.rpow_le_rpow (Nat.cast_nonneg _) hP1_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [Real.mul_rpow hc.le (Real.rpow_nonneg hlogn_pos.le _),
        ← Real.rpow_mul hlogn_pos.le, show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num,
        Real.rpow_one] at h
      exact h
    have hhalf : Real.log (n : ℝ) ≤ (1 / 2) * Real.log (n : ℝ) := by
      calc
        Real.log (n : ℝ) ≤ ε * Y ^ ((3 : ℝ) / 2) := hlog_le
        _ ≤ ε * (c ^ ((3 : ℝ) / 2) * Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hY32_le hε.le
        _ = (1 / 2) * Real.log (n : ℝ) := by
              dsimp only [ε]
              have hc32 : c ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
              field_simp [hc32]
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

/-- **Prime-power & `2 * p ^ a` critical `θ = 2/3` finiteness (completely UNBOUNDED `a` and `τ`)**:
under `JointRadicalBoundStmt` alone, for every `c > 0`, only finitely many odd perfect numbers
satisfy `∀ q ∈ n.primeFactors, ∃ p a, p.Prime ∧ (v_q(n) + 1 = p ^ a ∨ v_q(n) + 1 = 2 * p ^ a)`
and `P₁(n) ≤ c * (log n) ^ (2 / 3)`. -/
theorem finite_prime_pow_exp_critical_two_thirds_opn_of_jointRadical
    (hJR : JointRadicalBoundStmt) {c : ℝ} (hc : 0 < c) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∀ q ∈ n.primeFactors, ∃ p a : ℕ, p.Prime ∧
        (n.factorization q + 1 = p ^ a ∨ n.factorization q + 1 = 2 * p ^ a)) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)}.Finite := by
  refine (finite_reduced_tau_critical_two_thirds_opn_of_jointRadical hJR 2 (by decide) hc).subset ?_
  rintro n ⟨hodd, hperf, hpow, hP1_le⟩
  refine ⟨hodd, hperf, fun q hq ↦ ?_, hP1_le⟩
  obtain ⟨p, a, hp, hcase⟩ := hpow q hq
  rcases hcase with h1 | h2
  · rw [h1, reducedTau_prime_pow hp a]
    decide
  · rw [h2]
    exact reducedTau_two_mul_prime_pow hp a

/-! ### Block 8 — Anti-Spoof Certification on Descartes' Spoof & Concrete Checks -/

/-- **Anti-spoof & concrete verification (100% pure `ℕ` / `ℝ`)**:
Descartes' spoof `descartesSpoofNat = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61` fails
`Y`-smoothness at `q = 19` (`127 ∣ σ 1 (19 ^ 2)`, `61 < 127`), together with explicit checks
`reducedTau (3 ^ 10) = 1`, `reducedTau (2 * 5 ^ 7) ≤ 2`, and `(272 / 100 : ℝ) ^ 3 < 21`. -/
theorem descartesSpoof_baker_wigert_reduced_tau_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    19 ∈ descartesSpoofNat.primeFactors ∧
    descartesSpoofNat.factorization 19 = 2 ∧
    Nat.Prime 127 ∧
    127 ∣ σ 1 (19 ^ 2) ∧
    61 < 127 ∧
    reducedTau (3 ^ 10) = 1 ∧
    reducedTau (2 * 5 ^ 7) ≤ 2 ∧
    ((272 / 100 : ℝ) ^ 3 < 21) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := descartesSpoof_joint_radical_critical_anti_spoof
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    reducedTau_prime_pow (by norm_num) 10,
    reducedTau_two_mul_prime_pow (by norm_num) 7,
    by norm_num⟩

end Strategy.Proofs
