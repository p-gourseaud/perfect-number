module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.DrisGlobalValuationInvariant
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicInDegreeBarrier
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.Voie5BakerSharpBridge

/-!
# Cyclotomic-Order × `abc` / Pasten Smoothness Wall (Pure Mathlib `v4.37.0`)

Pure-Mathlib formalization (zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance`) of the cyclotomic-order radical splitting wall for `Y`-smooth divisor sums
`σ 1 (q ^ (L - 1))` and its couplings with `EffectiveABCConjectureStmt` and
`PastenDec2026ABCStmt`:

1. **Divisor-function sub-polynomial bound** (`tau_le_const_mul_rpow`):
   for every `δ > 0`, `∃ C > 0, ∀ L ≥ 1, τ(L) ≤ C * L ^ δ`.
2. **Multiplicative-order bucketing** (`prime_mem_order_bucket_of_dvd_sigma`,
   `bucket_prod_le_min_bounds`, `log_radical_sigma_prime_pow_le_order_split`):
   for `Y`-smooth `σ 1 (q ^ (L - 1))`,
   `log rad(σ(q^(L-1))) ≤ log L + τ(L) * √(Y * log Y * log q)`.
3. **`abc` two-thirds wall** (`opn_exponent_and_largest_prime_two_thirds_of_abc`,
   `finite_m_smooth_opn_lt_two_thirds_of_abc`):
   under `EffectiveABC`, every OPN satisfies `v_q(n) + 1 ≤ C * P₁(n)^(1/2 + δ)`,
   `log n ≤ C * P₁(n)^(3/2 + δ)`, and `{n OPN | P₁(n) ≤ C₀ * (log n)^θ}` is finite for all
   `θ < 2 / 3`.
4. **Pasten Dec 2026 bounded-`τ` wall** (`opn_bounded_tau_largest_prime_loglog_sq_of_pasten`):
   for OPNs with `τ(v_q(n) + 1) ≤ T₀`, `log log n ≤ c₀ * √P₁(n) * log P₁(n)`.
5. **Anti-spoof filter** (`descartesSpoof_cyclotomic_order_anti_spoof`):
   explicit separation of Descartes' spoof `198585576189 = 22021 * 3003^2`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_coasw`) -/

private theorem finset_prod_rpow_coasw {ι : Type*} (s : Finset ι) (f : ι → ℝ) (y : ℝ)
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

private theorem finset_prod_le_one_coasw {ι : Type*} (s : Finset ι) (f : ι → ℝ)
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

private theorem prod_primes_dvd_of_dvd_coasw {S : Finset ℕ} {m : ℕ}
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

private theorem one_lt_log_three_coasw : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

/-! ### Block 1 — Sub-Polynomial Divisor Bound `τ(L) ≤ C(δ) * L ^ δ` -/

/-- Elementary sub-polynomial upper bound on the divisor-counting function:
for every `δ > 0`, there exists `C > 0` such that `L.divisors.card ≤ C * L ^ δ`
for all `L ≥ 1`. -/
theorem tau_le_const_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → (L.divisors.card : ℝ) ≤ C * (L : ℝ) ^ δ := by
  let M : ℕ := Nat.ceil ((2 : ℝ) ^ (1 / δ))
  let c : ℝ := min 1 (δ * Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_min zero_lt_one (mul_pos hδ hlog2_pos)
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hc_le_dlog : c ≤ δ * Real.log 2 := min_le_right _ _
  have h1c_ge1 : (1 : ℝ) ≤ 1 / c := (one_le_div hc_pos).mpr hc_le1
  refine ⟨(1 / c) ^ M, pow_pos (one_div_pos.mpr hc_pos) M, fun L hL ↦ ?_⟩
  have hL0 : L ≠ 0 := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have htau : (L.divisors.card : ℝ) =
      ∏ p ∈ L.primeFactors, ((L.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hL0]
    push_cast
    rfl
  have hL_rpow : (L : ℝ) ^ δ =
      ∏ p ∈ L.primeFactors, (p : ℝ) ^ (δ * (L.factorization p : ℝ)) := by
    have hnat : (L : ℝ) = ∏ p ∈ L.primeFactors, ((p : ℝ) ^ L.factorization p) := by
      have h1 : L = ∏ p ∈ L.primeFactors, p ^ L.factorization p := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          (Nat.prod_factorization_pow_eq_self hL0).symm
      conv_lhs => rw [h1]
      push_cast
      rfl
    rw [hnat, finset_prod_rpow_coasw _ _ _ fun p hp ↦
      pow_nonneg (Nat.cast_nonneg p) _]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul hp_nn, mul_comm]
  have hL_rpow_pos : 0 < (L : ℝ) ^ δ := Real.rpow_pos_of_pos hL_pos δ
  rw [← div_le_iff₀ hL_rpow_pos, htau, hL_rpow, ← Finset.prod_div_distrib]
  let f : ℕ → ℝ := fun p ↦
    ((L.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ (δ * (L.factorization p : ℝ))
  have hf_nn : ∀ p ∈ L.primeFactors, 0 ≤ f p := fun p hp ↦
    div_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hsplit := (Finset.prod_filter_mul_prod_filter_not L.primeFactors (fun p ↦ p ≤ M) f).symm
  change ∏ p ∈ L.primeFactors, f p ≤ (1 / c) ^ M
  rw [hsplit]
  have hbig : ∏ p ∈ L.primeFactors.filter (fun p ↦ ¬ p ≤ M), f p ≤ 1 := by
    refine finset_prod_le_one_coasw _ _ (fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1) ?_
    intro p hp
    obtain ⟨hp_mem, hp_gt⟩ := Finset.mem_filter.mp hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
    have hden_pos : 0 < (p : ℝ) ^ (δ * (L.factorization p : ℝ)) :=
      Real.rpow_pos_of_pos hp_pos _
    rw [div_le_one hden_pos]
    have h2_le_p : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (M : ℝ) := Nat.le_ceil _
      have h2 : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show M ≤ p by omega)
      linarith
    have he_nn : 0 ≤ δ * (L.factorization p : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
    have hpow_le : ((2 : ℝ) ^ (1 / δ)) ^ (δ * (L.factorization p : ℝ)) ≤
        (p : ℝ) ^ (δ * (L.factorization p : ℝ)) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) h2_le_p he_nn
    have hpow_eq : ((2 : ℝ) ^ (1 / δ)) ^ (δ * (L.factorization p : ℝ)) =
        ((2 ^ L.factorization p : ℕ) : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (1 / δ) * (δ * (L.factorization p : ℝ)) = (L.factorization p : ℝ) by
          field_simp [hδ.ne'],
        Real.rpow_natCast]
      norm_cast
    have hnat_le : L.factorization p + 1 ≤ 2 ^ L.factorization p := Nat.lt_two_pow_self
    calc
      ((L.factorization p + 1 : ℕ) : ℝ) ≤ ((2 ^ L.factorization p : ℕ) : ℝ) := by
        exact_mod_cast hnat_le
      _ = ((2 : ℝ) ^ (1 / δ)) ^ (δ * (L.factorization p : ℝ)) := hpow_eq.symm
      _ ≤ (p : ℝ) ^ (δ * (L.factorization p : ℝ)) := hpow_le
  have hsmall : ∏ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), f p ≤ (1 / c) ^ M := by
    have hterm : ∀ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), f p ≤ 1 / c := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pr.pos
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have he_nn : 0 ≤ δ * (L.factorization p : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
      have hden_pos : 0 < (p : ℝ) ^ (δ * (L.factorization p : ℝ)) :=
        Real.rpow_pos_of_pos hp_pos _
      have hexp_le : 1 + δ * (L.factorization p : ℝ) * Real.log 2 ≤
          (p : ℝ) ^ (δ * (L.factorization p : ℝ)) := by
        have h1 : (2 : ℝ) ^ (δ * (L.factorization p : ℝ)) ≤
            (p : ℝ) ^ (δ * (L.factorization p : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) hp2 he_nn
        have h2 : (2 : ℝ) ^ (δ * (L.factorization p : ℝ)) =
            Real.exp (Real.log 2 * (δ * (L.factorization p : ℝ))) :=
          Real.rpow_def_of_pos (by norm_num) _
        have h3 := Real.add_one_le_exp (Real.log 2 * (δ * (L.factorization p : ℝ)))
        linarith
      have hc_mul : c * ((L.factorization p + 1 : ℕ) : ℝ) ≤
          (p : ℝ) ^ (δ * (L.factorization p : ℝ)) := by
        have hcast : ((L.factorization p + 1 : ℕ) : ℝ) = (L.factorization p : ℝ) + 1 := by
          push_cast; ring
        rw [hcast]
        have hmul_le : c * (L.factorization p : ℝ) ≤ (δ * Real.log 2) * (L.factorization p : ℝ) :=
          mul_le_mul_of_nonneg_right hc_le_dlog (Nat.cast_nonneg _)
        linarith
      rw [div_le_div_iff₀ hden_pos hc_pos]
      linarith
    have hprod_le : ∏ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), f p ≤
        (1 / c) ^ (L.primeFactors.filter (fun p ↦ p ≤ M)).card := by
      calc
        ∏ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), f p
            ≤ ∏ _p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), (1 / c) :=
              Finset.prod_le_prod₀ (fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1) hterm
        _ = (1 / c) ^ (L.primeFactors.filter (fun p ↦ p ≤ M)).card := Finset.prod_const _
    have hcard_le : (L.primeFactors.filter (fun p ↦ p ≤ M)).card ≤ M := by
      have hsub : L.primeFactors.filter (fun p ↦ p ≤ M) ⊆ Finset.Icc 1 M := by
        intro p hp
        obtain ⟨hp_mem, hp_le⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).one_le, hp_le⟩
      calc
        (L.primeFactors.filter (fun p ↦ p ≤ M)).card ≤ (Finset.Icc 1 M).card :=
          Finset.card_le_card hsub
        _ = M := by rw [Nat.card_Icc]; omega
    exact hprod_le.trans (pow_le_pow_right₀ h1c_ge1 hcard_le)
  have hsmall_nn : 0 ≤ ∏ p ∈ L.primeFactors.filter (fun p ↦ p ≤ M), f p :=
    Finset.prod_nonneg fun p hp ↦ hf_nn p (Finset.mem_filter.mp hp).1
  nlinarith

/-! ### Block 2 — Multiplicative-Order Bucketing & Radical Splitting -/

/-- If prime `r` divides `σ 1 (q ^ (L - 1))` (`q` prime, `2 ≤ L`) and `¬ r ∣ L`, then `r ≠ q`,
`3 ≤ r`, and the multiplicative order `d = orderOf (q : ZMod r)` satisfies `2 ≤ d`, `d ∣ L`,
`d ∣ r - 1`, and `r ∣ q ^ d - 1`. -/
theorem prime_mem_order_bucket_of_dvd_sigma {q L r : ℕ}
    (hq : q.Prime) (hL : 2 ≤ L) (hr : r.Prime)
    (hdvd : r ∣ σ 1 (q ^ (L - 1))) (hndvd : ¬ r ∣ L) :
    let d := orderOf (q : ZMod r)
    r ≠ q ∧ 3 ≤ r ∧ 2 ≤ d ∧ d ∣ L ∧ d ∣ r - 1 ∧ r ∣ q ^ d - 1 := by
  intro d
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (L - 1)) = q ^ L := by
    have h := one_add_pred_mul_sigma_one_prime_pow hq (L - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ L)] at h
  have hr_ne_q : r ≠ q := by
    intro heq
    subst heq
    have h1 : r ∣ (r - 1) * σ 1 (r ^ (L - 1)) := dvd_mul_of_dvd_right hdvd (r - 1)
    have h2 : r ∣ r ^ L := dvd_pow_self r (by omega)
    have h3 : r ∣ 1 := (Nat.dvd_add_left h1).mp (hgeom.symm ▸ h2)
    exact hr.not_dvd_one h3
  have hq_ndvd_r : ¬ r ∣ q := by
    intro hdiv
    exact hr_ne_q ((Nat.prime_dvd_prime_iff_eq hr hq).mp hdiv)
  have : Fact r.Prime := ⟨hr⟩
  have hq_ne0 : (q : ZMod r) ≠ 0 := by
    intro h0
    exact hq_ndvd_r ((ZMod.natCast_eq_zero_iff q r).mp h0)
  obtain ⟨hpowL, hne1⟩ :=
    zmod_pow_eq_one_and_ne_one_of_dvd_sigma_prime_pow hq (by omega) hndvd hdvd
  let u : (ZMod r)ˣ := Units.mk0 (q : ZMod r) hq_ne0
  have hd_eq_u : d = orderOf u := by
    change orderOf (q : ZMod r) = orderOf u
    have hu_val : (u : ZMod r) = (q : ZMod r) := rfl
    rw [← hu_val, orderOf_units]
  have hd_dvd_L : d ∣ L := orderOf_dvd_of_pow_eq_one hpowL
  have hd_dvd_r1 : d ∣ r - 1 := by
    rw [hd_eq_u]
    exact ZMod.orderOf_units_dvd_card_sub_one u
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_L (by omega)
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have h1 : (q : ZMod r) ^ d = 1 := pow_orderOf_eq_one (q : ZMod r)
    rw [hd1, pow_one] at h1
    exact hne1 h1
  have hd_ge2 : 2 ≤ d := by omega
  have hr_ge3 : 3 ≤ r := by
    have hr2 : 2 ≤ r := hr.two_le
    have hle : d ≤ r - 1 := Nat.le_of_dvd (by omega) hd_dvd_r1
    omega
  have hr_dvd_qd : r ∣ q ^ d - 1 := by
    have hpowd : (q : ZMod r) ^ d = 1 := pow_orderOf_eq_one (q : ZMod r)
    have h1_le : 1 ≤ q ^ d := Nat.one_le_pow d q hq.pos
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one, hpowd,
      sub_self]
  exact ⟨hr_ne_q, hr_ge3, hd_ge2, hd_dvd_L, hd_dvd_r1, hr_dvd_qd⟩

/-- Dual upper bounds and geometric-mean bound on the order-`d` prime bucket of a `Y`-smooth
cyclotomic divisor sum `σ 1 (q ^ (L - 1))`:
`P_d ∣ q ^ d - 1`, `log P_d ≤ d * log q`, `|S_d| ≤ Y / d`, `log P_d ≤ (Y / d) * log Y`,
and `log P_d ≤ √(Y * log Y * log q)`. -/
theorem bucket_prod_le_min_bounds {q L Y d : ℕ}
    (hq : q.Prime) (hL : 2 ≤ L) (hY : q ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    let S_d := (σ 1 (q ^ (L - 1))).primeFactors.filter
      (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = d)
    let P_d := ∏ r ∈ S_d, r
    P_d ∣ q ^ d - 1 ∧
    Real.log (P_d : ℝ) ≤ (d : ℝ) * Real.log (q : ℝ) ∧
    (S_d.card : ℝ) ≤ (Y : ℝ) / (d : ℝ) ∧
    Real.log (P_d : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) ∧
    Real.log (P_d : ℝ) ≤ Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
  intro S_d P_d
  have hq2 : 2 ≤ q := hq.two_le
  have hY2 : 2 ≤ Y := le_trans hq2 hY
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.one_le)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  by_cases hd2 : d < 2
  · have hS_empty : S_d = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r hr hcond
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd : r ∣ σ 1 (q ^ (L - 1)) := Nat.dvd_of_mem_primeFactors hr
      have hge2 := (prime_mem_order_bucket_of_dvd_sigma hq hL hr_pr hr_dvd hcond.1).2.2.1
      omega
    have hP1 : P_d = 1 := by simp only [P_d, hS_empty, Finset.prod_empty]
    have hcard0 : S_d.card = 0 := by simp only [hS_empty, Finset.card_empty]
    rw [hP1, hcard0]
    simp only [Nat.cast_one, Real.log_one, Nat.cast_zero]
    refine ⟨one_dvd _, mul_nonneg (Nat.cast_nonneg d) hlogq_nn,
      div_nonneg (Nat.cast_nonneg Y) (Nat.cast_nonneg d),
      mul_nonneg (div_nonneg (Nat.cast_nonneg Y) (Nat.cast_nonneg d)) hlogY_nn,
      Real.sqrt_nonneg _⟩
  · push Not at hd2
    have hd_pos : 0 < d := by omega
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hP_pos : 0 < P_d := Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos
    have hP_posR : (0 : ℝ) < (P_d : ℝ) := Nat.cast_pos.mpr hP_pos
    have hlogP_nn : 0 ≤ Real.log (P_d : ℝ) := Real.log_nonneg (by exact_mod_cast hP_pos)
    have hP_dvd : P_d ∣ q ^ d - 1 := by
      refine prod_primes_dvd_of_dvd_coasw
        (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) fun r hr ↦ ?_
      obtain ⟨hr_mem, hndvd, hord⟩ := Finset.mem_filter.mp hr
      have hres := prime_mem_order_bucket_of_dvd_sigma hq hL
        (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
      have hdvd_qd : r ∣ q ^ (orderOf (q : ZMod r)) - 1 := hres.2.2.2.2.2
      rwa [hord] at hdvd_qd
    have hqd_sub_pos : 0 < q ^ d - 1 := by
      have : 2 ≤ q ^ d := le_trans hq2 (Nat.le_self_pow (by omega) q)
      omega
    have hP_le_qd : P_d ≤ q ^ d := (Nat.le_of_dvd hqd_sub_pos hP_dvd).trans (Nat.sub_le _ 1)
    have hlog_bound1 : Real.log (P_d : ℝ) ≤ (d : ℝ) * Real.log (q : ℝ) := by
      calc
        Real.log (P_d : ℝ) ≤ Real.log ((q ^ d : ℕ) : ℝ) :=
          Real.log_le_log hP_posR (by exact_mod_cast hP_le_qd)
        _ = (d : ℝ) * Real.log (q : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
    have hcard_nat : S_d.card ≤ Y / d := by
      have hinj : S_d.card ≤ (Finset.Icc 1 (Y / d)).card := by
        refine Finset.card_le_card_of_injOn (fun r ↦ (r - 1) / d) ?_ ?_
        · intro r hr
          obtain ⟨hr_mem, hndvd, hord⟩ := Finset.mem_filter.mp hr
          have hres := prime_mem_order_bucket_of_dvd_sigma hq hL
            (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
          have hr3 : 3 ≤ r := hres.2.1
          have hd_dvd_r1 : d ∣ r - 1 := hord ▸ hres.2.2.2.2.1
          have hr_le_Y : r ≤ Y := hSmooth r hr_mem
          have hdiv_pos : 1 ≤ (r - 1) / d :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_r1) hd_pos
          have hdiv_le : (r - 1) / d ≤ Y / d := Nat.div_le_div_right (by omega)
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hdiv_pos, hdiv_le⟩)
        · intro r₁ hr₁ r₂ hr₂ heq
          obtain ⟨hr₁_mem, hndvd₁, hord₁⟩ := Finset.mem_filter.mp hr₁
          obtain ⟨hr₂_mem, hndvd₂, hord₂⟩ := Finset.mem_filter.mp hr₂
          have hres₁ := prime_mem_order_bucket_of_dvd_sigma hq hL
            (Nat.prime_of_mem_primeFactors hr₁_mem) (Nat.dvd_of_mem_primeFactors hr₁_mem) hndvd₁
          have hres₂ := prime_mem_order_bucket_of_dvd_sigma hq hL
            (Nat.prime_of_mem_primeFactors hr₂_mem) (Nat.dvd_of_mem_primeFactors hr₂_mem) hndvd₂
          have h1 : d * ((r₁ - 1) / d) = r₁ - 1 :=
            Nat.mul_div_cancel' (hord₁ ▸ hres₁.2.2.2.2.1)
          have h2 : d * ((r₂ - 1) / d) = r₂ - 1 :=
            Nat.mul_div_cancel' (hord₂ ▸ hres₂.2.2.2.2.1)
          have hr₁_ge3 : 3 ≤ r₁ := hres₁.2.1
          have hr₂_ge3 : 3 ≤ r₂ := hres₂.2.1
          dsimp only at heq
          have hsub_eq : r₁ - 1 = r₂ - 1 := by rw [← h1, ← h2, heq]
          omega
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hinj
    have hcard_real : (S_d.card : ℝ) ≤ (Y : ℝ) / (d : ℝ) := by
      calc
        (S_d.card : ℝ) ≤ ((Y / d : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ (Y : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hP_le_Ypow : P_d ≤ Y ^ S_d.card := by
      calc
        P_d = ∏ r ∈ S_d, r := rfl
        _ ≤ ∏ _r ∈ S_d, Y := Finset.prod_le_prod fun r hr ↦ hSmooth r (Finset.mem_filter.mp hr).1
        _ = Y ^ S_d.card := Finset.prod_const Y
    have hlog_bound2 : Real.log (P_d : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) := by
      calc
        Real.log (P_d : ℝ) ≤ Real.log ((Y ^ S_d.card : ℕ) : ℝ) :=
          Real.log_le_log hP_posR (by exact_mod_cast hP_le_Ypow)
        _ = (S_d.card : ℝ) * Real.log (Y : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
        _ ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_real hlogY_nn
    have hlog_sqrt : Real.log (P_d : ℝ) ≤
        Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
      have hsq : Real.log (P_d : ℝ) ^ 2 ≤ (Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ) := by
        calc
          Real.log (P_d : ℝ) ^ 2 = Real.log (P_d : ℝ) * Real.log (P_d : ℝ) := sq _
          _ ≤ ((d : ℝ) * Real.log (q : ℝ)) * (((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ)) :=
            mul_le_mul hlog_bound1 hlog_bound2 hlogP_nn (mul_nonneg (Nat.cast_nonneg d) hlogq_nn)
          _ = (Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ) := by
            field_simp [hd_posR.ne']
      rw [← Real.sqrt_sq hlogP_nn]
      exact Real.sqrt_le_sqrt hsq
    exact ⟨hP_dvd, hlog_bound1, hcard_real, hlog_bound2, hlog_sqrt⟩

/-- **Cyclotomic-order radical splitting wall**: for any prime `q ≥ 3`, `L ≥ 2`, and `Y ≥ q`,
if every prime factor of `σ 1 (q ^ (L - 1))` is at most `Y`, then
`log rad(σ 1 (q ^ (L - 1))) ≤ log L + τ(L) * √(Y * log Y * log q)`. -/
theorem log_radical_sigma_prime_pow_le_order_split {q L Y : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hL : 2 ≤ L) (hY : q ≤ Y)
    (hSmooth : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        (L.divisors.card : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
  have _ := hq3
  let S := (σ 1 (q ^ (L - 1))).primeFactors
  let S_bad := S.filter (fun r ↦ r ∣ L)
  let S_good := S.filter (fun r ↦ ¬ r ∣ L)
  have hrad_split : radical (σ 1 (q ^ (L - 1))) = (∏ r ∈ S_bad, r) * (∏ r ∈ S_good, r) := by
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
  have hfiber :
      ∏ d ∈ L.divisors, ∏ r ∈ S_good.filter (fun r ↦ orderOf (q : ZMod r) = d), r =
        ∏ r ∈ S_good, r := by
    refine Finset.prod_fiberwise_of_maps_to (fun r hr ↦ ?_) id
    obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr
    have hres := prime_mem_order_bucket_of_dvd_sigma hq hL
      (Nat.prime_of_mem_primeFactors hr_mem) (Nat.dvd_of_mem_primeFactors hr_mem) hndvd
    exact Nat.mem_divisors.mpr ⟨hres.2.2.2.1, by omega⟩
  have hlog_good : Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ) ≤
      (L.divisors.card : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
    rw [← hfiber, Nat.cast_prod, Real.log_prod]
    · calc
        ∑ d ∈ L.divisors, Real.log ((∏ r ∈ S_good.filter (fun r ↦ orderOf (q : ZMod r) = d), r : ℕ) : ℝ)
            ≤ ∑ _d ∈ L.divisors, Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
              refine Finset.sum_le_sum fun d _ ↦ ?_
              have hfilt : S_good.filter (fun r ↦ orderOf (q : ZMod r) = d) =
                  S.filter (fun r ↦ ¬ r ∣ L ∧ orderOf (q : ZMod r) = d) := by
                ext r
                simp only [S_good, Finset.mem_filter, and_assoc]
              rw [hfilt]
              exact (bucket_prod_le_min_bounds hq hL hY hSmooth).2.2.2.2
        _ = (L.divisors.card : ℝ) * Real.sqrt ((Y : ℝ) * Real.log (Y : ℝ) * Real.log (q : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    · intro d _
      exact Nat.cast_ne_zero.mpr (Finset.prod_pos fun r hr ↦
        (Nat.prime_of_mem_primeFactors
          (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).pos).ne'
  rw [hrad_split, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hbad_pos.ne')
    (Nat.cast_ne_zero.mpr hgood_pos.ne')]
  linarith

/-! ### Private Helpers for OPN Couplings (`_coasw`) -/

private theorem log_le_inv_mul_rpow_coasw {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem primeFactorsList_length_mul_coasw {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem primeFactorsList_length_prod_pow_coasw {S : Finset ℕ} (f : ℕ → ℕ)
    (hpr : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q ^ f q).primeFactorsList.length = ∑ q ∈ S, f q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Nat.primeFactorsList_one, List.length_nil]
  | insert a S ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q ^ f q) ≠ 0 :=
      (Finset.prod_pos fun q hq ↦ pow_pos (hS_pr q hq).pos _).ne'
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      primeFactorsList_length_mul_coasw (pow_pos ha_pr.pos _).ne' hprod_ne,
      ha_pr.primeFactorsList_pow, List.length_replicate, ih hS_pr]

private theorem primeFactorsList_length_eq_sum_factorization_coasw {n : ℕ} (hn : n ≠ 0) :
    n.primeFactorsList.length = ∑ q ∈ n.primeFactors, n.factorization q := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  exact primeFactorsList_length_prod_pow_coasw n.factorization fun q hq ↦
    Nat.prime_of_mem_primeFactors hq

private theorem opn_smooth_props_coasw {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let Y := nthLargestPrimeFactor n 1
    3 ≤ n ∧ 3 ≤ Y ∧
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
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  refine ⟨hn3, hY3, fun q hq ↦ ?_⟩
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

private theorem component_abc_rad_le_coasw {q e : ℕ} (hq : q.Prime) :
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

/-! ### Block 3 — `abc` Two-Thirds Largest-Prime & Smoothness Wall -/

/-- **Cyclotomic-order × `abc` two-thirds wall**: under `EffectiveABCConjectureStmt K`, for every
`δ > 0` there exists `C > 0` such that every odd perfect number `n` with largest prime factor
`Y = P₁(n)` satisfies:
- `v_q(n) + 1 ≤ C * Y ^ (1/2 + δ)` and `(v_q(n) + 1) * log q ≤ C * Y ^ (1/2 + δ) * log Y`
  for every `q ∈ n.primeFactors`;
- `Ω(n) ≤ C * ω(n) * Y ^ (1/2 + δ)`;
- `log n ≤ C * Y ^ (3/2 + δ)`. -/
theorem opn_exponent_and_largest_prime_two_thirds_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      let Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
      (∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) ≤ C * Y ^ ((1 : ℝ) / 2 + δ) ∧
        ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
          C * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) ∧
      (n.primeFactorsList.length : ℝ) ≤ C * (n.primeFactors.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) ∧
      Real.log (n : ℝ) ≤ C * Y ^ ((3 : ℝ) / 2 + δ) := by
  obtain ⟨hK_pos, hK_abc⟩ := hABC (1 / 2) (by norm_num)
  let K₀ : ℝ := K (1 / 2)
  let η : ℝ := δ / 2
  let δ' : ℝ := δ / (1 + 2 * δ)
  have hη : 0 < η := by positivity
  have hδ'_pos : 0 < δ' := by positivity
  have h1sub_eq : 1 - δ' = (1 + δ) / (1 + 2 * δ) := by
    dsimp only [δ']
    have hne : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
    field_simp [hne]
    ring
  have h1sub_pos : 0 < 1 - δ' := by rw [h1sub_eq]; positivity
  have hexp_eq : ((1 : ℝ) / 2 + η) / (1 - δ') = (1 : ℝ) / 2 + δ := by
    rw [h1sub_eq]
    dsimp only [η]
    have h1 : (1 : ℝ) + δ ≠ 0 := by linarith
    have h2 : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
    field_simp [h1, h2]
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow hδ'_pos
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_coasw
  let A₀ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₀_pos : 0 < A₀ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₀]
    linarith
  let B : ℝ := (A₀ + 3) * Cτ * (1 / Real.sqrt (2 * η))
  have hB_pos : 0 < B := by positivity
  let C₁ : ℝ := B ^ (1 / (1 - δ'))
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos hB_pos _
  let C : ℝ := 4 * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  dsimp only
  let Y_nat : ℕ := nthLargestPrimeFactor n 1
  let Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3, hq_props⟩ := opn_smooth_props_coasw hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := show (3 : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  have hL_bound : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ) := by
    intro q hq
    obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    let e : ℕ := n.factorization q
    let L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) hqR3)
    have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
    obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_coasw (e := e) hq_pr
    have habc_lt := hK_abc 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hadd hcop
    have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      unfold radical
      exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
    have hrad_leR : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
        (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have : L - 1 = e := by omega
      rw [this]
      exact_mod_cast hrad_le
    have hrad_rpow : (radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
        ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) := by
      have hexp32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [hexp32]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (by norm_num)
    have hpow_le : ((q ^ L : ℕ) : ℝ) ≤
        K₀ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) ^ ((3 : ℝ) / 2) :=
      habc_lt.le.trans (mul_le_mul_of_nonneg_left hrad_rpow hK_pos.le)
    have hlog_abc : (L : ℝ) * Real.log (q : ℝ) ≤
        Real.log K₀ + 3 * Real.log (q : ℝ) +
          (3 / 2) * Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have hlog := Real.log_le_log (Nat.cast_pos.mpr (pow_pos hq_pr.pos L)) hpow_le
      rw [Nat.cast_pow, Real.log_pow,
        Real.log_mul hK_pos.ne' (Real.rpow_pos_of_pos (mul_pos (pow_pos hq_pos 2) hrad_σ_pos) _).ne',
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
    have hsqrt_q_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
        Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ) := by
      rw [Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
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
          (3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
      have htau_nn : (0 : ℝ) ≤ (L.divisors.card : ℝ) := Nat.cast_nonneg _
      have h32 : (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))) ≤
          ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
        calc
          (3 / 2) * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)))
              ≤ (3 / 2) * ((L.divisors.card : ℝ) * (Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_q_le htau_nn) (by norm_num)
          _ = ((3 / 2) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
                ring
      dsimp only [Y] at h32 ⊢
      linarith
    have hL_lin : (L : ℝ) ≤ A₀ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
      have h := le_of_mul_le_mul_right hmul_logq hlogq_pos
      dsimp only [A₀]
      linarith
    have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
      have : 1 ≤ L.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hL_prod : (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
      have h1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) :=
        one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_YlogY_ge1
      have hA_mul : A₀ ≤ A₀ * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) :=
        le_mul_of_one_le_right hA₀_pos.le h1
      linarith
    have hsqrt_bound : Real.sqrt (Y * Real.log Y) ≤
        (1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η) := by
      have hlogY_le : Real.log Y ≤ (1 / (2 * η)) * Y ^ (2 * η) :=
        log_le_inv_mul_rpow_coasw hY_pos (by positivity)
      have hsqrt_log : Real.sqrt (Real.log Y) ≤ (1 / Real.sqrt (2 * η)) * Y ^ η := by
        calc
          Real.sqrt (Real.log Y) ≤ Real.sqrt ((1 / (2 * η)) * Y ^ (2 * η)) :=
            Real.sqrt_le_sqrt hlogY_le
          _ = Real.sqrt (1 / (2 * η)) * Real.sqrt (Y ^ (2 * η)) :=
            Real.sqrt_mul (by positivity) _
          _ = (1 / Real.sqrt (2 * η)) * Y ^ η := by
            rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one,
              Real.sqrt_eq_rpow (Y ^ (2 * η)), ← Real.rpow_mul hY_pos.le,
              show 2 * η * ((1 : ℝ) / 2) = η by ring]
      calc
        Real.sqrt (Y * Real.log Y) = Real.sqrt Y * Real.sqrt (Real.log Y) :=
          Real.sqrt_mul hY_pos.le _
        _ ≤ Real.sqrt Y * ((1 / Real.sqrt (2 * η)) * Y ^ η) :=
          mul_le_mul_of_nonneg_left hsqrt_log (Real.sqrt_nonneg _)
        _ = (1 / Real.sqrt (2 * η)) * (Y ^ ((1 : ℝ) / 2) * Y ^ η) := by
          rw [Real.sqrt_eq_rpow Y]; ring
        _ = (1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η) := by
          rw [← Real.rpow_add hY_pos]
    have hL_rpow_ineq : (L : ℝ) ≤ B * Y ^ ((1 : ℝ) / 2 + η) * (L : ℝ) ^ δ' := by
      have htau_L := hτ L (by omega)
      calc
        (L : ℝ) ≤ (A₀ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := hL_prod
        _ ≤ (A₀ + 3) * (Cτ * (L : ℝ) ^ δ') * ((1 / Real.sqrt (2 * η)) * Y ^ ((1 : ℝ) / 2 + η)) := by
          have h1 : (A₀ + 3) * (L.divisors.card : ℝ) ≤ (A₀ + 3) * (Cτ * (L : ℝ) ^ δ') :=
            mul_le_mul_of_nonneg_left htau_L (by linarith)
          exact mul_le_mul h1 hsqrt_bound (Real.sqrt_nonneg _) (by positivity)
        _ = B * Y ^ ((1 : ℝ) / 2 + η) * (L : ℝ) ^ δ' := by dsimp only [B]; ring
    have hL_sub : (L : ℝ) ^ (1 - δ') ≤ B * Y ^ ((1 : ℝ) / 2 + η) := by
      have hL_split : (L : ℝ) = (L : ℝ) ^ (1 - δ') * (L : ℝ) ^ δ' := by
        rw [← Real.rpow_add hL_pos, sub_add_cancel, Real.rpow_one]
      have hmul : (L : ℝ) ^ (1 - δ') * (L : ℝ) ^ δ' ≤
          B * Y ^ ((1 : ℝ) / 2 + η) * (L : ℝ) ^ δ' := by
        rwa [← hL_split]
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hL_pos δ')
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hL_sub
      (one_div_pos.mpr h1sub_pos).le
    rw [← Real.rpow_mul hL_pos.le, mul_one_div_cancel h1sub_pos.ne', Real.rpow_one,
      Real.mul_rpow hB_pos.le (Real.rpow_nonneg hY_pos.le _),
      ← Real.rpow_mul hY_pos.le, mul_one_div, hexp_eq] at hfinal
    exact hfinal
  have hC₁_le_C : C₁ ≤ C := by dsimp only [C]; linarith
  have hYpow_nn : 0 ≤ Y ^ ((1 : ℝ) / 2 + δ) := Real.rpow_nonneg hY_pos.le _
  have hpart1 : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ C * Y ^ ((1 : ℝ) / 2 + δ) ∧
      ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        C * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
    intro q hq
    obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
    have h1 : ((n.factorization q + 1 : ℕ) : ℝ) ≤ C * Y ^ ((1 : ℝ) / 2 + δ) :=
      (hL_bound q hq).trans (mul_le_mul_of_nonneg_right hC₁_le_C hYpow_nn)
    have hlogq_le_Y : Real.log (q : ℝ) ≤ Real.log Y :=
      Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
        (show (q : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hq_le_Y)
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
    have h2 : ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        C * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y :=
      mul_le_mul h1 hlogq_le_Y hlogq_nn (mul_nonneg hC_pos.le hYpow_nn)
    exact ⟨h1, h2⟩
  have hpart2 : (n.primeFactorsList.length : ℝ) ≤
      C * (n.primeFactors.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) := by
    rw [primeFactorsList_length_eq_sum_factorization_coasw hperf.2.ne', Nat.cast_sum]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ)
          ≤ ∑ q ∈ n.primeFactors, ((n.factorization q + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun q _ ↦ ?_
            exact_mod_cast Nat.le_succ (n.factorization q)
      _ ≤ ∑ _q ∈ n.primeFactors, (C * Y ^ ((1 : ℝ) / 2 + δ)) :=
            Finset.sum_le_sum fun q hq ↦ (hpart1 q hq).1
      _ = (n.primeFactors.card : ℝ) * (C * Y ^ ((1 : ℝ) / 2 + δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = C * (n.primeFactors.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) := by ring
  have hpart3 : Real.log (n : ℝ) ≤ C * Y ^ ((3 : ℝ) / 2 + δ) := by
    have hsub : n.primeFactors ⊆ (Finset.Icc 1 Y_nat).filter Nat.Prime := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
    have hcard_le : (n.primeFactors.card : ℝ) ≤ 4 * Y / Real.log Y := by
      calc
        (n.primeFactors.card : ℝ) ≤ (((Finset.Icc 1 Y_nat).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ 4 * Y / Real.log Y := primeCounting_le_four_mul_div_log (le_trans (by decide) hY3)
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ q ∈ n.primeFactors, ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hlogq_nn : 0 ≤ Real.log (q : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le)
            exact mul_le_mul_of_nonneg_right
              (by exact_mod_cast Nat.le_succ (n.factorization q)) hlogq_nn
      _ ≤ ∑ _q ∈ n.primeFactors, (C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
            have hlogq_le_Y : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hq_le_Y)
            have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
            exact mul_le_mul (hL_bound q hq) hlogq_le_Y hlogq_nn (mul_nonneg hC₁_pos.le hYpow_nn)
      _ = (n.primeFactors.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * Y / Real.log Y) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = C * (Y * Y ^ ((1 : ℝ) / 2 + δ)) := by
            dsimp only [C]
            field_simp [hlogY_pos.ne']
      _ = C * Y ^ ((3 : ℝ) / 2 + δ) := by
            congr 1
            rw [show Y * Y ^ ((1 : ℝ) / 2 + δ) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) by
              rw [Real.rpow_one], ← Real.rpow_add hY_pos]
            congr 1
            ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Finiteness of sub-`2/3` smooth odd perfect numbers under `abc`**:
for every `C₀ > 0` and every `θ < 2 / 3` (including `θ ≤ 0`), only finitely many odd perfect
numbers satisfy `P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_m_smooth_opn_lt_two_thirds_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {C₀ θ : ℝ} (hC₀ : 0 < C₀) (hθ : θ < 2 / 3) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  let θ' : ℝ := max (1 / 3) θ
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 3) (le_max_left _ _)
  have hθ'_lt : θ' < 2 / 3 := max_lt (by norm_num) hθ
  have hθ_le : θ ≤ θ' := le_max_right _ _
  let δ : ℝ := (1 - (3 / 2) * θ') / (2 * θ')
  have hδ : 0 < δ := div_pos (by linarith) (by linarith)
  let α : ℝ := ((3 : ℝ) / 2 + δ) * θ'
  have hα_eq : α = (1 + (3 / 2) * θ') / 2 := by
    dsimp only [α, δ]
    field_simp [hθ'_pos.ne']
    ring
  have hα_lt1 : α < 1 := by rw [hα_eq]; linarith
  have h1subα_pos : 0 < 1 - α := by linarith
  obtain ⟨C, hC_pos, hwall⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ
  let M : ℝ := C * C₀ ^ ((3 : ℝ) / 2 + δ)
  have hM_pos : 0 < M := mul_pos hC_pos (Real.rpow_pos_of_pos hC₀ _)
  let B : ℝ := Real.exp (M ^ (1 / (1 - α)))
  refine (Set.finite_lt_nat (Nat.ceil B + 1)).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hP1_le⟩
  obtain ⟨hn3, _, _⟩ := opn_smooth_props_coasw hodd hperf
  have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) hnR3)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hY_le : (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ' :=
    hP1_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlogn_gt1.le hθ_le) hC₀.le)
  have hlogn_le_Y : Real.log (n : ℝ) ≤ C * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2 + δ) :=
    (hwall n hodd hperf).2.2
  have hlogn_self : Real.log (n : ℝ) ≤ M * (Real.log (n : ℝ)) ^ α := by
    calc
      Real.log (n : ℝ) ≤ C * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2 + δ) := hlogn_le_Y
      _ ≤ C * (C₀ * (Real.log (n : ℝ)) ^ θ') ^ ((3 : ℝ) / 2 + δ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hY_le (by linarith)) hC_pos.le
      _ = M * (Real.log (n : ℝ)) ^ α := by
        rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hlogn_pos.le _),
          ← Real.rpow_mul hlogn_pos.le, mul_comm θ']
        dsimp only [M, α]
        ring
  have hlogn_sub : (Real.log (n : ℝ)) ^ (1 - α) ≤ M := by
    have hsplit : Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ α := by
      rw [← Real.rpow_add hlogn_pos, sub_add_cancel, Real.rpow_one]
    have hmul : (Real.log (n : ℝ)) ^ (1 - α) * (Real.log (n : ℝ)) ^ α ≤
        M * (Real.log (n : ℝ)) ^ α := by
      rwa [← hsplit]
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hlogn_pos α)
  have hlogn_bd : Real.log (n : ℝ) ≤ M ^ (1 / (1 - α)) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hlogn_pos.le _) hlogn_sub
      (one_div_pos.mpr h1subα_pos).le
    rwa [← Real.rpow_mul hlogn_pos.le, mul_one_div_cancel h1subα_pos.ne', Real.rpow_one] at h
  have hn_le_B : (n : ℝ) ≤ B := by
    have h := Real.exp_le_exp.mpr hlogn_bd
    rwa [Real.exp_log hn_pos] at h
  change n < Nat.ceil B + 1
  have hlt : (n : ℝ) < ((Nat.ceil B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil B]
  exact_mod_cast hlt

/-! ### Block 4 — Pasten Dec 2026 Bounded-`τ` Largest-Prime Wall -/

/-- **Pasten Dec 2026 bounded-`τ` wall**: under `PastenDec2026ABCStmt C`, for every `T₀ ≥ 1`
there exists `c₀ > 0` such that every odd perfect number `n` with `τ(v_q(n) + 1) ≤ T₀` for all
`q ∈ n.primeFactors` satisfies `log (log n) ≤ c₀ * √(P₁(n)) * log (P₁(n))`. -/
theorem opn_bounded_tau_largest_prime_loglog_sq_of_pasten
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) (T₀ : ℕ) (hT₀ : 1 ≤ T₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      (∀ q ∈ n.primeFactors, (n.factorization q + 1).divisors.card ≤ T₀) →
      Real.log (Real.log (n : ℝ)) ≤
        c₀ * Real.sqrt (nthLargestPrimeFactor n 1 : ℝ) * Real.log (nthLargestPrimeFactor n 1 : ℝ) := by
  have _ := hT₀
  obtain ⟨hC_pos, hP⟩ := hPasten
  have hloglog3_pos : 0 < Real.log (Real.log 3) := Real.log_pos one_lt_log_three_coasw
  let B₀ : ℝ := C * Real.exp (C / (1 / 2)) / Real.log (Real.log 3)
  have hB₀_pos : 0 < B₀ := div_pos (mul_pos hC_pos (Real.exp_pos _)) hloglog3_pos
  let c₁ : ℝ := 2 + (T₀ : ℝ) + 2 * B₀
  have hc₁_pos : 0 < c₁ := by positivity
  let c₀ : ℝ := c₁ + 2
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, fun n hodd hperf hTau ↦ ?_⟩
  let Y_nat : ℕ := nthLargestPrimeFactor n 1
  let Y : ℝ := (Y_nat : ℝ)
  obtain ⟨hn3, hY3, hq_props⟩ := opn_smooth_props_coasw hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := show (3 : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hsqrtY_ge1 : 1 ≤ Real.sqrt Y := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hlogL_bound : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ Real.exp (c₁ * Real.sqrt Y * Real.log Y) := by
    intro q hq
    obtain ⟨hq_pr, hq3, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
    let e : ℕ := n.factorization q
    let L : ℕ := e + 1
    have hL2 : 2 ≤ L := by omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) hqR3)
    have hlogq_le_Y : Real.log (q : ℝ) ≤ Real.log Y :=
      Real.log_le_log hq_pos (show (q : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hq_le_Y)
    obtain ⟨hb_pos, hadd, hcop, hrad_le⟩ := component_abc_rad_le_coasw (e := e) hq_pr
    have hc3 : 3 ≤ q ^ L := le_trans hq3 (Nat.le_self_pow (by omega) q)
    let R : ℕ := radical (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L)
    have hR_ge3 : 3 ≤ R := by
      have habc_ne0 : 1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L ≠ 0 :=
        (Nat.mul_pos (Nat.mul_pos Nat.one_pos hb_pos) (pow_pos hq_pr.pos L)).ne'
      have hq_mem_R : q ∈ (1 * ((q - 1) * σ 1 (q ^ e)) * q ^ L).primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero habc_ne0).mpr
          ⟨hq_pr, dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _⟩
      have hR_pos : 0 < R := (radical_dvd_self habc_ne0).2
      have hq_dvd_R : q ∣ R := by
        dsimp only [R]
        unfold radical
        exact Finset.dvd_prod_of_mem _ hq_mem_R
      exact le_trans hq3 (Nat.le_of_dvd hR_pos hq_dvd_R)
    have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogR_ge : Real.log 3 ≤ Real.log (R : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hR_ge3)
    have hP_inst := hP 1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) Nat.one_pos hb_pos hc3 hadd hcop
    have hzc := zero_calculus_div_log_le hC_pos (by norm_num : (0 : ℝ) < 1 / 2) hlogR_ge
    have hloglogc_le : Real.log (Real.log ((q ^ L : ℕ) : ℝ)) ≤ (1 / 2) * Real.log (R : ℝ) + B₀ :=
      hP_inst.trans hzc
    have hlogL_le_loglogc : Real.log (L : ℝ) ≤ Real.log (Real.log ((q ^ L : ℕ) : ℝ)) := by
      rw [Nat.cast_pow, Real.log_pow]
      exact Real.log_le_log hL_pos (le_mul_of_one_le_right hL_pos.le hlogq_gt1.le)
    have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      unfold radical
      exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
    have hlogR_le : Real.log (R : ℝ) ≤
        2 * Real.log Y + Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
      have hR_le_prod : (R : ℝ) ≤ (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
        have : L - 1 = e := by omega
        rw [this]
        exact_mod_cast hrad_le
      calc
        Real.log (R : ℝ) ≤ Real.log ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ)) :=
          Real.log_le_log hR_posR hR_le_prod
        _ = 2 * Real.log (q : ℝ) + Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
          rw [Real.log_mul (pow_pos hq_pos 2).ne' hrad_σ_pos.ne', Real.log_pow]
          push_cast; ring
        _ ≤ 2 * Real.log Y + Real.log (radical (σ 1 (q ^ (L - 1))) : ℝ) := by linarith
    have hSmooth' : ∀ r ∈ (σ 1 (q ^ (L - 1))).primeFactors, r ≤ Y_nat := by
      have : L - 1 = e := by omega
      rwa [this]
    have hsplit := log_radical_sigma_prime_pow_le_order_split hq_pr hq3 hL2 hq_le_Y hSmooth'
    have hsqrt_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤ Real.sqrt Y * Real.log Y := by
      calc
        Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
            ≤ Real.sqrt (Y * (Real.log Y) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              have hnn : 0 ≤ Y * Real.log Y := mul_nonneg hY_pos.le hlogY_pos.le
              have := mul_le_mul_of_nonneg_left hlogq_le_Y hnn
              linarith
        _ = Real.sqrt Y * Real.sqrt ((Real.log Y) ^ 2) := Real.sqrt_mul hY_pos.le _
        _ = Real.sqrt Y * Real.log Y := by rw [Real.sqrt_sq hlogY_pos.le]
    have htau_le : (L.divisors.card : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hTau q hq
    have hlogL_le : Real.log (L : ℝ) ≤ c₁ * Real.sqrt Y * Real.log Y := by
      have hterm : (L.divisors.card : ℝ) * Real.sqrt ((Y_nat : ℝ) * Real.log (Y_nat : ℝ) * Real.log (q : ℝ)) ≤
          (T₀ : ℝ) * (Real.sqrt Y * Real.log Y) :=
        mul_le_mul htau_le hsqrt_le (Real.sqrt_nonneg _) (Nat.cast_nonneg T₀)
      have h1 : Real.log (L : ℝ) ≤ 2 * Real.log Y + (T₀ : ℝ) * (Real.sqrt Y * Real.log Y) + 2 * B₀ := by
        dsimp only [Y] at hlogR_le hterm ⊢
        linarith
      have h2 : Real.log Y ≤ Real.sqrt Y * Real.log Y :=
        le_mul_of_one_le_left hlogY_pos.le hsqrtY_ge1
      have h3 : (1 : ℝ) ≤ Real.sqrt Y * Real.log Y :=
        one_le_mul_of_one_le_of_one_le hsqrtY_ge1 hlogY_gt1.le
      have hB_mul : 2 * B₀ ≤ 2 * B₀ * (Real.sqrt Y * Real.log Y) :=
        le_mul_of_one_le_right (by positivity) h3
      dsimp only [c₁]
      linarith
    have hexp := Real.exp_le_exp.mpr hlogL_le
    rwa [Real.exp_log hL_pos] at hexp
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one
      (lt_of_lt_of_le one_lt_log_three_coasw (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
  have hcard_le_Y : (n.primeFactors.card : ℝ) ≤ Y := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y_nat := by
      intro q hq
      obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩
    have hnat : n.primeFactors.card ≤ Y_nat := by
      calc
        n.primeFactors.card ≤ (Finset.Icc 1 Y_nat).card := Finset.card_le_card hsub
        _ = Y_nat := by rw [Nat.card_Icc]; omega
    show (n.primeFactors.card : ℝ) ≤ (Y_nat : ℝ)
    exact_mod_cast hnat
  have hlogn_le : Real.log (n : ℝ) ≤ Y * Real.exp (c₁ * Real.sqrt Y * Real.log Y) * Real.log Y := by
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ n.primeFactors, (Real.exp (c₁ * Real.sqrt Y * Real.log Y) * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            obtain ⟨hq_pr, _, _, hq_le_Y, _⟩ := hq_props q hq
            have h1 : (n.factorization q : ℝ) ≤ Real.exp (c₁ * Real.sqrt Y * Real.log Y) :=
              le_trans (by exact_mod_cast Nat.le_succ (n.factorization q)) (hlogL_bound q hq)
            have h2 : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hq_le_Y)
            have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq_pr.one_le)
            exact mul_le_mul h1 h2 hlogq_nn (Real.exp_pos _).le
      _ = (n.primeFactors.card : ℝ) * (Real.exp (c₁ * Real.sqrt Y * Real.log Y) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y * (Real.exp (c₁ * Real.sqrt Y * Real.log Y) * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_le_Y (mul_nonneg (Real.exp_pos _).le hlogY_pos.le)
      _ = Y * Real.exp (c₁ * Real.sqrt Y * Real.log Y) * Real.log Y := by ring
  have hloglogn : Real.log (Real.log (n : ℝ)) ≤
      Real.log Y + c₁ * Real.sqrt Y * Real.log Y + Real.log (Real.log Y) := by
    have h := Real.log_le_log hlogn_pos hlogn_le
    rw [Real.log_mul (mul_pos hY_pos (Real.exp_pos _)).ne' hlogY_pos.ne',
      Real.log_mul hY_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h
    exact h
  have hloglogY_le : Real.log (Real.log Y) ≤ Real.log Y := by
    linarith [Real.log_le_sub_one_of_pos hlogY_pos]
  have hlogY_le_prod : Real.log Y ≤ Real.sqrt Y * Real.log Y :=
    le_mul_of_one_le_left hlogY_pos.le hsqrtY_ge1
  dsimp only [c₀, Y, Y_nat] at hloglogn hloglogY_le hlogY_le_prod ⊢
  linarith

/-! ### Block 5 — Pure-`ℕ` Anti-Spoof Filter on Descartes' Spoof -/

/-- **Anti-spoof verification (100% `ℕ`)**: Descartes' spoof `198585576189 = 22021 * 3003 ^ 2`
escapes the `Y`-smooth cyclotomic-order wall because its composite spoof base `22021 = 19 ^ 2 * 61`
is non-prime and its true prime-power divisor sums introduce external prime factors
`127 ∣ σ 1 (19 ^ 2)` (`127 ∤ 198585576189`) and `31 ∣ σ 1 61` (`31 ∤ 198585576189`). -/
theorem descartesSpoof_cyclotomic_order_anti_spoof :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    198585576189 = 22021 * 3003 ^ 2 ∧
    ¬ Nat.Prime 22021 ∧
    (127 ∣ σ 1 (19 ^ 2) ∧ ¬ 127 ∣ 198585576189) ∧
    (31 ∣ σ 1 61 ∧ ¬ 31 ∣ 198585576189) := by
  have hp19 : Nat.Prime 19 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hσ19 : σ 1 (19 ^ 2) = 381 := by
    rw [sigma_one_prime_pow hp19]
    norm_num [Finset.sum_range_succ]
  have hσ61 : σ 1 61 = 62 := by
    rw [show (61 : ℕ) = 61 ^ 1 from (pow_one 61).symm, sigma_one_prime_pow hp61]
    norm_num [Finset.sum_range_succ]
  refine ⟨rfl, by norm_num, by norm_num, ⟨?_, by norm_num⟩, ⟨?_, by norm_num⟩⟩
  · rw [hσ19]; exact ⟨3, by norm_num⟩
  · rw [hσ61]; exact ⟨2, by norm_num⟩

end Strategy.Proofs
