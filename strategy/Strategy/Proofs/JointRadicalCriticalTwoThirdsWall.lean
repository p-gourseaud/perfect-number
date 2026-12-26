module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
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
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling

/-!
# Joint-Radical Critical `θ = 2/3` Wall & `D = 2` Rough-Exponent Annihilation (Pure Mathlib `v4.37.0`)

Pure-Mathlib formalization (zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance`, zero `MeasureTheory`/`Complex` imports, ZERO GRH, ZERO `Poly = 0` exceptions!) of:

1. **Schwartz–Zippel / Alon injective non-vanishing** (`exists_inj_mvPolynomial_aeval_ne_zero`):
   every nonzero `P : MvPolynomial (Fin k) ℚ` admits an injective tuple `x : Fin k → ℚ` inside any
   finite set `A` of cardinality `≥ P.totalDegree + k` with `aeval x P ≠ 0`.
2. **Zero-`Poly` `a = 1` *abc* at exponent `3/2`** (`abc_one_of_jointRadicalBound`):
   derived unconditionally from `JointRadicalBoundStmt` alone by absorbing the finitely many roots
   of the `k = 1` exceptional polynomial into `K₀`.
3. **Joint cyclotomic-order radical splitting** (`log_radical_prod_sigma_same_L_le_order_split`):
   for `k` distinct `Y`-smooth components sharing exponent `L - 1`,
   `log rad(∏ᵢ σ₁(qᵢ^{L-1})) ≤ log L + τ(L) * √((∑ᵢ log qᵢ) * Y * log Y)`.
4. **Zero-`Poly` frequent-exponent `1 / √k` cap** (`opn_frequent_exponent_cap_of_jointRadicalBound`):
   for every `k ≥ 1` and `α ∈ (0, 1]`, any exponent `L ≥ 2` attained by at least `M = deg P + k`
   primes `q ≥ Y ^ α` satisfies `L ≤ C₀ + 2 * τ(L) * √(Y / (k * α))`.
5. **Killing the critical `θ = 2/3` boundary for bounded-`τ` OPNs (ALL `c > 0`, ZERO GRH!)**:
   `opn_bounded_tau_log_little_o_three_halves_of_jointRadical` (`log n ≤ ε * Y^(3/2)` for all
   `ε > 0` and large `Y`) and `finite_bounded_tau_critical_two_thirds_opn_of_jointRadical`.
6. **Crushing `p₁`-rough exponents at exact quadratic spread `D = 2` (ALL `C > 0`, ZERO GRH!)**:
   `opn_quad_spread_p1_rough_card_and_recip_of_jointRadical`
   (`|H| ≤ C' * p₁ / log p₁` and `∑_{q ∈ H} 1/q ≤ C' / log p₁`).
7. **Anti-spoof certification** (`descartesSpoof_joint_radical_critical_anti_spoof`):
   `descartesSpoofNat = 198585576189` fails `Y`-smoothness at `q = 19` (`127 ∣ σ₁(19²)`, `61 < 127`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_jrctw`) -/

private theorem one_lt_log_three_jrctw : (1 : ℝ) < Real.log 3 := by
  have hstep : ∀ k : ℕ, 1 ≤ k → (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
    rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
    have hsub : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hk1_pos.ne']
      ring
    linarith
  have hsum_le : ∑ i ∈ Finset.range 8, (1 : ℝ) / ((i + 5 : ℕ) : ℝ) ≤
      ∑ i ∈ Finset.range 8, (Real.log ((i + 5 : ℕ) : ℝ) - Real.log ((i + 4 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ by
      simpa only [show i + 4 + 1 = i + 5 by omega] using hstep (i + 4) (by omega)
  have hsum_gt : (1 : ℝ) < ∑ i ∈ Finset.range 8, (1 : ℝ) / ((i + 5 : ℕ) : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have htele : ∑ i ∈ Finset.range 8,
      (Real.log ((i + 5 : ℕ) : ℝ) - Real.log ((i + 4 : ℕ) : ℝ)) = Real.log 3 := by
    have h := Finset.sum_range_sub (fun i ↦ Real.log ((i + 4 : ℕ) : ℝ)) 8
    have hcongr : ∑ i ∈ Finset.range 8,
        (Real.log ((i + 5 : ℕ) : ℝ) - Real.log ((i + 4 : ℕ) : ℝ)) =
        Real.log ((8 + 4 : ℕ) : ℝ) - Real.log ((0 + 4 : ℕ) : ℝ) := by
      simpa only [show ∀ i : ℕ, i + 1 + 4 = i + 5 by intro i; omega] using h
    rw [hcongr]
    norm_num
    rw [show (12 : ℝ) = 3 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  linarith

private theorem log_le_inv_mul_rpow_jrctw {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

/-- Pure-primorial Chebyshev upper bound `π(N) ≤ 8 * N / log N` for `2 ≤ N`
(zero `MeasureTheory`, zero `Complex`, zero `Chebyshev`). -/
private theorem primeCounting_le_eight_mul_div_log_jrctw {N : ℕ} (hN : 2 ≤ N) :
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
    have hmul : Real.sqrt (N : ℝ) * (Real.log (N : ℝ) / 2) ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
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

private theorem prod_primes_dvd_of_dvd_jrctw {S : Finset ℕ} {m : ℕ}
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

private theorem prod_biUnion_le_prod_jrctw {α β : Type*} [DecidableEq β]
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
    exact hunion.trans (Nat.mul_le_mul_left _ (ih fun x hx b hb ↦ hf x (Finset.mem_insert_of_mem hx) b hb))

private theorem prime_dvd_finset_prod_exists_jrctw {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem radical_prod_le_jrctw {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem opn_smooth_props_jrctw {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    let Y := nthLargestPrimeFactor n 1
    3 ≤ n ∧ 3 ≤ n.minFac ∧ 3 ≤ Y ∧
    ∀ q ∈ n.primeFactors,
      q.Prime ∧ 3 ≤ q ∧ n.minFac ≤ q ∧ 1 ≤ n.factorization q ∧ q ≤ Y ∧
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
  refine ⟨hn3, hmf3, hY3, fun q hq ↦ ?_⟩
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq3 : 3 ≤ q := hodd_ge3 q hq_pr hq_dvd
  have hmf_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
  have he1 : 1 ≤ n.factorization q := (hq_pr.dvd_iff_one_le_factorization hn_ne0).mp hq_dvd
  have hq_le_Y : q ≤ Y := le_nthLargestPrimeFactor_one_of_mem hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne0]
    exact Finset.dvd_prod_of_mem _ hq
  refine ⟨hq_pr, hq3, hmf_le_q, he1, hq_le_Y, fun r hr ↦ ?_⟩
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_2n : r ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ_dvd
  rcases hr_pr.dvd_mul.mp hr_2n with h2 | hn
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) h2
    omega
  · exact le_nthLargestPrimeFactor_one_of_mem
      ((Nat.mem_primeFactors_of_ne_zero hn_ne0).mpr ⟨hr_pr, hn⟩)

private theorem component_abc_rad_le_jrctw {q e : ℕ} (hq : q.Prime) :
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
  exact ⟨hb_pos, hadd, hrad_le⟩

/-! ### Block 1 — Schwartz–Zippel / Alon Injective Non-Vanishing (Pure Algebra!) -/

/-- **Injective Schwartz–Zippel / Alon non-vanishing over `ℚ`**:
for every `k : ℕ`, every nonzero `P : MvPolynomial (Fin k) ℚ`, and every finite set `A : Finset ℚ`
with `P.totalDegree + k ≤ A.card`, there exists an injective tuple `x : Fin k → ℚ` taking values
in `A` such that `MvPolynomial.aeval x P ≠ 0`. -/
theorem exists_inj_mvPolynomial_aeval_ne_zero :
    ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℚ) (_hP : P ≠ 0) (A : Finset ℚ),
      P.totalDegree + k ≤ A.card →
      ∃ x : Fin k → ℚ, Function.Injective x ∧ (∀ i, x i ∈ A) ∧ MvPolynomial.aeval x P ≠ 0
  | 0, P, hP, _A, _hcard => by
    refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    intro h0
    have hinj : Function.Injective
        (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) : MvPolynomial (Fin 0) ℚ →ₐ[ℚ] ℚ) :=
      (MvPolynomial.aeval_injective_iff_of_isEmpty (f := (Fin.elim0 : Fin 0 → ℚ))).mpr
        Function.injective_id
    apply hP
    exact hinj (by rw [h0, _root_.map_zero])
  | k + 1, P, hP, A, hcard => by
    let Q : Polynomial (MvPolynomial (Fin k) ℚ) := MvPolynomial.finSuccEquiv ℚ k P
    have hQ_ne0 : Q ≠ 0 := by
      intro h0
      apply hP
      exact (MvPolynomial.finSuccEquiv ℚ k).injective (by rw [_root_.map_zero]; exact h0)
    let d : ℕ := Q.natDegree
    let c : MvPolynomial (Fin k) ℚ := Q.coeff d
    have hc_ne0 : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
    have hdeg_le : c.totalDegree + d ≤ P.totalDegree :=
      MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le P d hc_ne0
    have hc_card : c.totalDegree + k ≤ A.card := by omega
    obtain ⟨y, hy_inj, hy_mem, hy_ne0⟩ :=
      exists_inj_mvPolynomial_aeval_ne_zero k c hc_ne0 A hc_card
    let f : Polynomial ℚ := Polynomial.map (MvPolynomial.eval y) Q
    have hf_coeff : f.coeff d = MvPolynomial.eval y c := Polynomial.coeff_map _ _
    have hf_ne0 : f ≠ 0 := by
      intro h0
      apply hy_ne0
      rw [MvPolynomial.aeval_eq_eval, ← hf_coeff, h0, Polynomial.coeff_zero]
    have hf_deg : f.natDegree ≤ d := Polynomial.natDegree_map_le
    let F : Finset ℚ := f.roots.toFinset ∪ Finset.univ.image y
    have hroots_card : f.roots.toFinset.card ≤ d :=
      le_trans (Multiset.toFinset_card_le f.roots) (le_trans (Polynomial.card_roots' f) hf_deg)
    have himg_card : (Finset.univ.image y).card ≤ k :=
      le_trans Finset.card_image_le (by simp only [Finset.card_univ, Fintype.card_fin, le_refl])
    have hF_lt : F.card < A.card := by
      have h1 : F.card ≤ f.roots.toFinset.card + (Finset.univ.image y).card :=
        Finset.card_union_le _ _
      omega
    obtain ⟨a₀, ha₀_A, ha₀_notF⟩ := Finset.exists_mem_notMem_of_card_lt_card hF_lt
    have ha₀_not_root : a₀ ∉ f.roots.toFinset := fun h ↦
      ha₀_notF (Finset.mem_union_left _ h)
    have ha₀_not_img : a₀ ∉ Finset.univ.image y := fun h ↦
      ha₀_notF (Finset.mem_union_right _ h)
    refine ⟨Fin.cons a₀ y, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i
      · refine Fin.cases (fun _ ↦ rfl) (fun j' hij ↦ ?_) j
        simp only [Fin.cons_zero, Fin.cons_succ] at hij
        exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', hij.symm⟩) ha₀_not_img
      · refine Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j
        · simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hij⟩) ha₀_not_img
        · simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hy_inj hij)
    · intro i
      exact Fin.cases ha₀_A hy_mem i
    · rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq_eval_mv_eval']
      intro heval0
      have hmem_roots : a₀ ∈ f.roots := (Polynomial.mem_roots hf_ne0).mpr heval0
      exact ha₀_not_root (Multiset.mem_toFinset.mpr hmem_roots)

/-! ### Block 2 — Zero-`Poly` `a = 1` *abc* at Exponent `3 / 2` from `JointRadicalBoundStmt` -/

/-- **Zero-`Poly` `a = 1` *abc* at exponent `3 / 2`**:
from `JointRadicalBoundStmt` alone (specializing `k = 1, η = 1 / 3` and absorbing the finitely
many rational roots `1 / c` into `K₀`), there exists `K₀ > 0` such that EVERY `b > 0` and
`c = 1 + b` satisfies `(c : ℝ) ≤ K₀ * (radical (b * c) : ℝ) ^ (3 / 2)`. -/
theorem abc_one_of_jointRadicalBound (hJR : JointRadicalBoundStmt) :
    ∃ K₀ : ℝ, 0 < K₀ ∧ ∀ b c : ℕ, 0 < b → 1 + b = c →
      (c : ℝ) ≤ K₀ * (radical (b * c) : ℝ) ^ ((3 : ℝ) / 2) := by
  obtain ⟨P, C, hP, hC_pos, hbound⟩ := hJR 1 ((1 : ℝ) / 3) (by norm_num)
  let Q : Polynomial (MvPolynomial (Fin 0) ℚ) := MvPolynomial.finSuccEquiv ℚ 0 P
  have hQ_ne0 : Q ≠ 0 := by
    intro h0
    apply hP
    exact (MvPolynomial.finSuccEquiv ℚ 0).injective (by rw [_root_.map_zero]; exact h0)
  let f : Polynomial ℚ := Polynomial.map (MvPolynomial.eval Fin.elim0) Q
  have hf_ne0 : f ≠ 0 := by
    intro h0
    have hinj : Function.Injective
        (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℚ) : MvPolynomial (Fin 0) ℚ →ₐ[ℚ] ℚ) :=
      (MvPolynomial.aeval_injective_iff_of_isEmpty (f := (Fin.elim0 : Fin 0 → ℚ))).mpr
        Function.injective_id
    have hlc : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne0
    apply hlc
    apply hinj
    rw [MvPolynomial.aeval_eq_eval, _root_.map_zero, ← Polynomial.coeff_map (MvPolynomial.eval Fin.elim0),
      show Polynomial.map (MvPolynomial.eval Fin.elim0) Q = f from rfl, h0, Polynomial.coeff_zero]
  have heval_eq : ∀ r : ℚ, MvPolynomial.aeval (fun _ : Fin 1 ↦ r) P = Polynomial.eval r f := by
    intro r
    have hfun : (fun _ : Fin 1 ↦ r) = Fin.cons r (Fin.elim0 : Fin 0 → ℚ) := by
      ext i
      exact Fin.cases rfl (fun j ↦ j.elim0) i
    rw [hfun, MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq_eval_mv_eval']
  let M : ℝ := 1 + ∑ r ∈ f.roots.toFinset, |((r⁻¹ : ℚ) : ℝ)|
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ r ∈ f.roots.toFinset, |((r⁻¹ : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp only [M]
    linarith
  let K₀ : ℝ := max M (C ^ ((3 : ℝ) / 2))
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le hM_pos (le_max_left _ _)
  refine ⟨K₀, hK₀_pos, fun b c hb hadd ↦ ?_⟩
  have hc_pos : 0 < c := by omega
  have hbc_ne0 : b * c ≠ 0 := (Nat.mul_pos hb hc_pos).ne'
  have hrad_ge1 : 1 ≤ radical (b * c) := (radical_dvd_self hbc_ne0).2
  have hrad_rpow_ge1 : (1 : ℝ) ≤ (radical (b * c) : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hrad_ge1) (by norm_num)
  by_cases hroot : Polynomial.eval ((1 : ℚ) / (c : ℚ)) f = 0
  · have hmem : ((1 : ℚ) / (c : ℚ)) ∈ f.roots.toFinset :=
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne0).mpr hroot)
    have hinv : (((1 : ℚ) / (c : ℚ))⁻¹ : ℚ) = (c : ℚ) := by
      rw [one_div, inv_inv]
    have hterm_le : |((((1 : ℚ) / (c : ℚ))⁻¹ : ℚ) : ℝ)| ≤
        ∑ r ∈ f.roots.toFinset, |((r⁻¹ : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun r : ℚ ↦ |((r⁻¹ : ℚ) : ℝ)|) (fun _ _ ↦ abs_nonneg _) hmem
    have hc_le_M : (c : ℝ) ≤ M := by
      rw [hinv, Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg c)] at hterm_le
      dsimp only [M]
      linarith
    have hc_le_K₀ : (c : ℝ) ≤ K₀ := hc_le_M.trans (le_max_left _ _)
    exact hc_le_K₀.trans (le_mul_of_one_le_right hK₀_pos.le hrad_rpow_ge1)
  · have hne : MvPolynomial.aeval (fun _ : Fin 1 ↦ ((1 : ℕ) : ℚ) / (c : ℚ)) P ≠ 0 := by
      rw [Nat.cast_one, heval_eq]
      exact hroot
    have hjr := hbound (fun _ ↦ 1) (fun _ ↦ b) (fun _ ↦ c)
      (fun _ ↦ Nat.one_pos) (fun _ ↦ hb) (fun _ ↦ hadd) (fun _ ↦ Nat.coprime_one_left b) hne
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, one_mul] at hjr
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg c) _) hjr (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul (Nat.cast_nonneg c),
      show (1 - (1 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow hC_pos.le (Nat.cast_nonneg _)] at hpow
    exact hpow.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-! ### Block 3 — Joint Cyclotomic-Order Radical Splitting (`√(∑ log qᵢ · Y · log Y)`) -/

/-- **Joint cyclotomic-order radical splitting wall**:
for any `k ≥ 1`, injective `q : Fin k → ℕ` with `(q i).Prime`, `3 ≤ q i ≤ Y`, `2 ≤ L`, and
every `σ 1 (q i ^ (L - 1))` `Y`-smooth, the joint radical satisfies
`log rad(∏ i, σ 1 (q i ^ (L - 1))) ≤ log L + τ(L) * √((∑ i, log (q i)) * Y * log Y)`. -/
theorem log_radical_prod_sigma_same_L_le_order_split {k L Y : ℕ}
    (_hk : 1 ≤ k) {q : Fin k → ℕ} (_hq_inj : Function.Injective q)
    (hq : ∀ i, (q i).Prime ∧ 3 ≤ q i ∧ q i ≤ Y) (hL : 2 ≤ L)
    (hSmooth : ∀ i, ∀ r ∈ (σ 1 (q i ^ (L - 1))).primeFactors, r ≤ Y) :
    Real.log (radical (∏ i : Fin k, σ 1 (q i ^ (L - 1))) : ℝ) ≤
      Real.log (L : ℝ) +
        (L.divisors.card : ℝ) *
          Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) := by
  classical
  have hY3 : 3 ≤ Y := by
    let i0 : Fin k := ⟨0, by omega⟩
    exact le_trans (hq i0).2.1 (hq i0).2.2
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  have hsum_logq_nn : 0 ≤ ∑ i : Fin k, Real.log (q i : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.log_nonneg (by exact_mod_cast (hq i).1.one_le)
  set M : ℕ := ∏ i : Fin k, σ 1 (q i ^ (L - 1))
  set S := M.primeFactors
  set S_bad := S.filter (fun r ↦ r ∣ L)
  set S_good := S.filter (fun r ↦ ¬ r ∣ L)
  have hrad_split : radical M = (∏ r ∈ S_bad, r) * (∏ r ∈ S_good, r) := by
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
    S_good.filter (fun r ↦ ∃ i : Fin k, r ∣ σ 1 (q i ^ (L - 1)) ∧ orderOf (q i : ZMod r) = d)
  have hcover : S_good ⊆ L.divisors.biUnion T := by
    intro r hr
    obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_M : r ∣ M := Nat.dvd_of_mem_primeFactors hr_mem
    obtain ⟨i, _, hr_dvd_i⟩ := prime_dvd_finset_prod_exists_jrctw Finset.univ _ hr_pr hr_dvd_M
    have hres := prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL hr_pr hr_dvd_i hndvd
    refine Finset.mem_biUnion.mpr ⟨orderOf (q i : ZMod r),
      Nat.mem_divisors.mpr ⟨hres.2.2.2.1, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hr, ⟨i, hr_dvd_i, rfl⟩⟩
  have hgood_le_prod : ∏ r ∈ S_good, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r := by
    have h1 : ∏ r ∈ S_good, r ≤ ∏ r ∈ L.divisors.biUnion T, r :=
      Finset.prod_le_prod_of_subset_of_one_le hcover fun r hr _ ↦ by
        obtain ⟨_, _, hrT⟩ := Finset.mem_biUnion.mp hr
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hrT).1).1).one_le
    have h2 : ∏ r ∈ L.divisors.biUnion T, r ≤ ∏ d ∈ L.divisors, ∏ r ∈ T d, r :=
      prod_biUnion_le_prod_jrctw L.divisors T id fun d _ r hr ↦
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).one_le
    exact h1.trans h2
  -- Cleanly bound each bucket `P_d := ∏ r ∈ T d, r`
  have hbucket_pos : ∀ d : ℕ, 0 < ∏ r ∈ T d, r := fun d ↦
    Finset.prod_pos fun r hr ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1).pos
  have hbucket_bound : ∀ d ∈ L.divisors,
      Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) ≤
        Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) := by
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
      exact Real.sqrt_nonneg _
    · push Not at hd2
      have hd_pos : 0 < d := by omega
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      set P_d : ℕ := ∏ r ∈ T d, r
      have hP_pos : 0 < P_d := hbucket_pos d
      have hP_posR : (0 : ℝ) < (P_d : ℝ) := Nat.cast_pos.mpr hP_pos
      have hlogP_nn : 0 ≤ Real.log (P_d : ℝ) := Real.log_nonneg (by exact_mod_cast hP_pos)
      -- Bound 1: `P_d ∣ ∏ i : Fin k, ((q i) ^ d - 1) ≤ ∏ i : Fin k, (q i) ^ d`
      have hP_dvd : P_d ∣ ∏ i : Fin k, ((q i) ^ d - 1) := by
        refine prod_primes_dvd_of_dvd_jrctw
          (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)
          fun r hr ↦ ?_
        obtain ⟨hr_good, i, hr_dvd_i, hord⟩ := Finset.mem_filter.mp hr
        obtain ⟨hr_mem, hndvd⟩ := Finset.mem_filter.mp hr_good
        have hres := prime_mem_order_bucket_of_dvd_sigma (hq i).1 hL
          (Nat.prime_of_mem_primeFactors hr_mem) hr_dvd_i hndvd
        have hr_dvd_qd : r ∣ (q i) ^ d - 1 := hord ▸ hres.2.2.2.2.2
        exact dvd_trans hr_dvd_qd (Finset.dvd_prod_of_mem (fun j : Fin k ↦ (q j) ^ d - 1) (Finset.mem_univ i))
      have hprod_sub_pos : 0 < ∏ i : Fin k, ((q i) ^ d - 1) := by
        refine Finset.prod_pos fun i _ ↦ ?_
        have hq3 := (hq i).2.1
        have hpow : 3 ≤ (q i) ^ d := le_trans hq3 (Nat.le_self_pow (by omega) (q i))
        omega
      have hP_le_qpow : P_d ≤ ∏ i : Fin k, (q i) ^ d :=
        (Nat.le_of_dvd hprod_sub_pos hP_dvd).trans
          (Finset.prod_le_prod fun i _ ↦ Nat.sub_le ((q i) ^ d) 1)
      have hlog_bound1 : Real.log (P_d : ℝ) ≤ (d : ℝ) * ∑ i : Fin k, Real.log (q i : ℝ) := by
        calc
          Real.log (P_d : ℝ) ≤ Real.log ((∏ i : Fin k, (q i) ^ d : ℕ) : ℝ) :=
            Real.log_le_log hP_posR (by exact_mod_cast hP_le_qpow)
          _ = ∑ i : Fin k, Real.log (((q i) ^ d : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun i _ ↦
              Nat.cast_ne_zero.mpr (pow_ne_zero d (hq i).1.ne_zero)]
          _ = ∑ i : Fin k, (d : ℝ) * Real.log (q i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Nat.cast_pow, Real.log_pow]
          _ = (d : ℝ) * ∑ i : Fin k, Real.log (q i : ℝ) := (Finset.mul_sum ..).symm
      -- Bound 2: `r ↦ (r - 1) / d` injects `T d` into `Icc 1 (Y / d)`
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
      have hlog_bound2 : Real.log (P_d : ℝ) ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) := by
        calc
          Real.log (P_d : ℝ) ≤ Real.log ((Y ^ (T d).card : ℕ) : ℝ) :=
            Real.log_le_log hP_posR (by exact_mod_cast hP_le_Ypow)
          _ = ((T d).card : ℝ) * Real.log (Y : ℝ) := by rw [Nat.cast_pow, Real.log_pow]
          _ ≤ ((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ) :=
            mul_le_mul_of_nonneg_right hcard_real hlogY_nn
      have hsq : Real.log (P_d : ℝ) ^ 2 ≤
          (∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ) := by
        calc
          Real.log (P_d : ℝ) ^ 2 = Real.log (P_d : ℝ) * Real.log (P_d : ℝ) := sq _
          _ ≤ ((d : ℝ) * ∑ i : Fin k, Real.log (q i : ℝ)) * (((Y : ℝ) / (d : ℝ)) * Real.log (Y : ℝ)) :=
            mul_le_mul hlog_bound1 hlog_bound2 hlogP_nn
              (mul_nonneg (Nat.cast_nonneg d) hsum_logq_nn)
          _ = (∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ) := by
            field_simp [hd_posR.ne']
      rw [← Real.sqrt_sq hlogP_nn]
      exact Real.sqrt_le_sqrt hsq
  have hlog_good : Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ) ≤
      (L.divisors.card : ℝ) *
        Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) := by
    calc
      Real.log ((∏ r ∈ S_good, r : ℕ) : ℝ)
          ≤ Real.log ((∏ d ∈ L.divisors, ∏ r ∈ T d, r : ℕ) : ℝ) :=
            Real.log_le_log (Nat.cast_pos.mpr hgood_pos) (by exact_mod_cast hgood_le_prod)
      _ = ∑ d ∈ L.divisors, Real.log ((∏ r ∈ T d, r : ℕ) : ℝ) := by
            rw [Nat.cast_prod, Real.log_prod fun d _ ↦ Nat.cast_ne_zero.mpr (hbucket_pos d).ne']
      _ ≤ ∑ _d ∈ L.divisors,
            Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) :=
            Finset.sum_le_sum hbucket_bound
      _ = (L.divisors.card : ℝ) *
            Real.sqrt ((∑ i : Fin k, Real.log (q i : ℝ)) * (Y : ℝ) * Real.log (Y : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hrad_split, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hbad_pos.ne')
    (Nat.cast_ne_zero.mpr hgood_pos.ne')]
  linarith

/-! ### Block 4 — Zero-`Poly` Frequent-Exponent `1 / √k` Cap -/

/-- **Zero-`Poly` frequent-exponent cap under `JointRadicalBoundStmt`**:
for every `k ≥ 1` and `α ∈ (0, 1]`, there exist `M : ℕ` and `C₀ > 0` such that for every odd
perfect number `n` and every `L ≥ 2`, if at least `M` prime factors `q ∣ n` satisfy
`α * log P₁(n) ≤ log q` and `v_q(n) + 1 = L`, then
`L ≤ C₀ + 2 * τ(L) * √(P₁(n) / (k * α))`. -/
theorem opn_frequent_exponent_cap_of_jointRadicalBound
    (hJR : JointRadicalBoundStmt) {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≤ 1) :
    ∃ M : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        ∀ L : ℕ, 2 ≤ L →
          M ≤ (n.primeFactors.filter (fun q : ℕ ↦
            α * Real.log (nthLargestPrimeFactor n 1 : ℝ) ≤ Real.log (q : ℝ) ∧
            n.factorization q + 1 = L)).card →
          (L : ℝ) ≤ C₀ + 2 * (L.divisors.card : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) / ((k : ℝ) * α)) := by
  classical
  obtain ⟨P, C, hP, hC_pos, hbound⟩ := hJR k ((1 : ℝ) / 4) (by norm_num)
  let M : ℕ := P.totalDegree + k
  let C₀ : ℝ := 2 * (max 0 (Real.log C) + 2 + Real.log 4)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC₀_pos : 0 < C₀ := by
    have : 0 ≤ max 0 (Real.log C) := le_max_left _ _
    dsimp only [C₀]
    linarith
  refine ⟨M, C₀, hC₀_pos, fun n hodd hperf L hL hcard ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, hY3, hq_props⟩ := opn_smooth_props_jrctw hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  set S := n.primeFactors.filter (fun q : ℕ ↦ α * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L)
  let φ : ℕ → ℚ := fun q ↦ (1 : ℚ) / ((q ^ L : ℕ) : ℚ)
  have hφ_inj : Set.InjOn φ (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    have hq₁_pos : 0 < q₁ := (hq_props q₁ (Finset.mem_filter.mp hq₁).1).1.pos
    have hq₂_pos : 0 < q₂ := (hq_props q₂ (Finset.mem_filter.mp hq₂).1).1.pos
    have hne₁ : ((q₁ ^ L : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero L hq₁_pos.ne')
    have hne₂ : ((q₂ ^ L : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero L hq₂_pos.ne')
    have hqeq : ((q₁ ^ L : ℕ) : ℚ) = ((q₂ ^ L : ℕ) : ℚ) := by
      dsimp only [φ] at heq
      rw [one_div, one_div, inv_inj] at heq
      exact heq
    have hpow_eq : q₁ ^ L = q₂ ^ L := by exact_mod_cast hqeq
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
  have hq_inj : Function.Injective q := by
    intro i j hij
    exact hx_inj (by rw [← hq_φ i, ← hq_φ j, hij])
  have hq_all : ∀ i : Fin k, (q i).Prime ∧ 3 ≤ q i ∧ q i ≤ Y_nat ∧
      α * Real.log Y ≤ Real.log (q i : ℝ) ∧ n.factorization (q i) = L - 1 ∧
      ∀ r ∈ (σ 1 ((q i) ^ (L - 1))).primeFactors, r ≤ Y_nat := by
    intro i
    obtain ⟨hmem_n, hlog_i, hL_i⟩ := Finset.mem_filter.mp (hq_memS i)
    obtain ⟨hpr, h3, _, _, hleY, hSm⟩ := hq_props (q i) hmem_n
    have heq : n.factorization (q i) = L - 1 := by omega
    refine ⟨hpr, h3, hleY, hlog_i, heq, ?_⟩
    rwa [← heq]
  -- Apply `JointRadicalBoundStmt` to `a i = 1`, `b i = (q i - 1) * σ 1 ((q i) ^ (L - 1))`, `c i = (q i) ^ L`
  let a_fn : Fin k → ℕ := fun _ ↦ 1
  let b_fn : Fin k → ℕ := fun i ↦ (q i - 1) * σ 1 ((q i) ^ (L - 1))
  let c_fn : Fin k → ℕ := fun i ↦ (q i) ^ L
  have habc_i : ∀ i : Fin k, 0 < b_fn i ∧ 1 + b_fn i = c_fn i := by
    intro i
    have h := component_abc_rad_le_jrctw (e := L - 1) (hq_all i).1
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
  -- Bound the joint radical on the RHS
  have hprod_split :
      ∏ i : Fin k, a_fn i * b_fn i * c_fn i =
        (∏ i : Fin k, ((q i - 1) * (q i) ^ L)) * ∏ i : Fin k, σ 1 ((q i) ^ (L - 1)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [a_fn, b_fn, c_fn]
    ring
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
              radical_prod_le_jrctw Finset.univ _ fun i _ ↦ hfac1_ne0 i
        _ ≤ ∏ i : Fin k, (q i) ^ 2 := by
              refine Finset.prod_le_prod fun i _ ↦ ?_
              have hq1_pos : 0 < q i - 1 := by have := (hq_all i).2.1; omega
              have hr1 := radical_mul_le hq1_pos.ne' (pow_ne_zero L (hq_all i).1.ne_zero)
              have hr2 : radical (q i - 1) ≤ q i :=
                (Nat.le_of_dvd hq1_pos (radical_dvd_self hq1_pos.ne').1).trans (Nat.sub_le _ 1)
              have hr3 : radical ((q i) ^ L) = q i := by
                unfold radical
                rw [Nat.primeFactors_prime_pow (by omega : L ≠ 0) (hq_all i).1, Finset.prod_singleton]
              rw [hr3] at hr1
              rw [sq]
              exact hr1.trans (Nat.mul_le_mul_right _ hr2)
    exact h1.trans (Nat.mul_le_mul_right _ h2)
  -- Take `Real.log` of the joint-radical inequality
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
            exact (lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hq3)).le
  have hSlog_pos : 0 < Slog := by linarith
  have hprod_c_pos : (0 : ℝ) < ∏ i : Fin k, (c_fn i : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (pow_pos (hq_all i).1.pos L)
  have hrad_σ_pos : (0 : ℝ) < (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ) :=
    Nat.cast_pos.mpr (radical_dvd_self (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hσ_ne0 i)).2
  have hq2_prod_pos : (0 : ℝ) < ∏ i : Fin k, ((q i : ℝ) ^ 2) :=
    Finset.prod_pos fun i _ ↦ pow_pos (Nat.cast_pos.mpr (hq_all i).1.pos) 2
  have hjr_le : (∏ i : Fin k, (c_fn i : ℝ)) ^ (1 - (1 : ℝ) / 4) ≤
      C * ((∏ i : Fin k, ((q i : ℝ) ^ 2)) * (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ)) := by
    have hcast : (radical (∏ i : Fin k, a_fn i * b_fn i * c_fn i) : ℝ) ≤
        (∏ i : Fin k, ((q i : ℝ) ^ 2)) * (radical (∏ i : Fin k, σ 1 ((q i) ^ (L - 1))) : ℝ) := by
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
    have hcongr : ∑ i : Fin k, Real.log (c_fn i : ℝ) = ∑ i : Fin k, (L : ℝ) * Real.log (q i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [c_fn]; rw [Nat.cast_pow, Real.log_pow]
    rw [hcongr, ← Finset.mul_sum]
  have hq2_log : ∑ i : Fin k, Real.log ((q i : ℝ) ^ 2) = 2 * Slog := by
    have hcongr : ∑ i : Fin k, Real.log ((q i : ℝ) ^ 2) = ∑ i : Fin k, 2 * Real.log (q i : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.log_pow]; push_cast; ring
    rw [hcongr, ← Finset.mul_sum]
  rw [hLHS_log, hq2_log] at hlog_jr
  have hsplit := log_radical_prod_sigma_same_L_le_order_split hk hq_inj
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
  have htau_term : (L.divisors.card : ℝ) * Real.sqrt (Slog * Y * Real.log Y) ≤
      ((L.divisors.card : ℝ) * Real.sqrt (Y / ((k : ℝ) * α))) * Slog := by
    have h := mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg L.divisors.card)
    linarith
  have hmul_Slog : (1 / 2) * (L : ℝ) * Slog ≤
      (max 0 (Real.log C) + 2 + Real.log 4 +
        (L.divisors.card : ℝ) * Real.sqrt (Y / ((k : ℝ) * α))) * Slog := by
    dsimp only [Y, Slog] at hsplit htau_term hlog_jr ⊢
    linarith
  have hdiv_Slog := le_of_mul_le_mul_right hmul_Slog hSlog_pos
  dsimp only [C₀, Y] at hdiv_Slog ⊢
  linarith

/-! ### Private Baseline Exponent Bound from `abc_one_of_jointRadicalBound` (`_jrctw`) -/

private theorem opn_baseline_exp_bound_of_jointRadical_jrctw (hJR : JointRadicalBoundStmt) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
          A₁ * Real.log (q : ℝ) +
            3 * ((n.factorization q + 1).divisors.card : ℝ) *
              Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
                Real.log (nthLargestPrimeFactor n 1 : ℝ) * Real.log (q : ℝ)) ∧
        ((n.factorization q + 1 : ℕ) : ℝ) ≤
          A₁ + 3 * ((n.factorization q + 1).divisors.card : ℝ) *
            Real.sqrt ((nthLargestPrimeFactor n 1 : ℝ) *
              Real.log (nthLargestPrimeFactor n 1 : ℝ)) := by
  obtain ⟨K₀, hK₀_pos, habc1⟩ := abc_one_of_jointRadicalBound hJR
  have hlog3_pos : 0 < Real.log 3 := lt_trans zero_lt_one one_lt_log_three_jrctw
  let A₁ : ℝ := 2 * (max 0 (Real.log K₀) + 3 + (3 / 2) * Real.log 3)
  have hA₁_pos : 0 < A₁ := by
    have : 0 ≤ max 0 (Real.log K₀) := le_max_left _ _
    dsimp only [A₁]
    linarith
  refine ⟨A₁, hA₁_pos, fun n hodd hperf q hq ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, hY3, hq_props⟩ := opn_smooth_props_jrctw hodd hperf
  obtain ⟨hq_pr, hq3, _, he1, hq_le_Y, hSmooth⟩ := hq_props q hq
  set e : ℕ := n.factorization q
  set L : ℕ := e + 1
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hlogq_gt1 : 1 < Real.log (q : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hqR3)
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_trans zero_lt_one hlogq_gt1
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hYR3))
  obtain ⟨hb_pos, hadd, hrad_le⟩ := component_abc_rad_le_jrctw (e := e) hq_pr
  have habc := habc1 ((q - 1) * σ 1 (q ^ e)) (q ^ L) hb_pos hadd
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    unfold radical
    exact Nat.cast_pos.mpr (Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos)
  have hrad_leR : (radical (((q - 1) * σ 1 (q ^ e)) * q ^ L) : ℝ) ≤
      (q : ℝ) ^ 2 * (radical (σ 1 (q ^ (L - 1))) : ℝ) := by
    have : L - 1 = e := by omega
    rw [this]
    exact_mod_cast hrad_le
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
  have hsplit := log_radical_sigma_prime_pow_le_order_split hq_pr hq3 hL2 hq_le_Y hSmooth'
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
  have hpart1 : (L : ℝ) * Real.log (q : ℝ) ≤
      A₁ * Real.log (q : ℝ) +
        3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) := by
    dsimp only [A₁, Y] at hsplit ⊢
    linarith
  have hsqrt_q_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
      Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ) := by
    rw [Real.sqrt_mul (mul_nonneg hY_pos.le hlogY_pos.le)]
    have hsq : Real.sqrt (Real.log (q : ℝ)) ≤ Real.log (q : ℝ) :=
      (Real.sqrt_le_left hlogq_pos.le).mpr
        (by rw [sq]; exact le_mul_of_one_le_right hlogq_pos.le hlogq_gt1.le)
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hpart2 : (L : ℝ) ≤ A₁ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
    have hmul : (L : ℝ) * Real.log (q : ℝ) ≤
        (A₁ + 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) * Real.log (q : ℝ) := by
      have htau_nn : (0 : ℝ) ≤ (L.divisors.card : ℝ) := Nat.cast_nonneg _
      have h3 : 3 * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
          3 * (L.divisors.card : ℝ) * (Real.sqrt (Y * Real.log Y) * Real.log (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hsqrt_q_le (by positivity)
      linarith
    exact le_of_mul_le_mul_right hmul hlogq_pos
  exact ⟨hpart1, hpart2⟩

/-! ### Block 5 — Killing Critical `θ = 2 / 3` Model M2 for ALL `c > 0` (ZERO GRH!) -/

/-- **Little-`o(Y^{3/2})` logarithmic bound for bounded-`τ` OPNs under `JointRadicalBoundStmt`**:
for every `T₀ ≥ 1` and every `ε > 0`, there exists `Y₀ : ℕ` such that every odd perfect number `n`
with `Y₀ ≤ P₁(n)` and `∀ q ∈ n.primeFactors, τ(v_q(n) + 1) ≤ T₀` satisfies
`log n ≤ ε * P₁(n) ^ (3 / 2)` (ZERO GRH, ZERO `Poly = 0`!). -/
theorem opn_bounded_tau_log_little_o_three_halves_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (_hT₀ : 1 ≤ T₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n →
      Y₀ ≤ nthLargestPrimeFactor n 1 →
      (∀ q ∈ n.primeFactors, (n.factorization q + 1).divisors.card ≤ T₀) →
      Real.log (n : ℝ) ≤ ε * (nthLargestPrimeFactor n 1 : ℝ) ^ ((3 : ℝ) / 2) := by
  classical
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_of_jointRadical_jrctw hJR
  let k : ℕ := Nat.ceil ((128 * (T₀ : ℝ) / ε) ^ 2) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨M, C₀, hC₀_pos, hfreq⟩ :=
    opn_frequent_exponent_cap_of_jointRadicalBound hJR hk1 (α := (1 : ℝ) / 4) (by norm_num) (by norm_num)
  let B₀ : ℝ := A₁ + 3 * (T₀ : ℝ)
  have hB₀_pos : 0 < B₀ := by positivity
  let Y₁ : ℕ := Nat.ceil ((256 * B₀ / ε) ^ 2) + 1
  let Y₂ : ℕ := Nat.ceil ((256 * (M : ℝ) * B₀ ^ 2 / ε) ^ 4) + 1
  let Y₃ : ℕ := Nat.ceil ((32 * C₀ / ε) ^ 2) + 1
  let Y₀ : ℕ := max 3 (max Y₁ (max Y₂ Y₃))
  refine ⟨Y₀, fun n hodd hperf hY₀ hTau ↦ ?_⟩
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, _, hY3, hq_props⟩ := opn_smooth_props_jrctw hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  have hlogY_le_8 : Real.log Y ≤ 8 * Y ^ ((1 : ℝ) / 8) := by
    have h := log_le_inv_mul_rpow_jrctw hY_pos (by norm_num : (0 : ℝ) < 1 / 8)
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
    have h2 := (hbase n hodd hperf q hq).2
    have htau_q : ((n.factorization q + 1).divisors.card : ℝ) ≤ (T₀ : ℝ) := by
      exact_mod_cast hTau q hq
    have hA_mul : A₁ ≤ A₁ * Real.sqrt (Y * Real.log Y) :=
      le_mul_of_one_le_right hA₁_pos.le hsqrt_YlogY_ge1
    have hT_mul : 3 * ((n.factorization q + 1).divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) ≤
        3 * (T₀ : ℝ) * Real.sqrt (Y * Real.log Y) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htau_q (by norm_num)) (Real.sqrt_nonneg _)
    dsimp only [L_max, B₀, Y] at hA_mul hT_mul ⊢
    linarith
  -- Split `n.primeFactors` into Small (`log q < (1/4) log Y`), Rare Big, and Frequent Big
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
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.2.1)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLmax_pos.le
      _ = (S_small.card : ℝ) * (L_max * Real.log Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2)) := by
            have h1 : L_max * Real.log Y ≤ B₀ * (Y ^ ((1 : ℝ) / 2) * (Real.log Y) ^ 2) := by
              dsimp only [L_max]; nlinarith
            exact mul_le_mul hcard_le h1 (by positivity) (Real.rpow_nonneg hY_pos.le _)
      _ ≤ Y ^ ((1 : ℝ) / 4) * (B₀ * (Y ^ ((1 : ℝ) / 2) * (64 * Y ^ ((1 : ℝ) / 4)))) := by
            have h1 := mul_le_mul_of_nonneg_left hlogY_sq_le (Real.rpow_nonneg hY_pos.le ((1 : ℝ) / 2))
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
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.2.1)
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
        obtain ⟨hq_pr, _, _, _, hq_le_Y, _⟩ := hq_props q hqm
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y⟩, hq_pr⟩
      calc
        (S_freq.card : ℝ) ≤ (((Finset.Icc 1 Y_nat).filter Nat.Prime).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        _ ≤ 8 * Y / Real.log Y := primeCounting_le_eight_mul_div_log_jrctw (by omega)
    have hterm_freq : ∀ q ∈ S_freq,
        (n.factorization q : ℝ) ≤ C₀ + (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
      intro q hq
      obtain ⟨hq_big, hM_card⟩ := Finset.mem_filter.mp hq
      have hqm := (Finset.mem_filter.mp hq_big).1
      set L := n.factorization q + 1
      have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.2.1; omega
      have hfilt_eq : S_big.filter (fun r : ℕ ↦ n.factorization r + 1 = L) =
          n.primeFactors.filter (fun r : ℕ ↦ (1 / 4) * Real.log Y ≤ Real.log (r : ℝ) ∧ n.factorization r + 1 = L) := by
        ext r
        simp only [S_big, Finset.mem_filter, and_assoc]
      rw [hfilt_eq] at hM_card
      have hcap := hfreq n hodd hperf L hL2 hM_card
      have htau_q : (L.divisors.card : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hTau q hqm
      have hsqrt_eq : Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 4))) =
          (2 / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [show Y / ((k : ℝ) * ((1 : ℝ) / 4)) = (4 / (k : ℝ)) * Y by field_simp [hk_pos.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_div (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have h1 : (n.factorization q : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_succ _
      have h2 : 2 * (L.divisors.card : ℝ) * Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 4))) ≤
          (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by
        rw [hsqrt_eq]
        calc
          2 * (L.divisors.card : ℝ) * ((2 / Real.sqrt (k : ℝ)) * Real.sqrt Y)
              ≤ 2 * (T₀ : ℝ) * ((2 / Real.sqrt (k : ℝ)) * Real.sqrt Y) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left htau_q (by norm_num)) (by positivity)
          _ = (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y := by ring
      dsimp only [Y] at hcap h2 ⊢
      linarith
    have hk_ge : (128 * (T₀ : ℝ) / ε) ^ 2 ≤ (k : ℝ) := by
      have h1 : (128 * (T₀ : ℝ) / ε) ^ 2 ≤ (Nat.ceil ((128 * (T₀ : ℝ) / ε) ^ 2) : ℝ) := Nat.le_ceil _
      dsimp only [k]
      push_cast
      linarith
    have hsqrtk_ge : 128 * (T₀ : ℝ) / ε ≤ Real.sqrt (k : ℝ) :=
      (Real.le_sqrt (by positivity) (Nat.cast_nonneg k)).mpr hk_ge
    have h32_le : 32 * (T₀ : ℝ) / Real.sqrt (k : ℝ) ≤ ε / 4 := by
      have hsqrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      rw [div_le_iff₀ hsqrtk_pos]
      have h1 := mul_le_mul_of_nonneg_left hsqrtk_ge (by positivity : (0 : ℝ) ≤ ε / 4)
      have h2 : (ε / 4) * (128 * (T₀ : ℝ) / ε) = 32 * (T₀ : ℝ) := by field_simp [hε.ne']; ring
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
        rw [Real.sqrt_eq_rpow, show Y ^ ((1 : ℝ) / 2) * Y = Y ^ ((1 : ℝ) / 2) * Y ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hY_pos]
        congr 1; norm_num
      calc
        8 * C₀ * Y ≤ ((ε / 4) * Real.sqrt Y) * Y := mul_le_mul_of_nonneg_right h1 hY_pos.le
        _ = (ε / 4) * (Real.sqrt Y * Y) := mul_assoc _ _ _
        _ = (ε / 4) * Y ^ ((3 : ℝ) / 2) := by rw [hY32]
    have hYsqrtY : Y * Real.sqrt Y = Y ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, show Y * Y ^ ((1 : ℝ) / 2) = Y ^ (1 : ℝ) * Y ^ ((1 : ℝ) / 2) by
        rw [Real.rpow_one], ← Real.rpow_add hY_pos]
      congr 1; norm_num
    calc
      ∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ S_freq, ((C₀ + (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
            have hq_pr := (hq_props q hqm).1
            have h2 : Real.log (q : ℝ) ≤ Real.log Y :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (show (q : ℝ) ≤ Y by dsimp only [Y]; exact_mod_cast (hq_props q hqm).2.2.2.2.1)
            exact mul_le_mul (hterm_freq q hq) h2
              (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) (by positivity)
      _ = (S_freq.card : ℝ) * ((C₀ + (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * Y / Real.log Y) * ((C₀ + (4 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Real.sqrt Y) * Real.log Y) :=
            mul_le_mul_of_nonneg_right hcard_freq (by positivity)
      _ = 8 * C₀ * Y + (32 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * (Y * Real.sqrt Y) := by
            field_simp [hlogY_pos.ne']; ring
      _ = 8 * C₀ * Y + (32 * (T₀ : ℝ) / Real.sqrt (k : ℝ)) * Y ^ ((3 : ℝ) / 2) := by
            rw [hYsqrtY]
      _ ≤ (ε / 4) * Y ^ ((3 : ℝ) / 2) + (ε / 4) * Y ^ ((3 : ℝ) / 2) :=
            add_le_add h8C₀_le (mul_le_mul_of_nonneg_right h32_le (Real.rpow_nonneg hY_pos.le _))
      _ = (ε / 2) * Y ^ ((3 : ℝ) / 2) := by ring
  -- Recombine `n.primeFactors = S_small ∪ (S_rare ∪ S_freq)`
  have hsum_all :
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ) =
        (∑ q ∈ S_small, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_rare, (n.factorization q : ℝ) * Real.log (q : ℝ)) +
        (∑ q ∈ S_freq, (n.factorization q : ℝ) * Real.log (q : ℝ)) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun q : ℕ ↦ Real.log (q : ℝ) < (1 / 4) * Real.log Y)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hbig_eq : n.primeFactors.filter (fun q : ℕ ↦ ¬ Real.log (q : ℝ) < (1 / 4) * Real.log Y) = S_big := by
      ext q; simp only [S_big, Finset.mem_filter, not_lt]
    have h2 := (Finset.sum_filter_add_sum_filter_not S_big
      (fun q ↦ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M)
      (fun q ↦ (n.factorization q : ℝ) * Real.log (q : ℝ))).symm
    have hfreq_eq : S_big.filter (fun q ↦ ¬ (S_big.filter (fun r ↦ n.factorization r + 1 = n.factorization q + 1)).card < M) =
        S_freq := by
      ext q; simp only [S_freq, Finset.mem_filter, not_lt]
    rw [h1, hbig_eq, h2, hfreq_eq, add_assoc]
  rw [opn_log_eq_sum_factorization hperf, hsum_all]
  linarith

/-- **Killing the critical `θ = 2/3` boundary for bounded-`τ` Model M2 (ALL `c > 0`, ZERO GRH!)**:
under `JointRadicalBoundStmt` alone, for every `T₀ ≥ 1` and every `c > 0`, only finitely many odd
perfect numbers satisfy `∀ q ∈ n.primeFactors, τ(v_q(n) + 1) ≤ T₀` and
`P₁(n) ≤ c * (log n) ^ (2 / 3)`. -/
theorem finite_bounded_tau_critical_two_thirds_opn_of_jointRadical
    (hJR : JointRadicalBoundStmt) (T₀ : ℕ) (hT₀ : 1 ≤ T₀) {c : ℝ} (hc : 0 < c) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (∀ q ∈ n.primeFactors, (n.factorization q + 1).divisors.card ≤ T₀) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ c * (Real.log (n : ℝ)) ^ ((2 : ℝ) / 3)}.Finite := by
  let ε : ℝ := 1 / (2 * c ^ ((3 : ℝ) / 2))
  have hε : 0 < ε := by positivity
  obtain ⟨Y₀, hY₀_bound⟩ := opn_bounded_tau_log_little_o_three_halves_of_jointRadical hJR T₀ hT₀ hε
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_of_jointRadical_jrctw hJR
  let Y_cap : ℕ := max 3 Y₀
  let L_cap : ℝ := A₁ + 3 * (T₀ : ℝ) * Real.sqrt ((Y_cap : ℝ) * Real.log (Y_cap : ℝ))
  let B : ℝ := Real.exp ((Y_cap : ℝ) * L_cap * Real.log (Y_cap : ℝ))
  refine (Set.finite_lt_nat (Nat.ceil B + 1)).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hTau, hP1_le⟩
  obtain ⟨hn3, _, hY3, hq_props⟩ := opn_smooth_props_jrctw hodd hperf
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    lt_trans zero_lt_one
      (lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) (by exact_mod_cast hn3)))
  -- First rule out `Y₀ ≤ Y_nat` via the `ε`-small `Y^(3/2)` bound
  have hY_lt : Y_nat < Y₀ := by
    by_contra hge
    push Not at hge
    have hlog_le := hY₀_bound n hodd hperf hge hTau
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
  -- Now `Y_nat ≤ Y_cap`, so `log n` is explicitly bounded by `Y_cap * L_cap * log Y_cap`
  have hY_le_cap : Y_nat ≤ Y_cap := le_trans hY_lt.le (le_max_right 3 Y₀)
  have hYR_le_cap : Y ≤ (Y_cap : ℝ) := by dsimp only [Y]; exact_mod_cast hY_le_cap
  have hY_pos : 0 < Y := Nat.cast_pos.mpr (by omega)
  have hYcap_pos : (0 : ℝ) < (Y_cap : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogY_le_cap : Real.log Y ≤ Real.log (Y_cap : ℝ) := Real.log_le_log hY_pos hYR_le_cap
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by dsimp only [Y]; exact_mod_cast (show 1 ≤ Y_nat by omega))
  have hlogYcap_nn : 0 ≤ Real.log (Y_cap : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y_cap by omega))
  have hLcap_nn : 0 ≤ L_cap := by positivity
  have hcard_le_cap : (n.primeFactors.card : ℝ) ≤ (Y_cap : ℝ) := by
    have hsub : n.primeFactors ⊆ Finset.Icc 1 Y_cap := by
      intro q hq
      obtain ⟨hq_pr, _, _, _, hq_le_Y, _⟩ := hq_props q hq
      exact Finset.mem_Icc.mpr ⟨hq_pr.one_le, hq_le_Y.trans hY_le_cap⟩
    have hnat : n.primeFactors.card ≤ Y_cap := by
      calc
        n.primeFactors.card ≤ (Finset.Icc 1 Y_cap).card := Finset.card_le_card hsub
        _ = Y_cap := by rw [Nat.card_Icc]; omega
    exact_mod_cast hnat
  have hlogn_le : Real.log (n : ℝ) ≤ (Y_cap : ℝ) * L_cap * Real.log (Y_cap : ℝ) := by
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ _q ∈ n.primeFactors, (L_cap * Real.log (Y_cap : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_pr := (hq_props q hq).1
            have hbase_q := (hbase n hodd hperf q hq).2
            have htau_q : ((n.factorization q + 1).divisors.card : ℝ) ≤ (T₀ : ℝ) := by
              exact_mod_cast hTau q hq
            have hsqrt_le : Real.sqrt (Y * Real.log Y) ≤ Real.sqrt ((Y_cap : ℝ) * Real.log (Y_cap : ℝ)) :=
              Real.sqrt_le_sqrt (mul_le_mul hYR_le_cap hlogY_le_cap hlogY_nn hYcap_pos.le)
            have h1 : (n.factorization q : ℝ) ≤ L_cap := by
              have hsucc : (n.factorization q : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_succ _
              have hprod : 3 * ((n.factorization q + 1).divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) ≤
                  3 * (T₀ : ℝ) * Real.sqrt ((Y_cap : ℝ) * Real.log (Y_cap : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left htau_q (by norm_num)) hsqrt_le
                  (Real.sqrt_nonneg _) (by positivity)
              dsimp only [L_cap, Y] at hprod ⊢
              linarith
            have h2 : Real.log (q : ℝ) ≤ Real.log (Y_cap : ℝ) :=
              Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos)
                (by exact_mod_cast (hq_props q hq).2.2.2.2.1.trans hY_le_cap)
            exact mul_le_mul h1 h2 (Real.log_nonneg (by exact_mod_cast hq_pr.one_le)) hLcap_nn
      _ = (n.primeFactors.card : ℝ) * (L_cap * Real.log (Y_cap : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y_cap : ℝ) * (L_cap * Real.log (Y_cap : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le_cap (mul_nonneg hLcap_nn hlogYcap_nn)
      _ = (Y_cap : ℝ) * L_cap * Real.log (Y_cap : ℝ) := by ring
  have hn_le_B : (n : ℝ) ≤ B := by
    have h := Real.exp_le_exp.mpr hlogn_le
    rwa [Real.exp_log hn_pos] at h
  change n < Nat.ceil B + 1
  have hlt : (n : ℝ) < ((Nat.ceil B + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil B]
  exact_mod_cast hlt

/-! ### Block 6 — Crushing `p₁`-Rough Exponents at Exact Quadratic Spread `D = 2` (ZERO GRH!) -/

open Classical in
/-- **Crushing `p₁`-rough exponents at exact quadratic spread `D = 2` under `JointRadicalBoundStmt`**:
for every `C > 0`, there exist `P₀ : ℕ` and `C' > 0` such that every odd perfect number `n` with
`P₀ ≤ n.minFac` and `P₁(n) ≤ C * n.minFac ^ 2` satisfies, for
`H := {q ∈ n.primeFactors : ∀ r.Prime, r < n.minFac → ¬ r ∣ v_q(n) + 1}`:
- `|H| ≤ C' * p₁ / log p₁`;
- `∑_{q ∈ H} 1 / q ≤ C' / log p₁` (ZERO GRH, ALL `C > 0`!). -/
theorem opn_quad_spread_p1_rough_card_and_recip_of_jointRadical
    (hJR : JointRadicalBoundStmt) {C : ℝ} (hC : 0 < C) :
    ∃ P₀ : ℕ, ∃ C' : ℝ, 0 < C' ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n →
        P₀ ≤ n.minFac →
        (nthLargestPrimeFactor n 1 : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 →
        let H := n.primeFactors.filter (fun q ↦
          ∀ r : ℕ, r.Prime → r < n.minFac → ¬ (r ∣ n.factorization q + 1))
        (H.card : ℝ) ≤ C' * (n.minFac : ℝ) / Real.log (n.minFac : ℝ) ∧
        ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ C' / Real.log (n.minFac : ℝ) := by
  classical
  obtain ⟨A₁, hA₁_pos, hbase⟩ := opn_baseline_exp_bound_of_jointRadical_jrctw hJR
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / 8) (by norm_num)
  -- Crude sub-`3/4` exponent constant `C_crude` from `abc_one` + `τ(L) ≤ Cτ * L^(1/8)`
  let B_crude : ℝ := (A₁ + 3) * Cτ * 2
  have hBcrude_pos : 0 < B_crude := by positivity
  let C_crude : ℝ := B_crude ^ ((8 : ℝ) / 7)
  have hCcrude_pos : 0 < C_crude := Real.rpow_pos_of_pos hBcrude_pos _
  -- Frequent-exponent cap at `α = 1 / 3` and `k` large enough to beat `p₁`
  let k : ℕ := Nat.ceil (192 * C) + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨M, C₀, hC₀_pos, hfreq⟩ :=
    opn_frequent_exponent_cap_of_jointRadicalBound hJR hk1 (α := (1 : ℝ) / 3) (by norm_num) (by norm_num)
  let M' : ℕ := max 1 M
  let B₁ : ℕ := Nat.ceil (A₁ + 6 * Real.sqrt (3 * C)) + 1
  have hB₁_ge1 : 1 ≤ B₁ := Nat.le_add_left 1 _
  let P₁ : ℕ := Nat.ceil ((C_crude * C ^ ((3 : ℝ) / 4)) ^ 2) + 1
  let P₂ : ℕ := Nat.ceil C + 1
  let P₃ : ℕ := Nat.ceil (2 * C₀) + 1
  let P₀ : ℕ := max 3 (max P₁ (max P₂ P₃))
  let C' : ℝ := 8 * (M' : ℝ) * (B₁ : ℝ)
  have hC'_pos : 0 < C' := by
    have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.one_pos (le_max_left 1 M))
    have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨P₀, C', hC'_pos, fun n hodd hperf hP₀ hspread ↦ ?_⟩
  dsimp only
  set p₁ : ℕ := n.minFac
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  set H := n.primeFactors.filter (fun q ↦
    ∀ r : ℕ, r.Prime → r < p₁ → ¬ (r ∣ n.factorization q + 1))
  obtain ⟨_, hp₁3, hY3, hq_props⟩ := opn_smooth_props_jrctw hodd hperf
  have hp₁R3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁3
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := by linarith
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) :=
    lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hp₁R3))
  have hlogY_gt1 : 1 < Real.log Y :=
    lt_of_lt_of_le one_lt_log_three_jrctw (Real.log_le_log (by norm_num) hYR3)
  have hlogY_pos : 0 < Real.log Y := lt_trans zero_lt_one hlogY_gt1
  have hsqrt_YlogY_ge1 : 1 ≤ Real.sqrt (Y * Real.log Y) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le (by linarith) hlogY_gt1.le)
  -- Step 1: every `q ∈ n.primeFactors` satisfies `L ≤ C_crude * Y ^ (3 / 4)`
  have hcrude_L : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) ≤ C_crude * Y ^ ((3 : ℝ) / 4) := by
    intro q hq
    set L : ℕ := n.factorization q + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
    have h2 := (hbase n hodd hperf q hq).2
    have htau_ge1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
      have : 1 ≤ L.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      exact_mod_cast this
    have hL_prod : (L : ℝ) ≤ (A₁ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := by
      have h1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) :=
        one_le_mul_of_one_le_of_one_le htau_ge1 hsqrt_YlogY_ge1
      have hA_mul : A₁ ≤ A₁ * ((L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y)) :=
        le_mul_of_one_le_right hA₁_pos.le h1
      dsimp only [Y] at h1 hA_mul ⊢
      linarith
    have hsqrt_bound : Real.sqrt (Y * Real.log Y) ≤ 2 * Y ^ ((5 : ℝ) / 8) := by
      have hlog_le : Real.log Y ≤ 4 * Y ^ ((1 : ℝ) / 4) := by
        have h := log_le_inv_mul_rpow_jrctw hY_pos (by norm_num : (0 : ℝ) < 1 / 4)
        simpa only [one_div, inv_inv] using h
      have hsr : Real.sqrt (Real.log Y) ≤ 2 * Y ^ ((1 : ℝ) / 8) := by
        calc
          Real.sqrt (Real.log Y) ≤ Real.sqrt (4 * Y ^ ((1 : ℝ) / 4)) := Real.sqrt_le_sqrt hlog_le
          _ = Real.sqrt 4 * Real.sqrt (Y ^ ((1 : ℝ) / 4)) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Y ^ ((1 : ℝ) / 8) := by
                rw [show Real.sqrt 4 = 2 by
                    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
                  Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le]
                norm_num
      calc
        Real.sqrt (Y * Real.log Y) = Real.sqrt Y * Real.sqrt (Real.log Y) :=
          Real.sqrt_mul hY_pos.le _
        _ ≤ Real.sqrt Y * (2 * Y ^ ((1 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hsr (Real.sqrt_nonneg _)
        _ = 2 * (Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 8)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = 2 * Y ^ ((5 : ℝ) / 8) := by rw [← Real.rpow_add hY_pos]; norm_num
    have hL_ineq : (L : ℝ) ≤ B_crude * Y ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by
      have htau_L := hτ L hL1
      calc
        (L : ℝ) ≤ (A₁ + 3) * (L.divisors.card : ℝ) * Real.sqrt (Y * Real.log Y) := hL_prod
        _ ≤ (A₁ + 3) * (Cτ * (L : ℝ) ^ ((1 : ℝ) / 8)) * (2 * Y ^ ((5 : ℝ) / 8)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left htau_L (by positivity)) hsqrt_bound
                (Real.sqrt_nonneg _) (by positivity)
        _ = B_crude * Y ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by dsimp only [B_crude]; ring
    have hL_78 : (L : ℝ) ^ ((7 : ℝ) / 8) ≤ B_crude * Y ^ ((5 : ℝ) / 8) := by
      have hsplit : (L : ℝ) = (L : ℝ) ^ ((7 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [← Real.rpow_add hL_pos, show (7 : ℝ) / 8 + 1 / 8 = 1 by norm_num, Real.rpow_one]
      have hmul : (L : ℝ) ^ ((7 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) ≤
          B_crude * Y ^ ((5 : ℝ) / 8) * (L : ℝ) ^ ((1 : ℝ) / 8) := by
        rwa [← hsplit]
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hL_pos _)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL_pos.le _) hL_78 (by norm_num : (0 : ℝ) ≤ 8 / 7)
    rw [← Real.rpow_mul hL_pos.le, show ((7 : ℝ) / 8) * (8 / 7) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow hBcrude_pos.le (Real.rpow_nonneg hY_pos.le _),
      ← Real.rpow_mul hY_pos.le, show ((5 : ℝ) / 8) * (8 / 7) = 5 / 7 by norm_num] at hpow
    have h57_le_34 : Y ^ ((5 : ℝ) / 7) ≤ Y ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact hpow.trans (mul_le_mul_of_nonneg_left h57_le_34 hCcrude_pos.le)
  -- Step 2: `(1/3) * log Y ≤ log q` for every `q ∈ n.primeFactors`, and every `q ∈ H` has `L.Prime`, `p₁ ≤ L ≤ B₁ * p₁`, `τ(L) = 2`
  have hp₁_gt_C : C < (p₁ : ℝ) := by
    have h1 : P₂ ≤ p₁ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP₀
    have h2 : (P₂ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h1
    have h3 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
    dsimp only [P₂] at h2
    push_cast at h2
    linarith
  have hlogY_le_3p₁ : Real.log Y ≤ 3 * Real.log (p₁ : ℝ) := by
    have hY_le_p13 : Y ≤ (p₁ : ℝ) ^ 3 := by
      calc
        Y ≤ C * (p₁ : ℝ) ^ 2 := hspread
        _ ≤ (p₁ : ℝ) * (p₁ : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp₁_gt_C.le (sq_nonneg _)
        _ = (p₁ : ℝ) ^ 3 := by ring
    have h := Real.log_le_log hY_pos hY_le_p13
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hlog_third : ∀ q ∈ n.primeFactors, (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) := by
    intro q hq
    have h1 : Real.log (p₁ : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log hp₁_pos (by exact_mod_cast (hq_props q hq).2.2.1)
    linarith
  have hH_prime_and_cap : ∀ q ∈ H,
      (n.factorization q + 1).Prime ∧
      p₁ ≤ n.factorization q + 1 ∧
      (n.factorization q + 1).divisors.card = 2 ∧
      n.factorization q + 1 ≤ B₁ * p₁ := by
    intro q hq
    obtain ⟨hqm, hrough⟩ := Finset.mem_filter.mp hq
    set L : ℕ := n.factorization q + 1
    have hL2 : 2 ≤ L := by have := (hq_props q hqm).2.2.2.1; omega
    have hL_lt_sq : L < p₁ ^ 2 := by
      have hp₁_gt_P1 : (C_crude * C ^ ((3 : ℝ) / 4)) ^ 2 < (p₁ : ℝ) := by
        have h1 : P₁ ≤ p₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP₀
        have h2 : (P₁ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h1
        have h3 : (C_crude * C ^ ((3 : ℝ) / 4)) ^ 2 ≤
            (Nat.ceil ((C_crude * C ^ ((3 : ℝ) / 4)) ^ 2) : ℝ) := Nat.le_ceil _
        dsimp only [P₁] at h2
        push_cast at h2
        linarith
      have hcoeff_lt : C_crude * C ^ ((3 : ℝ) / 4) < (p₁ : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.lt_sqrt (by positivity)).mpr hp₁_gt_P1
      have hL_le : (L : ℝ) ≤ (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
        calc
          (L : ℝ) ≤ C_crude * Y ^ ((3 : ℝ) / 4) := hcrude_L q hqm
          _ ≤ C_crude * (C * (p₁ : ℝ) ^ 2) ^ ((3 : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow hY_pos.le hspread (by norm_num)) hCcrude_pos.le
          _ = (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := by
                rw [Real.mul_rpow hC.le (sq_nonneg _),
                  ← Real.rpow_natCast (p₁ : ℝ) 2, ← Real.rpow_mul hp₁_pos.le,
                  show ((2 : ℕ) : ℝ) * (3 / 4) = 3 / 2 by norm_num]
                ring
      have hL_ltR : (L : ℝ) < ((p₁ ^ 2 : ℕ) : ℝ) := by
        calc
          (L : ℝ) ≤ (C_crude * C ^ ((3 : ℝ) / 4)) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) := hL_le
          _ < (p₁ : ℝ) ^ ((1 : ℝ) / 2) * (p₁ : ℝ) ^ ((3 : ℝ) / 2) :=
                mul_lt_mul_of_pos_right hcoeff_lt (Real.rpow_pos_of_pos hp₁_pos _)
          _ = ((p₁ ^ 2 : ℕ) : ℝ) := by
                rw [← Real.rpow_add hp₁_pos, show (1 : ℝ) / 2 + 3 / 2 = 2 by norm_num,
                  Real.rpow_two, Nat.cast_pow]
      exact_mod_cast hL_ltR
    have hL_mf_pr : L.minFac.Prime := Nat.minFac_prime (by omega)
    have hL_mf_dvd : L.minFac ∣ L := Nat.minFac_dvd L
    have hp₁_le_mf : p₁ ≤ L.minFac := by
      by_contra hlt
      push Not at hlt
      exact hrough L.minFac hL_mf_pr hlt hL_mf_dvd
    have hp₁_le_L : p₁ ≤ L := hp₁_le_mf.trans (Nat.le_of_dvd (by omega) hL_mf_dvd)
    have hL_pr : L.Prime := by
      by_contra hnot
      have hsq : L.minFac ^ 2 ≤ L := Nat.minFac_sq_le_self (by omega) hnot
      have h1 : p₁ ^ 2 ≤ L.minFac ^ 2 := Nat.pow_le_pow_left hp₁_le_mf 2
      omega
    have htau2 : L.divisors.card = 2 := by
      rw [hL_pr.divisors, Finset.card_pair hL_pr.ne_one.symm]
    -- Sharpen `L ≤ B₁ * p₁` using `τ(L) = 2` and `log Y ≤ 3 * log q`
    have hL_le_B1 : L ≤ B₁ * p₁ := by
      have h1 := (hbase n hodd hperf q hqm).1
      have hq_pr := (hq_props q hqm).1
      have hlogq_pos : 0 < Real.log (q : ℝ) :=
        lt_trans zero_lt_one (lt_of_lt_of_le one_lt_log_three_jrctw
          (Real.log_le_log (by norm_num) (by exact_mod_cast (hq_props q hqm).2.1)))
      have hlogY_le_3q : Real.log Y ≤ 3 * Real.log (q : ℝ) := by
        have := hlog_third q hqm; linarith
      have hsqrt_le : Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
          Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ) := by
        have hinner : Y * Real.log Y * Real.log (q : ℝ) ≤
            (3 * C * (p₁ : ℝ) ^ 2) * (Real.log (q : ℝ)) ^ 2 := by
          have ha : Y * Real.log Y ≤ (C * (p₁ : ℝ) ^ 2) * (3 * Real.log (q : ℝ)) :=
            mul_le_mul hspread hlogY_le_3q hlogY_pos.le (by positivity)
          have hb := mul_le_mul_of_nonneg_right ha hlogq_pos.le
          nlinarith
        calc
          Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
              ≤ Real.sqrt ((3 * C * (p₁ : ℝ) ^ 2) * (Real.log (q : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt hinner
          _ = Real.sqrt (3 * C * (p₁ : ℝ) ^ 2) * Real.sqrt ((Real.log (q : ℝ)) ^ 2) :=
                Real.sqrt_mul (by positivity) _
          _ = (Real.sqrt (3 * C) * Real.sqrt ((p₁ : ℝ) ^ 2)) * Real.log (q : ℝ) := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hlogq_pos.le]
          _ = Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ) := by
                rw [Real.sqrt_sq hp₁_pos.le]
      have hmul_logq : (L : ℝ) * Real.log (q : ℝ) ≤
          (A₁ + 6 * Real.sqrt (3 * C) * (p₁ : ℝ)) * Real.log (q : ℝ) := by
        rw [show (n.factorization q + 1) = L from rfl, htau2] at h1
        have h6 : 3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) ≤
            6 * (Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ)) := by
          calc
            3 * ((2 : ℕ) : ℝ) * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ))
                = 6 * Real.sqrt (Y * Real.log Y * Real.log (q : ℝ)) := by push_cast; ring
            _ ≤ 6 * (Real.sqrt (3 * C) * (p₁ : ℝ) * Real.log (q : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
        dsimp only [Y] at h6 ⊢
        linarith
      have hL_lin : (L : ℝ) ≤ A₁ + 6 * Real.sqrt (3 * C) * (p₁ : ℝ) :=
        le_of_mul_le_mul_right hmul_logq hlogq_pos
      have hL_leR : (L : ℝ) ≤ ((B₁ * p₁ : ℕ) : ℝ) := by
        have hA_mul : A₁ ≤ A₁ * (p₁ : ℝ) := le_mul_of_one_le_right hA₁_pos.le (by linarith)
        have hB1_ge : A₁ + 6 * Real.sqrt (3 * C) ≤ (B₁ : ℝ) := by
          have hceil := Nat.le_ceil (A₁ + 6 * Real.sqrt (3 * C))
          dsimp only [B₁]; push_cast; linarith
        calc
          (L : ℝ) ≤ (A₁ + 6 * Real.sqrt (3 * C)) * (p₁ : ℝ) := by linarith
          _ ≤ (B₁ : ℝ) * (p₁ : ℝ) := mul_le_mul_of_nonneg_right hB1_ge hp₁_pos.le
          _ = ((B₁ * p₁ : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast hL_leR
    exact ⟨hL_pr, hp₁_le_L, htau2, hL_le_B1⟩
  -- Step 3: No exponent `L` occurs `≥ M'` times in `H`!
  have hfiber_lt : ∀ L : ℕ, (H.filter (fun q ↦ n.factorization q + 1 = L)).card < M' := by
    intro L
    by_contra hge
    push Not at hge
    have hM'_ge1 : 1 ≤ M' := le_max_left 1 M
    have hne : (H.filter (fun q ↦ n.factorization q + 1 = L)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨hq₀_H, hq₀_L⟩ := Finset.mem_filter.mp hq₀
    obtain ⟨hL_pr, hp₁_le_L, htau2, _⟩ := hH_prime_and_cap q₀ hq₀_H
    rw [hq₀_L] at hL_pr hp₁_le_L htau2
    have hsub : H.filter (fun q ↦ n.factorization q + 1 = L) ⊆
        n.primeFactors.filter (fun q : ℕ ↦ (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L) := by
      intro q hq
      obtain ⟨hqH, hqL⟩ := Finset.mem_filter.mp hq
      have hqm := (Finset.mem_filter.mp hqH).1
      exact Finset.mem_filter.mpr ⟨hqm, hlog_third q hqm, hqL⟩
    have hM_le : M ≤ (n.primeFactors.filter (fun q : ℕ ↦
        (1 / 3) * Real.log Y ≤ Real.log (q : ℝ) ∧ n.factorization q + 1 = L)).card :=
      le_trans (le_max_right 1 M) (le_trans hge (Finset.card_le_card hsub))
    have hcap := hfreq n hodd hperf L hL_pr.two_le hM_le
    rw [htau2] at hcap
    have hk_ge : 192 * C ≤ (k : ℝ) := by
      have h1 := Nat.le_ceil (192 * C)
      dsimp only [k]; push_cast; linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_le : Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 3))) ≤ (1 / 8) * (p₁ : ℝ) := by
      have hinner : Y / ((k : ℝ) * ((1 : ℝ) / 3)) ≤ ((1 / 8) * (p₁ : ℝ)) ^ 2 := by
        have h1 : Y / ((k : ℝ) * ((1 : ℝ) / 3)) = 3 * Y / (k : ℝ) := by field_simp [hk_pos.ne']
        rw [h1, div_le_iff₀ hk_pos]
        have h2 : 3 * Y ≤ 3 * C * (p₁ : ℝ) ^ 2 := by linarith
        have h3 : ((1 / 8) * (p₁ : ℝ)) ^ 2 * (192 * C) = 3 * C * (p₁ : ℝ) ^ 2 := by ring
        have h4 : ((1 / 8) * (p₁ : ℝ)) ^ 2 * (192 * C) ≤ ((1 / 8) * (p₁ : ℝ)) ^ 2 * (k : ℝ) :=
          mul_le_mul_of_nonneg_left hk_ge (sq_nonneg _)
        linarith
      calc
        Real.sqrt (Y / ((k : ℝ) * ((1 : ℝ) / 3)))
            ≤ Real.sqrt (((1 / 8) * (p₁ : ℝ)) ^ 2) := Real.sqrt_le_sqrt hinner
        _ = (1 / 8) * (p₁ : ℝ) := Real.sqrt_sq (by positivity)
    have hC₀_lt : C₀ < (1 / 2) * (p₁ : ℝ) := by
      have h1 : P₃ ≤ p₁ :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hP₀
      have h2 : (P₃ : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h1
      have h3 : 2 * C₀ ≤ (Nat.ceil (2 * C₀) : ℝ) := Nat.le_ceil _
      dsimp only [P₃] at h2
      push_cast at h2
      linarith
    have hL_lt_p1 : (L : ℝ) < (p₁ : ℝ) := by
      dsimp only [Y] at hsqrt_le
      have h4 : 2 * ((2 : ℕ) : ℝ) * Real.sqrt ((Y_nat : ℝ) / ((k : ℝ) * ((1 : ℝ) / 3))) ≤
          (1 / 2) * (p₁ : ℝ) := by
        push_cast
        linarith
      linarith
    have hp1_leR : (p₁ : ℝ) ≤ (L : ℝ) := by exact_mod_cast hp₁_le_L
    linarith
  -- Step 4: Count `H` fiberwise over primes `L ∈ [1, B₁ * p₁]`
  set P_set := (Finset.Icc 1 (B₁ * p₁)).filter Nat.Prime
  have hH_maps : ∀ q ∈ H, n.factorization q + 1 ∈ P_set := by
    intro q hq
    obtain ⟨hL_pr, _, _, hL_le⟩ := hH_prime_and_cap q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL_pr.one_le, hL_le⟩, hL_pr⟩
  have hH_card_nat : H.card ≤ P_set.card * M' := by
    rw [Finset.card_eq_sum_card_fiberwise hH_maps]
    calc
      ∑ L ∈ P_set, (H.filter (fun q ↦ n.factorization q + 1 = L)).card
          ≤ ∑ _L ∈ P_set, M' := Finset.sum_le_sum fun L _ ↦ (hfiber_lt L).le
      _ = P_set.card * M' := by rw [Finset.sum_const, smul_eq_mul]
  have hB1p1_ge2 : 2 ≤ B₁ * p₁ := by
    have h1 : 1 * 3 ≤ B₁ * p₁ := Nat.mul_le_mul hB₁_ge1 hp₁3
    omega
  have hPset_le : (P_set.card : ℝ) ≤ 8 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by
    have hcheb := primeCounting_le_eight_mul_div_log_jrctw hB1p1_ge2
    have hlog_mono : Real.log (p₁ : ℝ) ≤ Real.log ((B₁ * p₁ : ℕ) : ℝ) := by
      refine Real.log_le_log hp₁_pos ?_
      have h1 : p₁ ≤ B₁ * p₁ := Nat.le_mul_of_pos_left p₁ (by omega)
      exact_mod_cast h1
    have hdiv_le : 8 * ((B₁ * p₁ : ℕ) : ℝ) / Real.log ((B₁ * p₁ : ℕ) : ℝ) ≤
        8 * ((B₁ * p₁ : ℕ) : ℝ) / Real.log (p₁ : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogp₁_pos hlog_mono
    have hcast : 8 * ((B₁ * p₁ : ℕ) : ℝ) / Real.log (p₁ : ℝ) =
        8 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by
      push_cast; ring
    exact hcheb.trans (hdiv_le.trans_eq hcast)
  have hH_card_real : (H.card : ℝ) ≤ C' * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by
    calc
      (H.card : ℝ) ≤ (P_set.card : ℝ) * (M' : ℝ) := by exact_mod_cast hH_card_nat
      _ ≤ (8 * (B₁ : ℝ) * (p₁ : ℝ) / Real.log (p₁ : ℝ)) * (M' : ℝ) :=
            mul_le_mul_of_nonneg_right hPset_le (Nat.cast_nonneg M')
      _ = C' * (p₁ : ℝ) / Real.log (p₁ : ℝ) := by dsimp only [C']; ring
  have hH_recip : ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ C' / Real.log (p₁ : ℝ) := by
    calc
      ∑ q ∈ H, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ H, ((1 : ℝ) / (p₁ : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqm := (Finset.mem_filter.mp hq).1
            have hp₁_le_q : (p₁ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hq_props q hqm).2.2.1
            exact one_div_le_one_div_of_le hp₁_pos hp₁_le_q
      _ = (H.card : ℝ) * ((1 : ℝ) / (p₁ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C' * (p₁ : ℝ) / Real.log (p₁ : ℝ)) * ((1 : ℝ) / (p₁ : ℝ)) :=
            mul_le_mul_of_nonneg_right hH_card_real (by positivity)
      _ = C' / Real.log (p₁ : ℝ) := by field_simp [hp₁_pos.ne', hlogp₁_pos.ne']
  exact ⟨hH_card_real, hH_recip⟩

/-! ### Block 7 — Anti-Spoof Certification on Descartes' Spoof -/

/-- **Anti-spoof certification (100% pure `ℕ`)**:
Descartes' spoof `descartesSpoofNat = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61` has largest
prime factor `P₁ = 61`, yet at `q = 19` (`v_{19} = 2`), `σ 1 (19 ^ 2) = 381 = 3 * 127` introduces
the external prime `127 > 61`, violating `Y`-smoothness. -/
theorem descartesSpoof_joint_radical_critical_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    19 ∈ descartesSpoofNat.primeFactors ∧
    descartesSpoofNat.factorization 19 = 2 ∧
    Nat.Prime 127 ∧
    127 ∣ σ 1 (19 ^ 2) ∧
    61 < 127 := by
  have hpf := descartesSpoofNat_primeFactors
  have h61_mem : 61 ∈ descartesSpoofNat.primeFactors := by rw [hpf]; decide
  have h19_mem : 19 ∈ descartesSpoofNat.primeFactors := by rw [hpf]; decide
  have hP1_eq : nthLargestPrimeFactor descartesSpoofNat 1 = 61 := by
    apply le_antisymm
    · unfold nthLargestPrimeFactor
      simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
      cases hL : descartesSpoofNat.primeFactors.sort (· ≥ ·) with
      | nil => simp only [List.getD_nil, Nat.zero_le]
      | cons a t =>
        simp only [List.getD_cons_zero]
        have ha_mem : a ∈ descartesSpoofNat.primeFactors :=
          (Finset.mem_sort (· ≥ ·)).mp (by rw [hL]; exact List.mem_cons_self)
        rw [hpf] at ha_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
        omega
    · exact le_nthLargestPrimeFactor_one_of_mem h61_mem
  have hv19 : descartesSpoofNat.factorization 19 = 2 := by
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
    simp only [add_apply, Finsupp.single_apply]
    decide
  have hσ19 : σ 1 (19 ^ 2) = 381 := by
    rw [sigma_one_prime_pow (by norm_num : Nat.Prime 19)]
    norm_num [Finset.sum_range_succ]
  refine ⟨descartesSpoofNat_eq, hP1_eq, h19_mem, hv19, by norm_num, ?_, by decide⟩
  rw [hσ19]
  exact ⟨3, by norm_num⟩

end Strategy.Proofs
