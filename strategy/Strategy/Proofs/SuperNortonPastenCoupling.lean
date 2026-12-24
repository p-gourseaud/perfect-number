module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.PrimesCongruentOne
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.Proofs.BigOmegaLinearBounds
public import Strategy.Proofs.DrisGlobalValuationInvariant
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.TopPrimesEngine
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Super-Norton × Pasten Dec 2026 × `abc` × GRH Couplings (100% Pure Mathlib `v4.37.0`)

Pure-Mathlib formalization (ZERO `TauCeti`, ZERO `OvernightLab`, ZERO `sorry`, ZERO `axiom`,
ZERO global `instance`) unifying:

- **Block 0**: Transparent `@[expose]` parametric analytic interfaces (`thetaAP`,
  `ExplicitGRHThetaAPStmt`, `ExplicitGRHBachThetaLowerStmt`, `SuperNortonHighExpCountStmt`,
  `SuperNortonConcentrationStmt`, `ExplicitGRHSuperNortonBridgeStmt`, `IsOneRestrained`) and
  elementary prime-factor / radical / logarithmic helpers.
- **Block 1**: Zero-calculus Pasten Dec 2026 sub-exponential `abc` reduction
  (`pasten_dec2026_imp_subexponential_abc_pure`), component & Euler split radical bounds
  (`opn_component_radical_superpoly_of_pasten_dec2026`,
  `opn_euler_component_radical_superpoly_of_pasten_dec2026`), and global OPN super-polynomial
  radical growth uniform in `ω(n) → ∞`
  (`opn_global_log_subexp_radical_of_pasten_dec2026`,
  `opn_global_radical_superpoly_of_pasten_dec2026`).
- **Block 2**: Unconditional `BigOmega` / `Squarefull` / Max-Exponent / `1`-Restrained
  structural bridges (`opn_max_exp_lower_of_bigOmega_51_19`,
  `opn_not_three_dvd_max_exp_lower_of_bigOmega_78_29`, `opn_max_exp_lower_of_bigOmega_11_4`,
  `opn_bigOmega_super_norton`, `opn_log_super_quadratic`, `opn_squarefull_excess_dichotomy`,
  `opn_radical_lt_rpow_of_norton_scale_and_poly_spread`, `one_restrained_linear_q0_or_alpha`,
  `one_restrained_linear_v3_or_alpha`, `one_restrained_not_55_dvd_v3_succ`,
  `one_restrained_euler_gen_three_rad_ge_sqrt_pinch`,
  `one_restrained_pasten_component_radical_superpoly`,
  `one_restrained_abc_component_radical_exp`).
- **Block 3**: Super-Norton × Pasten × `abc` asymptotic couplings (`ω(n) → ∞`).
- **Block 4**: Pure-Mathlib explicit GRH Linnik cutoffs (`EffectiveLinnikERHStmt`) and
  explicit-threshold GRH × Super-Norton × Pasten × `abc` trilemmas.
- **Block 5**: Pure-`ℕ` anti-spoof filter on `descartesSpoof` (`198585576189`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Parametric Analytic Interfaces & Elementary Helpers -/

/-- Pure-Mathlib Chebyshev `θ` function in an arithmetic progression:
`θ(x; q, a) = ∑_{p ≤ x, p prime, p ≡ a (mod q)} log p`. -/
@[expose] noncomputable def thetaAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = a), Real.log (p : ℝ)

/-- Explicit GRH bound for the Chebyshev `θ` function in arithmetic progressions:
`|θ(x; q, a) - x / φ(q)| ≤ c √x (log(q x))²` for all `q ≥ 1`, units `a : ZMod q`, and `x ≥ 3`. -/
@[expose] def ExplicitGRHThetaAPStmt (c : ℝ) : Prop :=
  ∀ (q : ℕ), 1 ≤ q → ∀ (a : ZMod q), IsUnit a → ∀ (x : ℝ), 3 ≤ x →
    |thetaAP q a x - x / (q.totient : ℝ)| ≤
      c * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2

/-- Bach / Riesz-smoothed single-log GRH lower bound for `θ(x; q, a)`:
`α x / φ(q) - c √x log(q x) ≤ θ(x; q, a)` for all `q ≥ 2`, units `a : ZMod q`, and `x ≥ 3`. -/
@[expose] def ExplicitGRHBachThetaLowerStmt (α c : ℝ) : Prop :=
  ∀ (q : ℕ), 2 ≤ q → ∀ (a : ZMod q), IsUnit a → ∀ (x : ℝ), 3 ≤ x →
    α * x / (q.totient : ℝ) - c * Real.sqrt x * Real.log ((q : ℝ) * x) ≤
      thetaAP q a x

/-- Super-Norton high-exponent count at Norton scale: for every `K ≥ 1`, `C > 0`, and
`ε ∈ (0, 1/2)`, all OPNs with sufficiently large `n.minFac` and `ω(n) ≤ C p₁² / log p₁` have
at least `(1/2 - ε) p₁² / log p₁` distinct prime factors with exponent `> 2 * K`. -/
@[expose] def SuperNortonHighExpCountStmt : Prop :=
  ∀ (K : ℕ), 1 ≤ K → ∀ {C ε : ℝ}, 0 < C → 0 < ε → ε < 1 / 2 →
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.primeFactors.card : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
      (1 / 2 - ε) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) ≤
        ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ)

/-- Super-Norton super-polynomial `ω(n)` concentration under few high-exponent primes:
for every `K ≥ 1`, `β < 2`, and `A > 0`, all OPNs with sufficiently large `n.minFac` and
`#{q ∣ n : 2K < v_q(n)} ≤ p₁^β` satisfy `p₁^A < ω(n)`. -/
@[expose] def SuperNortonConcentrationStmt : Prop :=
  ∀ (K : ℕ), 1 ≤ K → ∀ {β A : ℝ}, β < 2 → 0 < A →
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) ≤
        (n.minFac : ℝ) ^ β →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ)

/-- Explicit-threshold GRH Super-Norton bridge: given an explicit threshold function
`P_grh : ℝ → ℕ → ℝ → ℝ → ℕ`, whenever `ExplicitGRHThetaAPStmt c` holds (`0 < c`), every OPN
with `P_grh c K β A ≤ n.minFac` and `#{q ∣ n : 2K < v_q(n)} ≤ p₁^β` (`β < 2`, `0 < A`)
satisfies `p₁^A < ω(n)`. -/
@[expose] def ExplicitGRHSuperNortonBridgeStmt (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ) : Prop :=
  ∀ {c : ℝ}, 0 < c → ExplicitGRHThetaAPStmt c →
    ∀ (K : ℕ), 1 ≤ K → ∀ {β A : ℝ}, β < 2 → 0 < A →
      ∀ n : ℕ, Odd n → Nat.Perfect n → P_grh c K β A ≤ n.minFac →
        ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) ≤
          (n.minFac : ℝ) ^ β →
        (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ)

/-- `1`-restrained odd perfect number condition: at most one non-Euler (even-exponent) prime
factor has exponent `≥ 4`. -/
abbrev IsOneRestrained (n : ℕ) : Prop :=
  (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card ≤ 1

private lemma radical_pos_snpc (m : ℕ) : 0 < radical m := by
  unfold radical
  exact Finset.prod_pos fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).pos

private lemma radical_le_self_snpc {m : ℕ} (hm : 0 < m) : radical m ≤ m :=
  Nat.le_of_dvd hm (radical_dvd_self hm.ne').1

private lemma radical_prime_pow_snpc {q k : ℕ} (hq : q.Prime) (hk : k ≠ 0) :
    radical (q ^ k) = q := by
  unfold radical
  rw [Nat.primeFactors_prime_pow hk hq, Finset.prod_singleton]

private lemma sigma_one_prime_pow_pos_snpc {q : ℕ} (hq : q.Prime) (a : ℕ) :
    0 < σ 1 (q ^ a) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, mem_range.mpr (Nat.succ_pos a)⟩

private lemma sigma_component_dvd_two_mul_snpc {n q : ℕ} (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  rw [← hσ, sigma_one_eq_prod_primeFactors hperf.2.ne']
  exact Finset.dvd_prod_of_mem _ hq

private lemma opn_prime_props_snpc {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n.minFac ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q ∧ n.minFac ≤ q) := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hn_ne1 : n ≠ 1 := by
    intro h1
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ
    omega
  have hq_all : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q ∧ n.minFac ≤ q := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      rcases hodd with ⟨k, hk⟩
      rcases hq_dvd with ⟨m, hm⟩
      omega
    have hq_odd : Odd q := hq_pr.odd_of_ne_two hq_ne2
    have hq_2 := hq_pr.two_le
    exact ⟨hq_pr, hq_odd, by omega, Nat.minFac_le_of_dvd hq_2 hq_dvd⟩
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨Nat.minFac_prime hn_ne1, Nat.minFac_dvd n⟩
  exact ⟨(hq_all n.minFac hmf_mem).2.2.1, hq_all⟩

private lemma primeFactorsList_length_mul_snpc {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private lemma primeFactorsList_length_prod_pow_snpc {S : Finset ℕ} (f : ℕ → ℕ)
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
      primeFactorsList_length_mul_snpc (pow_pos ha_pr.pos _).ne' hprod_ne,
      ha_pr.primeFactorsList_pow, List.length_replicate, ih hS_pr]

private lemma primeFactorsList_length_eq_sum_factorization_snpc {n : ℕ} (hn : n ≠ 0) :
    n.primeFactorsList.length = ∑ q ∈ n.primeFactors, n.factorization q := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  exact primeFactorsList_length_prod_pow_snpc n.factorization fun q hq ↦
    Nat.prime_of_mem_primeFactors hq

private lemma rpow_invert_bound_snpc {A K L M : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (h : L ≤ K * M ^ (1 / A)) :
    K ^ (-A) * L ^ A ≤ M := by
  have hpow : L ^ A ≤ (K * M ^ (1 / A)) ^ A := Real.rpow_le_rpow hL h hA.le
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    one_div_mul_cancel hA.ne', Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hK (-A)).le
  rw [← mul_assoc, ← Real.rpow_add hK, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
  exact hmul

/-- Every prime factor `q ∈ n.primeFactors` is at most the largest prime factor
`nthLargestPrimeFactor n 1`. -/
theorem le_nthLargestPrimeFactor_one_of_mem {n q : ℕ} (hq : q ∈ n.primeFactors) :
    q ≤ nthLargestPrimeFactor n 1 := by
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  have hmem : q ∈ n.primeFactors.sort (· ≥ ·) := (Finset.mem_sort (· ≥ ·)).mpr hq
  have hpair : (n.primeFactors.sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Finset.pairwise_sort n.primeFactors (· ≥ ·)
  cases hL : n.primeFactors.sort (· ≥ ·) with
  | nil =>
    rw [hL] at hmem
    exact absurd hmem List.not_mem_nil
  | cons a t =>
    rw [hL] at hmem hpair
    simp only [List.getD_cons_zero]
    rcases List.mem_cons.mp hmem with rfl | ht
    · exact le_rfl
    · exact (List.pairwise_cons.mp hpair).1 q ht

/-- For any odd perfect `n` and any `q ∈ n.primeFactors`, every prime factor of
`σ 1 (q ^ n.factorization q)` is at most `P₁(n) = nthLargestPrimeFactor n 1` (including `2`
when `q` is the Euler prime), so `radical (σ 1 (q ^ n.factorization q)) ≤ P₁(n) ^ ω(σ(q^{v_q}))`. -/
theorem radical_sigma_component_le_P1_pow {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) :
    radical (σ 1 (q ^ n.factorization q)) ≤
      (nthLargestPrimeFactor n 1) ^ (σ 1 (q ^ n.factorization q)).primeFactors.card := by
  have hP1_ge3 : 3 ≤ nthLargestPrimeFactor n 1 := by
    have hq3 : 3 ≤ q := (opn_prime_props_snpc hodd hperf).2 q hq |>.2.2.1
    exact hq3.trans (le_nthLargestPrimeFactor_one_of_mem hq)
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n :=
    sigma_component_dvd_two_mul_snpc hperf hq
  unfold radical
  calc
    ∏ r ∈ (σ 1 (q ^ n.factorization q)).primeFactors, r
        ≤ ∏ _r ∈ (σ 1 (q ^ n.factorization q)).primeFactors, nthLargestPrimeFactor n 1 := by
          refine Finset.prod_le_prod fun r hr ↦ ?_
          have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
          have hr_2n : r ∣ 2 * n := dvd_trans (Nat.dvd_of_mem_primeFactors hr) hσ_dvd
          rcases hr_pr.dvd_mul.mp hr_2n with h2 | hn
          · have hle2 : r ≤ 2 := Nat.le_of_dvd (by decide) h2
            omega
          · exact le_nthLargestPrimeFactor_one_of_mem
              ((Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hr_pr, hn⟩)
    _ = (nthLargestPrimeFactor n 1) ^ (σ 1 (q ^ n.factorization q)).primeFactors.card :=
          Finset.prod_const _

/-- Exact logarithmic prime-power expansion of a perfect number `n`. -/
theorem opn_log_eq_sum_factorization {n : ℕ} (hperf : Nat.Perfect n) :
    Real.log (n : ℝ) = ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ) := by
  have hprod : (n : ℝ) = ∏ q ∈ n.primeFactors, ((q : ℝ) ^ n.factorization q) := by
    have hnat : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hperf.2.ne').symm
    conv_lhs => rw [hnat]
    push_cast
    rfl
  rw [hprod, Real.log_prod]
  · refine Finset.sum_congr rfl fun q _ ↦ Real.log_pow (q : ℝ) (n.factorization q)
  · intro q hq
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero)

/-- Lower bound `Ω(n) * log p₁(n) ≤ log n` for every odd perfect number `n`. -/
theorem opn_bigOmega_mul_log_minFac_le_log {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    (n.primeFactorsList.length : ℝ) * Real.log (n.minFac : ℝ) ≤ Real.log (n : ℝ) := by
  obtain ⟨hmf3, hq_all⟩ := opn_prime_props_snpc hodd hperf
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by
    have : (3 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmf3
    linarith
  rw [opn_log_eq_sum_factorization hperf,
    primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne', Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun q hq ↦ ?_
  have hle : (n.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hq_all q hq).2.2.2
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hmf_pos hle) (Nat.cast_nonneg _)

/-- Exact prime-power factorization of the radical-quotient `m / radical m` for any `m ≠ 0`. -/
theorem prod_div_radical_eq {m : ℕ} (hm : m ≠ 0) :
    m / radical m = ∏ q ∈ m.primeFactors, q ^ (m.factorization q - 1) := by
  have hmul : radical m * (∏ q ∈ m.primeFactors, q ^ (m.factorization q - 1)) = m := by
    unfold radical
    rw [← Finset.prod_mul_distrib]
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_pos : 1 ≤ m.factorization q :=
      (Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hm |>.mp
        (Nat.dvd_of_mem_primeFactors hq)
    calc
      q * q ^ (m.factorization q - 1) = q ^ (m.factorization q - 1 + 1) := (pow_succ' q _).symm
      _ = q ^ m.factorization q := by rw [Nat.sub_add_cancel hq_pos]
  exact Nat.div_eq_of_eq_mul_right (radical_pos_snpc m) hmul.symm

/-! ### Block 1 — Zero-Calculus Pasten Dec 2026 Reduction & Global Super-Polynomial Radical Growth -/

private lemma one_lt_log_three_snpc : (1 : ℝ) < Real.log 3 := by
  have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at hlog

private lemma log_log_three_pos_snpc : 0 < Real.log (Real.log 3) :=
  Real.log_pos one_lt_log_three_snpc

/-- Zero-calculus elementary inequality: for `C > 0`, `ε > 0`, and `x ≥ log 3`,
`C * x / log x ≤ ε * x + C * exp (C / ε) / log (log 3)`. -/
theorem zero_calculus_div_log_le {C ε x : ℝ} (hC : 0 < C) (hε : 0 < ε) (hx : Real.log 3 ≤ x) :
    C * x / Real.log x ≤ ε * x + C * Real.exp (C / ε) / Real.log (Real.log 3) := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_log_three_snpc hx
  have hx0 : 0 < x := by linarith
  have hlog3_pos : 0 < Real.log 3 := by linarith [one_lt_log_three_snpc]
  have hlog_ge : Real.log (Real.log 3) ≤ Real.log x := Real.log_le_log hlog3_pos hx
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le log_log_three_pos_snpc hlog_ge
  have hB_nonneg : 0 ≤ C * Real.exp (C / ε) / Real.log (Real.log 3) :=
    div_nonneg (mul_nonneg hC.le (Real.exp_pos _).le) log_log_three_pos_snpc.le
  rcases le_or_gt (Real.exp (C / ε)) x with hbig | hsmall
  · have hlog_big : C / ε ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos (C / ε)) hbig
      rwa [Real.log_exp] at h
    have hC_le : C ≤ ε * Real.log x := by
      have := (div_le_iff₀ hε).mp hlog_big
      linarith
    have h1 : C * x / Real.log x ≤ ε * x := by
      rw [div_le_iff₀ hlogx_pos]
      nlinarith
    linarith
  · have hnum : C * x ≤ C * Real.exp (C / ε) := mul_le_mul_of_nonneg_left hsmall.le hC.le
    have hdiv : C * x / Real.log x ≤ C * Real.exp (C / ε) / Real.log (Real.log 3) :=
      div_le_div₀ (mul_nonneg hC.le (Real.exp_pos _).le) hnum log_log_three_pos_snpc hlog_ge
    have hεx : 0 ≤ ε * x := mul_nonneg hε.le hx0.le
    linarith

private lemma log_le_two_mul_sqrt_snpc {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    conv_lhs => rw [← hsq]
    rw [Real.log_mul hs.ne' hs.ne']
    ring
  linarith

/-- Zero-calculus elementary inequality with an extra `max 1 (log (log x))` factor:
for `C > 0`, `ε > 0`, there exists `B > 0` such that for all `x ≥ log 3`,
`C * x * max 1 (log (log x)) / log x ≤ ε * x + B`. -/
theorem zero_calculus_mul_max_log_log_div_log_le {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, Real.log 3 ≤ x →
      C * x * max 1 (Real.log (Real.log x)) / Real.log x ≤ ε * x + B := by
  let t0 : ℝ := Real.log (Real.log 3)
  have ht0 : 0 < t0 := log_log_three_pos_snpc
  have hst0 : 0 < Real.sqrt t0 := Real.sqrt_pos.mpr ht0
  let M : ℝ := max (1 / Real.sqrt t0) 2
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right _ _)
  let B : ℝ := C * M * Real.exp ((C * M / ε) ^ 2) / Real.sqrt t0
  have hB : 0 < B := div_pos (mul_pos (mul_pos hC hM) (Real.exp_pos _)) hst0
  refine ⟨B, hB, fun x hx ↦ ?_⟩
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_log_three_snpc hx
  have hx0 : 0 < x := by linarith
  have hlog3_pos : 0 < Real.log 3 := by linarith [one_lt_log_three_snpc]
  have ht_ge : t0 ≤ Real.log x := Real.log_le_log hlog3_pos hx
  have ht : 0 < Real.log x := lt_of_lt_of_le ht0 ht_ge
  have hst : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr ht
  have hst_ge : Real.sqrt t0 ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt ht_ge
  have hmax_le : max 1 (Real.log (Real.log x)) ≤ M * Real.sqrt (Real.log x) := by
    refine max_le ?_ ?_
    · calc
        (1 : ℝ) = (1 / Real.sqrt t0) * Real.sqrt t0 := by field_simp
        _ ≤ M * Real.sqrt t0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hst0.le
        _ ≤ M * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_left hst_ge hM.le
    · calc
        Real.log (Real.log x) ≤ 2 * Real.sqrt (Real.log x) := log_le_two_mul_sqrt_snpc ht
        _ ≤ M * Real.sqrt (Real.log x) := mul_le_mul_of_nonneg_right (le_max_right _ _) hst.le
  have hstep : C * x * max 1 (Real.log (Real.log x)) / Real.log x ≤
      C * M * x / Real.sqrt (Real.log x) := by
    have hCx : 0 ≤ C * x := mul_nonneg hC.le hx0.le
    have hmul : C * x * max 1 (Real.log (Real.log x)) ≤
        C * x * (M * Real.sqrt (Real.log x)) := mul_le_mul_of_nonneg_left hmax_le hCx
    have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
      Real.mul_self_sqrt ht.le
    calc
      C * x * max 1 (Real.log (Real.log x)) / Real.log x
          ≤ C * x * (M * Real.sqrt (Real.log x)) / Real.log x :=
            div_le_div_of_nonneg_right hmul ht.le
      _ = C * M * x / Real.sqrt (Real.log x) := by
            rw [div_eq_div_iff ht.ne' hst.ne']
            calc
              C * x * (M * Real.sqrt (Real.log x)) * Real.sqrt (Real.log x)
                  = C * M * x * (Real.sqrt (Real.log x) * Real.sqrt (Real.log x)) := by ring
              _ = C * M * x * Real.log x := by rw [hsq]
  rcases le_or_gt (Real.exp ((C * M / ε) ^ 2)) x with hbig | hsmall
  · have hlog_big : (C * M / ε) ^ 2 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hbig
      rwa [Real.log_exp] at h
    have hsqrt_big : C * M / ε ≤ Real.sqrt (Real.log x) := by
      have hpos : 0 ≤ C * M / ε := div_nonneg (mul_nonneg hC.le hM.le) hε.le
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_le_sqrt hlog_big
    have hCM_le : C * M ≤ ε * Real.sqrt (Real.log x) := by
      have := (div_le_iff₀ hε).mp hsqrt_big
      linarith
    have h2 : C * M * x / Real.sqrt (Real.log x) ≤ ε * x := by
      rw [div_le_iff₀ hst]
      nlinarith
    linarith
  · have hnum : C * M * x ≤ C * M * Real.exp ((C * M / ε) ^ 2) :=
      mul_le_mul_of_nonneg_left hsmall.le (mul_pos hC hM).le
    have h2 : C * M * x / Real.sqrt (Real.log x) ≤ B :=
      div_le_div₀ (mul_nonneg (mul_pos hC hM).le (Real.exp_pos _).le) hnum hst0 hst_ge
    have hεx : 0 ≤ ε * x := mul_nonneg hε.le hx0.le
    linarith

private lemma three_le_radical_of_coprime_add_snpc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : Nat.Coprime a b) (hadd : a + b = c) (hc : 3 ≤ c) :
    3 ≤ radical (a * b * c) := by
  have habc_ne0 : a * b * c ≠ 0 := by positivity
  have hex_odd : ∃ u : ℕ, u ∣ a * b * c ∧ Odd u ∧ 3 ≤ u := by
    rcases Nat.even_or_odd c with hc_ev | hc_od
    · have ha_odd : Odd a := by
        rcases Nat.even_or_odd a with ha_ev | ha_od
        · exfalso
          have hb_ev : Even b := by
            rcases hc_ev with ⟨kc, hkc⟩
            rcases ha_ev with ⟨ka, hka⟩
            exact ⟨kc - ka, by omega⟩
          have h2g : 2 ∣ Nat.gcd a b :=
            Nat.dvd_gcd (even_iff_two_dvd.mp ha_ev) (even_iff_two_dvd.mp hb_ev)
          rw [hab.gcd_eq_one] at h2g
          omega
        · exact ha_od
      have hb_odd : Odd b := by
        rcases hc_ev with ⟨kc, hkc⟩
        rcases ha_odd with ⟨ka, hka⟩
        exact ⟨kc - ka - 1, by omega⟩
      have hc4 : 4 ≤ c := by
        rcases hc_ev with ⟨kc, hkc⟩
        omega
      by_cases ha3 : 3 ≤ a
      · exact ⟨a, dvd_mul_of_dvd_left (dvd_mul_right a b) c, ha_odd, ha3⟩
      · have hb3 : 3 ≤ b := by
          rcases ha_odd with ⟨ka, hka⟩
          omega
        exact ⟨b, dvd_mul_of_dvd_left (dvd_mul_left b a) c, hb_odd, hb3⟩
    · exact ⟨c, dvd_mul_left c (a * b), hc_od, hc⟩
  obtain ⟨u, hu_dvd, hu_odd, hu3⟩ := hex_odd
  let r := u.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
  have hr_dvd : r ∣ a * b * c := dvd_trans hr_dvd_u hu_dvd
  have hr_odd : Odd r := by
    rcases Nat.even_or_odd r with hr_ev | hr_od
    · exfalso
      exact (Nat.not_even_iff_odd.mpr hu_odd)
        (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hr_ev) hr_dvd_u))
    · exact hr_od
  have hr3 : 3 ≤ r := by
    have h2 := hr_prime.two_le
    have hm := Nat.odd_iff.mp hr_odd
    omega
  have hr_mem : r ∈ (a * b * c).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd, habc_ne0⟩
  have hr_le : r ≤ radical (a * b * c) :=
    Nat.le_of_dvd (radical_pos_snpc _) (Finset.dvd_prod_of_mem _ hr_mem)
  omega

/-- **Zero-calculus pure-Mathlib Pasten Dec 2026 ⇒ Sub-exponential `abc` reduction**
with explicit constant `K(C, ε) = exp(C * exp(C / ε) / log (log 3))` directly from
`PastenDec2026ABCStmt C`. -/
theorem pasten_dec2026_imp_subexponential_abc_pure {C : ℝ} (hPasten : PastenDec2026ABCStmt C)
    {ε : ℝ} (hε : 0 < ε) :
    let K : ℝ := Real.exp (C * Real.exp (C / ε) / Real.log (Real.log 3))
    0 < K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      Real.log (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ ε := by
  obtain ⟨hC, hP⟩ := hPasten
  dsimp only
  let B : ℝ := C * Real.exp (C / ε) / Real.log (Real.log 3)
  have hB : 0 < B := div_pos (mul_pos hC (Real.exp_pos _)) log_log_three_pos_snpc
  refine ⟨Real.exp_pos B, fun a b c ha hb hadd hab ↦ ?_⟩
  let R : ℕ := radical (a * b * c)
  have hR_pos : 0 < R := radical_pos_snpc (a * b * c)
  have hR_posR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR_pos
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
  rcases lt_or_ge c 3 with hc_small | hc3
  · have hc2 : c = 2 := by omega
    subst hc2
    have hlog2_lt1 : Real.log (2 : ℝ) < 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h := Real.log_lt_log (by norm_num) h2lt
      rwa [Real.log_exp] at h
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp B := Real.one_le_exp hB.le
    have hRpow : (1 : ℝ) ≤ (R : ℝ) ^ ε := Real.one_le_rpow hR_ge1 hε.le
    have : Real.log ((2 : ℕ) : ℝ) ≤ 1 := by simpa only [Nat.cast_ofNat] using hlog2_lt1.le
    nlinarith
  · have hR3 : 3 ≤ R := three_le_radical_of_coprime_add_snpc ha hb hab hadd hc3
    have hR3R : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR3
    have hx : Real.log 3 ≤ Real.log (R : ℝ) := Real.log_le_log (by norm_num) hR3R
    have hlogc_pos : 0 < Real.log (c : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < c by omega))
    have hP_inst : Real.log (Real.log (c : ℝ)) ≤
        C * Real.log (R : ℝ) / Real.log (Real.log (R : ℝ)) :=
      hP a b c ha hb hc3 hadd hab
    have hbound : Real.log (Real.log (c : ℝ)) ≤ ε * Real.log (R : ℝ) + B :=
      hP_inst.trans (zero_calculus_div_log_le hC hε hx)
    have hexp := Real.exp_le_exp.mpr hbound
    rw [Real.exp_log hlogc_pos, Real.exp_add, mul_comm (Real.exp (ε * Real.log (R : ℝ))),
      mul_comm ε (Real.log (R : ℝ)), ← Real.rpow_def_of_pos hR_posR] at hexp
    exact hexp

/-- For every odd perfect number `n` and every prime `q ∈ n.primeFactors` (including the Euler
prime `p`, since `2 ∣ q - 1` absorbs the factor `2` of `σ(p^α)`), the component `abc`-radical
satisfies `rad(1 · (q - 1) σ(q^{v_q}) · q^{v_q + 1}) ≤ (q - 1) · rad(n) ≤ rad(n)²`. -/
theorem opn_component_abc_radical_le {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) :
    radical (1 * ((q - 1) * σ 1 (q ^ n.factorization q)) * q ^ (n.factorization q + 1)) ≤
      (q - 1) * radical n ∧
    radical (1 * ((q - 1) * σ 1 (q ^ n.factorization q)) * q ^ (n.factorization q + 1)) ≤
      (radical n) ^ 2 := by
  obtain ⟨hq_pr, hq_odd, hq3, _⟩ := (opn_prime_props_snpc hodd hperf).2 q hq
  have hq1_pos : 0 < q - 1 := by omega
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n :=
    sigma_component_dvd_two_mul_snpc hperf hq
  have hsub :
      (1 * ((q - 1) * σ 1 (q ^ n.factorization q)) * q ^ (n.factorization q + 1)).primeFactors ⊆
        (q - 1).primeFactors ∪ n.primeFactors := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ (q - 1) * σ 1 (q ^ n.factorization q) * q ^ (n.factorization q + 1) := by
      simpa only [one_mul] using Nat.dvd_of_mem_primeFactors hr
    rcases hr_pr.dvd_mul.mp hr_dvd with h1 | hqpow
    · rcases hr_pr.dvd_mul.mp h1 with hqm1 | hσ
      · exact Finset.mem_union_left _
          ((Nat.mem_primeFactors_of_ne_zero hq1_pos.ne').mpr ⟨hr_pr, hqm1⟩)
      · rcases hr_pr.dvd_mul.mp (dvd_trans hσ hσ_dvd) with hr2 | hrn
        · have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp hr2
          have h2_dvd : 2 ∣ q - 1 := by
            have := Nat.odd_iff.mp hq_odd
            omega
          exact Finset.mem_union_left _
            ((Nat.mem_primeFactors_of_ne_zero hq1_pos.ne').mpr ⟨hr_pr, hr_eq2 ▸ h2_dvd⟩)
        · exact Finset.mem_union_right _
            ((Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hr_pr, hrn⟩)
    · have hr_eq_q : r = q :=
        (Nat.prime_dvd_prime_iff_eq hr_pr hq_pr).mp (hr_pr.dvd_of_dvd_pow hqpow)
      exact Finset.mem_union_right _ (hr_eq_q ▸ hq)
  have hrad_le1 :
      radical (1 * ((q - 1) * σ 1 (q ^ n.factorization q)) * q ^ (n.factorization q + 1)) ≤
        (q - 1) * radical n := by
    calc
      radical (1 * ((q - 1) * σ 1 (q ^ n.factorization q)) * q ^ (n.factorization q + 1))
          ≤ ∏ r ∈ (q - 1).primeFactors ∪ n.primeFactors, r :=
            Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦ by
              rcases Finset.mem_union.mp hr with h1 | h2
              · exact (Nat.prime_of_mem_primeFactors h1).one_le
              · exact (Nat.prime_of_mem_primeFactors h2).one_le
      _ ≤ (∏ r ∈ (q - 1).primeFactors ∪ n.primeFactors, r) *
            (∏ r ∈ (q - 1).primeFactors ∩ n.primeFactors, r) :=
            Nat.le_mul_of_pos_right _ (Finset.prod_pos fun r hr ↦
              (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hr).1).pos)
      _ = radical (q - 1) * radical n := by
            unfold radical
            exact Finset.prod_union_inter (s₁ := (q - 1).primeFactors) (s₂ := n.primeFactors)
              (f := id)
      _ ≤ (q - 1) * radical n := Nat.mul_le_mul_right _ (radical_le_self_snpc hq1_pos)
  have hq_le_rad : q - 1 ≤ radical n := by
    have hq_dvd_rad : q ∣ radical n := Finset.dvd_prod_of_mem _ hq
    have hq_le : q ≤ radical n := Nat.le_of_dvd (radical_pos_snpc n) hq_dvd_rad
    omega
  refine ⟨hrad_le1, hrad_le1.trans ?_⟩
  rw [sq]
  exact Nat.mul_le_mul_right (radical n) hq_le_rad

/-- Local component super-polynomial radical growth for EVERY prime power `q ^ a ∥ n`
(uniform in `ω(n) → +∞`) from `PastenDec2026ABCStmt C`. -/
theorem opn_component_radical_superpoly_of_pasten_dec2026
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) {A : ℝ} (hA : 0 < A) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ n q : ℕ, Odd n → Nat.Perfect n → q ∈ n.primeFactors →
      cA * (((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ)) ^ A ≤
        (q : ℝ) ^ 2 * (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
  obtain ⟨hK, habc⟩ := pasten_dec2026_imp_subexponential_abc_pure hPasten (one_div_pos.mpr hA)
  let K : ℝ := Real.exp (C * Real.exp (C / (1 / A)) / Real.log (Real.log 3))
  refine ⟨K ^ (-A), Real.rpow_pos_of_pos hK (-A), fun n q _hodd _hperf hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  let e : ℕ := n.factorization q
  let y : ℕ := (q - 1) * σ 1 (q ^ e)
  let z : ℕ := q ^ (e + 1)
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq_prime.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := sigma_one_prime_pow_pos_snpc hq_prime e
  have hy_pos : 0 < y := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow hq_prime e
  have habc_inst := habc 1 y z Nat.one_pos hy_pos hadd (Nat.coprime_one_left y)
  have hrad_le : radical (1 * y * z) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have h1 : radical (y * z) ≤ radical y * radical z :=
      radical_mul_le hy_pos.ne' (pow_ne_zero (e + 1) hq_prime.ne_zero)
    have h2 : radical y ≤ radical (q - 1) * radical (σ 1 (q ^ e)) :=
      radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q := (radical_le_self_snpc hq1_pos).trans (Nat.sub_le q 1)
    have h4 : radical z = q := radical_prime_pow_snpc hq_prime (Nat.succ_ne_zero e)
    calc
      radical (y * z) ≤ radical y * radical z := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ e))) * q := by
        rw [h4]; exact Nat.mul_le_mul_right q h2
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ h3)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  have hrad_leR : (radical (1 * y * z) : ℝ) ≤ (q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ) := by
    exact_mod_cast hrad_le
  have hlog_z : Real.log (z : ℝ) = ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
    simp only [z, Nat.cast_pow, Real.log_pow]
  have hL_nonneg : 0 ≤ ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hq_prime.one_le))
  have hkey : ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      K * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ)) ^ (1 / A) := by
    rw [← hlog_z]
    exact habc_inst.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (one_div_pos.mpr hA).le) hK.le)
  exact rpow_invert_bound_snpc hA hK hL_nonneg (by positivity) hkey

private lemma odd_geom_sum_of_odd_snpc {p k : ℕ} (hp : Odd p) (hk : Odd k) :
    Odd (∑ i ∈ range k, p ^ i) := by
  have hmod : ∀ m : ℕ, (∑ i ∈ range m, p ^ i) % 2 = m % 2 := by
    intro m
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mod]
    | succ m ih =>
      rw [sum_range_succ, Nat.add_mod, ih]
      have hp2 : p ^ m % 2 = 1 := Nat.odd_iff.mp hp.pow
      rw [hp2]
      omega
  rw [Nat.odd_iff, hmod k]
  exact Nat.odd_iff.mp hk

private lemma sqfree_eq_of_mul_sq_eq_snpc {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ ∧ w₁ = w₂ := by
  have hle : ∀ {s : ℕ}, Squarefree s → ∀ q : ℕ, q.Prime → s.factorization q ≤ 1 := by
    intro s hs q hq
    by_contra h
    have h2 : 2 ≤ s.factorization q := by omega
    have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
    rw [sq] at hq2
    exact hq.not_isUnit (hs q hq2)
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 := hle hs₁ q hq
      have h2 := hle hs₂ q hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁.ne_zero (pow_ne_zero 2 hw₁.ne'), Nat.factorization_pow,
          add_apply, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂.ne_zero (pow_ne_zero 2 hw₂.ne'), Nat.factorization_pow,
          add_apply, smul_apply, smul_eq_mul]
      have hqeq : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  have hs_eq : s₁ = s₂ := by
    rw [← Nat.prod_factorization_pow_eq_self hs₁.ne_zero,
      ← Nat.prod_factorization_pow_eq_self hs₂.ne_zero, hfact]
  refine ⟨hs_eq, ?_⟩
  subst hs_eq
  have hsq : w₁ ^ 2 = w₂ ^ 2 := Nat.mul_left_cancel (Nat.pos_of_ne_zero hs₁.ne_zero) heq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- Structural Euler component split: writing `α + 1 = 2 * k` (`Odd k`), the factorization
`σ 1 (p ^ α) = ((p ^ k - 1) / (p - 1)) * (p ^ k + 1) = 2 * s * v ^ 2` splits into coprime
components `p ^ k + 1 = 2 * s_B * y ^ 2` and `p ^ k - 1 = (p - 1) * s_A * x ^ 2` with
`s = s_A * s_B` and `v = x * y`. When `5 ≤ α`, we moreover have `3 ≤ k` and `1 < s_A * x ^ 2`. -/
theorem euler_component_factorization {n : ℕ} (P : OddPerfectParams n) :
    let k := (P.α + 1) / 2
    ∃ sA x sB y : ℕ,
      Squarefree sA ∧ Squarefree sB ∧
      0 < sA ∧ 0 < x ∧ 0 < sB ∧ 0 < y ∧
      P.α + 1 = 2 * k ∧ Odd k ∧
      P.s = sA * sB ∧ P.v = x * y ∧
      P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
      P.p ^ k - 1 = (P.p - 1) * sA * x ^ 2 ∧
      (5 ≤ P.α → 3 ≤ k ∧ 1 < sA * x ^ 2) := by
  dsimp only
  let k : ℕ := (P.α + 1) / 2
  have hα_eq : P.α + 1 = 2 * k := by have := P.hα4; omega
  have hk_odd : Odd k := ⟨P.α / 4, by have := P.hα4; omega⟩
  have hk_pos : 0 < k := by rcases hk_odd with ⟨j, hj⟩; omega
  have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
  have hp_sub_pos : 0 < P.p - 1 := Nat.sub_pos_of_lt P.hp_prime.one_lt
  let A_part : ℕ := ∑ i ∈ range k, P.p ^ i
  let B_part : ℕ := P.p ^ k + 1
  have hA_geom : (P.p - 1) * A_part = P.p ^ k - 1 := by
    have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime (k - 1)
    rw [sigma_one_prime_pow P.hp_prime, Nat.sub_add_cancel hk_pos] at h1
    change 1 + (P.p - 1) * A_part = P.p ^ k at h1
    omega
  have hA_pos : 0 < A_part :=
    Finset.sum_pos (fun i _ ↦ pow_pos P.hp_prime.pos i) ⟨0, mem_range.mpr hk_pos⟩
  have hA_odd : Odd A_part := odd_geom_sum_of_odd_snpc hp_odd hk_odd
  have hB_even : Even B_part := by
    rcases hp_odd.pow (n := k) with ⟨t, ht⟩
    exact ⟨t + 1, by dsimp only [B_part]; omega⟩
  obtain ⟨B', hB'_eq⟩ := even_iff_two_dvd.mp hB_even
  have hB'_pos : 0 < B' := by have : 0 < B_part := Nat.succ_pos _; omega
  have hAB_eq_sigma : A_part * B_part = σ 1 (P.p ^ P.α) := by
    refine Nat.mul_left_cancel hp_sub_pos ?_
    have hL : (P.p - 1) * (A_part * B_part) = (P.p ^ k - 1) * (P.p ^ k + 1) := by
      rw [← mul_assoc, hA_geom]
    have hsq : (P.p ^ k - 1) * (P.p ^ k + 1) = P.p ^ (2 * k) - 1 := by
      have hdiff := Nat.sq_sub_sq (P.p ^ k) 1
      rw [one_pow, ← pow_mul, mul_comm k 2] at hdiff
      linarith [hdiff]
    have hR : (P.p - 1) * σ 1 (P.p ^ P.α) = P.p ^ (2 * k) - 1 := by
      have h1 := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
      rw [hα_eq] at h1
      omega
    rw [hL, hsq, hR]
  have hAB'_eq : A_part * B' = P.s * P.v ^ 2 := by
    have h2 : 2 * (A_part * B') = 2 * (P.s * P.v ^ 2) := by
      calc
        2 * (A_part * B') = A_part * (2 * B') := by ring
        _ = A_part * B_part := by rw [← hB'_eq]
        _ = σ 1 (P.p ^ P.α) := hAB_eq_sigma
        _ = 2 * P.s * P.v ^ 2 := P.hsigma_p
        _ = 2 * (P.s * P.v ^ 2) := by ring
    omega
  have hcop_AB' : Nat.Coprime A_part B' := by
    refine Nat.coprime_of_dvd fun r hr hrA hrB' ↦ ?_
    have hr_sub : r ∣ P.p ^ k - 1 := by
      rw [← hA_geom]; exact dvd_mul_of_dvd_right hrA (P.p - 1)
    have hr_add : r ∣ P.p ^ k + 1 := by
      change r ∣ B_part; rw [hB'_eq]; exact dvd_mul_of_dvd_right hrB' 2
    have hpk1 : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p P.hp_prime.pos
    have h2eq : (P.p ^ k - 1) + 2 = P.p ^ k + 1 := by omega
    have hr2 : r ∣ 2 := (Nat.dvd_add_right hr_sub).mp (h2eq.symm ▸ hr_add)
    have hr_eq2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr2
    rw [hr_eq2] at hrA
    exact (Nat.not_even_iff_odd.mpr hA_odd) (even_iff_two_dvd.mpr hrA)
  obtain ⟨sA, x, hsA_pos, hx_pos, hx2sA, hsA_sf⟩ := Nat.sq_mul_squarefree_of_pos hA_pos
  obtain ⟨sB, y, hsB_pos, hy_pos, hy2sB, hsB_sf⟩ := Nat.sq_mul_squarefree_of_pos hB'_pos
  have hcop_s : Nat.Coprime sA sB :=
    hcop_AB'.coprime_dvd_left ⟨x ^ 2, by rw [← hx2sA, mul_comm]⟩
      |>.coprime_dvd_right ⟨y ^ 2, by rw [← hy2sB, mul_comm]⟩
  have hsAB_sf : Squarefree (sA * sB) :=
    Nat.squarefree_mul_iff.mpr ⟨hcop_s, hsA_sf, hsB_sf⟩
  have hprod_eq : (sA * sB) * (x * y) ^ 2 = P.s * P.v ^ 2 := by
    calc
      (sA * sB) * (x * y) ^ 2 = (x ^ 2 * sA) * (y ^ 2 * sB) := by ring
      _ = A_part * B' := by rw [hx2sA, hy2sB]
      _ = P.s * P.v ^ 2 := hAB'_eq
  obtain ⟨hs_eq, hv_eq⟩ :=
    sqfree_eq_of_mul_sq_eq_snpc hsAB_sf P.hs_squarefree (Nat.mul_pos hx_pos hy_pos) P.hv_pos hprod_eq
  refine ⟨sA, x, sB, y, hsA_sf, hsB_sf, hsA_pos, hx_pos, hsB_pos, hy_pos,
    hα_eq, hk_odd, hs_eq.symm, hv_eq.symm, ?_, ?_, ?_⟩
  · calc
      P.p ^ k + 1 = 2 * B' := hB'_eq
      _ = 2 * (y ^ 2 * sB) := by rw [hy2sB]
      _ = 2 * sB * y ^ 2 := by ring
  · calc
      P.p ^ k - 1 = (P.p - 1) * A_part := hA_geom.symm
      _ = (P.p - 1) * (x ^ 2 * sA) := by rw [hx2sA]
      _ = (P.p - 1) * sA * x ^ 2 := by ring
  · intro hα5
    have hk3 : 3 ≤ k := by omega
    refine ⟨hk3, ?_⟩
    have hA_gt1 : 1 < A_part := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ range k := by
        intro i hi
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl <;> exact mem_range.mpr (by omega)
      have hsum_le := Finset.sum_le_sum_of_subset (f := fun i ↦ P.p ^ i) hsub
      rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hsum_le
      have hp2 := P.hp_prime.two_le
      omega
    have hmul_eq : sA * x ^ 2 = A_part := by rw [← hx2sA, mul_comm]
    omega

/-- Euler component specialization of Pasten Dec 2026 (uniform in `ω(n) → ∞`): super-polynomial
radical growth on `rad(s * v)` (all `α`) and on `rad(s_B * y)` and `rad(s_A * x)` (`5 ≤ α`). -/
theorem opn_euler_component_radical_superpoly_of_pasten_dec2026
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) {A : ℝ} (hA : 0 < A) :
    ∃ cA : ℝ, 0 < cA ∧ ∀ (n : ℕ) (P : OddPerfectParams n),
      cA * (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ)) ^ A ≤
        2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ) ∧
      (5 ≤ P.α →
        let k := (P.α + 1) / 2
        ∃ sA x sB y : ℕ,
          3 ≤ k ∧ P.α + 1 = 2 * k ∧ 1 < sA * x ^ 2 ∧
          P.s = sA * sB ∧ P.v = x * y ∧
          P.p ^ k + 1 = 2 * sB * y ^ 2 ∧
          P.p ^ k - 1 = (P.p - 1) * sA * x ^ 2 ∧
          cA * ((k : ℝ) * Real.log (P.p : ℝ)) ^ A ≤
            2 * (P.p : ℝ) * (radical (sB * y) : ℝ) ∧
          cA * ((k : ℝ) * Real.log (P.p : ℝ)) ^ A ≤
            (P.p : ℝ) ^ 2 * (radical (sA * x) : ℝ)) := by
  obtain ⟨hK, habc⟩ := pasten_dec2026_imp_subexponential_abc_pure hPasten (one_div_pos.mpr hA)
  let K : ℝ := Real.exp (C * Real.exp (C / (1 / A)) / Real.log (Real.log 3))
  refine ⟨K ^ (-A), Real.rpow_pos_of_pos hK (-A), fun n P ↦ ?_⟩
  have hp1_pos : 0 < P.p - 1 := Nat.sub_pos_of_lt P.hp_prime.one_lt
  have hlogp_nonneg : 0 ≤ Real.log (P.p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast P.hp_prime.one_le)
  refine ⟨?_, ?_⟩
  · let y : ℕ := (P.p - 1) * σ 1 (P.p ^ P.α)
    let z : ℕ := P.p ^ (P.α + 1)
    have hσ_pos : 0 < σ 1 (P.p ^ P.α) := sigma_one_prime_pow_pos_snpc P.hp_prime P.α
    have hy_pos : 0 < y := Nat.mul_pos hp1_pos hσ_pos
    have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have habc_inst := habc 1 y z Nat.one_pos hy_pos hadd (Nat.coprime_one_left y)
    have hrad_σ : radical (σ 1 (P.p ^ P.α)) ≤ 2 * radical (P.s * P.v) := by
      rw [P.hsigma_p, mul_assoc]
      have h1 := radical_mul_le (by decide : 2 ≠ 0)
        (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
      have h2 : radical 2 = 2 := by
        simpa only [pow_one] using radical_prime_pow_snpc Nat.prime_two (by decide : 1 ≠ 0)
      have h3 : radical (P.s * P.v ^ 2) = radical (P.s * P.v) := by
        unfold radical
        rw [Nat.primeFactors_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'),
          Nat.primeFactors_pow P.v (by decide : 2 ≠ 0),
          ← Nat.primeFactors_mul P.hs_pos.ne' P.hv_pos.ne']
      rw [h2, h3] at h1; exact h1
    have hrad_le : radical (1 * y * z) ≤ 2 * P.p ^ 2 * radical (P.s * P.v) := by
      rw [one_mul]
      have h1 := radical_mul_le hy_pos.ne' (pow_ne_zero (P.α + 1) P.hp_prime.ne_zero)
      have h2 := radical_mul_le hp1_pos.ne' hσ_pos.ne'
      have h3 : radical (P.p - 1) ≤ P.p := (radical_le_self_snpc hp1_pos).trans (Nat.sub_le P.p 1)
      have h4 : radical z = P.p := radical_prime_pow_snpc P.hp_prime (Nat.succ_ne_zero P.α)
      calc
        radical (y * z) ≤ radical y * P.p := by rwa [h4] at h1
        _ ≤ (P.p * (2 * radical (P.s * P.v))) * P.p :=
            Nat.mul_le_mul_right P.p (h2.trans (Nat.mul_le_mul h3 hrad_σ))
        _ = 2 * P.p ^ 2 * radical (P.s * P.v) := by ring
    have hrad_leR : (radical (1 * y * z) : ℝ) ≤ 2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ) := by
      exact_mod_cast hrad_le
    have hlog_z : Real.log (z : ℝ) = ((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) := by
      simp only [z, Nat.cast_pow, Real.log_pow]
    have hkey : ((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ) ≤
        K * (2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ (1 / A) := by
      rw [← hlog_z]
      exact habc_inst.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_leR (one_div_pos.mpr hA).le) hK.le)
    exact rpow_invert_bound_snpc hA hK (mul_nonneg (Nat.cast_nonneg _) hlogp_nonneg)
      (by positivity) hkey
  · intro hα5
    dsimp only
    let k : ℕ := (P.α + 1) / 2
    obtain ⟨sA, x, sB, y, _, _, hsA_pos, hx_pos, hsB_pos, hy_pos,
      hα_eq, _, hs_eq, hv_eq, hB_eq, hA_eq, h5_imp⟩ := euler_component_factorization P
    obtain ⟨hk3, hA_gt1⟩ := h5_imp hα5
    have hk_ne0 : k ≠ 0 := by omega
    refine ⟨sA, x, sB, y, hk3, hα_eq, hA_gt1, hs_eq, hv_eq, hB_eq, hA_eq, ?_, ?_⟩
    · have hpk_pos : 0 < P.p ^ k := pow_pos P.hp_prime.pos k
      have haddB : 1 + P.p ^ k = 2 * sB * y ^ 2 := by rw [add_comm]; exact hB_eq
      have habcB := habc 1 (P.p ^ k) (2 * sB * y ^ 2) Nat.one_pos hpk_pos haddB
        (Nat.coprime_one_left _)
      have hradB : radical (1 * P.p ^ k * (2 * sB * y ^ 2)) ≤ 2 * P.p * radical (sB * y) := by
        rw [one_mul]
        have h1 := radical_mul_le hpk_pos.ne' (by positivity : 2 * sB * y ^ 2 ≠ 0)
        have h2 : radical (P.p ^ k) = P.p := radical_prime_pow_snpc P.hp_prime hk_ne0
        have h3 : radical (2 * sB * y ^ 2) ≤ 2 * radical (sB * y) := by
          rw [mul_assoc]
          have h3a := radical_mul_le (by decide : 2 ≠ 0) (by positivity : sB * y ^ 2 ≠ 0)
          have h3b : radical 2 = 2 := by
            simpa only [pow_one] using radical_prime_pow_snpc Nat.prime_two (by decide : 1 ≠ 0)
          have h3c : radical (sB * y ^ 2) = radical (sB * y) := by
            unfold radical
            rw [Nat.primeFactors_mul hsB_pos.ne' (pow_ne_zero 2 hy_pos.ne'),
              Nat.primeFactors_pow y (by decide : 2 ≠ 0),
              ← Nat.primeFactors_mul hsB_pos.ne' hy_pos.ne']
          rw [h3b, h3c] at h3a; exact h3a
        calc
          radical (P.p ^ k * (2 * sB * y ^ 2))
              ≤ P.p * radical (2 * sB * y ^ 2) := by rwa [h2] at h1
          _ ≤ P.p * (2 * radical (sB * y)) := Nat.mul_le_mul_left P.p h3
          _ = 2 * P.p * radical (sB * y) := by ring
      have hradB_R : (radical (1 * P.p ^ k * (2 * sB * y ^ 2)) : ℝ) ≤
          2 * (P.p : ℝ) * (radical (sB * y) : ℝ) := by exact_mod_cast hradB
      have hlog_le : (k : ℝ) * Real.log (P.p : ℝ) ≤ Real.log ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
        have hpk_le : ((P.p ^ k : ℕ) : ℝ) ≤ ((2 * sB * y ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (show P.p ^ k ≤ 2 * sB * y ^ 2 by omega)
        simpa only [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by exact_mod_cast hpk_pos) hpk_le
      have hkeyB : (k : ℝ) * Real.log (P.p : ℝ) ≤
          K * (2 * (P.p : ℝ) * (radical (sB * y) : ℝ)) ^ (1 / A) :=
        hlog_le.trans (habcB.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hradB_R (one_div_pos.mpr hA).le) hK.le))
      exact rpow_invert_bound_snpc hA hK (mul_nonneg (Nat.cast_nonneg _) hlogp_nonneg)
        (by positivity) hkeyB
    · have hpk_ge1 : 1 ≤ P.p ^ k := Nat.one_le_pow k P.p P.hp_prime.pos
      have haddA : 1 + (P.p - 1) * sA * x ^ 2 = P.p ^ k := by
        rw [← hA_eq]; exact Nat.add_sub_of_le hpk_ge1
      have hbA_pos : 0 < (P.p - 1) * sA * x ^ 2 := by positivity
      have habcA := habc 1 ((P.p - 1) * sA * x ^ 2) (P.p ^ k) Nat.one_pos hbA_pos haddA
        (Nat.coprime_one_left _)
      have hradA : radical (1 * ((P.p - 1) * sA * x ^ 2) * P.p ^ k) ≤
          P.p ^ 2 * radical (sA * x) := by
        rw [one_mul]
        have h1 := radical_mul_le hbA_pos.ne' (pow_ne_zero k P.hp_prime.ne_zero)
        have h2 : radical (P.p ^ k) = P.p := radical_prime_pow_snpc P.hp_prime hk_ne0
        have h3 : radical ((P.p - 1) * sA * x ^ 2) ≤ P.p * radical (sA * x) := by
          rw [mul_assoc]
          have h3a := radical_mul_le hp1_pos.ne' (by positivity : sA * x ^ 2 ≠ 0)
          have h3b : radical (P.p - 1) ≤ P.p :=
            (radical_le_self_snpc hp1_pos).trans (Nat.sub_le P.p 1)
          have h3c : radical (sA * x ^ 2) = radical (sA * x) := by
            unfold radical
            rw [Nat.primeFactors_mul hsA_pos.ne' (pow_ne_zero 2 hx_pos.ne'),
              Nat.primeFactors_pow x (by decide : 2 ≠ 0),
              ← Nat.primeFactors_mul hsA_pos.ne' hx_pos.ne']
          rw [h3c] at h3a
          exact h3a.trans (Nat.mul_le_mul_right _ h3b)
        calc
          radical (((P.p - 1) * sA * x ^ 2) * P.p ^ k)
              ≤ radical ((P.p - 1) * sA * x ^ 2) * P.p := by rwa [h2] at h1
          _ ≤ (P.p * radical (sA * x)) * P.p := Nat.mul_le_mul_right P.p h3
          _ = P.p ^ 2 * radical (sA * x) := by ring
      have hradA_R : (radical (1 * ((P.p - 1) * sA * x ^ 2) * P.p ^ k) : ℝ) ≤
          (P.p : ℝ) ^ 2 * (radical (sA * x) : ℝ) := by exact_mod_cast hradA
      have hlog_pk : Real.log ((P.p ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (P.p : ℝ) := by
        simp only [Nat.cast_pow, Real.log_pow]
      have hkeyA : (k : ℝ) * Real.log (P.p : ℝ) ≤
          K * ((P.p : ℝ) ^ 2 * (radical (sA * x) : ℝ)) ^ (1 / A) := by
        rw [← hlog_pk]
        exact habcA.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hradA_R (one_div_pos.mpr hA).le) hK.le)
      exact rpow_invert_bound_snpc hA hK (mul_nonneg (Nat.cast_nonneg _) hlogp_nonneg)
        (by positivity) hkeyA

/-- **Global Pasten Dec 2026 sub-exponential radical bound (uniform in `ω(n) → ∞`)**:
for every `ε > 0`, there is a universal constant `K > 0` (independent of `ω(n)`) such that for
every odd perfect number `n`:
1. `log n ≤ K * rad(n) ^ ε`,
2. `Ω(n) * log p₁(n) ≤ K * rad(n) ^ ε`,
3. `(v_q(n) + 1) * log q ≤ K * rad(n) ^ ε` for every prime `q ∈ n.primeFactors`. -/
theorem opn_global_log_subexp_radical_of_pasten_dec2026
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      Real.log (n : ℝ) ≤ K * (radical n : ℝ) ^ ε ∧
      (n.primeFactorsList.length : ℝ) * Real.log (n.minFac : ℝ) ≤ K * (radical n : ℝ) ^ ε ∧
      ∀ q ∈ n.primeFactors,
        ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤ K * (radical n : ℝ) ^ ε := by
  obtain ⟨hK₁, habc⟩ :=
    pasten_dec2026_imp_subexponential_abc_pure hPasten (show 0 < ε / 4 by positivity)
  let K₁ : ℝ := Real.exp (C * Real.exp (C / (ε / 4)) / Real.log (Real.log 3))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K : ℝ := max K₁ (2 * K₁ / (ε * Real.log 2))
  have hK_pos : 0 < K := lt_of_lt_of_le hK₁ (le_max_left _ _)
  refine ⟨K, hK_pos, fun n hodd hperf ↦ ?_⟩
  have hrad_ge1 : (1 : ℝ) ≤ (radical n : ℝ) := by exact_mod_cast radical_pos_snpc n
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := by linarith
  have hcomp : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        K₁ * (radical n : ℝ) ^ (ε / 2) := by
    intro q hq
    obtain ⟨hq_pr, _, hq3, _⟩ := (opn_prime_props_snpc hodd hperf).2 q hq
    let e : ℕ := n.factorization q
    let y : ℕ := (q - 1) * σ 1 (q ^ e)
    let z : ℕ := q ^ (e + 1)
    have hq1_pos : 0 < q - 1 := by omega
    have hσ_pos : 0 < σ 1 (q ^ e) := sigma_one_prime_pow_pos_snpc hq_pr e
    have hy_pos : 0 < y := Nat.mul_pos hq1_pos hσ_pos
    have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow hq_pr e
    have hinst := habc 1 y z Nat.one_pos hy_pos hadd (Nat.coprime_one_left y)
    have hrad_sq : (radical (1 * y * z) : ℝ) ≤ (radical n : ℝ) ^ 2 := by
      exact_mod_cast (opn_component_abc_radical_le hodd hperf hq).2
    have hpow_eq : ((radical n : ℝ) ^ (2 : ℕ)) ^ (ε / 4) = (radical n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast (radical n : ℝ) 2, ← Real.rpow_mul hrad_pos.le]
      congr 1; norm_num; ring
    have hlog_z : Real.log (z : ℝ) = ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
      simp only [z, Nat.cast_pow, Real.log_pow]
    rw [← hlog_z]
    calc
      Real.log (z : ℝ) ≤ K₁ * (radical (1 * y * z) : ℝ) ^ (ε / 4) := hinst
      _ ≤ K₁ * ((radical n : ℝ) ^ 2) ^ (ε / 4) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_sq (by positivity)) hK₁.le
      _ = K₁ * (radical n : ℝ) ^ (ε / 2) := by rw [hpow_eq]
  have hω_bound : (n.primeFactors.card : ℝ) ≤
      (2 / (ε * Real.log 2)) * (radical n : ℝ) ^ (ε / 2) := by
    have h2pow : 2 ^ n.primeFactors.card ≤ radical n := by
      unfold radical
      calc
        2 ^ n.primeFactors.card = ∏ _q ∈ n.primeFactors, 2 := (Finset.prod_const 2).symm
        _ ≤ ∏ q ∈ n.primeFactors, q :=
            Finset.prod_le_prod fun q hq ↦ (Nat.prime_of_mem_primeFactors hq).two_le
    have h2powR : ((2 : ℝ) ^ n.primeFactors.card) ≤ (radical n : ℝ) := by exact_mod_cast h2pow
    have hlog_ω : (n.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (radical n : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ n.primeFactors.card) h2powR
      rwa [Real.log_pow] at h
    have hlog_rpow : (ε / 2) * Real.log (radical n : ℝ) ≤ (radical n : ℝ) ^ (ε / 2) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hrad_pos (ε / 2))
      rw [Real.log_rpow hrad_pos (ε / 2)] at h
      linarith
    have hmul : (n.primeFactors.card : ℝ) * (ε * Real.log 2) ≤ 2 * (radical n : ℝ) ^ (ε / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ω (by positivity : 0 ≤ ε / 2)
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hε hlog2_pos)]
    linarith
  have hlog_n_le : Real.log (n : ℝ) ≤ K * (radical n : ℝ) ^ ε := by
    have hsum_le : Real.log (n : ℝ) ≤
        (n.primeFactors.card : ℝ) * (K₁ * (radical n : ℝ) ^ (ε / 2)) := by
      rw [opn_log_eq_sum_factorization hperf]
      calc
        ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
            ≤ ∑ q ∈ n.primeFactors, ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
              have hle : (n.factorization q : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_succ _
              exact mul_le_mul_of_nonneg_right hle (Real.log_nonneg hq1)
        _ ≤ ∑ _q ∈ n.primeFactors, (K₁ * (radical n : ℝ) ^ (ε / 2)) :=
            Finset.sum_le_sum hcomp
        _ = (n.primeFactors.card : ℝ) * (K₁ * (radical n : ℝ) ^ (ε / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hprod_rpow : (radical n : ℝ) ^ (ε / 2) * (radical n : ℝ) ^ (ε / 2) =
        (radical n : ℝ) ^ ε := by
      rw [← Real.rpow_add hrad_pos, add_halves]
    calc
      Real.log (n : ℝ)
          ≤ (n.primeFactors.card : ℝ) * (K₁ * (radical n : ℝ) ^ (ε / 2)) := hsum_le
      _ ≤ ((2 / (ε * Real.log 2)) * (radical n : ℝ) ^ (ε / 2)) *
            (K₁ * (radical n : ℝ) ^ (ε / 2)) :=
          mul_le_mul_of_nonneg_right hω_bound (by positivity)
      _ = (2 * K₁ / (ε * Real.log 2)) *
            ((radical n : ℝ) ^ (ε / 2) * (radical n : ℝ) ^ (ε / 2)) := by ring
      _ = (2 * K₁ / (ε * Real.log 2)) * (radical n : ℝ) ^ ε := by rw [hprod_rpow]
      _ ≤ K * (radical n : ℝ) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hrad_pos.le _)
  refine ⟨hlog_n_le, (opn_bigOmega_mul_log_minFac_le_log hodd hperf).trans hlog_n_le, fun q hq ↦ ?_⟩
  have hrp_le : (radical n : ℝ) ^ (ε / 2) ≤ (radical n : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hrad_ge1 (by linarith)
  calc
    ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ)
        ≤ K₁ * (radical n : ℝ) ^ (ε / 2) := hcomp q hq
    _ ≤ K * (radical n : ℝ) ^ ε :=
        mul_le_mul (le_max_left _ _) hrp_le (Real.rpow_nonneg hrad_pos.le _) hK_pos.le

/-- **Global Pasten Dec 2026 super-polynomial radical lower bound (uniform in `ω(n) → ∞`)**:
for every `B > 0`, there exists `cB > 0` such that every odd perfect number `n` satisfies
`cB * (log n)^B ≤ rad(n)` and `cB * (Ω(n) * log p₁(n))^B ≤ rad(n)`. -/
theorem opn_global_radical_superpoly_of_pasten_dec2026
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) {B : ℝ} (hB : 0 < B) :
    ∃ cB : ℝ, 0 < cB ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      cB * (Real.log (n : ℝ)) ^ B ≤ (radical n : ℝ) ∧
      cB * ((n.primeFactorsList.length : ℝ) * Real.log (n.minFac : ℝ)) ^ B ≤ (radical n : ℝ) := by
  obtain ⟨K, hK, hglobal⟩ :=
    opn_global_log_subexp_radical_of_pasten_dec2026 hPasten (one_div_pos.mpr hB)
  refine ⟨K ^ (-B), Real.rpow_pos_of_pos hK (-B), fun n hodd hperf ↦ ?_⟩
  obtain ⟨hlogn, hΩlog, _⟩ := hglobal n hodd hperf
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hperf.2
  have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
    exact_mod_cast (opn_prime_props_snpc hodd hperf).1
  have hΩ_nn : 0 ≤ (n.primeFactorsList.length : ℝ) * Real.log (n.minFac : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  exact ⟨rpow_invert_bound_snpc hB hK (Real.log_nonneg hn1) (Nat.cast_nonneg _) hlogn,
    rpow_invert_bound_snpc hB hK hΩ_nn (Nat.cast_nonneg _) hΩlog⟩

/-! ### Block 2 — Unconditional `BigOmega` / `Squarefull` / Max-Exponent / `1`-Restrained Bridges -/

private lemma euler_params_factorization_snpc {n : ℕ} (_hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors ∧
    n.factorization P.p = P.α ∧
    1 ≤ P.α ∧
    (∀ q ∈ n.primeFactors, q ≠ P.p → n.factorization q = 2 * P.m.factorization q) ∧
    (n.primeFactors.filter (fun q ↦ Odd (n.factorization q))) = {P.p} := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_mem : P.p ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_self _ _
  have hp_ndvd_m : ¬ (P.p ∣ P.m) := fun hd ↦
    P.hp_prime.not_dvd_one (P.hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hd)
  have hp_fact : n.factorization P.p = P.α := by
    rw [show n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p from
      congrArg (fun x ↦ x.factorization P.p) P.hn_eq]
    rw [Nat.factorization_mul hpα0 hm20, add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
  have hq_fact : ∀ q ∈ n.primeFactors, q ≠ P.p → n.factorization q = 2 * P.m.factorization q := by
    intro q _ hqp
    rw [show n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q from
      congrArg (fun x ↦ x.factorization q) P.hn_eq]
    rw [Nat.factorization_mul hpα0 hm20, add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
      Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hodd_set : n.primeFactors.filter (fun q ↦ Odd (n.factorization q)) = {P.p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hqm, hq_odd⟩
      by_contra hqp
      have hf := hq_fact q hqm hqp
      have hev : Even (n.factorization q) := ⟨P.m.factorization q, by omega⟩
      exact (Nat.not_even_iff_odd.mpr hq_odd) hev
    · rintro rfl
      exact ⟨hp_mem, hp_fact ▸ (Nat.odd_iff.mpr (by have := P.hα4; omega))⟩
  exact ⟨hp_mem, hp_fact, hα1, hq_fact, hodd_set⟩

/-- **Unconditional pure-`ℕ` max-exponent lower bound from `51/19` (`odd_perfect_bigOmega_ge_51_19`)**:
writing `H = {q ∈ n.primeFactors | 2 < v_q(n)}`, every odd perfect number satisfies:
1. `13 * ω + 38 * |H| ≤ 19 * (∑_{q ∈ H} v_q) + 96` (and `+ 77` when `H = ∅` or `P.α = 1`),
2. `13 * ω + 38 * |H| ≤ 19 * |H| * H.sup v + 96`,
3. `H = ∅ → ω ≤ 5`,
4. `6 ≤ ω → ∃ q ∈ H, 13 * ω + 38 * |H| ≤ 19 * |H| * v_q + 96`. -/
theorem opn_max_exp_lower_of_bigOmega_51_19 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    let H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
    13 * n.primeFactors.card + 38 * H.card ≤ 19 * (∑ q ∈ H, n.factorization q) + 96 ∧
    13 * n.primeFactors.card + 38 * H.card ≤ 19 * H.card * (H.sup n.factorization) + 96 ∧
    (H = ∅ → n.primeFactors.card ≤ 5) ∧
    (6 ≤ n.primeFactors.card →
      ∃ q ∈ H, 13 * n.primeFactors.card + 38 * H.card ≤ 19 * H.card * n.factorization q + 96) := by
  dsimp only
  set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  set S_le2 := n.primeFactors.filter (fun q ↦ ¬ (2 < n.factorization q))
  have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
  unfold omega bigOmega at h51
  rw [primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne'] at h51
  have hcard_split : H.card + S_le2.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun q ↦ 2 < n.factorization q)
  have hsum_split :
      (∑ q ∈ H, n.factorization q) + (∑ q ∈ S_le2, n.factorization q) =
        ∑ q ∈ n.primeFactors, n.factorization q :=
    Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q ↦ 2 < n.factorization q)
      n.factorization
  have hS_sum : ∑ q ∈ S_le2, n.factorization q ≤ 2 * S_le2.card := by
    calc
      ∑ q ∈ S_le2, n.factorization q ≤ ∑ _q ∈ S_le2, 2 :=
        Finset.sum_le_sum fun q hq ↦ by have := (Finset.mem_filter.mp hq).2; omega
      _ = 2 * S_le2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_bound :
      13 * n.primeFactors.card + 38 * H.card ≤ 19 * (∑ q ∈ H, n.factorization q) + 96 := by
    omega
  have hsum_le_sup : ∑ q ∈ H, n.factorization q ≤ H.card * H.sup n.factorization := by
    calc
      ∑ q ∈ H, n.factorization q ≤ ∑ _q ∈ H, H.sup n.factorization :=
        Finset.sum_le_sum fun q hq ↦ Finset.le_sup (f := n.factorization) hq
      _ = H.card * H.sup n.factorization := by rw [Finset.sum_const, smul_eq_mul]
  have hsup_bound :
      13 * n.primeFactors.card + 38 * H.card ≤ 19 * H.card * H.sup n.factorization + 96 := by
    have : 19 * (∑ q ∈ H, n.factorization q) ≤ 19 * H.card * H.sup n.factorization := by
      have := Nat.mul_le_mul_left 19 hsum_le_sup
      linarith
    omega
  have hempty : H = ∅ → n.primeFactors.card ≤ 5 := by
    intro hH0
    obtain ⟨P⟩ := canonical_decomposition n hodd hperf
    obtain ⟨hp_mem, hp_fact, _, _, _⟩ := euler_params_factorization_snpc hperf P
    have hα_not_gt2 : ¬ (2 < n.factorization P.p) := by
      intro hgt
      have : P.p ∈ H := Finset.mem_filter.mpr ⟨hp_mem, hgt⟩
      rw [hH0] at this
      exact Finset.notMem_empty _ this
    have hα1 : P.α = 1 := by have := P.hα4; omega
    have hp_S : P.p ∈ S_le2 := Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
    have hS_sum_sharp : ∑ q ∈ S_le2, n.factorization q + 1 ≤ 2 * S_le2.card := by
      rw [← Finset.add_sum_erase _ _ hp_S, hp_fact, hα1]
      have herase : ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ 2 * (S_le2.erase P.p).card := by
        calc
          ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ ∑ _q ∈ S_le2.erase P.p, 2 :=
            Finset.sum_le_sum fun q hq ↦ by
              have := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2; omega
          _ = 2 * (S_le2.erase P.p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hce := Finset.card_erase_add_one hp_S
      omega
    rw [hH0, Finset.card_empty] at hcard_split
    rw [hH0, Finset.sum_empty] at hsum_split
    omega
  refine ⟨hsum_bound, hsup_bound, hempty, fun hω6 ↦ ?_⟩
  have hH_ne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hempty hemp
    omega
  obtain ⟨q, hqH, hq_max⟩ := Finset.exists_mem_eq_sup H hH_ne n.factorization
  exact ⟨q, hqH, hq_max ▸ hsup_bound⟩

/-- Sharp `α = 1` specialization of `opn_max_exp_lower_of_bigOmega_51_19`, tightening `+ 96` to
`+ 77` (`descartesSpoof` has `ω = 6, H = ∅, α = 1`, violating `13 * 6 = 78 > 77`). -/
theorem opn_max_exp_lower_of_bigOmega_51_19_alpha_one (n : ℕ) (P : OddPerfectParams n)
    (hodd : Odd n) (hperf : Nat.Perfect n) (hα1 : P.α = 1) :
    let H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
    13 * n.primeFactors.card + 38 * H.card ≤ 19 * (∑ q ∈ H, n.factorization q) + 77 ∧
    13 * n.primeFactors.card + 38 * H.card ≤ 19 * H.card * (H.sup n.factorization) + 77 := by
  dsimp only
  set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  set S_le2 := n.primeFactors.filter (fun q ↦ ¬ (2 < n.factorization q))
  have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
  unfold omega bigOmega at h51
  rw [primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne'] at h51
  have hcard_split : H.card + S_le2.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun q ↦ 2 < n.factorization q)
  have hsum_split :
      (∑ q ∈ H, n.factorization q) + (∑ q ∈ S_le2, n.factorization q) =
        ∑ q ∈ n.primeFactors, n.factorization q :=
    Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q ↦ 2 < n.factorization q)
      n.factorization
  obtain ⟨hp_mem, hp_fact, _, _, _⟩ := euler_params_factorization_snpc hperf P
  have hp_S : P.p ∈ S_le2 := Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
  have hS_sum_sharp : ∑ q ∈ S_le2, n.factorization q + 1 ≤ 2 * S_le2.card := by
    rw [← Finset.add_sum_erase _ _ hp_S, hp_fact, hα1]
    have herase : ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ 2 * (S_le2.erase P.p).card := by
      calc
        ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ ∑ _q ∈ S_le2.erase P.p, 2 :=
          Finset.sum_le_sum fun q hq ↦ by
            have := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2; omega
        _ = 2 * (S_le2.erase P.p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hce := Finset.card_erase_add_one hp_S
    omega
  have hsum_bound :
      13 * n.primeFactors.card + 38 * H.card ≤ 19 * (∑ q ∈ H, n.factorization q) + 77 := by
    omega
  have hsum_le_sup : ∑ q ∈ H, n.factorization q ≤ H.card * H.sup n.factorization := by
    calc
      ∑ q ∈ H, n.factorization q ≤ ∑ _q ∈ H, H.sup n.factorization :=
        Finset.sum_le_sum fun q hq ↦ Finset.le_sup (f := n.factorization) hq
      _ = H.card * H.sup n.factorization := by rw [Finset.sum_const, smul_eq_mul]
  refine ⟨hsum_bound, ?_⟩
  have : 19 * (∑ q ∈ H, n.factorization q) ≤ 19 * H.card * H.sup n.factorization := by
    have := Nat.mul_le_mul_left 19 hsum_le_sup
    linarith
  omega

/-- **Unconditional pure-`ℕ` max-exponent lower bound for `3 ∤ n` from `78/29`**:
every odd perfect number with `3 ∤ n` satisfies `20 * ω + 58 * |H| ≤ 29 * (∑_{q ∈ H} v_q) + 69`,
and since `7 ≤ ω(n)`, `H` is unconditionally nonempty with a witness `q ∈ H` achieving
`20 * ω + 58 * |H| ≤ 29 * |H| * v_q + 69`. -/
theorem opn_not_three_dvd_max_exp_lower_of_bigOmega_78_29
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n) :
    let H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
    20 * n.primeFactors.card + 58 * H.card ≤ 29 * (∑ q ∈ H, n.factorization q) + 69 ∧
    20 * n.primeFactors.card + 58 * H.card ≤ 29 * H.card * (H.sup n.factorization) + 69 ∧
    ∃ q ∈ H, 20 * n.primeFactors.card + 58 * H.card ≤ 29 * H.card * n.factorization q + 69 := by
  dsimp only
  set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  set S_le2 := n.primeFactors.filter (fun q ↦ ¬ (2 < n.factorization q))
  have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hperf h3
  unfold omega bigOmega at h78
  rw [primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne'] at h78
  have hcard_split : H.card + S_le2.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun q ↦ 2 < n.factorization q)
  have hsum_split :
      (∑ q ∈ H, n.factorization q) + (∑ q ∈ S_le2, n.factorization q) =
        ∑ q ∈ n.primeFactors, n.factorization q :=
    Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q ↦ 2 < n.factorization q)
      n.factorization
  have hS_sum : ∑ q ∈ S_le2, n.factorization q ≤ 2 * S_le2.card := by
    calc
      ∑ q ∈ S_le2, n.factorization q ≤ ∑ _q ∈ S_le2, 2 :=
        Finset.sum_le_sum fun q hq ↦ by have := (Finset.mem_filter.mp hq).2; omega
      _ = 2 * S_le2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_bound :
      20 * n.primeFactors.card + 58 * H.card ≤ 29 * (∑ q ∈ H, n.factorization q) + 69 := by
    omega
  have hsum_le_sup : ∑ q ∈ H, n.factorization q ≤ H.card * H.sup n.factorization := by
    calc
      ∑ q ∈ H, n.factorization q ≤ ∑ _q ∈ H, H.sup n.factorization :=
        Finset.sum_le_sum fun q hq ↦ Finset.le_sup (f := n.factorization) hq
      _ = H.card * H.sup n.factorization := by rw [Finset.sum_const, smul_eq_mul]
  have hsup_bound :
      20 * n.primeFactors.card + 58 * H.card ≤ 29 * H.card * H.sup n.factorization + 69 := by
    have : 29 * (∑ q ∈ H, n.factorization q) ≤ 29 * H.card * H.sup n.factorization := by
      have := Nat.mul_le_mul_left 29 hsum_le_sup
      linarith
    omega
  have hω7 : 7 ≤ n.primeFactors.card := seven_le_omega_of_not_three_dvd n hodd hperf h3
  have hH_ne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Finset.sum_empty] at hsum_bound
    omega
  obtain ⟨q, hqH, hq_max⟩ := Finset.exists_mem_eq_sup H hH_ne n.factorization
  exact ⟨hsum_bound, hsup_bound, q, hqH, hq_max ▸ hsup_bound⟩

/-- **`11/4`-style restrained max-exponent lower bound bridge**: given the sharp `11/4`
`n₄`-corrected linear inequality `11 * ω ≤ 4 * Ω + n₄ + 21`, yields
`3 * ω + 4 * |H| ≤ 4 * (∑_{q ∈ H} v_q) + 17` and `3 * ω + 4 * |H| ≤ 4 * |H| * H.sup v + 17`. -/
theorem opn_max_exp_lower_of_bigOmega_11_4 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h11 : 11 * n.primeFactors.card ≤
      4 * (∑ q ∈ n.primeFactors, n.factorization q) +
        (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card + 21) :
    let H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
    3 * n.primeFactors.card + 4 * H.card ≤ 4 * (∑ q ∈ H, n.factorization q) + 17 ∧
    3 * n.primeFactors.card + 4 * H.card ≤ 4 * H.card * (H.sup n.factorization) + 17 ∧
    (6 ≤ n.primeFactors.card →
      ∃ q ∈ H, 3 * n.primeFactors.card + 4 * H.card ≤ 4 * H.card * n.factorization q + 17) := by
  dsimp only
  set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  set S_le2 := n.primeFactors.filter (fun q ↦ ¬ (2 < n.factorization q))
  have hcard_split : H.card + S_le2.card = n.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun q ↦ 2 < n.factorization q)
  have hsum_split :
      (∑ q ∈ H, n.factorization q) + (∑ q ∈ S_le2, n.factorization q) =
        ∑ q ∈ n.primeFactors, n.factorization q :=
    Finset.sum_filter_add_sum_filter_not n.primeFactors (fun q ↦ 2 < n.factorization q)
      n.factorization
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  obtain ⟨hp_mem, hp_fact, _, _, _⟩ := euler_params_factorization_snpc hperf P
  set N4 := n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ n.factorization q = 4)
  have hN4_sub : N4 ⊆ H := fun q hq ↦ by
    obtain ⟨hqm, _, hq4⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqm, by omega⟩
  have hsum_bound :
      3 * n.primeFactors.card + 4 * H.card ≤ 4 * (∑ q ∈ H, n.factorization q) + 17 := by
    by_cases hα1 : P.α = 1
    · have hp_S : P.p ∈ S_le2 := Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
      have hS_sum : ∑ q ∈ S_le2, n.factorization q + 1 ≤ 2 * S_le2.card := by
        rw [← Finset.add_sum_erase _ _ hp_S, hp_fact, hα1]
        have herase : ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ 2 * (S_le2.erase P.p).card := by
          calc
            ∑ q ∈ S_le2.erase P.p, n.factorization q ≤ ∑ _q ∈ S_le2.erase P.p, 2 :=
              Finset.sum_le_sum fun q hq ↦ by
                have := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2; omega
            _ = 2 * (S_le2.erase P.p).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        have hce := Finset.card_erase_add_one hp_S
        omega
      have hN4_le : N4.card ≤ H.card := Finset.card_le_card hN4_sub
      omega
    · have hα5 : 5 ≤ P.α := by have := P.hα4; omega
      have hp_H : P.p ∈ H := Finset.mem_filter.mpr ⟨hp_mem, by omega⟩
      have hp_not_N4 : P.p ∉ N4 := fun h ↦ by
        have := (Finset.mem_filter.mp h).2.2; omega
      have hN4_sub_erase : N4 ⊆ H.erase P.p := fun q hq ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hp_not_N4 (heq ▸ hq), hN4_sub hq⟩
      have hN4_le : N4.card + 1 ≤ H.card := by
        have h1 := Finset.card_le_card hN4_sub_erase
        have h2 := Finset.card_erase_add_one hp_H
        omega
      have hH_pos : 1 ≤ H.card := Finset.card_pos.mpr ⟨P.p, hp_H⟩
      have hS_sum : ∑ q ∈ S_le2, n.factorization q ≤ 2 * S_le2.card := by
        calc
          ∑ q ∈ S_le2, n.factorization q ≤ ∑ _q ∈ S_le2, 2 :=
            Finset.sum_le_sum fun q hq ↦ by have := (Finset.mem_filter.mp hq).2; omega
          _ = 2 * S_le2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
  have hsum_le_sup : ∑ q ∈ H, n.factorization q ≤ H.card * H.sup n.factorization := by
    calc
      ∑ q ∈ H, n.factorization q ≤ ∑ _q ∈ H, H.sup n.factorization :=
        Finset.sum_le_sum fun q hq ↦ Finset.le_sup (f := n.factorization) hq
      _ = H.card * H.sup n.factorization := by rw [Finset.sum_const, smul_eq_mul]
  have hsup_bound :
      3 * n.primeFactors.card + 4 * H.card ≤ 4 * H.card * H.sup n.factorization + 17 := by
    have : 4 * (∑ q ∈ H, n.factorization q) ≤ 4 * H.card * H.sup n.factorization := by
      have := Nat.mul_le_mul_left 4 hsum_le_sup
      linarith
    omega
  refine ⟨hsum_bound, hsup_bound, fun hω6 ↦ ?_⟩
  have hH_ne : H.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.card_empty, Finset.sum_empty] at hsum_bound
    omega
  obtain ⟨q, hqH, hq_max⟩ := Finset.exists_mem_eq_sup H hH_ne n.factorization
  exact ⟨q, hqH, hq_max ▸ hsup_bound⟩

/-- **Super-Norton `Ω(n)` blow-up**: for every `M > 0`, all odd perfect numbers with
sufficiently large `n.minFac` satisfy `M * p₁² / log p₁ < Ω(n)`. -/
theorem opn_bigOmega_super_norton (hSN : SuperNortonHighExpCountStmt) {M : ℝ} (hM : 0 < M) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      M * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) < (n.primeFactorsList.length : ℝ) := by
  let K : ℕ := ⌈2 * M⌉₊ + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_gt : 2 * M < (K : ℝ) := by
    have hle : 2 * M ≤ (⌈2 * M⌉₊ : ℝ) := Nat.le_ceil _
    have hsucc : (K : ℝ) = (⌈2 * M⌉₊ : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    linarith
  obtain ⟨P₀, hP₀⟩ := hSN K hK1 hM
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  refine ⟨P₀, fun n hodd hperf hmin ↦ ?_⟩
  by_cases hω : M * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) < (n.primeFactors.card : ℝ)
  · have hω_le_Ω : n.primeFactors.card ≤ n.primeFactorsList.length := by
      rw [primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne', Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun q hq ↦
        (Nat.prime_of_mem_primeFactors hq).dvd_iff_one_le_factorization hperf.2.ne' |>.mp
          (Nat.dvd_of_mem_primeFactors hq)
    exact hω.trans_le (Nat.cast_le.mpr hω_le_Ω)
  · push Not at hω
    have hH_ge := hP₀ n hodd hperf hmin hω
    set H := n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)
    have hΩ_ge : 2 * K * H.card ≤ n.primeFactorsList.length := by
      rw [primeFactorsList_length_eq_sum_factorization_snpc hperf.2.ne']
      calc
        2 * K * H.card = ∑ _q ∈ H, (2 * K) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ H, n.factorization q :=
            Finset.sum_le_sum fun q hq ↦ (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q ∈ n.primeFactors, n.factorization q :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hΩ_geR : 2 * (K : ℝ) * (H.card : ℝ) ≤ (n.primeFactorsList.length : ℝ) := by
      exact_mod_cast hΩ_ge
    have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (opn_prime_props_snpc hodd hperf).1
    have hscale_pos : 0 < (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) :=
      div_pos (by positivity) (Real.log_pos (by linarith))
    have hquarter : (1 / 4 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤ (H.card : ℝ) := by
      linarith [mul_div_assoc (1 / 2 - 1 / 4 : ℝ) ((n.minFac : ℝ) ^ 2) (Real.log (n.minFac : ℝ))]
    calc
      M * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)
          = M * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) := by ring
      _ < ((K : ℝ) / 2) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) :=
          mul_lt_mul_of_pos_right (by linarith) hscale_pos
      _ = 2 * (K : ℝ) * ((1 / 4 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ))) := by ring
      _ ≤ 2 * (K : ℝ) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hquarter (by positivity)
      _ ≤ (n.primeFactorsList.length : ℝ) := hΩ_geR

/-- **Super-quadratic `log n` blow-up**: for every `M > 0`, all odd perfect numbers with
sufficiently large `n.minFac` satisfy `M * p₁² < log n`. -/
theorem opn_log_super_quadratic (hSN : SuperNortonHighExpCountStmt) {M : ℝ} (hM : 0 < M) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      M * (n.minFac : ℝ) ^ 2 < Real.log (n : ℝ) := by
  obtain ⟨P₀, hP₀⟩ := opn_bigOmega_super_norton hSN hM
  refine ⟨P₀, fun n hodd hperf hmin ↦ ?_⟩
  have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
    exact_mod_cast (opn_prime_props_snpc hodd hperf).1
  have hlp_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by linarith)
  have hlt := hP₀ n hodd hperf hmin
  have hmul : M * (n.minFac : ℝ) ^ 2 < (n.primeFactorsList.length : ℝ) * Real.log (n.minFac : ℝ) :=
    (div_lt_iff₀ hlp_pos).mp hlt
  exact hmul.trans_le (opn_bigOmega_mul_log_minFac_le_log hodd hperf)

/-- **Squarefull-excess vs Norton-scale dichotomy**: for every `M, C > 0`, every odd perfect
number with sufficiently large `n.minFac` satisfies either
`M * p₁² < log (P.m / rad(P.m))` or `C * p₁² / log p₁ < ω(n)`. -/
theorem opn_squarefull_excess_dichotomy (hSN : SuperNortonHighExpCountStmt)
    {M C : ℝ} (hM : 0 < M) (hC : 0 < C) :
    ∃ P₀ : ℕ, ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      M * (n.minFac : ℝ) ^ 2 < Real.log ((P.m / radical P.m : ℕ) : ℝ) ∨
      C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) < (n.primeFactors.card : ℝ) := by
  let K : ℕ := ⌈8 * M⌉₊ + 1
  have hK1 : 1 ≤ K := by dsimp only [K]; omega
  have hK_gt : 8 * M < (K : ℝ) := by
    have hle : 8 * M ≤ (⌈8 * M⌉₊ : ℝ) := Nat.le_ceil _
    have hsucc : (K : ℝ) = (⌈8 * M⌉₊ : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    linarith
  obtain ⟨P₁, hP₁⟩ := hSN K hK1 hC
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  refine ⟨max P₁ 8, fun n P hodd hperf hmin ↦ ?_⟩
  by_cases hω : C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) < (n.primeFactors.card : ℝ)
  · exact Or.inr hω
  · left
    push Not at hω
    have hP1_le : P₁ ≤ n.minFac := (le_max_left P₁ 8).trans hmin
    have hp8 : 8 ≤ n.minFac := (le_max_right P₁ 8).trans hmin
    have hp8R : (8 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hp8
    have hlp_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by linarith)
    have hH_ge := hP₁ n hodd hperf hP1_le hω
    set H := n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
    have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hsub : H.erase P.p ⊆ P.m.primeFactors := by
      intro q hq
      have hne : q ≠ P.p := (Finset.mem_erase.mp hq).1
      have hmem : q ∈ n.primeFactors := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
      rw [(omega_and_radical_eq_of_params n P).1] at hmem
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hlog_quot :
        Real.log ((P.m / radical P.m : ℕ) : ℝ) =
          ∑ q ∈ P.m.primeFactors, ((P.m.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
      rw [prod_div_radical_eq hm_pos.ne', Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro q hq
        exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)
    have hfact_eq : ∀ q ∈ H.erase P.p, n.factorization q = 2 * P.m.factorization q := by
      intro q hq
      have hne : q ≠ P.p := (Finset.mem_erase.mp hq).1
      rw [show n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q from
        congrArg (fun x ↦ x.factorization q) P.hn_eq]
      rw [Nat.factorization_mul hpα_ne hm2_ne, add_apply,
        P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hne, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hlog_ge :
        ((H.erase P.p).card : ℝ) * ((K : ℝ) * Real.log (n.minFac : ℝ)) ≤
          Real.log ((P.m / radical P.m : ℕ) : ℝ) := by
      rw [hlog_quot]
      calc
        ((H.erase P.p).card : ℝ) * ((K : ℝ) * Real.log (n.minFac : ℝ))
            = ∑ _q ∈ H.erase P.p, ((K : ℝ) * Real.log (n.minFac : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ H.erase P.p, ((P.m.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
            have hq_gt : 2 * K < n.factorization q :=
              (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
            have hf := hfact_eq q hq
            have hK_le : (K : ℝ) ≤ ((P.m.factorization q - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show K ≤ P.m.factorization q - 1 by omega)
            have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (q : ℝ) :=
              Real.log_le_log (by linarith)
                (by exact_mod_cast (opn_prime_props_snpc hodd hperf).2 q hq_mem |>.2.2.2)
            exact mul_le_mul hK_le hlog_le hlp_pos.le (Nat.cast_nonneg _)
        _ ≤ ∑ q ∈ P.m.primeFactors, ((P.m.factorization q - 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ ↦ ?_
            have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
            exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hq1)
    have hcard_erase : (H.card : ℝ) - 1 ≤ ((H.erase P.p).card : ℝ) := by
      have hnat : H.card ≤ (H.erase P.p).card + 1 := by
        by_cases hpH : P.p ∈ H
        · have := Finset.card_erase_add_one hpH; omega
        · rw [Finset.erase_eq_of_notMem hpH]; omega
      have hcast : (H.card : ℝ) ≤ ((H.erase P.p).card : ℝ) + 1 := by exact_mod_cast hnat
      linarith
    have hlog_lt_p : Real.log (n.minFac : ℝ) < (n.minFac : ℝ) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans_lt (by linarith)
    have h8_lt_scale : (8 : ℝ) < (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) := by
      rw [lt_div_iff₀ hlp_pos]
      nlinarith
    have herase_gt :
        (1 / 8 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) < ((H.erase P.p).card : ℝ) := by
      have hq4 : (1 / 4 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) ≤ (H.card : ℝ) := by
        linarith [mul_div_assoc (1 / 2 - 1 / 4 : ℝ) ((n.minFac : ℝ) ^ 2) (Real.log (n.minFac : ℝ))]
      linarith
    have hmul_lt :
        M * (n.minFac : ℝ) ^ 2 <
          ((H.erase P.p).card : ℝ) * ((K : ℝ) * Real.log (n.minFac : ℝ)) := by
      have hstep1 :
          M * (n.minFac : ℝ) ^ 2 <
            (1 / 8 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) *
              ((K : ℝ) * Real.log (n.minFac : ℝ)) := by
        have hid :
            (1 / 8 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) *
              ((K : ℝ) * Real.log (n.minFac : ℝ)) =
            ((K : ℝ) / 8) * (n.minFac : ℝ) ^ 2 := by
          field_simp [hlp_pos.ne']
        rw [hid]
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      have hstep2 :
          (1 / 8 : ℝ) * ((n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) *
              ((K : ℝ) * Real.log (n.minFac : ℝ)) <
            ((H.erase P.p).card : ℝ) * ((K : ℝ) * Real.log (n.minFac : ℝ)) :=
        mul_lt_mul_of_pos_right herase_gt
          (mul_pos (lt_trans (mul_pos (by norm_num) hM) hK_gt) hlp_pos)
      exact hstep1.trans hstep2
    exact hmul_lt.trans_le hlog_ge

/-- **Tier-D Radical Smash**: for ANY `C > 0`, `D > 0`, and `β > 0`, all odd perfect numbers
with sufficiently large `n.minFac`, Norton-scale prime count `ω(n) ≤ C p₁² / log p₁`, and
polynomial prime spread `P₁(n) ≤ p₁^D` satisfy `rad(n) < n ^ β` (smashing `rad(n) < n^(1/2)`
all the way to `n^{o(1)}` with zero `abc`, zero Pasten, and zero GRH!). -/
theorem opn_radical_lt_rpow_of_norton_scale_and_poly_spread
    (hSN : SuperNortonHighExpCountStmt) {C D β : ℝ} (hC : 0 < C) (hD : 0 < D) (hβ : 0 < β) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.primeFactors.card : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
      (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D →
      (radical n : ℝ) < (n : ℝ) ^ β := by
  obtain ⟨P₀, hP₀⟩ := opn_log_super_quadratic hSN (M := C * D / β) (by positivity)
  refine ⟨P₀, fun n hodd hperf hmin hω hP₁ ↦ ?_⟩
  have hmf3 : (3 : ℝ) ≤ (n.minFac : ℝ) := by
    exact_mod_cast (opn_prime_props_snpc hodd hperf).1
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by linarith
  have hlp_pos : 0 < Real.log (n.minFac : ℝ) := Real.log_pos (by linarith)
  have hrad_pos : (0 : ℝ) < (radical n : ℝ) := Nat.cast_pos.mpr (radical_pos_snpc n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hperf.2
  have hlog_rad : Real.log (radical n : ℝ) ≤ C * D * (n.minFac : ℝ) ^ 2 := by
    have hsum : Real.log (radical n : ℝ) = ∑ q ∈ n.primeFactors, Real.log (q : ℝ) := by
      unfold radical
      rw [Nat.cast_prod, Real.log_prod]
      intro q hq
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [hsum]
    calc
      ∑ q ∈ n.primeFactors, Real.log (q : ℝ)
          ≤ ∑ _q ∈ n.primeFactors, (D * Real.log (n.minFac : ℝ)) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_pos : (0 : ℝ) < (q : ℝ) :=
              Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hq).pos
            have hq_le : (q : ℝ) ≤ (n.minFac : ℝ) ^ D :=
              (Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_of_mem hq)).trans hP₁
            calc
              Real.log (q : ℝ) ≤ Real.log ((n.minFac : ℝ) ^ D) := Real.log_le_log hq_pos hq_le
              _ = D * Real.log (n.minFac : ℝ) := Real.log_rpow hmf_pos D
      _ = (n.primeFactors.card : ℝ) * (D * Real.log (n.minFac : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ)) * (D * Real.log (n.minFac : ℝ)) :=
            mul_le_mul_of_nonneg_right hω (by positivity)
      _ = C * D * (n.minFac : ℝ) ^ 2 := by field_simp [hlp_pos.ne']
  have hlog_n := hP₀ n hodd hperf hmin
  have hlog_lt : Real.log (radical n : ℝ) < Real.log ((n : ℝ) ^ β) := by
    rw [Real.log_rpow hn_pos β]
    have hmul : C * D * (n.minFac : ℝ) ^ 2 < β * Real.log (n : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hlog_n hβ
      have hlhs : β * (C * D / β * (n.minFac : ℝ) ^ 2) = C * D * (n.minFac : ℝ) ^ 2 := by
        field_simp [hβ.ne']
      linarith
    exact hlog_rad.trans_lt hmul
  exact (Real.log_lt_log_iff hrad_pos (Real.rpow_pos_of_pos hn_pos β)).mp hlog_lt

/-- **Unconditional `1`-restrained linear dichotomy at the unique prime `q₀`** (valid for ALL
`1`-restrained OPNs, ZERO `P₀ ≤ n.minFac`, ZERO external `3^4 ∣ n` hypothesis): combines
Steuerwald's theorem (`no_odd_perfect_squarefree_m`) with `odd_perfect_bigOmega_ge_51_19` to
extract the unique non-Euler prime `q₀ ∈ P.m.primeFactors` with `4 ≤ v_{q₀}(n)` and force
`13 * ω(n) ≤ 19 * v_{q₀}(n) + 19 * P.α + 20`. -/
theorem one_restrained_linear_q0_or_alpha (n : ℕ) (P : OddPerfectParams n)
    (hodd : Odd n) (hperf : Nat.Perfect n) (h1 : IsOneRestrained n) :
    ∃ q₀ ∈ P.m.primeFactors,
      q₀ ≠ P.p ∧
      4 ≤ n.factorization q₀ ∧
      (∀ q ∈ n.primeFactors, q ≠ P.p → q ≠ q₀ → n.factorization q = 2) ∧
      13 * n.primeFactors.card ≤ 19 * n.factorization q₀ + 19 * P.α + 20 := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨hp_mem, hp_fact, _, hq_fact, _⟩ := euler_params_factorization_snpc hperf P
  have hex_sq : ∃ q₀ ∈ P.m.primeFactors, 2 ≤ P.m.factorization q₀ := by
    by_contra hno
    apply no_odd_perfect_squarefree_m n hodd hperf P
    intro q hq
    by_contra hgt
    exact hno ⟨q, hq, by omega⟩
  obtain ⟨q₀, hq₀_m, hq₀_ge2⟩ := hex_sq
  have hq₀_mem : q₀ ∈ n.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1]
    exact Finset.mem_insert_of_mem hq₀_m
  have hq₀_ne_p : q₀ ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq₀_m)
  have hq₀_fact : n.factorization q₀ = 2 * P.m.factorization q₀ := hq_fact q₀ hq₀_mem hq₀_ne_p
  have hvq₀_ge4 : 4 ≤ n.factorization q₀ := by omega
  have hvq₀_ev : Even (n.factorization q₀) := ⟨P.m.factorization q₀, by omega⟩
  set S4 := n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q)
  have hq₀_in_S4 : q₀ ∈ S4 := Finset.mem_filter.mpr ⟨hq₀_mem, hvq₀_ev, hvq₀_ge4⟩
  have hS4_eq : S4 = {q₀} := by
    have hcard1 : S4.card = 1 := le_antisymm h1 (Finset.card_pos.mpr ⟨q₀, hq₀_in_S4⟩)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard1
    have hq₀a : q₀ = a := Finset.mem_singleton.mp (ha ▸ hq₀_in_S4)
    rw [ha, hq₀a]
  have hrest_eq2 : ∀ q ∈ n.primeFactors, q ≠ P.p → q ≠ q₀ → n.factorization q = 2 := by
    intro q hqm hqp hqq₀
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hq_pos : 1 ≤ n.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hqm)
    have hq_ev : Even (n.factorization q) := ⟨P.m.factorization q, by have := hq_fact q hqm hqp; omega⟩
    have hq_lt4 : ¬ (4 ≤ n.factorization q) := by
      intro h4
      have hqS4 : q ∈ S4 := Finset.mem_filter.mpr ⟨hqm, hq_ev, h4⟩
      rw [hS4_eq, Finset.mem_singleton] at hqS4
      exact hqq₀ hqS4
    rcases hq_ev with ⟨j, hj⟩
    omega
  have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
  unfold omega bigOmega at h51
  rw [primeFactorsList_length_eq_sum_factorization_snpc hn0] at h51
  have hq₀_in_erase : q₀ ∈ n.primeFactors.erase P.p := Finset.mem_erase.mpr ⟨hq₀_ne_p, hq₀_mem⟩
  set R := (n.primeFactors.erase P.p).erase q₀
  have hsum_exact :
      ∑ q ∈ n.primeFactors, n.factorization q = P.α + n.factorization q₀ + 2 * R.card := by
    rw [← Finset.add_sum_erase _ _ hp_mem, hp_fact, ← Finset.add_sum_erase _ _ hq₀_in_erase]
    have hR_sum : ∑ q ∈ R, n.factorization q = 2 * R.card := by
      calc
        ∑ q ∈ R, n.factorization q = ∑ _q ∈ R, 2 := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          have h1' := Finset.mem_erase.mp hq
          have h2' := Finset.mem_erase.mp h1'.2
          exact hrest_eq2 q h2'.2 h2'.1 h1'.1
        _ = 2 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hR_sum]; ring
  have hcard_exact : n.primeFactors.card = R.card + 2 := by
    have h1' : (n.primeFactors.erase P.p).card + 1 = n.primeFactors.card :=
      Finset.card_erase_add_one hp_mem
    have h2' : R.card + 1 = (n.primeFactors.erase P.p).card :=
      Finset.card_erase_add_one hq₀_in_erase
    omega
  exact ⟨q₀, hq₀_m, hq₀_ne_p, hvq₀_ge4, hrest_eq2, by omega⟩

/-- **Pure-Mathlib `1`-restrained linear dichotomy at `q₀ = 3`** (valid for ALL `1`-restrained
OPNs with `3 ^ 4 ∣ n`, ZERO `TauCeti`, ZERO `P₀ ≤ n.minFac`): forces
`13 * ω(n) ≤ 19 * v₃(n) + 19 * P.α + 20`, hence `7 * ω(n) ≤ 19 * v₃(n) + 20 ∨ 6 * ω(n) < 19 * P.α`.
Sharp enough that `descartesSpoof` (`ω = 6, v₃ = 2, α = 1`) strictly violates it (`78 > 77`). -/
theorem one_restrained_linear_v3_or_alpha (n : ℕ) (P : OddPerfectParams n)
    (hodd : Odd n) (hperf : Nat.Perfect n) (h1 : IsOneRestrained n) (h34 : 3 ^ 4 ∣ n) :
    4 ≤ n.factorization 3 ∧
    (∀ q ∈ n.primeFactors, q ≠ P.p → q ≠ 3 → n.factorization q = 2) ∧
    13 * n.primeFactors.card ≤ 19 * n.factorization 3 + 19 * P.α + 20 ∧
    (19 * P.α ≤ 6 * n.primeFactors.card → 7 * n.primeFactors.card ≤ 19 * n.factorization 3 + 20) ∧
    (7 * n.primeFactors.card ≤ 19 * n.factorization 3 + 20 ∨ 6 * n.primeFactors.card < 19 * P.α) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨q₀, _, hq₀_ne_p, _, hrest_q₀, hlin_q₀⟩ :=
    one_restrained_linear_q0_or_alpha n P hodd hperf h1
  have h3_dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3 ^ 4) h34
  have h3_mem : 3 ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, h3_dvd⟩
  have hv3_ge4 : 4 ≤ n.factorization 3 := (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mp h34
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hq₀_eq3 : q₀ = 3 := by
    by_contra hne
    have hv3_eq2 := hrest_q₀ 3 h3_mem h3_ne_p (Ne.symm hne)
    omega
  subst hq₀_eq3
  refine ⟨hv3_ge4, hrest_q₀, hlin_q₀, fun hα ↦ by omega, ?_⟩
  by_cases hα : 19 * P.α ≤ 6 * n.primeFactors.card
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- Pure-`ℕ` `1`-restrained arithmetic obstruction #1: `55 ∤ (v₃(n) + 1)` whenever `n` is
`1`-restrained with `3 ^ 4 ∣ n` (since `11 ^ 3 ∣ 3 ^ 55 - 1`, forcing `11 ^ 3 ∣ n`, contradicting
`v₁₁(n) = 2`). -/
theorem one_restrained_not_55_dvd_v3_succ (n : ℕ) (P : OddPerfectParams n)
    (hodd : Odd n) (hperf : Nat.Perfect n) (h1 : IsOneRestrained n) (h34 : 3 ^ 4 ∣ n) :
    ¬ (55 ∣ n.factorization 3 + 1) := by
  intro h55
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨_, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  have h3_dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3 ^ 4) h34
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, h3_dvd⟩
  have h1331_dvd_55 : 11 ^ 3 ∣ 3 ^ 55 - 1 := by
    have hge1 : 1 ≤ 3 ^ 55 := Nat.one_le_pow 55 3 (by decide)
    have hmodeq : 3 ^ 55 ≡ 1 [MOD 1331] := by
      have h1 : (3 : ZMod 1331) ^ 55 = 1 := by decide
      have h2 := (ZMod.natCast_eq_natCast_iff (3 ^ 55) 1 1331).mp
        (by simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h1)
      exact h2
    rw [show (11 ^ 3 : ℕ) = 1331 by decide, Nat.dvd_iff_mod_eq_zero]
    rw [Nat.ModEq] at hmodeq
    omega
  have h11_3_dvd_sub : 11 ^ 3 ∣ 3 ^ (n.factorization 3 + 1) - 1 := by
    have hsub := Nat.pow_sub_pow_dvd_pow_sub_pow 3 1 h55
    simpa only [one_pow] using dvd_trans h1331_dvd_55 hsub
  have hgeom : 2 * σ 1 (3 ^ n.factorization 3) = 3 ^ (n.factorization 3 + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (n.factorization 3)
    omega
  rw [← hgeom] at h11_3_dvd_sub
  have h11_3_dvd_σ : 11 ^ 3 ∣ σ 1 (3 ^ n.factorization 3) :=
    (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3_dvd_sub
  have h11_3_dvd_2n : 11 ^ 3 ∣ 2 * n :=
    dvd_trans h11_3_dvd_σ (sigma_component_dvd_two_mul_snpc hperf h3_mem)
  have h11_3_dvd_n : 11 ^ 3 ∣ n :=
    (by decide : Nat.Coprime (11 ^ 3) 2).dvd_of_dvd_mul_left h11_3_dvd_2n
  have hp11 : Nat.Prime 11 := by decide
  have h11_mem : 11 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨hp11, dvd_trans (by decide : 11 ∣ 11 ^ 3) h11_3_dvd_n⟩
  have h11_ne_p : (11 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv11_eq2 : n.factorization 11 = 2 := hrest_eq2 11 h11_mem h11_ne_p (by decide)
  have hv11_ge3 : 3 ≤ n.factorization 11 := (hp11.pow_dvd_iff_le_factorization hn0).mp h11_3_dvd_n
  omega

private lemma sigma_three_even_mod_four_snpc (e : ℕ) : σ 1 (3 ^ (2 * e)) % 4 = 1 := by
  have hgeom : 2 * σ 1 (3 ^ (2 * e)) = 3 ^ (2 * e + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
    omega
  have hmod8 : 3 ^ (2 * e) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    have : 3 ^ 2 % 8 = 1 := by decide
    rw [this, one_pow]
    decide
  have h3_mod8 : 3 ^ (2 * e + 1) % 8 = 3 := by
    rw [pow_succ, Nat.mul_mod, hmod8]
  have hge1 : 1 ≤ 3 ^ (2 * e + 1) := Nat.one_le_pow _ 3 (by decide)
  omega

private lemma not_five_dvd_sigma_three_even_snpc (e : ℕ) : ¬ (5 ∣ σ 1 (3 ^ (2 * e))) := by
  intro h5
  have hgeom : 2 * σ 1 (3 ^ (2 * e)) = 3 ^ (2 * e + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
    omega
  have h5_sub : 5 ∣ 3 ^ (2 * e + 1) - 1 := hgeom ▸ dvd_mul_of_dvd_right h5 2
  have hge1 : 1 ≤ 3 ^ (2 * e + 1) := Nat.one_le_pow _ 3 (by decide)
  have hmodeq : 3 ^ (2 * e + 1) ≡ 1 [MOD 5] := by
    rw [Nat.ModEq]
    rw [Nat.dvd_iff_mod_eq_zero] at h5_sub
    omega
  have hz : (3 : ZMod 5) ^ (2 * e + 1) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (3 ^ (2 * e + 1)) 1 5).mpr hmodeq
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hdiv : 2 * e + 1 = 4 * ((2 * e + 1) / 4) + (2 * e + 1) % 4 := (Nat.div_add_mod _ 4).symm
  rw [hdiv, pow_add, pow_mul, show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul] at hz
  have hrem : (2 * e + 1) % 4 = 1 ∨ (2 * e + 1) % 4 = 3 := by omega
  rcases hrem with h1 | h3
  · rw [h1] at hz; exact absurd hz (by decide)
  · rw [h3] at hz; exact absurd hz (by decide)

private lemma three_dvd_of_thirteen_dvd_sigma_three_even_snpc {e : ℕ}
    (h13 : 13 ∣ σ 1 (3 ^ (2 * e))) : 3 ∣ 2 * e + 1 := by
  have hgeom : 2 * σ 1 (3 ^ (2 * e)) = 3 ^ (2 * e + 1) - 1 := by
    have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
    omega
  have h13_sub : 13 ∣ 3 ^ (2 * e + 1) - 1 := hgeom ▸ dvd_mul_of_dvd_right h13 2
  have hge1 : 1 ≤ 3 ^ (2 * e + 1) := Nat.one_le_pow _ 3 (by decide)
  have hmodeq : 3 ^ (2 * e + 1) ≡ 1 [MOD 13] := by
    rw [Nat.ModEq]
    rw [Nat.dvd_iff_mod_eq_zero] at h13_sub
    omega
  have hz : (3 : ZMod 13) ^ (2 * e + 1) = 1 := by
    have h := (ZMod.natCast_eq_natCast_iff (3 ^ (2 * e + 1)) 1 13).mpr hmodeq
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h
  have hdiv : 2 * e + 1 = 3 * ((2 * e + 1) / 3) + (2 * e + 1) % 3 := (Nat.div_add_mod _ 3).symm
  rw [hdiv, pow_add, pow_mul, show (3 : ZMod 13) ^ 3 = 1 by decide, one_pow, one_mul] at hz
  have hrem : (2 * e + 1) % 3 = 0 ∨ (2 * e + 1) % 3 = 1 ∨ (2 * e + 1) % 3 = 2 := by omega
  rcases hrem with h0 | h1 | h2
  · exact Nat.dvd_of_mod_eq_zero h0
  · rw [h1] at hz; exact absurd hz (by decide)
  · rw [h2] at hz; exact absurd hz (by decide)

private lemma nat_eq_one_or_thirteen_of_mod_snpc {k : ℕ}
    (hk14 : k < 14) (h4 : k % 4 = 1) (h3 : ¬ 3 ∣ k) (h5 : ¬ 5 ∣ k) :
    k = 1 ∨ k = 13 := by
  have hc : k = 1 ∨ k = 5 ∨ k = 9 ∨ k = 13 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact absurd dvd_rfl h5
  · exact absurd (by decide : 3 ∣ 9) h3
  · exact Or.inr rfl

private lemma not_sigma_three_eq_thirteen_mul_prime_of_ge_five_snpc {e p t : ℕ}
    (hp : p.Prime) (hσ : σ 1 (3 ^ (2 * e)) = 13 * p) (ht : 2 * e + 1 = 3 * t) (ht5 : 5 ≤ t) :
    False := by
  let A : ℕ := (3 ^ t - 1) / 2
  let B : ℕ := 3 ^ (2 * t) + 3 ^ t + 1
  have h3t_odd : Odd (3 ^ t) := (by decide : Odd 3).pow
  have h2A : 2 * A = 3 ^ t - 1 := by
    rcases h3t_odd with ⟨u, hu⟩
    dsimp only [A]; omega
  have hAB_eq : A * B = 13 * p := by
    have hgeom : 2 * σ 1 (3 ^ (2 * e)) = 3 ^ (2 * e + 1) - 1 := by
      have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
      omega
    have h3t_ge1 : 1 ≤ 3 ^ t := Nat.one_le_pow t 3 (by decide)
    have h3_3t_ge1 : 1 ≤ 3 ^ (3 * t) := Nat.one_le_pow (3 * t) 3 (by decide)
    have hcube : (3 ^ t - 1) * B + 1 = 3 ^ (3 * t) := by
      have hpow2 : 3 ^ (2 * t) = (3 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
      have hpow3 : 3 ^ (3 * t) = (3 ^ t) ^ 3 := by rw [← pow_mul, mul_comm]
      dsimp only [B]
      rw [hpow2, hpow3]
      zify [h3t_ge1]
      ring
    have h2AB : 2 * (A * B) = 2 * (13 * p) := by
      calc
        2 * (A * B) = (2 * A) * B := by ring
        _ = (3 ^ t - 1) * B := by rw [h2A]
        _ = 3 ^ (3 * t) - 1 := by omega
        _ = 3 ^ (2 * e + 1) - 1 := by rw [← ht]
        _ = 2 * σ 1 (3 ^ (2 * e)) := hgeom.symm
        _ = 2 * (13 * p) := by rw [hσ]
    omega
  have h243 : 243 ≤ 3 ^ t := le_trans (by decide : 243 ≤ 3 ^ 5) (Nat.pow_le_pow_right (by decide) ht5)
  have hA_gt13 : 13 < A := by omega
  have hB_gt13 : 13 < B := lt_of_lt_of_le (by omega : 13 < 3 ^ t)
    (by dsimp only [B]; exact Nat.le_add_right_of_le (Nat.le_add_left _ _))
  have hp_dvd_AB : p ∣ A * B := ⟨13, by rw [hAB_eq, mul_comm]⟩
  rcases hp.dvd_mul.mp hp_dvd_AB with ⟨c, hc⟩ | ⟨c, hc⟩
  · have hcB : c * B = 13 := by
      have : p * (c * B) = p * 13 := by
        calc p * (c * B) = (p * c) * B := by ring
          _ = A * B := by rw [← hc]
          _ = 13 * p := hAB_eq
          _ = p * 13 := by ring
      exact Nat.mul_left_cancel hp.pos this
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hcB
    have hB_le : B ≤ 13 := by
      calc B = 1 * B := (one_mul B).symm
        _ ≤ c * B := Nat.mul_le_mul_right B hc_pos
        _ = 13 := hcB
    omega
  · have hAc : A * c = 13 := by
      have : p * (A * c) = p * 13 := by
        calc p * (A * c) = A * (p * c) := by ring
          _ = A * B := by rw [← hc]
          _ = 13 * p := hAB_eq
          _ = p * 13 := by ring
      exact Nat.mul_left_cancel hp.pos this
    have hc_pos : 1 ≤ c := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hAc
    have hA_le : A ≤ 13 := by
      calc A = A * 1 := (mul_one A).symm
        _ ≤ A * c := Nat.mul_le_mul_left A hc_pos
        _ = 13 := hAc
    omega

/-- **Pure-`ℕ` `1`-restrained arithmetic pinch**: if `n` is `1`-restrained with `3 ^ 4 ∣ n`,
`P.α = 1`, `P.p ∣ σ 1 (3 ^ n.factorization 3)`, and `n ≤ (radical n) ^ 2`, then either
`σ 1 (3 ^ n.factorization 3) = P.p` or `(n.factorization 3 = 8 ∧ P.p = 757)`. -/
theorem one_restrained_euler_gen_three_rad_ge_sqrt_pinch
    (n : ℕ) (P : OddPerfectParams n) (hodd : Odd n) (hperf : Nat.Perfect n)
    (h1 : IsOneRestrained n) (h34 : 3 ^ 4 ∣ n) (hα1 : P.α = 1)
    (hp_dvd : P.p ∣ σ 1 (3 ^ n.factorization 3))
    (hrad : n ≤ (radical n) ^ 2) :
    σ 1 (3 ^ n.factorization 3) = P.p ∨ (n.factorization 3 = 8 ∧ P.p = 757) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  obtain ⟨_, _, _, hq_fact, _⟩ := euler_params_factorization_snpc hperf P
  obtain ⟨hv3_ge4, hrest_eq2, _, _, _⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  have h3_dvd : 3 ∣ n := dvd_trans (by decide : 3 ∣ 3 ^ 4) h34
  have h3_mem : 3 ∈ n.primeFactors := (Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_three, h3_dvd⟩
  have h3_ne_p : (3 : ℕ) ≠ P.p := by have := P.hp4; omega
  have hv3_eq : n.factorization 3 = 2 * P.m.factorization 3 := hq_fact 3 h3_mem h3_ne_p
  set e : ℕ := P.m.factorization 3
  have he_ge2 : 2 ≤ e := by omega
  have h3_mem_m : 3 ∈ P.m.primeFactors := by
    rw [(omega_and_radical_eq_of_params n P).1] at h3_mem
    exact (Finset.mem_insert.mp h3_mem).resolve_left h3_ne_p
  have hp_dvd_e : P.p ∣ σ 1 (3 ^ (2 * e)) := hv3_eq ▸ hp_dvd
  obtain ⟨_, _, _, _, hm_eq, hm'_pos, hcop_3m', hσ_eq_raw, _, _, hcop_3k, _, _, _, _, _⟩ :=
    alpha_one_euler_gen_of_prime hodd hperf P hα1 h3_mem_m hp_dvd_e
  set m' : ℕ := P.m / 3 ^ e
  set k : ℕ := σ 1 (3 ^ (2 * e)) / P.p
  have hσ_eq : σ 1 (3 ^ (2 * e)) = k * P.p := hσ_eq_raw
  have hrad_m' : radical m' = m' := by
    unfold radical
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm'_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_m' : q ∣ m' := Nat.dvd_of_mem_primeFactors hq
    have hq_ne3 : q ≠ 3 := fun h ↦
      Nat.prime_three.not_dvd_one (hcop_3m'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (h ▸ hq_dvd_m'))
    have hq_dvd_m : q ∣ P.m := dvd_trans hq_dvd_m' ⟨3 ^ e, by rw [hm_eq, mul_comm]⟩
    have hq_mem_m : q ∈ P.m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq_pr, hq_dvd_m⟩
    have hq_mem_n : q ∈ n.primeFactors := by
      rw [(omega_and_radical_eq_of_params n P).1]
      exact Finset.mem_insert_of_mem hq_mem_m
    have hq_ne_p : q ≠ P.p := fun h ↦ (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq_mem_m)
    have hvq_n : n.factorization q = 2 := hrest_eq2 q hq_mem_n hq_ne_p hq_ne3
    have hvq_m : P.m.factorization q = 1 := by have := hq_fact q hq_mem_n hq_ne_p; omega
    have hvq_m' : m'.factorization q = 1 := by
      have hfm : P.m.factorization q = (3 ^ e).factorization q + m'.factorization q := by
        rw [hm_eq, Nat.factorization_mul (pow_ne_zero e (by decide)) hm'_pos.ne', add_apply]
      rw [Nat.prime_three.factorization_pow, Finsupp.single_eq_of_ne hq_ne3, zero_add] at hfm
      omega
    rw [hvq_m', pow_one]
  have hrad_n : radical n = 3 * P.p * m' := by
    have hrad_m : radical P.m = 3 * m' := by
      unfold radical
      rw [hm_eq, Nat.primeFactors_mul (pow_ne_zero e (by decide)) hm'_pos.ne',
        Nat.primeFactors_prime_pow (by omega : e ≠ 0) Nat.prime_three]
      have h3_not_m' : 3 ∉ m'.primeFactors := fun hm3 ↦
        Nat.prime_three.not_dvd_one
          (hcop_3m'.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hm3))
      rw [Finset.singleton_union, Finset.prod_insert h3_not_m']
      exact congrArg (3 * ·) hrad_m'
    rw [(omega_and_radical_eq_of_params n P).2.2.2, hrad_m]
    ring
  have h3pow_le : 3 ^ (2 * e) ≤ 9 * P.p := by
    have hn_val : n = (P.p * m' ^ 2) * 3 ^ (2 * e) := by
      conv_lhs => rw [P.hn_eq]
      rw [hα1, pow_one, show P.s * P.u * P.v = P.m from rfl, hm_eq]
      ring
    have hrad2_val : (radical n) ^ 2 = (P.p * m' ^ 2) * (9 * P.p) := by
      rw [hrad_n]; ring
    have hle : (P.p * m' ^ 2) * 3 ^ (2 * e) ≤ (P.p * m' ^ 2) * (9 * P.p) := by
      rw [← hn_val, ← hrad2_val]
      exact hrad
    exact Nat.le_of_mul_le_mul_left hle (Nat.mul_pos P.hp_prime.pos (pow_pos hm'_pos 2))
  have hk_lt14 : k < 14 := by
    have hgeom : 2 * σ 1 (3 ^ (2 * e)) = 3 ^ (2 * e + 1) - 1 := by
      have h := one_add_pred_mul_sigma_one_prime_pow Nat.prime_three (2 * e)
      omega
    have h2kp_lt : 2 * k * P.p < 27 * P.p := by
      calc
        2 * k * P.p = 2 * σ 1 (3 ^ (2 * e)) := by rw [hσ_eq]; ring
        _ = 3 ^ (2 * e + 1) - 1 := hgeom
        _ < 3 ^ (2 * e + 1) := Nat.sub_lt (pow_pos (by decide) _) Nat.one_pos
        _ = 3 * 3 ^ (2 * e) := pow_succ' 3 (2 * e)
        _ ≤ 3 * (9 * P.p) := Nat.mul_le_mul_left 3 h3pow_le
        _ = 27 * P.p := by ring
    have h2k_lt : 2 * k < 27 := Nat.lt_of_mul_lt_mul_right h2kp_lt
    omega
  have hk_mod4 : k % 4 = 1 := by
    have hσ4 : σ 1 (3 ^ (2 * e)) % 4 = 1 := sigma_three_even_mod_four_snpc e
    rw [hσ_eq, Nat.mul_mod, P.hp4, mul_one, Nat.mod_mod] at hσ4
    exact hσ4
  have h3_ndvd_k : ¬ (3 ∣ k) := fun h3k ↦
    Nat.prime_three.not_dvd_one (hcop_3k.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl h3k)
  have h5_ndvd_k : ¬ (5 ∣ k) := fun h5k ↦
    not_five_dvd_sigma_three_even_snpc e (hσ_eq ▸ dvd_mul_of_dvd_left h5k P.p)
  rcases nat_eq_one_or_thirteen_of_mod_snpc hk_lt14 hk_mod4 h3_ndvd_k h5_ndvd_k with
      hk_eq1 | hk_eq13
  · left
    rw [hv3_eq, hσ_eq, hk_eq1, one_mul]
  · right
    have hσ13 : σ 1 (3 ^ (2 * e)) = 13 * P.p := by rw [hσ_eq, hk_eq13]
    obtain ⟨t, ht⟩ := three_dvd_of_thirteen_dvd_sigma_three_even_snpc ⟨P.p, hσ13⟩
    have ht_cases : t = 3 ∨ 5 ≤ t := by omega
    rcases ht_cases with rfl | ht5
    · have he4 : e = 4 := by omega
      have hv3_8 : n.factorization 3 = 8 := by omega
      have hσ8 : σ 1 (3 ^ 8) = 9841 := by
        rw [sigma_one_prime_pow Nat.prime_three]; decide
      rw [he4] at hσ13
      rw [hσ8] at hσ13
      exact ⟨hv3_8, by omega⟩
    · exact absurd (not_sigma_three_eq_thirteen_mul_prime_of_ge_five_snpc P.hp_prime hσ13 ht ht5)
        not_false

/-- **Non-vacuous `1`-restrained Pasten Dec 2026 super-polynomial radical growth** (ALL `n` with
`3 ^ 4 ∣ n`, ZERO `P₀ ≤ n.minFac`): for every `B > 0`, `∃ cB > 0` such that every `1`-restrained
OPN with `3 ^ 4 ∣ n` satisfies `19 * P.α ≤ 6 * ω → cB * ω ^ B ≤ rad(σ(3 ^ v₃))`, and
unconditionally `cB * ω ^ B ≤ rad(σ(3 ^ v₃)) ∨ cB * ω ^ B ≤ p ^ 2 * rad(s * v)`. -/
theorem one_restrained_pasten_component_radical_superpoly
    {C : ℝ} (hPasten : PastenDec2026ABCStmt C) {B : ℝ} (hB : 0 < B) :
    ∃ cB : ℝ, 0 < cB ∧ ∀ (n : ℕ) (P : OddPerfectParams n),
      Odd n → Nat.Perfect n → IsOneRestrained n → 3 ^ 4 ∣ n →
      (19 * P.α ≤ 6 * n.primeFactors.card →
        cB * (n.primeFactors.card : ℝ) ^ B ≤ (radical (σ 1 (3 ^ n.factorization 3)) : ℝ)) ∧
      (cB * (n.primeFactors.card : ℝ) ^ B ≤ (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) ∨
        cB * (n.primeFactors.card : ℝ) ^ B ≤ (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) := by
  obtain ⟨c₁, hc₁, hcomp⟩ := opn_component_radical_superpoly_of_pasten_dec2026 hPasten hB
  obtain ⟨c₂, hc₂, heuler⟩ := opn_euler_component_radical_superpoly_of_pasten_dec2026 hPasten hB
  let cB : ℝ := min (c₁ / (9 * (3 : ℝ) ^ B)) (c₂ / (2 * (19 / 6 : ℝ) ^ B))
  have hcB_pos : 0 < cB := lt_min (by positivity) (by positivity)
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := one_lt_log_three_snpc
  refine ⟨cB, hcB_pos, fun n P hodd hperf h1 h34 ↦ ?_⟩
  obtain ⟨_, _, _, himp, hor⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr
      ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 4) h34⟩
  have hbranch3 : 7 * n.primeFactors.card ≤ 19 * n.factorization 3 + 20 →
      cB * (n.primeFactors.card : ℝ) ^ B ≤ (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) := by
    intro hω_le
    have hω_le_3v : (n.primeFactors.card : ℝ) ≤
        3 * (((n.factorization 3 + 1 : ℕ) : ℝ) * Real.log (3 : ℝ)) := by
      have hnat : n.primeFactors.card ≤ 3 * (n.factorization 3 + 1) := by omega
      have hcast : (n.primeFactors.card : ℝ) ≤ 3 * ((n.factorization 3 + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hv_nn : (0 : ℝ) ≤ ((n.factorization 3 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow : (n.primeFactors.card : ℝ) ^ B ≤
        (3 : ℝ) ^ B * (((n.factorization 3 + 1 : ℕ) : ℝ) * Real.log (3 : ℝ)) ^ B := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hω_le_3v hB.le
      rwa [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have hP3 := hcomp n 3 hodd hperf h3_mem
    have hP3' :
        c₁ * (((n.factorization 3 + 1 : ℕ) : ℝ) * Real.log (3 : ℝ)) ^ B ≤
          9 * (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) := by
      simpa only [Nat.cast_ofNat, show (3 : ℝ) ^ 2 = 9 by norm_num] using hP3
    have hdiv_le : cB ≤ c₁ / (9 * (3 : ℝ) ^ B) := min_le_left _ _
    have h3B_pos : (0 : ℝ) < (3 : ℝ) ^ B := by positivity
    calc
      cB * (n.primeFactors.card : ℝ) ^ B
          ≤ (c₁ / (9 * (3 : ℝ) ^ B)) *
              ((3 : ℝ) ^ B * (((n.factorization 3 + 1 : ℕ) : ℝ) * Real.log (3 : ℝ)) ^ B) :=
            mul_le_mul hdiv_le hpow (Real.rpow_nonneg (Nat.cast_nonneg _) B) (by positivity)
      _ = (c₁ * (((n.factorization 3 + 1 : ℕ) : ℝ) * Real.log (3 : ℝ)) ^ B) / 9 := by
            field_simp [h3B_pos.ne']
      _ ≤ (9 * (radical (σ 1 (3 ^ n.factorization 3)) : ℝ)) / 9 :=
            div_le_div_of_nonneg_right hP3' (by norm_num)
      _ = (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) := by ring
  refine ⟨fun hα ↦ hbranch3 (himp hα), ?_⟩
  rcases hor with h3case | hαcase
  · exact Or.inl (hbranch3 h3case)
  · right
    have hp_ge5 : 5 ≤ P.p := by
      have hp2 := P.hp_prime.two_le; have hp4 := P.hp4; omega
    have hlogp_gt1 : (1 : ℝ) < Real.log (P.p : ℝ) :=
      hlog3_gt1.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ P.p by omega)))
    have hω_le_α : (n.primeFactors.card : ℝ) ≤
        (19 / 6 : ℝ) * (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ)) := by
      have hcast : 6 * (n.primeFactors.card : ℝ) ≤ 19 * ((P.α + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 6 * n.primeFactors.card ≤ 19 * (P.α + 1) by omega)
      have hα_nn : (0 : ℝ) ≤ ((P.α + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hpow : (n.primeFactors.card : ℝ) ^ B ≤
        (19 / 6 : ℝ) ^ B * (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ)) ^ B := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg _) hω_le_α hB.le
      rwa [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have hE := (heuler n P).1
    have hdiv_le : cB ≤ c₂ / (2 * (19 / 6 : ℝ) ^ B) := min_le_right _ _
    have h196_pos : (0 : ℝ) < (19 / 6 : ℝ) ^ B := by positivity
    calc
      cB * (n.primeFactors.card : ℝ) ^ B
          ≤ (c₂ / (2 * (19 / 6 : ℝ) ^ B)) *
              ((19 / 6 : ℝ) ^ B * (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ)) ^ B) :=
            mul_le_mul hdiv_le hpow (Real.rpow_nonneg (Nat.cast_nonneg _) B) (by positivity)
      _ = (c₂ * (((P.α + 1 : ℕ) : ℝ) * Real.log (P.p : ℝ)) ^ B) / 2 := by
            field_simp [h196_pos.ne']
      _ ≤ (2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) / 2 :=
            div_le_div_of_nonneg_right hE (by norm_num)
      _ = (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ) := by ring

private lemma abc_rpow_two_of_eps_one_snpc {K : ℝ}
    (hABC1 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + (1 : ℝ))) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ 2 := by
  intro a b c ha hb hadd hab
  have h := (hABC1 a b c ha hb hadd hab).le
  rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast] at h
  exact h

/-- **Non-vacuous `1`-restrained weak `ε = 1` `abc` exponential radical growth** (ALL `n` with
`3 ^ 4 ∣ n`, ZERO `P₀ ≤ n.minFac`): every `1`-restrained OPN with `3 ^ 4 ∣ n` satisfies
`c₀ * 3 ^ (ω(n) / 6) ≤ rad(σ(3 ^ v₃))` whenever `19 * P.α ≤ 6 * ω(n)`, and unconditionally
`c₀ * 3 ^ (ω(n) / 6) ≤ rad(σ(3 ^ v₃)) ∨ c₀ * 3 ^ (ω(n) / 6) ≤ p ^ 2 * rad(s * v)`. -/
theorem one_restrained_abc_component_radical_exp (hABC : ABCConjectureStmt) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n : ℕ) (P : OddPerfectParams n),
      Odd n → Nat.Perfect n → IsOneRestrained n → 3 ^ 4 ∣ n →
      (19 * P.α ≤ 6 * n.primeFactors.card →
        c₀ * (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          (radical (σ 1 (3 ^ n.factorization 3)) : ℝ)) ∧
      (c₀ * (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) ∨
        c₀ * (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) := by
  obtain ⟨K, hK, hABC1⟩ := hABC 1 one_pos
  have hABC2 := abc_rpow_two_of_eps_one_snpc hABC1
  let c₁ : ℝ := ((36 * K) ^ 3) ^ (-(1 / 6 : ℝ))
  let c₂ : ℝ := (4 * K) ^ (-(1 / 2 : ℝ))
  let c₀ : ℝ := min c₁ c₂
  have hc₀_pos : 0 < c₀ := lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨c₀, hc₀_pos, fun n P hodd hperf h1 h34 ↦ ?_⟩
  obtain ⟨_, _, _, himp, hor⟩ := one_restrained_linear_v3_or_alpha n P hodd hperf h1 h34
  have hbranch3 : 7 * n.primeFactors.card ≤ 19 * n.factorization 3 + 20 →
      c₀ * (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
        (radical (σ 1 (3 ^ n.factorization 3)) : ℝ) := by
    intro hω_le
    let e : ℕ := n.factorization 3
    have hσ_pos : 0 < σ 1 (3 ^ e) := sigma_one_prime_pow_pos_snpc Nat.prime_three e
    have hadd : 1 + 2 * σ 1 (3 ^ e) = 3 ^ (e + 1) := by
      simpa only [show 3 - 1 = 2 by decide] using
        one_add_pred_mul_sigma_one_prime_pow Nat.prime_three e
    have hinst := hABC2 1 (2 * σ 1 (3 ^ e)) (3 ^ (e + 1)) Nat.one_pos
      (Nat.mul_pos (by decide) hσ_pos) hadd (Nat.coprime_one_left _)
    have hrad_le : radical (1 * (2 * σ 1 (3 ^ e)) * 3 ^ (e + 1)) ≤ 6 * radical (σ 1 (3 ^ e)) := by
      rw [one_mul]
      have h1 := radical_mul_le (Nat.mul_pos (by decide : 0 < 2) hσ_pos).ne'
        (pow_ne_zero (e + 1) (by decide : 3 ≠ 0))
      have h2 := radical_mul_le (by decide : 2 ≠ 0) hσ_pos.ne'
      have h3 : radical 2 ≤ 2 := radical_le_self_snpc (by decide)
      have h4 : radical (3 ^ (e + 1)) = 3 :=
        radical_prime_pow_snpc Nat.prime_three (Nat.succ_ne_zero e)
      calc
        radical (2 * σ 1 (3 ^ e) * 3 ^ (e + 1))
            ≤ radical (2 * σ 1 (3 ^ e)) * 3 := by rwa [h4] at h1
        _ ≤ (2 * radical (σ 1 (3 ^ e))) * 3 :=
            Nat.mul_le_mul_right 3 (h2.trans (Nat.mul_le_mul_right _ h3))
        _ = 6 * radical (σ 1 (3 ^ e)) := by ring
    have hrad_leR :
        (radical (1 * (2 * σ 1 (3 ^ e)) * 3 ^ (e + 1)) : ℝ) ≤
          6 * (radical (σ 1 (3 ^ e)) : ℝ) := by exact_mod_cast hrad_le
    have h3pow : (3 : ℝ) ^ (e + 1) ≤ 36 * K * (radical (σ 1 (3 ^ e)) : ℝ) ^ 2 := by
      have hsq : (radical (1 * (2 * σ 1 (3 ^ e)) * 3 ^ (e + 1)) : ℝ) ^ 2 ≤
          (6 * (radical (σ 1 (3 ^ e)) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_leR 2
      have hcast : ((3 ^ (e + 1) : ℕ) : ℝ) = (3 : ℝ) ^ (e + 1) := by push_cast; rfl
      rw [hcast] at hinst
      calc
        (3 : ℝ) ^ (e + 1) ≤ K * (radical (1 * (2 * σ 1 (3 ^ e)) * 3 ^ (e + 1)) : ℝ) ^ 2 := hinst
        _ ≤ K * (6 * (radical (σ 1 (3 ^ e)) : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hsq hK.le
        _ = 36 * K * (radical (σ 1 (3 ^ e)) : ℝ) ^ 2 := by ring
    have h3ω : (3 : ℝ) ^ n.primeFactors.card ≤
        (36 * K) ^ 3 * (radical (σ 1 (3 ^ e)) : ℝ) ^ 6 := by
      have hnat : 3 ^ n.primeFactors.card ≤ 3 ^ (3 * (e + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hnatR : (3 : ℝ) ^ n.primeFactors.card ≤ ((3 : ℝ) ^ (e + 1)) ^ 3 := by
        have h : ((3 ^ n.primeFactors.card : ℕ) : ℝ) ≤ ((3 ^ (3 * (e + 1)) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_comm 3 (e + 1), pow_mul] at h
        exact h
      have hcube := pow_le_pow_left₀ (by positivity) h3pow 3
      calc
        (3 : ℝ) ^ n.primeFactors.card ≤ ((3 : ℝ) ^ (e + 1)) ^ 3 := hnatR
        _ ≤ (36 * K * (radical (σ 1 (3 ^ e)) : ℝ) ^ 2) ^ 3 := hcube
        _ = (36 * K) ^ 3 * (radical (σ 1 (3 ^ e)) : ℝ) ^ 6 := by ring
    have hrpow_step :
        (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          ((36 * K) ^ 3) ^ (1 / 6 : ℝ) * (radical (σ 1 (3 ^ e)) : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) h3ω (by norm_num : (0 : ℝ) ≤ 1 / 6)
      have hlhs : ((3 : ℝ) ^ n.primeFactors.card) ^ (1 / 6 : ℝ) =
          (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) := by
        rw [← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      have hrhs : ((36 * K) ^ 3 * (radical (σ 1 (3 ^ e)) : ℝ) ^ 6) ^ (1 / 6 : ℝ) =
          ((36 * K) ^ 3) ^ (1 / 6 : ℝ) * (radical (σ 1 (3 ^ e)) : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (radical (σ 1 (3 ^ e)) : ℝ) 6,
          ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rwa [hlhs, hrhs] at h1
    have hmul := mul_le_mul_of_nonneg_left hrpow_step
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (36 * K) ^ 3) (-(1 / 6 : ℝ))).le
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < (36 * K) ^ 3),
      neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) (by positivity)).trans hmul
  refine ⟨fun hα ↦ hbranch3 (himp hα), ?_⟩
  rcases hor with h3case | hαcase
  · exact Or.inl (hbranch3 h3case)
  · right
    have hp1_pos : 0 < P.p - 1 := Nat.sub_pos_of_lt P.hp_prime.one_lt
    have hσ_pos : 0 < σ 1 (P.p ^ P.α) := sigma_one_prime_pow_pos_snpc P.hp_prime P.α
    let y : ℕ := (P.p - 1) * σ 1 (P.p ^ P.α)
    let z : ℕ := P.p ^ (P.α + 1)
    have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow P.hp_prime P.α
    have hinst := hABC2 1 y z Nat.one_pos (Nat.mul_pos hp1_pos hσ_pos) hadd (Nat.coprime_one_left y)
    have hrad_σ : radical (σ 1 (P.p ^ P.α)) ≤ 2 * radical (P.s * P.v) := by
      rw [P.hsigma_p, mul_assoc]
      have h1 := radical_mul_le (by decide : 2 ≠ 0)
        (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
      have h2 : radical 2 ≤ 2 := radical_le_self_snpc (by decide)
      have h3 : radical (P.s * P.v ^ 2) = radical (P.s * P.v) := by
        unfold radical
        rw [Nat.primeFactors_mul P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'),
          Nat.primeFactors_pow P.v (by decide : 2 ≠ 0),
          ← Nat.primeFactors_mul P.hs_pos.ne' P.hv_pos.ne']
      rw [h3] at h1
      exact h1.trans (Nat.mul_le_mul_right _ h2)
    have hrad_le : radical (1 * y * z) ≤ 2 * P.p ^ 2 * radical (P.s * P.v) := by
      rw [one_mul]
      have h1 := radical_mul_le (Nat.mul_pos hp1_pos hσ_pos).ne'
        (pow_ne_zero (P.α + 1) P.hp_prime.ne_zero)
      have h2 := radical_mul_le hp1_pos.ne' hσ_pos.ne'
      have h3 : radical (P.p - 1) ≤ P.p := (radical_le_self_snpc hp1_pos).trans (Nat.sub_le P.p 1)
      have h4 : radical z = P.p := radical_prime_pow_snpc P.hp_prime (Nat.succ_ne_zero P.α)
      calc
        radical (y * z) ≤ radical y * P.p := by rwa [h4] at h1
        _ ≤ (P.p * (2 * radical (P.s * P.v))) * P.p :=
            Nat.mul_le_mul_right P.p (h2.trans (Nat.mul_le_mul h3 hrad_σ))
        _ = 2 * P.p ^ 2 * radical (P.s * P.v) := by ring
    have hrad_leR :
        (radical (1 * y * z) : ℝ) ≤ 2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ) := by
      exact_mod_cast hrad_le
    have hpα : (P.p : ℝ) ^ (P.α + 1) ≤ 4 * K * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_leR 2
      have hcast : (z : ℝ) = (P.p : ℝ) ^ (P.α + 1) := by simp only [z, Nat.cast_pow]
      rw [hcast] at hinst
      calc
        (P.p : ℝ) ^ (P.α + 1) ≤ K * (radical (1 * y * z) : ℝ) ^ 2 := hinst
        _ ≤ K * (2 * (P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hK.le
        _ = 4 * K * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 2 := by ring
    have hp_ge5 : 5 ≤ P.p := by
      have hp2 := P.hp_prime.two_le; have hp4 := P.hp4; omega
    have h3_8ω : (3 : ℝ) ^ (8 * n.primeFactors.card) ≤
        (4 * K) ^ 19 * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 38 := by
      have hnat1 : 3 ^ (8 * n.primeFactors.card) ≤ 5 ^ (6 * n.primeFactors.card) := by
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (by decide : 3 ^ 8 ≤ 5 ^ 6) _
      have hnat2 : 5 ^ (6 * n.primeFactors.card) ≤ P.p ^ (19 * (P.α + 1)) :=
        (Nat.pow_le_pow_left hp_ge5 _).trans (Nat.pow_le_pow_right P.hp_prime.pos (by omega))
      have hnatR : (3 : ℝ) ^ (8 * n.primeFactors.card) ≤ ((P.p : ℝ) ^ (P.α + 1)) ^ 19 := by
        have h := hnat1.trans hnat2
        have hR : ((3 ^ (8 * n.primeFactors.card) : ℕ) : ℝ) ≤
            ((P.p ^ (19 * (P.α + 1)) : ℕ) : ℝ) := by exact_mod_cast h
        rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
          show (P.p : ℝ) ^ (19 * (P.α + 1)) = ((P.p : ℝ) ^ (P.α + 1)) ^ 19 by
            rw [mul_comm, pow_mul]] at hR
        exact hR
      have hpow19 := pow_le_pow_left₀ (by positivity) hpα 19
      calc
        (3 : ℝ) ^ (8 * n.primeFactors.card) ≤ ((P.p : ℝ) ^ (P.α + 1)) ^ 19 := hnatR
        _ ≤ (4 * K * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 2) ^ 19 := hpow19
        _ = (4 * K) ^ 19 * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 38 := by ring
    have hrpow_step :
        (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          (4 * K) ^ (1 / 2 : ℝ) * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) h3_8ω (by norm_num : (0 : ℝ) ≤ 1 / 38)
      have hlhs : ((3 : ℝ) ^ (8 * n.primeFactors.card)) ^ (1 / 38 : ℝ) =
          (3 : ℝ) ^ (8 * (n.primeFactors.card : ℝ) / 38) := by
        rw [← Real.rpow_natCast (3 : ℝ), ← Real.rpow_mul (by norm_num), Nat.cast_mul]
        congr 1; push_cast; ring
      have hrhs : ((4 * K) ^ 19 * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) ^ 38) ^ (1 / 38 : ℝ) =
          (4 * K) ^ (1 / 2 : ℝ) * ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (4 * K) 19, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast ((P.p : ℝ) ^ 2 * (radical (P.s * P.v) : ℝ)) 38,
          ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hlhs, hrhs] at h1
      have hmon : (3 : ℝ) ^ ((n.primeFactors.card : ℝ) / 6) ≤
          (3 : ℝ) ^ (8 * (n.primeFactors.card : ℝ) / 38) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n.primeFactors.card])
      exact hmon.trans h1
    have hmul := mul_le_mul_of_nonneg_left hrpow_step
      (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 4 * K) (-(1 / 2 : ℝ))).le
    rw [← mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < 4 * K),
      neg_add_cancel, Real.rpow_zero, one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) (by positivity)).trans hmul

/-! ### Block 3 — Super-Norton × Pasten × `abc` Asymptotic Couplings (`ω(n) → ∞`) -/

private lemma max_exp_gt_rpow_of_omega_gt_and_few_high_exp_snpc {n : ℕ} {β A : ℝ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hp18 : 18 ≤ n.minFac) (hA : 0 < A)
    (hH_ub : ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤
      (n.minFac : ℝ) ^ β)
    (hω_gt : (n.minFac : ℝ) ^ (A + max β 0 + 1) < (n.primeFactors.card : ℝ)) :
    ∃ q ∈ n.primeFactors, (n.minFac : ℝ) ^ A < (n.factorization q : ℝ) := by
  have hp18R : (18 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hp18
  have hp_pos : (0 : ℝ) < (n.minFac : ℝ) := by linarith
  have hβ_le : β ≤ max β 0 := le_max_left β 0
  have hβ0_nn : 0 ≤ max β 0 := le_max_right β 0
  have hω_gt18 : (18 : ℝ) < (n.primeFactors.card : ℝ) := by
    have hpow1 : (n.minFac : ℝ) ≤ (n.minFac : ℝ) ^ (A + max β 0 + 1) := by
      calc
        (n.minFac : ℝ) = (n.minFac : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n.minFac : ℝ) ^ (A + max β 0 + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hω6 : 6 ≤ n.primeFactors.card := by
    have : (6 : ℝ) < (n.primeFactors.card : ℝ) := by linarith
    exact_mod_cast this.le
  obtain ⟨q, hqH, hq_ineq⟩ := (opn_max_exp_lower_of_bigOmega_51_19 n hodd hperf).2.2.2 hω6
  set H := n.primeFactors.filter (fun q ↦ 2 < n.factorization q)
  have hq_mem : q ∈ n.primeFactors := (Finset.mem_filter.mp hqH).1
  have hH_pos : (0 : ℝ) < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨q, hqH⟩)
  have hH_le : (H.card : ℝ) ≤ (n.minFac : ℝ) ^ (max β 0) :=
    hH_ub.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ_le)
  have hq_ineqR :
      13 * (n.primeFactors.card : ℝ) + 38 * (H.card : ℝ) ≤
        19 * (H.card : ℝ) * (n.factorization q : ℝ) + 96 := by
    exact_mod_cast hq_ineq
  have hsplit : (n.minFac : ℝ) ^ (A + max β 0 + 1) =
      (n.minFac : ℝ) * (n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A := by
    rw [Real.rpow_add hp_pos, Real.rpow_add hp_pos, Real.rpow_one]
    ring
  have h19_lt : 19 * (H.card : ℝ) * (n.minFac : ℝ) ^ A <
      19 * (H.card : ℝ) * (n.factorization q : ℝ) := by
    have hstep1 :
        19 * (H.card : ℝ) * (n.minFac : ℝ) ^ A ≤
          19 * (n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A := by
      gcongr
    have hstep2 :
        19 * (n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A < 7 * (n.primeFactors.card : ℝ) := by
      have hp_ge : (19 : ℝ) ≤ 7 * (n.minFac : ℝ) := by linarith
      have hprod_nn : 0 ≤ (n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A := by positivity
      calc
        19 * (n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A
            = 19 * ((n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A) := by ring
        _ ≤ (7 * (n.minFac : ℝ)) * ((n.minFac : ℝ) ^ (max β 0) * (n.minFac : ℝ) ^ A) :=
            mul_le_mul_of_nonneg_right hp_ge hprod_nn
        _ = 7 * (n.minFac : ℝ) ^ (A + max β 0 + 1) := by rw [hsplit]; ring
        _ < 7 * (n.primeFactors.card : ℝ) := by linarith
    linarith
  exact ⟨q, hq_mem, lt_of_mul_lt_mul_left h19_lt (by positivity : (0 : ℝ) ≤ 19 * (H.card : ℝ))⟩

/-- **Super-polynomial maximum exponent under sub-quadratic high-exponent count** (using
unconditional `51/19` + `SuperNortonConcentrationStmt`): whenever
`#{q ∣ n : 2 < v_q(n)} ≤ p₁ ^ β` (`β < 2`), every odd perfect number with sufficiently large
`n.minFac` has some prime factor `q ∣ n` with `p₁ ^ A < v_q(n)` for every `A > 0`. -/
theorem super_polynomial_max_exp_of_few_high_exp (hSNc : SuperNortonConcentrationStmt)
    {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      ∃ q ∈ n.primeFactors, (n.minFac : ℝ) ^ A < (n.factorization q : ℝ) := by
  have hA' : 0 < A + max β 0 + 1 := by
    have : 0 ≤ max β 0 := le_max_right β 0
    linarith
  obtain ⟨P₁, hP₁⟩ := hSNc 1 le_rfl hβ hA'
  refine ⟨max 18 P₁, fun n hodd hperf hmin hH_ub ↦ ?_⟩
  have hp18 : 18 ≤ n.minFac := (le_max_left 18 P₁).trans hmin
  have hP1_le : P₁ ≤ n.minFac := (le_max_right 18 P₁).trans hmin
  have hH_ub' : ((n.primeFactors.filter (fun q ↦ 2 * 1 < n.factorization q)).card : ℝ) ≤
      (n.minFac : ℝ) ^ β := by
    simpa only [mul_one] using hH_ub
  exact max_exp_gt_rpow_of_omega_gt_and_few_high_exp_snpc hodd hperf hp18 hA hH_ub
    (hP₁ n hodd hperf hP1_le hH_ub')

/-- **Pure-`sq` weak `ε = 1` `abc` local component radical lower bound** (zero fractional `rpow`):
from `c ≤ K · rad(abc)²`, any prime `q > K` and exponent `e ≥ 2 R + 4` satisfy
`q ^ R < rad(σ(q ^ e))`. -/
theorem abc_high_exp_imp_component_radical_gt_pow
    {K : ℝ} (hK : 0 < K)
    (hABC2 : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (radical (a * b * c) : ℝ) ^ 2)
    {q e R : ℕ} (hq : q.Prime) (hKq : K < (q : ℝ)) (he : 2 * R + 4 ≤ e) :
    q ^ R < radical (σ 1 (q ^ e)) := by
  have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hσ_pos : 0 < σ 1 (q ^ e) := sigma_one_prime_pow_pos_snpc hq e
  let y : ℕ := (q - 1) * σ 1 (q ^ e)
  let z : ℕ := q ^ (e + 1)
  have hy_pos : 0 < y := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow hq e
  have hinst := hABC2 1 y z Nat.one_pos hy_pos hadd (Nat.coprime_one_left y)
  have hrad_le : radical (1 * y * z) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have h1 := radical_mul_le hy_pos.ne' (pow_ne_zero (e + 1) hq.ne_zero)
    have h2 := radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q := (radical_le_self_snpc hq1_pos).trans (Nat.sub_le q 1)
    have h4 : radical z = q := radical_prime_pow_snpc hq (Nat.succ_ne_zero e)
    calc
      radical (y * z) ≤ radical y * radical z := h1
      _ ≤ (radical (q - 1) * radical (σ 1 (q ^ e))) * q := by
        rw [h4]; exact Nat.mul_le_mul_right q h2
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
        Nat.mul_le_mul_right q (Nat.mul_le_mul_right _ h3)
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  have hrad_leR : (radical (1 * y * z) : ℝ) ≤ (q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ) := by
    exact_mod_cast hrad_le
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.pos
  have hrad_σ_pos : (0 : ℝ) < (radical (σ 1 (q ^ e)) : ℝ) :=
    Nat.cast_pos.mpr (radical_pos_snpc _)
  have hpow_ge : (q : ℝ) ^ (2 * R + 5) ≤ (z : ℝ) := by
    have hnat : q ^ (2 * R + 5) ≤ q ^ (e + 1) := Nat.pow_le_pow_right hq.pos (by omega)
    exact_mod_cast hnat
  have hsq_lt : (q : ℝ) ^ 5 * ((q : ℝ) ^ R) ^ 2 <
      (q : ℝ) ^ 5 * (radical (σ 1 (q ^ e)) : ℝ) ^ 2 := by
    have hlhs : (q : ℝ) ^ 5 * ((q : ℝ) ^ R) ^ 2 = (q : ℝ) ^ (2 * R + 5) := by
      rw [← pow_mul, mul_comm R 2, ← pow_add, add_comm 5 (2 * R)]
    have hsq_rad : (radical (1 * y * z) : ℝ) ^ 2 ≤
        ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hrad_leR 2
    have hrhs_pos : 0 < (q : ℝ) ^ 4 * (radical (σ 1 (q ^ e)) : ℝ) ^ 2 := by positivity
    calc
      (q : ℝ) ^ 5 * ((q : ℝ) ^ R) ^ 2 = (q : ℝ) ^ (2 * R + 5) := hlhs
      _ ≤ (z : ℝ) := hpow_ge
      _ ≤ K * (radical (1 * y * z) : ℝ) ^ 2 := hinst
      _ ≤ K * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_rad hK.le
      _ = K * ((q : ℝ) ^ 4 * (radical (σ 1 (q ^ e)) : ℝ) ^ 2) := by ring
      _ < (q : ℝ) * ((q : ℝ) ^ 4 * (radical (σ 1 (q ^ e)) : ℝ) ^ 2) :=
          mul_lt_mul_of_pos_right hKq hrhs_pos
      _ = (q : ℝ) ^ 5 * (radical (σ 1 (q ^ e)) : ℝ) ^ 2 := by ring
  have hlt_sq : ((q : ℝ) ^ R) ^ 2 < (radical (σ 1 (q ^ e)) : ℝ) ^ 2 :=
    lt_of_mul_lt_mul_left hsq_lt (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 5)
  have hlt_R : (q : ℝ) ^ R < (radical (σ 1 (q ^ e)) : ℝ) := by
    nlinarith [pow_nonneg hq_pos.le R, hrad_σ_pos]
  exact_mod_cast hlt_R

/-- **Super-Norton × weak `ε = 1` `abc` Norton-scale radical explosion**: at Norton scale
`ω(n) ≤ C p₁² / log p₁`, at least `(1/2 - ε) p₁² / log p₁` distinct prime factors `q ∣ n`
satisfy `q ^ R < rad(σ(q ^ v_q(n)))`. -/
theorem super_norton_abc_high_radical_count_norton_scale
    (hSN : SuperNortonHighExpCountStmt) (hABC : ABCConjectureStmt) (R : ℕ) {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.primeFactors.card : ℝ) ≤ C * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) →
      (1 / 2 - ε) * (n.minFac : ℝ) ^ 2 / Real.log (n.minFac : ℝ) ≤
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ) := by
  obtain ⟨K, hK, hABC1⟩ := hABC 1 one_pos
  have hABC2 := abc_rpow_two_of_eps_one_snpc hABC1
  obtain ⟨P₁, hP₁⟩ := hSN (R + 2) (by omega) hC hε hε2
  refine ⟨max P₁ (⌊K⌋₊ + 1), fun n hodd hperf hmin hω ↦ ?_⟩
  have hP1_le : P₁ ≤ n.minFac := (le_max_left _ _).trans hmin
  have hK_lt_mf : K < (n.minFac : ℝ) := by
    have h1 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
    have h2 : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (le_max_right P₁ (⌊K⌋₊ + 1)).trans hmin
    push_cast at h2
    linarith
  have hsub :
      n.primeFactors.filter (fun q ↦ 2 * (R + 2) < n.factorization q) ⊆
        n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) := by
    intro q hq
    obtain ⟨hq_mem, hq_exp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pr, _, _, hmf_le_q⟩ := (opn_prime_props_snpc hodd hperf).2 q hq_mem
    have hKq : K < (q : ℝ) := hK_lt_mf.trans_le (Nat.cast_le.mpr hmf_le_q)
    exact Finset.mem_filter.mpr
      ⟨hq_mem, abc_high_exp_imp_component_radical_gt_pow hK hABC2 hq_pr hKq (by omega)⟩
  exact (hP₁ n hodd hperf hP1_le hω).trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- **Super-Norton × weak `ε = 1` `abc` component-radical dichotomy**: for every `R : ℕ`,
`β < 2`, and `A > 0`, every odd perfect number with sufficiently large `n.minFac` satisfies
either `p₁ ^ A < ω(n)` or `p₁ ^ β < #{q ∣ n : q ^ R < rad(σ(q ^ v_q(n)))}`. -/
theorem super_norton_abc_component_radical_dichotomy
    (hSNc : SuperNortonConcentrationStmt) (hABC : ABCConjectureStmt)
    (R : ℕ) {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ) := by
  obtain ⟨K, hK, hABC1⟩ := hABC 1 one_pos
  have hABC2 := abc_rpow_two_of_eps_one_snpc hABC1
  obtain ⟨P₁, hP₁⟩ := hSNc (R + 2) (by omega) hβ hA
  refine ⟨max P₁ (⌊K⌋₊ + 1), fun n hodd hperf hmin ↦ ?_⟩
  by_cases hR :
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ)
  · exact Or.inr hR
  · left
    push Not at hR
    have hP1_le : P₁ ≤ n.minFac := (le_max_left _ _).trans hmin
    have hK_lt_mf : K < (n.minFac : ℝ) := by
      have h1 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
      have h2 : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
        exact_mod_cast (le_max_right P₁ (⌊K⌋₊ + 1)).trans hmin
      push_cast at h2
      linarith
    have hsub :
        n.primeFactors.filter (fun q ↦ 2 * (R + 2) < n.factorization q) ⊆
          n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) := by
      intro q hq
      obtain ⟨hq_mem, hq_exp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_pr, _, _, hmf_le_q⟩ := (opn_prime_props_snpc hodd hperf).2 q hq_mem
      have hKq : K < (q : ℝ) := hK_lt_mf.trans_le (Nat.cast_le.mpr hmf_le_q)
      exact Finset.mem_filter.mpr
        ⟨hq_mem, abc_high_exp_imp_component_radical_gt_pow hK hABC2 hq_pr hKq (by omega)⟩
    exact hP₁ n hodd hperf hP1_le ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hR)

private lemma component_omega_gt_of_radical_gt_and_poly_spread_snpc {n q M : ℕ} {D : ℝ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors)
    (hD : 0 < D) (hP1 : (nthLargestPrimeFactor n 1 : ℝ) ≤ (n.minFac : ℝ) ^ D)
    (hqR : q ^ ⌈D * (M : ℝ)⌉₊ < radical (σ 1 (q ^ n.factorization q))) :
    M < (σ 1 (q ^ n.factorization q)).primeFactors.card := by
  set R : ℕ := ⌈D * (M : ℝ)⌉₊
  obtain ⟨hmf3, hq_all⟩ := opn_prime_props_snpc hodd hperf
  have hmf1 : (1 : ℝ) < (n.minFac : ℝ) := by
    have : (3 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmf3
    linarith
  have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := zero_lt_one.trans hmf1
  have hmf_le_q : (n.minFac : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hq_all q hq).2.2.2
  have hrad_le := radical_sigma_component_le_P1_pow hodd hperf hq
  have hrad_leR :
      (radical (σ 1 (q ^ n.factorization q)) : ℝ) ≤
        (nthLargestPrimeFactor n 1 : ℝ) ^ (σ 1 (q ^ n.factorization q)).primeFactors.card := by
    exact_mod_cast hrad_le
  have hqR_R : (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
    exact_mod_cast hqR
  have hpow_lt :
      (n.minFac : ℝ) ^ (R : ℝ) <
        (n.minFac : ℝ) ^ (D * ((σ 1 (q ^ n.factorization q)).primeFactors.card : ℝ)) := by
    calc
      (n.minFac : ℝ) ^ (R : ℝ) = (n.minFac : ℝ) ^ R := Real.rpow_natCast _ R
      _ ≤ (q : ℝ) ^ R := pow_le_pow_left₀ hmf_pos.le hmf_le_q R
      _ < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := hqR_R
      _ ≤ (nthLargestPrimeFactor n 1 : ℝ) ^ (σ 1 (q ^ n.factorization q)).primeFactors.card :=
          hrad_leR
      _ ≤ ((n.minFac : ℝ) ^ D) ^ (σ 1 (q ^ n.factorization q)).primeFactors.card :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hP1 _
      _ = (n.minFac : ℝ) ^ (D * ((σ 1 (q ^ n.factorization q)).primeFactors.card : ℝ)) := by
          rw [← Real.rpow_natCast ((n.minFac : ℝ) ^ D), ← Real.rpow_mul hmf_pos.le]
  have hexp_lt : (R : ℝ) < D * ((σ 1 (q ^ n.factorization q)).primeFactors.card : ℝ) :=
    (Real.rpow_lt_rpow_left_iff hmf1).mp hpow_lt
  have hDM_le : D * (M : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hM_ltR : (M : ℝ) < ((σ 1 (q ^ n.factorization q)).primeFactors.card : ℝ) := by
    nlinarith
  exact_mod_cast hM_ltR

/-- **Super-Norton × weak `ε = 1` `abc` spread–degree trilemma**: for every `M : ℕ`, `β < 2`,
`A > 0`, and `D > 0`, every odd perfect number with sufficiently large `n.minFac` satisfies:
1. `p₁ ^ A < ω(n)`, OR
2. `p₁ ^ D < P₁(n)`, OR
3. `p₁ ^ β < #{q ∣ n : M < ω(σ(q ^ v_q(n)))}`. -/
theorem super_norton_abc_spread_degree_trilemma
    (hSNc : SuperNortonConcentrationStmt) (hABC : ABCConjectureStmt)
    (M : ℕ) {β A D : ℝ} (hβ : β < 2) (hA : 0 < A) (hD : 0 < D) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card)).card : ℝ) := by
  let R : ℕ := ⌈D * (M : ℝ)⌉₊
  obtain ⟨P₀, hP₀⟩ := super_norton_abc_component_radical_dichotomy hSNc hABC R hβ hA
  refine ⟨P₀, fun n hodd hperf hmin ↦ ?_⟩
  rcases hP₀ n hodd hperf hmin with hω | hrad
  · exact Or.inl hω
  · by_cases hP1 : (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ)
    · exact Or.inr (Or.inl hP1)
    · right
      right
      push Not at hP1
      have hsub :
          n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) ⊆
            n.primeFactors.filter
              (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card) := by
        intro q hq
        obtain ⟨hq_mem, hq_rad⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr
          ⟨hq_mem,
            component_omega_gt_of_radical_gt_and_poly_spread_snpc hodd hperf hq_mem hD hP1 hq_rad⟩
      exact hrad.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))

private lemma spread_or_local_radical_of_linear_pasten_and_max_exp_snpc {n : ℕ} {K D R : ℝ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hK : 0 < K) (hR : 0 < R)
    (hK_lt_mf : K < (n.minFac : ℝ))
    (hlin_pasten : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        K * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ n.factorization q)) : ℝ)))
    (hmax_exp : ∃ q ∈ n.primeFactors,
      (n.minFac : ℝ) ^ (D * (R + 2) + 1) < (n.factorization q : ℝ)) :
    (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
    ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
  by_cases hP1 : (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ)
  · exact Or.inl hP1
  · right
    push Not at hP1
    obtain ⟨q, hq_mem, hq_exp⟩ := hmax_exp
    refine ⟨q, hq_mem, ?_⟩
    by_contra hrad_le
    push Not at hrad_le
    obtain ⟨hmf3, hq_all⟩ := opn_prime_props_snpc hodd hperf
    have hmf_pos : (0 : ℝ) < (n.minFac : ℝ) := by
      have : (3 : ℝ) ≤ (n.minFac : ℝ) := by exact_mod_cast hmf3
      linarith
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (hq_all q hq_mem).2.2.1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hlogq_gt1 : (1 : ℝ) < Real.log (q : ℝ) := by
      have he : Real.exp 1 < (q : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hlog := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at hlog
    have hq_le_pD : (q : ℝ) ≤ (n.minFac : ℝ) ^ D :=
      (Nat.cast_le.mpr (le_nthLargestPrimeFactor_one_of_mem hq_mem)).trans hP1
    have hstep1 : (n.factorization q : ℝ) ≤ K * (n.minFac : ℝ) ^ (D * (R + 2)) := by
      have hv_le : (n.factorization q : ℝ) ≤
          ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
        have h1 : (n.factorization q : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ _
        nlinarith [Nat.cast_nonneg (α := ℝ) (n.factorization q + 1)]
      have h2R : (q : ℝ) ^ 2 * (q : ℝ) ^ R = (q : ℝ) ^ (R + 2) := by
        rw [← Real.rpow_natCast (q : ℝ) 2, ← Real.rpow_add hq_pos]
        congr 1; push_cast; ring
      have hqR2_le : (q : ℝ) ^ (R + 2) ≤ (n.minFac : ℝ) ^ (D * (R + 2)) := by
        calc
          (q : ℝ) ^ (R + 2) ≤ ((n.minFac : ℝ) ^ D) ^ (R + 2) :=
            Real.rpow_le_rpow hq_pos.le hq_le_pD (by linarith)
          _ = (n.minFac : ℝ) ^ (D * (R + 2)) := (Real.rpow_mul hmf_pos.le D (R + 2)).symm
      calc
        (n.factorization q : ℝ) ≤ ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := hv_le
        _ ≤ K * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ n.factorization q)) : ℝ)) := hlin_pasten q hq_mem
        _ ≤ K * ((q : ℝ) ^ 2 * (q : ℝ) ^ R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrad_le (by positivity)) hK.le
        _ = K * (q : ℝ) ^ (R + 2) := by rw [h2R]
        _ ≤ K * (n.minFac : ℝ) ^ (D * (R + 2)) := mul_le_mul_of_nonneg_left hqR2_le hK.le
    have hsplit : (n.minFac : ℝ) ^ (D * (R + 2) + 1) =
        (n.minFac : ℝ) * (n.minFac : ℝ) ^ (D * (R + 2)) := by
      rw [Real.rpow_add hmf_pos, Real.rpow_one, mul_comm]
    have hlt : (n.minFac : ℝ) * (n.minFac : ℝ) ^ (D * (R + 2)) <
        K * (n.minFac : ℝ) ^ (D * (R + 2)) :=
      (hsplit ▸ hq_exp).trans_le hstep1
    have hmf_lt_K : (n.minFac : ℝ) < K :=
      lt_of_mul_lt_mul_right hlt (Real.rpow_nonneg hmf_pos.le _)
    linarith

/-- **Pasten Dec 2026 ALONE (NO `abc`!) sub-quadratic spread-or-local-radical dichotomy**:
whenever `#{q ∣ n : 2 < v_q(n)} ≤ p₁ ^ β` (`β < 2`), Pasten Dec 2026 alone forces either
super-polynomial prime spread `p₁ ^ D < P₁(n)` or a local component radical explosion
`∃ q ∈ n.primeFactors, q ^ R < rad(σ(q ^ v_q(n)))` for every `D > 0` and `R > 0`. -/
theorem subquadratic_high_exp_pasten_spread_or_local_radical
    (hSNc : SuperNortonConcentrationStmt) {C : ℝ} (hPasten : PastenDec2026ABCStmt C)
    {β D R : ℝ} (hβ : β < 2) (hD : 0 < D) (hR : 0 < R) :
    ∃ P₀ : ℕ, ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
  obtain ⟨c₁, hc₁, hcomp⟩ := opn_component_radical_superpoly_of_pasten_dec2026 hPasten one_pos
  have hA : 0 < D * (R + 2) + 1 := by positivity
  obtain ⟨P₁, hP₁⟩ := super_polynomial_max_exp_of_few_high_exp hSNc hβ hA
  refine ⟨max P₁ (⌊c₁⁻¹⌋₊ + 1), fun n hodd hperf hmin hH_ub ↦ ?_⟩
  have hP1_le : P₁ ≤ n.minFac := (le_max_left _ _).trans hmin
  have hK_lt_mf : c₁⁻¹ < (n.minFac : ℝ) := by
    have h1 : c₁⁻¹ < (⌊c₁⁻¹⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one c₁⁻¹
    have h2 : ((⌊c₁⁻¹⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (le_max_right P₁ (⌊c₁⁻¹⌋₊ + 1)).trans hmin
    push_cast at h2
    linarith
  have hlin : ∀ q ∈ n.primeFactors,
      ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
        c₁⁻¹ * ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ n.factorization q)) : ℝ)) := by
    intro q hq
    have h := hcomp n q hodd hperf hq
    rw [Real.rpow_one] at h
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc₁).le
    rwa [← mul_assoc, inv_mul_cancel₀ hc₁.ne', one_mul] at hmul
  exact spread_or_local_radical_of_linear_pasten_and_max_exp_snpc hodd hperf (inv_pos.mpr hc₁) hR
    hK_lt_mf hlin (hP₁ n hodd hperf hP1_le hH_ub)

/-! ### Block 4 — Pure-Mathlib Explicit GRH Linnik & Explicit-Threshold GRH Couplings -/

/-- Positivity of `thetaAP q (a : ZMod q) x` yields a prime `p ≤ x` with `p % q = a % q`. -/
theorem exists_prime_modEq_of_thetaAP_pos {q a : ℕ} {x : ℝ}
    (hx : 0 ≤ x) (hpos : 0 < thetaAP q (a : ZMod q) x) :
    ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧ (p : ℝ) ≤ x := by
  unfold thetaAP at hpos
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod q) = (a : ZMod q))
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hzero : ∑ p ∈ S, Real.log (p : ℝ) = 0 := by rw [hempty]; exact Finset.sum_empty
    change 0 < ∑ p ∈ S, Real.log (p : ℝ) at hpos
    linarith
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpIcc, hpPrime, hpMod⟩ := Finset.mem_filter.mp hp
  refine ⟨p, hpPrime, (ZMod.natCast_eq_natCast_iff p a q).mp hpMod,
    (Nat.le_floor_iff hx).mp (Finset.mem_Icc.mp hpIcc).2⟩

/-- **Explicit Bach / ERH-exponent Linnik cutoff from single-log `θ` lower bound** (100% pure
Mathlib): from `α x / φ(q) - c √x log(qx) ≤ θ(x; q, a)`, every reduced residue class modulo
`q ≥ 2` contains a prime `p ≤ (8 (c / α) + 3) ^ 4 * (φ(q) log q) ^ 2`. -/
theorem explicit_linnik_of_bach_theta_lower {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hθ : ExplicitGRHBachThetaLowerStmt α c) :
    ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ (8 * (c / α) + 3) ^ 4 * ((q.totient : ℝ) * Real.log (q : ℝ)) ^ 2 := by
  intro q a hq hcop
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq_gt : (1 / 2 : ℝ) < Real.log (q : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hq_real)
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hlogq_le_q : Real.log (q : ℝ) ≤ (q : ℝ) :=
    (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
  set lam : ℝ := c / α
  have hlam_pos : 0 < lam := div_pos hc hα
  set u : ℝ := 8 * lam + 3
  have hu_ge3 : 3 ≤ u := by dsimp only [u]; linarith
  set B : ℝ := u ^ 2
  have hB_ge9 : 9 ≤ B := by dsimp only [B]; nlinarith
  set M : ℝ := (q.totient : ℝ) * Real.log (q : ℝ)
  have hM_ge : 1 / 2 ≤ M := by dsimp only [M]; nlinarith
  set x : ℝ := (B * M) ^ 2
  have hBM_pos : 0 < B * M := by positivity
  have hx3 : 3 ≤ x := by
    dsimp only [x]
    have hBM : 9 / 2 ≤ B * M := by nlinarith
    nlinarith
  have hsqrt_x : Real.sqrt x = B * M := Real.sqrt_sq hBM_pos.le
  have hqx_le : (q : ℝ) * x ≤ B ^ 2 * (q : ℝ) ^ 5 := by
    have hM_le : M ≤ (q : ℝ) ^ 2 := by dsimp only [M]; nlinarith
    have hM2_le : M ^ 2 ≤ (q : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hM_le 2
      linarith [show ((q : ℝ) ^ 2) ^ 2 = (q : ℝ) ^ 4 by ring]
    calc (q : ℝ) * x = (q : ℝ) * (B ^ 2 * M ^ 2) := by dsimp only [x]; ring
      _ ≤ (q : ℝ) * (B ^ 2 * (q : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2_le (sq_nonneg B)) hq_pos.le
      _ = B ^ 2 * (q : ℝ) ^ 5 := by ring
  have hlogqx_le : Real.log ((q : ℝ) * x) ≤ 4 * u + 5 * Real.log (q : ℝ) := by
    have h1 : Real.log ((q : ℝ) * x) ≤ Real.log (B ^ 2 * (q : ℝ) ^ 5) :=
      Real.log_le_log (by positivity) hqx_le
    have hrhs : Real.log (B ^ 2 * (q : ℝ) ^ 5) = 2 * Real.log B + 5 * Real.log (q : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow B 2, Real.log_pow (q : ℝ) 5]
      push_cast; ring
    have hlogB : Real.log B ≤ 2 * u := by
      dsimp only [B]; rw [Real.log_pow]; push_cast
      have hu_log : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    linarith
  have hlogqx_lt : Real.log ((q : ℝ) * x) < (8 * u + 5) * Real.log (q : ℝ) := by
    have h4u : 4 * u < 8 * u * Real.log (q : ℝ) := by nlinarith
    linarith
  have hmain_lt : c * Real.sqrt x * Real.log ((q : ℝ) * x) < α * x / (q.totient : ℝ) := by
    have hstep1 : c * Real.log ((q : ℝ) * x) < α * B * Real.log (q : ℝ) := by
      have hc_eq : c = α * lam := by dsimp only [lam]; field_simp [hα.ne']
      have hlam_poly : lam * (8 * u + 5) < B := by dsimp only [B, u]; nlinarith
      calc c * Real.log ((q : ℝ) * x)
          < c * ((8 * u + 5) * Real.log (q : ℝ)) := mul_lt_mul_of_pos_left hlogqx_lt hc
        _ = α * (lam * (8 * u + 5)) * Real.log (q : ℝ) := by rw [hc_eq]; ring
        _ < α * B * Real.log (q : ℝ) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlam_poly hα) hlogq_pos
    have hmul := mul_lt_mul_of_pos_left hstep1 hBM_pos
    have hrhs : B * M * (α * B * Real.log (q : ℝ)) = α * x / (q.totient : ℝ) := by
      dsimp only [x, M]; field_simp [hφ_pos.ne']
    rw [hsqrt_x]; linarith
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hθ_pos : 0 < thetaAP q (a : ZMod q) x := by
    have hlow := hθ q hq (a : ZMod q) ha_unit x hx3
    linarith
  obtain ⟨p, hpPr, hpMod, hpLe⟩ := exists_prime_modEq_of_thetaAP_pos (by linarith) hθ_pos
  refine ⟨p, hpPr, hpMod, ?_⟩
  have hx_eq : x = (8 * (c / α) + 3) ^ 4 * ((q.totient : ℝ) * Real.log (q : ℝ)) ^ 2 := by
    dsimp only [x, B, u, lam, M]; ring
  rwa [← hx_eq]

/-- Direct discharge of `Assumptions.EffectiveLinnikERHStmt` from `ExplicitGRHBachThetaLowerStmt`. -/
theorem effectiveLinnikERH_of_bach_theta_lower {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hθ : ExplicitGRHBachThetaLowerStmt α c) :
    EffectiveLinnikERHStmt :=
  ⟨(8 * (c / α) + 3) ^ 4, by positivity, explicit_linnik_of_bach_theta_lower hα hc hθ⟩

/-- **Explicit quadratic-log GRH Linnik cutoff from `ExplicitGRHThetaAPStmt c`** (100% pure
Mathlib): from `|θ(x; q, a) - x / φ(q)| ≤ c √x (log(qx))²`, every reduced residue class modulo
`q ≥ 2` contains a prime `p ≤ (20 √c + 2) ^ 8 * (φ(q) (log q)²) ^ 2`. -/
theorem explicit_linnik_of_grh_theta_bound {c : ℝ} (hc : 0 < c)
    (hθ : ExplicitGRHThetaAPStmt c) :
    ∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ (20 * Real.sqrt c + 2) ^ 8 * ((q.totient : ℝ) * Real.log (q : ℝ) ^ 2) ^ 2 := by
  intro q a hq hcop
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφ_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.totient_le q
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogq_gt : (1 / 2 : ℝ) < Real.log (q : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hq_real)
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith
  have hlogq_le_q : Real.log (q : ℝ) ≤ (q : ℝ) :=
    (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
  set u : ℝ := 20 * Real.sqrt c + 2
  have hu_ge2 : 2 ≤ u := by have : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c; dsimp only [u]; linarith
  set B : ℝ := u ^ 4
  have hB_ge16 : 16 ≤ B := by
    dsimp only [B]
    have h2 : (2 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge2 4
    norm_num at h2; exact h2
  set M : ℝ := (q.totient : ℝ) * Real.log (q : ℝ) ^ 2
  have hM_ge : 1 / 4 ≤ M := by
    dsimp only [M]
    have hsq : (1 / 4 : ℝ) < Real.log (q : ℝ) ^ 2 := by nlinarith
    nlinarith
  set x : ℝ := (B * M) ^ 2
  have hBM_pos : 0 < B * M := by positivity
  have hx3 : 3 ≤ x := by
    dsimp only [x]
    have hBM : 4 ≤ B * M := by nlinarith
    nlinarith
  have hsqrt_x : Real.sqrt x = B * M := Real.sqrt_sq hBM_pos.le
  have hqx_le : (q : ℝ) * x ≤ B ^ 2 * (q : ℝ) ^ 7 := by
    have hlogq2_le : Real.log (q : ℝ) ^ 2 ≤ (q : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogq_pos.le hlogq_le_q 2
    have hM_le : M ≤ (q : ℝ) ^ 3 := by
      dsimp only [M]
      calc (q.totient : ℝ) * Real.log (q : ℝ) ^ 2
          ≤ (q : ℝ) * (q : ℝ) ^ 2 := mul_le_mul hφ_le_q hlogq2_le (sq_nonneg _) hq_pos.le
        _ = (q : ℝ) ^ 3 := by ring
    have hM2_le : M ^ 2 ≤ (q : ℝ) ^ 6 := by
      have := pow_le_pow_left₀ (by positivity) hM_le 2
      linarith [show ((q : ℝ) ^ 3) ^ 2 = (q : ℝ) ^ 6 by ring]
    calc (q : ℝ) * x = (q : ℝ) * (B ^ 2 * M ^ 2) := by dsimp only [x]; ring
      _ ≤ (q : ℝ) * (B ^ 2 * (q : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM2_le (sq_nonneg B)) hq_pos.le
      _ = B ^ 2 * (q : ℝ) ^ 7 := by ring
  have hlogqx_lt : Real.log ((q : ℝ) * x) < (16 * u + 7) * Real.log (q : ℝ) := by
    have h1 : Real.log ((q : ℝ) * x) ≤ Real.log (B ^ 2 * (q : ℝ) ^ 7) :=
      Real.log_le_log (by positivity) hqx_le
    have hrhs : Real.log (B ^ 2 * (q : ℝ) ^ 7) = 2 * Real.log B + 7 * Real.log (q : ℝ) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow B 2, Real.log_pow (q : ℝ) 7]
      push_cast; ring
    have hlogB : Real.log B ≤ 4 * u := by
      dsimp only [B]; rw [Real.log_pow]; push_cast
      have hu_log : Real.log u ≤ u := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      linarith
    have h8u : 8 * u < 16 * u * Real.log (q : ℝ) := by nlinarith
    linarith
  have hlogqx_nn : 0 ≤ Real.log ((q : ℝ) * x) := Real.log_nonneg (by nlinarith)
  have hlogqx_sq_lt : Real.log ((q : ℝ) * x) ^ 2 < (20 * u) ^ 2 * Real.log (q : ℝ) ^ 2 := by
    have h1 : Real.log ((q : ℝ) * x) < 20 * u * Real.log (q : ℝ) := by
      have : 16 * u + 7 ≤ 20 * u := by linarith
      nlinarith
    have hsq := sq_lt_sq' (by linarith) h1
    linarith [show (20 * u * Real.log (q : ℝ)) ^ 2 = (20 * u) ^ 2 * Real.log (q : ℝ) ^ 2 by ring]
  have hmain_lt : c * Real.sqrt x * Real.log ((q : ℝ) * x) ^ 2 < x / (q.totient : ℝ) := by
    have hc400 : c * (20 * u) ^ 2 < B := by
      have hsq_c : (20 * Real.sqrt c) ^ 2 = 400 * c := by
        rw [mul_pow, Real.sq_sqrt hc.le]; norm_num
      have hlt_u : (20 * Real.sqrt c) ^ 2 < u ^ 2 := by
        dsimp only [u]; have : 0 ≤ Real.sqrt c := Real.sqrt_nonneg c; nlinarith
      dsimp only [B]; have hu2_pos : 0 < u ^ 2 := by positivity
      calc c * (20 * u) ^ 2 = (400 * c) * u ^ 2 := by ring
        _ = (20 * Real.sqrt c) ^ 2 * u ^ 2 := by rw [hsq_c]
        _ < u ^ 2 * u ^ 2 := mul_lt_mul_of_pos_right hlt_u hu2_pos
        _ = u ^ 4 := by ring
    have hstep1 : c * Real.log ((q : ℝ) * x) ^ 2 < B * Real.log (q : ℝ) ^ 2 := by
      calc c * Real.log ((q : ℝ) * x) ^ 2
          < c * ((20 * u) ^ 2 * Real.log (q : ℝ) ^ 2) := mul_lt_mul_of_pos_left hlogqx_sq_lt hc
        _ = (c * (20 * u) ^ 2) * Real.log (q : ℝ) ^ 2 := by ring
        _ < B * Real.log (q : ℝ) ^ 2 := mul_lt_mul_of_pos_right hc400 (sq_pos_of_pos hlogq_pos)
    have hmul := mul_lt_mul_of_pos_left hstep1 hBM_pos
    have hrhs : B * M * (B * Real.log (q : ℝ) ^ 2) = x / (q.totient : ℝ) := by
      dsimp only [x, M]; field_simp [hφ_pos.ne']
    rw [hsqrt_x]; linarith
  have ha_unit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr hcop
  have hθ_pos : 0 < thetaAP q (a : ZMod q) x := by
    have hlow := (abs_le.mp (hθ q (by omega) (a : ZMod q) ha_unit x hx3)).1
    linarith
  obtain ⟨p, hpPr, hpMod, hpLe⟩ := exists_prime_modEq_of_thetaAP_pos (by linarith) hθ_pos
  refine ⟨p, hpPr, hpMod, ?_⟩
  have hx_eq : x = (20 * Real.sqrt c + 2) ^ 8 * ((q.totient : ℝ) * Real.log (q : ℝ) ^ 2) ^ 2 := by
    dsimp only [x, B, u, M]; ring
  rwa [← hx_eq]

/-- **Explicit-threshold GRH super-polynomial `ω(n)` dichotomy**: under `ExplicitGRHThetaAPStmt c`
and `ExplicitGRHSuperNortonBridgeStmt P_grh`, every odd perfect number `n` with
`P_grh c K β A ≤ n.minFac` satisfies `p₁ ^ A < ω(n) ∨ p₁ ^ β < #{q ∣ n : 2 * K < v_q(n)}`. -/
theorem explicit_grh_omega_gt_rpow {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ}
    (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c) (K : ℕ) (hK : 1 ≤ K)
    {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      P_grh c K β A ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) := by
  intro n hodd hperf hmin
  by_cases hH :
      ((n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)).card : ℝ) ≤
        (n.minFac : ℝ) ^ β
  · exact Or.inl (hBridge hc hθ K hK hβ hA n hodd hperf hmin hH)
  · exact Or.inr (lt_of_not_ge hH)

/-- Explicit minimum-prime threshold under GRH for super-polynomial maximum exponent under
`#{q ∣ n : 2 < v_q(n)} ≤ p₁ ^ β` (`β < 2`). -/
@[expose] noncomputable def grhMaxExpThreshold (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ) (c β A : ℝ) : ℕ :=
  max 18 (P_grh c 1 β (A + max β 0 + 1))

/-- **Explicit-threshold GRH super-polynomial maximum exponent** (via unconditional `51/19`):
whenever `grhMaxExpThreshold P_grh c β A ≤ n.minFac` and `#{q ∣ n : 2 < v_q(n)} ≤ p₁ ^ β`,
there exists `q ∈ n.primeFactors` with `p₁ ^ A < v_q(n)`. -/
theorem explicit_super_polynomial_max_exp_of_few_high_exp_of_grh
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c) {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      grhMaxExpThreshold P_grh c β A ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      ∃ q ∈ n.primeFactors, (n.minFac : ℝ) ^ A < (n.factorization q : ℝ) := by
  intro n hodd hperf hmin hH_ub
  have hA' : 0 < A + max β 0 + 1 := by
    have : 0 ≤ max β 0 := le_max_right β 0; linarith
  have hp18 : 18 ≤ n.minFac := (le_max_left 18 _).trans hmin
  have hP1 : P_grh c 1 β (A + max β 0 + 1) ≤ n.minFac := (le_max_right 18 _).trans hmin
  have hH_ub' : ((n.primeFactors.filter (fun q ↦ 2 * 1 < n.factorization q)).card : ℝ) ≤
      (n.minFac : ℝ) ^ β := by
    simpa only [mul_one] using hH_ub
  exact max_exp_gt_rpow_of_omega_gt_and_few_high_exp_snpc hodd hperf hp18 hA hH_ub
    (hBridge hc hθ 1 le_rfl hβ hA' n hodd hperf hP1 hH_ub')

/-- Explicit minimum-prime threshold under GRH + effective `abc` for the component-radical
dichotomy. -/
@[expose] noncomputable def grhABCComponentRadicalThreshold
    (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ) (c : ℝ) (K : ℝ → ℝ) (R : ℕ) (β A : ℝ) : ℕ :=
  max (⌊K 1⌋₊ + 1) (P_grh c (R + 2) β A)

/-- **Explicit-threshold GRH × effective `ε = 1` `abc` component-radical dichotomy**. -/
theorem explicit_super_norton_grh_abc_component_radical_dichotomy
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    (R : ℕ) {β A : ℝ} (hβ : β < 2) (hA : 0 < A) :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      grhABCComponentRadicalThreshold P_grh c K R β A ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q)))).card : ℝ) := by
  intro n hodd hperf hmin
  obtain ⟨hK1, hABC1⟩ := hABC 1 one_pos
  have hABC2 := abc_rpow_two_of_eps_one_snpc hABC1
  have hP1 : P_grh c (R + 2) β A ≤ n.minFac := (le_max_right _ _).trans hmin
  rcases explicit_grh_omega_gt_rpow hBridge hc hθ (R + 2) (by omega) hβ hA n hodd hperf hP1 with
      hω | hH
  · exact Or.inl hω
  · right
    have hK_lt_mf : K 1 < (n.minFac : ℝ) := by
      have h1 : K 1 < (⌊K 1⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (K 1)
      have h2 : ((⌊K 1⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
        exact_mod_cast (le_max_left (⌊K 1⌋₊ + 1) _).trans hmin
      push_cast at h2; linarith
    have hsub :
        n.primeFactors.filter (fun q ↦ 2 * (R + 2) < n.factorization q) ⊆
          n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) := by
      intro q hq
      obtain ⟨hq_mem, hq_exp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hq_pr, _, _, hmf_le_q⟩ := (opn_prime_props_snpc hodd hperf).2 q hq_mem
      have hKq : K 1 < (q : ℝ) := hK_lt_mf.trans_le (Nat.cast_le.mpr hmf_le_q)
      exact Finset.mem_filter.mpr
        ⟨hq_mem, abc_high_exp_imp_component_radical_gt_pow hK1 hABC2 hq_pr hKq (by omega)⟩
    exact hH.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- Explicit minimum-prime threshold under GRH + effective `abc` for the spread–degree trilemma. -/
@[expose] noncomputable def grhABCSpreadDegreeThreshold
    (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ) (c : ℝ) (K : ℝ → ℝ) (M : ℕ) (β A D : ℝ) : ℕ :=
  grhABCComponentRadicalThreshold P_grh c K ⌈D * (M : ℝ)⌉₊ β A

/-- **Explicit-threshold GRH × effective `ε = 1` `abc` spread–degree trilemma**. -/
theorem explicit_super_norton_grh_abc_spread_degree_trilemma
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    (M : ℕ) {β A D : ℝ} (hβ : β < 2) (hA : 0 < A) (hD : 0 < D) :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      grhABCSpreadDegreeThreshold P_grh c K M β A D ≤ n.minFac →
      (n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      (n.minFac : ℝ) ^ β <
        ((n.primeFactors.filter
          (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card)).card : ℝ) := by
  intro n hodd hperf hmin
  let R : ℕ := ⌈D * (M : ℝ)⌉₊
  rcases explicit_super_norton_grh_abc_component_radical_dichotomy hBridge hc hθ hABC R hβ hA
      n hodd hperf hmin with hω | hrad
  · exact Or.inl hω
  · by_cases hP1 : (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ)
    · exact Or.inr (Or.inl hP1)
    · right; right; push Not at hP1
      have hsub :
          n.primeFactors.filter (fun q ↦ q ^ R < radical (σ 1 (q ^ n.factorization q))) ⊆
            n.primeFactors.filter
              (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card) := by
        intro q hq
        obtain ⟨hq_mem, hq_rad⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr
          ⟨hq_mem,
            component_omega_gt_of_radical_gt_and_poly_spread_snpc hodd hperf hq_mem hD hP1 hq_rad⟩
      exact hrad.trans_le (Nat.cast_le.mpr (Finset.card_le_card hsub))

private lemma pasten_explicit_imp_linear_component_log_snpc {C : ℝ}
    (hPasten : PastenDec2026ABCStmt C) {n q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors) :
    ((n.factorization q + 1 : ℕ) : ℝ) * Real.log (q : ℝ) ≤
      Real.exp (C * Real.exp C / Real.log (Real.log 3)) *
        ((q : ℝ) ^ 2 * (radical (σ 1 (q ^ n.factorization q)) : ℝ)) := by
  obtain ⟨hK, habc⟩ := pasten_dec2026_imp_subexponential_abc_pure hPasten one_pos
  obtain ⟨hq_pr, _, hq3, _⟩ := (opn_prime_props_snpc hodd hperf).2 q hq
  let e : ℕ := n.factorization q
  let y : ℕ := (q - 1) * σ 1 (q ^ e)
  let z : ℕ := q ^ (e + 1)
  have hq1_pos : 0 < q - 1 := by omega
  have hσ_pos : 0 < σ 1 (q ^ e) := sigma_one_prime_pow_pos_snpc hq_pr e
  have hy_pos : 0 < y := Nat.mul_pos hq1_pos hσ_pos
  have hadd : 1 + y = z := one_add_pred_mul_sigma_one_prime_pow hq_pr e
  have hinst := habc 1 y z Nat.one_pos hy_pos hadd (Nat.coprime_one_left y)
  rw [div_one, Real.rpow_one] at hinst
  have hrad_le : radical (1 * y * z) ≤ q ^ 2 * radical (σ 1 (q ^ e)) := by
    rw [one_mul]
    have h1 := radical_mul_le hy_pos.ne' (pow_ne_zero (e + 1) hq_pr.ne_zero)
    have h2 := radical_mul_le hq1_pos.ne' hσ_pos.ne'
    have h3 : radical (q - 1) ≤ q := (radical_le_self_snpc hq1_pos).trans (Nat.sub_le q 1)
    have h4 : radical z = q := radical_prime_pow_snpc hq_pr (Nat.succ_ne_zero e)
    calc
      radical (y * z) ≤ radical y * q := by rwa [h4] at h1
      _ ≤ (q * radical (σ 1 (q ^ e))) * q :=
          Nat.mul_le_mul_right q (h2.trans (Nat.mul_le_mul_right _ h3))
      _ = q ^ 2 * radical (σ 1 (q ^ e)) := by ring
  have hrad_leR : (radical (1 * y * z) : ℝ) ≤ (q : ℝ) ^ 2 * (radical (σ 1 (q ^ e)) : ℝ) := by
    exact_mod_cast hrad_le
  have hlog_z : Real.log (z : ℝ) = ((e + 1 : ℕ) : ℝ) * Real.log (q : ℝ) := by
    simp only [z, Nat.cast_pow, Real.log_pow]
  rw [← hlog_z]
  exact hinst.trans (mul_le_mul_of_nonneg_left hrad_leR (Real.exp_pos _).le)

/-- Explicit minimum-prime threshold under GRH + explicit Pasten Dec 2026 (NO `abc`!) for the
sub-quadratic spread-or-local-radical dichotomy. -/
@[expose] noncomputable def grhPastenSpreadRadicalThreshold
    (P_grh : ℝ → ℕ → ℝ → ℝ → ℕ) (c C β D R : ℝ) : ℕ :=
  max (⌊Real.exp (C * Real.exp C / Real.log (Real.log 3))⌋₊ + 1)
    (grhMaxExpThreshold P_grh c β (D * (R + 2) + 1))

/-- **Explicit-threshold GRH × explicit Pasten Dec 2026 (NO `abc`!) spread-or-local-radical
dichotomy**. -/
theorem explicit_subquadratic_high_exp_grh_pasten_spread_or_local_radical
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c C β D R : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (hPasten : PastenDec2026ABCStmt C) (hβ : β < 2) (hD : 0 < D) (hR : 0 < R) :
    ∀ n : ℕ, Odd n → Nat.Perfect n →
      grhPastenSpreadRadicalThreshold P_grh c C β D R ≤ n.minFac →
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β →
      (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
      ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ) := by
  intro n hodd hperf hmin hH_ub
  let K : ℝ := Real.exp (C * Real.exp C / Real.log (Real.log 3))
  have hK_pos : 0 < K := Real.exp_pos _
  have hK_lt_mf : K < (n.minFac : ℝ) := by
    have h1 : K < (⌊K⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one K
    have h2 : ((⌊K⌋₊ + 1 : ℕ) : ℝ) ≤ (n.minFac : ℝ) := by
      exact_mod_cast (le_max_left (⌊K⌋₊ + 1) _).trans hmin
    push_cast at h2; linarith
  have hPmax : grhMaxExpThreshold P_grh c β (D * (R + 2) + 1) ≤ n.minFac :=
    (le_max_right _ _).trans hmin
  have hA : 0 < D * (R + 2) + 1 := by positivity
  exact spread_or_local_radical_of_linear_pasten_and_max_exp_snpc hodd hperf hK_pos hR hK_lt_mf
    (fun q hq ↦ pasten_explicit_imp_linear_component_log_snpc hPasten hodd hperf hq)
    (explicit_super_polynomial_max_exp_of_few_high_exp_of_grh hBridge hc hθ hβ hA n hodd hperf
      hPmax hH_ub)

/-- **Master Explicit-Threshold GRH × Super-Norton × Pasten Dec 2026 × Effective `abc` Trilemma**
(100% pure Mathlib, zero `TauCeti`, explicit thresholds, anti-`IMP-12`):
couples `ExplicitGRHThetaAPStmt c`, `ExplicitGRHSuperNortonBridgeStmt P_grh`,
`PastenDec2026ABCStmt C`, and `EffectiveABCConjectureStmt K` to yield simultaneously:
1. The explicit GRH quadratic-log Linnik bound for all `q ≥ 2`, `gcd(a, q) = 1`;
2. The Pasten-only trilemma at `grhPastenSpreadRadicalThreshold`:
   `p₁^β < #{q ∣ n : 2 < v_q}` OR `p₁^D < P₁(n)` OR `∃ q ∣ n, q^R < rad(σ(q^{v_q}))`;
3. The effective-`abc` spread–degree trilemma at `grhABCSpreadDegreeThreshold`:
   `p₁^A < ω(n)` OR `p₁^D < P₁(n)` OR `p₁^β < #{q ∣ n : M < ω(σ(q^{v_q}))}`. -/
theorem explicit_grh_super_norton_pasten_trilemma
    {P_grh : ℝ → ℕ → ℝ → ℝ → ℕ} (hBridge : ExplicitGRHSuperNortonBridgeStmt P_grh)
    {c C : ℝ} (hc : 0 < c) (hθ : ExplicitGRHThetaAPStmt c)
    (hPasten : PastenDec2026ABCStmt C)
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    (M : ℕ) {β A D R : ℝ} (hβ : β < 2) (hA : 0 < A) (hD : 0 < D) (hR : 0 < R) :
    (∀ q a : ℕ, 2 ≤ q → Nat.Coprime a q →
      ∃ p : ℕ, p.Prime ∧ p % q = a % q ∧
        (p : ℝ) ≤ (20 * Real.sqrt c + 2) ^ 8 * ((q.totient : ℝ) * Real.log (q : ℝ) ^ 2) ^ 2) ∧
    (∀ n : ℕ, Odd n → Nat.Perfect n →
      max (grhPastenSpreadRadicalThreshold P_grh c C β D R)
          (grhABCSpreadDegreeThreshold P_grh c K M β A D) ≤ n.minFac →
      ((n.minFac : ℝ) ^ β <
          ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ∨
        (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
        ∃ q ∈ n.primeFactors, (q : ℝ) ^ R < (radical (σ 1 (q ^ n.factorization q)) : ℝ)) ∧
      ((n.minFac : ℝ) ^ A < (n.primeFactors.card : ℝ) ∨
        (n.minFac : ℝ) ^ D < (nthLargestPrimeFactor n 1 : ℝ) ∨
        (n.minFac : ℝ) ^ β <
          ((n.primeFactors.filter
            (fun q ↦ M < (σ 1 (q ^ n.factorization q)).primeFactors.card)).card : ℝ))) := by
  refine ⟨explicit_linnik_of_grh_theta_bound hc hθ, fun n hodd hperf hmin ↦ ?_⟩
  have hminP : grhPastenSpreadRadicalThreshold P_grh c C β D R ≤ n.minFac :=
    (le_max_left _ _).trans hmin
  have hminA : grhABCSpreadDegreeThreshold P_grh c K M β A D ≤ n.minFac :=
    (le_max_right _ _).trans hmin
  refine ⟨?_, explicit_super_norton_grh_abc_spread_degree_trilemma hBridge hc hθ hABC M hβ hA hD
      n hodd hperf hminA⟩
  by_cases hH :
      ((n.primeFactors.filter (fun q ↦ 2 < n.factorization q)).card : ℝ) ≤ (n.minFac : ℝ) ^ β
  · exact Or.inr (explicit_subquadratic_high_exp_grh_pasten_spread_or_local_radical
      hBridge hc hθ hPasten hβ hD hR n hodd hperf hminP hH)
  · exact Or.inl (lt_of_not_ge hH)

/-! ### Block 5 — Pure-`ℕ` Anti-Spoof Verification on `descartesSpoof` (`198585576189`) -/

private lemma descartesSpoof_val_eq_snpc :
    (spoofValue descartesSpoof).natAbs = 198585576189 := by
  unfold descartesSpoof spoofValue
  norm_num

private lemma primeFactors_prime_pow_eq_snpc {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩

/-- Exact prime-factor and exponent invariants of Descartes' spoof
`N_D = (spoofValue descartesSpoof).natAbs = 198585576189 = 3²·7²·11²·13²·19²·61`. -/
theorem descartesSpoof_factorization_invariants :
    let N := (spoofValue descartesSpoof).natAbs
    N = 198585576189 ∧
    N.primeFactors = {3, 7, 11, 13, 19, 61} ∧
    N.primeFactors.card = 6 ∧
    N.factorization 3 = 2 ∧
    N.factorization 61 = 1 ∧
    N.primeFactors.filter (fun q ↦ 2 < N.factorization q) = ∅ ∧
    N.primeFactors.filter (fun q ↦ Odd (N.factorization q)) = {61} := by
  dsimp only
  have hval : (spoofValue descartesSpoof).natAbs = 198585576189 := descartesSpoof_val_eq_snpc
  rw [hval]
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by
    norm_num
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hpf : (198585576189 : ℕ).primeFactors = {3, 7, 11, 13, 19, 61} := by
    rw [hfact,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      primeFactors_prime_pow_eq_snpc hp3 (by decide),
      primeFactors_prime_pow_eq_snpc hp7 (by decide),
      primeFactors_prime_pow_eq_snpc hp11 (by decide),
      primeFactors_prime_pow_eq_snpc hp13 (by decide),
      primeFactors_prime_pow_eq_snpc hp19 (by decide),
      primeFactors_prime_pow_eq_snpc hp61 (by decide)]
    decide
  have hcard : (198585576189 : ℕ).primeFactors.card = 6 := by rw [hpf]; decide
  have hfac_at : ∀ q : ℕ, (198585576189 : ℕ).factorization q =
      (if q = 3 then 2 else 0) + (if q = 7 then 2 else 0) + (if q = 11 then 2 else 0) +
      (if q = 13 then 2 else 0) + (if q = 19 then 2 else 0) + (if q = 61 then 1 else 0) := by
    intro q
    rw [hfact,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow,
      hp13.factorization_pow, hp19.factorization_pow, hp61.factorization_pow]
    simp only [add_apply, Finsupp.single_apply]
  have hv3 : (198585576189 : ℕ).factorization 3 = 2 := by rw [hfac_at 3]; decide
  have hv61 : (198585576189 : ℕ).factorization 61 = 1 := by rw [hfac_at 61]; decide
  have hH : (198585576189 : ℕ).primeFactors.filter
      (fun q ↦ 2 < (198585576189 : ℕ).factorization q) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq
    rw [hpf] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [hfac_at] <;> decide
  have hOdd : (198585576189 : ℕ).primeFactors.filter
      (fun q ↦ Odd ((198585576189 : ℕ).factorization q)) = {61} := by
    ext q
    rw [hpf]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hodd⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hfac_at 3] at hodd; exact absurd hodd (by decide)
      · rw [hfac_at 7] at hodd; exact absurd hodd (by decide)
      · rw [hfac_at 11] at hodd; exact absurd hodd (by decide)
      · rw [hfac_at 13] at hodd; exact absurd hodd (by decide)
      · rw [hfac_at 19] at hodd; exact absurd hodd (by decide)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by rw [hv61]; decide⟩
  exact ⟨rfl, hpf, hcard, hv3, hv61, hH, hOdd⟩

/-- **Anti-spoof verification #1 (100% `ℕ`)**: Descartes' spoof `198585576189` (`ω = 6, H = ∅`)
strictly violates:
- the `H = ∅ → ω ≤ 5` consequence of `opn_max_exp_lower_of_bigOmega_51_19`,
- the sharp `α = 1` sum and max-exponent inequalities of
  `opn_max_exp_lower_of_bigOmega_51_19_alpha_one` (`13 * 6 = 78 > 77`), and
- the `11/4` sum and max-exponent inequalities of `opn_max_exp_lower_of_bigOmega_11_4`
  (`3 * 6 = 18 > 17`). -/
theorem descartesSpoof_violates_max_exp_51_19_and_11_4 :
    let N := (spoofValue descartesSpoof).natAbs
    let H := N.primeFactors.filter (fun q ↦ 2 < N.factorization q)
    ¬ (H = ∅ → N.primeFactors.card ≤ 5) ∧
    ¬ (13 * N.primeFactors.card + 38 * H.card ≤
        19 * (∑ q ∈ H, N.factorization q) + 77) ∧
    ¬ (13 * N.primeFactors.card + 38 * H.card ≤
        19 * H.card * (H.sup N.factorization) + 77) ∧
    ¬ (3 * N.primeFactors.card + 4 * H.card ≤
        4 * (∑ q ∈ H, N.factorization q) + 17) ∧
    ¬ (3 * N.primeFactors.card + 4 * H.card ≤
        4 * H.card * (H.sup N.factorization) + 17) := by
  dsimp only
  obtain ⟨_, _, hω, _, _, hH, _⟩ := descartesSpoof_factorization_invariants
  rw [hH, Finset.card_empty, Finset.sum_empty, hω]
  refine ⟨fun h ↦ by have := h rfl; omega, by omega, by omega, by omega, by omega⟩

/-- **Anti-spoof verification #2 (100% `ℕ`)**: Descartes' spoof `198585576189` satisfies
`IsOneRestrained` (`#{q : Even v_q ∧ 4 ≤ v_q} = 0 ≤ 1`), yet strictly violates BOTH the
unconditional `1`-restrained linear bound `13 * ω ≤ 19 * v₃ + 19 * α + 20` (`78 > 77`) AND
the sharpened `9 * ω ≤ 12 * v₃ + 5 * α + 22` bound (`54 > 51`). -/
theorem descartesSpoof_violates_one_restrained_linear :
    let N := (spoofValue descartesSpoof).natAbs
    let α := ∑ p ∈ N.primeFactors.filter (fun p ↦ Odd (N.factorization p)), N.factorization p
    IsOneRestrained N ∧
    ¬ (13 * N.primeFactors.card ≤ 19 * N.factorization 3 + 19 * α + 20) ∧
    ¬ (9 * N.primeFactors.card ≤ 12 * N.factorization 3 + 5 * α + 22) := by
  dsimp only
  obtain ⟨_, _, hω, hv3, hv61, hH, hOdd⟩ := descartesSpoof_factorization_invariants
  have h1 : IsOneRestrained (spoofValue descartesSpoof).natAbs := by
    unfold IsOneRestrained
    have hsub :
        (spoofValue descartesSpoof).natAbs.primeFactors.filter
          (fun q ↦ Even ((spoofValue descartesSpoof).natAbs.factorization q) ∧
            4 ≤ (spoofValue descartesSpoof).natAbs.factorization q) ⊆
        (spoofValue descartesSpoof).natAbs.primeFactors.filter
          (fun q ↦ 2 < (spoofValue descartesSpoof).natAbs.factorization q) := by
      intro q hq
      obtain ⟨hqm, _, hq4⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hqm, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [hH, Finset.card_empty] at hle
    omega
  rw [hOdd, Finset.sum_singleton, hv61, hv3, hω]
  exact ⟨h1, by omega, by omega⟩

end Strategy.Proofs
