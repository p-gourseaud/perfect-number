module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Divisors
public import PerfectNumber.Basic
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.AllOddPrimeSelbergAndUnconditionalSuperNorton
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Assumptions.Proofs.Euler
import Strategy.Proofs.CanonicalForm
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.CyclotomicResidueDensity
import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic
import Strategy.Proofs.RestrainedBigOmega
import Strategy.Proofs.SubTwoTotientSylvesterGapAndExponentBarrier
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.UnconditionalSelbergSieveSuperNorton
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Two-Zone Selberg Sieve, Unconditional Stretched-Exponential Super-Norton, & General-`E` Regime II Wall

100% unconditional, pure-Mathlib `v4.37.0` breakthrough (ZERO GRH, ZERO `abc`, ZERO PNT, ZERO `ℂ`,
ZERO `MeasureTheory`, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO new global `instance`):

1. **Block 1 (`selberg_L_rankin_lower_bound_any_weight`)**: generalized Rankin lower bound on the
   Selberg denominator `L(z)` for arbitrary local sieve weights `ω_loc : ℕ → ℕ` satisfying
   `1 ≤ ω_loc ℓ ∧ ω_loc ℓ ≤ r ∧ 2 * ω_loc ℓ ≤ ℓ`, giving `g(ℓ) ≤ 2 r / ℓ` uniformly across BOTH
   Zone 1 (`ℓ < p₁`) and Zone 2 (`ℓ ≥ p₁`).
2. **Block 2 (`opn_odd_prime_two_zone_selberg_card_le`,
   `opn_bounded_m_exp_zero_density_all_scales`)**: 100% unconditional Two-Zone Selberg Sieve lifting
   the sieve level to `z = ⌊X^(1/3)⌋₊` (uncapped by `p₁ - 1`) to achieve the full two-scale bound
   `#{q ∣ n : q ≤ X ∧ r ∣ v_q(n) + 1} ≤ C_r X / (log X * log p₁)` for EVERY odd prime `r ≥ 3` and
   EVERY `X ≥ p₁`, plus uniform zero-density for all bounded-`m`-exponent OPNs at all scales.
3. **Block 3 (`sum_inv_arith_prog_log_le`, `unconditional_smooth_super_norton_stretched_exp`,
   `unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite`)**: integral-free telescoping
   bound for arithmetic progressions in dyadic shell denominators, upgrading unconditional
   Super-Norton from super-polynomial `exp(c₀ (log p₁)²)` to **stretched-exponential**
   `exp(p₁^{c₀}) < P₁(n), ω(n)` and `p₁^{c₀} < log log n`, together with unconditional finiteness
   of ALL quasi-polynomial-spread and quasi-polynomial-`ω` bounded-`m`-exponent OPNs (unbounded `P.α`).
4. **Block 4 (`opn_regime_two_min_exp_euler_prime_unconditional`,
   `finite_regime_two_min_exp_sub_log_sq_unconditional`,
   `descartesSpoof_two_zone_selberg_anti_spoof`)**: general-`E` unconditional Regime II Euler-prime
   wall `c_E p₁^{2E} (log p₁)² ≤ P.p ≤ P₁(n)`, finiteness for all `γ < 2`, and pure-`ℕ` anti-spoof
   certification on Descartes' spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Elementary Real/Exponential Bounds & Squarefree Product Helpers (`_tzs`) -/

private theorem exp_sub_one_le_two_mul_tzs {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ 2 * t := by
  by_cases hhalf : t ≤ 1 / 2
  · have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
    rw [Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
    rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
    have hprod : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
    have hle : Real.exp t * (1 - t) ≤ (1 + 2 * t) * (1 - t) := by linarith
    have hexp : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_right hle (by linarith)
    linarith
  · push Not at hhalf
    set u : ℝ := t / 6
    set w : ℝ := 1 / 6 - u
    have hw0 : 0 ≤ w := by dsimp only [w, u]; linarith
    have hw1 : w ≤ 1 / 12 := by dsimp only [w, u]; linarith
    have h1u_pos : 0 < 1 - u := by dsimp only [u]; linarith
    have h1u : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    rw [Real.exp_neg] at h1u
    have hpow : (1 - u) ^ 6 ≤ (Real.exp u)⁻¹ ^ 6 := pow_le_pow_left₀ h1u_pos.le h1u 6
    have hexp6 : (Real.exp u)⁻¹ ^ 6 = (Real.exp t)⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]
      congr 1; dsimp only [u]; norm_num; ring
    rw [hexp6] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos t).le
    rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
    have h1u_eq : 1 - u = 5 / 6 + w := by dsimp only [w, u]; ring
    have h2t_eq : 1 + 2 * t = 3 - 12 * w := by dsimp only [w, u]; ring
    have hpow_ge : (5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w ≤ (5 / 6 + w) ^ 6 := by
      have hdiff : (5 / 6 + w) ^ 6 - ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) =
          15 * (5 / 6 : ℝ) ^ 4 * w ^ 2 + 20 * (5 / 6 : ℝ) ^ 3 * w ^ 3 +
          15 * (5 / 6 : ℝ) ^ 2 * w ^ 4 + 6 * (5 / 6 : ℝ) * w ^ 5 + w ^ 6 := by ring
      have hnn : 0 ≤ 15 * (5 / 6 : ℝ) ^ 4 * w ^ 2 + 20 * (5 / 6 : ℝ) ^ 3 * w ^ 3 +
          15 * (5 / 6 : ℝ) ^ 2 * w ^ 4 + 6 * (5 / 6 : ℝ) * w ^ 5 + w ^ 6 := by positivity
      linarith
    have hprod_ge : 1 ≤ ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) * (3 - 12 * w) := by
      have hrew : ((5 / 6 : ℝ) ^ 6 + 6 * (5 / 6 : ℝ) ^ 5 * w) * (3 - 12 * w) =
          3 * (5 / 6 : ℝ) ^ 6 + (5 / 6 : ℝ) ^ 5 * w * (8 - 72 * w) := by ring
      rw [hrew]
      have h8w : 0 ≤ (5 / 6 : ℝ) ^ 5 * w * (8 - 72 * w) := by nlinarith
      norm_num at h8w ⊢; linarith
    have hprod : 1 ≤ (1 - u) ^ 6 * (1 + 2 * t) := by
      rw [h1u_eq, h2t_eq]
      exact le_trans hprod_ge (mul_le_mul_of_nonneg_right hpow_ge (by linarith))
    have hle : Real.exp t * (1 - u) ^ 6 ≤ (1 + 2 * t) * (1 - u) ^ 6 := by linarith
    have hexp : Real.exp t ≤ 1 + 2 * t := le_of_mul_le_mul_right hle (pow_pos h1u_pos 6)
    linarith

private theorem one_lt_log_three_tzs : (1 : ℝ) < Real.log 3 := by
  have h1 : Real.exp 1 < 3 := by
    have h6 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    rw [Real.exp_neg] at h6
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 6) h6 6
    have heq : (Real.exp (1 / 6 : ℝ))⁻¹ ^ 6 = (Real.exp 1)⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]; norm_num
    rw [heq] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos 1).le
    rw [mul_inv_cancel₀ (Real.exp_pos 1).ne'] at hmul
    norm_num at hmul; linarith
  have hlog := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at hlog

private theorem half_lt_log_two_tzs : (1 / 2 : ℝ) < Real.log 2 := by
  have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
    have h4 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    rw [Real.exp_neg] at h4
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) h4 2
    have heq : (Real.exp (1 / 4 : ℝ))⁻¹ ^ 2 = (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [inv_pow, ← Real.exp_natCast_mul]; norm_num
    rw [heq] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.exp_pos (1 / 2)).le
    rw [mul_inv_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
    norm_num at hmul; linarith
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) h1
  rwa [Real.log_exp] at hlog

private theorem log_two_lt_one_tzs : Real.log 2 < 1 := by
  have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hlog := Real.log_lt_log (by norm_num) h1
  rwa [Real.log_exp] at hlog

private theorem prime_prod_pos_tzs {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    0 < ∏ ℓ ∈ S, ℓ :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).pos

private theorem coprime_prime_prod_of_notMem_tzs {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hnot : p ∉ S) :
    Nat.Coprime p (∏ ℓ ∈ S, ℓ) :=
  Nat.Coprime.prod_right fun ℓ hℓ ↦
    (Nat.coprime_primes hp (hS ℓ hℓ)).mpr fun heq ↦ hnot (heq ▸ hℓ)

private theorem primeFactors_prod_primes_tzs {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.primeFactors_one]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp,
      Nat.primeFactors_mul hp_pr.ne_zero (prime_prod_pos_tzs hS_pr).ne',
      hp_pr.primeFactors, ih hS_pr, Finset.singleton_union]

private theorem squarefree_prod_primes_tzs {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    Squarefree (∏ ℓ ∈ S, ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact squarefree_one
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (coprime_prime_prod_of_notMem_tzs hp_pr hS_pr hp)).mpr
      ⟨hp_pr.squarefree, ih hS_pr⟩

private theorem prod_primeFactors_eq_self_of_dvd_prod_primes_tzs {P_set : Finset ℕ}
    (hP : ∀ ℓ ∈ P_set, ℓ.Prime) {d : ℕ} (hd : d ∣ ∏ ℓ ∈ P_set, ℓ) :
    0 < d ∧ Squarefree d ∧ d.primeFactors ⊆ P_set ∧ ∏ ℓ ∈ d.primeFactors, ℓ = d := by
  have hP_pos := prime_prod_pos_tzs hP
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hP_pos
  have hd_sf : Squarefree d := (squarefree_prod_primes_tzs hP).squarefree_of_dvd hd
  have hsub : d.primeFactors ⊆ P_set := by
    rw [← primeFactors_prod_primes_tzs hP]
    exact Nat.primeFactors_mono hd hP_pos.ne'
  have hprod : ∏ ℓ ∈ d.primeFactors, ℓ = d := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
    have h1 : 1 ≤ d.factorization ℓ :=
      (hℓ_pr.dvd_iff_one_le_factorization hd_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ)
    have hle1 : d.factorization ℓ ≤ 1 := by
      by_contra hgt
      have hsq : ℓ * ℓ ∣ d := by
        rw [← sq]
        exact (hℓ_pr.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)
      exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq))
    have heq : d.factorization ℓ = 1 := by omega
    rw [heq, pow_one]
  exact ⟨hd_pos, hd_sf, hsub, hprod⟩

private theorem primeFactors_prod_mul_of_coprime_tzs (φ : ℕ → ℝ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ∏ ℓ ∈ (a * b).primeFactors, φ ℓ =
      (∏ ℓ ∈ a.primeFactors, φ ℓ) * (∏ ℓ ∈ b.primeFactors, φ ℓ) := by
  have hdisj : Disjoint a.primeFactors b.primeFactors :=
    Finset.disjoint_left.mpr fun _ hpa hpb ↦
      (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
          (Nat.dvd_of_mem_primeFactors hpb))
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hdisj]

private theorem sum_divisors_prod_primes_tzs {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (h : ℕ → ℝ) (h1 : h 1 = 1)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → h (a * b) = h a * h b) :
    ∑ d ∈ (∏ ℓ ∈ S, ℓ).divisors, h d = ∏ ℓ ∈ S, (1 + h ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton, h1]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set M : ℕ := ∏ ℓ ∈ S, ℓ
    have hM_pos : 0 < M := prime_prod_pos_tzs hS_pr
    have hcop : Nat.Coprime p M := coprime_prime_prod_of_notMem_tzs hp_pr hS_pr hp
    have hdiv_eq : (p * M).divisors = M.divisors ∪ M.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          exact Or.inr ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hp_pr.pos).mp hdvd, hM_pos.ne'⟩, rfl⟩
        · exact Or.inl
            ⟨(hp_pr.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd, hM_pos.ne'⟩
      · rintro (⟨hdM, _⟩ | ⟨k, ⟨hkM, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdM p, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
        · exact ⟨mul_dvd_mul_left p hkM, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
    have hdisj : Disjoint M.divisors (M.divisors.image (p * ·)) := by
      refine Finset.disjoint_left.mpr fun d hdM hdImg ↦ ?_
      rcases Finset.mem_image.mp hdImg with ⟨k, _, rfl⟩
      exact hp_pr.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p)
          (dvd_trans (dvd_mul_right p k) (Nat.mem_divisors.mp hdM).1))
    rw [Finset.prod_insert hp, Finset.prod_insert hp, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ heq ↦ Nat.eq_of_mul_eq_mul_left hp_pr.pos heq)]
    have hsum_mul : ∑ d ∈ M.divisors, h (p * d) = h p * ∑ d ∈ M.divisors, h d := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd : d ∣ M := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd_dvd hM_pos).ne'
      exact hmul p d hp_pr.ne_zero hd0 (hcop.coprime_dvd_right hd_dvd)
    rw [hsum_mul, ih hS_pr]
    ring

/-! ### Block 1 — Generalized Rankin Lower Bound for Any Local Sieve Weight -/

/-- **[Block 1 — Generalized Rankin Lower Bound for Any Local Weight `ω_loc`]**:
For EVERY odd prime `r ≥ 3`, `1 ≤ z`, `B := 8 * r + 2`, `y := ⌊z^(1/B)⌋₊`, any finite prime set
`P_set` of primes `≥ r + 1` containing all primes in `[r + 1, y]`, and ANY weight `ω_loc : ℕ → ℕ`
satisfying `1 ≤ ω_loc ℓ`, `ω_loc ℓ ≤ r`, and `2 * ω_loc ℓ ≤ ℓ` on `P_set` (which gives
`g(ℓ) = ω_loc(ℓ) / (ℓ - ω_loc(ℓ)) ≤ 2 * r / ℓ` uniformly across BOTH Zone 1 `ℓ < p₁` and Zone 2
`ℓ ≥ p₁`),
`(1 / 2) * exp(∑_{r+1 ≤ ℓ ≤ y} ω_loc(ℓ) / ℓ) ≤ ∑_{d ∣ ∏ P_set, d ≤ z} ∏_{ℓ ∣ d} ω_loc(ℓ) / (ℓ - ω_loc(ℓ))`. -/
theorem selberg_L_rankin_lower_bound_any_weight {r z : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) (hz : 1 ≤ z)
    (ω_loc : ℕ → ℕ) {P_set : Finset ℕ} (hP : ∀ ℓ ∈ P_set, ℓ.Prime ∧ r + 1 ≤ ℓ)
    (hω : ∀ ℓ ∈ P_set, 1 ≤ ω_loc ℓ ∧ ω_loc ℓ ≤ r ∧ 2 * ω_loc ℓ ≤ ℓ)
    (hsub : (Finset.Icc (r + 1) ⌊(z : ℝ) ^ ((1 : ℝ) / ((8 * r + 2 : ℕ) : ℝ))⌋₊).filter Nat.Prime ⊆
      P_set) :
    let y := ⌊(z : ℝ) ^ ((1 : ℝ) / ((8 * r + 2 : ℕ) : ℝ))⌋₊
    let D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    (1 / 2 : ℝ) * Real.exp
      (∑ ℓ ∈ (Finset.Icc (r + 1) y).filter Nat.Prime, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤
      ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
  dsimp only
  set B : ℕ := 8 * r + 2
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / (B : ℝ))⌋₊
  set Q : Finset ℕ := (Finset.Icc (r + 1) y).filter Nat.Prime
  set M : ℕ := ∏ ℓ ∈ Q, ℓ
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  set g : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have _ := hr
  have hP_pr : ∀ ℓ ∈ P_set, ℓ.Prime := fun ℓ hℓ ↦ (hP ℓ hℓ).1
  have hQ_pr : ∀ ℓ ∈ Q, ℓ.Prime := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  have hP_pos : 0 < P := prime_prod_pos_tzs hP_pr
  have hM_pos : 0 < M := prime_prod_pos_tzs hQ_pr
  have hω_lt : ∀ ℓ ∈ P_set, 0 < ω_loc ℓ ∧ ω_loc ℓ < ℓ := fun ℓ hℓ ↦ by
    obtain ⟨h1, _, h2⟩ := hω ℓ hℓ; omega
  have hg_pos : ∀ d, d ∣ P → 0 < g d := fun d hd ↦ by
    obtain ⟨_, _, hsubd, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_tzs hP_pr hd
    refine Finset.prod_pos fun ℓ hℓ ↦ div_pos (Nat.cast_pos.mpr (hω_lt ℓ (hsubd hℓ)).1) ?_
    have hlt : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω_lt ℓ (hsubd hℓ)).2
    linarith
  have hM_dvd_P : M ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  have hDM_sub : M.divisors.filter (· ≤ z) ⊆ D := fun d hd ↦ by
    rcases Finset.mem_filter.mp hd with ⟨hdM, hdz⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hdM).1 hM_dvd_P, hP_pos.ne'⟩, hdz⟩
  suffices hM_lb : (1 / 2 : ℝ) * Real.exp (∑ ℓ ∈ Q, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤
      ∑ d ∈ M.divisors.filter (· ≤ z), g d by
    exact le_trans hM_lb (Finset.sum_le_sum_of_subset_of_nonneg hDM_sub fun d hd _ ↦
      (hg_pos d (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).le)
  by_cases hyr : y < r + 1
  · have hQ_emp : Q = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro ℓ hℓ; have := (Finset.mem_Icc.mp hℓ).1; have := (Finset.mem_Icc.mp hℓ).2; omega
    rw [hQ_emp, Finset.sum_empty, Real.exp_zero, mul_one]
    have h1M : 1 ∈ M.divisors.filter (· ≤ z) :=
      Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hM_pos.ne', hz⟩
    have hg1 : g 1 = 1 := by simp only [g, Nat.primeFactors_one, Finset.prod_empty]
    have hge1 : 1 ≤ ∑ d ∈ M.divisors.filter (· ≤ z), g d := by
      rw [← hg1]
      exact Finset.single_le_sum (fun d hd ↦
        (hg_pos d (dvd_trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hM_dvd_P)).le) h1M
    linarith
  · push Not at hyr
    have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
    have hlogy_gt1 : 1 < Real.log (y : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_tzs
        (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ y by omega)))
    have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
    have hy_le_z : (y : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) :=
      Nat.floor_le (Real.rpow_nonneg hz_posR.le _)
    have hBlogy : (B : ℝ) * Real.log (y : ℝ) ≤ Real.log (z : ℝ) := by
      have h := Real.log_le_log hy_posR hy_le_z
      rw [Real.log_rpow hz_posR] at h
      have hmul := mul_le_mul_of_nonneg_left h hB_posR.le
      rw [show (B : ℝ) * (((1 : ℝ) / (B : ℝ)) * Real.log (z : ℝ)) = Real.log (z : ℝ) by
        field_simp [hB_posR.ne']] at hmul
      exact hmul
    set α : ℝ := 1 / Real.log (y : ℝ)
    have hα_pos : 0 < α := one_div_pos.mpr hlogy_pos
    set P_all : ℝ := ∑ d ∈ M.divisors, g d
    have hPall_eq : P_all = ∏ ℓ ∈ Q, (1 + g ℓ) :=
      sum_divisors_prod_primes_tzs hQ_pr g
        (by simp only [g, Nat.primeFactors_one, Finset.prod_empty])
        (fun a b ha hb hcop ↦ primeFactors_prod_mul_of_coprime_tzs _ ha hb hcop)
    have hg_prime : ∀ ℓ ∈ Q, g ℓ = (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := fun ℓ hℓ ↦ by
      simp only [g, (hQ_pr ℓ hℓ).primeFactors, Finset.prod_singleton]
    have hPall_ge : Real.exp (∑ ℓ ∈ Q, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤ P_all := by
      rw [hPall_eq, Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun ℓ _ ↦ (Real.exp_pos _).le) fun ℓ hℓ ↦ ?_
      rw [hg_prime ℓ hℓ]
      have hℓP := hsub hℓ
      have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (hQ_pr ℓ hℓ).pos
      have hdiff_pos : (0 : ℝ) < (ℓ : ℝ) - (ω_loc ℓ : ℝ) := by
        have : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω_lt ℓ hℓP).2
        linarith
      set t : ℝ := (ω_loc ℓ : ℝ) / (ℓ : ℝ)
      have h1t_pos : 0 < 1 - t := by
        dsimp only [t]; rw [sub_pos, div_lt_one hℓ_pos]; exact_mod_cast (hω_lt ℓ hℓP).2
      have h1 : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      rw [Real.exp_neg] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
      rw [mul_inv_cancel₀ (Real.exp_pos t).ne'] at hmul
      have hrhs : 1 + (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) = 1 / (1 - t) := by
        dsimp only [t]; field_simp [hℓ_pos.ne', hdiff_pos.ne']; ring
      rw [hrhs, le_div_iff₀ h1t_pos]
      exact hmul
    have hPall_pos : 0 < P_all := lt_of_lt_of_le (Real.exp_pos _) hPall_ge
    have hsplit : ∑ d ∈ M.divisors.filter (· ≤ z), g d +
        ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d = P_all :=
      Finset.sum_filter_add_sum_filter_not M.divisors (· ≤ z) g
    have htail_le : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤ (1 / 2 : ℝ) * P_all := by
      have hstep1 : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤
          (z : ℝ) ^ (-α) * ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α := by
        rw [Finset.mul_sum]
        have hle_sub : ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d ≤
            ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), (z : ℝ) ^ (-α) * (g d * (d : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rcases Finset.mem_filter.mp hd with ⟨hdM, hdgt⟩
          have hd_gt : (z : ℝ) < (d : ℝ) := by exact_mod_cast (show z < d by omega)
          have hpow : (z : ℝ) ^ α ≤ (d : ℝ) ^ α := Real.rpow_le_rpow hz_posR.le hd_gt.le hα_pos.le
          have h1 : 1 ≤ (z : ℝ) ^ (-α) * (d : ℝ) ^ α := by
            rw [Real.rpow_neg hz_posR.le]
            have hmul := mul_le_mul_of_nonneg_left hpow
              (inv_nonneg.mpr (Real.rpow_pos_of_pos hz_posR α).le)
            rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hz_posR α).ne'] at hmul
          have hgd_nn : 0 ≤ g d := (hg_pos d (dvd_trans (Nat.mem_divisors.mp hdM).1 hM_dvd_P)).le
          calc g d = g d * 1 := (mul_one _).symm
            _ ≤ g d * ((z : ℝ) ^ (-α) * (d : ℝ) ^ α) := mul_le_mul_of_nonneg_left h1 hgd_nn
            _ = (z : ℝ) ^ (-α) * (g d * (d : ℝ) ^ α) := by ring
        refine le_trans hle_sub (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun d hd _ ↦ ?_)
        exact mul_nonneg (Real.rpow_nonneg hz_posR.le _)
          (mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
            (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      have hprod_α : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α = ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) :=
        sum_divisors_prod_primes_tzs hQ_pr (fun d ↦ g d * (d : ℝ) ^ α)
          (by simp only [g, Nat.primeFactors_one, Finset.prod_empty, Nat.cast_one, Real.one_rpow,
            mul_one])
          (fun a b ha hb hcop ↦ by
            dsimp only [g]
            rw [primeFactors_prod_mul_of_coprime_tzs _ ha hb hcop, Nat.cast_mul,
              Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
            ring)
      have hratio : (∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α)) / P_all ≤ Real.exp (8 * (r : ℝ)) := by
        rw [hPall_eq, ← Finset.prod_div_distrib]
        have hfac : ∀ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ))) := fun ℓ hℓ ↦ by
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          rcases Finset.mem_Icc.mp hℓI with ⟨_, hℓy⟩
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pr.pos
          have hgℓ_pos : 0 < g ℓ :=
            hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          have hgℓ_le : g ℓ ≤ 2 * (r : ℝ) / (ℓ : ℝ) := by
            rw [hg_prime ℓ hℓ]
            obtain ⟨hω1, hωr, h2ω⟩ := hω ℓ (hsub hℓ)
            have hω1R : (1 : ℝ) ≤ (ω_loc ℓ : ℝ) := by exact_mod_cast hω1
            have hωrR : (ω_loc ℓ : ℝ) ≤ (r : ℝ) := by exact_mod_cast hωr
            have h2ωR : 2 * (ω_loc ℓ : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h2ω
            rw [div_le_div_iff₀ (by linarith) hℓ_pos]
            nlinarith
          have ht0 : 0 ≤ α * Real.log (ℓ : ℝ) :=
            mul_nonneg hα_pos.le (Real.log_nonneg (by exact_mod_cast hℓ_pr.one_le))
          have ht1 : α * Real.log (ℓ : ℝ) ≤ 1 := by
            dsimp only [α]; rw [one_div_mul_eq_div, div_le_one hlogy_pos]
            exact Real.log_le_log hℓ_pos (by exact_mod_cast hℓy)
          have hpow_sub : (ℓ : ℝ) ^ α - 1 ≤ 2 * (α * Real.log (ℓ : ℝ)) := by
            rw [Real.rpow_def_of_pos hℓ_pos, mul_comm]
            exact exp_sub_one_le_two_mul_tzs ht0 ht1
          have hpow_ge1 : 1 ≤ (ℓ : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast hℓ_pr.one_le) hα_pos.le
          have hstepA : (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤ 1 + g ℓ * ((ℓ : ℝ) ^ α - 1) := by
            rw [div_le_iff₀ (by linarith)]
            have hdiff_nn : 0 ≤ g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            have hid : (1 + g ℓ * ((ℓ : ℝ) ^ α - 1)) * (1 + g ℓ) - (1 + g ℓ * (ℓ : ℝ) ^ α) =
                g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) := by ring
            linarith
          have hstepB : g ℓ * ((ℓ : ℝ) ^ α - 1) ≤
              (4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
            calc g ℓ * ((ℓ : ℝ) ^ α - 1)
                ≤ (2 * (r : ℝ) / (ℓ : ℝ)) * (2 * (α * Real.log (ℓ : ℝ))) :=
                  mul_le_mul hgℓ_le hpow_sub (by linarith) (by positivity)
              _ = (4 * (r : ℝ) * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by ring
          exact le_trans hstepA (le_trans (by linarith) (Real.add_one_le_exp _))
        have hprod_le : ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun ℓ hℓ ↦ ?_) hfac
          have hgℓ_pos : 0 < g ℓ :=
            hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          exact div_nonneg (add_nonneg zero_le_one
              (mul_nonneg hgℓ_pos.le (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)))
            (by linarith)
        have hQ_le_M1 : ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ M₁ y := by
          unfold M₁
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_) fun p hp _ ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
              (Nat.cast_nonneg p)
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hℓI).1; omega, (Finset.mem_Icc.mp hℓI).2⟩, hℓ_pr⟩
        have hM1_ub : M₁ y ≤ Real.log (y : ℝ) + 1 := (mertens_first_bounds (show 2 ≤ y by omega)).2
        have hexp_arg : (4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ 8 * (r : ℝ) := by
          calc (4 * (r : ℝ) * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)
              ≤ (4 * (r : ℝ) * α) * (Real.log (y : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left (le_trans hQ_le_M1 hM1_ub) (by positivity)
            _ = 4 * (r : ℝ) + 4 * (r : ℝ) / Real.log (y : ℝ) := by
                dsimp only [α]; field_simp [hlogy_pos.ne']
            _ ≤ 8 * (r : ℝ) := by
                have hdiv : 4 * (r : ℝ) / Real.log (y : ℝ) ≤ 4 * (r : ℝ) := by
                  rw [div_le_iff₀ hlogy_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
                linarith
        exact le_trans hprod_le (Real.exp_le_exp.mpr hexp_arg)
      have hz_rpow_le : (z : ℝ) ^ (-α) ≤ Real.exp (-(B : ℝ)) := by
        rw [Real.rpow_def_of_pos hz_posR]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [α]
        rw [show Real.log (z : ℝ) * -(1 / Real.log (y : ℝ)) =
          -(Real.log (z : ℝ) / Real.log (y : ℝ)) by ring]
        have : (B : ℝ) ≤ Real.log (z : ℝ) / Real.log (y : ℝ) := (le_div_iff₀ hlogy_pos).mpr hBlogy
        linarith
      have hexp_m2 : Real.exp (-(B : ℝ)) * Real.exp (8 * (r : ℝ)) ≤ 1 / 2 := by
        have hBcast : (B : ℝ) = 8 * (r : ℝ) + 2 := by dsimp only [B]; push_cast; ring
        rw [← Real.exp_add, hBcast, show -(8 * (r : ℝ) + 2) + 8 * (r : ℝ) = -2 by ring, Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hinv : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
        linarith
      have hprod_le : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α ≤ Real.exp (8 * (r : ℝ)) * P_all := by
        rw [hprod_α]; exact (div_le_iff₀ hPall_pos).mp hratio
      calc ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d
          ≤ (z : ℝ) ^ (-α) * ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α := hstep1
        _ ≤ Real.exp (-(B : ℝ)) * (Real.exp (8 * (r : ℝ)) * P_all) :=
            mul_le_mul hz_rpow_le hprod_le (Finset.sum_nonneg fun d hd ↦
              mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
                (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.exp_pos _).le
        _ = (Real.exp (-(B : ℝ)) * Real.exp (8 * (r : ℝ))) * P_all := by ring
        _ ≤ (1 / 2 : ℝ) * P_all := mul_le_mul_of_nonneg_right hexp_m2 hPall_pos.le
    linarith

/-! ### Block 2 — 100% Unconditional Two-Zone Selberg Sieve & All-Scales Zero-Density -/

private abbrev P_forbid_twoZone_tzs (r p₁ ℓ x : ℕ) : Prop :=
  x = 0 ∨ (ℓ < p₁ ∧ ℓ % r = 1 ∧ (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0)

private theorem card_P_forbid_twoZone_tzs {r p₁ ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hℓr : r + 1 ≤ ℓ) :
    ((Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ)).card =
      if ℓ < p₁ ∧ ℓ % r = 1 then r else 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hcond : ℓ < p₁ ∧ ℓ % r = 1
  · rw [ite_eq_left hcond]
    obtain ⟨hℓp, hmod⟩ := hcond
    set S₀ : Finset ℕ := {0}
    set S₁ : Finset ℕ :=
      (Finset.range ℓ).filter (fun x ↦ x ≠ 0 ∧ (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0)
    have hunion : (Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ) = S₀ ∪ S₁ := by
      ext x
      simp only [S₀, S₁, P_forbid_twoZone_tzs, Finset.mem_filter, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_range, hℓp, hmod, true_and]
      constructor
      · rintro ⟨hxlt, rfl | hdiv⟩
        · exact Or.inl rfl
        · by_cases hx0 : x = 0
          · exact Or.inl hx0
          · exact Or.inr ⟨hxlt, hx0, hdiv⟩
      · rintro (rfl | ⟨hxlt, _, hdiv⟩)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨hxlt, Or.inr hdiv⟩
    have hdisj : Disjoint S₀ S₁ :=
      Finset.disjoint_left.mpr fun x hx0 hx1 ↦
        (Finset.mem_filter.mp hx1).2.1 (Finset.mem_singleton.mp hx0)
    have hS₁_card : S₁.card = r - 1 := by
      have hroots := card_roots_phi_prime_zmod hr hℓ
        (by rw [Nat.ModEq, Nat.mod_eq_of_lt hr.one_lt]; exact hmod)
      rw [← hroots]
      refine Finset.card_bij
        (fun x (hx : x ∈ S₁) ↦ Units.mk0 (x : ZMod ℓ) (by
          intro h0
          rcases Finset.mem_filter.mp hx with ⟨hxlt, hx0, _⟩
          have hdvd : ℓ ∣ x := (ZMod.natCast_eq_zero_iff x ℓ).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          have := Finset.mem_range.mp hxlt
          omega)) ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_filter.mp hx with ⟨_, _, hdiv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0]
        have hcast : (∑ i ∈ Finset.range r, (x : ZMod ℓ) ^ i) =
            ((∑ i ∈ Finset.range r, x ^ i : ℕ) : ZMod ℓ) := by push_cast; rfl
        rw [hcast, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hdiv
      · intro x₁ hx₁ x₂ hx₂ heq
        have hval : (x₁ : ZMod ℓ) = (x₂ : ZMod ℓ) := by
          simpa only [Units.val_mk0] using congrArg Units.val heq
        have hmeq : x₁ ≡ x₂ [MOD ℓ] := (ZMod.natCast_eq_natCast_iff x₁ x₂ ℓ).mp hval
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmeq
        exact hmeq
      · intro a ha
        have hsum0 : ∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i = 0 := (Finset.mem_filter.mp ha).2
        set x : ℕ := (a : ZMod ℓ).val
        have hxlt : x < ℓ := ZMod.val_lt (a : ZMod ℓ)
        have hxcast : (x : ZMod ℓ) = (a : ZMod ℓ) := ZMod.natCast_zmod_val (a : ZMod ℓ)
        have hx0 : x ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hxcast; exact a.ne_zero hxcast.symm
        have hdiv : (∑ i ∈ Finset.range r, x ^ i) % ℓ = 0 := by
          have hz0 : ((∑ i ∈ Finset.range r, x ^ i : ℕ) : ZMod ℓ) = 0 := by
            push_cast
            simpa only [hxcast] using hsum0
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ ℓ).mp hz0)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxlt, hx0, hdiv⟩, ?_⟩
        apply Units.ext
        simpa only [Units.val_mk0] using hxcast
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS₁_card]
    have := hr.one_le; omega
  · rw [ite_eq_right hcond]
    have heq : (Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ) = {0} := by
      ext x
      simp only [P_forbid_twoZone_tzs, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h2 ↦ absurd ⟨h2.1, h2.2.1⟩ hcond),
        fun hx ↦ ⟨by omega, Or.inl hx⟩⟩
    rw [heq, Finset.card_singleton]

private theorem geom_sum_dvd_sigma_tzs {q r e : ℕ} (hq : q.Prime) (hr : r ∣ e + 1) :
    (∑ i ∈ Finset.range r, q ^ i) ∣ σ 1 (q ^ e) := by
  rcases hr with ⟨m, hm⟩
  rw [sigma_one_prime_pow hq, hm]
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range r, q ^ i) * (∑ t ∈ Finset.range k, q ^ (r * t)) =
      ∑ i ∈ Finset.range (r * k), q ^ i := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ (fun t ↦ q ^ (r * t)) k, mul_add, ih, Nat.mul_succ,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  exact ⟨∑ t ∈ Finset.range m, q ^ (r * t), (hgeom m).symm⟩

private theorem odd_prime_dvd_exp_succ_avoids_twoZone_tzs {n q r ℓ : ℕ}
    (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors) (hr3 : 3 ≤ r)
    (hr : r ∣ n.factorization q + 1) (hℓ : ℓ.Prime) (hℓr : r + 1 ≤ ℓ) (hℓ_lt_q : ℓ < q) :
    ¬ P_forbid_twoZone_tzs r n.minFac ℓ (q % ℓ) := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  rintro (h0 | ⟨hℓ_lt_mf, _, hmod⟩)
  · have hdvd : ℓ ∣ q := Nat.dvd_of_mod_eq_zero h0
    have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq_pr).mp hdvd
    omega
  · have hℓ_dvd_phi : ℓ ∣ ∑ i ∈ Finset.range r, q ^ i := by
      have : NeZero ℓ := ⟨hℓ.ne_zero⟩
      rw [← ZMod.natCast_eq_zero_iff]
      have hz0 : ((∑ i ∈ Finset.range r, (q % ℓ) ^ i : ℕ) : ZMod ℓ) = 0 :=
        (ZMod.natCast_eq_zero_iff _ ℓ).mpr (Nat.dvd_of_mod_eq_zero hmod)
      have hcast : ((∑ i ∈ Finset.range r, q ^ i : ℕ) : ZMod ℓ) =
          ((∑ i ∈ Finset.range r, (q % ℓ) ^ i : ℕ) : ZMod ℓ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ZMod.natCast_mod]
      rw [hcast, hz0]
    have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσn, sigma_one_eq_prod_primeFactors hperf.2.ne']
      exact Finset.dvd_prod_of_mem _ hq
    have hℓ_dvd_2n : ℓ ∣ 2 * n :=
      dvd_trans hℓ_dvd_phi (dvd_trans (geom_sum_dvd_sigma_tzs hq_pr hr) hσ_dvd)
    have hℓ_dvd_n : ℓ ∣ n := (hℓ.dvd_mul.mp hℓ_dvd_2n).resolve_left fun h2 ↦ by
      have := Nat.le_of_dvd (by decide) h2; omega
    have hmf_le_ℓ : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le hℓ_dvd_n
    omega

/-- **[Block 2 — T1 (100% Unconditional Two-Zone Selberg Sieve Upper Bound, ZERO GRH!)]**:
For EVERY odd prime `r ≥ 3`, there exist unconditional constants `P₀ : ℕ` and `C_r > 0` such that
for every odd perfect number `n` with `P₀ ≤ n.minFac` and EVERY `X ≥ n.minFac`,
`#{q ∈ n.primeFactors : q ≤ X ∧ r ∣ v_q(n) + 1} ≤ C_r * X / (log X * log n.minFac)`. -/
theorem opn_odd_prime_two_zone_selberg_card_le
    {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ∃ P₀ : ℕ, ∃ C_r : ℝ, 0 < C_r ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ∀ X : ℕ, n.minFac ≤ X →
          ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)).card : ℝ) ≤
            C_r * (X : ℝ) / (Real.log (X : ℝ) * Real.log (n.minFac : ℝ)) := by
  have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
  obtain ⟨C_mert, hCm_pos, hMert⟩ := mertens_mod_odd_prime_one_bounds hr hr3
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / (10 * (r : ℝ))) (by positivity)
  set B : ℕ := 8 * r + 2
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (by dsimp only [B]; omega)
  have hlogr1_pos : 0 < Real.log ((r + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < r + 1 by omega))
  set E_r : ℝ := 15 / 2 + ((r : ℝ) - 1) * C_mert
  set c_L : ℝ := (1 / 2 : ℝ) * Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) /
    (8 * (B : ℝ) * Real.log ((r + 1 : ℕ) : ℝ)) ^ 2
  have hcL_pos : 0 < c_L := by positivity
  -- Prober Guard #1: `log p₁ ≥ max 600 (64*r + 16)` and `≥ 8 * B * log(r + 2)`
  set L_P0 : ℝ := max (max 600 (64 * (r : ℝ) + 16)) (8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ))
  set P₀ : ℕ := Nat.ceil (Real.exp L_P0)
  set C_r : ℝ := 9 + 1 / c_L + Cτ ^ (2 * r) * (225 / 4)
  have hCr_pos : 0 < C_r := by positivity
  refine ⟨P₀, C_r, hCr_pos, fun n _ hperf hP₀ X hX ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hexp_le : Real.exp L_P0 ≤ (p₁ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hP₀)
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hexp_le
  have hlogp₁_ge_max : L_P0 ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp] at h
  have hlogp₁_ge600 : (600 : ℝ) ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogp₁_ge_max
  have hlogp₁_geB : 8 * (B : ℝ) * Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_max_right _ _) hlogp₁_ge_max
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  have hp₁_ge_601 : 601 ≤ p₁ := by
    have h600 : Real.exp 600 ≤ (p₁ : ℝ) :=
      le_trans (Real.exp_le_exp.mpr (le_trans (le_max_left _ _) (le_max_left _ _))) hexp_le
    have h601 : (601 : ℝ) ≤ (p₁ : ℝ) := by linarith [Real.add_one_le_exp (600 : ℝ)]
    exact_mod_cast h601
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp₁_le_logX : Real.log (p₁ : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hp₁_pos (by exact_mod_cast hX)
  have hlogX_ge600 : (600 : ℝ) ≤ Real.log (X : ℝ) := le_trans hlogp₁_ge600 hlogp₁_le_logX
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  set z : ℕ := ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hz_le_X13 : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    Nat.floor_le (Real.rpow_nonneg hX_posR.le _)
  have hz_ge_rpow4 : (X : ℝ) ^ ((1 : ℝ) / 4) ≤ (z : ℝ) := by
    have hX13_ge : (201 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_def_of_pos hX_posR]
      have h1 : (200 : ℝ) ≤ Real.log (X : ℝ) * (1 / 3) := by linarith
      linarith [Real.add_one_le_exp (Real.log (X : ℝ) * (1 / 3))]
    have hz_ge_half : (1 / 2 : ℝ) * (X : ℝ) ^ ((1 : ℝ) / 3) ≤ (z : ℝ) := by
      have hfl : (X : ℝ) ^ ((1 : ℝ) / 3) - 1 < (z : ℝ) := Nat.sub_one_lt_floor _
      linarith
    have h2_le_X12 : (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [Real.rpow_def_of_pos hX_posR]
      have h1 : (50 : ℝ) ≤ Real.log (X : ℝ) * (1 / 12) := by linarith
      linarith [Real.add_one_le_exp (Real.log (X : ℝ) * (1 / 12))]
    have hsplit : (X : ℝ) ^ ((1 : ℝ) / 3) =
        (X : ℝ) ^ ((1 : ℝ) / 12) * (X : ℝ) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_add hX_posR]; norm_num
    rw [hsplit] at hz_ge_half
    have hmul := mul_le_mul_of_nonneg_right h2_le_X12 (Real.rpow_nonneg hX_posR.le ((1 : ℝ) / 4))
    linarith
  have hz_ge1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    exact_mod_cast le_trans h1 hz_ge_rpow4
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / (B : ℝ))⌋₊
  set t_X : ℝ := (X : ℝ) ^ ((1 : ℝ) / (8 * (B : ℝ)))
  set t_p : ℝ := (p₁ : ℝ) ^ ((1 : ℝ) / (8 * (B : ℝ)))
  have htp_ge_r2 : ((r + 2 : ℕ) : ℝ) ≤ t_p := by
    dsimp only [t_p]; rw [Real.rpow_def_of_pos hp₁_pos]
    have hlog_le : Real.log ((r + 2 : ℕ) : ℝ) ≤ Real.log (p₁ : ℝ) * ((1 : ℝ) / (8 * (B : ℝ))) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (by exact_mod_cast (show 0 < r + 2 by omega))] at hexp
  have htp_le_tX : t_p ≤ t_X :=
    Real.rpow_le_rpow hp₁_pos.le (by exact_mod_cast hX) (by positivity)
  have htX_ge5 : (5 : ℝ) ≤ t_X :=
    le_trans (le_trans (by exact_mod_cast (show 5 ≤ r + 2 by omega)) htp_ge_r2) htp_le_tX
  have htX_lt_y : t_X < (y : ℝ) := by
    have hzB_ge : t_X * t_X ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) := by
      have h1 : (X : ℝ) ^ ((1 : ℝ) / (4 * (B : ℝ))) ≤ (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) := by
        have h := Real.rpow_le_rpow (Real.rpow_nonneg hX_posR.le _) hz_ge_rpow4
          (show (0 : ℝ) ≤ (1 : ℝ) / (B : ℝ) by positivity)
        rwa [← Real.rpow_mul hX_posR.le,
          show ((1 : ℝ) / 4) * ((1 : ℝ) / (B : ℝ)) = 1 / (4 * (B : ℝ)) by ring] at h
      have h2 : t_X * t_X = (X : ℝ) ^ ((1 : ℝ) / (4 * (B : ℝ))) := by
        dsimp only [t_X]; rw [← Real.rpow_add hX_posR]; congr 1; field_simp [hB_posR.ne']; ring
      linarith
    have hfl : (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    nlinarith
  have hy_ge : r + 1 ≤ y := by
    have : ((r + 1 : ℕ) : ℝ) < (y : ℝ) :=
      lt_of_le_of_lt (le_trans (by exact_mod_cast (show r + 1 ≤ r + 2 by omega)) htp_ge_r2)
        (lt_of_le_of_lt htp_le_tX htX_lt_y)
    exact_mod_cast this.le
  have hy_le_z : y ≤ z := by
    have hz1B : (z : ℝ) ^ ((1 : ℝ) / (B : ℝ)) ≤ (z : ℝ) := by
      have h1 : (1 : ℝ) / (B : ℝ) ≤ 1 := by
        rw [div_le_one hB_posR]; exact_mod_cast (show 1 ≤ B by dsimp only [B]; omega)
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ (z : ℝ) by exact_mod_cast hz_ge1) h1
      rwa [Real.rpow_one] at h
    exact Nat.floor_le_of_le hz1B
  have hlogy_ge : (1 / (8 * (B : ℝ))) * Real.log (X : ℝ) ≤ Real.log (y : ℝ) := by
    have htX_pos : 0 < t_X := by linarith
    have h := Real.log_le_log htX_pos htX_lt_y.le
    dsimp only [t_X] at h
    rw [Real.log_rpow hX_posR] at h
    linarith
  set y₁ : ℕ := min y (p₁ - 1)
  have htp_le_y₁ : t_p ≤ (y₁ : ℝ) := by
    have htp_le_pred : t_p ≤ ((p₁ - 1 : ℕ) : ℝ) := by
      have hpred_nn : (0 : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hcube : (p₁ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) ^ 3 := by
        have hcast : ((p₁ - 1 : ℕ) : ℝ) = (p₁ : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hcast]
        have hp3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 3 ≤ p₁ by omega)
        have hfac : ((p₁ : ℝ) - 1) ^ 3 - (p₁ : ℝ) =
            ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 + 11 * ((p₁ : ℝ) - 3) + 5 := by ring
        have hnn : 0 ≤ ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 +
            11 * ((p₁ : ℝ) - 3) + 5 := by
          have h0 : 0 ≤ (p₁ : ℝ) - 3 := by linarith
          positivity
        linarith
      have h13 : (p₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
        have h := Real.rpow_le_rpow hp₁_pos.le hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul hpred_nn,
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h
      have hexp_le13 : (1 : ℝ) / (8 * (B : ℝ)) ≤ 1 / 3 := by
        have hB26 : (26 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 26 ≤ B by dsimp only [B]; omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have htp_le13 : t_p ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p₁ by omega)) hexp_le13
      exact le_trans htp_le13 h13
    by_cases hle : y ≤ p₁ - 1
    · rw [show y₁ = y from min_eq_left hle]
      exact le_trans htp_le_tX htX_lt_y.le
    · rw [show y₁ = p₁ - 1 from min_eq_right (le_of_not_ge hle)]
      exact htp_le_pred
  have hy₁_ge : r + 1 ≤ y₁ := by
    have hlt : ((r + 1 : ℕ) : ℝ) ≤ (y₁ : ℝ) :=
      le_trans (le_trans (by exact_mod_cast (show r + 1 ≤ r + 2 by omega)) htp_ge_r2) htp_le_y₁
    exact_mod_cast hlt
  have hlogy₁_ge : (1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) ≤ Real.log (y₁ : ℝ) := by
    have htp_pos : 0 < t_p := lt_of_lt_of_le (by positivity) htp_ge_r2
    have h := Real.log_le_log htp_pos htp_le_y₁
    dsimp only [t_p] at h
    rw [Real.log_rpow hp₁_pos] at h
    linarith
  set S : Finset ℕ := n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)
  set S_lo : Finset ℕ := S.filter (· ≤ y)
  set S_hi : Finset ℕ := S.filter (fun q ↦ ¬ q ≤ y)
  have hS_split : (S.card : ℝ) = (S_lo.card : ℝ) + (S_hi.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ y))).symm
  have hSlo_ub : (S_lo.card : ℝ) ≤ 9 * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) := by
    have hsub_lo : S_lo ⊆ Finset.Icc 1 y := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS, hqy⟩
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1).one_le,
        hqy⟩
    have hcard_le_y : (S_lo.card : ℝ) ≤ (y : ℝ) := by
      have h1 := Finset.card_le_card hsub_lo
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
      exact_mod_cast h1
    have hy_le_X13 : (y : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
      le_trans (by exact_mod_cast hy_le_z) hz_le_X13
    have hlogX_le : Real.log (X : ℝ) ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 3) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_posR ((1 : ℝ) / 3))
      rw [Real.log_rpow hX_posR] at h
      linarith
    have hlog_prod : Real.log (X : ℝ) * Real.log (p₁ : ℝ) ≤ 9 * (X : ℝ) ^ ((2 : ℝ) / 3) := by
      have h1 : Real.log (X : ℝ) * Real.log (p₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlogp₁_le_logX hlogX_pos.le
      have hsq := pow_le_pow_left₀ hlogX_pos.le hlogX_le 2
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_posR.le] at hsq
      norm_num at hsq ⊢; linarith
    rw [le_div_iff₀ (mul_pos hlogX_pos hlogp₁_pos)]
    calc (S_lo.card : ℝ) * (Real.log (X : ℝ) * Real.log (p₁ : ℝ))
        ≤ (X : ℝ) ^ ((1 : ℝ) / 3) * (9 * (X : ℝ) ^ ((2 : ℝ) / 3)) :=
          mul_le_mul (le_trans hcard_le_y hy_le_X13) hlog_prod
            (mul_nonneg hlogX_pos.le hlogp₁_pos.le) (Real.rpow_nonneg hX_posR.le _)
      _ = 9 * ((X : ℝ) ^ ((1 : ℝ) / 3) * (X : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      _ = 9 * (X : ℝ) := by
          rw [← Real.rpow_add hX_posR, show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, Real.rpow_one]
  set P_set : Finset ℕ := (Finset.Icc (r + 1) y).filter Nat.Prime
  set ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ < p₁ ∧ ℓ % r = 1 then r else 1
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  have hP_info : ∀ ℓ ∈ P_set, ℓ.Prime ∧ r + 1 ≤ ℓ := fun ℓ hℓ ↦
    ⟨(Finset.mem_filter.mp hℓ).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1⟩
  have hω_cond : ∀ ℓ ∈ P_set, 1 ≤ ω_loc ℓ ∧ ω_loc ℓ ≤ r ∧ 2 * ω_loc ℓ ≤ ℓ := fun ℓ hℓ ↦ by
    obtain ⟨hℓ_pr, hℓr⟩ := hP_info ℓ hℓ
    dsimp only [ω_loc]
    split_ifs with hcond
    · have hmod := hcond.2
      have hℓ_ne_r1 : ℓ ≠ r + 1 := by
        intro heq
        rcases hr_odd with ⟨k, hk⟩
        have h2dvd : 2 ∣ ℓ := ⟨k + 1, by omega⟩
        have hℓ2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hℓ_pr).mp h2dvd |>.symm
        omega
      have hℓ_ge : 2 * r + 1 ≤ ℓ := by
        have hdiv : r * (ℓ / r) + ℓ % r = ℓ := Nat.div_add_mod ℓ r
        rcases hq : ℓ / r with _ | _ | k
        · rw [hq, mul_zero] at hdiv; omega
        · rw [hq, zero_add, mul_one] at hdiv; omega
        · rw [hq] at hdiv; nlinarith
      exact ⟨hr.one_le, le_rfl, by omega⟩
    · exact ⟨le_rfl, hr.one_le, by omega⟩
  have hcard_forb : ∀ ℓ ∈ P_set,
      ((Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ)).card = ω_loc ℓ := fun ℓ hℓ ↦
    card_P_forbid_twoZone_tzs hr (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2
  have hsub_sift : S_hi ⊆
      (Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_twoZone_tzs r p₁ ℓ (m % ℓ)) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqS, hqgt⟩
    rcases Finset.mem_filter.mp hqS with ⟨hqn, hqX, hhr⟩
    have hq_pr := Nat.prime_of_mem_primeFactors hqn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_pr.one_le, hqX⟩, fun ℓ hℓ ↦ ?_⟩
    have hℓ_le_y : ℓ ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
    exact odd_prime_dvd_exp_succ_avoids_twoZone_tzs hperf hqn hr3 hhr
      (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2 (by omega)
  have hsieve := selberg_sieve_upper_bound (P_forbid_twoZone_tzs r p₁) P_set
    (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) X z hz_ge1 fun ℓ hℓ ↦ by
      rw [hcard_forb ℓ hℓ]
      obtain ⟨h1, _, h2⟩ := hω_cond ℓ hℓ
      omega
  dsimp only at hsieve
  have hsieve_rew :
      (((Finset.Icc 1 X).filter (fun m ↦
          ∀ ℓ ∈ P_set, ¬ P_forbid_twoZone_tzs r p₁ ℓ (m % ℓ))).card : ℝ) ≤
        (X : ℝ) / (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))) +
        (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 := by
    have hL_congr : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ)).card : ℝ) /
            ((ℓ : ℝ) - (((Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ)).card : ℝ)) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_tzs (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [hcard_forb ℓ hℓP]
    have hE_congr : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_twoZone_tzs r p₁ ℓ)).card : ℝ) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_tzs (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [hcard_forb ℓ hℓP]
    rwa [hL_congr, hE_congr] at hsieve
  have hShi_le_sift : (S_hi.card : ℝ) ≤
      (((Finset.Icc 1 X).filter (fun m ↦
        ∀ ℓ ∈ P_set, ¬ P_forbid_twoZone_tzs r p₁ ℓ (m % ℓ))).card : ℝ) :=
    by exact_mod_cast Finset.card_le_card hsub_sift
  set Lz : ℝ := ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have hLz_lb : c_L * (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) ≤ Lz := by
    have hrank := selberg_L_rankin_lower_bound_any_weight hr hr3 hz_ge1 ω_loc hP_info hω_cond le_rfl
    dsimp only at hrank
    have hsum_ω : ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) =
        (∑ ℓ ∈ (Finset.Icc (r + 1) y).filter Nat.Prime, (1 : ℝ) / (ℓ : ℝ)) +
        ((r : ℝ) - 1) * ∑ ℓ ∈ (Finset.Icc (r + 1) y₁).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1),
          (1 : ℝ) / (ℓ : ℝ) := by
      have hfilt_eq : (Finset.Icc (r + 1) y₁).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1) =
          P_set.filter (fun ℓ ↦ ℓ < p₁ ∧ ℓ % r = 1) := by
        ext ℓ
        simp only [P_set, y₁, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hpr, hmod⟩
          exact ⟨⟨⟨h1, le_trans h2 (min_le_left _ _)⟩, hpr⟩,
            by have := le_trans h2 (min_le_right _ _); omega, hmod⟩
        · rintro ⟨⟨⟨h1, h2⟩, hpr⟩, hlt, hmod⟩
          exact ⟨⟨h1, le_min h2 (by omega)⟩, hpr, hmod⟩
      rw [hfilt_eq, Finset.sum_filter (s := P_set), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [ω_loc]; split_ifs <;> push_cast <;> ring
    have hm1 := mertens_second_lower (show 3 ≤ r + 1 by omega) hy_ge
    have hm2 := (hMert (r + 1) y₁ le_rfl hy₁_ge).1
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    have hm2_scaled : Real.log (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
        ((r : ℝ) - 1) * C_mert / Real.log ((r + 1 : ℕ) : ℝ) ≤
        ((r : ℝ) - 1) * ∑ ℓ ∈ (Finset.Icc (r + 1) y₁).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % r = 1),
          (1 : ℝ) / (ℓ : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hm2 hr1_pos.le
      have halg : ((r : ℝ) - 1) *
            ((1 / ((r : ℝ) - 1)) * Real.log (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
              C_mert / Real.log ((r + 1 : ℕ) : ℝ)) =
          Real.log (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
            ((r : ℝ) - 1) * C_mert / Real.log ((r + 1 : ℕ) : ℝ) := by
        field_simp [hr1_pos.ne']
      linarith
    have hsum_lb : Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) +
        Real.log (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
        E_r / Real.log ((r + 1 : ℕ) : ℝ) ≤ ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) := by
      rw [hsum_ω]
      have hconst : (15 : ℝ) / (2 * Real.log ((r + 1 : ℕ) : ℝ)) +
          ((r : ℝ) - 1) * C_mert / Real.log ((r + 1 : ℕ) : ℝ) =
          E_r / Real.log ((r + 1 : ℕ) : ℝ) := by dsimp only [E_r]; ring
      linarith
    have hrat_y_pos : 0 < Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ) :=
      div_pos (lt_of_lt_of_le (by positivity) hlogy_ge) hlogr1_pos
    have hrat_y1_pos : 0 < Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ) :=
      div_pos (lt_of_lt_of_le (by positivity) hlogy₁_ge) hlogr1_pos
    have hexp_lb : Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
        ((Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
          (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ))) ≤
        Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) := by
      have hrew : Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
            ((Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
              (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ))) =
          Real.exp (Real.log (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) +
            Real.log (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) -
            E_r / Real.log ((r + 1 : ℕ) : ℝ)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add,
          Real.exp_log hrat_y_pos, Real.exp_log hrat_y1_pos, mul_comm]
        congr 2; ring
      rw [hrew]
      exact Real.exp_le_exp.mpr hsum_lb
    have hprod_le :
        ((1 / (8 * (B : ℝ))) * Real.log (X : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
        ((1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) ≤
        (Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
        (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) :=
      mul_le_mul
        (div_le_div_of_nonneg_right hlogy_ge hlogr1_pos.le)
        (div_le_div_of_nonneg_right hlogy₁_ge hlogr1_pos.le)
        (by positivity) (by positivity)
    have hcL_eq : c_L * (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) =
        (1 / 2 : ℝ) * (Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
          (((1 / (8 * (B : ℝ))) * Real.log (X : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
            ((1 / (8 * (B : ℝ))) * Real.log (p₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)))) := by
      dsimp only [c_L]; ring
    rw [hcL_eq]
    calc _ ≤ (1 / 2 : ℝ) * (Real.exp (-E_r / Real.log ((r + 1 : ℕ) : ℝ)) *
            ((Real.log (y : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)) *
              (Real.log (y₁ : ℝ) / Real.log ((r + 1 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
            (by norm_num)
      _ ≤ (1 / 2 : ℝ) * Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
      _ ≤ Lz := hrank
  have hmain_ub : (X : ℝ) / Lz ≤ (1 / c_L) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) := by
    have hdiv := div_le_div_of_nonneg_left hX_posR.le
      (by positivity : 0 < c_L * (Real.log (X : ℝ) * Real.log (p₁ : ℝ))) hLz_lb
    have heq : (X : ℝ) / (c_L * (Real.log (X : ℝ) * Real.log (p₁ : ℝ))) =
        (1 / c_L) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) := by
      field_simp [hcL_pos.ne', hlogX_pos.ne', hlogp₁_pos.ne']
    linarith
  have herr_ub : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
      Cτ ^ (2 * r) * (225 / 4) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) := by
    have hr_le_2r : (r : ℝ) ≤ (2 : ℝ) ^ r := by
      exact_mod_cast (Nat.lt_two_pow_self (n := r)).le
    have hterm_ω : ∀ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤
        Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10) := fun d hd ↦ by
      have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdz : d ≤ z := (Finset.mem_filter.mp hd).2
      obtain ⟨hd_pos, hd_sf, _, _⟩ :=
        prod_primeFactors_eq_self_of_dvd_prod_primes_tzs (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) hdP
      have hcard_div : d.divisors.card = 2 ^ d.primeFactors.card := by
        rw [Nat.card_divisors hd_pos.ne']
        have hcongr : ∏ ℓ ∈ d.primeFactors, (d.factorization ℓ + 1) =
            ∏ _ℓ ∈ d.primeFactors, 2 := by
          refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
          have hℓ_pr := Nat.prime_of_mem_primeFactors hℓ
          have h1 : 1 ≤ d.factorization ℓ :=
            (hℓ_pr.dvd_iff_one_le_factorization hd_pos.ne').mp (Nat.dvd_of_mem_primeFactors hℓ)
          have hle1 : d.factorization ℓ ≤ 1 := by
            by_contra hgt
            have hsq : ℓ * ℓ ∣ d := by
              rw [← sq]; exact (hℓ_pr.pow_dvd_iff_le_factorization hd_pos.ne').mpr (by omega)
            exact hℓ_pr.ne_one (Nat.isUnit_iff.mp (hd_sf ℓ hsq))
          omega
        rw [hcongr, Finset.prod_const]
      have hω_le_r : ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤ (r : ℝ) ^ d.primeFactors.card := by
        calc _ ≤ ∏ _ℓ ∈ d.primeFactors, (r : ℝ) :=
              Finset.prod_le_prod₀ (fun ℓ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by
                dsimp only [ω_loc]; split_ifs
                · exact le_rfl
                · exact_mod_cast hr.one_le
          _ = (r : ℝ) ^ d.primeFactors.card := Finset.prod_const _
      have hr_le_divr : (r : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ r := by
        rw [hcard_div]; push_cast; rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_2r _
      have hτ_d := hτ d hd_pos
      have hτ_r : (d.divisors.card : ℝ) ^ r ≤ Cτ ^ r * (d : ℝ) ^ ((1 : ℝ) / 10) := by
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_d r
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg d),
          show ((1 : ℝ) / (10 * (r : ℝ))) * (r : ℝ) = 1 / 10 by
            field_simp [hr_posR.ne']] at hpow
        exact hpow
      have hd_le_z : (d : ℝ) ^ ((1 : ℝ) / 10) ≤ (z : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hdz) (by norm_num)
      exact le_trans (le_trans hω_le_r hr_le_divr)
        (le_trans hτ_r (mul_le_mul_of_nonneg_left hd_le_z (pow_nonneg hCτ_pos.le r)))
    have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D ⊆ Finset.Icc 1 z := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdz⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdP).1
          (prime_prod_pos_tzs (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)), hdz⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    have hsum_le : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤
        Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10) := by
      calc ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)
          ≤ ∑ _d ∈ D, (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) := Finset.sum_le_sum hterm_ω
        _ = (D.card : ℝ) * (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (Cτ ^ r * (z : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = Cτ ^ r * ((z : ℝ) ^ (1 : ℝ) * (z : ℝ) ^ ((1 : ℝ) / 10)) := by
            rw [Real.rpow_one]; ring
        _ = Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10) := by rw [← Real.rpow_add hz_posR]; norm_num
    have hsq_le : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
        Cτ ^ (2 * r) * (X : ℝ) ^ ((11 : ℝ) / 15) := by
      have hsum_nn : 0 ≤ ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h1 := pow_le_pow_left₀ hsum_nn hsum_le 2
      have h2 : (Cτ ^ r * (z : ℝ) ^ ((11 : ℝ) / 10)) ^ 2 =
          Cτ ^ (2 * r) * (z : ℝ) ^ ((11 : ℝ) / 5) := by
        rw [mul_pow, ← pow_mul, mul_comm r 2, ← Real.rpow_natCast ((z : ℝ) ^ _),
          ← Real.rpow_mul hz_posR.le]
        norm_num
      have h3 : (z : ℝ) ^ ((11 : ℝ) / 5) ≤ (X : ℝ) ^ ((11 : ℝ) / 15) := by
        have hz13 := Real.rpow_le_rpow hz_posR.le hz_le_X13 (by norm_num : (0 : ℝ) ≤ 11 / 5)
        rwa [← Real.rpow_mul hX_posR.le, show ((1 : ℝ) / 3) * (11 / 5) = 11 / 15 by norm_num] at hz13
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hlog_ub : Real.log (X : ℝ) * Real.log (p₁ : ℝ) ≤ (225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15) := by
      have h1 : Real.log (X : ℝ) * Real.log (p₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlogp₁_le_logX hlogX_pos.le
      have hlogX_le : Real.log (X : ℝ) ≤ (15 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 15) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_posR ((2 : ℝ) / 15))
        rw [Real.log_rpow hX_posR] at h
        linarith
      have hsq := pow_le_pow_left₀ hlogX_pos.le hlogX_le 2
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_posR.le] at hsq
      norm_num at hsq ⊢; linarith
    rw [le_div_iff₀ (mul_pos hlogX_pos hlogp₁_pos)]
    calc (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 * (Real.log (X : ℝ) * Real.log (p₁ : ℝ))
        ≤ (Cτ ^ (2 * r) * (X : ℝ) ^ ((11 : ℝ) / 15)) * ((225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15)) :=
          mul_le_mul hsq_le hlog_ub (mul_nonneg hlogX_pos.le hlogp₁_pos.le) (by positivity)
      _ = Cτ ^ (2 * r) * (225 / 4 : ℝ) *
            ((X : ℝ) ^ ((11 : ℝ) / 15) * (X : ℝ) ^ ((4 : ℝ) / 15)) := by ring
      _ = Cτ ^ (2 * r) * (225 / 4 : ℝ) * (X : ℝ) := by
          rw [← Real.rpow_add hX_posR, show (11 : ℝ) / 15 + 4 / 15 = 1 by norm_num, Real.rpow_one]
  have hCr_split : C_r * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) =
      9 * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) +
      (1 / c_L) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) +
      Cτ ^ (2 * r) * (225 / 4) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (p₁ : ℝ)) := by
    dsimp only [C_r]; ring
  linarith

private theorem opn_PS_two_zone_selberg_card_le_tzs
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) :
    ∃ P_PS : ℕ, ∃ C_PS : ℝ, 1 ≤ C_PS ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P_PS ≤ n.minFac →
        ∀ X : ℕ, n.minFac ≤ X →
          ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)).card : ℝ) ≤
            C_PS * (X : ℝ) / (Real.log (X : ℝ) * Real.log (n.minFac : ℝ)) := by
  classical
  induction PS using Finset.induction_on with
  | empty =>
    refine ⟨2, 1, le_rfl, fun n _ _ hP X hX ↦ ?_⟩
    have hemp : n.primeFactors.filter
        (fun q ↦ q ≤ X ∧ ∃ r ∈ (∅ : Finset ℕ), r ∣ n.factorization q + 1) = ∅ := by
      simp only [Finset.notMem_empty, false_and, exists_false, and_false, Finset.filter_false]
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    have hlogp_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega))
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    positivity
  | insert r S hrS ih =>
    have hr_info := hPS r (Finset.mem_insert_self r S)
    have hr3 : 3 ≤ r := by
      have := hr_info.1.two_le; have := Nat.odd_iff.mp hr_info.2; omega
    obtain ⟨P_r, C_r, hCr_pos, hSel_r⟩ := opn_odd_prime_two_zone_selberg_card_le hr_info.1 hr3
    obtain ⟨P_S, C_S, hCS_ge1, hSel_S⟩ := ih fun s hs ↦ hPS s (Finset.mem_insert_of_mem hs)
    refine ⟨max P_r P_S, C_r + C_S, by linarith, fun n hodd hperf hP X hX ↦ ?_⟩
    set A := n.primeFactors.filter (fun q ↦ q ≤ X ∧ r ∣ n.factorization q + 1)
    set B := n.primeFactors.filter (fun q ↦ q ≤ X ∧ ∃ s ∈ S, s ∣ n.factorization q + 1)
    have hsub : n.primeFactors.filter
          (fun q ↦ q ≤ X ∧ ∃ s ∈ insert r S, s ∣ n.factorization q + 1) ⊆ A ∪ B := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqX, s, hs, hsdvd⟩
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hqn, hqX, hsdvd⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hqn, hqX, s, hsS, hsdvd⟩)
    have hcard_le : ((n.primeFactors.filter
          (fun q ↦ q ≤ X ∧ ∃ s ∈ insert r S, s ∣ n.factorization q + 1)).card : ℝ) ≤
        (A.card : ℝ) + (B.card : ℝ) := by
      have hnat := le_trans (Finset.card_le_card hsub) (Finset.card_union_le A B)
      exact_mod_cast hnat
    have hA := hSel_r n hodd hperf (le_trans (le_max_left P_r P_S) hP) X hX
    have hB := hSel_S n hodd hperf (le_trans (le_max_right P_r P_S) hP) X hX
    have hadd : C_r * (X : ℝ) / (Real.log (X : ℝ) * Real.log (n.minFac : ℝ)) +
        C_S * (X : ℝ) / (Real.log (X : ℝ) * Real.log (n.minFac : ℝ)) =
        (C_r + C_S) * (X : ℝ) / (Real.log (X : ℝ) * Real.log (n.minFac : ℝ)) := by ring
    linarith

private theorem opn_non_psUpTo_subset_tzs {n K : ℕ} (P : OddPerfectParams n) :
    n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1)) ⊆
      insert P.p (n.primeFactors.filter (fun q ↦ 2 * K < n.factorization q)) := by
  intro q hq
  rcases Finset.mem_filter.mp hq with ⟨hqn, hno⟩
  rw [Finset.mem_insert]
  by_cases hqp : q = P.p
  · exact Or.inl hqp
  · right
    refine Finset.mem_filter.mpr ⟨hqn, ?_⟩
    have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
        congrArg (fun x ↦ x.factorization q) P.hn_eq
      rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    have hq_pos : 1 ≤ n.factorization q :=
      (Nat.prime_of_mem_primeFactors hqn).dvd_iff_one_le_factorization
        (by rw [P.hn_eq]; exact (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos hm_pos 2)).ne') |>.mp
        (Nat.dvd_of_mem_primeFactors hqn)
    by_contra hle
    have hj_mem : P.m.factorization q ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hr_mem : (2 * P.m.factorization q + 1).minFac ∈ psUpTo K :=
      Finset.mem_image.mpr ⟨P.m.factorization q, hj_mem, rfl⟩
    exact hno _ hr_mem (hfact_q ▸ Nat.minFac_dvd (2 * P.m.factorization q + 1))

private theorem card_non_psUpTo_le_one_of_bounded_m_exp_tzs {n K : ℕ}
    (P : OddPerfectParams n) (hbdd : ∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) :
    n.primeFactors.filter (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1)) ⊆ {P.p} := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hsub1 := opn_non_psUpTo_subset_tzs (K := K) P
  refine Finset.Subset.trans hsub1 fun q hq ↦ ?_
  rw [Finset.mem_singleton]
  rcases Finset.mem_insert.mp hq with rfl | hqH
  · rfl
  · by_cases hqp : q = P.p
    · exact hqp
    · exfalso
      rcases Finset.mem_filter.mp hqH with ⟨hqn, hq_gt⟩
      have hfact_q : n.factorization q = 2 * P.m.factorization q := by
        have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
          congrArg (fun x ↦ x.factorization q) P.hn_eq
        rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero)
            (pow_ne_zero 2 hm_pos.ne'), add_apply, P.hp_prime.factorization_pow,
          Finsupp.single_eq_of_ne hqp, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hq_pr := Nat.prime_of_mem_primeFactors hqn
      have hq_dvd_m : q ∣ P.m := by
        have hq_dvd_n : q ∣ P.p ^ P.α * P.m ^ 2 := P.hn_eq ▸ Nat.dvd_of_mem_primeFactors hqn
        rcases hq_pr.dvd_mul.mp hq_dvd_n with h1 | h2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq_pr P.hp_prime).mp (hq_pr.dvd_of_dvd_pow h1))
            hqp
        · exact hq_pr.dvd_of_dvd_pow h2
      have hqm : q ∈ P.m.primeFactors :=
        (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr ⟨hq_pr, hq_dvd_m⟩
      have hle := hbdd q hqm
      omega

/-- **[Block 2 — T2 (Unconditional All-Scales Zero-Density for Bounded-`m`-Exponent OPNs)]**:
For EVERY `K ≥ 1`, there exist unconditional constants `P₀ : ℕ` and `C_K > 0` such that every
odd perfect number `n` with `P₀ ≤ n.minFac` and `∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K`
(with `P.α` completely unbounded) satisfies
`ω(n) ≤ 1 + C_K * P₁(n) / (log P₁(n) * log n.minFac)`. -/
theorem opn_bounded_m_exp_zero_density_all_scales
    (K : ℕ) (_hK : 1 ≤ K) :
    ∃ P₀ : ℕ, ∃ C_K : ℝ, 0 < C_K ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) →
        (omega n : ℝ) ≤ 1 + C_K * (nthLargestPrimeFactor n 1 : ℝ) /
          (Real.log (nthLargestPrimeFactor n 1 : ℝ) * Real.log (n.minFac : ℝ)) := by
  obtain ⟨P_K, C_K, hCK_ge1, hSel⟩ := opn_PS_two_zone_selberg_card_le_tzs (psUpTo K) (psUpTo_prime_odd K)
  refine ⟨P_K, C_K, by linarith, fun n hodd hperf P hP₀ hbdd ↦ ?_⟩
  set X : ℕ := nthLargestPrimeFactor n 1
  have hn_pos : 0 < n := hperf.2
  have hn1 : n ≠ 1 := fun h1 ↦ by
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
  have hmf_le_X : n.minFac ≤ X := le_nthLargestPrimeFactor_one_of_mem hmf_mem
  have hsub_non := card_non_psUpTo_le_one_of_bounded_m_exp_tzs P hbdd
  set S_PS := n.primeFactors.filter (fun q ↦ q ≤ X ∧ ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1)
  have hcov : n.primeFactors ⊆ insert P.p S_PS := by
    intro q hq
    rw [Finset.mem_insert]
    by_cases hex : ∃ r ∈ psUpTo K, r ∣ n.factorization q + 1
    · exact Or.inr (Finset.mem_filter.mpr ⟨hq, le_nthLargestPrimeFactor_one_of_mem hq, hex⟩)
    · push Not at hex
      exact Or.inl (Finset.mem_singleton.mp (hsub_non (Finset.mem_filter.mpr ⟨hq, hex⟩)))
  have hcard_nat : omega n ≤ 1 + S_PS.card := by
    unfold omega
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_insert_le _ _)
    omega
  have hcard_R : (omega n : ℝ) ≤ 1 + (S_PS.card : ℝ) := by exact_mod_cast hcard_nat
  have hsel_X := hSel n hodd hperf hP₀ X hmf_le_X
  linarith

/-! ### Block 3 — Unconditional Stretched-Exponential Super-Norton & Quasi-Polynomial Finiteness -/

/-- **[Block 3 — T1 (Integral-Free Telescoping Bound for Reciprocal Arithmetic Progressions)]**:
For all `0 < a`, `0 < b`, and `K : ℕ`,
`∑ k ∈ Finset.range K, 1 / (a + (k + 1) * b) ≤ (1 / b) * log ((a + K * b) / a)`. -/
theorem sum_inv_arith_prog_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 : ℝ) / (a + ((k + 1 : ℕ) : ℝ) * b) ≤
      (1 / b) * Real.log ((a + (K : ℝ) * b) / a) := by
  have htele : ∑ k ∈ Finset.range K,
      (Real.log (a + ((k + 1 : ℕ) : ℝ) * b) - Real.log (a + (k : ℝ) * b)) =
      Real.log ((a + (K : ℝ) * b) / a) := by
    rw [Finset.sum_range_sub (fun k ↦ Real.log (a + (k : ℝ) * b)) K, Nat.cast_zero, zero_mul,
      add_zero, Real.log_div (by positivity) ha.ne']
  rw [← htele, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set xk : ℝ := a + (k : ℝ) * b
  set xk1 : ℝ := a + ((k + 1 : ℕ) : ℝ) * b
  have hxk : 0 < xk := by dsimp only [xk]; positivity
  have hxk1 : 0 < xk1 := by dsimp only [xk1]; positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hxk hxk1)
  rw [Real.log_div hxk.ne' hxk1.ne'] at hlog
  have halg : xk / xk1 - 1 = -(b / xk1) := by
    dsimp only [xk, xk1]; push_cast; field_simp [hxk1.ne']; ring
  have hdiv : b / xk1 ≤ Real.log xk1 - Real.log xk := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_pos.mpr hb).le
  have hrew : (1 / b) * (b / xk1) = 1 / xk1 := by field_simp [hb.ne']
  linarith

private theorem sum_biUnion_le_tzs {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private theorem dyadic_shell_cover_tzs {A : Finset ℕ} {p₁ K : ℕ} (hp₁ : 1 ≤ p₁)
    (hA : ∀ q ∈ A, p₁ ≤ q ∧ q < 2 ^ K * p₁) :
    A ⊆ (Finset.range K).biUnion
      (fun k ↦ A.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)) := by
  intro q hq
  obtain ⟨hpq, hqlt⟩ := hA q hq
  set k : ℕ := Nat.log 2 (q / p₁)
  have hdiv_pos : 1 ≤ q / p₁ := Nat.div_pos hpq hp₁
  have h2k_le : 2 ^ k ≤ q / p₁ := Nat.pow_log_le_self 2 (by omega)
  have hlt_2k1 : q / p₁ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) (q / p₁)
  have hlo : 2 ^ k * p₁ ≤ q := le_trans (Nat.mul_le_mul_right p₁ h2k_le) (Nat.div_mul_le_self q p₁)
  have hhi : q < 2 ^ (k + 1) * p₁ := by
    have h1 : q / p₁ + 1 ≤ 2 ^ (k + 1) := hlt_2k1
    have h2 : q < (q / p₁ + 1) * p₁ := by rw [mul_comm]; exact Nat.lt_mul_div_succ q hp₁
    exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right p₁ h1)
  have hk_lt : k < K := by
    by_contra hge
    have hpow : 2 ^ K ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have : 2 ^ K * p₁ ≤ q := le_trans (Nat.mul_le_mul_right p₁ hpow) hlo
    omega
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hq, hlo, hhi⟩⟩

private theorem sum_Icc_sub_succ_tzs (a N : ℕ) (f : ℕ → ℝ) (h : a ≤ N) :
    ∑ k ∈ Finset.Icc a N, (f (k - 1) - f k) = f (a - 1) - f N := by
  induction N, h using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]
  | succ m hm ih =>
    have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]
    ring

private theorem opn_facts_and_abundancy_tzs {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n.minFac ∧ Odd n.minFac ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1) ∧
    Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
  have hn_pos : 0 < n := hperf.2
  have hn1 : n ≠ 1 := fun h1 ↦ by
    rw [h1] at hperf
    have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul (by decide : 0 < 1)).mp hperf
    simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ; omega
  have hmf_pr : n.minFac.Prime := Nat.minFac_prime hn1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_odd : Odd n.minFac := Odd.of_dvd_nat hodd hmf_dvd
  have hmf3 : 3 ≤ n.minFac := by have := hmf_pr.two_le; have := Nat.odd_iff.mp hmf_odd; omega
  have hq_all : ∀ q ∈ n.primeFactors,
      q.Prime ∧ Odd q ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 := fun q hq ↦
    ⟨Nat.prime_of_mem_primeFactors hq, Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq),
      Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq),
      le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨hmf_pr, hmf_dvd⟩
  have hmf_le_P1 : n.minFac ≤ nthLargestPrimeFactor n 1 := (hq_all n.minFac hmf_mem).2.2.2
  have hab : Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
    have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) <
        ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
    push_cast at hreal
    have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun q hq ↦ by
        exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) hprod_pos.ne',
      Real.log_prod fun q hq ↦ by
        exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega),
      Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
    have hlog_diff : Real.log 2 <
        ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsum_log : Real.log 2 <
        ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
      refine lt_of_lt_of_le hlog_diff (Finset.sum_le_sum fun q hq ↦ ?_)
      have hq2 := (hq_all q hq).1.two_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos)
      rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1
      have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show q = (q - 1) + 1 by omega)
      have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 =
          1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
        rw [hcast]; field_simp; ring
      linarith
    have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤
        1 / ((n.minFac : ℝ) - 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1),
              (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun q hq ↦ Finset.mem_Icc.mpr ⟨(hq_all q hq).2.2.1, (hq_all q hq).2.2.2⟩)
              fun k hk _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le
                (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega))
                (by exact_mod_cast Nat.sub_le k 1))
        _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) :=
            sum_Icc_sub_succ_tzs n.minFac (nthLargestPrimeFactor n 1) (fun j ↦ 1 / (j : ℝ))
              hmf_le_P1
        _ ≤ _ := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
    rw [Finset.sum_add_distrib] at hsum_log; linarith
  exact ⟨hmf3, hmf_odd, hq_all, hab⟩

private theorem omega_le_log_n_of_opn_tzs {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    (omega n : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  obtain ⟨hmf3, _, hq_all, _⟩ := opn_facts_and_abundancy_tzs hodd hperf
  have hpow_le : 3 ^ omega n ≤ n := by
    unfold omega
    have hprod_eq : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn0
    conv_rhs => rw [← hprod_eq]
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod fun q hq ↦ ?_
    have hq_pr := (hq_all q hq).1
    have hq3 : 3 ≤ q := le_trans hmf3 (hq_all q hq).2.2.1
    have hfq1 : 1 ≤ n.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    calc 3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ n.factorization q := Nat.pow_le_pow_right hq_pr.pos hfq1
  have hpow_R : ((3 : ℝ) ^ omega n) ≤ (n : ℝ) := by exact_mod_cast hpow_le
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 3) (omega n)) hpow_R
  rw [Real.log_pow] at hlog
  have h1 := one_lt_log_three_tzs
  have hω_nn : (0 : ℝ) ≤ (omega n : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- **[Block 3 — T2 (100% UNCONDITIONAL STRETCHED-EXPONENTIAL SUPER-NORTON — ZERO GRH, ZERO `abc`, ZERO PNT!)]**:
For EVERY finite set `PS` of odd primes and EVERY `β < 2`, there exist unconditional constants
`P₀ : ℕ` and `c₀ > 0` such that every odd perfect number `n` with `P₀ ≤ n.minFac` and
`#{q ∣ n : ∀ r ∈ PS, ¬ (r ∣ v_q(n) + 1)} ≤ (n.minFac)^β` satisfies ALL THREE stretched-exponential
lower bounds:
1. `exp(p₁^{c₀}) < P₁(n)`,
2. `exp(p₁^{c₀}) < ω(n)`,
3. `p₁^{c₀} < log (log n)`. -/
theorem unconditional_smooth_super_norton_stretched_exp
    (PS : Finset ℕ) (hPS : ∀ r ∈ PS, r.Prime ∧ Odd r) {β : ℝ} (hβ : β < 2) :
    ∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        ((n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
          (n.minFac : ℝ) ^ β →
        Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
        Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
        (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ)) := by
  obtain ⟨P_PS, C_PS, hCPS_ge1, hSel⟩ := opn_PS_two_zone_selberg_card_le_tzs PS hPS
  have hCPS_pos : 0 < C_PS := by linarith
  set γ : ℝ := max (3 / 2) ((β + 2) / 2)
  have hγ_ge : (3 / 2 : ℝ) ≤ γ := le_max_left _ _
  have hγ_lt2 : γ < 2 := max_lt (by norm_num) (by linarith)
  have hβ_lt_γ : β < γ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hγβ_pos : 0 < γ - β := by linarith
  have hγ_pos : 0 < γ := by linarith
  set δ : ℝ := (Real.log 2 - Real.log γ) / 2
  have hδ_pos : 0 < δ := by
    have : Real.log γ < Real.log 2 := Real.log_lt_log hγ_pos hγ_lt2
    dsimp only [δ]; linarith
  set c₁ : ℝ := min (1 / 2) (δ / (16 * C_PS))
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hc₁_le : c₁ ≤ δ / (16 * C_PS) := min_le_right _ _
  set c₀ : ℝ := c₁ / 2
  have hc₀_pos : 0 < c₀ := by positivity
  -- Prober Guard #2: enforce `log p₁ ≥ max 600 (1 / c₁)` (plus tail thresholds)
  set L_thr : ℝ := max (max (max 600 (1 / c₁)) (4 / ((γ - β) * δ)))
    (max (max (17 / δ) (1 / c₀)) (1 / (c₀ * δ)))
  set P₀ : ℕ := max (max 4 P_PS) (Nat.ceil (Real.exp L_thr))
  refine ⟨P₀, c₀, hc₀_pos, fun n hodd hperf hP₀ hH ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hPPS_le : P_PS ≤ p₁ := le_trans (le_trans (le_max_right 4 P_PS) (le_max_left _ _)) hP₀
  have hp₁4 : 4 ≤ p₁ := le_trans (le_trans (le_max_left 4 P_PS) (le_max_left _ _)) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp L_thr ≤ (p₁ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right (max 4 P_PS) _) hP₀)
  have hlogp_ge : L_thr ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos L_thr) hexp_le
    rwa [Real.log_exp] at h
  have hlogp600 : 600 ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hlogp_ge
  have hlogp_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  have hlogp_c1 : 1 / c₁ ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hlogp_ge
  have hlogp_c0 : 1 / c₀ ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
  have hlogp_c0δ : 1 / (c₀ * δ) ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogp_ge
  have hlogp_17 : 17 / δ ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
  have hlogp_γβ : 4 / ((γ - β) * δ) ≤ Real.log (p₁ : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogp_ge
  have hp1_c1_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) ^ c₁ := by
    rw [Real.rpow_def_of_pos hp₁_pos]
    have h1 : 1 ≤ Real.log (p₁ : ℝ) * c₁ := by
      have := (div_le_iff₀ hc₁_pos).mp hlogp_c1; linarith
    linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * c₁)]
  have hp1_c0_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) ^ c₀ := by
    rw [Real.rpow_def_of_pos hp₁_pos]
    have h1 : 1 ≤ Real.log (p₁ : ℝ) * c₀ := by
      have := (div_le_iff₀ hc₀_pos).mp hlogp_c0; linarith
    linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * c₀)]
  have hp1_c0_ge_invδ : 1 / δ ≤ (p₁ : ℝ) ^ c₀ := by
    rw [Real.rpow_def_of_pos hp₁_pos]
    have h1 : 1 / δ ≤ Real.log (p₁ : ℝ) * c₀ := by
      have h := (div_le_iff₀ (mul_pos hc₀_pos hδ_pos)).mp hlogp_c0δ
      rw [div_le_iff₀ hδ_pos]; linarith
    linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * c₀)]
  obtain ⟨hmf3, _, hq_all, hab⟩ := opn_facts_and_abundancy_tzs hodd hperf
  set H : Finset ℕ := n.primeFactors.filter (fun q ↦ ∀ r ∈ PS, ¬ (r ∣ n.factorization q + 1))
  set Y : ℝ := Real.exp ((p₁ : ℝ) ^ c₁)
  have hY_pos : 0 < Y := Real.exp_pos _
  set X_Y : ℕ := ⌊Y⌋₊
  have hH_sum : ∑ q ∈ H, (1 : ℝ) / (q : ℝ) ≤ Real.log γ + δ / 2 := by
    set U : ℕ := ⌊(p₁ : ℝ) ^ γ⌋₊
    have hp₁_le_U : p₁ ≤ U := by
      refine Nat.le_floor ?_
      have h1 : (p₁ : ℝ) ^ (1 : ℝ) ≤ (p₁ : ℝ) ^ γ :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p₁ by omega)) (by linarith)
      rwa [Real.rpow_one] at h1
    have hsplitH := (Finset.sum_filter_add_sum_filter_not H (· ≤ U) (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
    have hH_lo : ∑ q ∈ H.filter (· ≤ U), (1 : ℝ) / (q : ℝ) ≤ Real.log γ + δ / 4 := by
      have hsub : H.filter (· ≤ U) ⊆ (Finset.Icc p₁ U).filter Nat.Prime := fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqH, hqU⟩
        have hqn := (Finset.mem_filter.mp hqH).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hq_all q hqn).2.2.1, hqU⟩, (hq_all q hqn).1⟩
      have hm := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        (mertens_second_upper hmf3 hp₁_le_U)
      have hlogU_le : Real.log (U : ℝ) / Real.log (p₁ : ℝ) ≤ γ := by
        rw [div_le_iff₀ hlogp_pos]
        have hU_le : (U : ℝ) ≤ (p₁ : ℝ) ^ γ := Nat.floor_le (Real.rpow_nonneg hp₁_pos.le _)
        have hU_pos : (0 : ℝ) < (U : ℝ) := Nat.cast_pos.mpr (by omega)
        have hlog := Real.log_le_log hU_pos hU_le
        rw [Real.log_rpow hp₁_pos] at hlog; linarith
      have hlograt : Real.log (Real.log (U : ℝ) / Real.log (p₁ : ℝ)) ≤ Real.log γ :=
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < U by omega))) hlogp_pos)
          hlogU_le
      have herr17 : (17 / 4 : ℝ) / Real.log (p₁ : ℝ) ≤ δ / 4 := by
        rw [div_le_iff₀ hδ_pos] at hlogp_17
        rw [div_le_div_iff₀ hlogp_pos (by norm_num)]; linarith
      linarith
    have hH_hi : ∑ q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
      have h1 : ∑ q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (q : ℝ) ≤
          (H.card : ℝ) / (p₁ : ℝ) ^ γ := by
        calc _ ≤ ∑ _q ∈ H.filter (fun q ↦ ¬ q ≤ U), (1 : ℝ) / (p₁ : ℝ) ^ γ :=
              Finset.sum_le_sum fun q hq ↦ one_div_le_one_div_of_le (Real.rpow_pos_of_pos hp₁_pos γ)
                (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
          _ = ((H.filter (fun q ↦ ¬ q ≤ U)).card : ℝ) / (p₁ : ℝ) ^ γ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
          _ ≤ (H.card : ℝ) / (p₁ : ℝ) ^ γ :=
              div_le_div_of_nonneg_right
                (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                (Real.rpow_nonneg hp₁_pos.le _)
      have h2 : (H.card : ℝ) / (p₁ : ℝ) ^ γ ≤ (p₁ : ℝ) ^ (β - γ) := by
        rw [Real.rpow_sub hp₁_pos]
        exact div_le_div_of_nonneg_right hH (Real.rpow_nonneg hp₁_pos.le _)
      have h3 : (p₁ : ℝ) ^ (β - γ) ≤ δ / 4 := by
        rw [Real.rpow_def_of_pos hp₁_pos,
          show Real.log (p₁ : ℝ) * (β - γ) = -((γ - β) * Real.log (p₁ : ℝ)) by ring, Real.exp_neg]
        have harg : 4 / δ ≤ (γ - β) * Real.log (p₁ : ℝ) := by
          rw [div_le_iff₀ (mul_pos hγβ_pos hδ_pos)] at hlogp_γβ
          rw [div_le_iff₀ hδ_pos]; linarith
        have hexp : 4 / δ ≤ Real.exp ((γ - β) * Real.log (p₁ : ℝ)) :=
          le_trans harg (by linarith [Real.add_one_le_exp ((γ - β) * Real.log (p₁ : ℝ))])
        rw [inv_eq_one_div]
        have hinv := one_div_le_one_div_of_le (by positivity) hexp
        rwa [one_div_div] at hinv
      exact le_trans (le_trans h1 h2) h3
    linarith
  have hSPS_sum : ∑ q ∈ n.primeFactors.filter
      (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1), (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
    set S_PS := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)
    have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    set K : ℕ := Nat.ceil ((p₁ : ℝ) ^ c₁ / Real.log 2) + 1
    set Sh : ℕ → Finset ℕ := fun k ↦ S_PS.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)
    have hXY_lt : X_Y < 2 ^ K * p₁ := by
      have hK_ge : (p₁ : ℝ) ^ c₁ ≤ (K : ℝ) * Real.log 2 := by
        have h1 : (p₁ : ℝ) ^ c₁ / Real.log 2 ≤ (K : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
        exact (div_le_iff₀ hlog2_pos).mp h1
      have hY_le_2K : Y ≤ (2 : ℝ) ^ K := by
        dsimp only [Y]
        have h2K : (2 : ℝ) ^ K = Real.exp ((K : ℝ) * Real.log 2) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos (by norm_num) K)]
        rw [h2K]
        exact Real.exp_le_exp.mpr hK_ge
      have hY_lt : Y < ((2 ^ K * p₁ : ℕ) : ℝ) := by
        push_cast
        have hp₁_gt1 : (1 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (show 1 < p₁ by omega)
        have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
        nlinarith
      exact_mod_cast lt_of_le_of_lt (Nat.floor_le hY_pos.le) hY_lt
    have hcov : S_PS ⊆ (Finset.range K).biUnion Sh :=
      dyadic_shell_cover_tzs (by omega) fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY, _⟩
        exact ⟨(hq_all q hqn).2.2.1, lt_of_le_of_lt hqXY hXY_lt⟩
    have hshell : ∀ k ∈ Finset.range K,
        ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤
        (2 * C_PS / Real.log (p₁ : ℝ)) *
          ((1 : ℝ) / (Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := fun k _ ↦ by
      set Xk : ℕ := 2 ^ (k + 1) * p₁
      have hXk_ge : p₁ ≤ Xk := Nat.le_mul_of_pos_left p₁ (pow_pos (by decide) _)
      have hSh_sub : Sh k ⊆ n.primeFactors.filter
          (fun q ↦ q ≤ Xk ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS, _, hqlt⟩
        rcases Finset.mem_filter.mp hqS with ⟨hqn, _, hex⟩
        exact Finset.mem_filter.mpr ⟨hqn, le_of_lt hqlt, hex⟩
      have hcard : ((Sh k).card : ℝ) ≤
          C_PS * (Xk : ℝ) / (Real.log (Xk : ℝ) * Real.log (p₁ : ℝ)) :=
        le_trans (by exact_mod_cast Finset.card_le_card hSh_sub)
          (hSel n hodd hperf hPPS_le Xk hXk_ge)
      have hterm : ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤
          ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
        calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
            ≤ ∑ _q ∈ Sh k, (1 : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := Finset.sum_le_sum fun q hq ↦
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hq).2.1)
          _ = ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hlogXk : Real.log (Xk : ℝ) = Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        dsimp only [Xk]; push_cast
        rw [Real.log_mul (pow_ne_zero (k + 1) (by norm_num)) hp₁_pos.ne', Real.log_pow]
        push_cast; ring
      have hden_pos : 0 < Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by positivity
      have halg : (C_PS * (Xk : ℝ) / (Real.log (Xk : ℝ) * Real.log (p₁ : ℝ))) /
            ((2 ^ k * p₁ : ℕ) : ℝ) =
          (2 * C_PS / Real.log (p₁ : ℝ)) *
            ((1 : ℝ) / (Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := by
        rw [hlogXk]
        dsimp only [Xk]; push_cast; rw [pow_succ]
        have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [hp₁_pos.ne', hlogp_pos.ne', h2k_ne, hden_pos.ne']
      calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
          ≤ ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := hterm
        _ ≤ (C_PS * (Xk : ℝ) / (Real.log (Xk : ℝ) * Real.log (p₁ : ℝ))) /
              ((2 ^ k * p₁ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcard (by positivity)
        _ = (2 * C_PS / Real.log (p₁ : ℝ)) *
              ((1 : ℝ) / (Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2)) := halg
    have hK_ratio_le : (Real.log (p₁ : ℝ) + (K : ℝ) * Real.log 2) / Real.log (p₁ : ℝ) ≤
        (p₁ : ℝ) ^ c₁ := by
      have hceil_lt : ((Nat.ceil ((p₁ : ℝ) ^ c₁ / Real.log 2) : ℕ) : ℝ) <
          (p₁ : ℝ) ^ c₁ / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hK_lt : (K : ℝ) < (p₁ : ℝ) ^ c₁ / Real.log 2 + 2 := by
        dsimp only [K]; push_cast; linarith
      have hKlog2 : (K : ℝ) * Real.log 2 ≤ (p₁ : ℝ) ^ c₁ + 2 := by
        have h1 := mul_le_mul_of_nonneg_right hK_lt.le hlog2_pos.le
        have h2 : ((p₁ : ℝ) ^ c₁ / Real.log 2 + 2) * Real.log 2 =
            (p₁ : ℝ) ^ c₁ + 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
        linarith [log_two_lt_one_tzs]
      rw [div_le_iff₀ hlogp_pos]
      nlinarith
    have hlog_ratio_le : Real.log ((Real.log (p₁ : ℝ) + (K : ℝ) * Real.log 2) / Real.log (p₁ : ℝ)) ≤
        c₁ * Real.log (p₁ : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hK_ratio_le
      rw [Real.log_rpow hp₁_pos] at h1
      linarith
    have hinv_log2 : 1 / Real.log 2 ≤ 2 := by
      rw [div_le_iff₀ hlog2_pos]; linarith [half_lt_log_two_tzs]
    calc ∑ q ∈ S_PS, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) :=
          sum_biUnion_le_tzs (Finset.range K) Sh (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
            (fun _ ↦ by positivity)
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * C_PS / Real.log (p₁ : ℝ)) *
              ((1 : ℝ) / (Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2)) :=
          Finset.sum_le_sum hshell
      _ = (2 * C_PS / Real.log (p₁ : ℝ)) *
            ∑ k ∈ Finset.range K,
              (1 : ℝ) / (Real.log (p₁ : ℝ) + ((k + 1 : ℕ) : ℝ) * Real.log 2) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_PS / Real.log (p₁ : ℝ)) *
            ((1 / Real.log 2) *
              Real.log ((Real.log (p₁ : ℝ) + (K : ℝ) * Real.log 2) / Real.log (p₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_inv_arith_prog_log_le hlogp_pos hlog2_pos K) (by positivity)
      _ ≤ (2 * C_PS / Real.log (p₁ : ℝ)) * ((1 / Real.log 2) * (c₁ * Real.log (p₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_ratio_le (by positivity))
            (by positivity)
      _ = (1 / Real.log 2) * (2 * C_PS * c₁) := by field_simp [hlogp_pos.ne']
      _ ≤ 2 * (2 * C_PS * c₁) := mul_le_mul_of_nonneg_right hinv_log2 (by positivity)
      _ ≤ 2 * (2 * C_PS * (δ / (16 * C_PS))) := by
          have := mul_le_mul_of_nonneg_left hc₁_le (show 0 ≤ 4 * C_PS by positivity)
          linarith
      _ = δ / 4 := by field_simp [hCPS_pos.ne']; ring
  have hlo_cov : ∑ q ∈ n.primeFactors.filter (· ≤ X_Y), (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ H, (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1),
        (1 : ℝ) / (q : ℝ)) := by
    set S_PS := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ ∃ r ∈ PS, r ∣ n.factorization q + 1)
    have hsub : n.primeFactors.filter (· ≤ X_Y) ⊆ H ∪ S_PS := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY⟩
      by_cases hex : ∃ r ∈ PS, r ∣ n.factorization q + 1
      · exact Finset.mem_union_right H (Finset.mem_filter.mpr ⟨hqn, hqXY, hex⟩)
      · push Not at hex
        exact Finset.mem_union_left S_PS (Finset.mem_filter.mpr ⟨hqn, hex⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hsub
      fun _ _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter (s₁ := H) (s₂ := S_PS) (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hnn : 0 ≤ ∑ q ∈ H ∩ S_PS, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hpred : 1 / ((p₁ : ℝ) - 1) ≤ δ / 4 := by
    have h1 : Real.log (p₁ : ℝ) ≤ (p₁ : ℝ) - 1 := Real.log_le_sub_one_of_pos hp₁_pos
    have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 1 / Real.log (p₁ : ℝ) := one_div_le_one_div_of_le hlogp_pos h1
    rw [div_le_iff₀ hδ_pos] at hlogp_17
    have h3 : 1 / Real.log (p₁ : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hlogp_pos (by norm_num)]; linarith
    exact le_trans h2 h3
  set Shi : Finset ℕ := n.primeFactors.filter (fun q ↦ ¬ q ≤ X_Y)
  have hsplit_n := (Finset.sum_filter_add_sum_filter_not n.primeFactors (· ≤ X_Y)
    (fun q ↦ (1 : ℝ) / (q : ℝ))).symm
  have hShi_gt : δ < ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ) := by
    have hγδ : Real.log γ + δ = Real.log 2 - δ := by dsimp only [δ]; ring
    linarith
  have hShi_le : ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ) ≤ (Shi.card : ℝ) / Y := by
    calc ∑ q ∈ Shi, (1 : ℝ) / (q : ℝ)
        ≤ ∑ _q ∈ Shi, (1 : ℝ) / Y := Finset.sum_le_sum fun q hq ↦
          one_div_le_one_div_of_le hY_pos
            (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
      _ = (Shi.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hShi_card_gt : δ * Y < (Shi.card : ℝ) := by
    have h := lt_of_lt_of_le hShi_gt hShi_le
    rwa [lt_div_iff₀ hY_pos] at h
  have hp1_c1_eq : (p₁ : ℝ) ^ c₁ = (p₁ : ℝ) ^ c₀ * (p₁ : ℝ) ^ c₀ := by
    rw [← Real.rpow_add hp₁_pos]; congr 1; dsimp only [c₀]; ring
  have hdiff_ge_c0 : (p₁ : ℝ) ^ c₀ ≤ (p₁ : ℝ) ^ c₁ - (p₁ : ℝ) ^ c₀ := by
    rw [hp1_c1_eq]; nlinarith
  have hδY_ge : Real.exp ((p₁ : ℝ) ^ c₀) ≤ δ * Y := by
    have hexp_ge : 1 / δ ≤ Real.exp ((p₁ : ℝ) ^ c₁ - (p₁ : ℝ) ^ c₀) :=
      le_trans (le_trans hp1_c0_ge_invδ hdiff_ge_c0)
        (by linarith [Real.add_one_le_exp ((p₁ : ℝ) ^ c₁ - (p₁ : ℝ) ^ c₀)])
    have h1 : 1 ≤ δ * Real.exp ((p₁ : ℝ) ^ c₁ - (p₁ : ℝ) ^ c₀) := by
      have h := mul_le_mul_of_nonneg_left hexp_ge hδ_pos.le
      rwa [mul_one_div_cancel hδ_pos.ne'] at h
    have hY_eq : Y = Real.exp ((p₁ : ℝ) ^ c₀) * Real.exp ((p₁ : ℝ) ^ c₁ - (p₁ : ℝ) ^ c₀) := by
      dsimp only [Y]; rw [← Real.exp_add, add_sub_cancel]
    rw [hY_eq]
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos ((p₁ : ℝ) ^ c₀)).le
    linarith
  have hShi_ne : Shi.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Shi.card : ℝ) := lt_trans (mul_pos hδ_pos hY_pos) hShi_card_gt
    exact_mod_cast hpos)
  obtain ⟨q₀, hq₀⟩ := hShi_ne
  have hP1_gt : Real.exp ((p₁ : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) := by
    have hexp_lt_Y : Real.exp ((p₁ : ℝ) ^ c₀) < Y := by
      dsimp only [Y]; exact Real.exp_lt_exp.mpr (by linarith)
    have hY_lt_q₀ : Y < (q₀ : ℝ) := Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq₀).2)
    have hq₀_le : (q₀ : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
      exact_mod_cast (hq_all q₀ (Finset.mem_filter.mp hq₀).1).2.2.2
    linarith
  have hω_gt : Real.exp ((p₁ : ℝ) ^ c₀) < (omega n : ℝ) := by
    have hle : (Shi.card : ℝ) ≤ (omega n : ℝ) := by
      unfold omega; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  have hloglog_gt : (p₁ : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ)) := by
    have hlog_gt : Real.exp ((p₁ : ℝ) ^ c₀) < Real.log (n : ℝ) :=
      lt_of_lt_of_le hω_gt (omega_le_log_n_of_opn_tzs hodd hperf)
    have h := Real.log_lt_log (Real.exp_pos ((p₁ : ℝ) ^ c₀)) hlog_gt
    rwa [Real.log_exp] at h
  exact ⟨hP1_gt, hω_gt, hloglog_gt⟩

private theorem mul_log_rpow_lt_rpow_tzs {C A c₀ x : ℝ} (hC : 0 < C) (hA : 0 < A) (hc₀ : 0 < c₀)
    (hx : 0 < x) (hlog : C / (c₀ / (A + 1)) ^ (A + 1) < Real.log x) :
    C * (Real.log x) ^ A < x ^ c₀ := by
  set u : ℝ := Real.log x
  set D : ℝ := (c₀ / (A + 1)) ^ (A + 1)
  have hA1_pos : 0 < A + 1 := by linarith
  have hD_pos : 0 < D := Real.rpow_pos_of_pos (div_pos hc₀ hA1_pos) (A + 1)
  have hu_pos : 0 < u := lt_trans (div_pos hC hD_pos) hlog
  have hC_lt : C < D * u := by linarith [(div_lt_iff₀ hD_pos).mp hlog]
  have hstep1 : C * u ^ A < ((c₀ / (A + 1)) * u) ^ (A + 1) := by
    calc C * u ^ A < (D * u) * u ^ A := mul_lt_mul_of_pos_right hC_lt (Real.rpow_pos_of_pos hu_pos A)
      _ = D * (u ^ A * u ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = D * u ^ (A + 1) := by rw [← Real.rpow_add hu_pos]
      _ = ((c₀ / (A + 1)) * u) ^ (A + 1) := by
          dsimp only [D]; rw [Real.mul_rpow (div_pos hc₀ hA1_pos).le hu_pos.le]
  have hstep2 : ((c₀ / (A + 1)) * u) ^ (A + 1) ≤ Real.exp (c₀ * u) := by
    set t : ℝ := (c₀ / (A + 1)) * u
    have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
    have hpow := Real.rpow_le_rpow ht_nn (by linarith [Real.add_one_le_exp t] : t ≤ Real.exp t)
      hA1_pos.le
    have hexp_eq : (Real.exp t) ^ (A + 1) = Real.exp (c₀ * u) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos t), Real.log_exp]
      congr 1; dsimp only [t]; field_simp [hA1_pos.ne']
    rwa [hexp_eq] at hpow
  have hxc0 : x ^ c₀ = Real.exp (c₀ * u) := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
  linarith

/-- **[Block 3 — T3 (Unconditional Stretched-Exponential Growth & Quasi-Polynomial Finiteness for Bounded-`m`-Exponent OPNs, UNBOUNDED `P.α`)]**:
For EVERY `K ≥ 1`:
1. Unconditional stretched-exponential lower bounds `exp(p₁^{c₀}) < P₁(n), ω(n)` and
   `p₁^{c₀} < log (log n)` for ALL bounded-`m`-exponent OPNs with unbounded `P.α`;
2. For ALL `C > 0` and `A > 0`, unconditional finiteness of ALL quasi-polynomial-spread
   (`P₁(n) ≤ exp(C (log p₁)^A)`) AND quasi-polynomial-`ω` (`ω(n) ≤ exp(C (log p₁)^A)`)
   bounded-`m`-exponent OPNs. -/
theorem unconditional_bounded_m_exp_stretched_exp_and_quasipoly_finite
    (K : ℕ) (_hK : 1 ≤ K) :
    (∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) →
        Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
        Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
        (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ))) ∧
    (∀ {C A : ℝ}, 0 < C → 0 < A →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) ∧
        (nthLargestPrimeFactor n 1 : ℝ) ≤
          Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite ∧
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
        (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) ∧
        (omega n : ℝ) ≤
          Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A)}.Finite) := by
  obtain ⟨P₀, c₀, hc₀_pos, hSN⟩ :=
    unconditional_smooth_super_norton_stretched_exp (psUpTo K) (psUpTo_prime_odd K)
      (by norm_num : (0 : ℝ) < 2)
  have hmain : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      P₀ ≤ n.minFac → (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) →
      Real.exp ((n.minFac : ℝ) ^ c₀) < (nthLargestPrimeFactor n 1 : ℝ) ∧
      Real.exp ((n.minFac : ℝ) ^ c₀) < (omega n : ℝ) ∧
      (n.minFac : ℝ) ^ c₀ < Real.log (Real.log (n : ℝ)) := by
    intro n hodd hperf P hP₀ hbdd
    have hcard : ((n.primeFactors.filter
        (fun q ↦ ∀ r ∈ psUpTo K, ¬ (r ∣ n.factorization q + 1))).card : ℝ) ≤
        (n.minFac : ℝ) ^ (0 : ℝ) := by
      have hle := Finset.card_le_card (card_non_psUpTo_le_one_of_bounded_m_exp_tzs P hbdd)
      rw [Finset.card_singleton] at hle
      rw [Real.rpow_zero]
      exact_mod_cast hle
    exact hSN n hodd hperf hP₀ hcard
  refine ⟨⟨P₀, c₀, hc₀_pos, hmain⟩, fun {C A} hC hA ↦ ?_⟩
  set L_thr : ℝ := C / (c₀ / (A + 1)) ^ (A + 1)
  set B : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L_thr))
  set M : ℕ := Nat.floor (Real.exp (C * (Real.log (B : ℝ)) ^ A))
  have hB3 : 3 ≤ B := le_trans (le_max_left 3 P₀) (le_max_left _ _)
  have hmf_bound : ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
      (∀ q ∈ P.m.primeFactors, P.m.factorization q ≤ K) →
      B < n.minFac →
      Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A) < (nthLargestPrimeFactor n 1 : ℝ) ∧
      Real.exp (C * (Real.log (n.minFac : ℝ)) ^ A) < (omega n : ℝ) := by
    intro n hodd hperf P hbdd hgt
    have hP₀_le : P₀ ≤ n.minFac := le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
    have hB_ge : ((Nat.ceil (Real.exp L_thr) : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast le_max_right (max 3 P₀) (Nat.ceil (Real.exp L_thr))
    have hexp_lt : Real.exp L_thr < (n.minFac : ℝ) :=
      lt_of_le_of_lt (le_trans (Nat.le_ceil _) hB_ge) (by exact_mod_cast hgt)
    have hlog_gt : L_thr < Real.log (n.minFac : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos L_thr) hexp_lt
      rwa [Real.log_exp] at h
    have hlt := mul_log_rpow_lt_rpow_tzs hC hA hc₀_pos
      (Nat.cast_pos.mpr (by omega)) hlog_gt
    have hexp_cmp := Real.exp_lt_exp.mpr hlt
    obtain ⟨hP1, hω, _⟩ := hmain n hodd hperf P hP₀_le hbdd
    exact ⟨lt_trans hexp_cmp hP1, lt_trans hexp_cmp hω⟩
  constructor
  · refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, P, hbdd, hP1_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨hmf3, _, hq_all, _⟩ := opn_facts_and_abundancy_tzs hodd hperf
    have hmf_le : n.minFac ≤ B := by
      by_contra hgt; push Not at hgt
      linarith [(hmf_bound n hodd hperf P hbdd hgt).1]
    have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmf_le)
    have hlog_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega))
    have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M := by
      refine Nat.le_floor (le_trans hP1_ub (Real.exp_le_exp.mpr ?_))
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_nn hlog_le hA.le) hC.le
    have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
      Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2 hP1_le_M⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact hcard
  · refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
    rcases hn with ⟨hodd, hperf, P, hbdd, hω_ub⟩
    refine ⟨hodd, hperf, ?_⟩
    obtain ⟨hmf3, _, _, _⟩ := opn_facts_and_abundancy_tzs hodd hperf
    have hmf_le : n.minFac ≤ B := by
      by_contra hgt; push Not at hgt
      linarith [(hmf_bound n hodd hperf P hbdd hgt).2]
    have hlog_le : Real.log (n.minFac : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hmf_le)
    have hlog_nn : 0 ≤ Real.log (n.minFac : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n.minFac by omega))
    exact Nat.le_floor (le_trans hω_ub (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlog_nn hlog_le hA.le) hC.le)))

/-! ### Block 4 — General-`E` Unconditional Regime II Euler-Prime Wall & Anti-Spoof -/

private theorem geom_sum_quarter_le_tzs (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  have htele : (3 / 4 : ℝ) * ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k = 1 - (1 / 4 : ℝ) ^ K := by
    induction K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  linarith

/-- **[Block 4 — T1 (100% Unconditional General-`E` Regime II Euler-Prime Wall)]**:
For EVERY minimal `m`-exponent `E ≥ 1`, using the odd prime `r := (2 * E + 1).minFac`,
`opn_odd_prime_dvd_exp_succ_selberg_card_le`, and `opn_global_sub_super_two_dichotomy`, there exist
unconditional constants `P₀ : ℕ` and `c_E > 0` such that every Regime II odd perfect number with
`P₀ ≤ n.minFac` and `∀ q ∈ P.m.primeFactors, E ≤ P.m.factorization q` satisfies
`c_E * (n.minFac) ^ (2 * E) * (log n.minFac)² ≤ P.p ≤ nthLargestPrimeFactor n 1`. -/
theorem opn_regime_two_min_exp_euler_prime_unconditional (E : ℕ) (hE : 1 ≤ E) :
    ∃ P₀ : ℕ, ∃ c_E : ℝ, 0 < c_E ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P₀ ≤ n.minFac →
        (2 : ℚ) < (∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) →
        (∀ q ∈ P.m.primeFactors, E ≤ P.m.factorization q) →
        c_E * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ 2 ≤ (P.p : ℝ) ∧
        c_E * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ 2 ≤
          (nthLargestPrimeFactor n 1 : ℝ) := by
  set r : ℕ := (2 * E + 1).minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ 2 * E + 1 := Nat.minFac_dvd (2 * E + 1)
  have hr_odd : Odd r := Odd.of_dvd_nat ⟨E, by ring⟩ hr_dvd
  have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  obtain ⟨P₁, C_r, hCr_pos, hSel⟩ := opn_odd_prime_dvd_exp_succ_selberg_card_le hr hr3
  set P₀ : ℕ := max 5 P₁
  set c_E : ℝ := 1 / (2 * ((8 / 3 : ℝ) * C_r + 1 / 2))
  have hcE_pos : 0 < c_E := by positivity
  refine ⟨P₀, c_E, hcE_pos, fun n hodd hperf P hP₀ hRegII hminE ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hp₁5 : 5 ≤ p₁ := le_trans (le_max_left 5 P₁) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega))
  obtain ⟨_, hp₁_odd, hq_all, _⟩ := opn_facts_and_abundancy_tzs hodd hperf
  have hrec_q : (1 : ℚ) / ((P.p : ℚ) + 1) <
      ∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) :=
    ((opn_global_sub_super_two_dichotomy n P).2.2 hRegII).1
  have hrec_r : (1 : ℝ) / ((P.p : ℝ) + 1) <
      ∑ q ∈ P.m.primeFactors, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) := by
    have hcast : (((1 : ℚ) / ((P.p : ℚ) + 1) : ℚ) : ℝ) <
        (((∑ q ∈ P.m.primeFactors, (1 : ℚ) / (q : ℚ) ^ (2 * P.m.factorization q + 1) : ℚ) : ℝ)) :=
      Rat.cast_lt.mpr hrec_q
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_sum,
      Rat.cast_pow] using hcast
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hpf_m_sub : P.m.primeFactors ⊆ n.primeFactors := fun q hq ↦ by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_n : q ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by decide : 2 ≠ 0)) _
    exact (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨hq_pr, hq_dvd_n⟩
  have hp_mem_n : P.p ∈ n.primeFactors := by
    have hα1 : 1 ≤ P.α := by have := P.hα4; omega
    have hp_dvd : P.p ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
    exact (Nat.mem_primeFactors_of_ne_zero hperf.2.ne').mpr ⟨P.hp_prime, hp_dvd⟩
  have hfact_m : ∀ q ∈ P.m.primeFactors, n.factorization q = 2 * P.m.factorization q := fun q hq ↦ by
    have hq_ne_p : q ≠ P.p := fun heq ↦ P.hp_prime.not_dvd_one
      (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (heq ▸ Nat.dvd_of_mem_primeFactors hq))
    have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
      congrArg (fun x ↦ x.factorization q) P.hn_eq
    rw [h1, Nat.factorization_mul hpα_ne hm2_ne, add_apply, P.hp_prime.factorization_pow,
      Finsupp.single_eq_of_ne hq_ne_p, zero_add, Nat.factorization_pow, smul_apply, smul_eq_mul]
  set A : Finset ℕ := P.m.primeFactors.filter (fun q ↦ P.m.factorization q = E)
  set B : Finset ℕ := P.m.primeFactors.filter (fun q ↦ ¬ P.m.factorization q = E)
  have hsplit_AB : ∑ q ∈ P.m.primeFactors, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) =
      (∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1)) +
      (∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P.m.primeFactors (fun q ↦ P.m.factorization q = E)]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  have hB_ub : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) ≤
      (1 / 2 : ℝ) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by
    have hB_factor : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) ≤
        (1 / (p₁ : ℝ) ^ (2 * E)) * ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqm, hneE⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hqm
      have hq_geE : E ≤ P.m.factorization q := hminE q hqm
      have hq_geE1 : E + 1 ≤ P.m.factorization q := by omega
      have hp₁_le_q : p₁ ≤ q := (hq_all q (hpf_m_sub hqm)).2.2.1
      have hpow_nat : p₁ ^ (2 * E) * q ^ 3 ≤ q ^ (2 * P.m.factorization q + 1) := by
        calc p₁ ^ (2 * E) * q ^ 3
            ≤ q ^ (2 * E) * q ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp₁_le_q (2 * E))
          _ = q ^ (2 * E + 3) := (pow_add q (2 * E) 3).symm
          _ ≤ q ^ (2 * P.m.factorization q + 1) := Nat.pow_le_pow_right hq_pr.pos (by omega)
      have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pr.pos
      rw [one_div_mul_one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpow_nat)
    have htele_q := odd_cube_inv_telescoping_bound hp₁_odd (show 3 ≤ p₁ by omega) (S := B) fun q hq ↦ by
      have hqn := hpf_m_sub (Finset.mem_filter.mp hq).1
      exact ⟨(hq_all q hqn).2.1, (hq_all q hqn).2.2.1⟩
    have htele_r : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 3 < ((p₁ : ℝ) + 4) / (4 * (p₁ : ℝ) ^ 3) := by
      have hc : ((∑ q ∈ B, (1 : ℚ) / (q : ℚ) ^ 3 : ℚ) : ℝ) <
          ((((p₁ : ℚ) + 4) / (4 * (p₁ : ℚ) ^ 3) : ℚ) : ℝ) := Rat.cast_lt.mpr htele_q
      simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] using hc
    have htele_half : ((p₁ : ℝ) + 4) / (4 * (p₁ : ℝ) ^ 3) ≤ 1 / (2 * (p₁ : ℝ) ^ 2) := by
      have hp₁5R : (5 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hp₁5
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hlog_le_p₁ : (Real.log (p₁ : ℝ)) ^ 2 ≤ (p₁ : ℝ) ^ 2 :=
      pow_le_pow_left₀ hlogp₁_pos.le (by linarith [Real.log_le_sub_one_of_pos hp₁_pos]) 2
    have hstep1 : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) ≤
        1 / (2 * (p₁ : ℝ) ^ (2 * E + 2)) := by
      calc _ ≤ (1 / (p₁ : ℝ) ^ (2 * E)) * (1 / (2 * (p₁ : ℝ) ^ 2)) :=
            le_trans hB_factor
              (mul_le_mul_of_nonneg_left (le_trans htele_r.le htele_half) (by positivity))
        _ = 1 / (2 * (p₁ : ℝ) ^ (2 * E + 2)) := by rw [pow_add]; ring
    have hstep2 : 1 / (2 * (p₁ : ℝ) ^ (2 * E + 2)) ≤
        (1 / 2 : ℝ) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_le_p₁ (pow_nonneg hp₁_pos.le (2 * E))
      rw [← pow_add] at hmul
      linarith
    exact le_trans hstep1 hstep2
  have hA_ub : ∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1) ≤
      ((8 / 3 : ℝ) * C_r) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by
    set K : ℕ := n + 1
    set Sh : ℕ → Finset ℕ := fun k ↦ A.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)
    have hcov : A ⊆ (Finset.range K).biUnion Sh :=
      dyadic_shell_cover_tzs (by omega) fun q hq ↦ by
        have hqm := (Finset.mem_filter.mp hq).1
        have hqn := hpf_m_sub hqm
        have hq_le_n : q ≤ n := Nat.le_of_dvd hperf.2 (Nat.dvd_of_mem_primeFactors hqn)
        have hlt2K : n < 2 ^ K := lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
        have h2K_le : 2 ^ K ≤ 2 ^ K * p₁ := Nat.le_mul_of_pos_right _ (by omega)
        exact ⟨(hq_all q hqn).2.2.1, lt_of_le_of_lt hq_le_n (lt_of_lt_of_le hlt2K h2K_le)⟩
    have hshell : ∀ k ∈ Finset.range K,
        ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1) ≤
        (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k := fun k _ ↦ by
      set Xk : ℕ := 2 ^ (k + 1) * p₁
      have hXk_ge : p₁ ≤ Xk := Nat.le_mul_of_pos_left p₁ (pow_pos (by decide) _)
      have hSh_sub : Sh k ⊆ n.primeFactors.filter (fun q ↦ q ≤ Xk ∧ r ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqA, _, hqlt⟩
        rcases Finset.mem_filter.mp hqA with ⟨hqm, hfmE⟩
        exact Finset.mem_filter.mpr
          ⟨hpf_m_sub hqm, le_of_lt hqlt, by rw [hfact_m q hqm, hfmE]; exact hr_dvd⟩
      have hcard : ((Sh k).card : ℝ) ≤ C_r * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hSh_sub)
          (hSel n hodd hperf (le_trans (le_max_right 5 P₁) hP₀) Xk hXk_ge)
      have hterm : ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1) ≤
          ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) := by
        calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1)
            ≤ ∑ _q ∈ Sh k, (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) := Finset.sum_le_sum fun q hq ↦
              one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hq).2.1) _)
          _ = ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hpow_le : (4 : ℝ) ^ k ≤ ((2 : ℝ) ^ k) ^ (2 * E) := by
        have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        rw [h4]
        exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by omega)
      have hinv_le : (1 : ℝ) / ((2 : ℝ) ^ k) ^ (2 * E) ≤ (1 / 4 : ℝ) ^ k := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) hpow_le
      have halg : (C_r * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) *
            (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) =
          (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) *
            (1 / ((2 : ℝ) ^ k) ^ (2 * E)) := by
        dsimp only [Xk]
        push_cast
        have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        rw [mul_pow, pow_succ, pow_succ ((2 : ℝ) ^ k), pow_succ (p₁ : ℝ)]
        field_simp [hp₁_pos.ne', hlogp₁_pos.ne', h2k_ne]
      calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1)
          ≤ ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) := hterm
        _ ≤ (C_r * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) *
              (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ (2 * E + 1)) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) *
              (1 / ((2 : ℝ) ^ k) ^ (2 * E)) := halg
        _ ≤ (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
    calc ∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1)
        ≤ ∑ q ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ (2 * E + 1) :=
          sum_biUnion_le_tzs (Finset.range K) Sh (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ (2 * E + 1))
            (fun _ ↦ by positivity)
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum hshell
      _ = (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) *
            ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C_r / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (geom_sum_quarter_le_tzs K) (by positivity)
      _ = ((8 / 3 : ℝ) * C_r) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by ring
  have hcomb : (1 : ℝ) / ((P.p : ℝ) + 1) <
      ((8 / 3 : ℝ) * C_r + 1 / 2) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by
    have hadd : ((8 / 3 : ℝ) * C_r) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) +
        (1 / 2 : ℝ) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) =
        ((8 / 3 : ℝ) * C_r + 1 / 2) / ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) := by ring
    linarith
  have hp5 : (5 : ℝ) ≤ (P.p : ℝ) := by
    have : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    exact_mod_cast this
  have hPp_lb : c_E * (p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2 ≤ (P.p : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hcomb
    have h2p : (P.p : ℝ) + 1 ≤ 2 * (P.p : ℝ) := by linarith
    have hmul : (p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2 ≤
        (2 * ((8 / 3 : ℝ) * C_r + 1 / 2)) * (P.p : ℝ) := by nlinarith
    have hcE_eq : c_E * (p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2 =
        ((p₁ : ℝ) ^ (2 * E) * (Real.log (p₁ : ℝ)) ^ 2) / (2 * ((8 / 3 : ℝ) * C_r + 1 / 2)) := by
      dsimp only [c_E]; ring
    rw [hcE_eq, div_le_iff₀ (by positivity)]; linarith
  have hPp_le_P1 : (P.p : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
    exact_mod_cast le_nthLargestPrimeFactor_one_of_mem hp_mem_n
  exact ⟨hPp_lb, le_trans hPp_lb hPp_le_P1⟩

/-- **[Block 4 — T2 (100% Unconditional General-`E` Regime II Finiteness for All `γ < 2`)]**:
For EVERY `E ≥ 1`, `C > 0`, and `γ < 2`, the set of Regime II odd perfect numbers with minimal
`m`-exponent `≥ E` and `P₁(n) ≤ C * (n.minFac)^(2*E) * (log n.minFac)^γ` is unconditionally
finite (ZERO GRH, ZERO `abc`). -/
theorem finite_regime_two_min_exp_sub_log_sq_unconditional
    (E : ℕ) (hE : 1 ≤ E) {C γ : ℝ} (hC : 0 < C) (hγ : γ < 2) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      (2 : ℚ) < (∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) ∧
      (∀ q ∈ P.m.primeFactors, E ≤ P.m.factorization q) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        C * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ γ}.Finite := by
  obtain ⟨P₀, c_E, hcE_pos, hReg2⟩ := opn_regime_two_min_exp_euler_prime_unconditional E hE
  have h2γ : 0 < 2 - γ := by linarith
  set L₀ : ℝ := (C / c_E) ^ (1 / (2 - γ)) + 1
  set B : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L₀))
  set M : ℕ := Nat.ceil (C * (B : ℝ) ^ (2 * E) * max 1 ((Real.log (B : ℝ)) ^ γ))
  refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, P, hRegII, hminE, hP1_ub⟩
  refine ⟨hodd, hperf, ?_⟩
  obtain ⟨hmf3, _, hq_all, _⟩ := opn_facts_and_abundancy_tzs hodd hperf
  have hmf_le_B : n.minFac ≤ B := by
    by_contra hgt
    push Not at hgt
    have hP₀_le : P₀ ≤ n.minFac := le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
    have hP1_lb := (hReg2 n hodd hperf P hP₀_le hRegII hminE).2
    have hp₁_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n.minFac : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < n.minFac by omega))
    have hB_ge : ((Nat.ceil (Real.exp L₀) : ℕ) : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast le_max_right (max 3 P₀) (Nat.ceil (Real.exp L₀))
    have hB_lt : (B : ℝ) < (n.minFac : ℝ) := by exact_mod_cast hgt
    have hexp_lt : Real.exp L₀ < (n.minFac : ℝ) :=
      lt_of_le_of_lt (le_trans (Nat.le_ceil _) hB_ge) hB_lt
    have hL₀_lt : L₀ < Real.log (n.minFac : ℝ) := by
      have h := Real.log_lt_log (Real.exp_pos L₀) hexp_lt
      rwa [Real.log_exp] at h
    have hineq : c_E * (Real.log (n.minFac : ℝ)) ^ 2 ≤ C * (Real.log (n.minFac : ℝ)) ^ γ := by
      have h1 : c_E * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ 2 ≤
          C * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ γ := le_trans hP1_lb hP1_ub
      have h2 : (c_E * (Real.log (n.minFac : ℝ)) ^ 2) * (n.minFac : ℝ) ^ (2 * E) ≤
          (C * (Real.log (n.minFac : ℝ)) ^ γ) * (n.minFac : ℝ) ^ (2 * E) := by linarith
      exact le_of_mul_le_mul_right h2 (pow_pos hp₁_pos (2 * E))
    have hrpow_sub : (Real.log (n.minFac : ℝ)) ^ (2 - γ) ≤ C / c_E := by
      rw [Real.rpow_sub hlog_pos, Real.rpow_two,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos γ) hcE_pos]
      linarith
    have hlog_le : Real.log (n.minFac : ℝ) ≤ (C / c_E) ^ (1 / (2 - γ)) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hlog_pos.le _) hrpow_sub (one_div_pos.mpr h2γ).le
      rwa [← Real.rpow_mul hlog_pos.le, mul_one_div_cancel h2γ.ne', Real.rpow_one] at h
    dsimp only [L₀] at hL₀_lt
    linarith
  have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M := by
    have hlog_ge1 : 1 ≤ Real.log (n.minFac : ℝ) :=
      le_trans one_lt_log_three_tzs.le (Real.log_le_log (by norm_num) (by exact_mod_cast hmf3))
    have hlog_le_B : Real.log (n.minFac : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n.minFac by omega)) (by exact_mod_cast hmf_le_B)
    have hrpow_le : (Real.log (n.minFac : ℝ)) ^ γ ≤ max 1 ((Real.log (B : ℝ)) ^ γ) := by
      by_cases hγ0 : 0 ≤ γ
      · exact le_trans (Real.rpow_le_rpow (by linarith) hlog_le_B hγ0) (le_max_right _ _)
      · push Not at hγ0
        exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hlog_ge1 hγ0.le) (le_max_left _ _)
    have hpow_le : (n.minFac : ℝ) ^ (2 * E) ≤ (B : ℝ) ^ (2 * E) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmf_le_B) (2 * E)
    have hP1_R : (nthLargestPrimeFactor n 1 : ℝ) ≤
        C * (B : ℝ) ^ (2 * E) * max 1 ((Real.log (B : ℝ)) ^ γ) := by
      calc (nthLargestPrimeFactor n 1 : ℝ)
          ≤ C * (n.minFac : ℝ) ^ (2 * E) * (Real.log (n.minFac : ℝ)) ^ γ := hP1_ub
        _ ≤ C * (B : ℝ) ^ (2 * E) * max 1 ((Real.log (B : ℝ)) ^ γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hC.le) hrpow_le
              (Real.rpow_nonneg (by linarith) _) (by positivity)
    exact Nat.le_of_lt_succ (by
      have hceil : C * (B : ℝ) ^ (2 * E) * max 1 ((Real.log (B : ℝ)) ^ γ) ≤ (M : ℝ) := Nat.le_ceil _
      have hle : (nthLargestPrimeFactor n 1 : ℝ) ≤ (M : ℝ) := le_trans hP1_R hceil
      have hnat : nthLargestPrimeFactor n 1 ≤ M := by exact_mod_cast hle
      omega)
  have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
    Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2 hP1_le_M⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact hcard

/-- **[Block 4 — T3 (Pure-`ℕ` Anti-Spoof Certification on Descartes' Spoof `198585576189`)]**:
Verifies on `descartesSpoofNat = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61` that:
`minFac = 3`, `omega = 6`, `P₁ = 61`, `psUpTo 1 = {3}`, `5` of its `6` prime factors satisfy
`3 ∣ v_q + 1`, exactly `1` prime factor (`61`) avoids `psUpTo 1`, `19² · 61 = 22021` is composite,
and `¬ Nat.Perfect descartesSpoofNat`. -/
theorem descartesSpoof_two_zone_selberg_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    descartesSpoofNat.minFac = 3 ∧
    omega descartesSpoofNat = 6 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    psUpTo 1 = {3} ∧
    (descartesSpoofNat.primeFactors.filter
      (fun q ↦ 3 ∣ descartesSpoofNat.factorization q + 1)).card = 5 ∧
    (descartesSpoofNat.primeFactors.filter
      (fun q ↦ ∀ r ∈ psUpTo 1, ¬ (r ∣ descartesSpoofNat.factorization q + 1))).card = 1 ∧
    19 ^ 2 * 61 = 22021 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect descartesSpoofNat := by
  obtain ⟨hNeq, _, hmf, hω, hP1, h5, hnotperf⟩ := descartesSpoof_selberg_super_norton_anti_spoof
  have hps1 : psUpTo 1 = {3} := by
    have hm3 : (3 : ℕ).minFac = 3 := (by norm_num : Nat.Prime 3).minFac_eq
    ext r
    simp only [psUpTo, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
      have hj : j = 1 := by omega
      subst hj; exact hm3
    · rintro rfl
      exact ⟨1, ⟨le_rfl, le_rfl⟩, hm3⟩
  have hnon1 : (descartesSpoofNat.primeFactors.filter
      (fun q ↦ ∀ r ∈ psUpTo 1, ¬ (r ∣ descartesSpoofNat.factorization q + 1))).card = 1 := by
    have hrew : descartesSpoofNat.primeFactors.filter
          (fun q ↦ ∀ r ∈ psUpTo 1, ¬ (r ∣ descartesSpoofNat.factorization q + 1)) =
        descartesSpoofNat.primeFactors.filter
          (fun q ↦ ¬ (3 ∣ descartesSpoofNat.factorization q + 1)) := by
      ext q
      simp only [hps1, Finset.mem_filter, Finset.mem_singleton, forall_eq]
    rw [hrew]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := descartesSpoofNat.primeFactors)
      (p := fun q ↦ 3 ∣ descartesSpoofNat.factorization q + 1)
    unfold omega at hω
    omega
  have hnotpr22021 : ¬ Nat.Prime 22021 := by
    intro hp
    have hdvd : 19 ∣ 22021 := ⟨19 * 61, by norm_num⟩
    rcases hp.eq_one_or_self_of_dvd 19 hdvd with h1 | h2 <;> omega
  exact ⟨hNeq, hmf, hω, hP1, hps1, h5, hnon1, by norm_num, hnotpr22021, hnotperf⟩

end Strategy.Proofs
