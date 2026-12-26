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
public import Strategy.Proofs.RestrainedBigOmega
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
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.CyclotomicResidueDensity
import Strategy.Proofs.ExplicitMertensNortonAndMod3Quartic
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SubTwoTotientSylvesterGapAndExponentBarrier
import Strategy.Proofs.SuperNortonPastenCoupling
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Unconditional Pure-Finset Selberg Upper-Bound Sieve & Super-Norton Breakthrough

100% unconditional, pure-Mathlib `v4.37.0` formalization (ZERO GRH, ZERO `abc`, ZERO `MeasureTheory`,
ZERO `Complex`, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO new global `instance`):

1. **Block 1 (`crt_forbidden_count_approx`)**: pure-`ℕ` Chinese Remainder Theorem residue-count
   approximation on `Finset.Icc 1 X` via `Nat.modEq_and_modEq_iff_modEq_mul`.
2. **Block 2 (`muSf`, `selberg_sieve_upper_bound`)**: self-contained pure-Finset Selberg
   upper-bound sieve with squarefree Möbius inversion, diagonalization `= 1 / L(z)`, and
   3-line weight bound `|λ_d| ≤ 1`.
3. **Block 3 (`selberg_L_rankin_lower_bound`, `mertens_second_lower`, `mertens_mod3_one_lower`)**:
   integral-free Rankin lower bound on `L(z)` at `r = 3` and explicit lower Mertens theorems
   (full and `p ≡ 1 (mod 3)`).
4. **Block 4 (`opn_three_dvd_exp_succ_selberg_card_le`)**: unconditional Selberg sieve upper bound
   `#{q ∣ n : q ≤ X ∧ 3 ∣ v_q(n) + 1} ≤ C₃ X / (log p₁)²` for all OPNs with `p₁ ≥ P₀` and `X ≥ p₁`.
5. **Block 5 (`opn_regime_two_super_quadratic_unconditional`,
   `finite_regime_two_opn_sub_log_sq_unconditional`, `unconditional_super_norton_K1_superpoly`,
   `descartesSpoof_selberg_super_norton_anti_spoof`)**: unconditional super-quadratic Regime II
   spread breaking `D = 2` (`c₀ p₁² (log p₁)² ≤ P.p ≤ P₁(n)`), finiteness for `γ < 2`,
   unconditional super-polynomial `K = 1` Super-Norton (`exp(c₀ (log p₁)²) < P₁(n), ω(n)` for
   all `β < 2`), and Descartes anti-spoof verification.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Elementary Real/Exponential Bounds & Squarefree Product Helpers -/

private theorem exp_sub_one_le_two_mul_uss {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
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

private theorem one_lt_log_three_uss : (1 : ℝ) < Real.log 3 := by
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

private theorem half_lt_log_two_uss : (1 / 2 : ℝ) < Real.log 2 := by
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

private theorem prime_prod_pos_uss {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    0 < ∏ ℓ ∈ S, ℓ :=
  Finset.prod_pos fun ℓ hℓ ↦ (hS ℓ hℓ).pos

private theorem coprime_prime_prod_of_notMem_uss {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ ℓ ∈ S, ℓ.Prime) (hnot : p ∉ S) :
    Nat.Coprime p (∏ ℓ ∈ S, ℓ) :=
  Nat.Coprime.prod_right fun ℓ hℓ ↦
    (Nat.coprime_primes hp (hS ℓ hℓ)).mpr fun heq ↦ hnot (heq ▸ hℓ)

private theorem primeFactors_prod_primes_uss {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Nat.primeFactors_one]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp,
      Nat.primeFactors_mul hp_pr.ne_zero (prime_prod_pos_uss hS_pr).ne',
      hp_pr.primeFactors, ih hS_pr, Finset.singleton_union]

private theorem squarefree_prod_primes_uss {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    Squarefree (∏ ℓ ∈ S, ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact squarefree_one
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    rw [Finset.prod_insert hp]
    exact (Nat.squarefree_mul (coprime_prime_prod_of_notMem_uss hp_pr hS_pr hp)).mpr
      ⟨hp_pr.squarefree, ih hS_pr⟩

private theorem prod_primeFactors_eq_self_of_dvd_prod_primes_uss {P_set : Finset ℕ}
    (hP : ∀ ℓ ∈ P_set, ℓ.Prime) {d : ℕ} (hd : d ∣ ∏ ℓ ∈ P_set, ℓ) :
    0 < d ∧ Squarefree d ∧ d.primeFactors ⊆ P_set ∧ ∏ ℓ ∈ d.primeFactors, ℓ = d := by
  have hP_pos := prime_prod_pos_uss hP
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hP_pos
  have hd_sf : Squarefree d := (squarefree_prod_primes_uss hP).squarefree_of_dvd hd
  have hsub : d.primeFactors ⊆ P_set := by
    rw [← primeFactors_prod_primes_uss hP]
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

/-! ### Block 1 — Pure-`ℕ` CRT Forbidden-Residue Count Approximation -/

private theorem card_crt_range_prod_primes_uss (P_forbid : ℕ → ℕ → Prop) [DecidableRel P_forbid]
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ((Finset.range (∏ ℓ ∈ S, ℓ)).filter (fun r ↦ ∀ ℓ ∈ S, P_forbid ℓ (r % ℓ))).card =
      ∏ ℓ ∈ S, ((Finset.range ℓ).filter (P_forbid ℓ)).card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      Finset.filter_true, Finset.card_range]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set M : ℕ := ∏ ℓ ∈ S, ℓ
    have hM_pos : 0 < M := prime_prod_pos_uss hS_pr
    have hcop : Nat.Coprime p M := coprime_prime_prod_of_notMem_uss hp_pr hS_pr hp
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ← ih hS_pr]
    rw [← Finset.card_product]
    refine Finset.card_bij (fun r _ ↦ (r % p, r % M)) ?_ ?_ ?_
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨_, hforb⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hp_pr.pos),
          hforb p (Finset.mem_insert_self p S)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt r hM_pos), fun ℓ hℓ ↦ ?_⟩⟩
      have hℓM : ℓ ∣ M := Finset.dvd_prod_of_mem (fun x ↦ x) hℓ
      dsimp only
      rw [Nat.mod_mod_of_dvd r hℓM]
      exact hforb ℓ (Finset.mem_insert_of_mem hℓ)
    · intro r₁ hr₁ r₂ hr₂ heq
      have h1 : r₁ < p * M := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
      have h2 : r₂ < p * M := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
      have hmod : r₁ ≡ r₂ [MOD p * M] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hmod
    · intro ab hab
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
      rcases Finset.mem_filter.mp ha with ⟨ha_lt, ha_forb⟩
      rcases Finset.mem_filter.mp hb with ⟨hb_lt, hb_forb⟩
      have ha' : ab.1 < p := Finset.mem_range.mp ha_lt
      have hb' : ab.2 < M := Finset.mem_range.mp hb_lt
      obtain ⟨k, hkp, hkM⟩ := Nat.chineseRemainder hcop ab.1 ab.2
      refine ⟨k % (p * M), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt k (Nat.mul_pos hp_pr.pos hM_pos)), ?_⟩, ?_⟩
      · intro ℓ hℓ
        have hmodp : k % (p * M) % p = ab.1 := by
          rw [Nat.mod_mul_right_mod, show k % p = ab.1 % p from hkp, Nat.mod_eq_of_lt ha']
        have hmodM : k % (p * M) % M = ab.2 := by
          rw [Nat.mod_mul_left_mod, show k % M = ab.2 % M from hkM, Nat.mod_eq_of_lt hb']
        rcases Finset.mem_insert.mp hℓ with rfl | hℓS
        · rwa [hmodp]
        · have hℓM : ℓ ∣ M := Finset.dvd_prod_of_mem (fun x ↦ x) hℓS
          rw [← Nat.mod_mod_of_dvd (k % (p * M)) hℓM, hmodM]
          exact hb_forb ℓ hℓS
      · refine Prod.ext ?_ ?_
        · rw [Nat.mod_mul_right_mod, show k % p = ab.1 % p from hkp, Nat.mod_eq_of_lt ha']
        · rw [Nat.mod_mul_left_mod, show k % M = ab.2 % M from hkM, Nat.mod_eq_of_lt hb']

private theorem card_Icc_mod_eq_bounds_uss {X d r : ℕ} (hd : 0 < d) (hr : r < d) :
    X / d ≤ ((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card ∧
    ((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card ≤ X / d + 1 := by
  set S := (Finset.Icc 1 X).filter (fun n ↦ n % d = r)
  have hlow : X / d ≤ S.card := by
    by_cases hr0 : r = 0
    · subst hr0
      have hcard : (Finset.Icc 1 (X / d)).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ d * k) ?_ ?_
        · intro k hk
          rcases Finset.mem_Icc.mp (Finset.mem_coe.mp hk) with ⟨hk1, hkX⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd hk1, le_trans (Nat.mul_le_mul_left d hkX) (Nat.mul_div_le X d)⟩,
              Nat.mul_mod_right d k⟩)
        · intro k₁ _ k₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd heq
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcard
    · have hcard : (Finset.range (X / d)).card ≤ S.card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ d * k + r) ?_ ?_
        · intro k hk
          have hklt : k < X / d := Finset.mem_range.mp (Finset.mem_coe.mp hk)
          have hleX : d * k + r ≤ X := by
            have h1 : d * (k + 1) ≤ d * (X / d) := Nat.mul_le_mul_left d hklt
            have h2 := Nat.mul_div_le X d
            have h3 : d * k + r < d * (k + 1) := by rw [Nat.mul_succ]; omega
            omega
          have hge1 : 1 ≤ d * k + r := by omega
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hge1, hleX⟩, by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩)
        · intro k₁ _ k₂ _ heq
          dsimp only at heq
          exact Nat.eq_of_mul_eq_mul_left hd (by omega : d * k₁ = d * k₂)
      simpa only [Finset.card_range] using hcard
  have hhigh : S.card ≤ X / d + 1 := by
    have hcard : S.card ≤ (Finset.range (X / d + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun n ↦ n / d) ?_ ?_
      · intro n hn
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hn) with ⟨hI, _⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hI).2)))
      · intro n₁ hn₁ n₂ hn₂ heq
        have hr1 : n₁ % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₁)).2
        have hr2 : n₂ % d = r := (Finset.mem_filter.mp (Finset.mem_coe.mp hn₂)).2
        have h1 := Nat.div_add_mod n₁ d
        have h2 := Nat.div_add_mod n₂ d
        dsimp only at heq
        rw [heq] at h1
        omega
    simpa only [Finset.card_range] using hcard
  exact ⟨hlow, hhigh⟩

/-- **[Block 1 — Pure-`ℕ` CRT Forbidden-Residue Count Approximation]**:
For any squarefree `d ∣ ∏ ℓ ∈ P_set, ℓ` (with `P_set` a finite set of primes) and any forbidden
residue predicate `P_forbid`, the count of `n ∈ [1, X]` falling in forbidden residues modulo every
`ℓ ∈ d.primeFactors` approximates `(ω(d) / d) * X` within error at most `ω(d)`. -/
theorem crt_forbidden_count_approx (P_forbid : ℕ → ℕ → Prop) [DecidableRel P_forbid]
    (P_set : Finset ℕ) (hP : ∀ ℓ ∈ P_set, ℓ.Prime) {d : ℕ} (hd : d ∣ ∏ ℓ ∈ P_set, ℓ) (X : ℕ) :
    let ω_loc : ℕ → ℕ := fun ℓ ↦ ((Finset.range ℓ).filter (P_forbid ℓ)).card
    let ω : ℕ → ℕ := fun m ↦ ∏ ℓ ∈ m.primeFactors, ω_loc ℓ
    |(((Finset.Icc 1 X).filter (fun n ↦ ∀ ℓ ∈ d.primeFactors, P_forbid ℓ (n % ℓ))).card : ℝ) -
      ((ω d : ℝ) / (d : ℝ)) * (X : ℝ)| ≤ (ω d : ℝ) := by
  dsimp only
  obtain ⟨hd_pos, _, hsub, hprod_d⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
  have hd_pr : ∀ ℓ ∈ d.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ hP ℓ (hsub hℓ)
  set R_d := (Finset.range d).filter (fun r ↦ ∀ ℓ ∈ d.primeFactors, P_forbid ℓ (r % ℓ))
  have hRd_card : R_d.card = ∏ ℓ ∈ d.primeFactors, ((Finset.range ℓ).filter (P_forbid ℓ)).card := by
    have hcrt := card_crt_range_prod_primes_uss P_forbid d.primeFactors hd_pr
    rwa [hprod_d] at hcrt
  set A := (Finset.Icc 1 X).filter (fun n ↦ ∀ ℓ ∈ d.primeFactors, P_forbid ℓ (n % ℓ))
  have hA_eq : A.card = ∑ r ∈ R_d, ((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n ↦ n % d) (t := R_d)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      congr 1; ext n
      simp only [A, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hI, _⟩, hmod⟩; exact ⟨hI, hmod⟩
      · rintro ⟨hI, hmod⟩
        refine ⟨⟨hI, fun ℓ hℓ ↦ ?_⟩, hmod⟩
        rw [← Nat.mod_mod_of_dvd n (Nat.dvd_of_mem_primeFactors hℓ), hmod]
        exact (Finset.mem_filter.mp hr).2 ℓ hℓ
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hforb⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hd_pos), fun ℓ hℓ ↦ ?_⟩
      rw [Nat.mod_mod_of_dvd n (Nat.dvd_of_mem_primeFactors hℓ)]
      exact hforb ℓ hℓ
  have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
  have hq_lo : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := Nat.cast_div_le
  have hq_hi : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd_posR]
    have hnat : X < (X / d + 1) * d := by rw [mul_comm]; exact Nat.lt_mul_div_succ X hd_pos
    exact_mod_cast hnat
  rw [hA_eq, ← hRd_card, Nat.cast_sum, show ((R_d.card : ℝ) / (d : ℝ)) * (X : ℝ) =
      ∑ _r ∈ R_d, (X : ℝ) / (d : ℝ) by rw [Finset.sum_const, nsmul_eq_mul]; ring,
    ← Finset.sum_sub_distrib]
  calc |∑ r ∈ R_d, ((((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))|
      ≤ ∑ r ∈ R_d, |((((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card : ℝ) - (X : ℝ) / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ R_d, (1 : ℝ) := Finset.sum_le_sum fun r hr ↦ by
        obtain ⟨hlo, hhi⟩ := card_Icc_mod_eq_bounds_uss hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
        have hloR : ((X / d : ℕ) : ℝ) ≤ (((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card : ℝ) :=
          by exact_mod_cast hlo
        have hhiR : (((Finset.Icc 1 X).filter (fun n ↦ n % d = r)).card : ℝ) ≤ ((X / d : ℕ) : ℝ) + 1 :=
          by exact_mod_cast hhi
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (R_d.card : ℝ) := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

/-! ### Block 2 — Pure-Finset Selberg Upper-Bound Sieve -/

/-- Squarefree Möbius weight `μ_sf(d) = (-1)^{ω(d)}` (no `ArithmeticFunction.moebius` overhead). -/
@[expose] noncomputable def muSf (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

private theorem muSf_one_uss : muSf 1 = 1 := by
  simp only [muSf, Nat.primeFactors_one, Finset.card_empty, pow_zero]

private theorem muSf_prime_uss {p : ℕ} (hp : p.Prime) : muSf p = -1 := by
  simp only [muSf, hp.primeFactors, Finset.card_singleton, pow_one]

private theorem abs_muSf_uss (d : ℕ) : |muSf d| = 1 := by
  simp only [muSf, abs_pow, abs_neg, abs_one, one_pow]

private theorem sq_muSf_uss (d : ℕ) : (muSf d) ^ 2 = 1 := by
  rw [← sq_abs, abs_muSf_uss, one_pow]

private theorem real_one_le_prod_uss {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem disjoint_primeFactors_of_coprime_uss {a b : ℕ} (hcop : Nat.Coprime a b) :
    Disjoint a.primeFactors b.primeFactors :=
  Finset.disjoint_left.mpr fun _ hpa hpb ↦
    (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))

private theorem primeFactors_prod_mul_of_coprime_uss (φ : ℕ → ℝ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ∏ ℓ ∈ (a * b).primeFactors, φ ℓ =
      (∏ ℓ ∈ a.primeFactors, φ ℓ) * (∏ ℓ ∈ b.primeFactors, φ ℓ) := by
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union (disjoint_primeFactors_of_coprime_uss hcop)]

private theorem muSf_mul_of_coprime_uss {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) : muSf (a * b) = muSf a * muSf b := by
  simp only [muSf, Nat.primeFactors_mul ha hb,
    Finset.card_union_of_disjoint (disjoint_primeFactors_of_coprime_uss hcop), pow_add]

private theorem primeFactors_lcm_eq_union_uss {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hlcm0 : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  ext p
  simp only [Finset.mem_union, Nat.mem_primeFactors_of_ne_zero hlcm0,
    Nat.mem_primeFactors_of_ne_zero ha, Nat.mem_primeFactors_of_ne_zero hb]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hdvd_mul : p ∣ a * b := dvd_trans hdvd (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hdvd_mul with h1 | h2
    · exact Or.inl ⟨hp, h1⟩
    · exact Or.inr ⟨hp, h2⟩
  · rintro (⟨hp, h1⟩ | ⟨hp, h2⟩)
    · exact ⟨hp, dvd_trans h1 (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h2 (Nat.dvd_lcm_right a b)⟩

private theorem primeFactors_gcd_eq_inter_uss {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  have hgcd0 : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  ext p
  simp only [Finset.mem_inter, Nat.mem_primeFactors_of_ne_zero hgcd0,
    Nat.mem_primeFactors_of_ne_zero ha, Nat.mem_primeFactors_of_ne_zero hb, Nat.dvd_gcd_iff]
  tauto

private theorem sum_divisors_prod_primes_uss {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (h : ℕ → ℝ) (h1 : h 1 = 1)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → Nat.Coprime a b → h (a * b) = h a * h b) :
    ∑ d ∈ (∏ ℓ ∈ S, ℓ).divisors, h d = ∏ ℓ ∈ S, (1 + h ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.divisors_one, Finset.sum_singleton, h1]
  | insert p S hp ih =>
    have hp_pr := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set M : ℕ := ∏ ℓ ∈ S, ℓ
    have hM_pos : 0 < M := prime_prod_pos_uss hS_pr
    have hcop : Nat.Coprime p M := coprime_prime_prod_of_notMem_uss hp_pr hS_pr hp
    have hdiv_eq : (p * M).divisors = M.divisors ∪ M.divisors.image (p * ·) := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpd : p ∣ d
        · rcases hpd with ⟨k, rfl⟩
          exact Or.inr ⟨k, ⟨(Nat.mul_dvd_mul_iff_left hp_pr.pos).mp hdvd, hM_pos.ne'⟩, rfl⟩
        · exact Or.inl ⟨(hp_pr.coprime_iff_not_dvd.mpr hpd).symm.dvd_of_dvd_mul_left hdvd, hM_pos.ne'⟩
      · rintro (⟨hdM, _⟩ | ⟨k, ⟨hkM, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdM p, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
        · exact ⟨mul_dvd_mul_left p hkM, mul_ne_zero hp_pr.ne_zero hM_pos.ne'⟩
    have hdisj : Disjoint M.divisors (M.divisors.image (p * ·)) := by
      refine Finset.disjoint_left.mpr fun d hdM hdImg ↦ ?_
      rcases Finset.mem_image.mp hdImg with ⟨k, _, rfl⟩
      exact hp_pr.not_dvd_one
        (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_trans (dvd_mul_right p k) (Nat.mem_divisors.mp hdM).1))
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

private theorem sum_divisors_muSf_uss {P_set : Finset ℕ} (hP : ∀ ℓ ∈ P_set, ℓ.Prime)
    {k : ℕ} (hk : k ∣ ∏ ℓ ∈ P_set, ℓ) :
    ∑ u ∈ k.divisors, muSf u = if k = 1 then 1 else 0 := by
  obtain ⟨hk_pos, _, hsub, hprod_k⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hk
  have hk_pr : ∀ ℓ ∈ k.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ hP ℓ (hsub hℓ)
  conv_lhs => rw [← hprod_k]
  rw [sum_divisors_prod_primes_uss hk_pr muSf muSf_one_uss
    (fun a b ha hb hcop ↦ muSf_mul_of_coprime_uss ha hb hcop)]
  by_cases hk1 : k = 1
  · subst hk1
    simp only [Nat.primeFactors_one, Finset.prod_empty, ↓reduceIte]
  · have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    rcases hne with ⟨p, hp⟩
    rw [ite_eq_right (fun h ↦ absurd h hk1)]
    exact Finset.prod_eq_zero hp (by rw [muSf_prime_uss (hk_pr p hp)]; ring)

private theorem coprime_of_mul_dvd_squarefree_uss {P a b : ℕ} (hP_sf : Squarefree P)
    (hab : a * b ∣ P) : Nat.Coprime a b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb ↦ ?_
  have hsq : p * p ∣ P := dvd_trans (mul_dvd_mul hpa hpb) hab
  exact hp.ne_one (Nat.isUnit_iff.mp (hP_sf p hsq))

/-- **[Block 2 — Pure-Finset Selberg Upper-Bound Sieve]**:
For any finite set of primes `P_set`, forbidden-residue predicate `P_forbid` with local root counts
`0 < ω_loc ℓ < ℓ` on `P_set`, and sieve level `z ≥ 1`, let `D = {d ∣ ∏_{ℓ ∈ P_set} ℓ : d ≤ z}`.
Then the count of integers in `[1, X]` avoiding all forbidden residues is bounded above by
`X / L(z) + (∑_{d ∈ D} ω(d))²`, where `L(z) = ∑_{d ∈ D} ∏_{ℓ ∣ d} ω_loc(ℓ) / (ℓ - ω_loc(ℓ))`. -/
theorem selberg_sieve_upper_bound (P_forbid : ℕ → ℕ → Prop) [DecidableRel P_forbid]
    (P_set : Finset ℕ) (hP : ∀ ℓ ∈ P_set, ℓ.Prime) (X z : ℕ) (hz : 1 ≤ z)
    (hω : ∀ ℓ ∈ P_set, 0 < ((Finset.range ℓ).filter (P_forbid ℓ)).card ∧
      ((Finset.range ℓ).filter (P_forbid ℓ)).card < ℓ) :
    let ω_loc : ℕ → ℕ := fun ℓ ↦ ((Finset.range ℓ).filter (P_forbid ℓ)).card
    let D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    (((Finset.Icc 1 X).filter (fun n ↦ ∀ ℓ ∈ P_set, ¬ P_forbid ℓ (n % ℓ))).card : ℝ) ≤
      (X : ℝ) / (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))) +
      (∑ d ∈ D, (∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ))) ^ 2 := by
  classical
  dsimp only
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  set ω_loc : ℕ → ℕ := fun ℓ ↦ ((Finset.range ℓ).filter (P_forbid ℓ)).card
  set ω_fn : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)
  set f : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / (ℓ : ℝ)
  set g : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  set L : ℝ := ∑ d ∈ D, g d
  have hP_pos : 0 < P := prime_prod_pos_uss hP
  have hP_sf : Squarefree P := squarefree_prod_primes_uss hP
  have h1D : 1 ∈ D := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP_pos.ne', hz⟩
  have hD_dvd : ∀ d ∈ D, d ∣ P ∧ d ≤ z := fun d hd ↦
    ⟨(Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2⟩
  have hf_pos : ∀ d, d ∣ P → 0 < f d := fun d hd ↦ by
    obtain ⟨_, _, hsub, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
    exact Finset.prod_pos fun ℓ hℓ ↦ div_pos (Nat.cast_pos.mpr (hω ℓ (hsub hℓ)).1)
      (Nat.cast_pos.mpr (hP ℓ (hsub hℓ)).pos)
  have hg_pos : ∀ d, d ∣ P → 0 < g d := fun d hd ↦ by
    obtain ⟨_, _, hsub, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
    refine Finset.prod_pos fun ℓ hℓ ↦ div_pos (Nat.cast_pos.mpr (hω ℓ (hsub hℓ)).1) ?_
    have hlt : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω ℓ (hsub hℓ)).2
    linarith
  have hL_ge1 : 1 ≤ L := by
    have hg1 : g 1 = 1 := by simp only [g, Nat.primeFactors_one, Finset.prod_empty]
    rw [← hg1]
    exact Finset.single_le_sum (fun d hd ↦ (hg_pos d (hD_dvd d hd).1).le) h1D
  have hL_pos : 0 < L := by linarith
  have hf_eq_div : ∀ d, d ∣ P → f d = ω_fn d / (d : ℝ) := fun d hd ↦ by
    obtain ⟨_, _, _, hprod_d⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
    dsimp only [f, ω_fn]
    rw [Finset.prod_div_distrib, ← Nat.cast_prod (f := fun ℓ ↦ ℓ), hprod_d]
  have hf_inv_sum : ∀ d, d ∣ P → (f d)⁻¹ = ∑ c ∈ d.divisors, (g c)⁻¹ := fun d hd ↦ by
    obtain ⟨_, _, hsub, hprod_d⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
    have hd_pr : ∀ ℓ ∈ d.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ hP ℓ (hsub hℓ)
    have hsum := sum_divisors_prod_primes_uss hd_pr (fun c ↦ (g c)⁻¹)
      (by simp only [g, Nat.primeFactors_one, Finset.prod_empty, inv_one])
      (fun a b ha hb hcop ↦ by
        dsimp only [g]
        rw [primeFactors_prod_mul_of_coprime_uss _ ha hb hcop, mul_inv])
    rw [hprod_d] at hsum
    rw [hsum]
    dsimp only [f]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓP := hsub hℓ
    have hω_pos : (0 : ℝ) < (ω_loc ℓ : ℝ) := Nat.cast_pos.mpr (hω ℓ hℓP).1
    have hdiff_pos : (0 : ℝ) < (ℓ : ℝ) - (ω_loc ℓ : ℝ) := by
      have : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω ℓ hℓP).2
      linarith
    have hgℓ : g ℓ = (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
      simp only [g, (hP ℓ hℓP).primeFactors, Finset.prod_singleton]
    rw [hgℓ, inv_div, inv_div]
    field_simp [hω_pos.ne', hdiff_pos.ne']
    ring
  have hg_div_f_sum : ∀ d, d ∣ P → g d / f d = ∑ c ∈ d.divisors, g c := fun d hd ↦ by
    obtain ⟨_, _, hsub, hprod_d⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hd
    have hd_pr : ∀ ℓ ∈ d.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ hP ℓ (hsub hℓ)
    have hsum := sum_divisors_prod_primes_uss hd_pr g
      (by simp only [g, Nat.primeFactors_one, Finset.prod_empty])
      (fun a b ha hb hcop ↦ primeFactors_prod_mul_of_coprime_uss _ ha hb hcop)
    rw [hprod_d] at hsum
    rw [hsum]
    conv_lhs => dsimp only [f, g]
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
    have hℓP := hsub hℓ
    have hω_pos : (0 : ℝ) < (ω_loc ℓ : ℝ) := Nat.cast_pos.mpr (hω ℓ hℓP).1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (hP ℓ hℓP).pos
    have hdiff_pos : (0 : ℝ) < (ℓ : ℝ) - (ω_loc ℓ : ℝ) := by
      have : (ω_loc ℓ : ℝ) < (ℓ : ℝ) := by exact_mod_cast (hω ℓ hℓP).2
      linarith
    have hgℓ : g ℓ = (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
      simp only [g, (hP ℓ hℓP).primeFactors, Finset.prod_singleton]
    rw [hgℓ]
    field_simp [hω_pos.ne', hℓ_pos.ne', hdiff_pos.ne']
    ring
  set lam : ℕ → ℝ := fun d ↦
    (1 / (L * f d)) * ∑ m ∈ D.filter (d ∣ ·), muSf (m / d) * muSf m * g m
  have hlam_alt : ∀ d ∈ D,
      lam d = (muSf d / L) * (g d / f d) *
        ∑ k ∈ (P / d).divisors.filter (fun k ↦ d * k ≤ z), g k := fun d hd ↦ by
    obtain ⟨hdP, _⟩ := hD_dvd d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdP hP_pos
    have hPd_pos : 0 < P / d := Nat.div_pos (Nat.le_of_dvd hP_pos hdP) hd_pos
    have hsum_eq : ∑ m ∈ D.filter (d ∣ ·), muSf (m / d) * muSf m * g m =
        muSf d * g d * ∑ k ∈ (P / d).divisors.filter (fun k ↦ d * k ≤ z), g k := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun m ↦ m / d) (fun k ↦ d * k) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmD, hdm⟩
        obtain ⟨hmP, hmz⟩ := hD_dvd m hmD
        have hk_dvd : m / d ∣ P / d := by
          rcases hdm with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k hd_pos]
          have hPeq : d * (P / d) = P := Nat.mul_div_cancel' hdP
          rw [← hPeq] at hmP
          exact (Nat.mul_dvd_mul_iff_left hd_pos).mp hmP
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd, hPd_pos.ne'⟩,
          by rwa [Nat.mul_div_cancel' hdm]⟩
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkdiv, hdkz⟩
        have hkP : k ∣ P / d := (Nat.mem_divisors.mp hkdiv).1
        have hdkP : d * k ∣ P := by
          rw [← Nat.mul_div_cancel' hdP]; exact mul_dvd_mul_left d hkP
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdkP, hP_pos.ne'⟩, hdkz⟩, dvd_mul_right d k⟩
      · intro m hm; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hm).2
      · intro k _; exact Nat.mul_div_cancel_left k hd_pos
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmD, hdm⟩
        obtain ⟨hmP, _⟩ := hD_dvd m hmD
        set k := m / d
        have hmeq : d * k = m := Nat.mul_div_cancel' hdm
        have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hmP hP_pos) hdm) hd_pos
        have hcop : Nat.Coprime d k := coprime_of_mul_dvd_squarefree_uss hP_sf (hmeq.symm ▸ hmP)
        have hmu : muSf k * muSf m = muSf d := by
          rw [← hmeq, muSf_mul_of_coprime_uss hd_pos.ne' hk_pos.ne' hcop]
          calc muSf k * (muSf d * muSf k) = muSf d * (muSf k) ^ 2 := by ring
            _ = muSf d := by rw [sq_muSf_uss, mul_one]
        have hg_mul : g m = g d * g k := by
          rw [← hmeq]; exact primeFactors_prod_mul_of_coprime_uss _ hd_pos.ne' hk_pos.ne' hcop
        rw [hmu, hg_mul]; ring
    dsimp only [lam]
    rw [hsum_eq]
    have hfd0 : f d ≠ 0 := (hf_pos d hdP).ne'
    field_simp [hL_pos.ne', hfd0]
  have hlam_one : lam 1 = 1 := by
    rw [hlam_alt 1 h1D, muSf_one_uss,
      show g 1 = 1 from by simp only [g, Nat.primeFactors_one, Finset.prod_empty],
      show f 1 = 1 from by simp only [f, Nat.primeFactors_one, Finset.prod_empty],
      Nat.div_one, div_one, mul_one]
    have hfilt : P.divisors.filter (fun k ↦ 1 * k ≤ z) = D := by
      ext k; simp only [D, Finset.mem_filter, one_mul]
    rw [hfilt]
    change 1 / L * L = 1
    exact one_div_mul_cancel hL_pos.ne'
  have hlam_abs : ∀ d ∈ D, |lam d| ≤ 1 := fun d hd ↦ by
    obtain ⟨hdP, _⟩ := hD_dvd d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdP hP_pos
    have hPd_pos : 0 < P / d := Nat.div_pos (Nat.le_of_dvd hP_pos hdP) hd_pos
    set K_d := (P / d).divisors.filter (fun k ↦ d * k ≤ z)
    have hK_nn : 0 ≤ ∑ k ∈ K_d, g k := Finset.sum_nonneg fun k hk ↦ by
      have hkP : k ∣ P := dvd_trans (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1 (Nat.div_dvd_of_dvd hdP)
      exact (hg_pos k hkP).le
    have hprod_sum : (∑ c ∈ d.divisors, g c) * (∑ k ∈ K_d, g k) ≤ L := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hcongr : ∑ x ∈ d.divisors ×ˢ K_d, g x.1 * g x.2 =
          ∑ x ∈ d.divisors ×ˢ K_d, g (x.1 * x.2) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rcases Finset.mem_product.mp hx with ⟨hc, hk⟩
        have hc_dvd : x.1 ∣ d := (Nat.mem_divisors.mp hc).1
        have hk_dvd : x.2 ∣ P / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
        have hc0 : x.1 ≠ 0 := (Nat.pos_of_dvd_of_pos hc_dvd hd_pos).ne'
        have hk0 : x.2 ≠ 0 := (Nat.pos_of_dvd_of_pos hk_dvd hPd_pos).ne'
        have hcop_d : Nat.Coprime d (P / d) :=
          coprime_of_mul_dvd_squarefree_uss hP_sf (by rw [Nat.mul_div_cancel' hdP])
        have hcop : Nat.Coprime x.1 x.2 := (hcop_d.coprime_dvd_left hc_dvd).coprime_dvd_right hk_dvd
        exact (primeFactors_prod_mul_of_coprime_uss _ hc0 hk0 hcop).symm
      rw [hcongr]
      have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ x.1 * x.2)
          ((d.divisors ×ˢ K_d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
        intro x₁ hx₁ x₂ hx₂ heq
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₁) with ⟨hc₁, hk₁⟩
        rcases Finset.mem_product.mp (Finset.mem_coe.mp hx₂) with ⟨hc₂, hk₂⟩
        have hcop_d : Nat.Coprime d (P / d) :=
          coprime_of_mul_dvd_squarefree_uss hP_sf (by rw [Nat.mul_div_cancel' hdP])
        have hc1_dvd : x₁.1 ∣ d := (Nat.mem_divisors.mp hc₁).1
        have hc2_dvd : x₂.1 ∣ d := (Nat.mem_divisors.mp hc₂).1
        have hk1_cop : Nat.Coprime x₁.2 d :=
          (hcop_d.symm.coprime_dvd_left (Nat.mem_divisors.mp (Finset.mem_filter.mp hk₁).1).1)
        have hk2_cop : Nat.Coprime x₂.2 d :=
          (hcop_d.symm.coprime_dvd_left (Nat.mem_divisors.mp (Finset.mem_filter.mp hk₂).1).1)
        have hg1 : Nat.gcd (x₁.1 * x₁.2) d = x₁.1 := by
          rw [mul_comm, hk1_cop.gcd_mul_left_cancel, Nat.gcd_eq_left hc1_dvd]
        have hg2 : Nat.gcd (x₂.1 * x₂.2) d = x₂.1 := by
          rw [mul_comm, hk2_cop.gcd_mul_left_cancel, Nat.gcd_eq_left hc2_dvd]
        dsimp only at heq
        have hf1 : x₁.1 = x₂.1 := by rw [← hg1, heq, hg2]
        have hc1_pos : 0 < x₁.1 := Nat.pos_of_dvd_of_pos hc1_dvd hd_pos
        have hf2 : x₁.2 = x₂.2 := Nat.eq_of_mul_eq_mul_left hc1_pos (hf1 ▸ heq)
        exact Prod.ext hf1 hf2
      have himg_sub : (d.divisors ×ˢ K_d).image (fun x ↦ x.1 * x.2) ⊆ D := by
        intro m hm
        rcases Finset.mem_image.mp hm with ⟨⟨c, k⟩, hck, rfl⟩
        rcases Finset.mem_product.mp hck with ⟨hc, hk⟩
        have hc_dvd : c ∣ d := (Nat.mem_divisors.mp hc).1
        have hk_dvd : k ∣ P / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hk).1).1
        have hdkz : d * k ≤ z := (Finset.mem_filter.mp hk).2
        have hckP : c * k ∣ P := by
          rw [← Nat.mul_div_cancel' hdP]; exact mul_dvd_mul hc_dvd hk_dvd
        have hckz : c * k ≤ z := le_trans (Nat.mul_le_mul_right k (Nat.le_of_dvd hd_pos hc_dvd)) hdkz
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hckP, hP_pos.ne'⟩, hckz⟩
      rw [← Finset.sum_image (f := g) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m hm _ ↦ (hg_pos m (hD_dvd m hm).1).le
    rw [hlam_alt d hd, hg_div_f_sum d hdP, abs_mul, abs_mul, abs_div, abs_muSf_uss,
      abs_of_pos hL_pos, abs_of_nonneg (Finset.sum_nonneg fun c hc ↦
        (hg_pos c (dvd_trans (Nat.mem_divisors.mp hc).1 hdP)).le),
      abs_of_nonneg hK_nn, mul_assoc, one_div_mul_eq_div, div_le_one hL_pos]
    exact hprod_sum
  have hy_eq : ∀ r ∈ D, ∑ d ∈ D.filter (r ∣ ·), lam d * f d = muSf r * g r / L := fun r hr ↦ by
    have hrew : ∀ d ∈ D.filter (r ∣ ·),
        lam d * f d = (1 / L) * ∑ m ∈ D.filter (d ∣ ·), muSf (m / d) * muSf m * g m := fun d hd ↦ by
      have hdP := (hD_dvd d (Finset.mem_filter.mp hd).1).1
      dsimp only [lam]
      field_simp [hL_pos.ne', (hf_pos d hdP).ne']
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    have hswap : ∑ d ∈ D.filter (r ∣ ·), ∑ m ∈ D.filter (d ∣ ·), muSf (m / d) * muSf m * g m =
        ∑ m ∈ D.filter (r ∣ ·), (muSf m * g m) * ∑ d ∈ m.divisors.filter (r ∣ ·), muSf (m / d) := by
      have h1 : ∀ d ∈ D.filter (r ∣ ·),
          ∑ m ∈ D.filter (d ∣ ·), muSf (m / d) * muSf m * g m =
          ∑ m ∈ D.filter (r ∣ ·), if d ∣ m then muSf (m / d) * muSf m * g m else 0 := fun d hd ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hmD, hdm⟩ ↦ ⟨⟨hmD, dvd_trans (Finset.mem_filter.mp hd).2 hdm⟩, hdm⟩,
          fun ⟨⟨hmD, _⟩, hdm⟩ ↦ ⟨hmD, hdm⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ fun d _ ↦ by ring
      ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
      obtain ⟨hmP, hmz⟩ := hD_dvd m (Finset.mem_filter.mp hm).1
      have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmP hP_pos).ne'
      constructor
      · rintro ⟨⟨_, hrd⟩, hdm⟩; exact ⟨⟨hdm, hm0⟩, hrd⟩
      · rintro ⟨⟨hdm, _⟩, hrd⟩
        exact ⟨⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans hdm hmP, hP_pos.ne'⟩,
          le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hmz⟩, hrd⟩, hdm⟩
    rw [hswap]
    have hinner : ∀ m ∈ D.filter (r ∣ ·),
        ∑ d ∈ m.divisors.filter (r ∣ ·), muSf (m / d) = if m = r then 1 else 0 := fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hmD, hrm⟩
      obtain ⟨hmP, _⟩ := hD_dvd m hmD
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmP hP_pos
      have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrm hm_pos
      have hmr_pos : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hm_pos hrm) hr_pos
      have hbij : ∑ d ∈ m.divisors.filter (r ∣ ·), muSf (m / d) = ∑ u ∈ (m / r).divisors, muSf u := by
        refine Finset.sum_nbij' (fun d ↦ m / d) (fun u ↦ m / u) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro d hd
          rcases Finset.mem_filter.mp hd with ⟨hddiv, hrd⟩
          have hdm : d ∣ m := (Nat.mem_divisors.mp hddiv).1
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
          rcases hrd with ⟨t, rfl⟩
          have hmd : m / (r * t) = (m / r) / t := (Nat.div_div_eq_div_mul m r t).symm
          have ht_dvd : t ∣ m / r := by
            have hmeq : r * (m / r) = m := Nat.mul_div_cancel' hrm
            rw [← hmeq] at hdm
            exact (Nat.mul_dvd_mul_iff_left hr_pos).mp hdm
          exact Nat.mem_divisors.mpr ⟨hmd ▸ Nat.div_dvd_of_dvd ht_dvd, hmr_pos.ne'⟩
        · intro u hu
          have hu_dvd : u ∣ m / r := (Nat.mem_divisors.mp hu).1
          have hu_pos : 0 < u := Nat.pos_of_dvd_of_pos hu_dvd hmr_pos
          have hu_dvd_m : u ∣ m := dvd_trans hu_dvd (Nat.div_dvd_of_dvd hrm)
          have hrd : r ∣ m / u := by
            rcases hu_dvd with ⟨t, ht⟩
            have hmeq : m = r * t * u := by
              calc m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
                _ = r * (u * t) := by rw [ht]
                _ = r * t * u := by ring
            rw [hmeq, Nat.mul_div_cancel _ hu_pos]
            exact dvd_mul_right r t
          exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hu_dvd_m, hm_pos.ne'⟩, hrd⟩
        · intro d hd
          exact Nat.div_div_self (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hm_pos.ne'
        · intro u hu
          have hu_dvd_m : u ∣ m := dvd_trans (Nat.mem_divisors.mp hu).1 (Nat.div_dvd_of_dvd hrm)
          exact Nat.div_div_self hu_dvd_m hm_pos.ne'
      rw [hbij, sum_divisors_muSf_uss hP (dvd_trans (Nat.div_dvd_of_dvd hrm) hmP)]
      have hiff : m / r = 1 ↔ m = r := by
        constructor
        · intro h1; have := Nat.mul_div_cancel' hrm; rw [h1, mul_one] at this; exact this.symm
        · intro heq; rw [heq, Nat.div_self hr_pos]
      simp only [hiff]
    rw [Finset.sum_congr rfl fun m hm ↦ by rw [hinner m hm]]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩, ↓reduceIte]
    ring
  have hdiag : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * f (Nat.lcm d₁ d₂) = 1 / L := by
    have hterm : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ * f (Nat.lcm d₁ d₂) =
        ∑ r ∈ D, if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * f d₁) * (lam d₂ * f d₂) else 0 := fun d₁ hd₁ d₂ hd₂ ↦ by
      obtain ⟨hd1P, hd1z⟩ := hD_dvd d₁ hd₁
      obtain ⟨hd2P, _⟩ := hD_dvd d₂ hd₂
      have hd10 : d₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hd1P hP_pos).ne'
      have hd20 : d₂ ≠ 0 := (Nat.pos_of_dvd_of_pos hd2P hP_pos).ne'
      have hgcdP : Nat.gcd d₁ d₂ ∣ P := dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd1P
      have hfg_mul : f (Nat.lcm d₁ d₂) * f (Nat.gcd d₁ d₂) = f d₁ * f d₂ := by
        dsimp only [f]
        rw [primeFactors_lcm_eq_union_uss hd10 hd20, primeFactors_gcd_eq_inter_uss hd10 hd20]
        exact Finset.prod_union_inter
      have hflcm : f (Nat.lcm d₁ d₂) = f d₁ * f d₂ * (f (Nat.gcd d₁ d₂))⁻¹ := by
        have hg0 : f (Nat.gcd d₁ d₂) ≠ 0 := (hf_pos _ hgcdP).ne'
        rw [← hfg_mul, mul_inv_cancel_right₀ hg0]
      rw [hflcm, hf_inv_sum _ hgcdP, ← Finset.sum_filter]
      have hfilt : D.filter (fun r ↦ r ∣ d₁ ∧ r ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left d₂ (Nat.pos_of_ne_zero hd10)).ne'⟩,
          fun ⟨⟨h1, h2⟩, _⟩ ↦
            ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_trans h1 hd1P, hP_pos.ne'⟩,
              le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd10) h1) hd1z⟩, h1, h2⟩⟩
      rw [hfilt, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hstep1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * f (Nat.lcm d₁ d₂) =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
          if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * f d₁) * (lam d₂ * f d₂) else 0 :=
      Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ hterm d₁ hd₁ d₂ hd₂
    rw [hstep1]
    have hswap1 : ∑ d₁ ∈ D, ∑ d₂ ∈ D, ∑ r ∈ D,
          (if r ∣ d₁ ∧ r ∣ d₂ then (g r)⁻¹ * (lam d₁ * f d₁) * (lam d₂ * f d₂) else 0) =
        ∑ r ∈ D, (g r)⁻¹ * (∑ d ∈ D.filter (r ∣ ·), lam d * f d) ^ 2 := by
      rw [Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.sum_filter (s := D)]
      refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
      by_cases h1 : r ∣ d₁
      · rw [ite_eq_left h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter (s := D)]
        refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
        by_cases h2 : r ∣ d₂
        · rw [ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]; ring
        · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2)]
      · rw [ite_eq_right h1]
        exact Finset.sum_eq_zero fun d₂ _ ↦ ite_eq_right (fun h ↦ h1 h.1)
    rw [hswap1]
    have hval : ∑ r ∈ D, (g r)⁻¹ * (∑ d ∈ D.filter (r ∣ ·), lam d * f d) ^ 2 =
        ∑ r ∈ D, g r / L ^ 2 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hy_eq r hr]
      have hgr0 : g r ≠ 0 := (hg_pos r (hD_dvd r hr).1).ne'
      have hmu2 : (muSf r) ^ 2 = 1 := sq_muSf_uss r
      field_simp [hgr0, hL_pos.ne']
      rw [hmu2]
    rw [hval, ← Finset.sum_div]
    change L / L ^ 2 = 1 / L
    field_simp [hL_pos.ne']
  set forb : ℕ → ℕ → Prop := fun d n ↦ ∀ ℓ ∈ d.primeFactors, P_forbid ℓ (n % ℓ)
  have hsift_le : (((Finset.Icc 1 X).filter (fun n ↦ ∀ ℓ ∈ P_set, ¬ P_forbid ℓ (n % ℓ))).card : ℝ) ≤
      ∑ n ∈ Finset.Icc 1 X, (∑ d ∈ D.filter (fun d ↦ forb d n), lam d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    split_ifs with hn
    · have hfilt1 : D.filter (fun d ↦ forb d n) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hfd⟩
          by_contra hd1
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hD_dvd d hdD).1 hP_pos
          obtain ⟨ℓ, hℓ⟩ := Nat.nonempty_primeFactors.mpr (by omega : 1 < d)
          have hℓP : ℓ ∈ P_set :=
            (prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP (hD_dvd d hdD).1).2.2.1 hℓ
          exact hn ℓ hℓP (hfd ℓ hℓ)
        · rintro rfl
          exact ⟨h1D, fun ℓ hℓ ↦ by simp only [Nat.primeFactors_one, Finset.notMem_empty] at hℓ⟩
      rw [hfilt1, Finset.sum_singleton, hlam_one, one_pow, Nat.cast_one]
    · exact sq_nonneg _
  have hexpand : ∑ n ∈ Finset.Icc 1 X, (∑ d ∈ D.filter (fun d ↦ forb d n), lam d) ^ 2 =
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 X).filter (fun n ↦ forb (Nat.lcm d₁ d₂) n)).card : ℝ) := by
    have hsq : ∀ n ∈ Finset.Icc 1 X,
        (∑ d ∈ D.filter (fun d ↦ forb d n), lam d) ^ 2 =
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, if forb (Nat.lcm d₁ d₂) n then lam d₁ * lam d₂ else 0 := fun n _ ↦ by
      rw [sq, Finset.sum_mul, Finset.sum_filter (s := D)]
      refine Finset.sum_congr rfl fun d₁ hd₁ ↦ ?_
      have hd10 : d₁ ≠ 0 := (Nat.pos_of_dvd_of_pos (hD_dvd d₁ hd₁).1 hP_pos).ne'
      by_cases h1 : forb d₁ n
      · rw [ite_eq_left h1, Finset.mul_sum, Finset.sum_filter (s := D)]
        refine Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
        have hd20 : d₂ ≠ 0 := (Nat.pos_of_dvd_of_pos (hD_dvd d₂ hd₂).1 hP_pos).ne'
        have hiff : forb (Nat.lcm d₁ d₂) n ↔ forb d₁ n ∧ forb d₂ n := by
          dsimp only [forb]
          rw [primeFactors_lcm_eq_union_uss hd10 hd20]
          exact ⟨fun h ↦ ⟨fun ℓ hℓ ↦ h ℓ (Finset.mem_union_left _ hℓ),
              fun ℓ hℓ ↦ h ℓ (Finset.mem_union_right _ hℓ)⟩,
            fun ⟨ha, hb⟩ ↦ fun ℓ hℓ ↦ (Finset.mem_union.mp hℓ).elim (ha ℓ) (hb ℓ)⟩
        by_cases h2 : forb d₂ n
        · rw [ite_eq_left h2, ite_eq_left (hiff.mpr ⟨h1, h2⟩)]
        · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mp h).2)]
      · rw [ite_eq_right h1]
        refine (Finset.sum_eq_zero fun d₂ hd₂ ↦ ?_).symm
        have hd20 : d₂ ≠ 0 := (Nat.pos_of_dvd_of_pos (hD_dvd d₂ hd₂).1 hP_pos).ne'
        refine ite_eq_right fun hlcm ↦ h1 fun ℓ hℓ ↦ ?_
        exact hlcm ℓ (by rw [primeFactors_lcm_eq_union_uss hd10 hd20]; exact Finset.mem_union_left _ hℓ)
    rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  set R : ℕ → ℝ := fun d ↦
    (((Finset.Icc 1 X).filter (fun n ↦ forb d n)).card : ℝ) - f d * (X : ℝ)
  have hsplit : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ *
        (((Finset.Icc 1 X).filter (fun n ↦ forb (Nat.lcm d₁ d₂) n)).card : ℝ) =
      (X : ℝ) / L + ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂) := by
    have hrew : ∀ d₁ ∈ D, ∀ d₂ ∈ D,
        lam d₁ * lam d₂ * (((Finset.Icc 1 X).filter (fun n ↦ forb (Nat.lcm d₁ d₂) n)).card : ℝ) =
        (X : ℝ) * (lam d₁ * lam d₂ * f (Nat.lcm d₁ d₂)) + lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂) :=
      fun _ _ _ _ ↦ by dsimp only [R]; ring
    rw [Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ hrew d₁ hd₁ d₂ hd₂,
      Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_congr rfl fun d₁ _ ↦ Finset.mul_sum _ _ _, ← Finset.mul_sum, hdiag]
    ring
  have herr : ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂) ≤ (∑ d ∈ D, ω_fn d) ^ 2 := by
    calc ∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂)
        ≤ |∑ d₁ ∈ D, ∑ d₂ ∈ D, lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂)| := le_abs_self _
      _ ≤ ∑ d₁ ∈ D, |∑ d₂ ∈ D, lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, |lam d₁ * lam d₂ * R (Nat.lcm d₁ d₂)| :=
          Finset.sum_le_sum fun d₁ _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d₁ ∈ D, ∑ d₂ ∈ D, ω_fn d₁ * ω_fn d₂ := by
          refine Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦ ?_
          obtain ⟨hd1P, _⟩ := hD_dvd d₁ hd₁
          obtain ⟨hd2P, _⟩ := hD_dvd d₂ hd₂
          have hd10 : d₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hd1P hP_pos).ne'
          have hd20 : d₂ ≠ 0 := (Nat.pos_of_dvd_of_pos hd2P hP_pos).ne'
          have hlcmP : Nat.lcm d₁ d₂ ∣ P := Nat.lcm_dvd hd1P hd2P
          have hcrt := crt_forbidden_count_approx P_forbid P_set hP hlcmP X
          dsimp only at hcrt
          have hR_le : |R (Nat.lcm d₁ d₂)| ≤ ω_fn (Nat.lcm d₁ d₂) := by
            dsimp only [R]
            rw [hf_eq_div _ hlcmP]
            simpa only [ω_fn, ω_loc, Nat.cast_prod] using hcrt
          have hω_lcm : ω_fn (Nat.lcm d₁ d₂) ≤ ω_fn d₁ * ω_fn d₂ := by
            have hgcdP : Nat.gcd d₁ d₂ ∣ P := dvd_trans (Nat.gcd_dvd_left d₁ d₂) hd1P
            obtain ⟨_, _, hsub_g, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP hgcdP
            have hprod_eq : ω_fn (Nat.lcm d₁ d₂) * ω_fn (Nat.gcd d₁ d₂) = ω_fn d₁ * ω_fn d₂ := by
              dsimp only [ω_fn]
              rw [primeFactors_lcm_eq_union_uss hd10 hd20, primeFactors_gcd_eq_inter_uss hd10 hd20]
              exact Finset.prod_union_inter
            have hωg_ge1 : 1 ≤ ω_fn (Nat.gcd d₁ d₂) :=
              real_one_le_prod_uss _ _ fun ℓ hℓ ↦ by exact_mod_cast (hω ℓ (hsub_g hℓ)).1
            have hωl_nn : 0 ≤ ω_fn (Nat.lcm d₁ d₂) :=
              Finset.prod_nonneg fun ℓ _ ↦ Nat.cast_nonneg _
            nlinarith
          rw [abs_mul, abs_mul]
          have hl1 := hlam_abs d₁ hd₁
          have hl2 := hlam_abs d₂ hd₂
          have hl12 : |lam d₁| * |lam d₂| ≤ 1 := by nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
          have hωl_nn : 0 ≤ ω_fn (Nat.lcm d₁ d₂) :=
            Finset.prod_nonneg fun ℓ _ ↦ Nat.cast_nonneg _
          calc |lam d₁| * |lam d₂| * |R (Nat.lcm d₁ d₂)|
              ≤ 1 * ω_fn (Nat.lcm d₁ d₂) :=
                mul_le_mul hl12 hR_le (abs_nonneg _) zero_le_one
            _ ≤ ω_fn d₁ * ω_fn d₂ := by linarith
      _ = (∑ d ∈ D, ω_fn d) ^ 2 := by
          rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun d₁ _ ↦ (Finset.mul_sum _ _ _).symm
  linarith

/-! ### Block 3 — Zero-Integral Rankin Lower Bound on `L(z)` & Lower Mertens Theorems -/

/-- **[Block 3 — T1 (Zero-Integral Rankin Lower Bound on `L(z)` at `r = 3`)]**:
For `ω_loc ℓ = if ℓ % 3 = 1 then 3 else 1` on primes `ℓ ≥ 5`, `y = ⌊z^(1/26)⌋₊`, and any finite
prime set `P_set` containing all primes in `[5, y]`,
`L(z) ≥ (1 / 2) * exp(∑_{5 ≤ ℓ ≤ y, ℓ prime} ω_loc(ℓ) / ℓ)`. -/
theorem selberg_L_rankin_lower_bound {z : ℕ} (hz : 1 ≤ z)
    {P_set : Finset ℕ} (hP : ∀ ℓ ∈ P_set, ℓ.Prime ∧ 5 ≤ ℓ)
    (hsub : (Finset.Icc 5 ⌊(z : ℝ) ^ ((1 : ℝ) / 26)⌋₊).filter Nat.Prime ⊆ P_set) :
    let ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % 3 = 1 then 3 else 1
    let y := ⌊(z : ℝ) ^ ((1 : ℝ) / 26)⌋₊
    let D := (∏ ℓ ∈ P_set, ℓ).divisors.filter (· ≤ z)
    (1 / 2 : ℝ) * Real.exp
      (∑ ℓ ∈ (Finset.Icc 5 y).filter Nat.Prime, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) ≤
      ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
  dsimp only
  set ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % 3 = 1 then 3 else 1
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / 26)⌋₊
  set Q : Finset ℕ := (Finset.Icc 5 y).filter Nat.Prime
  set M : ℕ := ∏ ℓ ∈ Q, ℓ
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  set g : ℕ → ℝ := fun d ↦ ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have hP_pr : ∀ ℓ ∈ P_set, ℓ.Prime := fun ℓ hℓ ↦ (hP ℓ hℓ).1
  have hQ_pr : ∀ ℓ ∈ Q, ℓ.Prime := fun ℓ hℓ ↦ (Finset.mem_filter.mp hℓ).2
  have hP_pos : 0 < P := prime_prod_pos_uss hP_pr
  have hM_pos : 0 < M := prime_prod_pos_uss hQ_pr
  have hω_lt : ∀ ℓ ∈ P_set, 0 < ω_loc ℓ ∧ ω_loc ℓ < ℓ := fun ℓ hℓ ↦ by
    have h5 := (hP ℓ hℓ).2; dsimp only [ω_loc]; split_ifs <;> omega
  have hg_pos : ∀ d, d ∣ P → 0 < g d := fun d hd ↦ by
    obtain ⟨_, _, hsubd, _⟩ := prod_primeFactors_eq_self_of_dvd_prod_primes_uss hP_pr hd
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
  by_cases hy5 : y < 5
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
  · push Not at hy5
    have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_posR : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogy_gt1 : 1 < Real.log (y : ℝ) :=
      lt_of_lt_of_le one_lt_log_three_uss (Real.log_le_log (by norm_num) (by exact_mod_cast (show 3 ≤ y by omega)))
    have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
    have hy_le_z : (y : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 26) := Nat.floor_le (Real.rpow_nonneg hz_posR.le _)
    have h26logy : 26 * Real.log (y : ℝ) ≤ Real.log (z : ℝ) := by
      have h := Real.log_le_log hy_posR hy_le_z
      rw [Real.log_rpow hz_posR] at h
      linarith
    set α : ℝ := 1 / Real.log (y : ℝ)
    have hα_pos : 0 < α := one_div_pos.mpr hlogy_pos
    set P_all : ℝ := ∑ d ∈ M.divisors, g d
    have hPall_eq : P_all = ∏ ℓ ∈ Q, (1 + g ℓ) :=
      sum_divisors_prod_primes_uss hQ_pr g
        (by simp only [g, Nat.primeFactors_one, Finset.prod_empty])
        (fun a b ha hb hcop ↦ primeFactors_prod_mul_of_coprime_uss _ ha hb hcop)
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
            have hmul := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (Real.rpow_pos_of_pos hz_posR α).le)
            rwa [inv_mul_cancel₀ (Real.rpow_pos_of_pos hz_posR α).ne'] at hmul
          have hgd_nn : 0 ≤ g d := (hg_pos d (dvd_trans (Nat.mem_divisors.mp hdM).1 hM_dvd_P)).le
          calc g d = g d * 1 := (mul_one _).symm
            _ ≤ g d * ((z : ℝ) ^ (-α) * (d : ℝ) ^ α) := mul_le_mul_of_nonneg_left h1 hgd_nn
            _ = (z : ℝ) ^ (-α) * (g d * (d : ℝ) ^ α) := by ring
        refine le_trans hle_sub (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d hd _ ↦ ?_)
        exact mul_nonneg (Real.rpow_nonneg hz_posR.le _)
          (mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
            (Real.rpow_nonneg (Nat.cast_nonneg d) _))
      have hprod_α : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α = ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) :=
        sum_divisors_prod_primes_uss hQ_pr (fun d ↦ g d * (d : ℝ) ^ α)
          (by simp only [g, Nat.primeFactors_one, Finset.prod_empty, Nat.cast_one, Real.one_rpow, mul_one])
          (fun a b ha hb hcop ↦ by
            dsimp only [g]
            rw [primeFactors_prod_mul_of_coprime_uss _ ha hb hcop, Nat.cast_mul,
              Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
            ring)
      have hratio : (∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α)) / P_all ≤ Real.exp 24 := by
        rw [hPall_eq, ← Finset.prod_div_distrib]
        have hfac : ∀ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((12 * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ))) := fun ℓ hℓ ↦ by
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          rcases Finset.mem_Icc.mp hℓI with ⟨hℓ5, hℓy⟩
          have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pr.pos
          have hgℓ_pos : 0 < g ℓ := hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          have hgℓ_le : g ℓ ≤ 6 / (ℓ : ℝ) := by
            rw [hg_prime ℓ hℓ]
            dsimp only [ω_loc]
            split_ifs with hmod
            · have hℓ7 : 7 ≤ ℓ := by
                have hne5 : ℓ ≠ 5 := by omega
                have hne6 : ℓ ≠ 6 := fun h ↦ absurd (h ▸ hℓ_pr) (by decide)
                omega
              have hℓ7R : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ7
              push_cast; rw [div_le_div_iff₀ (by linarith) hℓ_pos]; linarith
            · have hℓ5R : (5 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ5
              push_cast; rw [div_le_div_iff₀ (by linarith) hℓ_pos]; linarith
          have ht0 : 0 ≤ α * Real.log (ℓ : ℝ) :=
            mul_nonneg hα_pos.le (Real.log_nonneg (by exact_mod_cast hℓ_pr.one_le))
          have ht1 : α * Real.log (ℓ : ℝ) ≤ 1 := by
            dsimp only [α]; rw [one_div_mul_eq_div, div_le_one hlogy_pos]
            exact Real.log_le_log hℓ_pos (by exact_mod_cast hℓy)
          have hpow_sub : (ℓ : ℝ) ^ α - 1 ≤ 2 * (α * Real.log (ℓ : ℝ)) := by
            rw [Real.rpow_def_of_pos hℓ_pos, mul_comm]
            exact exp_sub_one_le_two_mul_uss ht0 ht1
          have hpow_ge1 : 1 ≤ (ℓ : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast hℓ_pr.one_le) hα_pos.le
          have hstepA : (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤ 1 + g ℓ * ((ℓ : ℝ) ^ α - 1) := by
            rw [div_le_iff₀ (by linarith)]
            have hdiff_nn : 0 ≤ g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) :=
              mul_nonneg (sq_nonneg _) (by linarith)
            have hid : (1 + g ℓ * ((ℓ : ℝ) ^ α - 1)) * (1 + g ℓ) - (1 + g ℓ * (ℓ : ℝ) ^ α) =
                g ℓ ^ 2 * ((ℓ : ℝ) ^ α - 1) := by ring
            linarith
          have hstepB : g ℓ * ((ℓ : ℝ) ^ α - 1) ≤ (12 * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
            calc g ℓ * ((ℓ : ℝ) ^ α - 1)
                ≤ (6 / (ℓ : ℝ)) * (2 * (α * Real.log (ℓ : ℝ))) :=
                  mul_le_mul hgℓ_le hpow_sub (by linarith) (by positivity)
              _ = (12 * α) * (Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by ring
          exact le_trans hstepA (le_trans (by linarith) (Real.add_one_le_exp _))
        have hprod_le : ∏ ℓ ∈ Q, (1 + g ℓ * (ℓ : ℝ) ^ α) / (1 + g ℓ) ≤
            Real.exp ((12 * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)) := by
          rw [Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_le_prod₀ (fun ℓ hℓ ↦ ?_) hfac
          have hgℓ_pos : 0 < g ℓ :=
            hg_pos ℓ (dvd_trans (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) hM_dvd_P)
          exact div_nonneg (add_nonneg zero_le_one (mul_nonneg hgℓ_pos.le (Real.rpow_nonneg (Nat.cast_nonneg ℓ) _)))
            (by linarith)
        have hQ_le_M1 : ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ M₁ y := by
          unfold M₁
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ ↦ ?_) fun p hp _ ↦
            div_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)) (Nat.cast_nonneg p)
          rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hℓI).1; omega, (Finset.mem_Icc.mp hℓI).2⟩, hℓ_pr⟩
        have hM1_ub : M₁ y ≤ Real.log (y : ℝ) + 1 := (mertens_first_bounds (show 2 ≤ y by omega)).2
        have hexp_arg : (12 * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ) ≤ 24 := by
          calc (12 * α) * ∑ ℓ ∈ Q, Real.log (ℓ : ℝ) / (ℓ : ℝ)
              ≤ (12 * α) * (Real.log (y : ℝ) + 1) := mul_le_mul_of_nonneg_left (le_trans hQ_le_M1 hM1_ub) (by positivity)
            _ = 12 + 12 / Real.log (y : ℝ) := by dsimp only [α]; field_simp [hlogy_pos.ne']
            _ ≤ 24 := by
                have hdiv : 12 / Real.log (y : ℝ) ≤ 12 := by rw [div_le_iff₀ hlogy_pos]; linarith
                linarith
        exact le_trans hprod_le (Real.exp_le_exp.mpr hexp_arg)
      have hz_rpow_le : (z : ℝ) ^ (-α) ≤ Real.exp (-26) := by
        rw [Real.rpow_def_of_pos hz_posR]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [α]
        rw [show Real.log (z : ℝ) * -(1 / Real.log (y : ℝ)) = -(Real.log (z : ℝ) / Real.log (y : ℝ)) by ring]
        have : 26 ≤ Real.log (z : ℝ) / Real.log (y : ℝ) := (le_div_iff₀ hlogy_pos).mpr h26logy
        linarith
      have hexp_m2 : Real.exp (-26) * Real.exp 24 ≤ 1 / 2 := by
        rw [← Real.exp_add, show (-26 : ℝ) + 24 = -2 by norm_num, Real.exp_neg]
        have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        have hinv : (Real.exp 2)⁻¹ ≤ 1 / 3 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h3
        linarith
      have hprod_le : ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α ≤ Real.exp 24 * P_all := by
        rw [hprod_α]; exact (div_le_iff₀ hPall_pos).mp hratio
      calc ∑ d ∈ M.divisors.filter (fun d ↦ ¬ d ≤ z), g d
          ≤ (z : ℝ) ^ (-α) * ∑ d ∈ M.divisors, g d * (d : ℝ) ^ α := hstep1
        _ ≤ Real.exp (-26) * (Real.exp 24 * P_all) :=
            mul_le_mul hz_rpow_le hprod_le (Finset.sum_nonneg fun d hd ↦
              mul_nonneg (hg_pos d (dvd_trans (Nat.mem_divisors.mp hd).1 hM_dvd_P)).le
                (Real.rpow_nonneg (Nat.cast_nonneg d) _)) (Real.exp_pos _).le
        _ = (Real.exp (-26) * Real.exp 24) * P_all := by ring
        _ ≤ (1 / 2 : ℝ) * P_all := mul_le_mul_of_nonneg_right hexp_m2 hPall_pos.le
    linarith

private theorem sum_by_parts_Icc_uss (A f : ℕ → ℝ) {a N : ℕ} (haN : a ≤ N) :
    ∑ k ∈ Finset.Icc a N, (A k - A (k - 1)) * f k =
      A N * f N - A (a - 1) * f a + ∑ k ∈ Finset.Ico a N, A k * (f k - f (k + 1)) := by
  induction N, haN using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, add_zero]; ring
  | succ m hm ih =>
    have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel,
      Finset.sum_Ico_succ_top hm]; ring

/-- **[Block 3 — T2 (Explicit Mertens' Second Theorem Lower Bound)]**:
For all `3 ≤ a ≤ N`, `log(log N / log a) - 15 / (2 * log a) ≤ ∑_{a ≤ p ≤ N, p prime} 1 / p`. -/
theorem mertens_second_lower {a N : ℕ} (ha : 3 ≤ a) (haN : a ≤ N) :
    Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (15 : ℝ) / (2 * Real.log (a : ℝ)) ≤
      ∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  set f : ℕ → ℝ := fun k ↦ 1 / Real.log (k : ℝ)
  have hlog_pos : ∀ k : ℕ, 2 ≤ k → 0 < Real.log (k : ℝ) := fun k hk ↦
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hfa : 0 < f a := one_div_pos.mpr (hlog_pos a (by omega))
  have hfN : 0 < f N := one_div_pos.mpr (hlog_pos N (by omega))
  have hsum_eq : ∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ k ∈ Finset.Icc a N, (M₁ k - M₁ (k - 1)) * f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : 2 ≤ k := le_trans (by omega) (Finset.mem_Icc.mp hk).1
    have hlog_ne : Real.log (k : ℝ) ≠ 0 := (hlog_pos k hk2).ne'
    have hins : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    dsimp only [M₁, f]
    rw [hins, Finset.filter_insert]
    by_cases hpr : k.Prime
    · rw [ite_eq_left hpr, ite_eq_left hpr,
        Finset.sum_insert (by simp only [Finset.mem_filter, Finset.mem_Icc]; omega),
        add_sub_cancel_right]
      field_simp [hlog_ne]
    · rw [ite_eq_right hpr, ite_eq_right hpr, sub_self, zero_mul]
  rw [hsum_eq, sum_by_parts_Icc_uss M₁ f haN]
  have htele_f : ∑ k ∈ Finset.Ico a N, (f k - f (k + 1)) = f a - f N := by
    simpa only [sub_neg_eq_add, neg_add_eq_sub] using Finset.sum_Ico_sub (f := fun k ↦ -f k) haN
  have htele_log : ∑ k ∈ Finset.Ico a N,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) := by
    rw [Finset.sum_Ico_sub (f := fun k ↦ Real.log (Real.log (k : ℝ))) haN,
      Real.log_div (hlog_pos N (by omega)).ne' (hlog_pos a (by omega)).ne']
  have hMN : 1 - (11 / 4 : ℝ) * f N ≤ M₁ N * f N := by
    have h1 := mul_le_mul_of_nonneg_right (mertens_first_bounds (show 2 ≤ N by omega)).1 hfN.le
    have h2 : (Real.log (N : ℝ) - 11 / 4) * f N = 1 - (11 / 4 : ℝ) * f N := by
      dsimp only [f]; field_simp [(hlog_pos N (by omega)).ne']
    linarith
  have hMa : M₁ (a - 1) * f a ≤ 1 + f a := by
    have hlog_le : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log (a : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < a - 1 by omega)) (by exact_mod_cast Nat.sub_le a 1)
    have hMa_ub : M₁ (a - 1) ≤ Real.log (a : ℝ) + 1 :=
      by linarith [(mertens_first_bounds (show 2 ≤ a - 1 by omega)).2]
    have h1 := mul_le_mul_of_nonneg_right hMa_ub hfa.le
    have h2 : (Real.log (a : ℝ) + 1) * f a = 1 + f a := by
      dsimp only [f]; field_simp [(hlog_pos a (by omega)).ne']
    linarith
  have hsum_lb : Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (15 / 4 : ℝ) * (f a - f N) ≤
      ∑ k ∈ Finset.Ico a N, M₁ k * (f k - f (k + 1)) := by
    have hterm : ∀ k ∈ Finset.Ico a N,
        (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
          (15 / 4 : ℝ) * (f k - f (k + 1)) ≤ M₁ k * (f k - f (k + 1)) := fun k hk ↦ by
      have hk3 : 3 ≤ k := le_trans ha (Finset.mem_Ico.mp hk).1
      have hu : 0 < Real.log (k : ℝ) := hlog_pos k (by omega)
      have hv : 0 < Real.log ((k + 1 : ℕ) : ℝ) := hlog_pos (k + 1) (by omega)
      have huv : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
      have hdf_nn : 0 ≤ f k - f (k + 1) := sub_nonneg.mpr (one_div_le_one_div_of_le hu huv)
      have hM1k : (Real.log (k : ℝ) - 11 / 4) * (f k - f (k + 1)) ≤ M₁ k * (f k - f (k + 1)) :=
        mul_le_mul_of_nonneg_right (mertens_first_bounds (show 2 ≤ k by omega)).1 hdf_nn
      have hloglog : Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) ≤
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hv hu)
        rw [Real.log_div hv.ne' hu.ne'] at h
        have : Real.log ((k + 1 : ℕ) : ℝ) / Real.log (k : ℝ) - 1 =
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) := by
          field_simp [hu.ne']
        linarith
      have hdiff_le1 : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have h := Real.log_le_sub_one_of_pos (div_pos (by exact_mod_cast Nat.succ_pos k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk_pos)
        rw [Real.log_div (by exact_mod_cast Nat.succ_ne_zero k) hk_pos.ne'] at h
        have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
          push_cast; field_simp [hk_pos.ne']; ring
        have h1k : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
        linarith
      have hid : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) / Real.log (k : ℝ) -
          Real.log (k : ℝ) * (f k - f (k + 1)) =
          (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (f k - f (k + 1)) := by
        dsimp only [f]; field_simp [hu.ne', hv.ne']
      have hmul_le : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) * (f k - f (k + 1)) ≤
          1 * (f k - f (k + 1)) := mul_le_mul_of_nonneg_right hdiff_le1 hdf_nn
      linarith
    calc Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (15 / 4 : ℝ) * (f a - f N)
        = ∑ k ∈ Finset.Ico a N,
            ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) -
              (15 / 4 : ℝ) * (f k - f (k + 1))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htele_log, htele_f]
      _ ≤ ∑ k ∈ Finset.Ico a N, M₁ k * (f k - f (k + 1)) := Finset.sum_le_sum hterm
  have h15_eq : (15 : ℝ) / (2 * Real.log (a : ℝ)) = (15 / 2 : ℝ) * f a := by dsimp only [f]; ring
  rw [h15_eq]; linarith

/-- **[Block 3 — T3 (Explicit Mertens' Second Theorem Lower Bound for `p ≡ 1 (mod 3)`)]**:
For all `5 ≤ a ≤ N`,
`(1 / 2) * log(log N / log a) - 19 / log a ≤ ∑_{a ≤ p ≤ N, p prime, p ≡ 1 [3]} 1 / p`. -/
theorem mertens_mod3_one_lower {a N : ℕ} (ha : 5 ≤ a) (haN : a ≤ N) :
    (1 / 2 : ℝ) * Real.log (Real.log (N : ℝ) / Real.log (a : ℝ)) - (19 : ℝ) / Real.log (a : ℝ) ≤
      ∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 1), (1 : ℝ) / (p : ℝ) := by
  have hpart : (Finset.Icc a N).filter Nat.Prime =
      (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 1) ∪
      (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hap, hpN⟩, hpr⟩
      have hne3 : p ≠ 3 := by omega
      have hmod0 : p % 3 ≠ 0 := fun h0 ↦
        hne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      rcases (show p % 3 = 1 ∨ p % 3 = 2 by omega) with h1 | h2
      · exact Or.inl ⟨⟨hap, hpN⟩, hpr, h1⟩
      · exact Or.inr ⟨⟨hap, hpN⟩, hpr, h2⟩
    · rintro (⟨hI, hpr, _⟩ | ⟨hI, hpr, _⟩) <;> exact ⟨hI, hpr⟩
  have hdisj : Disjoint ((Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 1))
      ((Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 2)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hsplit : ∑ p ∈ (Finset.Icc a N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 1), (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ (Finset.Icc a N).filter (fun p ↦ p.Prime ∧ p % 3 = 2), (1 : ℝ) / (p : ℝ)) := by
    rw [hpart, Finset.sum_union hdisj]
  have hlo := mertens_second_lower (show 3 ≤ a by omega) haN
  have hhi := mertens_mod3_two_upper ha haN
  have hconst : (15 : ℝ) / (2 * Real.log (a : ℝ)) + (23 / 2 : ℝ) / Real.log (a : ℝ) =
      (19 : ℝ) / Real.log (a : ℝ) := by ring
  linarith

/-! ### Block 4 — Unconditional Selberg Sieve Bound for `3 ∣ v_q(n) + 1` -/

private abbrev P_forbid_cub_uss (ℓ r : ℕ) : Prop :=
  r = 0 ∨ (ℓ % 3 = 1 ∧ (r ^ 2 + r + 1) % ℓ = 0)

private theorem card_P_forbid_cub_uss {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) :
    ((Finset.range ℓ).filter (P_forbid_cub_uss ℓ)).card = if ℓ % 3 = 1 then 3 else 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  by_cases hmod : ℓ % 3 = 1
  · rw [ite_eq_left hmod]
    set S₀ : Finset ℕ := {0}
    set S₁ : Finset ℕ := (Finset.range ℓ).filter (fun r ↦ r ≠ 0 ∧ (r ^ 2 + r + 1) % ℓ = 0)
    have hunion : (Finset.range ℓ).filter (P_forbid_cub_uss ℓ) = S₀ ∪ S₁ := by
      ext r
      simp only [S₀, S₁, P_forbid_cub_uss, Finset.mem_filter, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_range, hmod, true_and]
      constructor
      · rintro ⟨hrlt, rfl | hdiv⟩
        · exact Or.inl rfl
        · by_cases hr0 : r = 0
          · exact Or.inl hr0
          · exact Or.inr ⟨hrlt, hr0, hdiv⟩
      · rintro (rfl | ⟨hrlt, _, hdiv⟩)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨hrlt, Or.inr hdiv⟩
    have hdisj : Disjoint S₀ S₁ :=
      Finset.disjoint_left.mpr fun r hr0 hr1 ↦ (Finset.mem_filter.mp hr1).2.1 (Finset.mem_singleton.mp hr0)
    have hS₁_card : S₁.card = 2 := by
      have hroots := card_roots_phi_prime_zmod Nat.prime_three hℓ (by rw [Nat.ModEq]; omega)
      change (Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦
        (∑ i ∈ Finset.range 3, (a : ZMod ℓ) ^ i) = 0)).card = 2 at hroots
      rw [← hroots]
      refine Finset.card_bij
        (fun r (hr : r ∈ S₁) ↦ Units.mk0 (r : ZMod ℓ) (by
          intro h0
          rcases Finset.mem_filter.mp hr with ⟨hrlt, hr0, _⟩
          have hdvd : ℓ ∣ r := (ZMod.natCast_eq_zero_iff r ℓ).mp h0
          have := Nat.le_of_dvd (by omega) hdvd
          have := Finset.mem_range.mp hrlt
          omega)) ?_ ?_ ?_
      · intro r hr
        rcases Finset.mem_filter.mp hr with ⟨_, _, hdiv⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.val_mk0,
          Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
        have hcast : (1 + (r : ZMod ℓ) + (r : ZMod ℓ) ^ 2) = ((r ^ 2 + r + 1 : ℕ) : ZMod ℓ) := by
          push_cast; ring
        rw [hcast, ZMod.natCast_eq_zero_iff]
        exact Nat.dvd_of_mod_eq_zero hdiv
      · intro r₁ hr₁ r₂ hr₂ heq
        have hval : (r₁ : ZMod ℓ) = (r₂ : ZMod ℓ) := by
          simpa only [Units.val_mk0] using congrArg Units.val heq
        have hmeq : r₁ ≡ r₂ [MOD ℓ] := (ZMod.natCast_eq_natCast_iff r₁ r₂ ℓ).mp hval
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
        rw [Nat.ModEq, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmeq
        exact hmeq
      · intro a ha
        have hsum0 : ∑ i ∈ Finset.range 3, (a : ZMod ℓ) ^ i = 0 := (Finset.mem_filter.mp ha).2
        set r : ℕ := (a : ZMod ℓ).val
        have hrlt : r < ℓ := ZMod.val_lt (a : ZMod ℓ)
        have hrcast : (r : ZMod ℓ) = (a : ZMod ℓ) := ZMod.natCast_zmod_val (a : ZMod ℓ)
        have hr0 : r ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero] at hrcast; exact a.ne_zero hrcast.symm
        have hdiv : (r ^ 2 + r + 1) % ℓ = 0 := by
          have hz0 : ((r ^ 2 + r + 1 : ℕ) : ZMod ℓ) = 0 := by
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsum0
            push_cast; rw [hrcast]; linear_combination hsum0
          exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ ℓ).mp hz0)
        refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hr0, hdiv⟩, ?_⟩
        apply Units.ext
        simpa only [Units.val_mk0] using hrcast
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hS₁_card]
  · rw [ite_eq_right hmod]
    have heq : (Finset.range ℓ).filter (P_forbid_cub_uss ℓ) = {0} := by
      ext r
      simp only [P_forbid_cub_uss, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h2 ↦ absurd h2.1 hmod), fun hr ↦ ⟨by omega, Or.inl hr⟩⟩
    rw [heq, Finset.card_singleton]

private theorem geom_sum_three_dvd_sigma_uss {q e : ℕ} (hq : q.Prime) (h3 : 3 ∣ e + 1) :
    q ^ 2 + q + 1 ∣ σ 1 (q ^ e) := by
  rcases h3 with ⟨m, hm⟩
  rw [sigma_one_prime_pow hq, hm]
  have hgeom : ∀ k : ℕ, (∑ i ∈ Finset.range 3, q ^ i) * (∑ t ∈ Finset.range k, q ^ (3 * t)) =
      ∑ i ∈ Finset.range (3 * k), q ^ i := by
    intro k
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
    | succ k ih =>
      rw [Finset.sum_range_succ (fun t ↦ q ^ (3 * t)) k, mul_add, ih, Nat.mul_succ,
        Finset.sum_range_add, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, add_comm]
  have h3sum : ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]; ring
  exact ⟨∑ t ∈ Finset.range m, q ^ (3 * t), by rw [← h3sum, hgeom m]⟩

private theorem three_dvd_exp_succ_avoids_forbid_uss {n q ℓ : ℕ}
    (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors) (h3 : 3 ∣ n.factorization q + 1)
    (hℓ : ℓ.Prime) (hℓ5 : 5 ≤ ℓ) (hℓ_lt : ℓ < n.minFac) :
    ¬ P_forbid_cub_uss ℓ (q % ℓ) := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hmf_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hq)
  rintro (h0 | ⟨_, hmod⟩)
  · have hdvd : ℓ ∣ q := Nat.dvd_of_mod_eq_zero h0
    have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq_pr).mp hdvd
    omega
  · have hq_mod : (q ^ 2 + q + 1) % ℓ = 0 := by
      have hqm : q ≡ q % ℓ [MOD ℓ] := (Nat.mod_modEq q ℓ).symm
      have hpoly : q ^ 2 + q + 1 ≡ (q % ℓ) ^ 2 + (q % ℓ) + 1 [MOD ℓ] :=
        ((hqm.pow 2).add hqm).add_right 1
      change (q ^ 2 + q + 1) % ℓ = ((q % ℓ) ^ 2 + (q % ℓ) + 1) % ℓ at hpoly
      rw [hpoly, hmod]
    have hℓ_dvd_phi : ℓ ∣ q ^ 2 + q + 1 := Nat.dvd_of_mod_eq_zero hq_mod
    have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
      rw [← hσn, sigma_one_eq_prod_primeFactors hperf.2.ne']
      exact Finset.dvd_prod_of_mem _ hq
    have hℓ_dvd_2n : ℓ ∣ 2 * n :=
      dvd_trans hℓ_dvd_phi (dvd_trans (geom_sum_three_dvd_sigma_uss hq_pr h3) hσ_dvd)
    have hℓ_dvd_n : ℓ ∣ n := (hℓ.dvd_mul.mp hℓ_dvd_2n).resolve_left fun h2 ↦ by
      have := Nat.le_of_dvd (by decide) h2; omega
    have hmf_le_ℓ : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ.two_le hℓ_dvd_n
    omega

/-- **[Block 4 — Unconditional Selberg Sieve Upper Bound for `3 ∣ v_q(n) + 1`]**:
There exist unconditional constants `P₀ : ℕ` and `C₃ > 0` such that for every odd perfect
number `n` with `P₀ ≤ n.minFac` and every `X ≥ n.minFac`,
`#{q ∈ n.primeFactors : q ≤ X ∧ 3 ∣ v_q(n) + 1} ≤ C₃ * X / (log n.minFac)²`. -/
theorem opn_three_dvd_exp_succ_selberg_card_le :
    ∃ P₀ : ℕ, ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
      ∀ X : ℕ, n.minFac ≤ X →
        (((n.primeFactors.filter (fun q ↦ q ≤ X ∧ 3 ∣ n.factorization q + 1)).card : ℝ) ≤
          C₃ * (X : ℝ) / (Real.log (n.minFac : ℝ)) ^ 2) := by
  obtain ⟨Cτ, hCτ_pos, hτ⟩ := tau_le_const_mul_rpow (δ := (1 : ℝ) / 20) (by norm_num)
  have hlog5_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  set P₀ : ℕ := Nat.ceil (Real.exp 600)
  set c_L : ℝ := (1 / 2 : ℝ) * Real.exp (-(91 / 2 : ℝ) / Real.log 5) / (200 * Real.log 5) ^ 2
  have hcL_pos : 0 < c_L := by positivity
  set C₃ : ℝ := 1 / c_L + Cτ ^ 4 * (225 / 4)
  have hC₃_pos : 0 < C₃ := by positivity
  refine ⟨P₀, C₃, hC₃_pos, fun n _ hperf hP₀ X hX ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hexp600_le : Real.exp 600 ≤ (p₁ : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hP₀)
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := lt_of_lt_of_le (Real.exp_pos 600) hexp600_le
  have hlogp₁_ge : (600 : ℝ) ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 600) hexp600_le
    rwa [Real.log_exp] at h
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  have hp₁_ge_601 : 601 ≤ p₁ := by
    have h := Real.add_one_le_exp (600 : ℝ)
    have h601 : (601 : ℝ) ≤ (p₁ : ℝ) := by linarith
    exact_mod_cast h601
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  set z : ℕ := min (p₁ - 1) ⌊(X : ℝ) ^ ((1 : ℝ) / 3)⌋₊
  have hp₁_rpow_le_pred : (p₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ ((p₁ - 1 : ℕ) : ℝ) := by
    have hpred_nn : (0 : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcube : (p₁ : ℝ) ≤ ((p₁ - 1 : ℕ) : ℝ) ^ 3 := by
      have hcast : ((p₁ - 1 : ℕ) : ℝ) = (p₁ : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hp3 : (3 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast (show 3 ≤ p₁ by omega)
      have hfac : ((p₁ : ℝ) - 1) ^ 3 - (p₁ : ℝ) =
          ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 + 11 * ((p₁ : ℝ) - 3) + 5 := by ring
      have hnn : 0 ≤ ((p₁ : ℝ) - 3) ^ 3 + 6 * ((p₁ : ℝ) - 3) ^ 2 + 11 * ((p₁ : ℝ) - 3) + 5 := by
        have h0 : 0 ≤ (p₁ : ℝ) - 3 := by linarith
        positivity
      linarith
    have h := Real.rpow_le_rpow hp₁_pos.le hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hpred_nn, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
      Real.rpow_one] at h
  have hp₁_fl_le_z : ⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ ≤ z :=
    le_min (Nat.floor_le_of_le hp₁_rpow_le_pred)
      (Nat.floor_mono (Real.rpow_le_rpow hp₁_pos.le (by exact_mod_cast hX) (by norm_num)))
  have hz_ge_rpow4 : (p₁ : ℝ) ^ ((1 : ℝ) / 4) ≤ (z : ℝ) := by
    have hp13_ge : (201 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [Real.rpow_def_of_pos hp₁_pos]
      have h1 : (200 : ℝ) ≤ Real.log (p₁ : ℝ) * (1 / 3) := by linarith
      linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * (1 / 3))]
    have hz_ge_half : (1 / 2 : ℝ) * (p₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (z : ℝ) := by
      have hfl : (p₁ : ℝ) ^ ((1 : ℝ) / 3) - 1 < (⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) :=
        Nat.sub_one_lt_floor _
      have hle : (⌊(p₁ : ℝ) ^ ((1 : ℝ) / 3)⌋₊ : ℝ) ≤ (z : ℝ) := by exact_mod_cast hp₁_fl_le_z
      linarith
    have h2_le_p12 : (2 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [Real.rpow_def_of_pos hp₁_pos]
      have h1 : (50 : ℝ) ≤ Real.log (p₁ : ℝ) * (1 / 12) := by linarith
      linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * (1 / 12))]
    have hsplit : (p₁ : ℝ) ^ ((1 : ℝ) / 3) = (p₁ : ℝ) ^ ((1 : ℝ) / 4) * (p₁ : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_add hp₁_pos]; norm_num
    nlinarith [Real.rpow_pos_of_pos hp₁_pos ((1 : ℝ) / 4)]
  have hz1 : 1 ≤ z := by
    have h1 : (1 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ p₁ by omega)) (by norm_num)
    exact_mod_cast (le_trans h1 hz_ge_rpow4)
  have hz_posR : (0 : ℝ) < (z : ℝ) := Nat.cast_pos.mpr hz1
  have hz_le_X13 : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 3) :=
    le_trans (by exact_mod_cast min_le_right (p₁ - 1) _) (Nat.floor_le (Real.rpow_nonneg hX_posR.le _))
  set y : ℕ := ⌊(z : ℝ) ^ ((1 : ℝ) / 26)⌋₊
  have hz26_ge : (p₁ : ℝ) ^ ((1 : ℝ) / 104) ≤ (z : ℝ) ^ ((1 : ℝ) / 26) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hp₁_pos.le _) hz_ge_rpow4 (by norm_num : (0 : ℝ) ≤ 1 / 26)
    rwa [← Real.rpow_mul hp₁_pos.le, show ((1 : ℝ) / 4) * ((1 : ℝ) / 26) = 1 / 104 by norm_num] at h
  have hp104_ge : (6 : ℝ) ≤ (p₁ : ℝ) ^ ((1 : ℝ) / 104) := by
    rw [Real.rpow_def_of_pos hp₁_pos]
    have h1 : (5 : ℝ) ≤ Real.log (p₁ : ℝ) * (1 / 104) := by linarith
    linarith [Real.add_one_le_exp (Real.log (p₁ : ℝ) * (1 / 104))]
  have hy_ge5 : 5 ≤ y := by
    have h5 : (5 : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 26) := by linarith
    exact Nat.le_floor h5
  have hy_ge_half : (1 / 2 : ℝ) * (p₁ : ℝ) ^ ((1 : ℝ) / 104) ≤ (y : ℝ) := by
    have hfl : (z : ℝ) ^ ((1 : ℝ) / 26) - 1 < (y : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hlogy_ge : (1 / 200 : ℝ) * Real.log (p₁ : ℝ) ≤ Real.log (y : ℝ) := by
    have hlog := Real.log_le_log (by positivity) hy_ge_half
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hp₁_pos _).ne',
      Real.log_rpow hp₁_pos, one_div, Real.log_inv] at hlog
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hy_le_z : y ≤ z := by
    have h1 : (z : ℝ) ^ ((1 : ℝ) / 26) ≤ (z : ℝ) := by
      have h := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hz1 : (1 : ℝ) ≤ (z : ℝ))
        (by norm_num : (1 : ℝ) / 26 ≤ 1)
      rwa [Real.rpow_one] at h
    exact Nat.floor_le_of_le h1
  set P_set : Finset ℕ := (Finset.Icc 5 y).filter Nat.Prime
  have hP_info : ∀ ℓ ∈ P_set, ℓ.Prime ∧ 5 ≤ ℓ ∧ ℓ < p₁ := fun ℓ hℓ ↦ by
    rcases Finset.mem_filter.mp hℓ with ⟨hℓI, hℓ_pr⟩
    rcases Finset.mem_Icc.mp hℓI with ⟨h5, hly⟩
    have hz_lt : z < p₁ := lt_of_le_of_lt (min_le_left _ _) (by omega)
    exact ⟨hℓ_pr, h5, lt_of_le_of_lt (le_trans hly hy_le_z) hz_lt⟩
  have hS_sub : n.primeFactors.filter (fun q ↦ q ≤ X ∧ 3 ∣ n.factorization q + 1) ⊆
      (Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_cub_uss ℓ (m % ℓ)) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqn, hqX, h3⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hqn).one_le, hqX⟩,
        fun ℓ hℓ ↦ three_dvd_exp_succ_avoids_forbid_uss hperf hqn h3
          (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2.1 (hP_info ℓ hℓ).2.2⟩
  have hsieve := selberg_sieve_upper_bound P_forbid_cub_uss P_set (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) X z hz1
    (fun ℓ hℓ ↦ by
      rw [card_P_forbid_cub_uss (hP_info ℓ hℓ).1 (hP_info ℓ hℓ).2.1]
      have h5 := (hP_info ℓ hℓ).2.1; split_ifs <;> omega)
  dsimp only at hsieve
  set ω_loc : ℕ → ℕ := fun ℓ ↦ if ℓ % 3 = 1 then 3 else 1
  set P : ℕ := ∏ ℓ ∈ P_set, ℓ
  set D : Finset ℕ := P.divisors.filter (· ≤ z)
  have hcard_le_sieve :
      ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ 3 ∣ n.factorization q + 1)).card : ℝ) ≤
      (X : ℝ) / (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))) +
      (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 := by
    have h1 : ((n.primeFactors.filter (fun q ↦ q ≤ X ∧ 3 ∣ n.factorization q + 1)).card : ℝ) ≤
        (((Finset.Icc 1 X).filter (fun m ↦ ∀ ℓ ∈ P_set, ¬ P_forbid_cub_uss ℓ (m % ℓ))).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card hS_sub
    have hL_eq : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_cub_uss ℓ)).card : ℝ) /
            ((ℓ : ℝ) - (((Finset.range ℓ).filter (P_forbid_cub_uss ℓ)).card : ℝ)) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ)) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_uss (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [card_P_forbid_cub_uss (hP_info ℓ hℓP).1 (hP_info ℓ hℓP).2.1]
    have hE_eq : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors,
          (((Finset.range ℓ).filter (P_forbid_cub_uss ℓ)).card : ℝ) =
        ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
      have hℓP : ℓ ∈ P_set :=
        (prod_primeFactors_eq_self_of_dvd_prod_primes_uss (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1).2.2.1 hℓ
      rw [card_P_forbid_cub_uss (hP_info ℓ hℓP).1 (hP_info ℓ hℓP).2.1]
    rw [hL_eq, hE_eq] at hsieve
    exact le_trans h1 hsieve
  set Lz : ℝ := ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) / ((ℓ : ℝ) - (ω_loc ℓ : ℝ))
  have hLz_lb : c_L * (Real.log (p₁ : ℝ)) ^ 2 ≤ Lz := by
    have hrank := selberg_L_rankin_lower_bound hz1 (P_set := P_set)
      (fun ℓ hℓ ↦ ⟨(hP_info ℓ hℓ).1, (hP_info ℓ hℓ).2.1⟩) Finset.Subset.rfl
    dsimp only at hrank
    have hsum_ω : ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) =
        (∑ ℓ ∈ P_set, (1 : ℝ) / (ℓ : ℝ)) +
        2 * ∑ ℓ ∈ (Finset.Icc 5 y).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % 3 = 1), (1 : ℝ) / (ℓ : ℝ) := by
      have hfilt_eq : (Finset.Icc 5 y).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % 3 = 1) =
          P_set.filter (fun ℓ ↦ ℓ % 3 = 1) := by
        ext ℓ; simp only [P_set, Finset.mem_filter, and_assoc]
      rw [hfilt_eq, Finset.sum_filter (s := P_set), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [ω_loc]; split_ifs <;> push_cast <;> ring
    have hm1 := mertens_second_lower (show 3 ≤ 5 by decide) hy_ge5
    have hm2 := mertens_mod3_one_lower le_rfl hy_ge5
    have hsum_lb : 2 * Real.log (Real.log (y : ℝ) / Real.log (5 : ℝ)) -
        (91 / 2 : ℝ) / Real.log (5 : ℝ) ≤ ∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ) := by
      rw [hsum_ω]
      have hconst : (15 : ℝ) / (2 * Real.log (5 : ℝ)) + 2 * ((19 : ℝ) / Real.log (5 : ℝ)) =
          (91 / 2 : ℝ) / Real.log (5 : ℝ) := by ring
      linarith
    have hrat_pos : 0 < Real.log (y : ℝ) / Real.log (5 : ℝ) :=
      div_pos (lt_of_lt_of_le (by positivity) hlogy_ge) hlog5_pos
    have hexp_lb : Real.exp (-(91 / 2 : ℝ) / Real.log 5) * (Real.log (y : ℝ) / Real.log 5) ^ 2 ≤
        Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) := by
      have hrew : Real.exp (-(91 / 2 : ℝ) / Real.log 5) * (Real.log (y : ℝ) / Real.log 5) ^ 2 =
          Real.exp (2 * Real.log (Real.log (y : ℝ) / Real.log 5) - (91 / 2 : ℝ) / Real.log 5) := by
        rw [sub_eq_add_neg, Real.exp_add,
          show (2 : ℝ) * Real.log (Real.log (y : ℝ) / Real.log 5) =
            Real.log ((Real.log (y : ℝ) / Real.log 5) ^ 2) by rw [Real.log_pow]; norm_num,
          Real.exp_log (pow_pos hrat_pos 2), mul_comm]
        congr 2; ring
      rw [hrew]
      exact Real.exp_le_exp.mpr hsum_lb
    have hsq_le : ((1 / 200 : ℝ) * Real.log (p₁ : ℝ) / Real.log 5) ^ 2 ≤
        (Real.log (y : ℝ) / Real.log 5) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hlogy_ge hlog5_pos.le) 2
    have hcL_eq : c_L * (Real.log (p₁ : ℝ)) ^ 2 =
        (1 / 2 : ℝ) * (Real.exp (-(91 / 2 : ℝ) / Real.log 5) *
          ((1 / 200 : ℝ) * Real.log (p₁ : ℝ) / Real.log 5) ^ 2) := by
      dsimp only [c_L]; ring
    rw [hcL_eq]
    calc _ ≤ (1 / 2 : ℝ) * (Real.exp (-(91 / 2 : ℝ) / Real.log 5) * (Real.log (y : ℝ) / Real.log 5) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (Real.exp_pos _).le) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * Real.exp (∑ ℓ ∈ P_set, (ω_loc ℓ : ℝ) / (ℓ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_lb (by norm_num)
      _ ≤ Lz := hrank
  have hmain_ub : (X : ℝ) / Lz ≤ (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    have hdiv := div_le_div_of_nonneg_left hX_posR.le (by positivity : 0 < c_L * (Real.log (p₁ : ℝ)) ^ 2) hLz_lb
    have heq : (X : ℝ) / (c_L * (Real.log (p₁ : ℝ)) ^ 2) =
        (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by field_simp [hcL_pos.ne', hlogp₁_pos.ne']
    linarith
  have herr_ub : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
      Cτ ^ 4 * (225 / 4) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    have hterm_ω : ∀ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤ Cτ ^ 2 * (z : ℝ) ^ ((1 : ℝ) / 10) := fun d hd ↦ by
      have hdP : d ∣ P := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hdz : d ≤ z := (Finset.mem_filter.mp hd).2
      obtain ⟨hd_pos, hd_sf, _, _⟩ :=
        prod_primeFactors_eq_self_of_dvd_prod_primes_uss (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1) hdP
      have hcard_div : d.divisors.card = 2 ^ d.primeFactors.card := by
        rw [Nat.card_divisors hd_pos.ne']
        have hcongr : ∏ ℓ ∈ d.primeFactors, (d.factorization ℓ + 1) = ∏ _ℓ ∈ d.primeFactors, 2 := by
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
      have hω_le_3 : ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤ (3 : ℝ) ^ d.primeFactors.card := by
        calc _ ≤ ∏ _ℓ ∈ d.primeFactors, (3 : ℝ) :=
              Finset.prod_le_prod₀ (fun ℓ _ ↦ Nat.cast_nonneg _) fun ℓ _ ↦ by
                dsimp only [ω_loc]; split_ifs <;> norm_num
          _ = (3 : ℝ) ^ d.primeFactors.card := Finset.prod_const _
      have h3_le_div2 : (3 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) ^ 2 := by
        rw [hcard_div]; push_cast; rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num : (3 : ℝ) ≤ 2 ^ 2) _
      have hτ_d := hτ d hd_pos
      have hτ_sq : (d.divisors.card : ℝ) ^ 2 ≤ Cτ ^ 2 * (d : ℝ) ^ ((1 : ℝ) / 10) := by
        have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hτ_d 2
        rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg d),
          show ((1 : ℝ) / 20) * ((2 : ℕ) : ℝ) = 1 / 10 by norm_num] at hsq
        exact hsq
      have hd_le_z : (d : ℝ) ^ ((1 : ℝ) / 10) ≤ (z : ℝ) ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow (Nat.cast_nonneg d) (by exact_mod_cast hdz) (by norm_num)
      exact le_trans (le_trans hω_le_3 h3_le_div2)
        (le_trans hτ_sq (mul_le_mul_of_nonneg_left hd_le_z (sq_nonneg Cτ)))
    have hD_card : (D.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D ⊆ Finset.Icc 1 z := fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdP, hdz⟩
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hdP).1
          (prime_prod_pos_uss (fun ℓ hℓ ↦ (hP_info ℓ hℓ).1)), hdz⟩
      have hle := Finset.card_le_card hsub
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
      exact_mod_cast hle
    have hsum_le : ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) ≤
        Cτ ^ 2 * (z : ℝ) ^ ((11 : ℝ) / 10) := by
      calc ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)
          ≤ ∑ _d ∈ D, (Cτ ^ 2 * (z : ℝ) ^ ((1 : ℝ) / 10)) := Finset.sum_le_sum hterm_ω
        _ = (D.card : ℝ) * (Cτ ^ 2 * (z : ℝ) ^ ((1 : ℝ) / 10)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (Cτ ^ 2 * (z : ℝ) ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_right hD_card (by positivity)
        _ = Cτ ^ 2 * ((z : ℝ) ^ (1 : ℝ) * (z : ℝ) ^ ((1 : ℝ) / 10)) := by rw [Real.rpow_one]; ring
        _ = Cτ ^ 2 * (z : ℝ) ^ ((11 : ℝ) / 10) := by rw [← Real.rpow_add hz_posR]; norm_num
    have hsq_le : (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 ≤
        Cτ ^ 4 * (X : ℝ) ^ ((11 : ℝ) / 15) := by
      have hsum_nn : 0 ≤ ∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have h1 := pow_le_pow_left₀ hsum_nn hsum_le 2
      have h2 : (Cτ ^ 2 * (z : ℝ) ^ ((11 : ℝ) / 10)) ^ 2 = Cτ ^ 4 * (z : ℝ) ^ ((11 : ℝ) / 5) := by
        rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((z : ℝ) ^ _), ← Real.rpow_mul hz_posR.le]
        norm_num
      have h3 : (z : ℝ) ^ ((11 : ℝ) / 5) ≤ (X : ℝ) ^ ((11 : ℝ) / 15) := by
        have hz13 := Real.rpow_le_rpow hz_posR.le hz_le_X13 (by norm_num : (0 : ℝ) ≤ 11 / 5)
        rwa [← Real.rpow_mul hX_posR.le, show ((1 : ℝ) / 3) * (11 / 5) = 11 / 15 by norm_num] at hz13
      rw [h2] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
    have hlog_ub : (Real.log (p₁ : ℝ)) ^ 2 ≤ (225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15) := by
      have hlogp_le_X : Real.log (p₁ : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hp₁_pos (by exact_mod_cast hX)
      have hlogX_le : Real.log (X : ℝ) ≤ (15 / 2 : ℝ) * (X : ℝ) ^ ((2 : ℝ) / 15) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_posR ((2 : ℝ) / 15))
        rw [Real.log_rpow hX_posR] at h
        linarith
      have hsq := pow_le_pow_left₀ hlogp₁_pos.le (le_trans hlogp_le_X hlogX_le) 2
      rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hX_posR.le] at hsq
      norm_num at hsq ⊢; linarith
    rw [le_div_iff₀ (pow_pos hlogp₁_pos 2)]
    calc (∑ d ∈ D, ∏ ℓ ∈ d.primeFactors, (ω_loc ℓ : ℝ)) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2
        ≤ (Cτ ^ 4 * (X : ℝ) ^ ((11 : ℝ) / 15)) * ((225 / 4 : ℝ) * (X : ℝ) ^ ((4 : ℝ) / 15)) :=
          mul_le_mul hsq_le hlog_ub (sq_nonneg _) (by positivity)
      _ = Cτ ^ 4 * (225 / 4 : ℝ) * ((X : ℝ) ^ ((11 : ℝ) / 15) * (X : ℝ) ^ ((4 : ℝ) / 15)) := by ring
      _ = Cτ ^ 4 * (225 / 4 : ℝ) * (X : ℝ) := by
          rw [← Real.rpow_add hX_posR, show (11 : ℝ) / 15 + 4 / 15 = 1 by norm_num, Real.rpow_one]
  have hC₃_split : C₃ * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 =
      (1 / c_L) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 +
      Cτ ^ 4 * (225 / 4) * (X : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 := by
    dsimp only [C₃]; ring
  linarith

/-! ### Block 5 — Unconditional Regime II Super-Quadratic Spread, `K = 1` Super-Norton, & Anti-Spoof -/

private theorem geom_sum_quarter_le_uss (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k ≤ 4 / 3 := by
  have htele : (3 / 4 : ℝ) * ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k = 1 - (1 / 4 : ℝ) ^ K := by
    induction K with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, sub_self]
    | succ K ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  linarith

private theorem sum_biUnion_le_uss {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.biUnion_empty, Finset.sum_empty, le_refl]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ ↦ hf x
    linarith

private theorem dyadic_shell_cover_uss {A : Finset ℕ} {p₁ K : ℕ} (hp₁ : 1 ≤ p₁)
    (hA : ∀ q ∈ A, p₁ ≤ q ∧ q < 2 ^ K * p₁) :
    A ⊆ (Finset.range K).biUnion (fun k ↦ A.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)) := by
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

private theorem sum_inv_abundancy_opn_uss {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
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
  have hq_all : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ n.minFac ≤ q ∧ q ≤ nthLargestPrimeFactor n 1 :=
    fun q hq ↦
      ⟨Nat.prime_of_mem_primeFactors hq, Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq),
        Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le (Nat.dvd_of_mem_primeFactors hq),
        le_nthLargestPrimeFactor_one_of_mem hq⟩
  have hmf_mem : n.minFac ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_pos.ne').mpr ⟨hmf_pr, hmf_dvd⟩
  have hmf_le_P1 : n.minFac ≤ nthLargestPrimeFactor n 1 := (hq_all n.minFac hmf_mem).2.2.2
  have hab : Real.log 2 < (∑ q ∈ n.primeFactors, (1 : ℝ) / (q : ℝ)) + 1 / ((n.minFac : ℝ) - 1) := by
    have hreal : ((2 * ∏ q ∈ n.primeFactors, (q - 1) : ℕ) : ℝ) < ((∏ q ∈ n.primeFactors, q : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (abundancy_radical_totient_bound n hperf).2
    push_cast at hreal
    have hprod_pos : (0 : ℝ) < ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) :=
      Finset.prod_pos fun q hq ↦ by exact_mod_cast (show 0 < q - 1 by have := (hq_all q hq).1.two_le; omega)
    have hlog := Real.log_lt_log (by positivity) hreal
    rw [Real.log_mul (by norm_num) hprod_pos.ne',
      Real.log_prod fun q hq ↦ by exact_mod_cast (show q - 1 ≠ 0 by have := (hq_all q hq).1.two_le; omega),
      Real.log_prod fun q hq ↦ Nat.cast_ne_zero.mpr (hq_all q hq).1.ne_zero] at hlog
    have hlog_diff : Real.log 2 < ∑ q ∈ n.primeFactors, (Real.log (q : ℝ) - Real.log ((q - 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_sub_distrib]; linarith
    have hsum_log : Real.log 2 < ∑ q ∈ n.primeFactors, (1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ))) := by
      refine lt_of_lt_of_le hlog_diff (Finset.sum_le_sum fun q hq ↦ ?_)
      have hq2 := (hq_all q hq).1.two_le
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have hqm1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < q - 1 by omega)
      have h1 := Real.log_le_sub_one_of_pos (div_pos hq_pos hqm1_pos)
      rw [Real.log_div hq_pos.ne' hqm1_pos.ne'] at h1
      have hcast : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show q = (q - 1) + 1 by omega)
      have : (q : ℝ) / ((q - 1 : ℕ) : ℝ) - 1 = 1 / (q : ℝ) + (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) := by
        rw [hcast]; field_simp; ring
      linarith
    have htele : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
        ∑ k ∈ Finset.Icc a b, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
        1 / ((a - 1 : ℕ) : ℝ) - 1 / (b : ℝ) := by
      intro a b ha hab
      induction b, hab using Nat.le_induction with
      | base => simp only [Finset.Icc_self, Finset.sum_singleton]
      | succ m hm ih =>
        have hins : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih, Nat.add_sub_cancel]; ring
    have htail : ∑ q ∈ n.primeFactors, (1 / ((q - 1 : ℕ) : ℝ) - 1 / (q : ℝ)) ≤ 1 / ((n.minFac : ℝ) - 1) := by
      calc _ ≤ ∑ k ∈ Finset.Icc n.minFac (nthLargestPrimeFactor n 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun q hq ↦ Finset.mem_Icc.mpr ⟨(hq_all q hq).2.2.1, (hq_all q hq).2.2.2⟩)
              fun k hk _ ↦ sub_nonneg.mpr (one_div_le_one_div_of_le
                (by exact_mod_cast (show 0 < k - 1 by have := (Finset.mem_Icc.mp hk).1; omega))
                (by exact_mod_cast Nat.sub_le k 1))
        _ = 1 / ((n.minFac - 1 : ℕ) : ℝ) - 1 / (nthLargestPrimeFactor n 1 : ℝ) :=
            htele n.minFac (nthLargestPrimeFactor n 1) (by omega) hmf_le_P1
        _ ≤ _ := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
            linarith [show (0 : ℝ) ≤ 1 / (nthLargestPrimeFactor n 1 : ℝ) by positivity]
    rw [Finset.sum_add_distrib] at hsum_log; linarith
  exact ⟨hmf3, hmf_odd, hq_all, hab⟩

/-- **[Block 5 — T1 (Unconditional Super-Quadratic Regime II Spread Breaking `D = 2`)]**:
In Regime II (`2 < ∏_{q ∣ m} q / (q - 1)`), ZERO GRH is needed to break the quadratic `D = 2`
barrier: there exist unconditional `P₀ : ℕ` and `c₀ > 0` such that every Regime II odd perfect
number with `P₀ ≤ n.minFac` satisfies
`c₀ * (n.minFac)² * (log n.minFac)² ≤ P.p ≤ nthLargestPrimeFactor n 1`. -/
theorem opn_regime_two_super_quadratic_unconditional :
    ∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → ∀ P : OddPerfectParams n,
        P₀ ≤ n.minFac →
        (2 : ℚ) < (∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) →
        c₀ * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ 2 ≤ (P.p : ℝ) ∧
        c₀ * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ 2 ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
  obtain ⟨P₁, C₃, hC₃_pos, hSel⟩ := opn_three_dvd_exp_succ_selberg_card_le
  set P₀ : ℕ := max 5 P₁
  set c₀ : ℝ := 1 / (2 * ((8 / 3 : ℝ) * C₃ + 1 / 2))
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨P₀, c₀, hc₀_pos, fun n hodd hperf P hP₀ hRegII ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hp₁5 : 5 ≤ p₁ := le_trans (le_max_left 5 P₁) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp₁_pos : 0 < Real.log (p₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p₁ by omega))
  obtain ⟨_, hp₁_odd, hq_all, _⟩ := sum_inv_abundancy_opn_uss hodd hperf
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
  set A : Finset ℕ := P.m.primeFactors.filter (fun q ↦ P.m.factorization q = 1)
  set B : Finset ℕ := P.m.primeFactors.filter (fun q ↦ ¬ P.m.factorization q = 1)
  have hsplit_AB : ∑ q ∈ P.m.primeFactors, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) =
      (∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ 3) +
      (∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P.m.primeFactors (fun q ↦ P.m.factorization q = 1)]
    congr 1
    refine Finset.sum_congr rfl fun q hq ↦ by rw [(Finset.mem_filter.mp hq).2]
  have hB_ub : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) ≤
      (1 / 2 : ℝ) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by
    have hB_factor : ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ (2 * P.m.factorization q + 1) ≤
        (1 / (p₁ : ℝ) ^ 2) * ∑ q ∈ B, (1 : ℝ) / (q : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqm, hne1⟩
      have hq_pr := Nat.prime_of_mem_primeFactors hqm
      have hq_ge1 : 1 ≤ P.m.factorization q :=
        (hq_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
      have hq_ge2 : 2 ≤ P.m.factorization q := by omega
      have hp₁_le_q : p₁ ≤ q := (hq_all q (hpf_m_sub hqm)).2.2.1
      have hpow_nat : p₁ ^ 2 * q ^ 3 ≤ q ^ (2 * P.m.factorization q + 1) := by
        calc p₁ ^ 2 * q ^ 3 ≤ q ^ 2 * q ^ 3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp₁_le_q 2)
          _ = q ^ 5 := by ring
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
        1 / (2 * (p₁ : ℝ) ^ 4) := by
      calc _ ≤ (1 / (p₁ : ℝ) ^ 2) * (1 / (2 * (p₁ : ℝ) ^ 2)) :=
            le_trans hB_factor (mul_le_mul_of_nonneg_left (le_trans htele_r.le htele_half) (by positivity))
        _ = 1 / (2 * (p₁ : ℝ) ^ 4) := by ring
    have hstep2 : 1 / (2 * (p₁ : ℝ) ^ 4) ≤ (1 / 2 : ℝ) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hlog_le_p₁ (sq_nonneg (p₁ : ℝ))
      linarith [show (p₁ : ℝ) ^ 2 * (p₁ : ℝ) ^ 2 = (p₁ : ℝ) ^ 4 by ring]
    exact le_trans hstep1 hstep2
  have hA_ub : ∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ 3 ≤
      ((8 / 3 : ℝ) * C₃) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by
    set K : ℕ := n + 1
    set Sh : ℕ → Finset ℕ := fun k ↦ A.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)
    have hcov : A ⊆ (Finset.range K).biUnion Sh :=
      dyadic_shell_cover_uss (by omega) fun q hq ↦ by
        have hqm := (Finset.mem_filter.mp hq).1
        have hqn := hpf_m_sub hqm
        have hq_le_n : q ≤ n := Nat.le_of_dvd hperf.2 (Nat.dvd_of_mem_primeFactors hqn)
        have hlt2K : n < 2 ^ K := lt_trans (Nat.lt_succ_self n) Nat.lt_two_pow_self
        have h2K_le : 2 ^ K ≤ 2 ^ K * p₁ := Nat.le_mul_of_pos_right _ (by omega)
        exact ⟨(hq_all q hqn).2.2.1, lt_of_le_of_lt hq_le_n (lt_of_lt_of_le hlt2K h2K_le)⟩
    have hshell : ∀ k ∈ Finset.range K,
        ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ 3 ≤
        (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k := fun k _ ↦ by
      set Xk : ℕ := 2 ^ (k + 1) * p₁
      have hXk_ge : p₁ ≤ Xk := Nat.le_mul_of_pos_left p₁ (pow_pos (by decide) _)
      have hSh_sub : Sh k ⊆ n.primeFactors.filter (fun q ↦ q ≤ Xk ∧ 3 ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqA, _, hqlt⟩
        rcases Finset.mem_filter.mp hqA with ⟨hqm, hfm1⟩
        exact Finset.mem_filter.mpr
          ⟨hpf_m_sub hqm, le_of_lt hqlt, by rw [hfact_m q hqm, hfm1]⟩
      have hcard : ((Sh k).card : ℝ) ≤ C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hSh_sub)
          (hSel n hodd hperf (le_trans (le_max_right 5 P₁) hP₀) Xk hXk_ge)
      have hterm : ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ 3 ≤
          ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) := by
        calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ 3
            ≤ ∑ _q ∈ Sh k, (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) := Finset.sum_le_sum fun q hq ↦
              one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hq).2.1) 3)
          _ = ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have halg : (C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) =
          (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k := by
        dsimp only [Xk]
        push_cast
        have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        have h4 : ((1 / 4 : ℝ) ^ k) = 1 / ((2 : ℝ) ^ k) ^ 2 := by
          rw [one_div_pow, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
        rw [pow_succ, h4]
        field_simp [hp₁_pos.ne', hlogp₁_pos.ne', h2k_ne]
      calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ 3
          ≤ ((Sh k).card : ℝ) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) := hterm
        _ ≤ (C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) * (1 / ((2 ^ k * p₁ : ℕ) : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k := halg
    calc ∑ q ∈ A, (1 : ℝ) / (q : ℝ) ^ 3
        ≤ ∑ q ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (q : ℝ) ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ^ 3 :=
          sum_biUnion_le_uss (Finset.range K) Sh (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ 3)
            (fun _ ↦ by positivity)
      _ ≤ ∑ k ∈ Finset.range K,
            (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) * (1 / 4 : ℝ) ^ k :=
          Finset.sum_le_sum hshell
      _ = (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) *
            ∑ k ∈ Finset.range K, (1 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * C₃ / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2)) * (4 / 3) :=
          mul_le_mul_of_nonneg_left (geom_sum_quarter_le_uss K) (by positivity)
      _ = ((8 / 3 : ℝ) * C₃) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by ring
  have hcomb : (1 : ℝ) / ((P.p : ℝ) + 1) <
      ((8 / 3 : ℝ) * C₃ + 1 / 2) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by
    have hadd : ((8 / 3 : ℝ) * C₃) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) +
        (1 / 2 : ℝ) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) =
        ((8 / 3 : ℝ) * C₃ + 1 / 2) / ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) := by ring
    linarith
  have hp5 : (5 : ℝ) ≤ (P.p : ℝ) := by
    have : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    exact_mod_cast this
  have hPp_lb : c₀ * (p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2 ≤ (P.p : ℝ) := by
    rw [div_lt_div_iff₀ (by linarith) (by positivity)] at hcomb
    have h2p : (P.p : ℝ) + 1 ≤ 2 * (P.p : ℝ) := by linarith
    have hmul : (p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2 ≤
        (2 * ((8 / 3 : ℝ) * C₃ + 1 / 2)) * (P.p : ℝ) := by nlinarith
    have hc₀_eq : c₀ * (p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2 =
        ((p₁ : ℝ) ^ 2 * (Real.log (p₁ : ℝ)) ^ 2) / (2 * ((8 / 3 : ℝ) * C₃ + 1 / 2)) := by
      dsimp only [c₀]; ring
    rw [hc₀_eq, div_le_iff₀ (by positivity)]; linarith
  have hPp_le_P1 : (P.p : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
    exact_mod_cast le_nthLargestPrimeFactor_one_of_mem hp_mem_n
  exact ⟨hPp_lb, le_trans hPp_lb hPp_le_P1⟩

/-- **[Block 5 — T2 (Unconditional Finiteness of Regime II OPNs with `P₁(n) ≤ C p₁² (log p₁)^γ`)]**:
For every `C > 0` and every `γ < 2`, the set of Regime II odd perfect numbers satisfying
`P₁(n) ≤ C * (n.minFac)² * (log n.minFac)^γ` is unconditionally finite (ZERO GRH, ZERO `abc`). -/
theorem finite_regime_two_opn_sub_log_sq_unconditional {C γ : ℝ} (hC : 0 < C) (hγ : γ < 2) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ P : OddPerfectParams n,
      (2 : ℚ) < (∏ q ∈ P.m.primeFactors, (q : ℚ) / ((q : ℚ) - 1)) ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤
        C * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ γ}.Finite := by
  obtain ⟨P₀, c₀, hc₀_pos, hReg2⟩ := opn_regime_two_super_quadratic_unconditional
  have h2γ : 0 < 2 - γ := by linarith
  set L₀ : ℝ := (C / c₀) ^ (1 / (2 - γ)) + 1
  set B : ℕ := max (max 3 P₀) (Nat.ceil (Real.exp L₀))
  set M : ℕ := Nat.ceil (C * (B : ℝ) ^ 2 * max 1 ((Real.log (B : ℝ)) ^ γ))
  refine (dickson_odd_perfect_omega_le_finite M).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, P, hRegII, hP1_ub⟩
  refine ⟨hodd, hperf, ?_⟩
  obtain ⟨hmf3, _, hq_all, _⟩ := sum_inv_abundancy_opn_uss hodd hperf
  have hmf_le_B : n.minFac ≤ B := by
    by_contra hgt
    push Not at hgt
    have hP₀_le : P₀ ≤ n.minFac := le_trans (le_trans (le_max_right 3 P₀) (le_max_left _ _)) hgt.le
    have hP1_lb := (hReg2 n hodd hperf P hP₀_le hRegII).2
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
    have hineq : c₀ * (Real.log (n.minFac : ℝ)) ^ 2 ≤ C * (Real.log (n.minFac : ℝ)) ^ γ := by
      have h1 : c₀ * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ 2 ≤
          C * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ γ := le_trans hP1_lb hP1_ub
      have h2 : (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) * (n.minFac : ℝ) ^ 2 ≤
          (C * (Real.log (n.minFac : ℝ)) ^ γ) * (n.minFac : ℝ) ^ 2 := by linarith
      exact le_of_mul_le_mul_right h2 (pow_pos hp₁_pos 2)
    have hrpow_sub : (Real.log (n.minFac : ℝ)) ^ (2 - γ) ≤ C / c₀ := by
      rw [Real.rpow_sub hlog_pos, Real.rpow_two, div_le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos γ) hc₀_pos]
      linarith
    have hlog_le : Real.log (n.minFac : ℝ) ≤ (C / c₀) ^ (1 / (2 - γ)) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hlog_pos.le _) hrpow_sub (one_div_pos.mpr h2γ).le
      rwa [← Real.rpow_mul hlog_pos.le, mul_one_div_cancel h2γ.ne', Real.rpow_one] at h
    dsimp only [L₀] at hL₀_lt
    linarith
  have hP1_le_M : nthLargestPrimeFactor n 1 ≤ M := by
    have hlog_ge1 : 1 ≤ Real.log (n.minFac : ℝ) :=
      le_trans one_lt_log_three_uss.le (Real.log_le_log (by norm_num) (by exact_mod_cast hmf3))
    have hlog_le_B : Real.log (n.minFac : ℝ) ≤ Real.log (B : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < n.minFac by omega)) (by exact_mod_cast hmf_le_B)
    have hrpow_le : (Real.log (n.minFac : ℝ)) ^ γ ≤ max 1 ((Real.log (B : ℝ)) ^ γ) := by
      by_cases hγ0 : 0 ≤ γ
      · exact le_trans (Real.rpow_le_rpow (by linarith) hlog_le_B hγ0) (le_max_right _ _)
      · push Not at hγ0
        exact le_trans (Real.rpow_le_one_of_one_le_of_nonpos hlog_ge1 hγ0.le) (le_max_left _ _)
    have hsq_le : (n.minFac : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmf_le_B) 2
    have hP1_R : (nthLargestPrimeFactor n 1 : ℝ) ≤
        C * (B : ℝ) ^ 2 * max 1 ((Real.log (B : ℝ)) ^ γ) := by
      calc (nthLargestPrimeFactor n 1 : ℝ)
          ≤ C * (n.minFac : ℝ) ^ 2 * (Real.log (n.minFac : ℝ)) ^ γ := hP1_ub
        _ ≤ C * (B : ℝ) ^ 2 * max 1 ((Real.log (B : ℝ)) ^ γ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq_le hC.le) hrpow_le
              (Real.rpow_nonneg (by linarith) _) (by positivity)
    exact Nat.le_of_lt_succ (by
      have hceil : C * (B : ℝ) ^ 2 * max 1 ((Real.log (B : ℝ)) ^ γ) ≤ (M : ℝ) := Nat.le_ceil _
      have hle : (nthLargestPrimeFactor n 1 : ℝ) ≤ (M : ℝ) := le_trans hP1_R hceil
      have hnat : nthLargestPrimeFactor n 1 ≤ M := by exact_mod_cast hle
      omega)
  have hsub : n.primeFactors ⊆ Finset.Icc 1 M := fun q hq ↦
    Finset.mem_Icc.mpr ⟨(hq_all q hq).1.one_le, le_trans (hq_all q hq).2.2.2 hP1_le_M⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  exact hcard

/-- **[Block 5 — T3 (100% Unconditional Super-Polynomial `K = 1` Super-Norton, ZERO GRH!)]**:
For every `β < 2`, there exist unconditional constants `P₀ : ℕ` and `c₀ > 0` such that every
odd perfect number `n` with `P₀ ≤ n.minFac` and at most `(n.minFac)^β` prime factors failing
`3 ∣ v_q(n) + 1` satisfies BOTH
`exp(c₀ * (log n.minFac)²) < nthLargestPrimeFactor n 1` and
`exp(c₀ * (log n.minFac)²) < omega n`. -/
theorem unconditional_super_norton_K1_superpoly {β : ℝ} (hβ : β < 2) :
    ∃ P₀ : ℕ, ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ n : ℕ, Odd n → Nat.Perfect n → P₀ ≤ n.minFac →
        (((n.primeFactors.filter (fun q ↦ ¬ (3 ∣ n.factorization q + 1))).card : ℝ) ≤
          (n.minFac : ℝ) ^ β) →
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (nthLargestPrimeFactor n 1 : ℝ) ∧
        Real.exp (c₀ * (Real.log (n.minFac : ℝ)) ^ 2) < (omega n : ℝ) := by
  obtain ⟨P₁, C₃, hC₃_pos, hSel⟩ := opn_three_dvd_exp_succ_selberg_card_le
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
  set c₁ : ℝ := δ / (24 * C₃)
  have hc₁_pos : 0 < c₁ := by positivity
  set c₀ : ℝ := c₁ / 2
  have hc₀_pos : 0 < c₀ := by positivity
  set L_thr : ℝ := max (max 4 (4 / ((γ - β) * δ))) (max (max (17 / δ) (2 / c₁)) (2 / (c₁ * δ)))
  set P₀ : ℕ := max (max 4 P₁) (Nat.ceil (Real.exp L_thr))
  refine ⟨P₀, c₀, hc₀_pos, fun n hodd hperf hP₀ hH ↦ ?_⟩
  set p₁ : ℕ := n.minFac
  have hP₁_le : P₁ ≤ p₁ := le_trans (le_trans (le_max_right 4 P₁) (le_max_left _ _)) hP₀
  have hp₁4 : 4 ≤ p₁ := le_trans (le_trans (le_max_left 4 P₁) (le_max_left _ _)) hP₀
  have hp₁_pos : (0 : ℝ) < (p₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_le : Real.exp L_thr ≤ (p₁ : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right (max 4 P₁) _) hP₀)
  have hlogp_ge : L_thr ≤ Real.log (p₁ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos L_thr) hexp_le
    rwa [Real.log_exp] at h
  have hlogp4 : 4 ≤ Real.log (p₁ : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogp_ge
  have hlogp_pos : 0 < Real.log (p₁ : ℝ) := by linarith
  obtain ⟨hmf3, _, hq_all, hab⟩ := sum_inv_abundancy_opn_uss hodd hperf
  set H : Finset ℕ := n.primeFactors.filter (fun q ↦ ¬ (3 ∣ n.factorization q + 1))
  set Y : ℝ := Real.exp (c₁ * (Real.log (p₁ : ℝ)) ^ 2)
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
        Real.log_le_log (div_pos (Real.log_pos (by exact_mod_cast (show 1 < U by omega))) hlogp_pos) hlogU_le
      have herr17 : (17 / 4 : ℝ) / Real.log (p₁ : ℝ) ≤ δ / 4 := by
        have h17 : 17 / δ ≤ Real.log (p₁ : ℝ) :=
          le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
        rw [div_le_iff₀ hδ_pos] at h17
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
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
                (Real.rpow_nonneg hp₁_pos.le _)
      have h2 : (H.card : ℝ) / (p₁ : ℝ) ^ γ ≤ (p₁ : ℝ) ^ (β - γ) := by
        rw [Real.rpow_sub hp₁_pos]
        exact div_le_div_of_nonneg_right hH (Real.rpow_nonneg hp₁_pos.le _)
      have h3 : (p₁ : ℝ) ^ (β - γ) ≤ δ / 4 := by
        rw [Real.rpow_def_of_pos hp₁_pos,
          show Real.log (p₁ : ℝ) * (β - γ) = -((γ - β) * Real.log (p₁ : ℝ)) by ring, Real.exp_neg]
        have harg : 4 / δ ≤ (γ - β) * Real.log (p₁ : ℝ) := by
          have hge : 4 / ((γ - β) * δ) ≤ Real.log (p₁ : ℝ) :=
            le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogp_ge
          rw [div_le_iff₀ (mul_pos hγβ_pos hδ_pos)] at hge
          rw [div_le_iff₀ hδ_pos]; linarith
        have hexp : 4 / δ ≤ Real.exp ((γ - β) * Real.log (p₁ : ℝ)) :=
          le_trans harg (by linarith [Real.add_one_le_exp ((γ - β) * Real.log (p₁ : ℝ))])
        rw [inv_eq_one_div]
        have hinv := one_div_le_one_div_of_le (by positivity) hexp
        rwa [one_div_div] at hinv
      exact le_trans (le_trans h1 h2) h3
    linarith
  have hS3_sum : ∑ q ∈ n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ 3 ∣ n.factorization q + 1),
      (1 : ℝ) / (q : ℝ) ≤ δ / 4 := by
    set S3 := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ 3 ∣ n.factorization q + 1)
    set K : ℕ := Nat.ceil (c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2) + 1
    set Sh : ℕ → Finset ℕ := fun k ↦ S3.filter (fun q ↦ 2 ^ k * p₁ ≤ q ∧ q < 2 ^ (k + 1) * p₁)
    have hXY_lt : X_Y < 2 ^ K * p₁ := by
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hK_ge : c₁ * (Real.log (p₁ : ℝ)) ^ 2 ≤ (K : ℝ) * Real.log 2 := by
        have h1 : c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 ≤ (K : ℝ) :=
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
    have hcov : S3 ⊆ (Finset.range K).biUnion Sh :=
      dyadic_shell_cover_uss (by omega) fun q hq ↦ by
        rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY, _⟩
        exact ⟨(hq_all q hqn).2.2.1, lt_of_le_of_lt hqXY hXY_lt⟩
    have hshell : ∀ k ∈ Finset.range K,
        ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤ 2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2 := fun k _ ↦ by
      set Xk : ℕ := 2 ^ (k + 1) * p₁
      have hXk_ge : p₁ ≤ Xk := Nat.le_mul_of_pos_left p₁ (pow_pos (by decide) _)
      have hSh_sub : Sh k ⊆ n.primeFactors.filter (fun q ↦ q ≤ Xk ∧ 3 ∣ n.factorization q + 1) := by
        intro q hq
        rcases Finset.mem_filter.mp hq with ⟨hqS3, _, hqlt⟩
        rcases Finset.mem_filter.mp hqS3 with ⟨hqn, _, h3⟩
        exact Finset.mem_filter.mpr ⟨hqn, le_of_lt hqlt, h3⟩
      have hcard : ((Sh k).card : ℝ) ≤ C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2 :=
        le_trans (by exact_mod_cast Finset.card_le_card hSh_sub)
          (hSel n hodd hperf hP₁_le Xk hXk_ge)
      have hterm : ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) ≤ ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
        calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
            ≤ ∑ _q ∈ Sh k, (1 : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := Finset.sum_le_sum fun q hq ↦
              one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (Finset.mem_filter.mp hq).2.1)
          _ = ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have halg : (C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) / ((2 ^ k * p₁ : ℕ) : ℝ) =
          2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2 := by
        dsimp only [Xk]; push_cast; rw [pow_succ]
        have h2k_ne : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        field_simp [hp₁_pos.ne', hlogp_pos.ne', h2k_ne]
      calc ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ)
          ≤ ((Sh k).card : ℝ) / ((2 ^ k * p₁ : ℕ) : ℝ) := hterm
        _ ≤ (C₃ * (Xk : ℝ) / (Real.log (p₁ : ℝ)) ^ 2) / ((2 ^ k * p₁ : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hcard (by positivity)
        _ = 2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2 := halg
    have hK_le : (K : ℝ) ≤ 3 * c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
      have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have hceil_lt : ((Nat.ceil (c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2) : ℕ) : ℝ) <
          c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hinv_log2 : c₁ * (Real.log (p₁ : ℝ)) ^ 2 / Real.log 2 ≤
          2 * c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
        rw [div_le_iff₀ hlog2_pos]
        nlinarith [half_lt_log_two_uss, mul_pos hc₁_pos (pow_pos hlogp_pos 2)]
      have h2_le : 2 ≤ c₁ * (Real.log (p₁ : ℝ)) ^ 2 := by
        have h2c : 2 / c₁ ≤ Real.log (p₁ : ℝ) :=
          le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
        rw [div_le_iff₀ hc₁_pos] at h2c
        have hsq : Real.log (p₁ : ℝ) ≤ (Real.log (p₁ : ℝ)) ^ 2 := by nlinarith
        nlinarith
      dsimp only [K]; push_cast; linarith
    calc ∑ q ∈ S3, (1 : ℝ) / (q : ℝ)
        ≤ ∑ q ∈ (Finset.range K).biUnion Sh, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ Sh k, (1 : ℝ) / (q : ℝ) :=
          sum_biUnion_le_uss (Finset.range K) Sh (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
            (fun _ ↦ by positivity)
      _ ≤ ∑ _k ∈ Finset.range K, (2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2) := Finset.sum_le_sum hshell
      _ = (K : ℝ) * (2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * c₁ * (Real.log (p₁ : ℝ)) ^ 2) * (2 * C₃ / (Real.log (p₁ : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ = δ / 4 := by dsimp only [c₁]; field_simp [hC₃_pos.ne', hlogp_pos.ne']; ring
  have hlo_cov : ∑ q ∈ n.primeFactors.filter (· ≤ X_Y), (1 : ℝ) / (q : ℝ) ≤
      (∑ q ∈ H, (1 : ℝ) / (q : ℝ)) +
      (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ 3 ∣ n.factorization q + 1), (1 : ℝ) / (q : ℝ)) := by
    set S3 := n.primeFactors.filter (fun q ↦ q ≤ X_Y ∧ 3 ∣ n.factorization q + 1)
    have hsub : n.primeFactors.filter (· ≤ X_Y) ⊆ H ∪ S3 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqn, hqXY⟩
      by_cases h3 : 3 ∣ n.factorization q + 1
      · exact Finset.mem_union_right H (Finset.mem_filter.mpr ⟨hqn, hqXY, h3⟩)
      · exact Finset.mem_union_left S3 (Finset.mem_filter.mpr ⟨hqn, h3⟩)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ)) hsub
      fun _ _ _ ↦ by positivity
    have h2 := Finset.sum_union_inter (s₁ := H) (s₂ := S3) (f := fun q : ℕ ↦ (1 : ℝ) / (q : ℝ))
    have hnn : 0 ≤ ∑ q ∈ H ∩ S3, (1 : ℝ) / (q : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hpred : 1 / ((p₁ : ℝ) - 1) ≤ δ / 4 := by
    have h1 : Real.log (p₁ : ℝ) ≤ (p₁ : ℝ) - 1 := Real.log_le_sub_one_of_pos hp₁_pos
    have h2 : 1 / ((p₁ : ℝ) - 1) ≤ 1 / Real.log (p₁ : ℝ) := one_div_le_one_div_of_le hlogp_pos h1
    have h17 : 17 / δ ≤ Real.log (p₁ : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hlogp_ge
    rw [div_le_iff₀ hδ_pos] at h17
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
          one_div_le_one_div_of_le hY_pos (le_of_lt (Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq).2)))
      _ = (Shi.card : ℝ) / Y := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hShi_card_gt : δ * Y < (Shi.card : ℝ) := by
    have h := lt_of_lt_of_le hShi_gt hShi_le
    rwa [lt_div_iff₀ hY_pos] at h
  have hδY_ge : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) ≤ δ * Y := by
    have h2cd : 2 / (c₁ * δ) ≤ Real.log (p₁ : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogp_ge
    rw [div_le_iff₀ (mul_pos hc₁_pos hδ_pos)] at h2cd
    have h1δ_le : 1 / δ ≤ c₀ * (Real.log (p₁ : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hδ_pos]
      have hsq : Real.log (p₁ : ℝ) ≤ (Real.log (p₁ : ℝ)) ^ 2 := by nlinarith
      dsimp only [c₀]; nlinarith
    have hexp_ge : 1 / δ ≤ Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) :=
      le_trans h1δ_le (by linarith [Real.add_one_le_exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2)])
    have hY_sq : Y = Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) * Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) := by
      dsimp only [Y, c₀]; rw [← Real.exp_add]; congr 1; ring
    rw [hY_sq]
    have h1 : 1 ≤ δ * Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hexp_ge hδ_pos.le
      rwa [mul_one_div_cancel hδ_pos.ne'] at h
    nlinarith [Real.exp_pos (c₀ * (Real.log (p₁ : ℝ)) ^ 2)]
  have hShi_ne : Shi.Nonempty := Finset.card_pos.mp (by
    have hpos : (0 : ℝ) < (Shi.card : ℝ) := lt_trans (mul_pos hδ_pos hY_pos) hShi_card_gt
    exact_mod_cast hpos)
  obtain ⟨q₀, hq₀⟩ := hShi_ne
  have hP1_gt : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < (nthLargestPrimeFactor n 1 : ℝ) := by
    have hexp_lt_Y : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < Y := by
      dsimp only [Y, c₀]; exact Real.exp_lt_exp.mpr (by nlinarith [pow_pos hlogp_pos 2])
    have hY_lt_q₀ : Y < (q₀ : ℝ) := Nat.lt_of_floor_lt (not_le.mp (Finset.mem_filter.mp hq₀).2)
    have hq₀_le : (q₀ : ℝ) ≤ (nthLargestPrimeFactor n 1 : ℝ) := by
      exact_mod_cast (hq_all q₀ (Finset.mem_filter.mp hq₀).1).2.2.2
    linarith
  have hω_gt : Real.exp (c₀ * (Real.log (p₁ : ℝ)) ^ 2) < (omega n : ℝ) := by
    have hle : (Shi.card : ℝ) ≤ (omega n : ℝ) := by
      unfold omega; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    linarith
  exact ⟨hP1_gt, hω_gt⟩

/-- **[Block 5 — T4 (Pure-`ℕ` Descartes Anti-Spoof Filter)]**:
Verifies on Descartes' spoof `198585576189 = 3² · 7² · 11² · 13² · 19² · 61` that
`3 ∣ descartesSpoofNat`, `descartesSpoofNat.minFac = 3`, `omega = 6`, `P₁ = 61`, exactly `5` of
its `6` prime factors satisfy `3 ∣ v_q + 1`, and `¬ Nat.Perfect descartesSpoofNat`. -/
theorem descartesSpoof_selberg_super_norton_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    3 ∣ descartesSpoofNat ∧
    descartesSpoofNat.minFac = 3 ∧
    omega descartesSpoofNat = 6 ∧
    nthLargestPrimeFactor descartesSpoofNat 1 = 61 ∧
    (descartesSpoofNat.primeFactors.filter (fun q ↦ 3 ∣ descartesSpoofNat.factorization q + 1)).card = 5 ∧
    ¬ Nat.Perfect descartesSpoofNat := by
  obtain ⟨hNeq, hmf, hω, hP1, _, _, _, _, _, _, _, hnotperf⟩ := descartesSpoof_mertens_norton_filter
  have h3dvd : 3 ∣ descartesSpoofNat := by rw [hNeq]; decide
  have hfilt : descartesSpoofNat.primeFactors.filter
      (fun q ↦ 3 ∣ descartesSpoofNat.factorization q + 1) = {3, 7, 11, 13, 19} := by
    have hval : ∀ r : ℕ, r.Prime → r ^ 2 ∣ descartesSpoofNat → ¬ (r ^ 3 ∣ descartesSpoofNat) →
        descartesSpoofNat.factorization r = 2 := fun r hr h2 h3 ↦ by
      have hge := (hr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mp h2
      have hlt : ¬ (3 ≤ descartesSpoofNat.factorization r) := fun h ↦
        h3 ((hr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mpr h)
      omega
    have hv3 : descartesSpoofNat.factorization 3 = 2 :=
      hval 3 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
    have hv7 : descartesSpoofNat.factorization 7 = 2 :=
      hval 7 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
    have hv11 : descartesSpoofNat.factorization 11 = 2 :=
      hval 11 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
    have hv13 : descartesSpoofNat.factorization 13 = 2 :=
      hval 13 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
    have hv19 : descartesSpoofNat.factorization 19 = 2 :=
      hval 19 (by norm_num) (by rw [hNeq]; norm_num) (by rw [hNeq]; norm_num)
    have hv61 : descartesSpoofNat.factorization 61 = 1 := by
      have hpr : Nat.Prime 61 := by norm_num
      have h1 : 1 ≤ descartesSpoofNat.factorization 61 :=
        (hpr.dvd_iff_one_le_factorization (by rw [hNeq]; omega)).mp (by rw [hNeq]; norm_num)
      have h2 : ¬ (2 ≤ descartesSpoofNat.factorization 61) := fun h ↦
        (by rw [hNeq]; norm_num : ¬ (61 ^ 2 ∣ descartesSpoofNat))
          ((hpr.pow_dvd_iff_le_factorization (by rw [hNeq]; omega)).mpr h)
      omega
    ext q
    rw [Finset.mem_filter, descartesSpoofNat_primeFactors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h3⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [hv61] at h3; norm_num at h3
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hv3]⟩
      · exact ⟨Or.inr (Or.inl rfl), by rw [hv7]⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by rw [hv11]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by rw [hv13]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by rw [hv19]⟩
  exact ⟨hNeq, h3dvd, hmf, hω, hP1, by rw [hfilt]; decide, hnotperf⟩

end Strategy.Proofs
