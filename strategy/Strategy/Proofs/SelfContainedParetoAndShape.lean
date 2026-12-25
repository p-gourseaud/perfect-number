module

public import Strategy.Proofs.SelfContainedSigmaGraphObstructions
public import Strategy.Proofs.TierCCorridorCrushAndNoOpnReduction
public import Strategy.Proofs.RadicalRegimeWorldRecordSub43
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Self-Contained Product-*abc*: Audit Theorems (Pareto, Finiteness, Shape, Restricted Hypothesis)

**HONESTY NOTICE.** Everything below is *conditional* on a hypothesis of the form
`SelfContainedOddProductABCStmt η C₀` (call it `H(η, C₀)`), or its restriction
`SelfContainedEulerABCStmt η C₀`. `H` is a **[CONJECTURE / near-tautological]**: it quantifies
over *all* σ-closed odd systems, and the unconditional results of this file show that it is
far stronger than anything needed for `no_odd_perfect` (it forces finiteness of σ-closed odd
squares, a lopsided shape on all σ-closed Euler systems, …).  Nothing here is progress towards
`PerfectNumber.no_odd_perfect`; these are *audit* theorems that measure how strong `H` is.

Contents:
* **T2** `selfContained_even_exp_rpow_bound`, `selfContained_closed_odd_squares_finite`:
  `H(η, C₀)` ⇒ `X^(1-3η) < C₀^3` for σ-closed odd squares; finiteness for `η < 1/3`.
* **T3** `selfContained_euler_shape` (+ corollaries `…_alpha_ge_five_bound`,
  `…_alpha_one_narrow_band`): the shape lemma for σ-closed Euler systems.
* **T1** `odd_perfect_pow_lt_of_pareto_bound`, `odd_perfect_pareto_of_selfContainedOddProductABC`,
  and `no_odd_perfect_of_selfContainedOddProductABC_{tenth_535,fifth_184,quarter_8}`: Pareto
  generalisation of Theorem 5.2 with rational `η = u / v` and pure-`ℕ` exponents, using the
  `37/62` radical record.
* **T4** `SelfContainedEulerABCStmt` (restricted hypothesis) and Theorem 5.2 under it.
-/

public section

namespace Strategy.Proofs

open Assumptions Assumptions.Proofs ArithmeticFunction Finset
open scoped sigma

/-! ### Block 1 — Local re-proofs of private helpers -/

private theorem pareto_sigma_pos {q e : ℕ} (hq : q.Prime) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

/-- Radical bound valid for every self-contained odd-sigma system (no parity condition):
`rad(∏ (q-1) q σ(q^a)) < (∏ q)^2`. -/
theorem selfContained_radical_lt_sq {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) :
    radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (∏ q ∈ S, q) ^ 2 := by
  set A := ∏ q ∈ S, (q - 1)
  set R := ∏ q ∈ S, q
  set W := ∏ q ∈ S, σ 1 (q ^ a q)
  have hA_pos : 0 < A := Finset.prod_pos fun q hq ↦ by have := (hSC.2.1 q hq).1.two_le; omega
  have hR_pos : 0 < R := Finset.prod_pos fun q hq ↦ (hSC.2.1 q hq).1.pos
  have hW_pos : 0 < W := Finset.prod_pos fun q hq ↦ pareto_sigma_pos (hSC.2.1 q hq).1
  have h2_dvd_A : 2 ∣ A := by
    obtain ⟨q₀, hq₀⟩ := hSC.1
    rcases (hSC.2.1 q₀ hq₀).2.1 with ⟨t, ht⟩
    exact dvd_trans ⟨t, by omega⟩ (Finset.dvd_prod_of_mem (fun q ↦ q - 1) hq₀)
  have hprod_eq : ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) = A * R * W := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hpf_sub : (A * R * W).primeFactors ⊆ (A * R).primeFactors := by
    intro r hr
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    refine (Nat.mem_primeFactors_of_ne_zero (mul_ne_zero hA_pos.ne' hR_pos.ne')).mpr ⟨hr_pr, ?_⟩
    rcases hr_pr.dvd_mul.mp hr_dvd with hAR | hW
    · exact hAR
    · have hr_rad : r ∣ radical W := by
        unfold radical
        exact Finset.dvd_prod_of_mem id
          ((Nat.mem_primeFactors_of_ne_zero hW_pos.ne').mpr ⟨hr_pr, hW⟩)
      rcases hr_pr.dvd_mul.mp (dvd_trans hr_rad hSC.2.2.1) with h2 | hR
      · have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_two).mp h2
        rw [hr2]
        exact dvd_mul_of_dvd_left h2_dvd_A R
      · exact dvd_mul_of_dvd_right hR A
  have hrad_le_AR : radical (A * R * W) ≤ A * R := by
    have h1 : radical (A * R * W) ≤ radical (A * R) := by
      unfold radical
      exact Finset.prod_le_prod_of_subset_of_one_le hpf_sub fun r hr _ ↦
        (Nat.prime_of_mem_primeFactors hr).one_le
    exact le_trans h1 (Nat.le_of_dvd (mul_pos hA_pos hR_pos)
      (radical_dvd_self (mul_ne_zero hA_pos.ne' hR_pos.ne')).1)
  have hA_lt_R : A < R := by
    obtain ⟨q₀, hq₀⟩ := hSC.1
    rw [show A = (q₀ - 1) * ∏ q ∈ S.erase q₀, (q - 1) from
        (Finset.mul_prod_erase S (fun q ↦ q - 1) hq₀).symm,
      show R = q₀ * ∏ q ∈ S.erase q₀, q from (Finset.mul_prod_erase S id hq₀).symm]
    have hrest_pos : 0 < ∏ q ∈ S.erase q₀, q :=
      Finset.prod_pos fun q hq ↦ (hSC.2.1 q (Finset.mem_of_mem_erase hq)).1.pos
    have hrest_le : ∏ q ∈ S.erase q₀, (q - 1) ≤ ∏ q ∈ S.erase q₀, q :=
      Finset.prod_le_prod fun q _ ↦ Nat.sub_le q 1
    calc
      (q₀ - 1) * ∏ q ∈ S.erase q₀, (q - 1) ≤ (q₀ - 1) * ∏ q ∈ S.erase q₀, q :=
        Nat.mul_le_mul_left _ hrest_le
      _ < q₀ * ∏ q ∈ S.erase q₀, q :=
        Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (hSC.2.1 q₀ hq₀).1.pos one_pos) hrest_pos
  rw [hprod_eq]
  calc
    radical (A * R * W) ≤ A * R := hrad_le_AR
    _ < R * R := Nat.mul_lt_mul_of_pos_right hA_lt_R hR_pos
    _ = R ^ 2 := (sq R).symm

/-- `∏ q^(a q + 1) = (∏ q^(a q)) * ∏ q`. -/
theorem prod_pow_succ_eq_mul (S : Finset ℕ) (a : ℕ → ℕ) :
    ∏ q ∈ S, q ^ (a q + 1) = (∏ q ∈ S, q ^ a q) * ∏ q ∈ S, q := by
  calc
    ∏ q ∈ S, q ^ (a q + 1) = ∏ q ∈ S, (q ^ a q * q) :=
      Finset.prod_congr rfl fun q _ ↦ pow_succ q (a q)
    _ = _ := Finset.prod_mul_distrib

/-- Every odd perfect number gives a self-contained odd-sigma system with `N = n`,
`R = rad n`, `v₂ = 1` exactly, and `|S| = ω(n)`. -/
theorem odd_perfect_selfContainedSigma_data {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    SelfContainedOddSigma n.primeFactors (fun q ↦ n.factorization q) ∧
    (∏ q ∈ n.primeFactors, q ^ (n.factorization q)) = n ∧
    (∏ q ∈ n.primeFactors, q) = radical n ∧
    (∏ q ∈ n.primeFactors, σ 1 (q ^ (n.factorization q))).factorization 2 = 1 ∧
    n.primeFactors.card = omega n := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hS_ne : n.primeFactors.Nonempty := by
    have h4 : 4 ≤ omega n := four_le_omega n hodd hperf
    exact Finset.card_pos.mp (by unfold omega at h4; omega)
  have hall : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 1 ≤ n.factorization q := fun q hq ↦ by
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    exact ⟨hq_pr, Odd.of_dvd_nat hodd hq_dvd, (hq_pr.dvd_iff_one_le_factorization hn0).mp hq_dvd⟩
  have hfac : ∏ q ∈ n.primeFactors, q ^ (n.factorization q) = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hprod_σ : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    have hm := isMultiplicative_sigma.multiplicative_factorization (σ 1) hn0
    rw [Finsupp.prod, Nat.support_factorization] at hm
    rw [← hm, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have h2_not_mem : 2 ∉ n.primeFactors := fun h2 ↦
    (Nat.not_odd_iff_even.mpr even_two) (hall 2 h2).2.1
  have hrad_2n : radical (2 * n) = 2 * radical n := by
    unfold radical
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hn0,
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert h2_not_mem]
  have hv2 : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization 2 = 1 := by
    rw [hprod_σ, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply,
      Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun h ↦ h2_not_mem
        ((Nat.mem_primeFactors_of_ne_zero hn0).mpr ⟨Nat.prime_two, h⟩)), add_zero]
  refine ⟨⟨hS_ne, hall, ?_, hv2.le⟩, hfac, rfl, hv2, rfl⟩
  rw [hprod_σ, hrad_2n]
  exact dvd_rfl

/-! ### Block 2 — Core inequality `N^(1-η) < C₀ R^(1+η)` -/

/-- **Core inequality** (real `η`): any bound `X^(1-η) ≤ C₀ · rad(∏ (q-1) q σ)` on a
self-contained odd-sigma system yields `N^(1-η) < C₀ · R^(1+η)`, where `N = ∏ q^(a q)` and
`R = ∏ q`.  Uses the unconditional strict radical bound `rad(…) < R²`. -/
theorem selfContained_core_rpow {η C₀ : ℝ} {S : Finset ℕ} {a : ℕ → ℕ}
    (hC : 0 < C₀) (hSC : SelfContainedOddSigma S a)
    (hbound : ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η) ≤
      C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)) :
    ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (1 - η) < C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 + η) := by
  have hR_pos : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ (hSC.2.1 q hq).1.pos
  have hN_pos : (0 : ℝ) < ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ pow_pos (hSC.2.1 q hq).1.pos _
  have hlt : (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ) <
      ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast selfContained_radical_lt_sq hSC
  rw [prod_pow_succ_eq_mul S a, Nat.cast_mul, Real.mul_rpow hN_pos.le hR_pos.le] at hbound
  have h2 : ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 =
      ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 + η) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η) := by
    rw [← Real.rpow_add hR_pos, show (1 + η) + (1 - η) = (2 : ℝ) by ring, Real.rpow_two]
  have hpos : (0 : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η) := (Real.rpow_pos_of_pos hR_pos _).le
  have hmul : ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (1 - η) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η) <
      (C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 + η)) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η) := by
    calc _ ≤ _ := hbound
      _ < C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ 2 := mul_lt_mul_of_pos_left hlt hC
      _ = _ := by rw [h2]; ring
  exact lt_of_mul_lt_mul_right hmul hpos

/-- Core inequality from the hypothesis `H(η, C₀)`. -/
theorem selfContained_core_rpow_of_stmt {η C₀ : ℝ} (hH : SelfContainedOddProductABCStmt η C₀)
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) :
    ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (1 - η) < C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 + η) := by
  obtain ⟨_, hC, hABC⟩ := hH
  exact selfContained_core_rpow hC hSC (hABC S a hSC.1 hSC.2.1 hSC.2.2.1 hSC.2.2.2)

private theorem pareto_rpow_one_sub_pow {x : ℝ} (hx : 0 ≤ x) {u v : ℕ} (hv : 0 < v)
    (huv : u ≤ v) : (x ^ (1 - (u : ℝ) / (v : ℝ))) ^ v = x ^ (v - u) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have : (1 - (u : ℝ) / (v : ℝ)) * (v : ℝ) = ((v - u : ℕ) : ℝ) := by
    rw [Nat.cast_sub huv]; field_simp
  rw [this, Real.rpow_natCast]

private theorem pareto_rpow_one_add_pow {x : ℝ} (hx : 0 ≤ x) {u v : ℕ} (hv : 0 < v) :
    (x ^ (1 + (u : ℝ) / (v : ℝ))) ^ v = x ^ (v + u) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have : (1 + (u : ℝ) / (v : ℝ)) * (v : ℝ) = ((v + u : ℕ) : ℝ) := by
    rw [Nat.cast_add]; field_simp
  rw [this, Real.rpow_natCast]

/-- **Core inequality, pure-`ℕ` exponents** (`η = u / v`, `u ≤ v`):
`N^(v-u) < C₀^v · R^(v+u)`. -/
theorem selfContained_core_nat {u v : ℕ} {C₀ : ℝ} {S : Finset ℕ} {a : ℕ → ℕ}
    (hv : 0 < v) (huv : u ≤ v) (hC : 0 < C₀) (hSC : SelfContainedOddSigma S a)
    (hbound : ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - (u : ℝ) / (v : ℝ)) ≤
      C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)) :
    ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (v - u) <
      C₀ ^ v * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (v + u) := by
  have h := selfContained_core_rpow hC hSC hbound
  have hN0 : (0 : ℝ) ≤ ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := Nat.cast_nonneg _
  have h' := pow_lt_pow_left₀ h (Real.rpow_nonneg hN0 _) hv.ne'
  rw [mul_pow, pareto_rpow_one_sub_pow hN0 hv huv, pareto_rpow_one_add_pow hR0 hv] at h'
  exact h'

/-! ### Block 3 — T2: finiteness of σ-closed odd squares (`v₂ = 0`) -/

/-- **T2 (falsifiability)**: under `H(η, C₀)` every σ-closed odd system with all exponents even
(`v₂ = 0`) satisfies `X^(1-3η) < C₀^3`, `X = ∏ q^(a q + 1)`.  [Uses `rad^3 < X^2`.] -/
theorem selfContained_even_exp_rpow_bound {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) (hev : ∀ q ∈ S, Even (a q)) :
    ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - 3 * η) < C₀ ^ 3 := by
  obtain ⟨_, hC, hABC⟩ := hH
  have hb := hABC S a hSC.1 hSC.2.1 hSC.2.2.1 hSC.2.2.2
  have hX_pos : (0 : ℝ) < ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ pow_pos (hSC.2.1 q hq).1.pos _
  have hcube : (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ) ^ 3 <
      ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast selfContained_v2_zero_radical_cube_lt_prod_sq hSC hev
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hb 3
  have h2 : (((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η)) ^ 3 =
      ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - 3 * η) *
        ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η)) 3,
      ← Real.rpow_mul hX_pos.le,
      show (1 - η) * ((3 : ℕ) : ℝ) = (1 - 3 * η) + 2 by push_cast; ring,
      Real.rpow_add hX_pos, Real.rpow_two]
  have h3 : (C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)) ^ 3 <
      C₀ ^ 3 * ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ 2 := by
    rw [mul_pow]; exact mul_lt_mul_of_pos_left hcube (pow_pos hC 3)
  have h4 : ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - 3 * η) *
        ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ 2 <
      C₀ ^ 3 * ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ 2 := by
    rw [← h2]; exact lt_of_le_of_lt h1 h3
  exact lt_of_mul_lt_mul_right h4 (by positivity)

/-- σ-closed odd squares: `n` whose prime-power system is self-contained (`SelfContainedOddSigma`)
with all exponents even (`v₂ = 0` branch). [Existence unknown; `n = 0, 1` excluded by
`S.Nonempty`.] -/
@[expose] def SigmaClosedOddSquare (n : ℕ) : Prop :=
  SelfContainedOddSigma n.primeFactors (fun q ↦ n.factorization q) ∧
    ∀ q ∈ n.primeFactors, Even (n.factorization q)

/-- **T2 (finiteness)**: `H(η, C₀)` with `η < 1/3` forces the set of σ-closed odd squares to be
FINITE — far stronger than what `no_odd_perfect` needs; this is the audit signal that
`H` is *near-tautological / [CONJECTURE]*, not a plausible route. -/
theorem selfContained_closed_odd_squares_finite {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) (hη3 : η < 1 / 3) :
    {n : ℕ | SigmaClosedOddSquare n}.Finite := by
  set c : ℝ := 1 - 3 * η with hc
  have hcpos : 0 < c := by rw [hc]; linarith
  refine (Set.finite_lt_nat (Nat.ceil ((C₀ ^ 3) ^ c⁻¹) + 1)).subset fun n hn ↦ ?_
  obtain ⟨hSC, hev⟩ := hn
  have hn0 : n ≠ 0 := by
    obtain ⟨q, hq⟩ := hSC.1
    exact (Nat.mem_primeFactors.mp hq).2.2
  have hbd := selfContained_even_exp_rpow_bound hH hSC hev
  have hfac : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  have hX : n ≤ ∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) := by
    rw [prod_pow_succ_eq_mul, hfac]
    exact Nat.le_mul_of_pos_right _ (Finset.prod_pos fun q hq ↦ (hSC.2.1 q hq).1.pos)
  have hnc : (n : ℝ) ^ c < C₀ ^ 3 :=
    lt_of_le_of_lt (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) hcpos.le) hbd
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) c) hnc (inv_pos.mpr hcpos)
  rw [Real.rpow_rpow_inv (Nat.cast_nonneg _) hcpos.ne'] at hlt
  have hceil := Nat.le_ceil ((C₀ ^ 3) ^ c⁻¹)
  have : (n : ℝ) < (Nat.ceil ((C₀ ^ 3) ^ c⁻¹) + 1 : ℕ) := by push_cast; linarith
  exact_mod_cast this

/-! ### Block 4 — T3: shape lemma for σ-closed Euler systems -/

private theorem pareto_nat_pow_rpow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) (y : ℝ) :
    (x ^ k) ^ y = x ^ ((k : ℝ) * y) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

/-- **T3 (shape lemma)**: under `H(η, C₀)`, a σ-closed system whose exponents are all even except
possibly at `p` is `N = p^α · m²` with `rad ≤ p·m` and
`p^(α(1-η)) · m^(2(1-η)) < C₀ · (p·m)^(1+η)`. -/
theorem selfContained_euler_shape {η C₀ : ℝ} (hH : SelfContainedOddProductABCStmt η C₀)
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ} (hp : p ∈ S)
    (hev : ∀ q ∈ S, q ≠ p → Even (a q)) :
    ∃ m : ℕ, 0 < m ∧ (∏ q ∈ S, q ^ a q) = p ^ a p * m ^ 2 ∧ (∏ q ∈ S, q) ≤ p * m ∧
      (p : ℝ) ^ ((a p : ℝ) * (1 - η)) * (m : ℝ) ^ (2 * (1 - η)) <
        C₀ * ((p : ℝ) * m) ^ (1 + η) := by
  have hη : 0 < η := hH.1
  have hm : 0 < ∏ q ∈ S.erase p, q ^ (a q / 2) :=
    Finset.prod_pos fun q hq ↦ pow_pos (hSC.2.1 q (Finset.mem_of_mem_erase hq)).1.pos _
  have hN : (∏ q ∈ S, q ^ a q) = p ^ a p * (∏ q ∈ S.erase p, q ^ (a q / 2)) ^ 2 := by
    rw [← Finset.mul_prod_erase S (fun q ↦ q ^ a q) hp, ← Finset.prod_pow]
    congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    obtain ⟨k, hk⟩ := hev q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    rw [← pow_mul]
    congr 1
    omega
  have hR : (∏ q ∈ S, q) ≤ p * ∏ q ∈ S.erase p, q ^ (a q / 2) := by
    rw [← Finset.mul_prod_erase S (fun q ↦ q) hp]
    refine Nat.mul_le_mul_left _ (Finset.prod_le_prod fun q hq ↦ ?_)
    obtain ⟨k, hk⟩ := hev q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq)
    have h1 := (hSC.2.1 q (Finset.mem_of_mem_erase hq)).2.2
    exact Nat.le_self_pow (by omega) q
  generalize ∏ q ∈ S.erase p, q ^ (a q / 2) = m at hm hN hR
  refine ⟨m, hm, hN, hR, ?_⟩
  have hcore := selfContained_core_rpow_of_stmt hH hSC
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hSC.2.1 p hp).1.pos
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hcore
  rw [Real.mul_rpow (by positivity) (by positivity), pareto_nat_pow_rpow hp0.le,
    pareto_nat_pow_rpow hm0.le] at hcore
  have hR' : ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 + η) ≤ ((p : ℝ) * (m : ℝ)) ^ (1 + η) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hR) (by linarith)
  have := lt_of_lt_of_le hcore (mul_le_mul_of_nonneg_left hR' (by linarith [hH.2.1]))
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at this
  exact this

/-! #### T3 corollaries -/

private theorem pareto_shape_alpha_ge_five_real {η C p m : ℝ} {α : ℕ} (hη : 0 < η)
    (hη3 : η < 1 / 3) (hp : 1 ≤ p) (hm : 1 ≤ m) (hα : 5 ≤ α)
    (h : p ^ ((α : ℝ) * (1 - η)) * m ^ (2 * (1 - η)) < C * (p * m) ^ (1 + η)) :
    p ^ (4 - 6 * η) < C := by
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < m := by linarith
  have hα' : (5 : ℝ) ≤ α := by exact_mod_cast hα
  have e1 : p ^ ((5 : ℝ) * (1 - η)) ≤ p ^ ((α : ℝ) * (1 - η)) :=
    Real.rpow_le_rpow_of_exponent_le hp (by nlinarith)
  have e2 : p ^ ((5 : ℝ) * (1 - η)) = p ^ (1 + η) * p ^ (4 - 6 * η) := by
    rw [← Real.rpow_add hp0]; congr 1; ring
  have e3 : m ^ (2 * (1 - η)) = m ^ (1 + η) * m ^ (1 - 3 * η) := by
    rw [← Real.rpow_add hm0]; congr 1; ring
  have e4 : (1 : ℝ) ≤ m ^ (1 - 3 * η) := Real.one_le_rpow hm (by linarith)
  rw [Real.mul_rpow hp0.le hm0.le] at h
  have hP : 0 < p ^ (1 + η) * m ^ (1 + η) := by positivity
  have hX : 0 ≤ p ^ (4 - 6 * η) := by positivity
  have h1 : (p ^ (1 + η) * m ^ (1 + η)) * p ^ (4 - 6 * η) ≤
      p ^ ((α : ℝ) * (1 - η)) * m ^ (2 * (1 - η)) := by
    rw [e3]
    calc (p ^ (1 + η) * m ^ (1 + η)) * p ^ (4 - 6 * η)
        = (p ^ (1 + η) * p ^ (4 - 6 * η)) * m ^ (1 + η) * 1 := by ring
      _ ≤ (p ^ (1 + η) * p ^ (4 - 6 * η)) * m ^ (1 + η) * m ^ (1 - 3 * η) := by
          apply mul_le_mul_of_nonneg_left e4; positivity
      _ = (p ^ (1 + η) * p ^ (4 - 6 * η)) * (m ^ (1 + η) * m ^ (1 - 3 * η)) := by ring
      _ ≤ _ := by
          rw [← e2]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have h2 : (p ^ (1 + η) * m ^ (1 + η)) * p ^ (4 - 6 * η) <
      (p ^ (1 + η) * m ^ (1 + η)) * C := by
    calc _ < _ := lt_of_le_of_lt h1 h
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h2 hP.le

private theorem pareto_shape_alpha_one_real {η C p m : ℝ} (hp : 0 < p) (hm : 0 < m)
    (h : p ^ ((1 : ℝ) * (1 - η)) * m ^ (2 * (1 - η)) < C * (p * m) ^ (1 + η)) :
    m ^ (1 - 3 * η) < C * p ^ (2 * η) := by
  have e2 : p ^ (1 + η) = p ^ ((1 : ℝ) * (1 - η)) * p ^ (2 * η) := by
    rw [← Real.rpow_add hp]; congr 1; ring
  have e3 : m ^ (2 * (1 - η)) = m ^ (1 + η) * m ^ (1 - 3 * η) := by
    rw [← Real.rpow_add hm]; congr 1; ring
  rw [Real.mul_rpow hp.le hm.le, e2, e3] at h
  have hP : 0 < p ^ ((1 : ℝ) * (1 - η)) * m ^ (1 + η) := by positivity
  have h2 : (p ^ ((1 : ℝ) * (1 - η)) * m ^ (1 + η)) * m ^ (1 - 3 * η) <
      (p ^ ((1 : ℝ) * (1 - η)) * m ^ (1 + η)) * (C * p ^ (2 * η)) := by
    calc _ = p ^ ((1 : ℝ) * (1 - η)) * (m ^ (1 + η) * m ^ (1 - 3 * η)) := by ring
      _ < _ := h
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left h2 hP.le

/-- **T3 corollary (`α ≥ 5`)**: under `H(η, C₀)`, `η < 1/3`, a σ-closed Euler system (all exponents
even except at `p`) with `a p ≥ 5` has `p^(4-6η) < C₀`; hence `p` is bounded (`α ≥ 5 ∧ p` large
is impossible). -/
theorem selfContained_euler_alpha_ge_five_bound {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) (hη3 : η < 1 / 3)
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ} (hp : p ∈ S)
    (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : 5 ≤ a p) :
    (p : ℝ) ^ (4 - 6 * η) < C₀ := by
  obtain ⟨m, hm, _, _, hshape⟩ := selfContained_euler_shape hH hSC hp hev
  exact pareto_shape_alpha_ge_five_real hH.1 hη3
    (by exact_mod_cast (hSC.2.1 p hp).1.one_lt.le) (by exact_mod_cast hm) hα hshape

/-- `α ≥ 5 ∧ p` large `⇒ False`. -/
theorem selfContained_euler_alpha_ge_five_false_of_large {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) (hη3 : η < 1 / 3)
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ} (hp : p ∈ S)
    (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : 5 ≤ a p)
    (hlarge : C₀ ≤ (p : ℝ) ^ (4 - 6 * η)) : False :=
  absurd (selfContained_euler_alpha_ge_five_bound hH hη3 hSC hp hev hα) (not_lt.mpr hlarge)

/-- On the Euler branch (`a p % 4 = 1`) either `a p = 1` or `a p ≥ 5`. -/
theorem euler_alpha_eq_one_or_ge_five {α : ℕ} (h : α % 4 = 1) : α = 1 ∨ 5 ≤ α := by omega

/-- **T3 corollary (`α = 1`, narrow band)**: under `H(η, C₀)` a σ-closed Euler system with
`a p = 1` is `N = p · m²` with `m^(1-3η) < C₀ · p^(2η)`: the square part is confined to a
band `m ≪ p^(2η/(1-3η))`. -/
theorem selfContained_euler_alpha_one_narrow_band {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀)
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ} (hp : p ∈ S)
    (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : a p = 1) :
    ∃ m : ℕ, 0 < m ∧ (∏ q ∈ S, q ^ a q) = p * m ^ 2 ∧
      (m : ℝ) ^ (1 - 3 * η) < C₀ * (p : ℝ) ^ (2 * η) := by
  obtain ⟨m, hm, hN, _, hshape⟩ := selfContained_euler_shape hH hSC hp hev
  refine ⟨m, hm, by rw [hN, hα, pow_one], ?_⟩
  rw [hα, Nat.cast_one] at hshape
  exact pareto_shape_alpha_one_real (by exact_mod_cast (hSC.2.1 p hp).1.pos)
    (by exact_mod_cast hm) hshape

/-! ### Block 6 — T1: Pareto generalisation of Theorem 5.2 (rational `η = u / v`) -/

/-- **Pareto core for odd perfect numbers** (pure-`ℕ` exponents, `37/62` radical record).
If `η = u / v` with `99 u + e = 25 v` (i.e. `η < 25/99`) and the product-*abc* bound
`X^(1-η) ≤ C₀ · rad(∏ (q-1) q σ)` holds on the prime-power system of the odd perfect number
`n`, then `n^e < C₀^(62 v)`. -/
theorem odd_perfect_pow_lt_of_pareto_bound {u v e : ℕ} {C₀ : ℝ} (hv : 0 < v) (hC : 0 < C₀)
    (he : 99 * u + e = 25 * v) {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hbound : ((∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) : ℕ) : ℝ) ^
        (1 - (u : ℝ) / (v : ℝ)) ≤
      C₀ * (radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) : ℝ)) :
    (n : ℝ) ^ e < C₀ ^ (62 * v) := by
  obtain ⟨hSC, hfac, hrad, _, _⟩ := odd_perfect_selfContainedSigma_data hodd hperf
  have huv : u ≤ v := by omega
  have hcore := selfContained_core_nat hv huv hC hSC hbound
  rw [hfac, hrad] at hcore
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hperf.2
  have hrad0 : (0 : ℝ) ≤ (radical n : ℝ) := Nat.cast_nonneg _
  have h62 : (radical n : ℝ) ^ 62 < (n : ℝ) ^ 37 := by
    exact_mod_cast odd_perfect_radical_pow_62_lt_pow_37 n hodd hperf
  have h1 := pow_lt_pow_left₀ hcore (by positivity) (by norm_num : (62 : ℕ) ≠ 0)
  have h2 : ((radical n : ℝ) ^ (v + u)) ^ 62 < ((n : ℝ) ^ 37) ^ (v + u) := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_lt_pow_left₀ h62 (by positivity) (by omega)
  have h3 : ((n : ℝ) ^ (v - u)) ^ 62 < C₀ ^ (62 * v) * ((n : ℝ) ^ 37) ^ (v + u) := by
    calc ((n : ℝ) ^ (v - u)) ^ 62 < (C₀ ^ v * (radical n : ℝ) ^ (v + u)) ^ 62 := h1
      _ = C₀ ^ (62 * v) * ((radical n : ℝ) ^ (v + u)) ^ 62 := by
          rw [mul_pow, ← pow_mul, mul_comm v 62]
      _ < C₀ ^ (62 * v) * ((n : ℝ) ^ 37) ^ (v + u) :=
          mul_lt_mul_of_pos_left h2 (pow_pos hC _)
  have hexp : 62 * (v - u) = e + 37 * (v + u) := by omega
  have e1 : ((n : ℝ) ^ (v - u)) ^ 62 = (n : ℝ) ^ (62 * (v - u)) := by
    rw [← pow_mul, mul_comm]
  have e2 : ((n : ℝ) ^ 37) ^ (v + u) = (n : ℝ) ^ (37 * (v + u)) := by rw [← pow_mul]
  rw [e1, e2] at h3
  have h4 : (n : ℝ) ^ e * (n : ℝ) ^ (37 * (v + u)) <
      C₀ ^ (62 * v) * (n : ℝ) ^ (37 * (v + u)) := by
    rw [← pow_add, ← hexp]; exact h3
  exact lt_of_mul_lt_mul_right h4 (by positivity)

/-- Numerical helper: `C₀ ≤ 10^K` and `62 v K ≤ 2200 e` give `C₀^(62 v) ≤ 10^(2200 e)`. -/
theorem pareto_const_pow_le {C₀ : ℝ} (hC : 0 < C₀) {K v e : ℕ} (hK : C₀ ≤ (10 : ℝ) ^ K)
    (hKe : 62 * v * K ≤ 2200 * e) : C₀ ^ (62 * v) ≤ (10 : ℝ) ^ (2200 * e) := by
  calc C₀ ^ (62 * v) ≤ ((10 : ℝ) ^ K) ^ (62 * v) := pow_le_pow_left₀ hC.le hK _
    _ = (10 : ℝ) ^ (62 * v * K) := by rw [← pow_mul, mul_comm K]
    _ ≤ (10 : ℝ) ^ (2200 * e) := pow_le_pow_right₀ (by norm_num) hKe

/-- **T1 (Pareto generalisation of Theorem 5.2)**. Let `η = u / v`, `99 u + e = 25 v`,
`0 < e` (so `η < 25/99 ≈ 0.2525`).  Under `H(u/v, C₀)`:
1. every odd perfect number satisfies `n^e < C₀^(62 v)`;
2. the set of odd perfect numbers is finite;
3. if moreover `C₀^(62 v) ≤ 10^(2200 e)` and `n > 10^2200` (Ochem–Rao), no odd perfect
   number exists.
**[CONJECTURE / near-tautological]** hypothesis: this is an audit of how strong `H` must be,
not progress towards `no_odd_perfect`. -/
theorem odd_perfect_pareto_of_selfContainedOddProductABC {u v e : ℕ} {C₀ : ℝ} (hv : 0 < v)
    (he : 99 * u + e = 25 * v) (he0 : 0 < e)
    (hH : SelfContainedOddProductABCStmt ((u : ℝ) / (v : ℝ)) C₀) :
    (∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ e < C₀ ^ (62 * v)) ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n}.Finite ∧
    (C₀ ^ (62 * v) ≤ (10 : ℝ) ^ (2200 * e) → OchemRaoUpdatedLowerBoundStmt →
      ∀ n : ℕ, Odd n → Nat.Perfect n → False) := by
  obtain ⟨_, hC, hABC⟩ := hH
  have hall : ∀ n : ℕ, Odd n → Nat.Perfect n → (n : ℝ) ^ e < C₀ ^ (62 * v) := by
    intro n hodd hperf
    obtain ⟨hSC, _⟩ := odd_perfect_selfContainedSigma_data hodd hperf
    exact odd_perfect_pow_lt_of_pareto_bound hv hC he hodd hperf
      (hABC _ _ hSC.1 hSC.2.1 hSC.2.2.1 hSC.2.2.2)
  refine ⟨hall, ?_, ?_⟩
  · refine (Set.finite_lt_nat (Nat.ceil (C₀ ^ (62 * v)) + 1)).subset fun n ⟨hodd, hperf⟩ ↦ ?_
    have h := hall n hodd hperf
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hperf.2
    have hle : (n : ℝ) ≤ (n : ℝ) ^ e := by
      calc (n : ℝ) = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ e := pow_le_pow_right₀ hn1 he0
    have hceil := Nat.le_ceil (C₀ ^ (62 * v))
    have : (n : ℝ) < (Nat.ceil (C₀ ^ (62 * v)) + 1 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  · intro hle hORu n hodd hperf
    have hn : (10 : ℝ) ^ 2200 < n := by exact_mod_cast (hORu n hodd hperf).1
    have h1 : ((10 : ℝ) ^ 2200) ^ e < (n : ℝ) ^ e := pow_lt_pow_left₀ hn (by positivity) he0.ne'
    rw [← pow_mul] at h1
    exact absurd (lt_of_lt_of_le (lt_trans h1 (hall n hodd hperf)) hle) (lt_irrefl _)

/-- `η = 1/10` (as in Theorem 5.2), but with the `37/62` radical record: `C₀ ≤ 10^535`
(vs. `10^534` with `43/72`) already contradicts Ochem–Rao. -/
theorem no_odd_perfect_of_selfContainedOddProductABC_tenth_535
    {C₀ : ℝ} (hH : SelfContainedOddProductABCStmt (1 / 10) C₀) (hC : C₀ ≤ (10 : ℝ) ^ 535)
    (hORu : OchemRaoUpdatedLowerBoundStmt) : ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
  have hH' : SelfContainedOddProductABCStmt (((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) C₀ := by
    simpa using hH
  exact (odd_perfect_pareto_of_selfContainedOddProductABC (u := 1) (v := 10) (e := 151)
    (by norm_num) (by norm_num) (by norm_num) hH').2.2
    (pareto_const_pow_le hH.2.1 hC (by norm_num)) hORu

/-- `η = 1/5`: `C₀ ≤ 10^184` already contradicts Ochem–Rao (`e = 26`). -/
theorem no_odd_perfect_of_selfContainedOddProductABC_fifth_184
    {C₀ : ℝ} (hH : SelfContainedOddProductABCStmt (1 / 5) C₀) (hC : C₀ ≤ (10 : ℝ) ^ 184)
    (hORu : OchemRaoUpdatedLowerBoundStmt) : ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
  have hH' : SelfContainedOddProductABCStmt (((1 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) C₀ := by
    simpa using hH
  exact (odd_perfect_pareto_of_selfContainedOddProductABC (u := 1) (v := 5) (e := 26)
    (by norm_num) (by norm_num) (by norm_num) hH').2.2
    (pareto_const_pow_le hH.2.1 hC (by norm_num)) hORu

/-- `η = 1/4`: `C₀ ≤ 10^8` already contradicts Ochem–Rao (`e = 1`). -/
theorem no_odd_perfect_of_selfContainedOddProductABC_quarter_8
    {C₀ : ℝ} (hH : SelfContainedOddProductABCStmt (1 / 4) C₀) (hC : C₀ ≤ (10 : ℝ) ^ 8)
    (hORu : OchemRaoUpdatedLowerBoundStmt) : ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
  have hH' : SelfContainedOddProductABCStmt (((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ)) C₀ := by
    simpa using hH
  exact (odd_perfect_pareto_of_selfContainedOddProductABC (u := 1) (v := 4) (e := 1)
    (by norm_num) (by norm_num) (by norm_num) hH').2.2
    (pareto_const_pow_le hH.2.1 hC (by norm_num)) hORu

/-! ### Block 7 — T4: restricted (weaker) hypothesis `SelfContainedEulerABCStmt` -/

/-- **[CONJECTURE / near-tautological] Restricted Euler product-*abc* (`SelfContainedEulerABCStmt η C₀`)**:
`SelfContainedOddProductABCStmt η C₀` restricted to systems with `v₂ = 1` *exactly* (the Euler
branch of an odd perfect number), size `∏ q^(a q + 1) ≥ 10^2200` and `|S| ≥ 10` (Ochem–Rao and
Nielsen thresholds).  Implied by `H` (weaker or equal; strictness not proved), hence a safer
hypothesis; still a conjecture, **not** progress towards `no_odd_perfect`. -/
@[expose] def SelfContainedEulerABCStmt (η C₀ : ℝ) : Prop :=
  0 < η ∧ 0 < C₀ ∧
  ∀ (S : Finset ℕ) (a : ℕ → ℕ),
    S.Nonempty →
    (∀ q ∈ S, q.Prime ∧ Odd q ∧ 1 ≤ a q) →
    radical (∏ q ∈ S, σ 1 (q ^ a q)) ∣ 2 * ∏ q ∈ S, q →
    (∏ q ∈ S, σ 1 (q ^ a q)).factorization 2 = 1 →
    10 ^ 2200 ≤ ∏ q ∈ S, q ^ (a q + 1) →
    10 ≤ S.card →
    ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η) ≤
      C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ)

/-- `H(η, C₀) ⇒ SelfContainedEulerABCStmt η C₀` (restriction of a universal statement). -/
theorem selfContainedEulerABC_of_selfContainedOddProductABC {η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) : SelfContainedEulerABCStmt η C₀ :=
  ⟨hH.1, hH.2.1, fun S a h1 h2 h3 h4 _ _ ↦ hH.2.2 S a h1 h2 h3 h4.le⟩

/-- Pareto bound for odd perfect numbers under the restricted hypothesis (needs Ochem–Rao
`n > 10^2200` and Nielsen `ω ≥ 10` to meet its side conditions). -/
theorem odd_perfect_pow_lt_of_selfContainedEulerABC {u v e : ℕ} {C₀ : ℝ} (hv : 0 < v)
    (he : 99 * u + e = 25 * v)
    (hE : SelfContainedEulerABCStmt ((u : ℝ) / (v : ℝ)) C₀)
    (hORu : OchemRaoUpdatedLowerBoundStmt) (hNiel : NielsenOmegaGeTenStmt)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) : (n : ℝ) ^ e < C₀ ^ (62 * v) := by
  obtain ⟨_, hC, hABC⟩ := hE
  obtain ⟨hSC, hfac, hrad, hv2, hcard⟩ := odd_perfect_selfContainedSigma_data hodd hperf
  have hsize : 10 ^ 2200 ≤ ∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) := by
    rw [prod_pow_succ_eq_mul, hfac, hrad]
    have h1 : 10 ^ 2200 < n := (hORu n hodd hperf).1
    exact le_trans h1.le (Nat.le_mul_of_pos_right _ (radical_dvd_self hperf.2.ne').2)
  have hcard' : 10 ≤ n.primeFactors.card := by rw [hcard]; exact hNiel n hodd hperf
  exact odd_perfect_pow_lt_of_pareto_bound hv hC he hodd hperf
    (hABC _ _ hSC.1 hSC.2.1 hSC.2.2.1 hv2 hsize hcard')

/-- **Theorem 5.2 re-proved under the weaker `SelfContainedEulerABCStmt`** (Pareto form with
`37/62`): with `η = u / v`, `99 u + e = 25 v`, `0 < e`, `C₀^(62 v) ≤ 10^(2200 e)`, Ochem–Rao and
Nielsen, there is no odd perfect number. Conditional on a **[CONJECTURE / near-tautological]**. -/
theorem no_odd_perfect_of_selfContainedEulerABC {u v e : ℕ} {C₀ : ℝ} (hv : 0 < v)
    (he : 99 * u + e = 25 * v) (he0 : 0 < e)
    (hE : SelfContainedEulerABCStmt ((u : ℝ) / (v : ℝ)) C₀)
    (hC : C₀ ^ (62 * v) ≤ (10 : ℝ) ^ (2200 * e))
    (hORu : OchemRaoUpdatedLowerBoundStmt) (hNiel : NielsenOmegaGeTenStmt) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
  intro n hodd hperf
  have h := odd_perfect_pow_lt_of_selfContainedEulerABC hv he hE hORu hNiel hodd hperf
  have hn : (10 : ℝ) ^ 2200 < n := by exact_mod_cast (hORu n hodd hperf).1
  have h1 : ((10 : ℝ) ^ 2200) ^ e < (n : ℝ) ^ e := pow_lt_pow_left₀ hn (by positivity) he0.ne'
  rw [← pow_mul] at h1
  exact absurd (lt_of_lt_of_le (lt_trans h1 h) hC) (lt_irrefl _)

/-- `η = 1/10`, `C₀ ≤ 10^535` version (Theorem 5.2 shape) under the restricted hypothesis. -/
theorem no_odd_perfect_of_selfContainedEulerABC_tenth_535 {C₀ : ℝ}
    (hE : SelfContainedEulerABCStmt (1 / 10) C₀) (hC : C₀ ≤ (10 : ℝ) ^ 535)
    (hORu : OchemRaoUpdatedLowerBoundStmt) (hNiel : NielsenOmegaGeTenStmt) :
    ∀ n : ℕ, Odd n → Nat.Perfect n → False := by
  have hE' : SelfContainedEulerABCStmt (((1 : ℕ) : ℝ) / ((10 : ℕ) : ℝ)) C₀ := by
    simpa using hE
  exact no_odd_perfect_of_selfContainedEulerABC (u := 1) (v := 10) (e := 151) (by norm_num)
    (by norm_num) (by norm_num) hE' (pareto_const_pow_le hE.2.1 hC (by norm_num)) hORu hNiel

end Strategy.Proofs
