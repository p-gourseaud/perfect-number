module

public import Strategy.Proofs.SelfContainedParetoAndShape
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional Audit Supplement (public API, falsifiability forms, honest non-triviality notes)

**HONESTY NOTICE.** `SelfContainedOddProductABCStmt η C₀` (`H(η, C₀)`) is a
**[CONJECTURE / near-tautological]** hypothesis.  Nothing in this file is progress towards
`PerfectNumber.no_odd_perfect`; it is an *audit* of how strong `H` is.

## (a) Public API
`odd_perfect_selfContained_hyps` re-exports (publicly) the data lemma that is `private` as
`odd_perfect_selfContained_hyps_w7` in `TierCCorridorCrushAndNoOpnReduction`.
`selfContained_radical_sandwich` records the unconditional sandwich `R ≤ rad T < R²`.

## (b) Falsifiability (contrapositive) forms
Each theorem `not_…` says: *if a concrete (or unbounded family of) σ-closed system exists with
the stated size, then `H(η, C₀)` is FALSE.*  They are the contrapositives of
`selfContained_closed_odd_squares_finite`, `selfContained_euler_alpha_ge_five_bound`,
`selfContained_euler_alpha_one_narrow_band`.

## (c) What is (and is not) known about `H` (documentation + proved lemmas only)
* Every unconditional radical statement about `T = ∏ (q-1) q σ(q^a)` in the repo is an *upper*
  bound (`rad T < R²`, and `rad T ^ 3 < X²` for `v₂ = 0`).  `H` is a *lower* bound on `rad T`
  (`X^(1-η) ≤ C₀ · rad T`).  The only unconditional lower bound is `R ≤ rad T`
  (`selfContained_radical_sandwich`).  Consequently `H` holds *unconditionally* on the sub-family
  `N^(1-η) ≤ C₀ · R^η` (`selfContained_abc_bound_of_small_N`), and its entire content lies
  outside it.  We have **no** proof that `H(η, C₀)` follows from, or is refuted by, any
  unconditional result of the repo; nothing in this file claims otherwise.
* `H` is monotone in `C₀` and (for `η' ≤ η`) in `η`
  (`selfContainedOddProductABC_mono_C₀`, `…_mono_eta`).
-/

public section

namespace Strategy.Proofs

open Assumptions Assumptions.Proofs ArithmeticFunction Finset
open scoped sigma

/-! ### (a) Public data lemma and σ-closed-system API -/

/-- Public version of `odd_perfect_selfContained_hyps_w7`: the self-contained data of an odd
perfect number (non-emptiness, odd-prime/exponent data, graph closure, `v₂ ≤ 1`,
`∏ q^(a q + 1) = n · rad n`, and `rad(∏ (q-1) q σ) < (rad n)²`). -/
theorem odd_perfect_selfContained_hyps {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    n.primeFactors.Nonempty ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 1 ≤ n.factorization q) ∧
    radical (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)) ∣
      2 * ∏ q ∈ n.primeFactors, q ∧
    (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization 2 ≤ 1 ∧
    (∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1)) = n * radical n ∧
    radical (∏ q ∈ n.primeFactors, (q - 1) * q * σ 1 (q ^ n.factorization q)) <
      (radical n) ^ 2 := by
  obtain ⟨hSC, hfac, hrad, _, _⟩ := odd_perfect_selfContainedSigma_data hodd hperf
  refine ⟨hSC.1, hSC.2.1, hSC.2.2.1, hSC.2.2.2, ?_, ?_⟩
  · rw [prod_pow_succ_eq_mul, hfac, hrad]
  · have := selfContained_radical_lt_sq hSC
    rwa [hrad] at this

/-- Every odd perfect number is a self-contained odd-sigma system. -/
theorem odd_perfect_selfContainedOddSigma {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    SelfContainedOddSigma n.primeFactors (fun q ↦ n.factorization q) :=
  (odd_perfect_selfContainedSigma_data hodd hperf).1

/-- Positivity of `R = ∏ q` for a σ-closed system. -/
theorem selfContained_prod_pos {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) :
    0 < ∏ q ∈ S, q :=
  Finset.prod_pos fun q hq ↦ (hSC.2.1 q hq).1.pos

/-- Positivity of `X = ∏ q^(a q + 1)` for a σ-closed system. -/
theorem selfContained_prodX_pos {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) :
    0 < ∏ q ∈ S, q ^ (a q + 1) :=
  Finset.prod_pos fun q hq ↦ pow_pos (hSC.2.1 q hq).1.pos _

/-- **Radical sandwich** (unconditional): `R ≤ rad(∏ (q-1) q σ(q^a)) < R²`. -/
theorem selfContained_radical_sandwich {S : Finset ℕ} {a : ℕ → ℕ}
    (hSC : SelfContainedOddSigma S a) :
    (∏ q ∈ S, q) ≤ radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) ∧
    radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) < (∏ q ∈ S, q) ^ 2 := by
  refine ⟨?_, selfContained_radical_lt_sq hSC⟩
  have hT_pos : 0 < ∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q) :=
    Finset.prod_pos fun q hq ↦ by
      have hq2 := (hSC.2.1 q hq).1.two_le
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (by rw [sigma_one_prime_pow (hSC.2.1 q hq).1]
            exact Finset.sum_pos (fun i _ ↦ pow_pos (hSC.2.1 q hq).1.pos i)
              ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩)
  have hsub : S ⊆ (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)).primeFactors := by
    intro q hq
    refine (Nat.mem_primeFactors_of_ne_zero hT_pos.ne').mpr ⟨(hSC.2.1 q hq).1, ?_⟩
    exact dvd_trans (dvd_mul_left q (q - 1) |>.trans (dvd_mul_right _ _))
      (Finset.dvd_prod_of_mem (fun q ↦ (q - 1) * q * σ 1 (q ^ a q)) hq)
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le hsub fun r hr _ ↦
    (Nat.prime_of_mem_primeFactors hr).one_le

/-! ### (b) Falsifiability / contrapositive forms -/

/-- For a σ-closed odd square, `n ≤ X = ∏ q^(a q + 1)`. -/
theorem sigmaClosedOddSquare_le_prodX {n : ℕ} (hn : SigmaClosedOddSquare n) :
    n ≤ ∏ q ∈ n.primeFactors, q ^ (n.factorization q + 1) := by
  have hn0 : n ≠ 0 := by
    obtain ⟨q, hq⟩ := hn.1.1
    exact (Nat.mem_primeFactors.mp hq).2.2
  have hfac : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rwa [Finsupp.prod, Nat.support_factorization] at h
  rw [prod_pow_succ_eq_mul, hfac]
  exact Nat.le_mul_of_pos_right _ (selfContained_prod_pos hn.1)

/-- **Falsifier (even-exponent system)**: a σ-closed system with all exponents even and
`C₀³ ≤ X^(1-3η)` refutes `H(η, C₀)`. -/
theorem not_selfContainedOddProductABC_of_even_exp_large {η C₀ : ℝ} {S : Finset ℕ}
    {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) (hev : ∀ q ∈ S, Even (a q))
    (hlarge : C₀ ^ 3 ≤ ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - 3 * η)) :
    ¬ SelfContainedOddProductABCStmt η C₀ :=
  fun hH ↦ absurd (selfContained_even_exp_rpow_bound hH hSC hev) (not_lt.mpr hlarge)

/-- **Falsifier (one large σ-closed odd square)**: `η < 1/3` and a σ-closed odd square `n` with
`C₀³ ≤ n^(1-3η)` refutes `H(η, C₀)`. -/
theorem not_selfContainedOddProductABC_of_sigmaClosedOddSquare_large {η C₀ : ℝ}
    (hη3 : η < 1 / 3) {n : ℕ} (hn : SigmaClosedOddSquare n)
    (hlarge : C₀ ^ 3 ≤ (n : ℝ) ^ (1 - 3 * η)) :
    ¬ SelfContainedOddProductABCStmt η C₀ := by
  refine not_selfContainedOddProductABC_of_even_exp_large hn.1 hn.2 (le_trans hlarge ?_)
  exact Real.rpow_le_rpow (Nat.cast_nonneg _)
    (by exact_mod_cast sigmaClosedOddSquare_le_prodX hn) (by linarith)

/-- **Falsifier (infinitely many σ-closed odd squares)**: if the set of σ-closed odd squares is
infinite then `H(η, C₀)` fails for every `C₀` whenever `η < 1/3`. -/
theorem not_selfContainedOddProductABC_of_infinite_sigmaClosedOddSquares {η : ℝ}
    (hη3 : η < 1 / 3) (hinf : {n : ℕ | SigmaClosedOddSquare n}.Infinite) (C₀ : ℝ) :
    ¬ SelfContainedOddProductABCStmt η C₀ :=
  fun hH ↦ hinf (selfContained_closed_odd_squares_finite hH hη3)

/-- **`exists_sigma_closed_odd_square_large → ¬H`**: if for every bound `B` there is a σ-closed
odd square beyond it, then `H(η, C₀)` is false for all `C₀` and all `η < 1/3`. -/
theorem not_selfContainedOddProductABC_of_exists_sigmaClosedOddSquare_large {η : ℝ}
    (hη3 : η < 1 / 3) (hex : ∀ B : ℕ, ∃ n : ℕ, SigmaClosedOddSquare n ∧ B < n) (C₀ : ℝ) :
    ¬ SelfContainedOddProductABCStmt η C₀ :=
  not_selfContainedOddProductABC_of_infinite_sigmaClosedOddSquares hη3
    (Set.infinite_of_forall_exists_gt fun B ↦ by
      obtain ⟨n, hn, hB⟩ := hex B
      exact ⟨n, hn, hB⟩) C₀

/-- **Falsifier (Euler system, `α ≥ 5`, large `p`)**: a σ-closed Euler-type system (not necessarily
perfect) with `a p ≥ 5` and `C₀ ≤ p^(4-6η)`, `η < 1/3`, refutes `H(η, C₀)`. -/
theorem not_selfContainedOddProductABC_of_euler_alpha_ge_five_large {η C₀ : ℝ}
    (hη3 : η < 1 / 3) {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ}
    (hp : p ∈ S) (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : 5 ≤ a p)
    (hlarge : C₀ ≤ (p : ℝ) ^ (4 - 6 * η)) : ¬ SelfContainedOddProductABCStmt η C₀ :=
  fun hH ↦ selfContained_euler_alpha_ge_five_false_of_large hH hη3 hSC hp hev hα hlarge

/-- Same, stated with the explicit threshold `p > C₀^(1/(4-6η))`. -/
theorem not_selfContainedOddProductABC_of_euler_alpha_ge_five_root {η C₀ : ℝ}
    (hη3 : η < 1 / 3) {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ}
    (hp : p ∈ S) (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : 5 ≤ a p)
    (hroot : C₀ ^ (1 / (4 - 6 * η)) < (p : ℝ)) : ¬ SelfContainedOddProductABCStmt η C₀ := by
  intro hH
  have hC : 0 < C₀ := hH.2.1
  have hc : 0 < 4 - 6 * η := by linarith
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hC.le _) hroot hc
  rw [one_div, Real.rpow_inv_rpow hC.le hc.ne'] at hlt
  exact not_selfContainedOddProductABC_of_euler_alpha_ge_five_large hη3 hSC hp hev hα hlt.le hH

/-- **Falsifier (unbounded Euler systems with `α ≥ 5`)**: if there are σ-closed Euler-type systems
with `a p ≥ 5` and arbitrarily large `p`, then `H(η, C₀)` is false for all `C₀` and all `η < 1/3`. -/
theorem not_selfContainedOddProductABC_of_exists_euler_alpha_ge_five_large {η : ℝ}
    (hη3 : η < 1 / 3)
    (hex : ∀ B : ℝ, ∃ (S : Finset ℕ) (a : ℕ → ℕ) (p : ℕ), SelfContainedOddSigma S a ∧ p ∈ S ∧
      (∀ q ∈ S, q ≠ p → Even (a q)) ∧ 5 ≤ a p ∧ B < (p : ℝ)) (C₀ : ℝ) :
    ¬ SelfContainedOddProductABCStmt η C₀ := by
  obtain ⟨S, a, p, hSC, hp, hev, hα, hB⟩ := hex C₀
  refine not_selfContainedOddProductABC_of_euler_alpha_ge_five_large hη3 hSC hp hev hα ?_
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hSC.2.1 p hp).1.one_lt.le
  calc C₀ ≤ (p : ℝ) := hB.le
    _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (p : ℝ) ^ (4 - 6 * η) := Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

/-- **Falsifier (Euler system, `α = 1`, wide band)**: a σ-closed Euler-type system with `a p = 1`,
`N = p · m²` and `C₀ · p^(2η) ≤ m^(1-3η)` refutes `H(η, C₀)`. -/
theorem not_selfContainedOddProductABC_of_euler_alpha_one_wide_band {η C₀ : ℝ}
    {S : Finset ℕ} {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a) {p : ℕ} (hp : p ∈ S)
    (hev : ∀ q ∈ S, q ≠ p → Even (a q)) (hα : a p = 1) {m : ℕ}
    (hN : (∏ q ∈ S, q ^ a q) = p * m ^ 2)
    (hwide : C₀ * (p : ℝ) ^ (2 * η) ≤ (m : ℝ) ^ (1 - 3 * η)) :
    ¬ SelfContainedOddProductABCStmt η C₀ := by
  intro hH
  obtain ⟨m', hm', hN', hlt⟩ := selfContained_euler_alpha_one_narrow_band hH hSC hp hev hα
  have hp0 : 0 < p := (hSC.2.1 p hp).1.pos
  have hsq : m' ^ 2 = m ^ 2 := Nat.eq_of_mul_eq_mul_left hp0 (hN'.symm.trans hN)
  have hmm : m' = m := (Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0)) hsq
  subst hmm
  exact absurd hlt (not_lt.mpr hwide)

/-! ### (c) Monotonicity and the unconditionally-true sub-family of `H` -/

/-- `H(η, C₀)` is monotone in `C₀`. -/
theorem selfContainedOddProductABC_mono_C₀ {η C₀ C₁ : ℝ}
    (hH : SelfContainedOddProductABCStmt η C₀) (hle : C₀ ≤ C₁) :
    SelfContainedOddProductABCStmt η C₁ := by
  obtain ⟨hη, hC, hABC⟩ := hH
  refine ⟨hη, lt_of_lt_of_le hC hle, fun S a h1 h2 h3 h4 ↦ ?_⟩
  exact le_trans (hABC S a h1 h2 h3 h4) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))

/-- `H(η', C₀) ⇒ H(η, C₀)` for `0 < η' ≤ η` (a larger `η` is a weaker statement). -/
theorem selfContainedOddProductABC_mono_eta {η' η C₀ : ℝ}
    (hH : SelfContainedOddProductABCStmt η' C₀) (hle : η' ≤ η) :
    SelfContainedOddProductABCStmt η C₀ := by
  obtain ⟨hη, hC, hABC⟩ := hH
  refine ⟨lt_of_lt_of_le hη hle, hC, fun S a h1 h2 h3 h4 ↦ ?_⟩
  have hSC : SelfContainedOddSigma S a := ⟨h1, h2, h3, h4⟩
  have hX1 : (1 : ℝ) ≤ ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) := by
    exact_mod_cast selfContained_prodX_pos hSC
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (hABC S a h1 h2 h3 h4)

/-- **Unconditional sub-family of `H`**: on a σ-closed system with `N^(1-η) ≤ C₀ · R^η`
(`N = ∏ q^(a q)`, `R = ∏ q`, `C₀ > 0`), the product-*abc* inequality
`X^(1-η) ≤ C₀ · rad(∏ (q-1) q σ)` holds with NO hypothesis, because `R ≤ rad T`.
All the content of `H` lies outside this sub-family. -/
theorem selfContained_abc_bound_of_small_N {η C₀ : ℝ} (hC : 0 < C₀) {S : Finset ℕ}
    {a : ℕ → ℕ} (hSC : SelfContainedOddSigma S a)
    (hsmall : ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (1 - η) ≤
      C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ η) :
    ((∏ q ∈ S, q ^ (a q + 1) : ℕ) : ℝ) ^ (1 - η) ≤
      C₀ * (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ) := by
  have hR_pos : (0 : ℝ) < ((∏ q ∈ S, q : ℕ) : ℝ) := by exact_mod_cast selfContained_prod_pos hSC
  have hN_pos : (0 : ℝ) < ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun q hq ↦ pow_pos (hSC.2.1 q hq).1.pos _
  have hR_le : ((∏ q ∈ S, q : ℕ) : ℝ) ≤
      (radical (∏ q ∈ S, (q - 1) * q * σ 1 (q ^ a q)) : ℝ) := by
    exact_mod_cast (selfContained_radical_sandwich hSC).1
  rw [prod_pow_succ_eq_mul S a, Nat.cast_mul, Real.mul_rpow hN_pos.le hR_pos.le]
  calc ((∏ q ∈ S, q ^ a q : ℕ) : ℝ) ^ (1 - η) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η)
      ≤ (C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) ^ η) * ((∏ q ∈ S, q : ℕ) : ℝ) ^ (1 - η) :=
        mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hR_pos.le _)
    _ = C₀ * ((∏ q ∈ S, q : ℕ) : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hR_pos, show η + (1 - η) = (1 : ℝ) by ring,
          Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR_le hC.le

end Strategy.Proofs
