module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.SigmaIncidence
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow
public import Strategy.Proofs.SigmaPowerResidueOrientation
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Discrete Stokes Identity, Markov Harmonic Potentials, and Shannon Entropy Cap on the `σ`-Digraph

Unconditional, `ω(n)`-independent spectral and information-theoretic laws on the `σ`-digraph of an
OPN `n = p ^ α * (s * u * v) ^ 2`: discrete Stokes identity (`sigma_discrete_stokes_identity`),
forward Markov hitting potential & Branch-B bound (`exists_unique_sigma_hitting_potential`),
forward/backward Stokes–Markov duality (`sigma_harmonic_hitting_stokes_law`,
`sigma_backward_rational_hitting_stokes_law`), Shannon entropy conservation / KL identity /
global branching ceiling (`sigma_entropy_conservation_and_cap`), and anti-spoof filter
(`descartesSpoof_stokes_spectral_filter`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Finset
open scoped sigma

/-! ### 0. Exposed definitions -/

/-- Logarithmic edge weight `W(q, r) = v_r(σ(q ^ a_q)) * log r`. -/
@[expose] noncomputable def sigmaLogWeight (n q r : ℕ) : ℝ :=
  ((σ 1 (q ^ n.factorization q)).factorization r : ℝ) * Real.log (r : ℝ)
/-- Outgoing logarithmic weight `Wout(q) = ∑_{r ∣ n} W(q, r)`. -/
@[expose] noncomputable def sigmaOutWeight (n q : ℕ) : ℝ := ∑ r ∈ n.primeFactors, sigmaLogWeight n q r
/-- Incoming logarithmic weight `Win(r) = ∑_{q ∣ n} W(q, r)`. -/
@[expose] noncomputable def sigmaInWeight (n r : ℕ) : ℝ := ∑ q ∈ n.primeFactors, sigmaLogWeight n q r
/-- Forward Markov transition kernel `P(q, r) = W(q, r) / Wout(q)`. -/
@[expose] noncomputable def sigmaForwardProb (n q r : ℕ) : ℝ := sigmaLogWeight n q r / sigmaOutWeight n q
/-- Backward rational Markov transition kernel `Q(r, q) = v_r(σ(q ^ a_q)) / v_r(n)`. -/
@[expose] noncomputable def sigmaBackwardProb (n r q : ℕ) : ℝ :=
  ((σ 1 (q ^ n.factorization q)).factorization r : ℝ) / (n.factorization r : ℝ)
/-- Mass-weighted row Shannon entropy `Wout(q) log Wout(q) - ∑_r W(q, r) log W(q, r)`. -/
@[expose] noncomputable def sigmaRowEntropy (n q : ℕ) : ℝ :=
  sigmaOutWeight n q * Real.log (sigmaOutWeight n q) -
    ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * Real.log (sigmaLogWeight n q r)
/-- Mass-weighted column Shannon entropy `Win(r) log Win(r) - ∑_q W(q, r) log W(q, r)`. -/
@[expose] noncomputable def sigmaColEntropy (n r : ℕ) : ℝ :=
  sigmaInWeight n r * Real.log (sigmaInWeight n r) -
    ∑ q ∈ n.primeFactors, sigmaLogWeight n q r * Real.log (sigmaLogWeight n q r)

/-! ### Internal factorization and logarithmic-weight helpers -/

private noncomputable abbrev logI (n q : ℕ) : ℝ :=
  Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ))

private theorem log_eq_sum_fac {m : ℕ} {S : Finset ℕ} (hm : m ≠ 0) (hsub : m.primeFactors ⊆ S)
    (hpos : ∀ r ∈ S, r ≠ 0) : Real.log (m : ℝ) = ∑ r ∈ S, (m.factorization r : ℝ) * Real.log (r : ℝ) := by
  have hprod : m = ∏ r ∈ S, r ^ m.factorization r :=
    (Nat.prod_primeFactors_pow_factorization hm).trans (Finset.prod_subset hsub fun r _ hr => by
      have h0 : m.factorization r = 0 := by
        by_contra hne; exact hr (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero])
  have hc : (m : ℝ) = ∏ r ∈ S, (r : ℝ) ^ m.factorization r := by
    (conv_lhs => rw [hprod]); rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ => by rw [Nat.cast_pow]
  rw [hc, Real.log_prod fun r hr => pow_ne_zero _ (Nat.cast_ne_zero.mpr (hpos r hr))]
  exact Finset.sum_congr rfl fun r _ => Real.log_pow (r : ℝ) (m.factorization r)

private theorem ne_two_of_pf {n r : ℕ} (hodd : Odd n) (hr : r ∈ n.primeFactors) : r ≠ 2 := by
  rintro rfl; exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hr))
private theorem sum_pf_split {n : ℕ} (P : OddPerfectParams n) (f : ℕ → ℝ) :
    ∑ x ∈ n.primeFactors, f x = f P.p + ∑ x ∈ P.m.primeFactors, f x := by
  have hpf := omega_and_radical_eq_of_params n P; rw [hpf.1, Finset.sum_insert hpf.2.1]
private theorem n_eq_decomp {n : ℕ} (P : OddPerfectParams n) :
    n = P.p ^ P.α * (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by (conv_lhs => rw [P.hn_eq]); ring
private theorem sv2_dvd_n {n : ℕ} (P : OddPerfectParams n) : P.s * P.v ^ 2 ∣ n :=
  ⟨P.p ^ P.α * (P.s * P.u ^ 2), by (conv_lhs => rw [n_eq_decomp P]); ring⟩
private theorem sum_out_sub_in_zero (n : ℕ) : ∑ q ∈ n.primeFactors, (sigmaOutWeight n q - sigmaInWeight n q) = 0 := by
  rw [Finset.sum_sub_distrib]; unfold sigmaOutWeight sigmaInWeight; rw [Finset.sum_comm, sub_self]

private theorem sigmaOutWeight_non_euler {n q : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) :
    sigmaOutWeight n q = Real.log (σ 1 (q ^ n.factorization q) : ℝ) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hqp : q ≠ P.p := fun h => (omega_and_radical_eq_of_params n P).2.1 (h ▸ hq)
  have hfac : n.factorization q = (P.m ^ 2).factorization q := by
    have hp0 : (P.p ^ P.α).factorization q = 0 := by
      rw [Nat.factorization_pow, smul_apply, P.hp_prime.factorization, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h => absurd h hqp, smul_zero]
    (conv_lhs => rw [P.hn_eq])
    rw [Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'), add_apply, hp0, zero_add]
  have hdvd : σ 1 (q ^ n.factorization q) ∣ n := by
    have h1 : σ 1 (q ^ n.factorization q) ∣ σ 1 (P.m ^ 2) := by
      rw [hfac, isMultiplicative_sigma.multiplicative_factorization _ (pow_ne_zero 2 hm_pos.ne')]
      exact Finset.dvd_prod_of_mem (fun x => σ 1 (x ^ (P.m ^ 2).factorization x))
        (by rw [Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)]; exact hq)
    exact h1.trans ⟨P.s * P.v ^ 2, by rw [P.hsigma_m]; (conv_lhs => rw [n_eq_decomp P]); ring⟩
  have hσ_ne : σ 1 (q ^ n.factorization q) ≠ 0 := (sigma_pos 1 _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  exact (log_eq_sum_fac hσ_ne (fun r hr => Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hr, (Nat.dvd_of_mem_primeFactors hr).trans hdvd, hperf.2.ne'⟩)
    fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero).symm

private theorem sigmaOutWeight_euler {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : sigmaOutWeight n P.p = Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) := by
  have hsv_ne : P.s * P.v ^ 2 ≠ 0 := mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne')
  rw [log_eq_sum_fac hsv_ne (fun r hr => Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
      (Nat.dvd_of_mem_primeFactors hr).trans (sv2_dvd_n P), hperf.2.ne'⟩) (fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr2 := ne_two_of_pf hodd hr
  have hf : (σ 1 (P.p ^ n.factorization P.p)).factorization r = (P.s * P.v ^ 2).factorization r := by
    rw [factorization_euler_prime P, P.hsigma_p, mul_assoc, Nat.factorization_mul two_ne_zero hsv_ne,
      add_apply, Nat.prime_two.factorization, Finsupp.single_apply]; simp only [hr2, ↓reduceIte, zero_add]
  unfold sigmaLogWeight; rw [hf]

private theorem sigmaInWeight_eq {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hr : r ∈ n.primeFactors) : sigmaInWeight n r = (n.factorization r : ℝ) * Real.log (r : ℝ) := by
  unfold sigmaInWeight sigmaLogWeight
  rw [← Finset.sum_mul, ← Nat.cast_sum, valuation_conservation hodd hperf (Nat.prime_of_mem_primeFactors hr) (ne_two_of_pf hodd hr)]

private theorem sv2_bounds {n : ℕ} (P : OddPerfectParams n) : 1 < P.s * P.v ^ 2 ∧ P.s * P.v ^ 2 < P.p ^ P.α := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hσ_gt : P.p ^ P.α < σ 1 (P.p ^ P.α) := by
    rw [sigma_one_apply_prime_pow P.hp_prime, sum_range_succ]
    have := le_trans (by norm_num : 1 ≤ P.p ^ 0) (Finset.single_le_sum (f := fun i => P.p ^ i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < P.α))); omega
  have hpα5 : 5 ≤ P.p ^ P.α := le_trans hp5 (Nat.le_self_pow (by omega) P.p)
  have hσ2 : 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]; ring
  refine ⟨by omega, Nat.lt_of_mul_lt_mul_left (lt_trans ?_ (pred_mul_sigma_one_prime_pow_lt P.hp_prime P.α))⟩
  have h1 : P.p * (P.s * P.v ^ 2) < 2 * (P.p - 1) * (P.s * P.v ^ 2) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  rwa [show 2 * (P.p - 1) * (P.s * P.v ^ 2) = (P.p - 1) * σ 1 (P.p ^ P.α) by rw [← hσ2]; ring] at h1

private theorem sigmaOutWeight_pos {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ n.primeFactors) : 0 < sigmaOutWeight n q := by
  have hpf := omega_and_radical_eq_of_params n P
  rcases Finset.mem_insert.mp (hpf.1 ▸ hq) with rfl | hqm
  · rw [sigmaOutWeight_euler hodd hperf P]; exact Real.log_pos (by exact_mod_cast (sv2_bounds P).1)
  · rw [sigmaOutWeight_non_euler hperf P hqm]; have hqp := Nat.prime_of_mem_primeFactors hqm
    have ha := hqp.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors (hpf.1.symm ▸ Finset.mem_insert_of_mem hqm))
    have h1lt : 1 < σ 1 (q ^ n.factorization q) := by
      rw [sigma_one_apply_prime_pow hqp, sum_range_succ]; have := le_trans hqp.two_le (Nat.le_self_pow ha.ne' q); omega
    exact Real.log_pos (by exact_mod_cast h1lt)

private theorem sigmaInWeight_pos {n r : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hr : r ∈ n.primeFactors) : 0 < sigmaInWeight n r := by
  rw [sigmaInWeight_eq hodd hperf hr]; have hrp := Nat.prime_of_mem_primeFactors hr
  exact mul_pos (Nat.cast_pos.mpr (hrp.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hr))) hrp.log_pos
private theorem sigmaOut_sub_in_non_euler {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) : sigmaOutWeight n q - sigmaInWeight n q = logI n q := by
  have hpf := omega_and_radical_eq_of_params n P; have hqp := Nat.prime_of_mem_primeFactors hq
  rw [sigmaOutWeight_non_euler hperf P hq, sigmaInWeight_eq hodd hperf (hpf.1.symm ▸ Finset.mem_insert_of_mem hq),
    logI, Real.log_div (Nat.cast_ne_zero.mpr (sigma_pos _ _ (pow_ne_zero _ hqp.ne_zero)).ne')
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hqp.ne_zero)), Real.log_pow]
private theorem sum_in_eq_log_n {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    ∑ r ∈ n.primeFactors, sigmaInWeight n r = Real.log (n : ℝ) := by
  rw [log_eq_sum_fac hperf.2.ne' Finset.Subset.rfl fun r hr => (Nat.prime_of_mem_primeFactors hr).ne_zero]
  exact Finset.sum_congr rfl fun r hr => sigmaInWeight_eq hodd hperf hr
private theorem sum_out_sub_in_mul_eq {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (φ : ℕ → ℝ) :
    ∑ q ∈ n.primeFactors, (sigmaOutWeight n q - sigmaInWeight n q) * φ q = ∑ q ∈ P.m.primeFactors, logI n q * (φ q - φ P.p) := by
  have h0 := sum_out_sub_in_zero n; rw [sum_pf_split P] at h0
  have hbal : sigmaOutWeight n P.p - sigmaInWeight n P.p = - ∑ q ∈ P.m.primeFactors, (sigmaOutWeight n q - sigmaInWeight n q) := by linarith
  rw [sum_pf_split P, hbal, neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q hq => by rw [← mul_sub, sigmaOut_sub_in_non_euler hodd hperf P hq]
private theorem log_n_decomp {n : ℕ} (P : OddPerfectParams n) :
    Real.log (n : ℝ) = (P.α : ℝ) * Real.log (P.p : ℝ) + Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) + Real.log ((P.s * P.u ^ 2 : ℕ) : ℝ) := by
  have h1 : ((P.p ^ P.α : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ P.hp_prime.ne_zero)
  have h2 : ((P.s * P.v ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hv_pos.ne'))
  have h3 : ((P.s * P.u ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero P.hs_pos.ne' (pow_ne_zero 2 P.hu_pos.ne'))
  have hc : (n : ℝ) = ((P.p ^ P.α : ℕ) : ℝ) * ((P.s * P.v ^ 2 : ℕ) : ℝ) * ((P.s * P.u ^ 2 : ℕ) : ℝ) := by
    (conv_lhs => rw [n_eq_decomp P]); rw [Nat.cast_mul, Nat.cast_mul]
  rw [hc, Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Nat.cast_pow, Real.log_pow]

private theorem sum_log_abundancy_ge {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {f : ℕ → ℝ} (hf : ∀ q ∈ P.m.primeFactors, 1 ≤ f q) :
    0 < (P.α : ℝ) * Real.log (P.p : ℝ) - Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) ∧
    (P.α : ℝ) * Real.log (P.p : ℝ) - Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) ≤ ∑ q ∈ P.m.primeFactors, logI n q * f q := by
  have hp_in : P.p ∈ n.primeFactors := (omega_and_radical_eq_of_params n P).1.symm ▸ Finset.mem_insert_self P.p P.m.primeFactors
  have hdiff : 0 < (P.α : ℝ) * Real.log (P.p : ℝ) - Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) := by
    have hlt := Real.log_lt_log (Nat.cast_pos.mpr (mul_pos P.hs_pos (pow_pos P.hv_pos 2))) (Nat.cast_lt.mpr (sv2_bounds P).2)
    rw [Nat.cast_pow, Real.log_pow] at hlt; linarith
  have h0 := sum_out_sub_in_zero n
  rw [sum_pf_split P, sigmaOutWeight_euler hodd hperf P, sigmaInWeight_eq hodd hperf hp_in, factorization_euler_prime P] at h0
  have hI : ∑ q ∈ P.m.primeFactors, logI n q = (P.α : ℝ) * Real.log (P.p : ℝ) - Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) := by
    have hc := Finset.sum_congr rfl fun q hq => sigmaOut_sub_in_non_euler hodd hperf P hq; linarith
  refine ⟨hdiff, ?_⟩; rw [← hI]
  have hle1 : ∑ q ∈ P.m.primeFactors, logI n q * 1 ≤ ∑ q ∈ P.m.primeFactors, logI n q * f q :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hf q hq) (by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hle : q ^ n.factorization q ≤ σ 1 (q ^ n.factorization q) := by rw [sigma_one_apply_prime_pow hqp, sum_range_succ]; omega
      exact Real.log_nonneg ((one_le_div (pow_pos (Nat.cast_pos.mpr hqp.pos) _)).mpr (by exact_mod_cast hle)))
  rwa [← Finset.sum_mul, mul_one] at hle1

/-! ### 1. Exact Discrete Stokes Identity -/

/-- **Block 1 — Exact Discrete Stokes Identity**:
`∑_{q, r ∣ n} W(q, r) (φ q - φ r) = ∑_{q ∣ m} log(σ(q ^ a_q) / q ^ a_q) (φ q - φ p)`. -/
theorem sigma_discrete_stokes_identity {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (φ : ℕ → ℝ) :
    ∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * (φ q - φ r) =
    ∑ q ∈ P.m.primeFactors, Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ)) * (φ q - φ P.p) := by
  rw [← sum_out_sub_in_mul_eq hodd hperf P φ]
  calc ∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * (φ q - φ r)
      = (∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * φ q) -
        (∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * φ r) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
    _ = (∑ q ∈ n.primeFactors, sigmaOutWeight n q * φ q) - (∑ r ∈ n.primeFactors, sigmaInWeight n r * φ r) := by
        congr 1; · exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
        · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm
    _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => (sub_mul _ _ _).symm

/-! ### Unified Markov hitting-potential engine -/

private theorem one_le_hitting_of_stochastic {n : ℕ} (P : OddPerfectParams n) (K : ℕ → ℕ → ℝ)
    (hK_nn : ∀ q ∈ P.m.primeFactors, ∀ r ∈ n.primeFactors, 0 ≤ K q r)
    (hK_sum : ∀ q ∈ P.m.primeFactors, ∑ r ∈ n.primeFactors, K q r = 1) {h : ℕ → ℝ} (hp0 : h P.p = 0)
    (hrec : ∀ q ∈ P.m.primeFactors, h q = 1 + ∑ r ∈ n.primeFactors, K q r * h r) : ∀ q ∈ P.m.primeFactors, 1 ≤ h q := by
  have hpf := omega_and_radical_eq_of_params n P
  have hnn : ∀ q ∈ P.m.primeFactors, 0 ≤ h q := by
    by_cases hne : P.m.primeFactors.Nonempty
    · obtain ⟨q0, hq0, hmin⟩ := Finset.exists_min_image P.m.primeFactors h hne
      have hq0_ge : 0 ≤ h q0 := by
        by_contra hlt; push Not at hlt
        have hle := Finset.sum_le_sum fun r (hr : r ∈ n.primeFactors) => mul_le_mul_of_nonneg_left
          ((Finset.mem_insert.mp (hpf.1 ▸ hr)).elim (fun hrp => by linarith [hrp ▸ hp0]) (hmin r)) (hK_nn q0 hq0 r hr)
        rw [← Finset.sum_mul, hK_sum q0 hq0, one_mul] at hle; linarith [hrec q0 hq0]
      exact fun q hq => le_trans hq0_ge (hmin q hq)
    · intro q hq; exact absurd ⟨q, hq⟩ hne
  intro q hq; rw [hrec q hq]
  have hsn : 0 ≤ ∑ r ∈ n.primeFactors, K q r * h r := Finset.sum_nonneg fun r hr =>
    mul_nonneg (hK_nn q hq r hr) ((Finset.mem_insert.mp (hpf.1 ▸ hr)).elim (fun hrp => by rw [hrp, hp0]) (hnn r))
  linarith

private theorem exists_unique_hitting_of_stochastic {n : ℕ} (P : OddPerfectParams n) (K : ℕ → ℕ → ℝ)
    (hK_nn : ∀ q ∈ P.m.primeFactors, ∀ r ∈ n.primeFactors, 0 ≤ K q r)
    (hK_sum : ∀ q ∈ P.m.primeFactors, ∑ r ∈ n.primeFactors, K q r = 1)
    (hK_reach : ∀ S ⊆ P.m.primeFactors, S.Nonempty → (∀ q ∈ S, ∀ r ∈ n.primeFactors, 0 < K q r → r ∈ S) → False) :
    ∃! h : ℕ → ℝ, (∀ q ∉ n.primeFactors, h q = 0) ∧ h P.p = 0 ∧
      ∀ q ∈ P.m.primeFactors, h q = 1 + ∑ r ∈ n.primeFactors, K q r * h r := by
  classical
  have hpf := omega_and_radical_eq_of_params n P
  let ext0 (g : ↥P.m.primeFactors → ℝ) : ℕ → ℝ := fun x => if hx : x ∈ P.m.primeFactors then g ⟨x, hx⟩ else 0
  have hext_p : ∀ g, ext0 g P.p = 0 := fun g => by simp only [ext0, hpf.2.1, ↓reduceDIte]
  have hsum_ext : ∀ g q, ∑ r ∈ n.primeFactors, K q r * ext0 g r = ∑ r : ↥P.m.primeFactors, K q r.1 * g r := fun g q => by
    rw [sum_pf_split P, hext_p g, mul_zero, zero_add, Finset.univ_eq_attach,
      ← Finset.sum_attach P.m.primeFactors (fun r => K q r * ext0 g r)]
    exact Finset.sum_congr rfl fun r _ => by simp only [ext0, r.2, ↓reduceDIte]
  let L : (↥P.m.primeFactors → ℝ) →ₗ[ℝ] (↥P.m.primeFactors → ℝ) :=
    { toFun := fun f q => f q - ∑ r : ↥P.m.primeFactors, K q.1 r.1 * f r
      map_add' := fun f g => by ext q; dsimp only [Pi.add_apply]; rw [Finset.sum_congr rfl fun r _ => mul_add (K q.1 r.1) (f r) (g r), Finset.sum_add_distrib]; ring
      map_smul' := fun c f => by ext q; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.sum_congr rfl fun r _ => show K q.1 r.1 * (c * f r) = c * (K q.1 r.1 * f r) by ring, ← Finset.mul_sum]; ring }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro f hf; by_contra hf0
    obtain ⟨q1, hq1⟩ : ∃ q : ↥P.m.primeFactors, f q ≠ 0 := by by_contra h; push Not at h; exact hf0 (funext h)
    obtain ⟨q0, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset ↥P.m.primeFactors) (fun q => |f q|) ⟨q1, Finset.mem_univ q1⟩
    set M := |f q0|
    have hM_pos : 0 < M := lt_of_lt_of_le (abs_pos.mpr hq1) (hmax q1 (Finset.mem_univ q1))
    have hF_le : ∀ x ∈ n.primeFactors, |ext0 f x| ≤ M := fun x hx => by
      rcases Finset.mem_insert.mp (hpf.1 ▸ hx) with rfl | hxU
      · rw [hext_p f, abs_zero]; exact hM_pos.le
      · simp only [ext0, hxU, ↓reduceDIte]; exact hmax ⟨x, hxU⟩ (Finset.mem_univ _)
    refine hK_reach (P.m.primeFactors.filter fun q => |ext0 f q| = M) (Finset.filter_subset _ _)
      ⟨q0.1, Finset.mem_filter.mpr ⟨q0.2, by simp only [ext0, q0.2, ↓reduceDIte]; rfl⟩⟩ fun q hqS r hrV hKpos => ?_
    obtain ⟨hqU, hFq⟩ := Finset.mem_filter.mp hqS
    have hfeq : ext0 f q = ∑ x ∈ n.primeFactors, K q x * ext0 f x := by
      have hLq : f ⟨q, hqU⟩ - ∑ x : ↥P.m.primeFactors, K q x.1 * f x = 0 := congrFun hf ⟨q, hqU⟩
      rw [hsum_ext f q]; simp only [ext0, hqU, ↓reduceDIte]; linarith
    have hle1 : M ≤ ∑ x ∈ n.primeFactors, K q x * |ext0 f x| := by
      calc M = |∑ x ∈ n.primeFactors, K q x * ext0 f x| := by rw [← hfeq, hFq]
        _ ≤ ∑ x ∈ n.primeFactors, |K q x * ext0 f x| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := Finset.sum_congr rfl fun x hx => by rw [abs_mul, abs_of_nonneg (hK_nn q hqU x hx)]
    have hsum_M : ∑ x ∈ n.primeFactors, K q x * M = M := by rw [← Finset.sum_mul, hK_sum q hqU, one_mul]
    have hFr_eq : |ext0 f r| = M := by
      by_contra hne
      have := Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (hF_le x hx) (hK_nn q hqU x hx))
        ⟨r, hrV, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hF_le r hrV) hne) hKpos⟩
      linarith
    exact Finset.mem_filter.mpr ⟨(Finset.mem_insert.mp (hpf.1 ▸ hrV)).resolve_left fun h => by rw [h, hext_p f, abs_zero] at hFr_eq; linarith, hFr_eq⟩
  obtain ⟨h0, hh0⟩ := (LinearMap.injective_iff_surjective.mp hL_inj) (fun _ : ↥P.m.primeFactors => (1 : ℝ))
  refine ⟨ext0 h0, ⟨fun q hq => by
      have hn : q ∉ P.m.primeFactors := fun hqU => hq (hpf.1.symm ▸ Finset.mem_insert_of_mem hqU)
      simp only [ext0, hn, ↓reduceDIte],
    hext_p h0, fun q hq => by
      have h1 : h0 ⟨q, hq⟩ - ∑ r : ↥P.m.primeFactors, K q r.1 * h0 r = 1 := congrFun hh0 ⟨q, hq⟩
      rw [hsum_ext h0 q]; simp only [ext0, hq, ↓reduceDIte]; linarith⟩, ?_⟩
  rintro h' ⟨h'out, h'p, h'rec⟩
  have h'eq : (fun q : ↥P.m.primeFactors => h' q.1) = h0 := hL_inj (hh0.symm ▸ funext fun q => by
    have hs : ∑ r : ↥P.m.primeFactors, K q.1 r.1 * h' r.1 = ∑ r ∈ n.primeFactors, K q.1 r * h' r := by
      rw [sum_pf_split P, h'p, mul_zero, zero_add, Finset.univ_eq_attach, Finset.sum_attach P.m.primeFactors (fun r => K q.1 r * h' r)]
    change h' q.1 - ∑ r : ↥P.m.primeFactors, K q.1 r.1 * h' r.1 = 1; rw [hs, h'rec q.1 q.2]; ring)
  ext q; by_cases hqU : q ∈ P.m.primeFactors
  · simp only [ext0, hqU, ↓reduceDIte]; exact congrFun h'eq ⟨q, hqU⟩
  · simp only [ext0, hqU, ↓reduceDIte]; by_cases hqp : q = P.p
    · exact hqp ▸ h'p
    · exact h'out q fun hqV => (Finset.mem_insert.mp (hpf.1 ▸ hqV)).elim hqp hqU

/-! ### 2. Forward Markov Harmonic Hitting Potential -/

private theorem forwardProb_props {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    (∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors, 0 ≤ sigmaForwardProb n q r) ∧
    (∀ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaForwardProb n q r = 1) :=
  ⟨fun q hq r hr => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.prime_of_mem_primeFactors hr).log_pos.le) (sigmaOutWeight_pos hodd hperf P hq).le,
   fun q hq => by unfold sigmaForwardProb; rw [← Finset.sum_div]; exact div_self (sigmaOutWeight_pos hodd hperf P hq).ne'⟩

private theorem two_le_h_of_no_euler_edge {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {h : ℕ → ℝ} (hrec : ∀ x ∈ P.m.primeFactors, h x = 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n x r * h r)
    (hge1 : ∀ x ∈ P.m.primeFactors, 1 ≤ h x) (hq : q ∈ P.m.primeFactors)
    (hnot_dvd : ¬ (P.p ∣ σ 1 (q ^ n.factorization q))) : 2 ≤ h q := by
  have hpf := omega_and_radical_eq_of_params n P; have hqV : q ∈ n.primeFactors := hpf.1.symm ▸ Finset.mem_insert_of_mem hq
  obtain ⟨hP_nn, hP_sum⟩ := forwardProb_props hodd hperf P
  have hP0 : sigmaForwardProb n q P.p = 0 := by unfold sigmaForwardProb sigmaLogWeight; rw [Nat.factorization_eq_zero_of_not_dvd hnot_dvd, Nat.cast_zero, zero_mul, zero_div]
  have hs := hP_sum q hqV; rw [sum_pf_split P, hP0, zero_add] at hs; rw [hrec q hq, sum_pf_split P, hP0, zero_mul, zero_add]
  have hge := Finset.sum_le_sum fun r (hr : r ∈ P.m.primeFactors) => mul_le_mul_of_nonneg_left (hge1 r hr) (hP_nn q hqV r (hpf.1.symm ▸ Finset.mem_insert_of_mem hr))
  rw [← Finset.sum_mul, hs, one_mul] at hge; linarith

/-- **Block 2 — Forward Markov Harmonic Hitting Potential**:
Existence, uniqueness, `1 ≤ h q`, power-residue bound `2 ≤ h q`, and Branch-B return-time bound `2 + log(B3) / log(s v^2) ≤ R_p`. -/
theorem exists_unique_sigma_hitting_potential {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (∃! h : ℕ → ℝ, (∀ q ∉ n.primeFactors, h q = 0) ∧ h P.p = 0 ∧
      ∀ q ∈ P.m.primeFactors, h q = 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n q r * h r) ∧
    (∀ h : ℕ → ℝ, (∀ q ∉ n.primeFactors, h q = 0) → h P.p = 0 →
      (∀ q ∈ P.m.primeFactors, h q = 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n q r * h r) →
      (∀ q ∈ P.m.primeFactors, 1 ≤ h q) ∧
      (∀ q ∈ P.m.primeFactors, (q : ZMod P.p) ^ oddPart (P.p - 1) ≠ 1 → 2 ≤ h q) ∧
      let R_p := 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n P.p r * h r
      let M := (P.p ^ ((P.α + 1) / 2) + 1) / 2
      let B3 := ∏ r ∈ M.primeFactors.filter (· % 4 = 3), r ^ M.factorization r
      2 + Real.log (B3 : ℝ) / Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) ≤ R_p) := by
  have hpf := omega_and_radical_eq_of_params n P; have hp_in : P.p ∈ n.primeFactors := hpf.1.symm ▸ Finset.mem_insert_self P.p P.m.primeFactors
  obtain ⟨hP_nn, hP_sum⟩ := forwardProb_props hodd hperf P
  have hσn : σ 1 n = 2 * n := sigma_one_apply n ▸ (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hP_reach : ∀ S ⊆ P.m.primeFactors, S.Nonempty → (∀ q ∈ S, ∀ r ∈ n.primeFactors, 0 < sigmaForwardProb n q r → r ∈ S) → False := fun S hSU hSne hScl =>
    hpf.2.1 (hSU ((closed_eq_primeFactors hperf.2.ne' hσn (fun q hq => hpf.1.symm ▸ Finset.mem_insert_of_mem (hSU hq)) hSne
      fun q hq r hr hdvd => hScl q hq r hr (div_pos (mul_pos (Nat.cast_pos.mpr ((Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd
        (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hpf.1.symm ▸ Finset.mem_insert_of_mem (hSU hq))).ne_zero)).ne' hdvd))
        (Nat.prime_of_mem_primeFactors hr).log_pos) (sigmaOutWeight_pos hodd hperf P (hpf.1.symm ▸ Finset.mem_insert_of_mem (hSU hq))))).symm ▸ hp_in))
  refine ⟨exists_unique_hitting_of_stochastic P (sigmaForwardProb n) (fun q hq => hP_nn q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq))
    (fun q hq => hP_sum q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq)) hP_reach, fun h _ hp0 hrec => ?_⟩
  have hge1 := one_le_hitting_of_stochastic P (sigmaForwardProb n) (fun q hq => hP_nn q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq))
    (fun q hq => hP_sum q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq)) hp0 hrec
  refine ⟨hge1, fun q hq hpow => two_le_h_of_no_euler_edge hodd hperf P hrec hge1 hq fun hdvd =>
    hpow (non_euler_sigma_edge_power_residue (Nat.prime_of_mem_primeFactors hq) P.hp_prime (by have := P.hp4; omega)
      (even_val_of_ne_euler P (Nat.prime_of_mem_primeFactors hq) (fun heq => hpf.2.1 (heq ▸ hq))) hdvd).2.2.1, ?_⟩
  dsimp only; set k := (P.α + 1) / 2; set M := (P.p ^ k + 1) / 2; set T := M.primeFactors.filter (· % 4 = 3)
  have hM_even : P.p ^ k + 1 = 2 * M := by obtain ⟨t, ht⟩ := (P.hp_prime.odd_of_ne_two (by have := P.hp4; omega)).pow (n := k); omega
  have hM_dvd_σ : M ∣ σ 1 (P.p ^ P.α) := by
    have hsp : σ 1 (P.p ^ P.α) = σ 1 (P.p ^ (k - 1)) * (P.p ^ k + 1) := by
      have hαk : P.α + 1 = 2 * k := by have := P.hα4; omega
      have hk1 : k - 1 + 1 = k := by have := P.hα4; omega
      rw [sigma_one_apply_prime_pow P.hp_prime, sigma_one_apply_prime_pow P.hp_prime, hαk, sum_range_mul_eq, hk1, mul_comm]
      simp only [sum_range_succ, sum_range_zero, pow_zero, pow_one, zero_add, add_comm]
    exact ⟨σ 1 (P.p ^ (k - 1)) * 2, by rw [hsp, hM_even]; ring⟩
  have hT_sub : T ⊆ P.m.primeFactors := fun r hr => by
    obtain ⟨hrM, hr4⟩ := Finset.mem_filter.mp hr; have hrp := Nat.prime_of_mem_primeFactors hrM
    have hr_dvd : r ∣ 2 * (P.s * P.v ^ 2) := by rw [← mul_assoc, ← P.hsigma_p]; exact (Nat.dvd_of_mem_primeFactors hrM).trans hM_dvd_σ
    have hr_sv : r ∣ P.s * P.v ^ 2 := (hrp.dvd_mul.mp hr_dvd).resolve_left fun h2 => (by omega : r ≠ 2) ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2)
    exact (Finset.mem_insert.mp (hpf.1 ▸ Nat.mem_primeFactors.mpr ⟨hrp, hr_sv.trans (sv2_dvd_n P), hperf.2.ne'⟩)).resolve_left (by have := P.hp4; omega)
  have hT_ge2 : ∀ r ∈ T, 2 ≤ h r := fun r hr => by
    obtain ⟨hrM, hr4⟩ := Finset.mem_filter.mp hr
    have hno := no_euler_two_cycle_of_three_mod_four_dvd_B_half P (Nat.prime_of_mem_primeFactors hrM) hr4 ((Nat.dvd_of_mem_primeFactors hrM).trans ⟨2, by rw [mul_comm, ← hM_even]⟩)
    exact two_le_h_of_no_euler_edge hodd hperf P hrec hge1 (hT_sub hr) fun hdvd => hno ⟨hpf.1.symm ▸ Finset.mem_insert_of_mem (hT_sub hr), hp_in, hdvd⟩
  have hP_pp : sigmaForwardProb n P.p P.p = 0 := by unfold sigmaForwardProb sigmaLogWeight; rw [valuation_sigma_self_pow P.hp_prime, Nat.cast_zero, zero_mul, zero_div]
  have hsum_U := hP_sum P.p hp_in; rw [sum_pf_split P, hP_pp, zero_add] at hsum_U
  have hRp_ge : 2 + ∑ r ∈ T, sigmaForwardProb n P.p r ≤ 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n P.p r * h r := by
    rw [sum_pf_split P, hp0, mul_zero, zero_add, ← Finset.sum_sdiff hT_sub]
    have h1 := Finset.sum_le_sum fun r (hr : r ∈ T) => mul_le_mul_of_nonneg_left (hT_ge2 r hr) (hP_nn P.p hp_in r (hpf.1.symm ▸ Finset.mem_insert_of_mem (hT_sub hr)))
    have h2 := Finset.sum_le_sum fun r (hr : r ∈ P.m.primeFactors \ T) => mul_le_mul_of_nonneg_left (hge1 r (Finset.mem_sdiff.mp hr).1) (hP_nn P.p hp_in r (hpf.1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hr).1))
    rw [← Finset.sum_mul] at h1 h2; have hsp : ∑ r ∈ P.m.primeFactors \ T, sigmaForwardProb n P.p r + ∑ r ∈ T, sigmaForwardProb n P.p r = 1 := by rw [Finset.sum_sdiff hT_sub, hsum_U]
    linarith
  have hlog_B3 : Real.log ((∏ r ∈ T, r ^ M.factorization r : ℕ) : ℝ) = ∑ r ∈ T, (M.factorization r : ℝ) * Real.log (r : ℝ) := by
    have hc : ((∏ r ∈ T, r ^ M.factorization r : ℕ) : ℝ) = ∏ r ∈ T, (r : ℝ) ^ M.factorization r := by rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ => by rw [Nat.cast_pow]
    rw [hc, Real.log_prod fun r hr => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)]
    exact Finset.sum_congr rfl fun r _ => Real.log_pow (r : ℝ) (M.factorization r)
  have hM_ne : M ≠ 0 := by have := pow_pos P.hp_prime.pos k; omega
  have hWout_p := sigmaOutWeight_euler hodd hperf P
  have hdiv_le : Real.log ((∏ r ∈ T, r ^ M.factorization r : ℕ) : ℝ) / Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) ≤ ∑ r ∈ T, sigmaForwardProb n P.p r := by
    unfold sigmaForwardProb; rw [← Finset.sum_div, hWout_p, hlog_B3]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr => ?_) (hWout_p ▸ sigmaOutWeight_pos hodd hperf P hp_in).le
    unfold sigmaLogWeight; rw [factorization_euler_prime P]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.factorization_le_iff_dvd hM_ne (sigma_pos _ _ (pow_ne_zero _ P.hp_prime.ne_zero)).ne').mpr hM_dvd_σ r))
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).log_pos.le
  linarith

/-! ### 3. Forward and Backward Stokes–Markov Spectral Duality -/

/-- **Block 3A — Forward Stokes–Markov Spectral Law**:
`log(s v^2) * R_p + ∑_{q ∣ m} log(σ(q ^ a_q) / q ^ a_q) * h q = log n`,
yielding `log(s v^2) * (R_p - 2) ≤ log(s u^2)` and `R_p < log n / log(s v^2)`. -/
theorem sigma_harmonic_hitting_stokes_law {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {h : ℕ → ℝ} (hp0 : h P.p = 0)
    (hrec : ∀ q ∈ P.m.primeFactors, h q = 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n q r * h r) :
    let R_p := 1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n P.p r * h r
    Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) * R_p + ∑ q ∈ P.m.primeFactors,
        Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ)) * h q = Real.log (n : ℝ) ∧
    Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) * (R_p - 2) ≤ Real.log ((P.s * P.u ^ 2 : ℕ) : ℝ) ∧
    R_p < Real.log (n : ℝ) / Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) := by
  dsimp only; have hpf := omega_and_radical_eq_of_params n P
  have hp_in : P.p ∈ n.primeFactors := hpf.1.symm ▸ Finset.mem_insert_self P.p P.m.primeFactors
  have hWout_p := sigmaOutWeight_euler hodd hperf P
  have hWout_pos : 0 < Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) := hWout_p ▸ sigmaOutWeight_pos hodd hperf P hp_in
  have hstokes := sigma_discrete_stokes_identity hodd hperf P h; simp only [hp0, sub_zero] at hstokes
  have hrow : ∀ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * (h q - h r) =
      sigmaOutWeight n q * (h q - ∑ r ∈ n.primeFactors, sigmaForwardProb n q r * h r) := fun q hq => by
    have hmul : ∀ r ∈ n.primeFactors, sigmaLogWeight n q r * h r = sigmaOutWeight n q * (sigmaForwardProb n q r * h r) := fun r _ => by
      unfold sigmaForwardProb; rw [← mul_assoc, mul_div_cancel₀ _ (sigmaOutWeight_pos hodd hperf P hq).ne']
    rw [mul_sub, Finset.mul_sum, ← Finset.sum_congr rfl hmul]; unfold sigmaOutWeight; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
  have hLHS : ∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * (h q - h r) =
      Real.log (n : ℝ) - Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ) * (1 + ∑ r ∈ n.primeFactors, sigmaForwardProb n P.p r * h r) := by
    rw [Finset.sum_congr rfl hrow, sum_pf_split P]
    have hU := Finset.sum_congr (s₁ := P.m.primeFactors) rfl fun q hq =>
      show sigmaOutWeight n q * (h q - ∑ r ∈ n.primeFactors, sigmaForwardProb n q r * h r) = sigmaOutWeight n q by rw [hrec q hq]; ring
    have hs : ∑ q ∈ n.primeFactors, sigmaOutWeight n q = Real.log (n : ℝ) := by unfold sigmaOutWeight; rw [Finset.sum_comm]; exact sum_in_eq_log_n hodd hperf
    rw [sum_pf_split P] at hs; rw [hU, hp0, hWout_p]; linarith [hWout_p]
  obtain ⟨hP_nn, hP_sum⟩ := forwardProb_props hodd hperf P
  obtain ⟨hdiff_pos, hsum_ge⟩ := sum_log_abundancy_ge hodd hperf P (one_le_hitting_of_stochastic P (sigmaForwardProb n)
    (fun q hq => hP_nn q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq)) (fun q hq => hP_sum q (hpf.1.symm ▸ Finset.mem_insert_of_mem hq)) hp0 hrec)
  exact ⟨by linarith [hstokes, hLHS], by linarith [log_n_decomp P], (lt_div_iff₀ hWout_pos).mpr (by linarith)⟩

/-- **Block 3B — Rational Backward Stokes–Markov Spectral Law**:
Existence, uniqueness, `1 ≤ hQ r`, opposite-sign Stokes law `(α log p) * R_Q = log n + ∑_{q ∣ m} log(σ(q ^ a_q) / q ^ a_q) * hQ q`,
strict bound `log n < (α log p) * R_Q`, and `log(s u^2) ≤ (α log p) * (R_Q - 2)`. -/
theorem sigma_backward_rational_hitting_stokes_law {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (∃! hQ : ℕ → ℝ, (∀ r ∉ n.primeFactors, hQ r = 0) ∧ hQ P.p = 0 ∧
      ∀ r ∈ P.m.primeFactors, hQ r = 1 + ∑ q ∈ n.primeFactors, sigmaBackwardProb n r q * hQ q) ∧
    (∀ hQ : ℕ → ℝ, hQ P.p = 0 →
      (∀ r ∈ P.m.primeFactors, hQ r = 1 + ∑ q ∈ n.primeFactors, sigmaBackwardProb n r q * hQ q) →
      let R_Q := 1 + ∑ q ∈ n.primeFactors, sigmaBackwardProb n P.p q * hQ q
      (∀ r ∈ P.m.primeFactors, 1 ≤ hQ r) ∧
      (P.α : ℝ) * Real.log (P.p : ℝ) * R_Q = Real.log (n : ℝ) + ∑ q ∈ P.m.primeFactors,
          Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ)) * hQ q ∧
      Real.log (n : ℝ) < (P.α : ℝ) * Real.log (P.p : ℝ) * R_Q ∧
      Real.log ((P.s * P.u ^ 2 : ℕ) : ℝ) ≤ (P.α : ℝ) * Real.log (P.p : ℝ) * (R_Q - 2)) := by
  have hpf := omega_and_radical_eq_of_params n P; have hp_in : P.p ∈ n.primeFactors := hpf.1.symm ▸ Finset.mem_insert_self P.p P.m.primeFactors
  have hσn : σ 1 n = 2 * n := sigma_one_apply n ▸ (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hQ_sum : ∀ r ∈ n.primeFactors, ∑ q ∈ n.primeFactors, sigmaBackwardProb n r q = 1 := fun r hr => by
    unfold sigmaBackwardProb; have hrp := Nat.prime_of_mem_primeFactors hr
    have ha := hrp.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    rw [← Finset.sum_div, ← Nat.cast_sum, valuation_conservation hodd hperf hrp (ne_two_of_pf hodd hr)]
    exact div_self (Nat.cast_ne_zero.mpr ha.ne')
  have hQ_reach : ∀ S ⊆ P.m.primeFactors, S.Nonempty → (∀ r ∈ S, ∀ q ∈ n.primeFactors, 0 < sigmaBackwardProb n r q → q ∈ S) → False := by
    intro S hSU ⟨s0, hs0⟩ hScl
    have hall := closed_eq_primeFactors hperf.2.ne' hσn Finset.sdiff_subset
      ⟨P.p, Finset.mem_sdiff.mpr ⟨hp_in, fun h => hpf.2.1 (hSU h)⟩⟩ fun q hqC r hrV hdvd =>
        Finset.mem_sdiff.mpr ⟨hrV, fun hrS => by
          have hqV := (Finset.mem_sdiff.mp hqC).1; have hrp := Nat.prime_of_mem_primeFactors hrV
          exact (Finset.mem_sdiff.mp hqC).2 (hScl r hrS q hqV (div_pos (Nat.cast_pos.mpr
            (hrp.factorization_pos_of_dvd (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hqV).ne_zero)).ne' hdvd))
            (Nat.cast_pos.mpr (hrp.factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hrV)))))⟩
    have hs0C : s0 ∈ n.primeFactors \ S := by rw [hall]; exact hpf.1.symm ▸ Finset.mem_insert_of_mem (hSU hs0)
    exact (Finset.mem_sdiff.mp hs0C).2 hs0
  refine ⟨exists_unique_hitting_of_stochastic P (sigmaBackwardProb n) (fun _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun r hr => hQ_sum r (hpf.1.symm ▸ Finset.mem_insert_of_mem hr)) hQ_reach, fun hQ hQp0 hQrec => ?_⟩
  dsimp only
  have hge1 := one_le_hitting_of_stochastic P (sigmaBackwardProb n) (fun _ _ _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun r hr => hQ_sum r (hpf.1.symm ▸ Finset.mem_insert_of_mem hr)) hQp0 hQrec
  have hstokes := sigma_discrete_stokes_identity hodd hperf P hQ; simp only [hQp0, sub_zero] at hstokes
  have hcol : ∀ r ∈ n.primeFactors, ∑ q ∈ n.primeFactors, sigmaLogWeight n q r * (hQ q - hQ r) =
      sigmaInWeight n r * ((∑ q ∈ n.primeFactors, sigmaBackwardProb n r q * hQ q) - hQ r) := fun r hr => by
    have ha : (n.factorization r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      ((Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd hperf.2.ne' (Nat.dvd_of_mem_primeFactors hr)).ne'
    have hmul : ∀ q ∈ n.primeFactors, sigmaLogWeight n q r * hQ q = sigmaInWeight n r * (sigmaBackwardProb n r q * hQ q) := fun q _ => by
      rw [sigmaInWeight_eq hodd hperf hr]; unfold sigmaLogWeight sigmaBackwardProb; field_simp [ha]
    rw [mul_sub, Finset.mul_sum, ← Finset.sum_congr rfl hmul]; unfold sigmaInWeight; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_sub _ _ _
  have hLHS : ∑ q ∈ n.primeFactors, ∑ r ∈ n.primeFactors, sigmaLogWeight n q r * (hQ q - hQ r) =
      (P.α : ℝ) * Real.log (P.p : ℝ) * (1 + ∑ q ∈ n.primeFactors, sigmaBackwardProb n P.p q * hQ q) - Real.log (n : ℝ) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl hcol, sum_pf_split P]
    have hU : ∑ r ∈ P.m.primeFactors, sigmaInWeight n r * ((∑ q ∈ n.primeFactors, sigmaBackwardProb n r q * hQ q) - hQ r) =
        - ∑ r ∈ P.m.primeFactors, sigmaInWeight n r := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r hr => by rw [hQrec r hr]; ring
    have hs := sum_in_eq_log_n hodd hperf; rw [sum_pf_split P] at hs
    have hWin_p : sigmaInWeight n P.p = (P.α : ℝ) * Real.log (P.p : ℝ) := by rw [sigmaInWeight_eq hodd hperf hp_in, factorization_euler_prime P]
    rw [hU, hQp0, hWin_p]; linarith [hWin_p]
  obtain ⟨hdiff_pos, hsum_ge⟩ := sum_log_abundancy_ge hodd hperf P hge1
  exact ⟨hge1, by linarith [hstokes, hLHS], by linarith, by linarith [log_n_decomp P]⟩

/-! ### 4. Shannon Entropy Conservation, Kullback–Leibler Identity & Integrality Cap -/

private theorem nat_mul_log_mul_log_eq (m : ℕ) {L : ℝ} (hL : 0 < L) :
    ((m : ℝ) * L) * Real.log ((m : ℝ) * L) = ((m : ℝ) * Real.log (m : ℝ)) * L + ((m : ℝ) * L) * Real.log L := by
  rcases eq_or_ne m 0 with rfl | hm; · simp only [Nat.cast_zero, zero_mul, Real.log_zero, add_zero]
  · rw [Real.log_mul (Nat.cast_ne_zero.mpr hm) hL.ne']; ring
private theorem nat_mul_log_nonneg (m : ℕ) : 0 ≤ (m : ℝ) * Real.log (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm; · simp only [Nat.cast_zero, zero_mul, le_refl]
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm))

/-- **Block 4 — Shannon Entropy Conservation, KL Identity & Global Branching Entropy Cap**:
Exact row–column entropy balance, column integrality cap (`H_col(p) = 0` at `α = 1`), exact KL identity
`UB - Δ = KL(Win ‖ Wout) ≥ 0`, and global branching entropy ceiling with `Wout(p) = log(s v^2)`. -/
theorem sigma_entropy_conservation_and_cap {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    let Δ := ∑ q ∈ n.primeFactors, (sigmaOutWeight n q * Real.log (sigmaOutWeight n q) - sigmaInWeight n q * Real.log (sigmaInWeight n q))
    let UB := ∑ q ∈ P.m.primeFactors, Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ)) *
      Real.log (sigmaOutWeight n q / sigmaOutWeight n P.p)
    let KL := ∑ q ∈ n.primeFactors, sigmaInWeight n q * Real.log (sigmaInWeight n q / sigmaOutWeight n q)
    (∑ q ∈ n.primeFactors, sigmaRowEntropy n q - ∑ r ∈ n.primeFactors, sigmaColEntropy n r = Δ) ∧
    (∀ r ∈ n.primeFactors, sigmaColEntropy n r ≤ ((n.factorization r : ℝ) * Real.log (r : ℝ)) * Real.log (n.factorization r : ℝ)) ∧
    (P.α = 1 → sigmaColEntropy n P.p = 0) ∧ (UB - Δ = KL ∧ 0 ≤ KL) ∧
    (∑ q ∈ n.primeFactors, sigmaRowEntropy n q ≤
      ∑ r ∈ n.primeFactors, ((n.factorization r : ℝ) * Real.log (r : ℝ)) * Real.log (n.factorization r : ℝ) +
      ∑ q ∈ P.m.primeFactors, Real.log ((σ 1 (q ^ n.factorization q) : ℝ) / (q ^ n.factorization q : ℝ)) *
        Real.log (Real.log (σ 1 (q ^ n.factorization q) : ℝ) / Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ))) := by
  dsimp only; have hpf := omega_and_radical_eq_of_params n P
  have hp_in : P.p ∈ n.primeFactors := hpf.1.symm ▸ Finset.mem_insert_self P.p P.m.primeFactors
  have hcons : ∑ q ∈ n.primeFactors, sigmaRowEntropy n q - ∑ r ∈ n.primeFactors, sigmaColEntropy n r =
      ∑ q ∈ n.primeFactors, (sigmaOutWeight n q * Real.log (sigmaOutWeight n q) - sigmaInWeight n q * Real.log (sigmaInWeight n q)) := by
    unfold sigmaRowEntropy sigmaColEntropy; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_comm (s := n.primeFactors) (t := n.primeFactors) (f := fun q r => sigmaLogWeight n q r * Real.log (sigmaLogWeight n q r)),
      Finset.sum_sub_distrib]; ring
  have hcol_id : ∀ r ∈ n.primeFactors, sigmaColEntropy n r = ((n.factorization r : ℝ) * Real.log (r : ℝ)) * Real.log (n.factorization r : ℝ) -
      (∑ q ∈ n.primeFactors, ((σ 1 (q ^ n.factorization q)).factorization r : ℝ) *
        Real.log ((σ 1 (q ^ n.factorization q)).factorization r : ℝ)) * Real.log (r : ℝ) := by
    intro r hr; have hL := (Nat.prime_of_mem_primeFactors hr).log_pos
    have hcr := valuation_conservation hodd hperf (Nat.prime_of_mem_primeFactors hr) (ne_two_of_pf hodd hr)
    unfold sigmaColEntropy; rw [sigmaInWeight_eq hodd hperf hr, nat_mul_log_mul_log_eq _ hL]
    have hs : ∑ q ∈ n.primeFactors, sigmaLogWeight n q r * Real.log (sigmaLogWeight n q r) =
        (∑ q ∈ n.primeFactors, ((σ 1 (q ^ n.factorization q)).factorization r : ℝ) *
          Real.log ((σ 1 (q ^ n.factorization q)).factorization r : ℝ)) * Real.log (r : ℝ) +
        ((n.factorization r : ℝ) * Real.log (r : ℝ)) * Real.log (Real.log (r : ℝ)) := by
      unfold sigmaLogWeight; rw [Finset.sum_congr rfl fun _ _ => nat_mul_log_mul_log_eq _ hL, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, hcr]
    rw [hs]; ring
  have hcol_cap : ∀ r ∈ n.primeFactors, sigmaColEntropy n r ≤ ((n.factorization r : ℝ) * Real.log (r : ℝ)) * Real.log (n.factorization r : ℝ) := by
    intro r hr; rw [hcol_id r hr]
    have hnn : 0 ≤ (∑ q ∈ n.primeFactors, ((σ 1 (q ^ n.factorization q)).factorization r : ℝ) *
        Real.log ((σ 1 (q ^ n.factorization q)).factorization r : ℝ)) * Real.log (r : ℝ) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => nat_mul_log_nonneg _) (Nat.prime_of_mem_primeFactors hr).log_pos.le
    linarith
  have hcol_p1 : P.α = 1 → sigmaColEntropy n P.p = 0 := fun hα1 => by
    rw [hcol_id P.p hp_in, factorization_euler_prime P, hα1, Nat.cast_one, Real.log_one, mul_zero]
    have hcp := valuation_conservation hodd hperf P.hp_prime (ne_two_of_pf hodd hp_in); rw [factorization_euler_prime P, hα1] at hcp
    have hz : ∑ q ∈ n.primeFactors, ((σ 1 (q ^ n.factorization q)).factorization P.p : ℝ) *
        Real.log ((σ 1 (q ^ n.factorization q)).factorization P.p : ℝ) = 0 := Finset.sum_eq_zero fun q hq => by
      have hle : (σ 1 (q ^ n.factorization q)).factorization P.p ≤ 1 := by
        (conv_rhs => rw [← hcp]); exact Finset.single_le_sum (f := fun x => (σ 1 (x ^ n.factorization x)).factorization P.p) (fun _ _ => Nat.zero_le _) hq
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h <;> (rw [h]; norm_num)
    rw [hz, zero_mul, sub_zero]
  have hUB_eq : ∑ q ∈ P.m.primeFactors, logI n q * Real.log (sigmaOutWeight n q / sigmaOutWeight n P.p) =
      ∑ q ∈ n.primeFactors, (sigmaOutWeight n q - sigmaInWeight n q) * Real.log (sigmaOutWeight n q) := by
    rw [sum_out_sub_in_mul_eq hodd hperf P (fun q => Real.log (sigmaOutWeight n q))]
    exact Finset.sum_congr rfl fun q hq => by
      rw [Real.log_div (sigmaOutWeight_pos hodd hperf P (hpf.1.symm ▸ Finset.mem_insert_of_mem hq)).ne' (sigmaOutWeight_pos hodd hperf P hp_in).ne']
  have hKL_id : (∑ q ∈ P.m.primeFactors, logI n q * Real.log (sigmaOutWeight n q / sigmaOutWeight n P.p)) -
      (∑ q ∈ n.primeFactors, (sigmaOutWeight n q * Real.log (sigmaOutWeight n q) - sigmaInWeight n q * Real.log (sigmaInWeight n q))) =
      ∑ q ∈ n.primeFactors, sigmaInWeight n q * Real.log (sigmaInWeight n q / sigmaOutWeight n q) := by
    rw [hUB_eq, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q hq => by rw [Real.log_div (sigmaInWeight_pos hodd hperf hq).ne' (sigmaOutWeight_pos hodd hperf P hq).ne']; ring
  have hKL_nn : 0 ≤ ∑ q ∈ n.primeFactors, sigmaInWeight n q * Real.log (sigmaInWeight n q / sigmaOutWeight n q) := by
    have h0 : ∑ q ∈ n.primeFactors, (sigmaInWeight n q - sigmaOutWeight n q) = 0 := by
      have := sum_out_sub_in_zero n; rw [Finset.sum_sub_distrib] at this ⊢; linarith
    refine h0 ▸ Finset.sum_le_sum fun q hq => ?_
    have hwo := sigmaOutWeight_pos hodd hperf P hq; have hwi := sigmaInWeight_pos hodd hperf hq
    have hl := Real.log_le_sub_one_of_pos (div_pos hwo hwi); rw [Real.log_div hwo.ne' hwi.ne'] at hl; rw [Real.log_div hwi.ne' hwo.ne']
    have hm := mul_le_mul_of_nonneg_left hl hwi.le; have hs : sigmaInWeight n q * (sigmaOutWeight n q / sigmaInWeight n q - 1) = sigmaOutWeight n q - sigmaInWeight n q := by field_simp [hwi.ne']
    linarith
  have hUB_exp := Finset.sum_congr (s₁ := P.m.primeFactors) rfl fun q hq =>
    show logI n q * Real.log (sigmaOutWeight n q / sigmaOutWeight n P.p) =
      logI n q * Real.log (Real.log (σ 1 (q ^ n.factorization q) : ℝ) / Real.log ((P.s * P.v ^ 2 : ℕ) : ℝ)) by
      rw [sigmaOutWeight_non_euler hperf P hq, sigmaOutWeight_euler hodd hperf P]
  exact ⟨hcons, hcol_cap, hcol_p1, ⟨hKL_id, hKL_nn⟩, by linarith [Finset.sum_le_sum hcol_cap]⟩

/-! ### 5. Anti-Spoof Certificate on Descartes' Spoof -/

/-- **Block 5 — Anti-Spoof Filter on `descartesSpoof`**:
`198585576189 = 3² · 7² · 11² · 13² · 22021¹` is spoof-perfect with composite formal Euler base `22021 = 19 ^ 2 * 61`,
splitting across `σ 1 (7 ^ 2) = 57`, `σ 1 (11 ^ 2) = 133`, `σ 1 (13 ^ 2) = 183` so no row is divisible by `22021`,
breaking column integrality and the `α = 1` zero-entropy law `sigmaColEntropy n P.p = 0`. -/
theorem descartesSpoof_stokes_spectral_filter :
    let D := (spoofValue descartesSpoof).natAbs
    IsSpoofPerfect descartesSpoof ∧ D = 198585576189 ∧ ¬ Nat.Prime 22021 ∧ ¬ Nat.Perfect D ∧
    22021 = 19 ^ 2 * 61 ∧ 19 ∣ σ 1 (7 ^ 2) ∧ 19 ∣ σ 1 (11 ^ 2) ∧ 61 ∣ σ 1 (13 ^ 2) ∧
    ¬ (22021 ∣ σ 1 (7 ^ 2)) ∧ ¬ (22021 ∣ σ 1 (11 ^ 2)) ∧ ¬ (22021 ∣ σ 1 (13 ^ 2)) := by
  have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by unfold descartesSpoof spoofValue; norm_num
  have hσ7 : σ 1 (7 ^ 2) = 57 := by rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]; norm_num [sum_range_succ]
  have hσ11 : σ 1 (11 ^ 2) = 133 := by rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 11)]; norm_num [sum_range_succ]
  have hσ13 : σ 1 (13 ^ 2) = 183 := by rw [sigma_one_apply_prime_pow (by norm_num : Nat.Prime 13)]; norm_num [sum_range_succ]
  exact ⟨descartesSpoof_isSpoofPerfect, hD, by norm_num, descartesSpoof_true_radical_eq_and_not_perfect.2,
    by norm_num, by rw [hσ7]; norm_num, by rw [hσ11]; norm_num, by rw [hσ13]; norm_num,
    by rw [hσ7]; norm_num, by rw [hσ11]; norm_num, by rw [hσ13]; norm_num⟩

end Strategy.Proofs
