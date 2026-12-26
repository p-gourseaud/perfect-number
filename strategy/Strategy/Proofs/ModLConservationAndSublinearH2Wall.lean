module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import PerfectNumber.Basic
public import Assumptions.ExternalConjectures
public import Assumptions.Helpers
public import Strategy.CanonicalForm
public import Strategy.Proofs.RestrainedBigOmega
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.CyclotomicOrderABCSmoothWall
import Strategy.Proofs.PrimePowerCyclotomicConservation
import Strategy.Proofs.RadicalAndSpoof
import Strategy.Proofs.SuperNortonPastenCoupling

/-!
# Mod-`ℓ` Conservation Laws & Sublinear-`H_{≠2}` Smoothness Breakthrough (Pure Mathlib `v4.37.0`)

Pure-Mathlib formalization (zero `sorry`, zero `axiom`, zero `native_decide`, zero new global
`instance`, zero `MeasureTheory`/`Complex` imports) of:

1. **Mod-`ℓ` prime-power cyclotomic laws** (`phi_prime_mod_sq_eq_ell`,
   `prime_dvd_phi_prime_mod_one`): exact congruence `σ₁(q^{ℓ-1}) ≡ ℓ (mod ℓ²)`, exact valuation
   `v_ℓ(σ₁(q^{ℓ-1})) = 1`, nontrivial cofactor `2 ≤ σ₁(q^{ℓ-1}) / ℓ`, and primitive prime divisor
   congruence `r ≡ 1 (mod ℓ)`.
2. **Global mod-`ℓ` valuation & mass conservation** (`opn_mod_ell_one_card_le_val`,
   `opn_mod_ell_card_and_prod_conservation`): unconditional pure-`ℕ` upper bounds on
   `#{q ∣ n : v_q(n) = ℓ - 1}` and `∏_{q ∈ B_{≠1}} q^{ℓ-1}` in terms of `v_ℓ(n)` and primes
   `r ≡ 1 (mod ℓ)` with `v_r(n) ≠ ℓ - 1`.
3. **Mod-3 specialization & uniform-exponent wall**
   (`opn_mod3_omega_bigOmega_log_and_uniform_exp`): unconditional pure-`ℕ` bounds on `ω(n)`,
   `Ω(n)`, strict `3 ∤ n` product conservation, and `ω(n) ≤ 2 + (ℓ - 1)² + ℓ · α` for uniform
   non-Euler exponent `ℓ - 1`.
4. **Breaking the `2/3` smoothness wall under `EffectiveABC` alone**
   (`opn_omega_bigOmega_log_le_of_abc_and_Hne2`,
   `finite_m_smooth_opn_gt_two_thirds_of_abc_and_sublinear_Hne2`,
   `finite_m_smooth_k_restrained_opn_lt_two_of_abc`): works on EVERY OPN including Model M3
   (`p₁ ∈ {3, 5, 7}`), pushing the smoothness finiteness threshold from `2/3` up to
   `θ < 1 / (1/2 + β)` (and all the way to `θ < 2` for `k`-restrained OPNs at `β = 0`).
5. **Pure-`ℕ` anti-spoof certification** (`descartesSpoof_mod3_conservation_anti_spoof`):
   Descartes' spoof `198585576189` violates `opn_mod_ell_one_card_le_val` at `ℓ = 3`
   (`|{7, 13, 19}| = 3 > 2 = v_3`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Helpers (`_mlc`) -/

private theorem sigma_prime_pow_pred_eq_phi_mlc {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) :
    σ 1 (q ^ (ℓ - 1)) = phiPrimePow ℓ 1 q := by
  rw [sigma_one_prime_pow hq, Nat.sub_add_cancel hℓ.one_le]
  unfold phiPrimePow
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.sub_self, pow_zero, mul_one]

private theorem sigma_prime_pow_gt_pow_mlc {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    q ^ k < σ 1 (q ^ k) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have h0 : 0 < ∑ i ∈ Finset.range k, q ^ i :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq.pos j) ⟨0, Finset.mem_range.mpr hk⟩
  omega

private theorem odd_of_mem_primeFactors_mlc {n q : ℕ} (hodd : Odd n) (hq : q ∈ n.primeFactors) :
    Odd q := by
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  rcases Nat.even_or_odd q with hqev | hqod
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hodd)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hqev) hqdvd))
  · exact hqod

private theorem prod_lt_prod_of_nonempty_mlc {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (hs : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs' : s.Nonempty
    · exact Nat.mul_lt_mul_of_lt_of_lt hfa
        (ih hs' fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']
      simpa only [Finset.prod_empty, mul_one] using hfa

private theorem bigOmega_eq_sum_factorization_mlc {n : ℕ} (hn : n ≠ 0) :
    bigOmega n = ∑ q ∈ n.primeFactors, n.factorization q := by
  unfold bigOmega
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using
      Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  have hgen : ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, q.Prime) →
      (∏ q ∈ S, q ^ f q).primeFactorsList.length = ∑ q ∈ S, f q := by
    intro S f hpr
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
        (Nat.perm_primeFactorsList_mul (pow_pos ha_pr.pos _).ne' hprod_ne).length_eq,
        List.length_append, ha_pr.primeFactorsList_pow, List.length_replicate, ih hS_pr]
  exact hgen n.primeFactors n.factorization fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem one_lt_log_three_mlc : (1 : ℝ) < Real.log 3 := by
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

private theorem log_le_inv_mul_rpow_mlc {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1
  have hdiv : Real.log x ≤ x ^ η / η := (le_div_iff₀ hη).mpr (by linarith)
  simpa only [one_div, inv_mul_eq_div] using hdiv

private theorem opn_n_and_Y_ge_three_mlc {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    3 ≤ n ∧ 3 ≤ nthLargestPrimeFactor n 1 := by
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
  have hmf_odd : Odd n.minFac := odd_of_mem_primeFactors_mlc hodd hmf_mem
  have hmf3 : 3 ≤ n.minFac := by
    have := hmf_pr.two_le
    have := Nat.odd_iff.mp hmf_odd
    omega
  exact ⟨le_trans hmf3 (Nat.le_of_dvd hn_pos hmf_dvd),
    le_trans hmf3 (le_nthLargestPrimeFactor_one_of_mem hmf_mem)⟩

/-! ### Block 1 — Mod-`ℓ` Prime-Power Cyclotomic Congruence & Primitive Divisors -/

/-- **Mod-`ℓ²` exact congruence for `σ₁(q^{ℓ-1})`**:
for every odd prime `ℓ` and every prime `q` with `q % ℓ = 1`:
1. `σ 1 (q ^ (ℓ - 1)) % ℓ ^ 2 = ℓ`;
2. `(σ 1 (q ^ (ℓ - 1))).factorization ℓ = 1`;
3. `2 ≤ σ 1 (q ^ (ℓ - 1)) / ℓ`. -/
theorem phi_prime_mod_sq_eq_ell {ℓ q : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hq : q.Prime) (hmod : q % ℓ = 1) :
    σ 1 (q ^ (ℓ - 1)) % ℓ ^ 2 = ℓ ∧
    (σ 1 (q ^ (ℓ - 1))).factorization ℓ = 1 ∧
    2 ≤ σ 1 (q ^ (ℓ - 1)) / ℓ := by
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    have := Nat.odd_iff.mp hℓ_odd
    omega
  have hq_odd : Odd q := by
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2, Nat.mod_eq_of_lt (by omega : 2 < ℓ)] at hmod
      omega
    exact hq.odd_of_ne_two hq_ne2
  have hσ_eq : σ 1 (q ^ (ℓ - 1)) = phiPrimePow ℓ 1 q :=
    sigma_prime_pow_pred_eq_phi_mlc hℓ hq
  -- Step 1: exact congruence `σ 1 (q ^ (ℓ - 1)) % ℓ ^ 2 = ℓ` via `ZMod (ℓ ^ 2)`
  have hmod_sq : σ 1 (q ^ (ℓ - 1)) % ℓ ^ 2 = ℓ := by
    set t : ℕ := q / ℓ
    have hq_eq : q = 1 + t * ℓ := by
      have hdiv := Nat.div_add_mod q ℓ
      have hmul : ℓ * t + 1 = q := by simpa only [t, hmod] using hdiv
      rw [mul_comm] at hmul
      omega
    have hℓ2_zero : (ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) = 0 := by
      have : ((ℓ ^ 2 : ℕ) : ZMod (ℓ ^ 2)) = 0 := ZMod.natCast_self (ℓ ^ 2)
      simpa only [sq, Nat.cast_mul] using this
    have hpow : ∀ i : ℕ, (q : ZMod (ℓ ^ 2)) ^ i =
        1 + (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
      intro i
      induction i with
      | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
      | succ i ih =>
        rw [pow_succ (q : ZMod (ℓ ^ 2)) i, ih]
        have hq_z : (q : ZMod (ℓ ^ 2)) = 1 + (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
          rw [hq_eq]
          push_cast
          rfl
        rw [hq_z]
        calc
          (1 + (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) *
              (1 + (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)))
            = 1 + ((i : ZMod (ℓ ^ 2)) + 1) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) +
                (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) ^ 2 *
                  ((ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) := by ring
          _ = 1 + ((i + 1 : ℕ) : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
                rw [hℓ2_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
    have hsum_z : ((σ 1 (q ^ (ℓ - 1)) : ℕ) : ZMod (ℓ ^ 2)) = (ℓ : ZMod (ℓ ^ 2)) := by
      rw [sigma_one_prime_pow hq, Nat.sub_add_cancel hℓ.one_le, Nat.cast_sum]
      have hcast : ∀ i ∈ Finset.range ℓ, ((q ^ i : ℕ) : ZMod (ℓ ^ 2)) =
          1 + (i : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := fun i _ ↦ by
        rw [Nat.cast_pow, hpow i]
      rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
      have hmul_sum :
          ∑ x ∈ Finset.range ℓ, (x : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) =
            ((∑ x ∈ Finset.range ℓ, x : ℕ) : ZMod (ℓ ^ 2)) *
              (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2)) := by
        rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
      rw [hmul_sum, Finset.sum_range_id]
      have heven : Even (ℓ - 1) := by
        have := Nat.odd_iff.mp hℓ_odd
        exact Nat.even_iff.mpr (by omega)
      rcases heven with ⟨k, hk⟩
      have hdiv2 : ℓ * (ℓ - 1) / 2 = ℓ * k := by
        have : ℓ * (ℓ - 1) = 2 * (ℓ * k) := by rw [hk]; ring
        rw [this, Nat.mul_div_right _ (by decide)]
      rw [hdiv2]
      push_cast
      calc
        (ℓ : ZMod (ℓ ^ 2)) + (ℓ : ZMod (ℓ ^ 2)) * (k : ZMod (ℓ ^ 2)) *
            (t : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))
          = (ℓ : ZMod (ℓ ^ 2)) + (k : ZMod (ℓ ^ 2)) * (t : ZMod (ℓ ^ 2)) *
              ((ℓ : ZMod (ℓ ^ 2)) * (ℓ : ZMod (ℓ ^ 2))) := by ring
        _ = (ℓ : ZMod (ℓ ^ 2)) := by rw [hℓ2_zero, mul_zero, add_zero]
    have hmodeq : σ 1 (q ^ (ℓ - 1)) ≡ ℓ [MOD ℓ ^ 2] :=
      (ZMod.natCast_eq_natCast_iff _ _ (ℓ ^ 2)).mp hsum_z
    have hℓ_lt_sq : ℓ < ℓ ^ 2 := by
      rw [sq]
      exact lt_mul_of_one_lt_right hℓ.pos hℓ.one_lt
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hℓ_lt_sq] using hmodeq
  -- Step 2: exact `ℓ`-adic valuation `= 1`
  have hval : (σ 1 (q ^ (ℓ - 1))).factorization ℓ = 1 := by
    rw [hσ_eq, factorization_phiPrimePow_ell hℓ hℓ_odd]
    simp only [hmod, ↓reduceIte]
  -- Step 3: nontrivial cofactor `2 ≤ σ 1 (q ^ (ℓ - 1)) / ℓ`
  have hge2 : 2 ≤ σ 1 (q ^ (ℓ - 1)) / ℓ := by
    have hpsi_gt1 : 1 < psiPrimePow ℓ 1 q := one_lt_psiPrimePow hℓ hℓ_odd hq hq_odd
    have hpsi_eq : psiPrimePow ℓ 1 q = σ 1 (q ^ (ℓ - 1)) / ℓ := by
      rw [hσ_eq]
      unfold psiPrimePow
      simp only [hmod, ↓reduceIte]
    omega
  exact ⟨hmod_sq, hval, hge2⟩

/-- **Primitive prime divisor congruence for `σ₁(q^{ℓ-1})`**:
for every odd prime `ℓ` and prime `q ≠ ℓ`:
1. every prime `r ∣ σ 1 (q ^ (ℓ - 1))` with `r ≠ ℓ` satisfies `r % ℓ = 1`;
2. if `q % ℓ ≠ 1`, then `¬ (ℓ ∣ σ 1 (q ^ (ℓ - 1)))`. -/
theorem prime_dvd_phi_prime_mod_one {ℓ q : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hq : q.Prime) (_hq_ne : q ≠ ℓ) :
    (∀ r : ℕ, r.Prime → r ∣ σ 1 (q ^ (ℓ - 1)) → r ≠ ℓ → r % ℓ = 1) ∧
    (q % ℓ ≠ 1 → ¬ (ℓ ∣ σ 1 (q ^ (ℓ - 1)))) := by
  have hσ_eq : σ 1 (q ^ (ℓ - 1)) = phiPrimePow ℓ 1 q :=
    sigma_prime_pow_pred_eq_phi_mlc hℓ hq
  refine ⟨fun r hr hr_dvd hr_ne ↦ ?_, fun hq_ne1 hdvd ↦ ?_⟩
  · rw [hσ_eq, phiPrimePow_eq_mul_psiPrimePow hℓ] at hr_dvd
    rcases hr.dvd_mul.mp hr_dvd with hleft | hpsi
    · exfalso
      split_ifs at hleft
      · exact hr_ne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hleft)
      · exact hr.not_dvd_one hleft
    · have hmod := (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd le_rfl hr hpsi).2
      simpa only [pow_one] using hmod
  · rw [hσ_eq] at hdvd
    exact hq_ne1 ((ell_dvd_phiPrimePow_iff hℓ).mp hdvd)

/-! ### Block 2 — Global Mod-`ℓ` Valuation Cap, Cardinality & Product Conservation -/

/-- **Global mod-`ℓ` valuation cap**:
for every odd prime `ℓ` and every odd perfect number `n`,
`#{q ∈ n.primeFactors : q % ℓ = 1 ∧ ℓ ∣ v_q(n) + 1} ≤ v_ℓ(n)`. -/
theorem opn_mod_ell_one_card_le_val {n ℓ : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    (n.primeFactors.filter (fun q ↦ q % ℓ = 1 ∧ ℓ ∣ n.factorization q + 1)).card ≤
      n.factorization ℓ := by
  have hcap := (odd_perfect_ell_valuation_cap_multi_level hperf hℓ hℓ_odd (k := 1) le_rfl).2
  rw [one_mul] at hcap
  have hfilt : n.primeFactors.filter (fun q ↦ q % ℓ = 1 ∧ ℓ ∣ n.factorization q + 1) =
      (n.primeFactors.filter (fun q ↦ ℓ ^ 1 ∣ n.factorization q + 1)).filter
        (fun q ↦ q % ℓ = 1) := by
    ext q
    simp only [Finset.mem_filter, pow_one]
    tauto
  rw [hfilt]
  exact hcap

/-- **Global mod-`ℓ` cardinality and product conservation laws (100% pure `ℕ`)**:
for every odd prime `ℓ` and every odd perfect number `n`, setting
`B := {q ∈ n.primeFactors : v_q(n) = ℓ - 1}`,
`B₁ := {q ∈ B : q % ℓ = 1}`, and `B_ne1 := {q ∈ B : q ≠ ℓ ∧ q % ℓ ≠ 1}`:
1. `B.card ≤ 1 + (ℓ - 1) * v_ℓ(n) + ∑_{r ∣ n, r % ℓ = 1, v_r(n) ≠ ℓ - 1} v_r(n)`;
2. `∏_{q ∈ B_ne1} q^{ℓ - 1} ≤ ℓ^{v_ℓ(n)} * ∏_{r ∣ n, r % ℓ = 1, v_r(n) ≠ ℓ - 1} r^{v_r(n)}`;
3. strict `<` holds in (2) whenever `(B₁ ∪ B_ne1).Nonempty`. -/
theorem opn_mod_ell_card_and_prod_conservation {n ℓ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    let B := n.primeFactors.filter (fun q ↦ n.factorization q = ℓ - 1)
    let B₁ := B.filter (fun q ↦ q % ℓ = 1)
    let B_ne1 := B.filter (fun q ↦ q ≠ ℓ ∧ q % ℓ ≠ 1)
    B.card ≤ 1 + (ℓ - 1) * n.factorization ℓ +
      ∑ r ∈ n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1),
        n.factorization r ∧
    ∏ q ∈ B_ne1, q ^ (ℓ - 1) ≤
      ℓ ^ n.factorization ℓ *
        ∏ r ∈ n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1),
          r ^ n.factorization r ∧
    ((B₁ ∪ B_ne1).Nonempty →
      ∏ q ∈ B_ne1, q ^ (ℓ - 1) <
        ℓ ^ n.factorization ℓ *
          ∏ r ∈ n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1),
            r ^ n.factorization r) := by
  intro B B₁ B_ne1
  have hℓ3 : 3 ≤ ℓ := by
    have := hℓ.two_le
    have := Nat.odd_iff.mp hℓ_odd
    omega
  set D := n.primeFactors.filter (fun q ↦ ℓ ^ 1 ∣ n.factorization q + 1)
  set M := n.primeFactors.filter (fun r ↦ r % ℓ ^ 1 = 1)
  set R_other := n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1)
  have hB_sub_D : B ⊆ D := by
    intro q hq
    obtain ⟨hq_mem, hq_val⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq_mem, by rw [pow_one, hq_val, Nat.sub_add_cancel hℓ.one_le]⟩
  have hB₁_sub_cap :
      B₁ ⊆ n.primeFactors.filter (fun q ↦ q % ℓ = 1 ∧ ℓ ∣ n.factorization q + 1) := by
    intro q hq
    obtain ⟨hqB, hqmod⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_mem, hq_val⟩ := Finset.mem_filter.mp hqB
    exact Finset.mem_filter.mpr ⟨hq_mem, hqmod, by rw [hq_val, Nat.sub_add_cancel hℓ.one_le]⟩
  have hB₁_le_val : B₁.card ≤ n.factorization ℓ :=
    le_trans (Finset.card_le_card hB₁_sub_cap) (opn_mod_ell_one_card_le_val hodd hperf hℓ hℓ_odd)
  have hdisj_M : Disjoint B₁ R_other := by
    refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_
    exact (Finset.mem_filter.mp hr₂).2.2 (Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).1).2
  have hM_eq : M = B₁ ∪ R_other := by
    ext r
    simp only [M, B₁, B, R_other, Finset.mem_union, Finset.mem_filter, pow_one]
    constructor
    · rintro ⟨hr, hmod⟩
      by_cases hval : n.factorization r = ℓ - 1
      · left; exact ⟨⟨hr, hval⟩, hmod⟩
      · right; exact ⟨hr, hmod, hval⟩
    · rintro (⟨⟨hr, _⟩, hmod⟩ | ⟨hr, hmod, _⟩) <;> exact ⟨hr, hmod⟩
  -- Part 1: cardinality conservation via `odd_perfect_universal_ell_flux`
  have hflux : D.card ≤ ∑ r ∈ M, n.factorization r :=
    (odd_perfect_universal_ell_flux hodd hperf hℓ hℓ_odd (k := 1) le_rfl).2
  have hsum_M : ∑ r ∈ M, n.factorization r =
      (ℓ - 1) * B₁.card + ∑ r ∈ R_other, n.factorization r := by
    rw [hM_eq, Finset.sum_union hdisj_M]
    congr 1
    have hcongr : ∑ r ∈ B₁, n.factorization r = ∑ _r ∈ B₁, (ℓ - 1) :=
      Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard_bound : B.card ≤ 1 + (ℓ - 1) * n.factorization ℓ +
      ∑ r ∈ R_other, n.factorization r := by
    have h1 : B.card ≤ D.card := Finset.card_le_card hB_sub_D
    have h2 : (ℓ - 1) * B₁.card ≤ (ℓ - 1) * n.factorization ℓ :=
      Nat.mul_le_mul_left (ℓ - 1) hB₁_le_val
    omega
  -- Parts 2 & 3: product conservation via `odd_perfect_prime_pow_mass_transfer_dvd`
  have hdisj_B : Disjoint B₁ B_ne1 := by
    refine Finset.disjoint_left.mpr fun q hq₁ hq₂ ↦ ?_
    exact (Finset.mem_filter.mp hq₂).2.2 (Finset.mem_filter.mp hq₁).2
  have hB12_sub_D : B₁ ∪ B_ne1 ⊆ D := Finset.union_subset
    (Finset.Subset.trans (Finset.filter_subset _ _) hB_sub_D)
    (Finset.Subset.trans (Finset.filter_subset _ _) hB_sub_D)
  have hmass_dvd : (∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q) ∣ ∏ r ∈ M, r ^ n.factorization r := by
    have hd1 : (∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q) ∣ ∏ q ∈ D, psiPrimePow ℓ 1 q :=
      Finset.prod_dvd_prod_of_subset _ _ _ hB12_sub_D
    have hd2 := (odd_perfect_prime_pow_mass_transfer_dvd hperf hℓ hℓ_odd (k := 1) le_rfl).2
    exact dvd_trans hd1 hd2
  have hM_prod_pos : 0 < ∏ r ∈ M, r ^ n.factorization r :=
    Finset.prod_pos fun r hr ↦
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).pos _
  have hmass_le : ∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q ≤ ∏ r ∈ M, r ^ n.factorization r :=
    Nat.le_of_dvd hM_prod_pos hmass_dvd
  have hB₁_pow_pos : 0 < ∏ q ∈ B₁, q ^ (ℓ - 1) :=
    Finset.prod_pos fun q hq ↦
      pow_pos (Nat.prime_of_mem_primeFactors
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).pos _
  have hσ_eq_psi : ∀ q ∈ B₁ ∪ B_ne1,
      (if q % ℓ = 1 then ℓ else 1) * psiPrimePow ℓ 1 q = σ 1 (q ^ (ℓ - 1)) := by
    intro q hq
    have hq_pr : q.Prime := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    rw [sigma_prime_pow_pred_eq_phi_mlc hℓ hq_pr]
    exact (phiPrimePow_eq_mul_psiPrimePow hℓ).symm
  have hσ_prod_eq : ∏ q ∈ B₁ ∪ B_ne1, σ 1 (q ^ (ℓ - 1)) =
      ℓ ^ B₁.card * ∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q := by
    rw [Finset.prod_union hdisj_B, Finset.prod_union hdisj_B]
    have h1 : ∏ q ∈ B₁, σ 1 (q ^ (ℓ - 1)) = ℓ ^ B₁.card * ∏ q ∈ B₁, psiPrimePow ℓ 1 q := by
      calc
        ∏ q ∈ B₁, σ 1 (q ^ (ℓ - 1))
            = ∏ q ∈ B₁, (ℓ * psiPrimePow ℓ 1 q) := by
              refine Finset.prod_congr rfl fun q hq ↦ ?_
              have hmod : q % ℓ = 1 := (Finset.mem_filter.mp hq).2
              have h := hσ_eq_psi q (Finset.mem_union_left _ hq)
              simpa only [hmod, ↓reduceIte] using h.symm
        _ = (∏ _q ∈ B₁, ℓ) * ∏ q ∈ B₁, psiPrimePow ℓ 1 q := Finset.prod_mul_distrib
        _ = ℓ ^ B₁.card * ∏ q ∈ B₁, psiPrimePow ℓ 1 q := by rw [Finset.prod_const]
    have h2 : ∏ q ∈ B_ne1, σ 1 (q ^ (ℓ - 1)) = ∏ q ∈ B_ne1, psiPrimePow ℓ 1 q := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hne1 : q % ℓ ≠ 1 := (Finset.mem_filter.mp hq).2.2
      have h := hσ_eq_psi q (Finset.mem_union_right _ hq)
      rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hne1), one_mul] at h
      exact h.symm
    rw [h1, h2, mul_assoc]
  have hRHS_eq : ℓ ^ B₁.card * ∏ r ∈ M, r ^ n.factorization r =
      (∏ q ∈ B₁, q ^ (ℓ - 1)) * (ℓ ^ B₁.card * ∏ r ∈ R_other, r ^ n.factorization r) := by
    rw [hM_eq, Finset.prod_union hdisj_M]
    have hB₁_eq : ∏ r ∈ B₁, r ^ n.factorization r = ∏ q ∈ B₁, q ^ (ℓ - 1) :=
      Finset.prod_congr rfl fun r hr ↦ by
        rw [(Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2]
    rw [hB₁_eq]
    ring
  have hLHS_eq : ∏ q ∈ B₁ ∪ B_ne1, q ^ (ℓ - 1) =
      (∏ q ∈ B₁, q ^ (ℓ - 1)) * ∏ q ∈ B_ne1, q ^ (ℓ - 1) :=
    Finset.prod_union hdisj_B
  have hpow_lt_σ : ∀ q ∈ B₁ ∪ B_ne1, q ^ (ℓ - 1) < σ 1 (q ^ (ℓ - 1)) := by
    intro q hq
    have hq_pr : q.Prime := by
      rcases Finset.mem_union.mp hq with h1 | h2
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
      · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    exact sigma_prime_pow_gt_pow_mlc hq_pr (by omega)
  have hℓpow_le : ℓ ^ B₁.card ≤ ℓ ^ n.factorization ℓ :=
    Nat.pow_le_pow_right hℓ.pos hB₁_le_val
  have hprod_le : ∏ q ∈ B_ne1, q ^ (ℓ - 1) ≤
      ℓ ^ n.factorization ℓ * ∏ r ∈ R_other, r ^ n.factorization r := by
    have hchain : (∏ q ∈ B₁, q ^ (ℓ - 1)) * ∏ q ∈ B_ne1, q ^ (ℓ - 1) ≤
        (∏ q ∈ B₁, q ^ (ℓ - 1)) * (ℓ ^ B₁.card * ∏ r ∈ R_other, r ^ n.factorization r) := by
      calc
        (∏ q ∈ B₁, q ^ (ℓ - 1)) * ∏ q ∈ B_ne1, q ^ (ℓ - 1)
            = ∏ q ∈ B₁ ∪ B_ne1, q ^ (ℓ - 1) := hLHS_eq.symm
        _ ≤ ∏ q ∈ B₁ ∪ B_ne1, σ 1 (q ^ (ℓ - 1)) :=
              Finset.prod_le_prod fun q hq ↦ (hpow_lt_σ q hq).le
        _ = ℓ ^ B₁.card * ∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q := hσ_prod_eq
        _ ≤ ℓ ^ B₁.card * ∏ r ∈ M, r ^ n.factorization r :=
              Nat.mul_le_mul_left _ hmass_le
        _ = (∏ q ∈ B₁, q ^ (ℓ - 1)) * (ℓ ^ B₁.card * ∏ r ∈ R_other, r ^ n.factorization r) :=
              hRHS_eq
    exact le_trans (Nat.le_of_mul_le_mul_left hchain hB₁_pow_pos)
      (Nat.mul_le_mul_right _ hℓpow_le)
  have hprod_lt : (B₁ ∪ B_ne1).Nonempty →
      ∏ q ∈ B_ne1, q ^ (ℓ - 1) <
        ℓ ^ n.factorization ℓ * ∏ r ∈ R_other, r ^ n.factorization r := by
    intro hne
    have hchain : (∏ q ∈ B₁, q ^ (ℓ - 1)) * ∏ q ∈ B_ne1, q ^ (ℓ - 1) <
        (∏ q ∈ B₁, q ^ (ℓ - 1)) * (ℓ ^ B₁.card * ∏ r ∈ R_other, r ^ n.factorization r) := by
      calc
        (∏ q ∈ B₁, q ^ (ℓ - 1)) * ∏ q ∈ B_ne1, q ^ (ℓ - 1)
            = ∏ q ∈ B₁ ∪ B_ne1, q ^ (ℓ - 1) := hLHS_eq.symm
        _ < ∏ q ∈ B₁ ∪ B_ne1, σ 1 (q ^ (ℓ - 1)) :=
              prod_lt_prod_of_nonempty_mlc _ _ _ hne hpow_lt_σ
        _ = ℓ ^ B₁.card * ∏ q ∈ B₁ ∪ B_ne1, psiPrimePow ℓ 1 q := hσ_prod_eq
        _ ≤ ℓ ^ B₁.card * ∏ r ∈ M, r ^ n.factorization r :=
              Nat.mul_le_mul_left _ hmass_le
        _ = (∏ q ∈ B₁, q ^ (ℓ - 1)) * (ℓ ^ B₁.card * ∏ r ∈ R_other, r ^ n.factorization r) :=
              hRHS_eq
    exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left hchain)
      (Nat.mul_le_mul_right _ hℓpow_le)
  exact ⟨hcard_bound, hprod_le, hprod_lt⟩

/-! ### Block 3 — Mod-3 Specialization (`ω`, `Ω`, `3 ∤ n` Product Law) & Uniform-Exponent Wall -/

/-- **Mod-3 conservation & uniform-exponent wall (100% pure `ℕ`)**:
for every odd perfect number `n`, setting
`H_ne2 := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)`:
1. `omega n ≤ 1 + 2 * v_3(n) + H_ne2.card + ∑_{r ∈ H_ne2, r % 3 = 1} v_r(n)`;
2. `∑_{q ∣ n} v_q(n) ≤ 2 + 4 * v_3(n) + 3 * ∑_{q ∈ H_ne2} v_q(n)`;
3. `bigOmega n ≤ 2 + 4 * v_3(n) + 3 * ∑_{q ∈ H_ne2} v_q(n)`;
4. if `¬ (3 ∣ n)` and `{q ∣ n : v_q(n) = 2}` is nonempty, then
   `∏_{v_q(n) = 2} q ^ 2 < ∏_{r ∈ H_ne2, r % 3 = 1} r ^ v_r(n)`;
5. for any canonical parameterization `P : OddPerfectParams n` and odd prime `ℓ`,
   if `∀ q ∈ P.m.primeFactors, n.factorization q = ℓ - 1`, then
   `omega n ≤ 2 + (ℓ - 1) ^ 2 + ℓ * P.α`. -/
theorem opn_mod3_omega_bigOmega_log_and_uniform_exp {n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) :
    let H_ne2 := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
    omega n ≤ 1 + 2 * n.factorization 3 + H_ne2.card +
      ∑ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), n.factorization r ∧
    (∑ q ∈ n.primeFactors, n.factorization q) ≤
      2 + 4 * n.factorization 3 + 3 * ∑ q ∈ H_ne2, n.factorization q ∧
    bigOmega n ≤ 2 + 4 * n.factorization 3 + 3 * ∑ q ∈ H_ne2, n.factorization q ∧
    (¬ (3 ∣ n) → (n.primeFactors.filter (fun q ↦ n.factorization q = 2)).Nonempty →
      ∏ q ∈ n.primeFactors.filter (fun q ↦ n.factorization q = 2), q ^ 2 <
        ∏ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), r ^ n.factorization r) ∧
    (∀ (P : OddPerfectParams n) (ℓ : ℕ), ℓ.Prime → Odd ℓ →
      (∀ q ∈ P.m.primeFactors, n.factorization q = ℓ - 1) →
      omega n ≤ 2 + (ℓ - 1) ^ 2 + ℓ * P.α) := by
  intro H_ne2
  set B2 := n.primeFactors.filter (fun q ↦ n.factorization q = 2)
  have hcons3 := opn_mod_ell_card_and_prod_conservation hodd hperf Nat.prime_three (by decide)
  dsimp only at hcons3
  have hR_eq : n.primeFactors.filter (fun r ↦ r % 3 = 1 ∧ n.factorization r ≠ 2) =
      H_ne2.filter (fun r ↦ r % 3 = 1) := by
    ext r
    simp only [H_ne2, Finset.mem_filter]
    tauto
  have hB2_card : B2.card ≤ 1 + 2 * n.factorization 3 +
      ∑ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), n.factorization r := by
    simpa only [hR_eq] using hcons3.1
  have hsplit_card : B2.card + H_ne2.card = omega n := by
    unfold omega
    exact Finset.card_filter_add_card_filter_not (s := n.primeFactors)
      (p := fun q ↦ n.factorization q = 2)
  have homega_le : omega n ≤ 1 + 2 * n.factorization 3 + H_ne2.card +
      ∑ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), n.factorization r := by
    omega
  have hsum_split : ∑ q ∈ n.primeFactors, n.factorization q =
      2 * B2.card + ∑ q ∈ H_ne2, n.factorization q := by
    have h := (Finset.sum_filter_add_sum_filter_not n.primeFactors
      (fun q ↦ n.factorization q = 2) n.factorization).symm
    rw [h]
    congr 1
    have hcongr : ∑ q ∈ B2, n.factorization q = ∑ _q ∈ B2, 2 :=
      Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub_sum : ∑ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), n.factorization r ≤
      ∑ q ∈ H_ne2, n.factorization q :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hbig_sum : ∑ q ∈ n.primeFactors, n.factorization q ≤
      2 + 4 * n.factorization 3 + 3 * ∑ q ∈ H_ne2, n.factorization q := by
    omega
  have hbigOmega_le : bigOmega n ≤
      2 + 4 * n.factorization 3 + 3 * ∑ q ∈ H_ne2, n.factorization q := by
    rw [bigOmega_eq_sum_factorization_mlc hperf.2.ne']
    exact hbig_sum
  have hnot3 : ¬ (3 ∣ n) → B2.Nonempty →
      ∏ q ∈ B2, q ^ 2 < ∏ r ∈ H_ne2.filter (fun r ↦ r % 3 = 1), r ^ n.factorization r := by
    intro h3 hne
    have hv3 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3
    set B₁ := B2.filter (fun q ↦ q % 3 = 1)
    set B_ne1 := B2.filter (fun q ↦ q ≠ 3 ∧ q % 3 ≠ 1)
    have hB₁_empty : B₁ = ∅ := by
      have hcap := opn_mod_ell_one_card_le_val hodd hperf Nat.prime_three (by decide)
      have hsub : B₁ ⊆ n.primeFactors.filter (fun q ↦ q % 3 = 1 ∧ 3 ∣ n.factorization q + 1) := by
        intro q hq
        obtain ⟨hqB, hqmod⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqm, hqv⟩ := Finset.mem_filter.mp hqB
        exact Finset.mem_filter.mpr ⟨hqm, hqmod, by omega⟩
      have hc0 : B₁.card = 0 := by
        have := le_trans (Finset.card_le_card hsub) hcap
        omega
      exact Finset.card_eq_zero.mp hc0
    have hB_eq : B_ne1 = B2 := by
      ext q
      simp only [B_ne1, Finset.mem_filter, and_iff_left_iff_imp]
      intro hqB
      have hqm : q ∈ n.primeFactors := (Finset.mem_filter.mp hqB).1
      have hq_ne3 : q ≠ 3 := fun hq3 ↦ h3 (hq3 ▸ Nat.dvd_of_mem_primeFactors hqm)
      have hq_ne1 : q % 3 ≠ 1 := by
        intro hq1
        have hmem : q ∈ B₁ := Finset.mem_filter.mpr ⟨hqB, hq1⟩
        rw [hB₁_empty] at hmem
        exact Finset.notMem_empty q hmem
      exact ⟨hq_ne3, hq_ne1⟩
    have hstrict := hcons3.2.2 (by rw [hB₁_empty, Finset.empty_union, hB_eq]; exact hne)
    simpa only [hB_eq, hR_eq, hv3, pow_zero, one_mul] using hstrict
  have hunif : ∀ (P : OddPerfectParams n) (ℓ : ℕ), ℓ.Prime → Odd ℓ →
      (∀ q ∈ P.m.primeFactors, n.factorization q = ℓ - 1) →
      omega n ≤ 2 + (ℓ - 1) ^ 2 + ℓ * P.α := by
    intro P ℓ hℓ hℓ_odd hall
    have hℓ3 : 3 ≤ ℓ := by
      have := hℓ.two_le
      have := Nat.odd_iff.mp hℓ_odd
      omega
    obtain ⟨hpf, hp_not_mem, homega_eq, _⟩ := omega_and_radical_eq_of_params n P
    have hcons := (opn_mod_ell_card_and_prod_conservation hodd hperf hℓ hℓ_odd).1
    set Bℓ := n.primeFactors.filter (fun q ↦ n.factorization q = ℓ - 1)
    set Rℓ := n.primeFactors.filter (fun r ↦ r % ℓ = 1 ∧ n.factorization r ≠ ℓ - 1)
    have hm_sub_B : P.m.primeFactors ⊆ Bℓ := by
      intro q hq
      exact Finset.mem_filter.mpr ⟨by rw [hpf]; exact Finset.mem_insert_of_mem hq, hall q hq⟩
    have hR_sub : Rℓ ⊆ {P.p} := by
      intro r hr
      obtain ⟨hrn, _, hrne⟩ := Finset.mem_filter.mp hr
      rw [hpf, Finset.mem_insert] at hrn
      rcases hrn with rfl | hrm
      · exact Finset.mem_singleton_self _
      · exact absurd (hall r hrm) hrne
    have hfact_p : n.factorization P.p = P.α := by
      have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
      have h1 : n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p :=
        congrArg (fun x ↦ x.factorization P.p) P.hn_eq
      have hpm0 : P.m.factorization P.p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦
          P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
      rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, P.hp_prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_pow, smul_apply, smul_eq_mul, hpm0, mul_zero, add_zero]
    have hsum_R_le : ∑ r ∈ Rℓ, n.factorization r ≤ P.α := by
      calc
        ∑ r ∈ Rℓ, n.factorization r ≤ ∑ r ∈ ({P.p} : Finset ℕ), n.factorization r :=
          Finset.sum_le_sum_of_subset hR_sub
        _ = P.α := by rw [Finset.sum_singleton, hfact_p]
    have hvℓ_le : n.factorization ℓ ≤ (ℓ - 1) + P.α := by
      by_cases hℓ_eq_p : ℓ = P.p
      · rw [hℓ_eq_p, hfact_p]; omega
      · by_cases hℓm : ℓ ∈ P.m.primeFactors
        · rw [hall ℓ hℓm]; omega
        · have hℓn : ℓ ∉ n.primeFactors := by
            rw [hpf, Finset.mem_insert]
            rintro (h | h)
            · exact hℓ_eq_p h
            · exact hℓm h
          have h0 : n.factorization ℓ = 0 := by
            by_contra hne
            exact hℓn (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
          omega
    have hm_le_B : omega P.m ≤ Bℓ.card := Finset.card_le_card hm_sub_B
    have hmul_le : (ℓ - 1) * n.factorization ℓ ≤ (ℓ - 1) * ((ℓ - 1) + P.α) :=
      Nat.mul_le_mul_left (ℓ - 1) hvℓ_le
    have hexpand : 2 + (ℓ - 1) * ((ℓ - 1) + P.α) + P.α = 2 + (ℓ - 1) ^ 2 + ℓ * P.α := by
      have h1 : (ℓ - 1) + 1 = ℓ := Nat.sub_add_cancel hℓ.one_le
      calc
        2 + (ℓ - 1) * ((ℓ - 1) + P.α) + P.α
            = 2 + (ℓ - 1) ^ 2 + ((ℓ - 1) + 1) * P.α := by ring
        _ = 2 + (ℓ - 1) ^ 2 + ℓ * P.α := by rw [h1]
    omega
  exact ⟨homega_le, hbig_sum, hbigOmega_le, hnot3, hunif⟩

/-! ### Block 4 — Breaking the `2/3` Smoothness Barrier under `EffectiveABC` Alone -/

/-- **`abc` × Mod-3 conservation wall**: under `EffectiveABCConjectureStmt K`, for every `δ > 0`,
there exists `C > 0` such that every odd perfect number `n` (including Model M3 `p₁ ∈ {3, 5, 7}`)
with `H_ne2 := {q ∣ n : v_q(n) ≠ 2}` and `Y := P₁(n)` satisfies:
- `ω(n) ≤ C * (1 + |H_ne2|) * Y ^ (1/2 + δ)`;
- `Ω(n) ≤ C * (1 + |H_ne2|) * Y ^ (1/2 + δ)`;
- `log n ≤ C * (1 + |H_ne2|) * Y ^ (1/2 + δ) * log Y`. -/
theorem opn_omega_bigOmega_log_le_of_abc_and_Hne2
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, Odd n → Nat.Perfect n →
      let H_ne2 := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
      let Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
      (omega n : ℝ) ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) ∧
      ((∑ q ∈ n.primeFactors, n.factorization q : ℕ) : ℝ) ≤
        C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) ∧
      (bigOmega n : ℝ) ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) ∧
      Real.log (n : ℝ) ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
  obtain ⟨C₁, hC₁_pos, hwall⟩ := opn_exponent_and_largest_prime_two_thirds_of_abc hABC hδ
  let C : ℝ := 2 + 4 * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hodd hperf ↦ ?_⟩
  dsimp only
  set H_ne2 := n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)
  set Y_nat : ℕ := nthLargestPrimeFactor n 1
  set Y : ℝ := (Y_nat : ℝ)
  obtain ⟨_, hY3⟩ := opn_n_and_Y_ge_three_mlc hodd hperf
  have hYR3 : (3 : ℝ) ≤ Y := show (3 : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hYpow_ge1 : (1 : ℝ) ≤ Y ^ ((1 : ℝ) / 2 + δ) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hexp_all := (hwall n hodd hperf).1
  have hv_le : ∀ q ∈ n.primeFactors,
      (n.factorization q : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ) := fun q hq ↦
    le_trans (by exact_mod_cast Nat.le_succ (n.factorization q)) (hexp_all q hq).1
  have hv3_le : (n.factorization 3 : ℝ) ≤ C₁ * Y ^ ((1 : ℝ) / 2 + δ) := by
    by_cases h3m : 3 ∈ n.primeFactors
    · exact hv_le 3 h3m
    · have h0 : n.factorization 3 = 0 := by
        by_contra hne
        exact h3m (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      rw [h0, Nat.cast_zero]
      positivity
  have hsum_H_le : ((∑ q ∈ H_ne2, n.factorization q : ℕ) : ℝ) ≤
      (H_ne2.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ)) := by
    rw [Nat.cast_sum]
    calc
      ∑ q ∈ H_ne2, (n.factorization q : ℝ)
          ≤ ∑ _q ∈ H_ne2, (C₁ * Y ^ ((1 : ℝ) / 2 + δ)) :=
            Finset.sum_le_sum fun q hq ↦ hv_le q (Finset.mem_filter.mp hq).1
      _ = (H_ne2.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hmod3 := opn_mod3_omega_bigOmega_log_and_uniform_exp hodd hperf
  have hbig_nat : ∑ q ∈ n.primeFactors, n.factorization q ≤
      2 + 4 * n.factorization 3 + 3 * ∑ q ∈ H_ne2, n.factorization q := hmod3.2.1
  have hbig_real : ((∑ q ∈ n.primeFactors, n.factorization q : ℕ) : ℝ) ≤
      C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) := by
    have hcast : ((∑ q ∈ n.primeFactors, n.factorization q : ℕ) : ℝ) ≤
        2 + 4 * (n.factorization 3 : ℝ) + 3 * ((∑ q ∈ H_ne2, n.factorization q : ℕ) : ℝ) := by
      exact_mod_cast hbig_nat
    have hH_nn : (0 : ℝ) ≤ (H_ne2.card : ℝ) := Nat.cast_nonneg _
    have hpow_nn : 0 ≤ Y ^ ((1 : ℝ) / 2 + δ) := by positivity
    have h2_le : (2 : ℝ) ≤ 2 * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) := by
      have h1 : (1 : ℝ) ≤ (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) :=
        one_le_mul_of_one_le_of_one_le (by linarith) hYpow_ge1
      linarith
    have hmain : 4 * (n.factorization 3 : ℝ) + 3 * ((∑ q ∈ H_ne2, n.factorization q : ℕ) : ℝ) ≤
        4 * C₁ * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) := by
      have h3H : 3 * ((∑ q ∈ H_ne2, n.factorization q : ℕ) : ℝ) ≤
          4 * C₁ * (H_ne2.card : ℝ) * Y ^ ((1 : ℝ) / 2 + δ) := by
        have h1 : 3 * ((∑ q ∈ H_ne2, n.factorization q : ℕ) : ℝ) ≤
            3 * ((H_ne2.card : ℝ) * (C₁ * Y ^ ((1 : ℝ) / 2 + δ))) :=
          mul_le_mul_of_nonneg_left hsum_H_le (by norm_num)
        have h2 : 0 ≤ (H_ne2.card : ℝ) * C₁ * Y ^ ((1 : ℝ) / 2 + δ) := by positivity
        linarith
      linarith
    dsimp only [C]
    linarith
  have homega_le_big : omega n ≤ ∑ q ∈ n.primeFactors, n.factorization q := by
    unfold omega
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact (hq_pr.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hq)
  have homega_real : (omega n : ℝ) ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) :=
    le_trans (by exact_mod_cast homega_le_big) hbig_real
  have hbigOmega_real : (bigOmega n : ℝ) ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) := by
    rw [bigOmega_eq_sum_factorization_mlc hperf.2.ne']
    exact hbig_real
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hlog_real : Real.log (n : ℝ) ≤
      C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := by
    rw [opn_log_eq_sum_factorization hperf]
    calc
      ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log (q : ℝ)
          ≤ ∑ q ∈ n.primeFactors, (n.factorization q : ℝ) * Real.log Y := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
            have hq_le_Y : (q : ℝ) ≤ Y :=
              show (q : ℝ) ≤ (Y_nat : ℝ) by exact_mod_cast le_nthLargestPrimeFactor_one_of_mem hq
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (Nat.cast_pos.mpr hq_pr.pos) hq_le_Y) (Nat.cast_nonneg _)
      _ = ((∑ q ∈ n.primeFactors, n.factorization q : ℕ) : ℝ) * Real.log Y := by
            rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ C * (1 + (H_ne2.card : ℝ)) * Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y :=
            mul_le_mul_of_nonneg_right hbig_real hlogY_nn
  exact ⟨homega_real, hbig_real, hbigOmega_real, hlog_real⟩

/-- **Breaking the `2/3` smoothness barrier up to `θ < 1 / (1/2 + β)` under `EffectiveABC` alone**
(including Model M3 `p₁ ∈ {3, 5, 7}`):
for every `β ∈ [0, 1)`, `C₀ > 0`, `C₁ > 0`, and `θ < 1 / (1/2 + β)`, only finitely many odd
perfect numbers satisfy `|{q ∣ n : v_q(n) ≠ 2}| ≤ C₁ * P₁(n) ^ β` and
`P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_m_smooth_opn_gt_two_thirds_of_abc_and_sublinear_Hne2
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {β C₀ C₁ θ : ℝ} (hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hC₀ : 0 < C₀) (hC₁ : 0 < C₁) (hθ : θ < 1 / ((1 : ℝ) / 2 + β)) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      ((n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card : ℝ) ≤
        C₁ * (nthLargestPrimeFactor n 1 : ℝ) ^ β ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  let S : ℝ := (1 : ℝ) / 2 + β
  have hS_pos : 0 < S := by dsimp only [S]; linarith
  let θ' : ℝ := max (1 / (2 * S)) θ
  have hθ'_pos : 0 < θ' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hθ'_lt : θ' < 1 / S := max_lt (by
    have h1 : S < 2 * S := by linarith
    exact one_div_lt_one_div_of_lt hS_pos h1) hθ
  have hθ_le : θ ≤ θ' := le_max_right _ _
  have hSθ'_lt1 : S * θ' < 1 := by
    have h := mul_lt_mul_of_pos_left hθ'_lt hS_pos
    rwa [mul_one_div_cancel hS_pos.ne'] at h
  let δ : ℝ := (1 - S * θ') / (4 * θ')
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  let α : ℝ := (S + 2 * δ) * θ'
  have hα_eq : α = (1 + S * θ') / 2 := by
    dsimp only [α, δ]
    field_simp [hθ'_pos.ne']
    ring
  have hα_lt1 : α < 1 := by rw [hα_eq]; linarith
  have h1subα_pos : 0 < 1 - α := by linarith
  obtain ⟨C, hC_pos, hwall⟩ := opn_omega_bigOmega_log_le_of_abc_and_Hne2 hABC hδ
  let M₁ : ℝ := C * (1 + C₁) * (1 / δ)
  have hM₁_pos : 0 < M₁ := by positivity
  let M : ℝ := M₁ * C₀ ^ (S + 2 * δ)
  have hM_pos : 0 < M := mul_pos hM₁_pos (Real.rpow_pos_of_pos hC₀ _)
  let B : ℝ := Real.exp (M ^ (1 / (1 - α)))
  refine (Set.finite_lt_nat (Nat.ceil B + 1)).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hH_le, hP1_le⟩
  obtain ⟨hn3, hY3⟩ := opn_n_and_Y_ge_three_mlc hodd hperf
  set Y : ℝ := (nthLargestPrimeFactor n 1 : ℝ)
  have hYR3 : (3 : ℝ) ≤ Y := by dsimp only [Y]; exact_mod_cast hY3
  have hY_pos : 0 < Y := by linarith
  have hnR3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_gt1 : 1 < Real.log (n : ℝ) :=
    lt_of_lt_of_le one_lt_log_three_mlc (Real.log_le_log (by norm_num) hnR3)
  have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans zero_lt_one hlogn_gt1
  have hY_le : Y ≤ C₀ * (Real.log (n : ℝ)) ^ θ' :=
    hP1_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlogn_gt1.le hθ_le) hC₀.le)
  have hYβ_ge1 : (1 : ℝ) ≤ Y ^ β := Real.one_le_rpow (by linarith) hβ0
  have h1H_le : 1 + ((n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card : ℝ) ≤
      (1 + C₁) * Y ^ β := by
    have : (1 : ℝ) + C₁ * Y ^ β ≤ (1 + C₁) * Y ^ β := by linarith
    linarith
  have hlogY_le : Real.log Y ≤ (1 / δ) * Y ^ δ := log_le_inv_mul_rpow_mlc hY_pos hδ
  have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hlogn_le_Y : Real.log (n : ℝ) ≤ M₁ * Y ^ (S + 2 * δ) := by
    have hw := (hwall n hodd hperf).2.2.2
    have hexp_add : Y ^ β * Y ^ ((1 : ℝ) / 2 + δ) * Y ^ δ = Y ^ (S + 2 * δ) := by
      rw [← Real.rpow_add hY_pos, ← Real.rpow_add hY_pos]
      congr 1
      dsimp only [S]
      ring
    calc
      Real.log (n : ℝ)
          ≤ C * (1 + ((n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card : ℝ)) *
              Y ^ ((1 : ℝ) / 2 + δ) * Real.log Y := hw
      _ ≤ C * ((1 + C₁) * Y ^ β) * Y ^ ((1 : ℝ) / 2 + δ) * ((1 / δ) * Y ^ δ) := by
            have h1 : C * (1 + ((n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card : ℝ)) *
                Y ^ ((1 : ℝ) / 2 + δ) ≤
                C * ((1 + C₁) * Y ^ β) * Y ^ ((1 : ℝ) / 2 + δ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h1H_le hC_pos.le) (by positivity)
            exact mul_le_mul h1 hlogY_le hlogY_nn (by positivity)
      _ = M₁ * (Y ^ β * Y ^ ((1 : ℝ) / 2 + δ) * Y ^ δ) := by dsimp only [M₁]; ring
      _ = M₁ * Y ^ (S + 2 * δ) := by rw [hexp_add]
  have hlogn_self : Real.log (n : ℝ) ≤ M * (Real.log (n : ℝ)) ^ α := by
    calc
      Real.log (n : ℝ) ≤ M₁ * Y ^ (S + 2 * δ) := hlogn_le_Y
      _ ≤ M₁ * (C₀ * (Real.log (n : ℝ)) ^ θ') ^ (S + 2 * δ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hY_pos.le hY_le (by positivity)) hM₁_pos.le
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

/-- **Corollary at `β = 0` (`k`-restrained OPNs, all the way up to `θ < 2`!)**:
under `EffectiveABCConjectureStmt K`, for every `k : ℕ`, `C₀ > 0`, and `θ < 2`, only finitely
many `k`-restrained odd perfect numbers (`|{q ∣ n : v_q(n) ≠ 2}| ≤ k`) satisfy
`P₁(n) ≤ C₀ * (log n) ^ θ`. -/
theorem finite_m_smooth_k_restrained_opn_lt_two_of_abc
    {K : ℝ → ℝ} (hABC : EffectiveABCConjectureStmt K)
    {k : ℕ} {C₀ θ : ℝ} (hC₀ : 0 < C₀) (hθ : θ < 2) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      (n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card ≤ k ∧
      (nthLargestPrimeFactor n 1 : ℝ) ≤ C₀ * (Real.log (n : ℝ)) ^ θ}.Finite := by
  have hfin := finite_m_smooth_opn_gt_two_thirds_of_abc_and_sublinear_Hne2 hABC
    (β := 0) (C₀ := C₀) (C₁ := (k : ℝ) + 1) (θ := θ)
    le_rfl (by norm_num) hC₀ (by positivity) (by norm_num; exact hθ)
  refine hfin.subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hk, hP1⟩
  refine ⟨hodd, hperf, ?_, hP1⟩
  rw [Real.rpow_zero, mul_one]
  have hkR : ((n.primeFactors.filter (fun q ↦ n.factorization q ≠ 2)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk
  linarith

/-! ### Block 5 — Pure-`ℕ` Anti-Spoof Certification on Descartes' Spoof -/

/-- **Anti-spoof verification (100% pure `ℕ`)**:
Descartes' spoof `descartesSpoofNat = 198585576189 = 3² · 7² · 11² · 13² · 19² · 61` violates
`opn_mod_ell_one_card_le_val` at `ℓ = 3`:
`{q ∣ N : q % 3 = 1 ∧ 3 ∣ v_q(N) + 1} = {7, 13, 19}` has cardinality `3 > 2 = v_3(N)`. -/
theorem descartesSpoof_mod3_conservation_anti_spoof :
    descartesSpoofNat = 198585576189 ∧
    descartesSpoofNat.primeFactors.filter
      (fun q ↦ q % 3 = 1 ∧ 3 ∣ descartesSpoofNat.factorization q + 1) = {7, 13, 19} ∧
    ({7, 13, 19} : Finset ℕ).card = 3 ∧
    descartesSpoofNat.factorization 3 = 2 ∧
    descartesSpoofNat.factorization 3 <
      (descartesSpoofNat.primeFactors.filter
        (fun q ↦ q % 3 = 1 ∧ 3 ∣ descartesSpoofNat.factorization q + 1)).card := by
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
  have hv11 : descartesSpoofNat.factorization 11 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv13 : descartesSpoofNat.factorization 13 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv19 : descartesSpoofNat.factorization 19 = 2 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hv61 : descartesSpoofNat.factorization 61 = 1 := by
    rw [hfact]; simp only [add_apply, Finsupp.single_apply]; decide
  have hfilt : descartesSpoofNat.primeFactors.filter
      (fun q ↦ q % 3 = 1 ∧ 3 ∣ descartesSpoofNat.factorization q + 1) = {7, 13, 19} := by
    rw [descartesSpoofNat_primeFactors]
    ext q
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hmod, hdvd⟩
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at hmod
      · exact Or.inl rfl
      · norm_num at hmod
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [hv61] at hdvd; norm_num at hdvd
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), by decide, by rw [hv7]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, by rw [hv13]⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by decide, by rw [hv19]⟩
  have hcard : ({7, 13, 19} : Finset ℕ).card = 3 := by decide
  refine ⟨descartesSpoofNat_eq, hfilt, hcard, hv3, ?_⟩
  rw [hfilt, hcard, hv3]
  decide

end Strategy.Proofs
