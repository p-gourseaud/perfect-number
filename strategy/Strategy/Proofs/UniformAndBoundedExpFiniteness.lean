module

public import Assumptions.Proofs.Euler
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.PrimePowerCyclotomicConservation
public import Strategy.Proofs.RadicalAndSpoof
public import Strategy.Proofs.SelfContainedSigmaGraphObstructions
import Assumptions.Proofs.Nielsen
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Pure-Mathlib Finiteness for Uniform- and Bounded-Exponent OPNs

100% pure Mathlib `v4.37.0` formalization (zero `sorry`, zero `axiom`, zero `native_decide`,
zero new global `instance`, zero `TauCeti`, zero `abc`) establishing:

1. **Block 1 (`dickson_odd_perfect_omega_le_finite`)**: pure-Mathlib Dickson finiteness for
   `ω(n) ≤ K` directly from Nielsen's explicit bound `n < 2 ^ (4 ^ ω(n))`.
2. **Block 2 (`no_odd_perfect_all_prime_pow_euler_eq_ell`,
   `no_odd_perfect_uniform_prime_pow_euler_eq_ell`,
   `euler_prime_mod_four_mul_ell_of_all_prime_pow`)**: unconditional "From The Book"
   Fermat/mod-`ℓ` proof (`σ(ℓ^α) ≡ 1 (mod ℓ)` vs `2 * (P.s * P.v ^ 2) ≡ 2 (mod ℓ)`) that
   `P.p ≠ ℓ` (and hence `P.p % (4 * ℓ) = 1`) whenever every `q ∈ P.m.primeFactors` satisfies
   `∃ r ≥ 1, 2 * P.m.factorization q + 1 = ℓ ^ r`, for EVERY prime `ℓ` (including `ℓ ≡ 1 (mod 4)`).
3. **Block 3 (`orderOf_zmod_eq_of_prime_dvd_psiPrimePow`,
   `odd_perfect_omega_le_of_bounded_exp_two_prime_pows`,
   `odd_perfect_omega_le_of_bounded_exp_mul_two_primes`)**: composite-order and two-prime
   bounded-exponent `ω(n)` upper bounds completely independent of the Euler exponent `P.α`.
4. **Block 4 (`finite_euler_primes_of_bounded_exp_and_ell_pow`)**: exponential `D_pure^*` tail
   collapse proving finiteness of the set of occurring Euler primes `P.p` for EVERY `(E, ℓ, k, k₀)`
   with `P.α` completely unbounded.
5. **Block 5 (`uniform_opn_finiteness_all_composite_and_prime_pow_ge2`,
   `finite_odd_perfect_prime_power_tower_pure_mathlib`,
   `finite_odd_perfect_same_radical_composite_pure_mathlib`,
   `uniform_opn_all_e_master_pure_mathlib`, `descartesSpoof_uniform_bounded_exp_filter`)**:
   landmark finiteness for ALL composite `2e + 1` (including ALL prime powers `ℓ ^ r`, `r ≥ 2`),
   prime-power towers, same-radical composite exponent sets, full master synthesis for all `e ≥ 1`,
   and Descartes anti-spoof filter.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Pure-Mathlib Dickson Finiteness (`ω(n) ≤ K`) -/

/-- **Pure-Mathlib Dickson finiteness for bounded `ω(n)`**: for every `K : ℕ`, the set of odd
perfect numbers with `omega n ≤ K` is finite (bounded explicitly by `2 ^ (4 ^ K)` via Nielsen's
unconditional theorem `Assumptions.Proofs.nielsen_upper_bound`). -/
theorem dickson_odd_perfect_omega_le_finite (K : ℕ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ omega n ≤ K}.Finite := by
  refine (Set.finite_Iio_nat (2 ^ (4 ^ K))).subset fun n hn ↦ ?_
  rcases hn with ⟨hodd, hperf, hle⟩
  calc
    n < 2 ^ (4 ^ omega n) := nielsen_upper_bound n hodd hperf
    _ ≤ 2 ^ (4 ^ K) := Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hle)

/-! ### Block 2 — Unconditional Cyclotomic Cascade: `P.p ≠ ℓ` for All Prime-Power Exponents -/

private theorem m_pos_ub {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem n_pos_ub {n : ℕ} (P : OddPerfectParams n) : 0 < n := by
  rw [P.hn_eq]
  exact Nat.mul_pos (pow_pos P.hp_prime.pos P.α) (pow_pos (m_pos_ub P) 2)

private theorem sigma_mul_eq_two_mul_ub {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) * σ 1 (P.m ^ 2) = 2 * n := by
  rw [P.hsigma_p, P.hsigma_m]
  conv_rhs => rw [P.hn_eq]
  ring

private theorem sigma_prime_pow_pos_ub {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos e)⟩

private theorem prime_dvd_finset_prod_exists_ub {ι : Type*} (s : Finset ι) (f : ι → ℕ)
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

private theorem odd_of_dvd_odd_ub {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem mod_pow_of_mod_pow_ge_ub {r ℓ k j : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hmod : r % (ℓ ^ j) = 1) : r % (ℓ ^ k) = 1 := by
  have hℓj_gt1 : 1 < ℓ ^ j := one_lt_pow₀ hℓ.one_lt (by omega)
  have hℓk_gt1 : 1 < ℓ ^ k := one_lt_pow₀ hℓ.one_lt (by omega)
  rcases pow_dvd_pow ℓ hkj with ⟨c, hc⟩
  have hr_eq : r = ℓ ^ j * (r / ℓ ^ j) + 1 := by
    have := Nat.div_add_mod r (ℓ ^ j)
    omega
  rw [hr_eq, hc, mul_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt hℓk_gt1]

/-- **Structural exponent identity when `P.p = ℓ` under uniform `ℓ ^ r` exponents**:
if `P.p = ℓ` and every `q ∈ P.m.primeFactors` satisfies `2 * P.m.factorization q + 1 = ℓ ^ r`,
then `P.α = r * (P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)).card`. -/
theorem p_eq_ell_alpha_eq_r_mul_card {n ℓ r : ℕ} (P : OddPerfectParams n)
    (hpeq : P.p = ℓ) (hr : 1 ≤ r)
    (hunif : ∀ q ∈ P.m.primeFactors, 2 * P.m.factorization q + 1 = ℓ ^ r) :
    P.α = r * (P.m.primeFactors.filter (fun q ↦ q % ℓ = 1)).card := by
  have hℓ : ℓ.Prime := hpeq ▸ P.hp_prime
  have hℓ4 : ℓ % 4 = 1 := hpeq ▸ P.hp4
  have hℓ_odd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hm_pos := m_pos_ub P
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hn0 : n ≠ 0 := (n_pos_ub P).ne'
  have hσp_ne0 : σ 1 (P.p ^ P.α) ≠ 0 := (sigma_prime_pow_pos_ub P.hp_prime P.α).ne'
  have hσm_ne0 : σ 1 (P.m ^ 2) ≠ 0 := by
    rw [P.hsigma_m]
    exact (Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos)
      (pow_pos P.hu_pos 2)).ne'
  have h2_fact : (2 : ℕ).factorization ℓ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h ↦ by
      have := Nat.le_of_dvd (by decide) h; have := hℓ.two_le; omega)
  have hn_fact : n.factorization ℓ = P.α := by
    have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
    have hpm0 : P.m.factorization ℓ = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ ?_
      have hcop := hpeq ▸ P.hcop
      exact hℓ.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul hpα0 hm20, add_apply, hpeq, hℓ.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_pow, smul_apply, smul_eq_mul, hpm0, mul_zero,
      add_zero]
  have hσp_fact : (σ 1 (P.p ^ P.α)).factorization ℓ = 0 := by
    refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ ?_
    have hcop := coprime_prime_sigma_one_prime_pow hℓ P.α
    rw [hpeq] at hdvd
    exact hℓ.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
  have hα_eq_σm : P.α = (σ 1 (P.m ^ 2)).factorization ℓ := by
    have h1 : (2 * n).factorization ℓ = P.α := by
      rw [Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn0, add_apply, h2_fact, zero_add,
        hn_fact]
    rw [← h1, ← sigma_mul_eq_two_mul_ub P, Nat.factorization_mul hσp_ne0 hσm_ne0, add_apply,
      hσp_fact, zero_add]
  have hσm_prod : σ 1 (P.m ^ 2) = ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  rw [hα_eq_σm, hσm_prod, Nat.factorization_prod_apply (fun q hq ↦
    (sigma_prime_pow_pos_ub (Nat.prime_of_mem_primeFactors hq) _).ne')]
  have hterm : ∀ q ∈ P.m.primeFactors,
      (σ 1 (q ^ (2 * P.m.factorization q))).factorization ℓ = if q % ℓ = 1 then r else 0 := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    rw [sigma_one_prime_pow hq_pr, hunif q hq, ← prod_phiPrimePow_Icc_one,
      Nat.factorization_prod_apply (fun j _ ↦ (phiPrimePow_pos hℓ.pos).ne')]
    have hcongr : ∑ j ∈ Finset.Icc 1 r, (phiPrimePow ℓ j q).factorization ℓ =
        ∑ _j ∈ Finset.Icc 1 r, (if q % ℓ = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun j _ ↦ factorization_phiPrimePow_ell hℓ hℓ_odd
    rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]

/-- **[THE JEWEL — "From The Book" Proof that `P.p ≠ ℓ` for All Prime-Power Exponents]**:
For EVERY odd perfect number `n`, parameterization `P : OddPerfectParams n`, and prime `ℓ`,
if every `q ∈ P.m.primeFactors` satisfies `∃ r ≥ 1, 2 * P.m.factorization q + 1 = ℓ ^ r`
(allowing arbitrary, unbounded, non-uniform powers `ℓ ^ r_q`), then unconditionally **`P.p ≠ ℓ`**.

*Book proof*: if `P.p = ℓ`, then `T := P.s * P.v ^ 2` satisfies `2 * T = σ 1 (ℓ ^ P.α)` and
`T * σ 1 (P.m ^ 2) = n`. Every prime `u ∣ T` with `u % ℓ ≠ 1` does not divide `σ 1 (P.m ^ 2)`,
hence `v_u(T) = 2 * v_u(P.m) = ℓ ^ r_u - 1`, which is divisible by `ℓ - 1`. By Fermat's Little
Theorem every prime power dividing `T` is `≡ 1 (mod ℓ)`, so `T ≡ 1 (mod ℓ)` and
`1 ≡ σ 1 (ℓ ^ P.α) = 2 * T ≡ 2 (mod ℓ)`, forcing `1 ≡ 0 (mod ℓ)`, contradiction. -/
theorem no_odd_perfect_all_prime_pow_euler_eq_ell {n ℓ : ℕ}
    (_hodd : Odd n) (_hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime)
    (hpow : ∀ q ∈ P.m.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ 2 * P.m.factorization q + 1 = ℓ ^ r) :
    P.p ≠ ℓ := by
  intro hpeq
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓ4 : ℓ % 4 = 1 := hpeq ▸ P.hp4
  have hℓ_odd : Odd ℓ := Nat.odd_iff.mpr (by omega)
  have hm_pos := m_pos_ub P
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  set T : ℕ := P.s * P.v ^ 2
  have hT_pos : 0 < T := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hσm_pos : 0 < σ 1 (P.m ^ 2) := by
    rw [P.hsigma_m]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos P.hp_prime.pos P.α) P.hs_pos) (pow_pos P.hu_pos 2)
  have hσp_eq : σ 1 (ℓ ^ P.α) = 2 * T := by
    rw [← hpeq, P.hsigma_p]; dsimp only [T]; ring
  have hT_mul : T * σ 1 (P.m ^ 2) = n := by
    rw [P.hsigma_m]
    conv_rhs => rw [P.hn_eq]
    dsimp only [T, OddPerfectParams.m]
    ring
  have hT_dvd_m2 : T ∣ P.m ^ 2 :=
    ⟨P.s * P.u ^ 2, by dsimp only [T, OddPerfectParams.m]; ring⟩
  have hprime_dvd_σm : ∀ u : ℕ, u.Prime → u ∣ σ 1 (P.m ^ 2) → u = ℓ ∨ u % ℓ = 1 := by
    intro u hu hu_dvd
    have hσm_prod : σ 1 (P.m ^ 2) =
        ∏ q ∈ P.m.primeFactors, σ 1 (q ^ (2 * P.m.factorization q)) := by
      rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
      refine Finset.prod_congr rfl fun q _ ↦ ?_
      rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    rw [hσm_prod] at hu_dvd
    obtain ⟨q, hq_mem, hu_dvd_q⟩ := prime_dvd_finset_prod_exists_ub _ _ hu hu_dvd
    obtain ⟨r_q, _, hr_eq⟩ := hpow q hq_mem
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    rw [sigma_one_prime_pow hq_pr, hr_eq, ← prod_phiPrimePow_Icc_one] at hu_dvd_q
    obtain ⟨j, hj_mem, hu_dvd_j⟩ := prime_dvd_finset_prod_exists_ub _ _ hu hu_dvd_q
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    rw [phiPrimePow_eq_mul_psiPrimePow hℓ] at hu_dvd_j
    rcases hu.dvd_mul.mp hu_dvd_j with hu_left | hu_psi
    · split_ifs at hu_left
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hu hℓ).mp hu_left)
      · exact absurd hu_left hu.not_dvd_one
    · right
      have hmod_j := (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd hj1 hu hu_psi).2
      simpa [pow_one] using mod_pow_of_mod_pow_ge_ub hℓ le_rfl hj1 hmod_j
  have hT_zmod : (T : ZMod ℓ) = 1 := by
    have hprod : T = ∏ u ∈ T.primeFactors, u ^ T.factorization u := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hT_pos.ne']
      rw [Finsupp.prod, Nat.support_factorization]
    rw [hprod, Nat.cast_prod]
    refine Finset.prod_eq_one fun u hu ↦ ?_
    rw [Nat.cast_pow]
    have hu_pr : u.Prime := Nat.prime_of_mem_primeFactors hu
    have hu_dvd_T : u ∣ T := Nat.dvd_of_mem_primeFactors hu
    have hu_dvd_m : u ∣ P.m := hu_pr.dvd_of_dvd_pow (dvd_trans hu_dvd_T hT_dvd_m2)
    have hu_mem_m : u ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hu_pr, hu_dvd_m, hm_pos.ne'⟩
    have hu_ne_ℓ : u ≠ ℓ := by
      intro hEq
      have hcop := hpeq ▸ P.hcop
      exact hℓ.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (hEq ▸ hu_dvd_m))
    by_cases humod : u % ℓ = 1
    · have hu1 : (u : ZMod ℓ) = 1 := by
        rw [← Nat.cast_one (R := ZMod ℓ), ZMod.natCast_eq_natCast_iff]
        change u % ℓ = 1 % ℓ
        rw [humod, Nat.mod_eq_of_lt hℓ.one_lt]
      rw [hu1, one_pow]
    · have hu_ndvd_σm : ¬ (u ∣ σ 1 (P.m ^ 2)) := fun h ↦
        (hprime_dvd_σm u hu_pr h).elim hu_ne_ℓ humod
      have hpu0 : P.p.factorization u = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦
          hu_ne_ℓ (((Nat.prime_dvd_prime_iff_eq hu_pr P.hp_prime).mp h).trans hpeq)
      have hn_fact : n.factorization u = 2 * P.m.factorization u := by
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) hm20, add_apply,
          Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply, hpu0, smul_zero,
          zero_add, smul_eq_mul]
      have hT_fact : T.factorization u = 2 * P.m.factorization u := by
        have h := congrArg (fun x ↦ x.factorization u) hT_mul
        rw [Nat.factorization_mul hT_pos.ne' hσm_pos.ne', add_apply,
          Nat.factorization_eq_zero_of_not_dvd hu_ndvd_σm, add_zero, hn_fact] at h
        exact h
      obtain ⟨r_u, hr_u, hru_eq⟩ := hpow u hu_mem_m
      have heq_val : T.factorization u = ℓ ^ r_u - 1 := by omega
      have hℓ1_dvd : ℓ - 1 ∣ ℓ ^ r_u - 1 := by
        have h1 := one_add_pred_mul_geom_sum hℓ.one_le (r_u - 1)
        rw [Nat.sub_add_cancel hr_u] at h1
        exact ⟨∑ i ∈ Finset.range r_u, ℓ ^ i, by omega⟩
      rcases hℓ1_dvd with ⟨w, hw⟩
      have hu_ne0 : (u : ZMod ℓ) ≠ 0 := fun h0 ↦
        hu_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hℓ hu_pr).mp ((ZMod.natCast_eq_zero_iff u ℓ).mp h0)).symm
      rw [heq_val, hw, pow_mul, ZMod.pow_card_sub_one_eq_one hu_ne0, one_pow]
  have hσ_eq_two : ((σ 1 (ℓ ^ P.α) : ℕ) : ZMod ℓ) = 2 := by
    rw [hσp_eq, Nat.cast_mul, Nat.cast_ofNat, hT_zmod, mul_one]
  have hσ_eq_one : ((σ 1 (ℓ ^ P.α) : ℕ) : ZMod ℓ) = 1 := by
    rw [sigma_one_prime_pow hℓ, Finset.sum_range_succ', pow_zero, Nat.cast_add, Nat.cast_one]
    have hsum0 : ((∑ x ∈ Finset.range P.α, ℓ ^ (x + 1) : ℕ) : ZMod ℓ) = 0 :=
      (ZMod.natCast_eq_zero_iff _ ℓ).mpr
        (Finset.dvd_sum fun x _ ↦ dvd_pow_self ℓ (Nat.succ_ne_zero x))
    rw [hsum0, zero_add]
  have h1_zero : ((1 : ℕ) : ZMod ℓ) = 0 := by
    have h21 : (2 : ZMod ℓ) = 1 := hσ_eq_two.symm.trans hσ_eq_one
    have hadd : (1 : ZMod ℓ) + 1 = 1 + 0 := by
      simpa only [one_add_one_eq_two, add_zero] using h21
    simpa only [Nat.cast_one] using add_left_cancel hadd
  exact hℓ.not_dvd_one ((ZMod.natCast_eq_zero_iff 1 ℓ).mp h1_zero)

/-- **Uniform prime-power corollary**: if every `q ∈ P.m.primeFactors` satisfies
`2 * P.m.factorization q + 1 = ℓ ^ r` (`ℓ.Prime`, `1 ≤ r`), then unconditionally `P.p ≠ ℓ`. -/
theorem no_odd_perfect_uniform_prime_pow_euler_eq_ell {n ℓ r : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hr : 1 ≤ r)
    (hunif : ∀ q ∈ P.m.primeFactors, 2 * P.m.factorization q + 1 = ℓ ^ r) :
    P.p ≠ ℓ :=
  no_odd_perfect_all_prime_pow_euler_eq_ell hodd hperf P hℓ
    (fun q hq ↦ ⟨r, hr, hunif q hq⟩)

/-- **Universal shifted Euler congruence `P.p % (4 * ℓ) = 1` for EVERY odd prime `ℓ`**:
combines `no_odd_perfect_all_prime_pow_euler_eq_ell` with
`odd_perfect_all_prime_pow_shifted_euler_mod` to force `P.p % ℓ = 1` and `P.p % (4 * ℓ) = 1`
for BOTH `ℓ ≡ 1 (mod 4)` and `ℓ ≡ 3 (mod 4)`. -/
theorem euler_prime_mod_four_mul_ell_of_all_prime_pow {n ℓ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hpow : ∀ q ∈ P.m.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ 2 * P.m.factorization q + 1 = ℓ ^ r) :
    P.p ≠ ℓ ∧ P.p % ℓ = 1 ∧ P.p % (4 * ℓ) = 1 := by
  have hp_ne_ℓ : P.p ≠ ℓ := no_odd_perfect_all_prime_pow_euler_eq_ell hodd hperf P hℓ hpow
  have hm_pos := m_pos_ub P
  have hp_not_mem : P.p ∉ P.m.primeFactors := by
    intro hmem
    exact P.hp_prime.not_dvd_one
      (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hfact_m : ∀ q ∈ P.m.primeFactors, n.factorization q = 2 * P.m.factorization q := by
    intro q hq
    have hqp : q ≠ P.p := fun h ↦ hp_not_mem (h ▸ hq)
    have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
      congrArg (fun x ↦ x.factorization q) P.hn_eq
    rw [h1, Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      add_apply, P.hp_prime.factorization_pow, Nat.factorization_pow]
    simp [hqp.symm]
  have hpow_n : ∀ q ∈ P.m.primeFactors, ∃ k_q : ℕ, 1 ≤ k_q ∧ n.factorization q + 1 = ℓ ^ k_q := by
    intro q hq
    obtain ⟨r, hr, hreq⟩ := hpow q hq
    exact ⟨r, hr, by rw [hfact_m q hq]; exact hreq⟩
  have hmod_ℓ : P.p % ℓ = 1 :=
    (odd_perfect_all_prime_pow_shifted_euler_mod P hℓ hℓ_odd hpow_n).1.resolve_left hp_ne_ℓ
  have h4_dvd : 4 ∣ P.p - 1 := by have := P.hp4; omega
  have hℓ_dvd : ℓ ∣ P.p - 1 := by
    have hp1 := P.hp_prime.one_le
    have hdiv := Nat.div_add_mod P.p ℓ
    exact ⟨P.p / ℓ, by omega⟩
  have hcop4ℓ : Nat.Coprime 4 ℓ := by
    have hℓ_ne2 : ℓ ≠ 2 := by have := Nat.odd_iff.mp hℓ_odd; omega
    simpa using ((Nat.coprime_primes Nat.prime_two hℓ).mpr hℓ_ne2.symm).pow_left 2
  rcases hcop4ℓ.mul_dvd_of_dvd_of_dvd h4_dvd hℓ_dvd with ⟨w, hw⟩
  have h4ℓ_gt1 : 1 < 4 * ℓ := by have := hℓ.two_le; omega
  have hp_eq : P.p = 4 * ℓ * w + 1 := by have := P.hp_prime.one_le; omega
  have hmod_4ℓ : P.p % (4 * ℓ) = 1 := by
    rw [hp_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt h4ℓ_gt1]
  exact ⟨hp_ne_ℓ, hmod_ℓ, hmod_4ℓ⟩

/-! ### Block 3 — Composite-Order & Two-Prime Bounded-Exponent `ω(n)` Bounds -/

/-- **Exact multiplicative order for primitive divisors of `ψ_{ℓ^j}(q)`**:
for every odd prime `ℓ`, `1 ≤ j`, and prime `r ∣ psiPrimePow ℓ j q`,
`orderOf (q : ZMod r) = ℓ ^ j`. -/
theorem orderOf_zmod_eq_of_prime_dvd_psiPrimePow {ℓ j q r : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hj : 1 ≤ j) (hr : r.Prime)
    (hdvd : r ∣ psiPrimePow ℓ j q) :
    orderOf (q : ZMod r) = ℓ ^ j := by
  have hr_ne_ℓ : r ≠ ℓ := by
    intro hreq
    subst hreq
    exact not_ell_dvd_psiPrimePow hℓ hℓ_odd hdvd
  have hr_dvd_phi : r ∣ phiPrimePow ℓ j q := dvd_trans hdvd (psiPrimePow_dvd_phiPrimePow hℓ)
  have : Fact r.Prime := ⟨hr⟩
  set x : ZMod r := (q : ZMod r)
  set A : ZMod r := x ^ (ℓ ^ (j - 1))
  have hsum_zero : ∑ i ∈ Finset.range ℓ, A ^ i = 0 := by
    have h0 : ((phiPrimePow ℓ j q : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hr_dvd_phi
    rw [phiPrimePow_eq_geom_sum, Nat.cast_sum] at h0
    simpa [x, A, Nat.cast_pow] using h0
  have hA_pow_ℓ : A ^ ℓ = 1 := by
    have hgeom : (∑ i ∈ Finset.range ℓ, A ^ i) * (A - 1) = A ^ ℓ - 1 := geom_sum_mul A ℓ
    rw [hsum_zero, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hpow_j : x ^ (ℓ ^ j) = 1 := by
    have hexp : ℓ ^ (j - 1) * ℓ = ℓ ^ j := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    calc
      x ^ (ℓ ^ j) = x ^ (ℓ ^ (j - 1) * ℓ) := by rw [hexp]
      _ = A ^ ℓ := by rw [pow_mul]
      _ = 1 := hA_pow_ℓ
  have hA_ne1 : A ≠ 1 := by
    intro hA1
    rw [hA1] at hsum_zero
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum_zero
    have hr_dvd_ℓ : r ∣ ℓ := (ZMod.natCast_eq_zero_iff ℓ r).mp hsum_zero
    exact hr_ne_ℓ ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hr_dvd_ℓ)
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow (pow_ne_zero j hℓ.ne_zero)] at hpow_j
    exact zero_ne_one hpow_j
  set u : (ZMod r)ˣ := Units.mk0 x hx_ne0
  have hu_pow_j : u ^ (ℓ ^ j) = 1 := by
    ext
    simpa [u] using hpow_j
  have hu_pow_jm1 : u ^ (ℓ ^ (j - 1)) ≠ 1 := by
    intro h1
    apply hA_ne1
    have hval := congrArg Units.val h1
    simpa [u, A] using hval
  have hord_dvd : orderOf u ∣ ℓ ^ j := orderOf_dvd_of_pow_eq_one hu_pow_j
  obtain ⟨t, ht_le, ht_eq⟩ := (Nat.dvd_prime_pow hℓ).mp hord_dvd
  have ht_eq_j : t = j := by
    by_contra hne
    have ht_le_jm1 : t ≤ j - 1 := by omega
    have hdiv_jm1 : orderOf u ∣ ℓ ^ (j - 1) := by
      rw [ht_eq]
      exact pow_dvd_pow ℓ ht_le_jm1
    exact hu_pow_jm1 (orderOf_dvd_iff_pow_eq_one.mp hdiv_jm1)
  have hord_u : orderOf u = ℓ ^ j := by rw [ht_eq, ht_eq_j]
  have hcoe : (u : ZMod r) = x := rfl
  rw [← hcoe, orderOf_units]
  exact hord_u

private theorem bigOmega_mul_ub {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_finset_prod_ub {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).primeFactorsList.length = ∑ i ∈ s, (f i).primeFactorsList.length := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, f i ≠ 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, bigOmega_mul_ub hfa hprod_ne0, ih hfs]

private theorem bigOmega_le_of_dvd_ub {a b : ℕ} (hb : b ≠ 0) (hdvd : a ∣ b) :
    a.primeFactorsList.length ≤ b.primeFactorsList.length := by
  rcases hdvd with ⟨c, rfl⟩
  have ha : a ≠ 0 := left_ne_zero_of_mul hb
  have hc : c ≠ 0 := right_ne_zero_of_mul hb
  rw [bigOmega_mul_ub ha hc]
  omega

private theorem bigOmega_prime_pow_ub {r : ℕ} (hr : r.Prime) (e : ℕ) :
    (r ^ e).primeFactorsList.length = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, bigOmega_mul_ub (pow_ne_zero e hr.ne_zero) hr.ne_zero, ih,
      Nat.primeFactorsList_prime hr]
    simp

private theorem sigma_prime_pow_dvd_of_succ_dvd_ub {q d a : ℕ} (hq : q.Prime) (hd : 1 ≤ d)
    (hdvd : d ∣ a + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ a) := by
  rcases hdvd with ⟨k, hk⟩
  rw [sigma_one_prime_pow hq, sigma_one_prime_pow hq, Nat.sub_add_cancel hd, hk]
  have hgeom : ∀ m n : ℕ, ∑ i ∈ Finset.range (m * n), q ^ i =
      (∑ i ∈ Finset.range m, q ^ i) * ∑ j ∈ Finset.range n, (q ^ m) ^ j := by
    intro m n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, mul_add, ih]
      congr 1
      calc
        ∑ x ∈ Finset.range m, q ^ (m * n + x)
            = ∑ x ∈ Finset.range m, (q ^ x * (q ^ m) ^ n) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [pow_add, pow_mul, mul_comm]
        _ = (∑ x ∈ Finset.range m, q ^ x) * (q ^ m) ^ n := (Finset.sum_mul ..).symm
  rw [hgeom]
  exact dvd_mul_right _ _

private theorem params_structure_ub {n : ℕ} (P : OddPerfectParams n) :
    0 < P.m ∧
    n.primeFactors = insert P.p P.m.primeFactors ∧
    P.p ∉ P.m.primeFactors ∧
    omega n = P.m.primeFactors.card + 1 ∧
    n.factorization P.p = P.α ∧
    (∀ q : ℕ, q ≠ P.p → n.factorization q = 2 * P.m.factorization q) := by
  have hm_pos := m_pos_ub P
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hα0 : P.α ≠ 0 := by have := P.hα4; omega
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20, Nat.primeFactors_prime_pow hα0 P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_mem : P.p ∉ P.m.primeFactors := by
    intro hp_mem
    have hp_dvd_m : P.p ∣ P.m := Nat.dvd_of_mem_primeFactors hp_mem
    exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hp_dvd_m)
  have homega : omega n = P.m.primeFactors.card + 1 := by
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  have hfact_p : n.factorization P.p = P.α := by
    have h1 : n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p :=
      congrArg (fun x ↦ x.factorization P.p) P.hn_eq
    rw [h1, Nat.factorization_mul hpα0 hm20, add_apply, P.hp_prime.factorization_pow,
      Nat.factorization_pow]
    have hpm0 : P.m.factorization P.p = 0 := by
      refine Nat.factorization_eq_zero_of_not_dvd fun hdvd ↦ ?_
      exact P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hdvd)
    simp [hpm0]
  have hfact_ne : ∀ q : ℕ, q ≠ P.p → n.factorization q = 2 * P.m.factorization q := by
    intro q hqp
    have h1 : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
      congrArg (fun x ↦ x.factorization q) P.hn_eq
    rw [h1, Nat.factorization_mul hpα0 hm20, add_apply, P.hp_prime.factorization_pow,
      Nat.factorization_pow]
    simp [hqp.symm]
  exact ⟨hm_pos, hpf, hp_not_mem, homega, hfact_p, hfact_ne⟩

private theorem card_le_of_non_euler_sigma_prime_ub {n ℓ k E : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    {S : Finset ℕ} (hS_sub : S ⊆ P.m.primeFactors)
    (hS_wit : ∀ q ∈ S, ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ P.p ∧ r % ℓ ^ k = 1 ∧
      r ∣ σ 1 (q ^ n.factorization q)) :
    S.card ≤ E * (P.m.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)).card := by
  classical
  obtain ⟨hm_pos, hpf, hp_not_mem, _, _, hfact_ne⟩ := params_structure_ub P
  have hn_pos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  set M_m := P.m.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
  let f : ℕ → ℕ := fun q ↦ if h : q ∈ S then Classical.choose (hS_wit q h) else 1
  have hf_spec : ∀ q ∈ S, (f q).Prime ∧ Odd (f q) ∧ f q ≠ P.p ∧ f q % ℓ ^ k = 1 ∧
      f q ∣ σ 1 (q ^ n.factorization q) := by
    intro q hq
    have hfq : f q = Classical.choose (hS_wit q hq) := by dsimp only [f]; split_ifs; rfl
    rw [hfq]
    exact Classical.choose_spec (hS_wit q hq)
  set X : ℕ := ∏ q ∈ S, f q
  set Y : ℕ := ∏ r ∈ M_m, r ^ n.factorization r
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hX_dvd_2n : X ∣ 2 * n := by
    rw [← hσ_eq]
    have h1 : X ∣ ∏ q ∈ S, σ 1 (q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦ (hf_spec q hq).2.2.2.2
    have hS_sub_n : S ⊆ n.primeFactors := fun q hq ↦ by
      rw [hpf]; exact Finset.mem_insert_of_mem (hS_sub hq)
    have h2 : ∏ q ∈ S, σ 1 (q ^ n.factorization q) ∣
        ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hS_sub_n
    exact dvd_trans h1 h2
  have hm2_prod : P.m ^ 2 = ∏ r ∈ P.m.primeFactors, r ^ n.factorization r := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm20]
    rw [Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hrp : r ≠ P.p := fun h ↦ hp_not_mem (h ▸ hr)
    rw [hfact_ne r hrp, Nat.factorization_pow]
    simp
  have hsplit_2n : 2 * n = Y * (2 * P.p ^ P.α *
      ∏ r ∈ P.m.primeFactors \ M_m, r ^ n.factorization r) := by
    have hm2_split : P.m ^ 2 = Y * ∏ r ∈ P.m.primeFactors \ M_m, r ^ n.factorization r := by
      rw [hm2_prod]
      exact (Finset.prod_sdiff (Finset.filter_subset _ _)).symm.trans (mul_comm _ _)
    conv_lhs => rw [P.hn_eq, hm2_split]
    ring
  have hX_mem_Mm : ∀ r : ℕ, r.Prime → r ∣ X → r ∈ M_m := by
    intro r hr hrX
    obtain ⟨q, hqS, hr_dvd_fq⟩ := prime_dvd_finset_prod_exists_ub S f hr hrX
    have hfq := hf_spec q hqS
    have hreq : r = f q := (Nat.prime_dvd_prime_iff_eq hr hfq.1).mp hr_dvd_fq
    rw [hreq]
    have hr_ne2 : f q ≠ 2 := by have := Nat.odd_iff.mp hfq.2.1; omega
    have hr_dvd_2n : f q ∣ 2 * n := dvd_trans (Finset.dvd_prod_of_mem f hqS) hX_dvd_2n
    have hr_dvd_n : f q ∣ n := by
      rcases hfq.1.dvd_mul.mp hr_dvd_2n with h2 | hn
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hfq.1 Nat.prime_two).mp h2) hr_ne2
      · exact hn
    have hr_mem_n : f q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hfq.1, hr_dvd_n, hn0⟩
    rw [hpf, Finset.mem_insert] at hr_mem_n
    exact Finset.mem_filter.mpr ⟨hr_mem_n.resolve_left hfq.2.2.1, hfq.2.2.2.1⟩
  have hcop : Nat.Coprime X (2 * P.p ^ P.α *
      ∏ r ∈ P.m.primeFactors \ M_m, r ^ n.factorization r) := by
    refine Nat.coprime_of_dvd fun r hr hrX hrR ↦ ?_
    have hrM : r ∈ M_m := hX_mem_Mm r hr hrX
    have hr_mem_m : r ∈ P.m.primeFactors := (Finset.mem_filter.mp hrM).1
    have hr_ne_p : r ≠ P.p := fun h ↦ hp_not_mem (h ▸ hr_mem_m)
    obtain ⟨q, hqS, hr_dvd_fq⟩ := prime_dvd_finset_prod_exists_ub S f hr hrX
    have hreq : r = f q := (Nat.prime_dvd_prime_iff_eq hr (hf_spec q hqS).1).mp hr_dvd_fq
    have hr_ne2 : r ≠ 2 := by have := Nat.odd_iff.mp (hreq ▸ (hf_spec q hqS).2.1); omega
    rcases hr.dvd_mul.mp hrR with h2p | hrest
    · rcases hr.dvd_mul.mp h2p with h2 | hpα
      · exact hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
      · exact hr_ne_p ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hpα))
    · obtain ⟨r', hr'_mem, hr_dvd_r'⟩ := prime_dvd_finset_prod_exists_ub _ _ hr hrest
      have hr'_pr : r'.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr'_mem).1
      have hrr' : r = r' :=
        (Nat.prime_dvd_prime_iff_eq hr hr'_pr).mp (hr.dvd_of_dvd_pow hr_dvd_r')
      rw [hrr'] at hrM
      exact (Finset.mem_sdiff.mp hr'_mem).2 hrM
  have hX_dvd_Y : X ∣ Y := hcop.dvd_of_dvd_mul_right (hsplit_2n ▸ hX_dvd_2n)
  have hY_ne0 : Y ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r hr ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero
  have hX_len : X.primeFactorsList.length = S.card := by
    rw [bigOmega_finset_prod_ub S f (fun q hq ↦ (hf_spec q hq).1.ne_zero)]
    have hcongr : ∑ q ∈ S, (f q).primeFactorsList.length = ∑ _q ∈ S, 1 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Nat.primeFactorsList_prime (hf_spec q hq).1, List.length_singleton]
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
  have hY_len : Y.primeFactorsList.length = ∑ r ∈ M_m, n.factorization r := by
    rw [bigOmega_finset_prod_ub M_m _ (fun r hr ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1).ne_zero)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    exact bigOmega_prime_pow_ub (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) _
  have hsum_le : ∑ r ∈ M_m, n.factorization r ≤ E * M_m.card := by
    calc
      ∑ r ∈ M_m, n.factorization r ≤ ∑ _r ∈ M_m, E :=
        Finset.sum_le_sum fun r hr ↦ hE r (Finset.mem_filter.mp hr).1
      _ = E * M_m.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc
    S.card = X.primeFactorsList.length := hX_len.symm
    _ ≤ Y.primeFactorsList.length := bigOmega_le_of_dvd_ub hY_ne0 hX_dvd_Y
    _ = ∑ r ∈ M_m, n.factorization r := hY_len
    _ ≤ E * M_m.card := hsum_le

private theorem card_filter_mod_pow_le_ub {n ℓ k E k₀ : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) (hp_ne_ℓ : P.p ≠ ℓ)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    {U : Finset ℕ}
    (hU_cov : P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1) ⊆ U)
    (hU_card : U.card ≤ k₀) :
    (P.m.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)).card ≤ E / k + k₀ := by
  obtain ⟨_, hpf, _, _, _, _⟩ := params_structure_ub P
  set M_m := P.m.primeFactors.filter (fun r ↦ r % ℓ ^ k = 1)
  set B := (n.primeFactors.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1)).filter
    (fun q ↦ q % ℓ = 1)
  have hcap : k * B.card ≤ n.factorization ℓ :=
    (odd_perfect_ell_valuation_cap_multi_level hperf hℓ hℓ_odd hk).2
  have hfact_ℓ_le_E : n.factorization ℓ ≤ E := by
    by_cases hℓm : ℓ ∈ P.m.primeFactors
    · exact hE ℓ hℓm
    · have hℓn : ℓ ∉ n.primeFactors := by
        rw [hpf, Finset.mem_insert]
        rintro (h | h)
        · exact hp_ne_ℓ h.symm
        · exact hℓm h
      have h0 : n.factorization ℓ = 0 := by
        by_contra hne
        exact hℓn (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)
      omega
  have hB_le : B.card ≤ E / k := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < k), mul_comm]
    exact le_trans hcap hfact_ℓ_le_E
  have hsplit := Finset.card_filter_add_card_filter_not (s := M_m)
    (p := fun q ↦ ℓ ^ k ∣ n.factorization q + 1)
  have hsub1 : M_m.filter (fun q ↦ ℓ ^ k ∣ n.factorization q + 1) ⊆ B := by
    intro q hq
    simp only [M_m, B, Finset.mem_filter] at hq ⊢
    have hmod1 : q % ℓ = 1 := by
      simpa [pow_one] using mod_pow_of_mod_pow_ge_ub hℓ le_rfl hk hq.1.2
    exact ⟨⟨by rw [hpf]; exact Finset.mem_insert_of_mem hq.1.1, hq.2⟩, hmod1⟩
  have hsub2 : M_m.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1) ⊆ U := fun q hq ↦ by
    simp only [M_m, Finset.mem_filter] at hq
    exact hU_cov (Finset.mem_filter.mpr ⟨hq.1.1, hq.2⟩)
  have hc1 := le_trans (Finset.card_le_card hsub1) hB_le
  have hc2 := le_trans (Finset.card_le_card hsub2) hU_card
  omega

/-- **Two-prime-power bounded-exponent `ω(n)` upper bound (completely independent of `P.α`)**:
for any two distinct prime powers `ℓ₁ ^ k₁ ≠ ℓ₂ ^ k₂` (`ℓ₁, ℓ₂` odd primes, `1 ≤ k₁, k₂`),
if `P.p ≠ ℓ₁`, `P.p ≠ ℓ₂`, every `q ∈ P.m.primeFactors` has `v_q(n) ≤ E`, and at most `k₀`
primes in `P.m.primeFactors` fail `ℓ₁ ^ k₁ ∣ v_q(n) + 1 ∧ ℓ₂ ^ k₂ ∣ v_q(n) + 1`, then
`omega n ≤ 1 + k₀ + E * (E / k₁ + k₀) + E * (E / k₂ + k₀)`. -/
theorem odd_perfect_omega_le_of_bounded_exp_two_prime_pows {n ℓ₁ k₁ ℓ₂ k₂ E k₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ₁ : ℓ₁.Prime) (hℓ₁_odd : Odd ℓ₁) (hk₁ : 1 ≤ k₁)
    (hℓ₂ : ℓ₂.Prime) (hℓ₂_odd : Odd ℓ₂) (hk₂ : 1 ≤ k₂)
    (hne : ℓ₁ ^ k₁ ≠ ℓ₂ ^ k₂)
    (hp_ne₁ : P.p ≠ ℓ₁) (hp_ne₂ : P.p ≠ ℓ₂)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    (hk₀ : (P.m.primeFactors.filter
      (fun q ↦ ¬ (ℓ₁ ^ k₁ ∣ n.factorization q + 1 ∧ ℓ₂ ^ k₂ ∣ n.factorization q + 1))).card ≤ k₀) :
    omega n ≤ 1 + k₀ + E * (E / k₁ + k₀) + E * (E / k₂ + k₀) := by
  obtain ⟨_, hpf, _, homega, _, _⟩ := params_structure_ub P
  set U := P.m.primeFactors.filter
    (fun q ↦ ¬ (ℓ₁ ^ k₁ ∣ n.factorization q + 1 ∧ ℓ₂ ^ k₂ ∣ n.factorization q + 1))
  set D := P.m.primeFactors.filter
    (fun q ↦ ℓ₁ ^ k₁ ∣ n.factorization q + 1 ∧ ℓ₂ ^ k₂ ∣ n.factorization q + 1)
  set D₁ := D.filter (fun q ↦ ¬ (P.p ∣ psiPrimePow ℓ₁ k₁ q))
  set D₂ := D.filter (fun q ↦ P.p ∣ psiPrimePow ℓ₁ k₁ q)
  have hodd_q : ∀ q ∈ P.m.primeFactors, Odd q := fun q hq ↦
    odd_of_dvd_odd_ub hodd (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hq))
  have hpsi_dvd_σ : ∀ {ℓ k q : ℕ}, ℓ.Prime → 1 ≤ k → q ∈ P.m.primeFactors →
      ℓ ^ k ∣ n.factorization q + 1 → psiPrimePow ℓ k q ∣ σ 1 (q ^ n.factorization q) := by
    intro ℓ k q hℓ hk hqm hdvd
    have hq_pr := Nat.prime_of_mem_primeFactors hqm
    have hk_le : k ≤ (n.factorization q + 1).factorization ℓ :=
      (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hdvd
    have h1 : psiPrimePow ℓ k q ∣ phiPrimePow ℓ k q := psiPrimePow_dvd_phiPrimePow hℓ
    have h2 : phiPrimePow ℓ k q ∣
        ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩)
    have h3 : ∏ j ∈ Finset.Icc k ((n.factorization q + 1).factorization ℓ), phiPrimePow ℓ j q ∣
        σ 1 (q ^ n.factorization q) := by
      rw [sigma_one_prime_pow hq_pr]
      exact phiPrimePow_prod_dvd_geom_sum hk (Nat.ordProj_dvd _ ℓ)
    exact dvd_trans h1 (dvd_trans h2 h3)
  have hD₁_wit : ∀ q ∈ D₁, ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ P.p ∧ r % ℓ₁ ^ k₁ = 1 ∧
      r ∣ σ 1 (q ^ n.factorization q) := by
    intro q hq
    have hqD := (Finset.mem_filter.mp hq).1
    have hndvd_p := (Finset.mem_filter.mp hq).2
    have hqm := (Finset.mem_filter.mp hqD).1
    have hdvd1 := (Finset.mem_filter.mp hqD).2.1
    have hgt1 := one_lt_psiPrimePow (j := k₁) hℓ₁ hℓ₁_odd
      (Nat.prime_of_mem_primeFactors hqm) (hodd_q q hqm)
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : psiPrimePow ℓ₁ k₁ q ≠ 1)
    have hmod := (prime_dvd_psiPrimePow_mod_eq_one hℓ₁ hℓ₁_odd hk₁ hr_pr hr_dvd).2
    have hℓ1k_ge3 : 3 ≤ ℓ₁ ^ k₁ := by
      have hℓ3 : 3 ≤ ℓ₁ := by have := hℓ₁.two_le; have := Nat.odd_iff.mp hℓ₁_odd; omega
      calc
        3 ≤ ℓ₁ := hℓ3
        _ = ℓ₁ ^ 1 := (pow_one ℓ₁).symm
        _ ≤ ℓ₁ ^ k₁ := Nat.pow_le_pow_right hℓ₁.pos hk₁
    have hr_ne2 : r ≠ 2 := by
      intro hr2; rw [hr2, Nat.mod_eq_of_lt (by omega : 2 < ℓ₁ ^ k₁)] at hmod; omega
    have hr_odd : Odd r := hr_pr.odd_of_ne_two hr_ne2
    have hr_ne_p : r ≠ P.p := fun h ↦ hndvd_p (h ▸ hr_dvd)
    exact ⟨r, hr_pr, hr_odd, hr_ne_p, hmod, dvd_trans hr_dvd (hpsi_dvd_σ hℓ₁ hk₁ hqm hdvd1)⟩
  have hD₂_wit : ∀ q ∈ D₂, ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ P.p ∧ r % ℓ₂ ^ k₂ = 1 ∧
      r ∣ σ 1 (q ^ n.factorization q) := by
    intro q hq
    have hqD := (Finset.mem_filter.mp hq).1
    have hdvd_p := (Finset.mem_filter.mp hq).2
    have hqm := (Finset.mem_filter.mp hqD).1
    have hdvd2 := (Finset.mem_filter.mp hqD).2.2
    have hord_p : orderOf (q : ZMod P.p) = ℓ₁ ^ k₁ :=
      orderOf_zmod_eq_of_prime_dvd_psiPrimePow hℓ₁ hℓ₁_odd hk₁ P.hp_prime hdvd_p
    have hgt1 := one_lt_psiPrimePow (j := k₂) hℓ₂ hℓ₂_odd
      (Nat.prime_of_mem_primeFactors hqm) (hodd_q q hqm)
    obtain ⟨r, hr_pr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : psiPrimePow ℓ₂ k₂ q ≠ 1)
    have hmod := (prime_dvd_psiPrimePow_mod_eq_one hℓ₂ hℓ₂_odd hk₂ hr_pr hr_dvd).2
    have hord_r : orderOf (q : ZMod r) = ℓ₂ ^ k₂ :=
      orderOf_zmod_eq_of_prime_dvd_psiPrimePow hℓ₂ hℓ₂_odd hk₂ hr_pr hr_dvd
    have hr_ne_p : r ≠ P.p := fun h ↦ hne (by rw [← hord_p, ← h, hord_r])
    have hℓ2k_ge3 : 3 ≤ ℓ₂ ^ k₂ := by
      have hℓ3 : 3 ≤ ℓ₂ := by have := hℓ₂.two_le; have := Nat.odd_iff.mp hℓ₂_odd; omega
      calc
        3 ≤ ℓ₂ := hℓ3
        _ = ℓ₂ ^ 1 := (pow_one ℓ₂).symm
        _ ≤ ℓ₂ ^ k₂ := Nat.pow_le_pow_right hℓ₂.pos hk₂
    have hr_ne2 : r ≠ 2 := by
      intro hr2; rw [hr2, Nat.mod_eq_of_lt (by omega : 2 < ℓ₂ ^ k₂)] at hmod; omega
    have hr_odd : Odd r := hr_pr.odd_of_ne_two hr_ne2
    exact ⟨r, hr_pr, hr_odd, hr_ne_p, hmod, dvd_trans hr_dvd (hpsi_dvd_σ hℓ₂ hk₂ hqm hdvd2)⟩
  have hD₁_sub : D₁ ⊆ P.m.primeFactors := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hD₂_sub : D₂ ⊆ P.m.primeFactors := fun q hq ↦
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hU_cov₁ : P.m.primeFactors.filter (fun q ↦ ¬ ℓ₁ ^ k₁ ∣ n.factorization q + 1) ⊆ U := by
    intro q hq
    simp only [U, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, fun h ↦ hq.2 h.1⟩
  have hU_cov₂ : P.m.primeFactors.filter (fun q ↦ ¬ ℓ₂ ^ k₂ ∣ n.factorization q + 1) ⊆ U := by
    intro q hq
    simp only [U, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, fun h ↦ hq.2 h.2⟩
  have hM₁ := card_filter_mod_pow_le_ub hperf P hℓ₁ hℓ₁_odd hk₁ hp_ne₁ hE hU_cov₁ hk₀
  have hM₂ := card_filter_mod_pow_le_ub hperf P hℓ₂ hℓ₂_odd hk₂ hp_ne₂ hE hU_cov₂ hk₀
  have hD₁_le : D₁.card ≤ E * (E / k₁ + k₀) :=
    le_trans (card_le_of_non_euler_sigma_prime_ub hperf P hE hD₁_sub hD₁_wit)
      (Nat.mul_le_mul_left E hM₁)
  have hD₂_le : D₂.card ≤ E * (E / k₂ + k₀) :=
    le_trans (card_le_of_non_euler_sigma_prime_ub hperf P hE hD₂_sub hD₂_wit)
      (Nat.mul_le_mul_left E hM₂)
  have hD_split : D₂.card + D₁.card = D.card :=
    Finset.card_filter_add_card_filter_not (s := D) (p := fun q ↦ P.p ∣ psiPrimePow ℓ₁ k₁ q)
  have hm_split : D.card + U.card = P.m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := P.m.primeFactors)
      (p := fun q ↦ ℓ₁ ^ k₁ ∣ n.factorization q + 1 ∧ ℓ₂ ^ k₂ ∣ n.factorization q + 1)
  omega

private theorem odd_perfect_omega_le_of_bounded_exp_mul_two_primes_aux {n ℓ₁ ℓ₂ E k₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ₁ : ℓ₁.Prime) (hℓ₁_odd : Odd ℓ₁)
    (hℓ₂ : ℓ₂.Prime) (hℓ₂_odd : Odd ℓ₂)
    (hp_ne₂ : P.p ≠ ℓ₂)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    (hk₀ : (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))).card ≤ k₀) :
    omega n ≤ 1 + k₀ + E * (E + k₀) := by
  obtain ⟨_, hpf, _, homega, _, _⟩ := params_structure_ub P
  set U := P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))
  set D := P.m.primeFactors.filter (fun q ↦ ℓ₁ * ℓ₂ ∣ n.factorization q + 1)
  have hℓ₁_ge3 : 3 ≤ ℓ₁ := by have := hℓ₁.two_le; have := Nat.odd_iff.mp hℓ₁_odd; omega
  have hℓ₂_ge3 : 3 ≤ ℓ₂ := by have := hℓ₂.two_le; have := Nat.odd_iff.mp hℓ₂_odd; omega
  have hprod_ge3 : 3 ≤ ℓ₁ * ℓ₂ := by
    calc
      3 ≤ ℓ₁ := hℓ₁_ge3
      _ ≤ ℓ₁ * ℓ₂ := Nat.le_mul_of_pos_right ℓ₁ hℓ₂.pos
  have hD_wit : ∀ q ∈ D, ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ P.p ∧ r % ℓ₂ ^ 1 = 1 ∧
      r ∣ σ 1 (q ^ n.factorization q) := by
    intro q hq
    have hqm := (Finset.mem_filter.mp hq).1
    have hdvd_mul := (Finset.mem_filter.mp hq).2
    have hq_pr := Nat.prime_of_mem_primeFactors hqm
    have hq_odd : Odd q :=
      odd_of_dvd_odd_ub hodd (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hqm))
    obtain ⟨r₁, hr₁_pr, hr₁_odd, hr₁_dvd, hr₁_mod, hord₁⟩ :=
      zsigmondy_orderOf_primitive hq_pr hq_odd hℓ₂_ge3
    obtain ⟨r₂, hr₂_pr, hr₂_odd, hr₂_dvd, hr₂_mod, hord₂⟩ :=
      zsigmondy_orderOf_primitive hq_pr hq_odd hprod_ge3
    have hℓ₂_ne_prod : ℓ₂ ≠ ℓ₁ * ℓ₂ := by
      have hlt : ℓ₂ < ℓ₁ * ℓ₂ := lt_mul_of_one_lt_left hℓ₂.pos (by omega : 1 < ℓ₁)
      omega
    have hr₁_ne_r₂ : r₁ ≠ r₂ := fun h ↦ hℓ₂_ne_prod (by subst h; exact hord₁.symm.trans hord₂)
    have hr₁_dvd_σ : r₁ ∣ σ 1 (q ^ n.factorization q) :=
      dvd_trans hr₁_dvd (sigma_prime_pow_dvd_of_succ_dvd_ub hq_pr (by omega)
        (dvd_trans (dvd_mul_left ℓ₂ ℓ₁) hdvd_mul))
    have hr₂_dvd_σ : r₂ ∣ σ 1 (q ^ n.factorization q) :=
      dvd_trans hr₂_dvd (sigma_prime_pow_dvd_of_succ_dvd_ub hq_pr (by omega) hdvd_mul)
    have hr₂_mod_ℓ₂ : r₂ % ℓ₂ = 1 := by
      have hr₂_eq : r₂ = ℓ₁ * ℓ₂ * (r₂ / (ℓ₁ * ℓ₂)) + 1 := by
        have := Nat.div_add_mod r₂ (ℓ₁ * ℓ₂); omega
      rw [hr₂_eq, show ℓ₁ * ℓ₂ * (r₂ / (ℓ₁ * ℓ₂)) = ℓ₂ * (ℓ₁ * (r₂ / (ℓ₁ * ℓ₂))) by ring,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ₂.one_lt]
    by_cases hr₁_p : r₁ ≠ P.p
    · exact ⟨r₁, hr₁_pr, hr₁_odd, hr₁_p, by simpa [pow_one] using hr₁_mod, hr₁_dvd_σ⟩
    · have hr₂_p : r₂ ≠ P.p := by push Not at hr₁_p; exact fun h ↦ hr₁_ne_r₂ (hr₁_p.trans h.symm)
      exact ⟨r₂, hr₂_pr, hr₂_odd, hr₂_p, by simpa [pow_one] using hr₂_mod_ℓ₂, hr₂_dvd_σ⟩
  have hU_cov : P.m.primeFactors.filter (fun q ↦ ¬ ℓ₂ ^ 1 ∣ n.factorization q + 1) ⊆ U := by
    intro q hq
    simp only [U, pow_one, Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, fun hdvd ↦ hq.2 (dvd_trans (dvd_mul_left ℓ₂ ℓ₁) hdvd)⟩
  have hM₂ := card_filter_mod_pow_le_ub hperf P hℓ₂ hℓ₂_odd le_rfl hp_ne₂ hE hU_cov hk₀
  rw [Nat.div_one] at hM₂
  have hD_le : D.card ≤ E * (E + k₀) :=
    le_trans (card_le_of_non_euler_sigma_prime_ub hperf P hE (Finset.filter_subset _ _) hD_wit)
      (Nat.mul_le_mul_left E hM₂)
  have hm_split : D.card + U.card = P.m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := P.m.primeFactors)
      (p := fun q ↦ ℓ₁ * ℓ₂ ∣ n.factorization q + 1)
  omega

/-- **Distinct-two-prime bounded-exponent `ω(n)` upper bound (ALL `P.p`, ALL `P.α`)**:
for ANY two distinct odd primes `ℓ₁ ≠ ℓ₂`, with NO restriction on `P.p` (including `P.p = ℓ₁`
or `P.p = ℓ₂`) and NO bound on `P.α`, if every `q ∈ P.m.primeFactors` has `v_q(n) ≤ E` and
at most `k₀` primes in `P.m.primeFactors` fail `ℓ₁ * ℓ₂ ∣ v_q(n) + 1`, then
`omega n ≤ 1 + k₀ + E * (E + k₀)` (hence also `omega n ≤ 1 + k₀ + 2 * E * (E + k₀)`). -/
theorem odd_perfect_omega_le_of_bounded_exp_mul_two_primes {n ℓ₁ ℓ₂ E k₀ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ₁ : ℓ₁.Prime) (hℓ₁_odd : Odd ℓ₁)
    (hℓ₂ : ℓ₂.Prime) (hℓ₂_odd : Odd ℓ₂)
    (hne : ℓ₁ ≠ ℓ₂)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    (hk₀ : (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))).card ≤ k₀) :
    omega n ≤ 1 + k₀ + E * (E + k₀) ∧ omega n ≤ 1 + k₀ + 2 * E * (E + k₀) := by
  have htight : omega n ≤ 1 + k₀ + E * (E + k₀) := by
    by_cases hp₂ : P.p ≠ ℓ₂
    · exact odd_perfect_omega_le_of_bounded_exp_mul_two_primes_aux hodd hperf P
        hℓ₁ hℓ₁_odd hℓ₂ hℓ₂_odd hp₂ hE hk₀
    · push Not at hp₂
      have hp₁ : P.p ≠ ℓ₁ := by omega
      have hk₀' : (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₂ * ℓ₁ ∣ n.factorization q + 1))).card ≤ k₀ := by
        simpa only [mul_comm ℓ₂ ℓ₁] using hk₀
      exact odd_perfect_omega_le_of_bounded_exp_mul_two_primes_aux hodd hperf P
        hℓ₂ hℓ₂_odd hℓ₁ hℓ₁_odd hp₁ hE hk₀'
  refine ⟨htight, ?_⟩
  have h2 : E * (E + k₀) ≤ 2 * E * (E + k₀) := by
    have : E ≤ 2 * E := by omega
    exact Nat.mul_le_mul_right (E + k₀) this
  omega

/-! ### Block 4 — Exponential `D_pure^*` Tail Collapse (`finite_euler_primes_of_bounded_exp_and_ell_pow`) -/

private theorem phiPrimePow_strictMono_ub {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    StrictMono (phiPrimePow ℓ k) := by
  intro a b hab
  unfold phiPrimePow
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
  have h1_mem : 1 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
  have hexp_ne : 1 * ℓ ^ (k - 1) ≠ 0 := by
    rw [one_mul]
    exact pow_ne_zero _ hℓ.ne_zero
  exact Finset.sum_lt_sum
    (fun i _ ↦ Nat.pow_le_pow_left (le_of_lt hab) _)
    ⟨1, h1_mem, Nat.pow_lt_pow_left hab hexp_ne⟩

private theorem psiPrimePow_lt_pow_pow_ub {ℓ k q : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) (hq3 : 3 ≤ q) :
    psiPrimePow ℓ k q < q ^ (ℓ ^ k) := by
  have hle_phi : psiPrimePow ℓ k q ≤ phiPrimePow ℓ k q :=
    Nat.le_of_dvd (phiPrimePow_pos hℓ.pos) (psiPrimePow_dvd_phiPrimePow hℓ)
  set A : ℕ := q ^ (ℓ ^ (k - 1))
  have hA3 : 3 ≤ A := by
    calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (ℓ ^ (k - 1)) := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ hℓ.pos)
  have hgeom : 1 + (A - 1) * phiPrimePow ℓ k q = A ^ ℓ := by
    rw [phiPrimePow_eq_geom_sum]
    have h := one_add_pred_mul_geom_sum (by omega : 1 ≤ A) (ℓ - 1)
    rwa [Nat.sub_add_cancel hℓ.one_le] at h
  have hAℓ : A ^ ℓ = q ^ (ℓ ^ k) := by
    dsimp only [A]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hk]
  have hmul : phiPrimePow ℓ k q ≤ (A - 1) * phiPrimePow ℓ k q :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

private theorem eq_prime_pow_factorization_of_prime_dvd_eq_ub {m p : ℕ} (hm : 0 < m)
    (h : ∀ r : ℕ, r.Prime → r ∣ m → r = p) : m = p ^ m.factorization p := by
  by_cases hpf : m.primeFactors = ∅
  · have hm1 : m = 1 := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_empty]
    rw [hm1, Nat.factorization_one, FunLike.coe_zero, Pi.zero_apply, pow_zero]
  · obtain ⟨r₀, hr₀⟩ := Finset.ne_empty_iff_nonempty.mp hpf
    have hr₀_eq : r₀ = p :=
      h r₀ (Nat.prime_of_mem_primeFactors hr₀) (Nat.dvd_of_mem_primeFactors hr₀)
    have hpf_eq : m.primeFactors = {p} := by
      ext r
      constructor
      · intro hr
        exact Finset.mem_singleton.mpr
          (h r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr))
      · intro hr
        rw [Finset.mem_singleton.mp hr, ← hr₀_eq]
        exact hr₀
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm.ne']
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton]

private theorem finite_geom_sum_Icc_le_ub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ρ ^ m ≤ ρ / (1 - ρ) := by
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  have heq : ∑ m ∈ Finset.Icc 1 N, ρ ^ m = ρ * (1 - ρ ^ N) / (1 - ρ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1), ih]
      field_simp [h1ρ_pos.ne']
      ring
  rw [heq]
  have hpow_nonneg : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
  have hnum : ρ * (1 - ρ ^ N) ≤ ρ := by nlinarith
  exact div_le_div_of_nonneg_right hnum h1ρ_pos.le

private theorem sum_inv_pred_le_of_pure_psi_ub {ℓ k p : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) (hp5 : 5 ≤ p)
    (S : Finset ℕ) (hS_q : ∀ q ∈ S, q.Prime ∧ Odd q)
    (hS_pure : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r ∣ psiPrimePow ℓ k q → r = p) :
    ∑ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) ≤
      4 * ((p : ℝ) ^ ((1 : ℝ) / (ℓ ^ k : ℝ)))⁻¹ /
        (1 - ((p : ℝ) ^ ((1 : ℝ) / (ℓ ^ k : ℝ)))⁻¹) := by
  classical
  set L : ℕ := ℓ ^ k
  set θ : ℝ := (1 : ℝ) / (L : ℝ)
  set ρ : ℝ := ((p : ℝ) ^ θ)⁻¹
  have hL_pos : 0 < L := pow_pos hℓ.pos k
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hθ_pos : 0 < θ := one_div_pos.mpr hLR_pos
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hpθ_gt1 : (1 : ℝ) < (p : ℝ) ^ θ := Real.one_lt_rpow hp_gt1 hθ_pos
  have hρ_pos : 0 < ρ := inv_pos.mpr (lt_trans zero_lt_one hpθ_gt1)
  have hρ_lt1 : ρ < 1 := inv_lt_one_of_one_lt₀ hpθ_gt1
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let c : ℕ → ℕ := fun q ↦ (psiPrimePow ℓ k q).factorization p
  have hq_spec : ∀ q ∈ S, psiPrimePow ℓ k q = p ^ c q ∧ 1 ≤ c q ∧
      (1 : ℝ) / ((q : ℝ) - 1) ≤ 2 * ρ ^ c q := by
    intro q hq
    have hq_pr := (hS_q q hq).1
    have hq_odd := (hS_q q hq).2
    have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_odd; omega
    have hgt1 : 1 < psiPrimePow ℓ k q := one_lt_psiPrimePow hℓ hℓ_odd hq_pr hq_odd
    have hpow_eq : psiPrimePow ℓ k q = p ^ c q :=
      eq_prime_pow_factorization_of_prime_dvd_eq_ub (by omega) (hS_pure q hq)
    have hc_pos : 1 ≤ c q := by
      by_contra h0
      have hc0 : c q = 0 := by omega
      rw [hc0, pow_zero] at hpow_eq
      omega
    have hnat_lt : p ^ c q < q ^ L := by
      rw [← hpow_eq]
      exact psiPrimePow_lt_pow_pow_ub hℓ hk hq3
    have hreal_lt : ((p : ℝ) ^ c q) < (q : ℝ) ^ L := by exact_mod_cast hnat_lt
    have hrpow_lt : ((p : ℝ) ^ c q) ^ θ < ((q : ℝ) ^ L) ^ θ :=
      Real.rpow_lt_rpow (by positivity) hreal_lt hθ_pos
    have hLHS : ((p : ℝ) ^ c q) ^ θ = ((p : ℝ) ^ θ) ^ c q := by
      rw [← Real.rpow_natCast (p : ℝ) (c q), ← Real.rpow_mul (by positivity), mul_comm,
        Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hRHS : ((q : ℝ) ^ L) ^ θ = (q : ℝ) := by
      rw [← Real.rpow_natCast (q : ℝ) L, ← Real.rpow_mul (by positivity),
        show (L : ℝ) * θ = 1 by dsimp only [θ]; field_simp [hLR_pos.ne'], Real.rpow_one]
    rw [hLHS, hRHS] at hrpow_lt
    have hinv_lt : (1 : ℝ) / (q : ℝ) < ρ ^ c q := by
      have h1 : (q : ℝ)⁻¹ < (((p : ℝ) ^ θ) ^ c q)⁻¹ :=
        inv_strictAnti₀ (pow_pos (lt_trans zero_lt_one hpθ_gt1) (c q)) hrpow_lt
      rw [one_div, show ρ ^ c q = (((p : ℝ) ^ θ) ^ c q)⁻¹ from inv_pow ((p : ℝ) ^ θ) (c q)]
      exact h1
    have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hle_two : (1 : ℝ) / ((q : ℝ) - 1) ≤ 2 * ((1 : ℝ) / (q : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ hq_sub_pos hq_pos]
      linarith
    exact ⟨hpow_eq, hc_pos, le_trans hle_two (by linarith)⟩
  have hbound_inj : ∀ T : Finset ℕ, T ⊆ S → Set.InjOn c T →
      ∑ q ∈ T, (1 : ℝ) / ((q : ℝ) - 1) ≤ 2 * ρ / (1 - ρ) := by
    intro T hT hInj
    set M : ℕ := (T.image c).sup id
    have himg_sub : T.image c ⊆ Finset.Icc 1 M := by
      intro m hm
      obtain ⟨q, hqT, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_Icc.mpr ⟨(hq_spec q (hT hqT)).2.1,
        Finset.le_sup (f := id) (Finset.mem_image_of_mem c hqT)⟩
    calc
      ∑ q ∈ T, (1 : ℝ) / ((q : ℝ) - 1)
          ≤ ∑ q ∈ T, (2 * ρ ^ c q) := Finset.sum_le_sum fun q hq ↦ (hq_spec q (hT hq)).2.2
      _ = ∑ m ∈ T.image c, (2 * ρ ^ m) :=
          (Finset.sum_image (f := fun m ↦ 2 * ρ ^ m) fun a ha b hb h ↦ hInj ha hb h).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 M, (2 * ρ ^ m) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun m _ _ ↦ by positivity
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, ρ ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (ρ / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (finite_geom_sum_Icc_le_ub hρ_pos.le hρ_lt1 M) (by norm_num)
      _ = 2 * ρ / (1 - ρ) := by ring
  set S₁ := S.filter (fun q ↦ q % ℓ = 1)
  set S₀ := S.filter (fun q ↦ ¬ q % ℓ = 1)
  have hphi_inj : Function.Injective (phiPrimePow ℓ k) :=
    (phiPrimePow_strictMono_ub hℓ hℓ_odd).injective
  have hInj₁ : Set.InjOn c S₁ := by
    intro q₁ hq₁ q₂ hq₂ hceq
    have hq₁S := (Finset.mem_filter.mp hq₁).1
    have hq₁m := (Finset.mem_filter.mp hq₁).2
    have hq₂S := (Finset.mem_filter.mp hq₂).1
    have hq₂m := (Finset.mem_filter.mp hq₂).2
    apply hphi_inj
    rw [phiPrimePow_eq_mul_psiPrimePow hℓ, phiPrimePow_eq_mul_psiPrimePow hℓ]
    simp only [hq₁m, hq₂m, ↓reduceIte, (hq_spec q₁ hq₁S).1, (hq_spec q₂ hq₂S).1, hceq]
  have hInj₀ : Set.InjOn c S₀ := by
    intro q₁ hq₁ q₂ hq₂ hceq
    have hq₁S := (Finset.mem_filter.mp hq₁).1
    have hq₁m := (Finset.mem_filter.mp hq₁).2
    have hq₂S := (Finset.mem_filter.mp hq₂).1
    have hq₂m := (Finset.mem_filter.mp hq₂).2
    apply hphi_inj
    rw [phiPrimePow_eq_mul_psiPrimePow hℓ, phiPrimePow_eq_mul_psiPrimePow hℓ]
    simp only [hq₁m, hq₂m, ↓reduceIte, one_mul, (hq_spec q₁ hq₁S).1, (hq_spec q₂ hq₂S).1, hceq]
  have hsum_split := Finset.sum_filter_add_sum_filter_not (s := S) (p := fun q ↦ q % ℓ = 1)
    (f := fun q ↦ (1 : ℝ) / ((q : ℝ) - 1))
  have h1 := hbound_inj S₁ (Finset.filter_subset _ _) hInj₁
  have h0 := hbound_inj S₀ (Finset.filter_subset _ _) hInj₀
  have hρ_eq : 4 * ((p : ℝ) ^ ((1 : ℝ) / (ℓ ^ k : ℝ)))⁻¹ /
      (1 - ((p : ℝ) ^ ((1 : ℝ) / (ℓ ^ k : ℝ)))⁻¹) = 4 * ρ / (1 - ρ) := by
    dsimp only [ρ, θ, L]; norm_cast
  rw [hρ_eq, ← hsum_split]
  have hadd : 2 * ρ / (1 - ρ) + 2 * ρ / (1 - ρ) = 4 * ρ / (1 - ρ) := by ring
  linarith

private theorem exists_subseq_const_or_tendsto_ub (u : ℕ → ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ v : ℕ, ∀ j, u (φ j) = v) ∨ Filter.Tendsto (u ∘ φ) Filter.atTop Filter.atTop) := by
  classical
  by_cases hbdd : ∃ M : ℕ, ∀ j, u j ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    let g : ℕ → Fin (M + 1) := fun j ↦ ⟨u j, Nat.lt_succ_of_le (hM j)⟩
    obtain ⟨v, hv⟩ := Finite.exists_infinite_fiber g
    have hinf : {j : ℕ | u j = v.1}.Infinite := by
      have hset : {j : ℕ | u j = v.1} = g ⁻¹' {v} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, g]
      rw [hset]
      exact Set.infinite_coe_iff.mp hv
    refine ⟨Nat.nth (fun j ↦ u j = v.1), Nat.nth_strictMono hinf, Or.inl ⟨v.1, fun j ↦ ?_⟩⟩
    exact Nat.nth_mem_of_infinite hinf j
  · have hunb : ∀ N M : ℕ, ∃ j, N ≤ j ∧ M < u j := by
      intro N M
      by_contra h
      push Not at h
      apply hbdd
      refine ⟨max M ((Finset.range N).sup u), fun j ↦ ?_⟩
      by_cases hj : j < N
      · exact le_trans (Finset.le_sup (f := u) (Finset.mem_range.mpr hj)) (le_max_right _ _)
      · exact le_trans (h j (by omega)) (le_max_left _ _)
    let φ : ℕ → ℕ := Nat.rec 0 (fun k prev ↦ Classical.choose (hunb (prev + 1) k))
    have hstep : ∀ k, φ k + 1 ≤ φ (k + 1) ∧ k < u (φ (k + 1)) := fun k ↦
      Classical.choose_spec (hunb (φ k + 1) k)
    have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
      have := (hstep k).1
      omega
    refine ⟨φ, hmono, Or.inr ?_⟩
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hk := (hstep k).2
    dsimp only [Function.comp_apply]
    rw [Nat.succ_eq_add_one]
    omega

private theorem exists_subseq_bounded_exp_ub {c E : ℕ} (q a : ℕ → Fin c → ℕ)
    (ha_bdd : ∀ j i, a j i ≤ E) :
    ∀ m : ℕ, m ≤ c →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ i : Fin c, i.1 < m →
          (∃ q₀ a₀, ∀ j, q (φ j) i = q₀ ∧ a (φ j) i = a₀) ∨
          Filter.Tendsto (fun j ↦ q (φ j) i) Filter.atTop Filter.atTop := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨id, strictMono_id, fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨φ₁, hφ₁_mono, hφ₁⟩ := ih (by omega)
    let im : Fin c := ⟨m, hm⟩
    obtain ⟨ψ, hψ_mono, hψ⟩ := exists_subseq_const_or_tendsto_ub (fun j ↦ q (φ₁ j) im)
    have preserve : ∀ (χ : ℕ → ℕ), StrictMono χ →
        ∀ i : Fin c, i.1 < m →
          (∃ q₀ a₀, ∀ j, q (φ₁ (χ j)) i = q₀ ∧ a (φ₁ (χ j)) i = a₀) ∨
          Filter.Tendsto (fun j ↦ q (φ₁ (χ j)) i) Filter.atTop Filter.atTop := by
      intro χ hχ i hi
      rcases hφ₁ i hi with ⟨q₀, a₀, hqa⟩ | hq
      · exact Or.inl ⟨q₀, a₀, fun j ↦ hqa (χ j)⟩
      · exact Or.inr (hq.comp hχ.tendsto_atTop)
    rcases hψ with ⟨q₀, hq₀⟩ | hq_inf
    · let g : ℕ → Fin (E + 1) := fun j ↦ ⟨a (φ₁ (ψ j)) im, Nat.lt_succ_of_le (ha_bdd _ _)⟩
      obtain ⟨a₀, ha₀_inf⟩ := Finite.exists_infinite_fiber g
      have hinf : {j : ℕ | a (φ₁ (ψ j)) im = a₀.1}.Infinite := by
        have hset : {j : ℕ | a (φ₁ (ψ j)) im = a₀.1} = g ⁻¹' {a₀} := by
          ext j
          simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, g]
        rw [hset]
        exact Set.infinite_coe_iff.mp ha₀_inf
      let η : ℕ → ℕ := Nat.nth (fun j ↦ a (φ₁ (ψ j)) im = a₀.1)
      have hη_mono : StrictMono η := Nat.nth_strictMono hinf
      refine ⟨fun j ↦ φ₁ (ψ (η j)), hφ₁_mono.comp (hψ_mono.comp hη_mono), fun i hi ↦ ?_⟩
      by_cases him : i.1 < m
      · exact preserve (ψ ∘ η) (hψ_mono.comp hη_mono) i him
      · have hieq : i = im := Fin.ext (show i.1 = m by omega)
        subst hieq
        exact Or.inl ⟨q₀, a₀.1, fun j ↦ ⟨hq₀ (η j), Nat.nth_mem_of_infinite hinf j⟩⟩
    · refine ⟨fun j ↦ φ₁ (ψ j), hφ₁_mono.comp hψ_mono, fun i hi ↦ ?_⟩
      by_cases him : i.1 < m
      · exact preserve ψ hψ_mono i him
      · have hieq : i = im := Fin.ext (show i.1 = m by omega)
        subst hieq
        exact Or.inr hq_inf

private theorem tendsto_finset_prod_real_ub {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun j ↦ ∏ i ∈ s, f i j) Filter.atTop (nhds (∏ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    have h' : ∀ j, (∏ i ∈ insert a s, f i j) = f a j * ∏ i ∈ s, f i j :=
      fun j ↦ Finset.prod_insert ha
    simp_rw [h']
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private theorem abundancy_prime_pow_bounds_ub {q a : ℕ} (hq : q.Prime) :
    (1 : ℝ) ≤ (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) ∧
    (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) ≤ 1 + 1 / ((q : ℝ) - 1) ∧
    (1 ≤ a → (1 : ℝ) < (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ)) := by
  have hqa_pos : (0 : ℝ) < ((q ^ a : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hq.pos a)
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hq_sub_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hge_one : (1 : ℝ) ≤ (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) := by
    rw [one_le_div hqa_pos]
    have hle : q ^ a ≤ σ 1 (q ^ a) := by
      rw [sigma_one_prime_pow hq]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self a))
    exact_mod_cast hle
  have hle_ub : (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) ≤ 1 + 1 / ((q : ℝ) - 1) := by
    have hnat := one_add_pred_mul_sigma_one_prime_pow hq a
    have hreal : 1 + ((q : ℝ) - 1) * (σ 1 (q ^ a) : ℝ) = (q : ℝ) ^ (a + 1) := by
      have h1 : ((1 + (q - 1) * σ 1 (q ^ a) : ℕ) : ℝ) = ((q ^ (a + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hq.one_le, Nat.cast_one,
        Nat.cast_pow] at h1
      exact h1
    rw [Nat.cast_pow]
    have hqa_pos' : (0 : ℝ) < (q : ℝ) ^ a := by positivity
    rw [show 1 + 1 / ((q : ℝ) - 1) = (q : ℝ) / ((q : ℝ) - 1) by
      field_simp [hq_sub_pos.ne']; ring]
    rw [div_le_div_iff₀ hqa_pos' hq_sub_pos]
    rw [pow_succ] at hreal
    linarith
  have hgt_one : 1 ≤ a → (1 : ℝ) < (σ 1 (q ^ a) : ℝ) / ((q ^ a : ℕ) : ℝ) := by
    intro ha1
    rw [one_lt_div hqa_pos]
    have hlt : q ^ a < σ 1 (q ^ a) := by
      rw [sigma_one_prime_pow hq]
      have hsub : ({0, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        omega
      have hsum : ∑ i ∈ ({0, a} : Finset ℕ), q ^ i = 1 + q ^ a := by
        rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ a), pow_zero]
      have hle := Finset.sum_le_sum_of_subset (f := fun i ↦ q ^ i) hsub
      rw [hsum] at hle
      omega
    exact_mod_cast hlt
  exact ⟨hge_one, hle_ub, hgt_one⟩

private theorem tendsto_abundancy_prime_pow_one_ub (q a : ℕ → ℕ)
    (hq_pr : ∀ j, (q j).Prime) (hq_inf : Filter.Tendsto q Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun j ↦ (σ 1 ((q j) ^ (a j)) : ℝ) / (((q j) ^ (a j) : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  have hlower : ∀ j, (1 : ℝ) ≤ (σ 1 ((q j) ^ (a j)) : ℝ) / (((q j) ^ (a j) : ℕ) : ℝ) :=
    fun j ↦ (abundancy_prime_pow_bounds_ub (hq_pr j)).1
  have hupper : ∀ j, (σ 1 ((q j) ^ (a j)) : ℝ) / (((q j) ^ (a j) : ℕ) : ℝ) ≤
      1 + 1 / ((q j : ℝ) - 1) :=
    fun j ↦ (abundancy_prime_pow_bounds_ub (hq_pr j)).2.1
  have hqR_inf : Filter.Tendsto (fun j ↦ (q j : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hq_inf
  have hsub_inf : Filter.Tendsto (fun j ↦ (q j : ℝ) - 1) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_add hqR_inf tendsto_const_nhds
  have htop : Filter.Tendsto (fun j ↦ 1 + 1 / ((q j : ℝ) - 1)) Filter.atTop (nhds 1) := by
    have hcomp : Filter.Tendsto (fun j ↦ ((q j : ℝ) - 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsub_inf
    simpa only [one_div, add_zero] using tendsto_const_nhds.add hcomp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hlower hupper

private noncomputable def Ipp_ub (r e : ℕ) : ℝ :=
  (σ 1 (r ^ e) : ℝ) / ((r ^ e : ℕ) : ℝ)

private theorem partition_core_pure_ub {α : Type*} [DecidableEq α] (s : Finset α)
    (Q R : α → Prop) [DecidablePred Q] [DecidablePred R] :
    Disjoint (s.filter (fun x ↦ ¬ Q x) ∪ (s.filter Q).filter R)
      ((s.filter Q).filter (fun x ↦ ¬ R x)) ∧
    (s.filter (fun x ↦ ¬ Q x) ∪ (s.filter Q).filter R) ∪
      ((s.filter Q).filter (fun x ↦ ¬ R x)) = s := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxQ : Q x := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2).1).2
    have hxNR : ¬ R x := (Finset.mem_filter.mp hx2).2
    rcases Finset.mem_union.mp hx1 with hU | hM
    · exact (Finset.mem_filter.mp hU).2 hxQ
    · exact hxNR (Finset.mem_filter.mp hM).2
  · ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨⟨hx, _⟩, _⟩) | ⟨⟨hx, _⟩, _⟩) <;> exact hx
    · intro hx
      by_cases hQ : Q x
      · by_cases hR : R x
        · exact Or.inl (Or.inr ⟨⟨hx, hQ⟩, hR⟩)
        · exact Or.inr ⟨⟨hx, hQ⟩, hR⟩
      · exact Or.inl (Or.inl ⟨hx, hQ⟩)

private theorem two_eq_abundancy_partition_ub {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {H Dp : Finset ℕ}
    (hDisj : Disjoint H Dp) (hUnion : H ∪ Dp = P.m.primeFactors) :
    (2 : ℝ) = Ipp_ub P.p P.α *
      (∏ r ∈ H, Ipp_ub r (n.factorization r)) *
      (∏ r ∈ Dp, Ipp_ub r (n.factorization r)) := by
  have hn_pos : 0 < n := hperf.2
  have hσ_eq : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have h2_div : (2 : ℝ) = (σ 1 n : ℝ) / (n : ℝ) := by
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    rw [hσ_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ _ hnR]
  have hprod_all : (σ 1 n : ℝ) / (n : ℝ) =
      ∏ r ∈ n.primeFactors, Ipp_ub r (n.factorization r) := by
    unfold Ipp_ub
    rw [Finset.prod_div_distrib, ← Nat.cast_prod, ← Nat.cast_prod,
      ← sigma_one_eq_prod_primeFactors hn_pos.ne']
    congr 2
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn_pos.ne']
    rw [Finsupp.prod, Nat.support_factorization]
  obtain ⟨_, hpf, hp_not_m, _, hfact_p, _⟩ := params_structure_ub P
  rw [h2_div, hprod_all, hpf, Finset.prod_insert hp_not_m, hfact_p, ← hUnion,
    Finset.prod_union hDisj, mul_assoc]

private theorem tendsto_prod_pure_tail_one_ub {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ)
    (hk : 1 ≤ k) (p : ℕ → ℕ) (hp_inf : Filter.Tendsto p Filter.atTop Filter.atTop)
    (hp_ge5 : ∀ j, 5 ≤ p j) (Dp : ℕ → Finset ℕ) (af : ℕ → ℕ → ℕ)
    (hDp_q : ∀ j, ∀ r ∈ Dp j, r.Prime ∧ Odd r)
    (hDp_pure : ∀ j, ∀ r ∈ Dp j, ∀ u : ℕ, u.Prime → u ∣ psiPrimePow ℓ k r → u = p j) :
    Filter.Tendsto (fun j ↦ ∏ r ∈ Dp j, Ipp_ub r (af j r)) Filter.atTop (nhds 1) := by
  set θ : ℝ := (1 : ℝ) / (ℓ ^ k : ℝ)
  have hθ_pos : 0 < θ := one_div_pos.mpr (by exact_mod_cast pow_pos hℓ.pos k)
  let ρ : ℕ → ℝ := fun j ↦ ((p j : ℝ) ^ θ)⁻¹
  have hexp_eq : ∀ j, ∏ r ∈ Dp j, Ipp_ub r (af j r) =
      Real.exp (∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r))) := by
    intro j
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hpos : 0 < Ipp_ub r (af j r) :=
      lt_of_lt_of_le zero_lt_one (abundancy_prime_pow_bounds_ub (hDp_q j r hr).1).1
    exact (Real.exp_log hpos).symm
  have hlog_nonneg : ∀ j, 0 ≤ ∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r)) := fun j ↦
    Finset.sum_nonneg fun r hr ↦
      Real.log_nonneg (abundancy_prime_pow_bounds_ub (hDp_q j r hr).1).1
  have hlog_le : ∀ j, ∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r)) ≤ 4 * ρ j / (1 - ρ j) := by
    intro j
    have h1 : ∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r)) ≤
        ∑ r ∈ Dp j, (1 : ℝ) / ((r : ℝ) - 1) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hb := abundancy_prime_pow_bounds_ub (a := af j r) (hDp_q j r hr).1
      have hlog := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hb.1)
      change Real.log (Ipp_ub r (af j r)) ≤ 1 / ((r : ℝ) - 1)
      dsimp only [Ipp_ub] at hlog ⊢
      linarith
    exact le_trans h1 (sum_inv_pred_le_of_pure_psi_ub hℓ hℓ_odd hk (hp_ge5 j)
      (Dp j) (hDp_q j) (hDp_pure j))
  have hρ_zero : Filter.Tendsto ρ Filter.atTop (nhds 0) := by
    have hpR_inf : Filter.Tendsto (fun j ↦ (p j : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.comp hp_inf
    have hpθ_inf : Filter.Tendsto (fun j ↦ (p j : ℝ) ^ θ) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hθ_pos).comp hpR_inf
    exact tendsto_inv_atTop_zero.comp hpθ_inf
  have hbound_zero : Filter.Tendsto (fun j ↦ 4 * ρ j / (1 - ρ j)) Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun j ↦ 4 * ρ j) Filter.atTop (nhds (4 * 0)) :=
      hρ_zero.const_mul 4
    have hden : Filter.Tendsto (fun j ↦ 1 - ρ j) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hρ_zero
    have hdiv : Filter.Tendsto (fun j ↦ 4 * ρ j / (1 - ρ j)) Filter.atTop (nhds ((4 * 0) / (1 - 0))) :=
      hnum.div hden (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simpa only [mul_zero, sub_zero, zero_div] using hdiv
  have hlog_zero : Filter.Tendsto (fun j ↦ ∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r)))
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_zero hlog_nonneg hlog_le
  simp_rw [hexp_eq]
  have hexp_lim : Filter.Tendsto
      (fun j ↦ Real.exp (∑ r ∈ Dp j, Real.log (Ipp_ub r (af j r))))
      Filter.atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog_zero
  simpa only [Real.exp_zero] using hexp_lim

/-- **Exponential `D_pure^*` Tail Collapse — Finiteness of Euler Primes (Unbounded `P.α`)**:
for EVERY odd prime `ℓ`, `1 ≤ k`, exponent bound `E`, and exception count `k₀`, with the Euler
exponent `P.α` COMPLETELY UNBOUNDED, the set of Euler primes `P.p` occurring in odd perfect
numbers `n = P.p ^ P.α * P.m ^ 2` with `∀ q ∈ P.m.primeFactors, v_q(n) ≤ E` and at most `k₀`
primes in `P.m.primeFactors` failing `ℓ ^ k ∣ v_q(n) + 1` is **FINITE**. -/
theorem finite_euler_primes_of_bounded_exp_and_ell_pow {ℓ k E k₀ : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) (hk : 1 ≤ k) :
    {p : ℕ | ∃ (n : ℕ) (P : OddPerfectParams n),
      Odd n ∧ Nat.Perfect n ∧ P.p = p ∧
      (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) ∧
      (P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)).card ≤ k₀}.Finite := by
  classical
  set S : Set ℕ := {p : ℕ | ∃ (n : ℕ) (P : OddPerfectParams n),
    Odd n ∧ Nat.Perfect n ∧ P.p = p ∧
    (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) ∧
    (P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ n.factorization q + 1)).card ≤ k₀}
  set S₁ : Set ℕ := {p ∈ S | p = ℓ ∨ p % ℓ ^ k ≠ 1}
  set S₂ : Set ℕ := {p ∈ S | p ≠ ℓ ∧ p % ℓ ^ k = 1}
  have hS_sub : S ⊆ S₁ ∪ S₂ := by
    intro p hp
    by_cases h1 : p = ℓ ∨ p % ℓ ^ k ≠ 1
    · exact Or.inl ⟨hp, h1⟩
    · push Not at h1
      exact Or.inr ⟨hp, h1⟩
  have hS₁_fin : S₁.Finite := by
    set K₁ : ℕ := E * (E / k) + (E + 1) * k₀ + 1
    set T : Set ℕ := {n : ℕ | Odd n ∧ Nat.Perfect n ∧ omega n ≤ K₁}
    have hT_fin : T.Finite := dickson_odd_perfect_omega_le_finite K₁
    have hU_fin : (({ℓ} : Set ℕ) ∪ ⋃ n ∈ T, (n.primeFactors : Set ℕ)).Finite :=
      (Set.finite_singleton ℓ).union (hT_fin.biUnion fun n _ ↦ n.primeFactors.finite_toSet)
    refine hU_fin.subset fun p ⟨⟨n, P, hodd, hperf, hpeq, hE, hk₀⟩, hcond⟩ ↦ ?_
    rcases hcond with rfl | hmod
    · exact Or.inl rfl
    · by_cases hpℓ : p = ℓ
      · exact Or.inl hpℓ
      · right
        have homega_le : omega n ≤ K₁ :=
          (odd_perfect_omega_le_of_bounded_exp_and_ell_pow hodd hperf P hℓ hℓ_odd hk hE hk₀).1
            ⟨hpeq.symm ▸ hpℓ, hpeq.symm ▸ hmod⟩
        refine Set.mem_biUnion ⟨hodd, hperf, homega_le⟩ ?_
        rw [Finset.mem_coe, (params_structure_ub P).2.1, ← hpeq]
        exact Finset.mem_insert_self P.p P.m.primeFactors
  have hS₂_fin : S₂.Finite := by
    by_contra hinf
    have hS₂_inf : S₂.Infinite := hinf
    let p₀ : ℕ → ℕ := Nat.nth (· ∈ S₂)
    have hp₀_mono : StrictMono p₀ := Nat.nth_strictMono hS₂_inf
    have hp₀_mem : ∀ j, p₀ j ∈ S₂ := fun j ↦ Nat.nth_mem_of_infinite hS₂_inf j
    let n₀ : ℕ → ℕ := fun j ↦ Classical.choose (hp₀_mem j).1
    let P₀ : ∀ j, OddPerfectParams (n₀ j) := fun j ↦
      Classical.choose (Classical.choose_spec (hp₀_mem j).1)
    have hspec₀ : ∀ j, Odd (n₀ j) ∧ Nat.Perfect (n₀ j) ∧ (P₀ j).p = p₀ j ∧
        (∀ q ∈ (P₀ j).m.primeFactors, (n₀ j).factorization q ≤ E) ∧
        ((P₀ j).m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ (n₀ j).factorization q + 1)).card ≤ k₀ ∧
        p₀ j ≠ ℓ := fun j ↦ by
      have h := Classical.choose_spec (Classical.choose_spec (hp₀_mem j).1)
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, (hp₀_mem j).2.1⟩
    let D₀ : ℕ → Finset ℕ := fun j ↦
      (P₀ j).m.primeFactors.filter (fun q ↦ ℓ ^ k ∣ (n₀ j).factorization q + 1)
    let U₀ : ℕ → Finset ℕ := fun j ↦
      (P₀ j).m.primeFactors.filter (fun q ↦ ¬ ℓ ^ k ∣ (n₀ j).factorization q + 1)
    let D_mixed₀ : ℕ → Finset ℕ := fun j ↦
      (D₀ j).filter (fun q ↦ ∃ r : ℕ, r.Prime ∧ r ∣ psiPrimePow ℓ k q ∧ r ≠ p₀ j)
    let D_pure₀ : ℕ → Finset ℕ := fun j ↦
      (D₀ j).filter (fun q ↦ ¬ ∃ r : ℕ, r.Prime ∧ r ∣ psiPrimePow ℓ k q ∧ r ≠ p₀ j)
    let H₀ : ℕ → Finset ℕ := fun j ↦ U₀ j ∪ D_mixed₀ j
    set C_core : ℕ := k₀ + E * (E / k + k₀)
    have hH₀_part : ∀ j, Disjoint (H₀ j) (D_pure₀ j) ∧ H₀ j ∪ D_pure₀ j = (P₀ j).m.primeFactors :=
      fun j ↦ partition_core_pure_ub (P₀ j).m.primeFactors
        (fun q ↦ ℓ ^ k ∣ (n₀ j).factorization q + 1)
        (fun q ↦ ∃ r : ℕ, r.Prime ∧ r ∣ psiPrimePow ℓ k q ∧ r ≠ p₀ j)
    have hH₀_card : ∀ j, (H₀ j).card ≤ C_core := by
      intro j
      have hs := hspec₀ j
      have hD_mixed_wit : ∀ q ∈ D_mixed₀ j,
          ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ (P₀ j).p ∧ r % ℓ ^ k = 1 ∧
            r ∣ σ 1 (q ^ (n₀ j).factorization q) := by
        intro q hq
        have hqD := (Finset.mem_filter.mp hq).1
        obtain ⟨r, hr_pr, hr_psi, hr_ne⟩ := (Finset.mem_filter.mp hq).2
        have hqm := (Finset.mem_filter.mp hqD).1
        have hdvd := (Finset.mem_filter.mp hqD).2
        have hmod := (prime_dvd_psiPrimePow_mod_eq_one hℓ hℓ_odd hk hr_pr hr_psi).2
        have hℓk_ge3 : 3 ≤ ℓ ^ k := by
          have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
          calc
            3 ≤ ℓ := hℓ3
            _ = ℓ ^ 1 := (pow_one ℓ).symm
            _ ≤ ℓ ^ k := Nat.pow_le_pow_right hℓ.pos hk
        have hr_ne2 : r ≠ 2 := by
          intro hr2; rw [hr2, Nat.mod_eq_of_lt (by omega : 2 < ℓ ^ k)] at hmod; omega
        have hr_odd : Odd r := hr_pr.odd_of_ne_two hr_ne2
        have hr_dvd_σ : r ∣ σ 1 (q ^ (n₀ j).factorization q) := by
          have hk_le : k ≤ ((n₀ j).factorization q + 1).factorization ℓ :=
            (hℓ.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mp hdvd
          have h1 : psiPrimePow ℓ k q ∣ phiPrimePow ℓ k q := psiPrimePow_dvd_phiPrimePow hℓ
          have h2 : phiPrimePow ℓ k q ∣
              ∏ i ∈ Finset.Icc k (((n₀ j).factorization q + 1).factorization ℓ),
                phiPrimePow ℓ i q :=
            Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hk_le⟩)
          have h3 : ∏ i ∈ Finset.Icc k (((n₀ j).factorization q + 1).factorization ℓ),
              phiPrimePow ℓ i q ∣ σ 1 (q ^ (n₀ j).factorization q) := by
            rw [sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hqm)]
            exact phiPrimePow_prod_dvd_geom_sum hk (Nat.ordProj_dvd _ ℓ)
          exact dvd_trans hr_psi (dvd_trans h1 (dvd_trans h2 h3))
        exact ⟨r, hr_pr, hr_odd, hs.2.2.1.symm ▸ hr_ne, hmod, hr_dvd_σ⟩
      have hD_mixed_sub : D_mixed₀ j ⊆ (P₀ j).m.primeFactors := fun q hq ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have hM_le := card_filter_mod_pow_le_ub hs.2.1 (P₀ j) hℓ hℓ_odd hk
        (hs.2.2.1.symm ▸ hs.2.2.2.2.2) hs.2.2.2.1 Subset.rfl hs.2.2.2.2.1
      have hDm_le : (D_mixed₀ j).card ≤ E * (E / k + k₀) :=
        le_trans (card_le_of_non_euler_sigma_prime_ub hs.2.1 (P₀ j) hs.2.2.2.1
          hD_mixed_sub hD_mixed_wit) (Nat.mul_le_mul_left E hM_le)
      have hunion_le : (H₀ j).card ≤ (U₀ j).card + (D_mixed₀ j).card := Finset.card_union_le _ _
      have hU_le : (U₀ j).card ≤ k₀ := hs.2.2.2.2.1
      omega
    -- Pigeonhole on `(H₀ j).card ≤ C_core`.
    let cardFin : ℕ → Fin (C_core + 1) := fun j ↦ ⟨(H₀ j).card, Nat.lt_succ_of_le (hH₀_card j)⟩
    obtain ⟨cFin, hcInf⟩ := Finite.exists_infinite_fiber cardFin
    let c : ℕ := cFin.1
    have hCinf : {j : ℕ | (H₀ j).card = c}.Infinite := by
      have hset : {j : ℕ | (H₀ j).card = c} = cardFin ⁻¹' {cFin} := by
        ext j
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, Fin.ext_iff, cardFin, c]
      rw [hset]
      exact Set.infinite_coe_iff.mp hcInf
    let φ₀ : ℕ → ℕ := Nat.nth (fun j ↦ (H₀ j).card = c)
    have hφ₀_mono : StrictMono φ₀ := Nat.nth_strictMono hCinf
    have hH₁_card : ∀ j, (H₀ (φ₀ j)).card = c := fun j ↦ Nat.nth_mem_of_infinite hCinf j
    let e : ∀ j, Fin c ≃ H₀ (φ₀ j) := fun j ↦
      ((H₀ (φ₀ j)).equivFinOfCardEq (hH₁_card j)).symm
    let q₁ : ℕ → Fin c → ℕ := fun j i ↦ (e j i).1
    let a₁ : ℕ → Fin c → ℕ := fun j i ↦ (n₀ (φ₀ j)).factorization (q₁ j i)
    have hH₀_sub_m : ∀ j, H₀ j ⊆ (P₀ j).m.primeFactors := by
      intro j q hq
      rw [← (hH₀_part j).2]
      exact Finset.mem_union_left _ hq
    have ha₁_bdd : ∀ j i, a₁ j i ≤ E := fun j i ↦
      (hspec₀ (φ₀ j)).2.2.2.1 (q₁ j i) (hH₀_sub_m (φ₀ j) (e j i).2)
    obtain ⟨ψ, hψ_mono, hψ⟩ := exists_subseq_bounded_exp_ub q₁ a₁ ha₁_bdd c le_rfl
    let idx : ℕ → ℕ := fun j ↦ φ₀ (ψ j)
    have hidx_mono : StrictMono idx := hφ₀_mono.comp hψ_mono
    have hp_mono : StrictMono (fun j ↦ p₀ (idx j)) := hp₀_mono.comp hidx_mono
    have hp_inf : Filter.Tendsto (fun j ↦ p₀ (idx j)) Filter.atTop Filter.atTop :=
      hp_mono.tendsto_atTop
    have hp_pr : ∀ j, (p₀ (idx j)).Prime := fun j ↦ by
      rw [← (hspec₀ (idx j)).2.2.1]
      exact (P₀ (idx j)).hp_prime
    have hp_ge5 : ∀ j, 5 ≤ p₀ (idx j) := fun j ↦ by
      have h4 : (p₀ (idx j)) % 4 = 1 := by
        rw [← (hspec₀ (idx j)).2.2.1]; exact (P₀ (idx j)).hp4
      have h2 := (hp_pr j).two_le
      omega
    have hq_pr : ∀ j i, (q₁ (ψ j) i).Prime := fun j i ↦
      Nat.prime_of_mem_primeFactors (hH₀_sub_m (idx j) (e (ψ j) i).2)
    -- Partition `Fin c` into fixed coordinates `F` and diverging coordinates `G`.
    let isF : Fin c → Prop := fun i ↦ ∃ q₀ a₀, ∀ j, q₁ (ψ j) i = q₀ ∧ a₁ (ψ j) i = a₀
    let F : Finset (Fin c) := Finset.univ.filter isF
    let G : Finset (Fin c) := Finset.univ.filter (fun i ↦ ¬ isF i)
    have hG_inf : ∀ i ∈ G, Filter.Tendsto (fun j ↦ q₁ (ψ j) i) Filter.atTop Filter.atTop := by
      intro i hi
      exact (hψ i i.2).resolve_left (Finset.mem_filter.mp hi).2
    -- Exact factorization of `2 = I(n₀ (idx j))`.
    have htwo_eq : ∀ j, (2 : ℝ) =
        Ipp_ub (p₀ (idx j)) (P₀ (idx j)).α *
        (∏ i ∈ F, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i)) *
        (∏ i ∈ G, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i)) *
        (∏ r ∈ D_pure₀ (idx j), Ipp_ub r ((n₀ (idx j)).factorization r)) := by
      intro j
      have hbase := two_eq_abundancy_partition_ub (hspec₀ (idx j)).2.1 (P₀ (idx j))
        (hH₀_part (idx j)).1 (hH₀_part (idx j)).2
      rw [(hspec₀ (idx j)).2.2.1] at hbase
      have hprod_H : ∏ r ∈ H₀ (idx j), Ipp_ub r ((n₀ (idx j)).factorization r) =
          (∏ i ∈ F, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i)) *
          (∏ i ∈ G, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i)) := by
        rw [← Finset.prod_coe_sort (H₀ (idx j))]
        have heq1 : (∏ x : H₀ (idx j), Ipp_ub x.1 ((n₀ (idx j)).factorization x.1)) =
            ∏ i : Fin c, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i) :=
          (Fintype.prod_equiv (e (ψ j)) _ _ (fun _ ↦ rfl)).symm
        rw [heq1]
        exact (Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin c)))
          (p := isF) (f := fun i ↦ Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i))).symm
      rw [hbase, hprod_H]
      ring
    -- Limits of the four factors as `j → ∞`.
    have hlim_euler : Filter.Tendsto (fun j ↦ Ipp_ub (p₀ (idx j)) (P₀ (idx j)).α)
        Filter.atTop (nhds 1) :=
      tendsto_abundancy_prime_pow_one_ub (fun j ↦ p₀ (idx j)) (fun j ↦ (P₀ (idx j)).α) hp_pr hp_inf
    have hF_const : ∀ j, ∏ i ∈ F, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i) =
        ∏ i ∈ F, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i) := by
      intro j
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      obtain ⟨q₀, a₀, hqa⟩ := (Finset.mem_filter.mp hi).2
      rw [(hqa j).1, (hqa j).2, (hqa 0).1, (hqa 0).2]
    have hlim_F : Filter.Tendsto (fun j ↦ ∏ i ∈ F, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i))
        Filter.atTop (nhds (∏ i ∈ F, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i))) := by
      simp_rw [hF_const]
      exact tendsto_const_nhds
    have hlim_G : Filter.Tendsto (fun j ↦ ∏ i ∈ G, Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i))
        Filter.atTop (nhds 1) := by
      have h1 : ∏ _i ∈ G, (1 : ℝ) = 1 := Finset.prod_const_one
      rw [← h1]
      exact tendsto_finset_prod_real_ub G (fun i j ↦ Ipp_ub (q₁ (ψ j) i) (a₁ (ψ j) i)) (fun _ ↦ 1)
        fun i hi ↦ tendsto_abundancy_prime_pow_one_ub (fun j ↦ q₁ (ψ j) i) (fun j ↦ a₁ (ψ j) i)
          (fun j ↦ hq_pr j i) (hG_inf i hi)
    have hlim_Dp : Filter.Tendsto
        (fun j ↦ ∏ r ∈ D_pure₀ (idx j), Ipp_ub r ((n₀ (idx j)).factorization r))
        Filter.atTop (nhds 1) := by
      refine tendsto_prod_pure_tail_one_ub hℓ hℓ_odd hk (fun j ↦ p₀ (idx j)) hp_inf hp_ge5
        (fun j ↦ D_pure₀ (idx j)) (fun j r ↦ (n₀ (idx j)).factorization r) ?_ ?_
      · intro j r hr
        have hrm : r ∈ (P₀ (idx j)).m.primeFactors := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hpf := (params_structure_ub (P₀ (idx j))).2.1
        exact ⟨Nat.prime_of_mem_primeFactors hrm,
          odd_of_dvd_odd_ub (hspec₀ (idx j)).1
            (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hrm))⟩
      · intro j r hr u hu hdvd
        by_contra hne
        exact (Finset.mem_filter.mp hr).2 ⟨u, hu, hdvd, hne⟩
    -- Combine limits to get `∏ i ∈ F, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i) = 2`.
    have hlim_prod : Filter.Tendsto (fun _ : ℕ ↦ (2 : ℝ)) Filter.atTop
        (nhds (1 * (∏ i ∈ F, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i)) * 1 * 1)) := by
      have hmul := ((hlim_euler.mul hlim_F).mul hlim_G).mul hlim_Dp
      simpa only [← htwo_eq] using hmul
    have hF_eq_two : ∏ i ∈ F, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i) = 2 := by
      have h := tendsto_nhds_unique tendsto_const_nhds hlim_prod
      linarith
    -- Contradiction at `j = 0`: `2 = I(n₀ (idx 0)) ≥ I(p₀ (idx 0) ^ α) * 2 > 2`.
    have h0 := htwo_eq 0
    rw [hF_eq_two] at h0
    have hα0_ge1 : 1 ≤ (P₀ (idx 0)).α := by have := (P₀ (idx 0)).hα4; omega
    have hI_p0_gt1 : 1 < Ipp_ub (p₀ (idx 0)) (P₀ (idx 0)).α :=
      (abundancy_prime_pow_bounds_ub (hp_pr 0)).2.2 hα0_ge1
    have hI_G0_ge1 : 1 ≤ ∏ i ∈ G, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i) :=
      Finset.prod_induction (p := fun x : ℝ ↦ 1 ≤ x) _
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun i _ ↦ (abundancy_prime_pow_bounds_ub (hq_pr 0 i)).1
    have hI_Dp0_ge1 : 1 ≤ ∏ r ∈ D_pure₀ (idx 0), Ipp_ub r ((n₀ (idx 0)).factorization r) :=
      Finset.prod_induction (p := fun x : ℝ ↦ 1 ≤ x) _
        (fun _ _ ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb) le_rfl
        fun r hr ↦ (abundancy_prime_pow_bounds_ub
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1)).1
    have hprod_ge : Ipp_ub (p₀ (idx 0)) (P₀ (idx 0)).α * 2 ≤
        Ipp_ub (p₀ (idx 0)) (P₀ (idx 0)).α * 2 * (∏ i ∈ G, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i)) *
          (∏ r ∈ D_pure₀ (idx 0), Ipp_ub r ((n₀ (idx 0)).factorization r)) := by
      have h1 : 0 ≤ Ipp_ub (p₀ (idx 0)) (P₀ (idx 0)).α * 2 := by linarith
      have h2 : 1 ≤ (∏ i ∈ G, Ipp_ub (q₁ (ψ 0) i) (a₁ (ψ 0) i)) *
          (∏ r ∈ D_pure₀ (idx 0), Ipp_ub r ((n₀ (idx 0)).factorization r)) :=
        one_le_mul_of_one_le_of_one_le hI_G0_ge1 hI_Dp0_ge1
      nlinarith
    linarith
  exact (hS₁_fin.union hS₂_fin).subset hS_sub

/-! ### Block 5 — Headline Master Theorems & Descartes Anti-Spoof Filter -/

/-- **Unconditional finiteness for bounded-exponent OPNs with two distinct prime divisors
of `v_q(n) + 1`** (all `P.p`, unbounded `P.α`, allowing up to `k₀` exceptional primes). -/
theorem finite_odd_perfect_of_bounded_exp_mul_two_primes {ℓ₁ ℓ₂ E k₀ : ℕ}
    (hℓ₁ : ℓ₁.Prime) (hℓ₁_odd : Odd ℓ₁)
    (hℓ₂ : ℓ₂.Prime) (hℓ₂_odd : Odd ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) ∧
      (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))).card ≤ k₀}.Finite := by
  refine (dickson_odd_perfect_omega_le_finite (1 + k₀ + E * (E + k₀))).subset ?_
  rintro n ⟨hodd, hperf, P, hE, hk₀⟩
  exact ⟨hodd, hperf,
    (odd_perfect_omega_le_of_bounded_exp_mul_two_primes hodd hperf P
      hℓ₁ hℓ₁_odd hℓ₂ hℓ₂_odd hne hE hk₀).1⟩

/-- **Unconditional finiteness for bounded prime-power exponents `v_q(n) + 1 = ℓ ^ r_q` (`r_q ≥ 2`)**
(all `P.p`, unbounded `P.α`, both `ℓ ≡ 1` and `ℓ ≡ 3 (mod 4)`). -/
theorem finite_odd_perfect_of_bounded_all_prime_pow_ge2 {ℓ E : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E ∧
        ∃ r : ℕ, 2 ≤ r ∧ 2 * P.m.factorization q + 1 = ℓ ^ r)}.Finite := by
  set K : ℕ := 1 + 0 + E * (E / 1 + 0) + E * (E / 2 + 0)
  refine (dickson_odd_perfect_omega_le_finite K).subset ?_
  rintro n ⟨hodd, hperf, P, hall⟩
  have hpow1 : ∀ q ∈ P.m.primeFactors, ∃ r : ℕ, 1 ≤ r ∧ 2 * P.m.factorization q + 1 = ℓ ^ r := by
    intro q hq
    obtain ⟨r, hr2, hreq⟩ := (hall q hq).2
    exact ⟨r, by omega, hreq⟩
  have hp_ne_ℓ : P.p ≠ ℓ := no_odd_perfect_all_prime_pow_euler_eq_ell hodd hperf P hℓ hpow1
  obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
  have hk₀ : (P.m.primeFactors.filter
      (fun q ↦ ¬ (ℓ ^ 1 ∣ n.factorization q + 1 ∧ ℓ ^ 2 ∣ n.factorization q + 1))).card ≤ 0 := by
    have hempty : P.m.primeFactors.filter
        (fun q ↦ ¬ (ℓ ^ 1 ∣ n.factorization q + 1 ∧ ℓ ^ 2 ∣ n.factorization q + 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro q hq hnot
      obtain ⟨r, hr2, hreq⟩ := (hall q hq).2
      have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
      have hfq : n.factorization q + 1 = ℓ ^ r := by rw [hfact_ne q hqp]; exact hreq
      exact hnot ⟨hfq ▸ pow_dvd_pow ℓ (by omega : 1 ≤ r), hfq ▸ pow_dvd_pow ℓ hr2⟩
    rw [hempty, Finset.card_empty]
  have hne : ℓ ^ 1 ≠ ℓ ^ 2 := by
    have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; have := Nat.odd_iff.mp hℓ_odd; omega
    have hlt : ℓ ^ 1 < ℓ ^ 2 := by rw [pow_one, sq]; nlinarith
    omega
  exact ⟨hodd, hperf, odd_perfect_omega_le_of_bounded_exp_two_prime_pows hodd hperf P
    hℓ hℓ_odd (by decide) hℓ hℓ_odd (by decide) hne hp_ne_ℓ hp_ne_ℓ
    (fun q hq ↦ (hall q hq).1) hk₀⟩

/-- **Unconditional prime-power tower finiteness (`2 ≤ r ≤ R`, pure Mathlib)**:
for EVERY odd prime `ℓ` (both `ℓ ≡ 1` and `ℓ ≡ 3 (mod 4)`) and EVERY `R : ℕ`, the set of
odd perfect numbers `n = p ^ α * m ^ 2` whose non-Euler prime exponents all satisfy
`2 * v_q(m) + 1 = ℓ ^ r` for some `2 ≤ r ≤ R` (with `p` and `α` completely unbounded) is **FINITE**. -/
theorem finite_odd_perfect_prime_power_tower_pure_mathlib {ℓ R : ℕ}
    (hℓ : ℓ.Prime) (hℓ_odd : Odd ℓ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, ∃ r : ℕ, 2 ≤ r ∧ r ≤ R ∧
        2 * P.m.factorization q + 1 = ℓ ^ r}.Finite := by
  refine (finite_odd_perfect_of_bounded_all_prime_pow_ge2 (E := ℓ ^ R) hℓ hℓ_odd).subset ?_
  rintro n ⟨hodd, hperf, P, hall⟩
  obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
  refine ⟨hodd, hperf, P, fun q hq ↦ ?_⟩
  obtain ⟨r, hr2, hrR, hreq⟩ := hall q hq
  have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
  have hle : ℓ ^ r ≤ ℓ ^ R := Nat.pow_le_pow_right hℓ.pos hrR
  exact ⟨by rw [hfact_ne q hqp]; omega, r, hr2, hreq⟩

private theorem primeFactors_radical_eq_ub {m : ℕ} (hm0 : m ≠ 0) :
    (radical m).primeFactors = m.primeFactors := by
  have hrad_ne0 : radical m ≠ 0 := (radical_dvd_self hm0).2.ne'
  ext r
  simp only [Nat.mem_primeFactors, hrad_ne0, hm0, ne_eq, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hr, hr_rad⟩
    unfold radical at hr_rad
    obtain ⟨p, hp_mem, hr_dvd_p⟩ := prime_dvd_finset_prod_exists_ub m.primeFactors id hr hr_rad
    have hreq : r = p :=
      (Nat.prime_dvd_prime_iff_eq hr (Nat.prime_of_mem_primeFactors hp_mem)).mp hr_dvd_p
    exact ⟨hr, hreq ▸ Nat.dvd_of_mem_primeFactors hp_mem⟩
  · rintro ⟨hr, hr_m⟩
    refine ⟨hr, ?_⟩
    unfold radical
    exact Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr, hr_m, hm0⟩)

/-- **Unconditional same-radical composite exponent finiteness (ALL odd radicals `R₀`, pure Mathlib)**:
for ANY finite set `S : Finset ℕ` of positive integers whose shifted values `2 * e + 1` are all
composite and share the same radical `R₀` (covering BOTH `ℓ ≡ 1` and `ℓ ≡ 3 (mod 4)`), the set of
odd perfect numbers `n = p ^ α * m ^ 2` with `∀ q ∈ m.primeFactors, v_q(m) ∈ S` (with `p` and `α`
completely unbounded) is **FINITE**. -/
theorem finite_odd_perfect_same_radical_composite_pure_mathlib {S : Finset ℕ} {R₀ : ℕ}
    (hS : ∀ e ∈ S, 1 ≤ e ∧ ¬ (2 * e + 1).Prime ∧ radical (2 * e + 1) = R₀) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, P.m.factorization q ∈ S}.Finite := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · refine (dickson_odd_perfect_omega_le_finite 1).subset ?_
    rintro n ⟨hodd, hperf, P, hall⟩
    have hm_empty : P.m.primeFactors = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      exact Finset.notMem_empty _ (hall q hq)
    have homega := (params_structure_ub P).2.2.2.1
    rw [hm_empty, Finset.card_empty] at homega
    exact ⟨hodd, hperf, by omega⟩
  · obtain ⟨he₀_ge1, he₀_not_pr, hrad_e₀⟩ := hS e₀ he₀
    set E : ℕ := S.sup (fun e ↦ 2 * e)
    have hpf_eq : ∀ e ∈ S, (2 * e + 1).primeFactors = (2 * e₀ + 1).primeFactors := by
      intro e he
      rw [← primeFactors_radical_eq_ub (by omega : 2 * e + 1 ≠ 0), (hS e he).2.2,
        ← hrad_e₀, primeFactors_radical_eq_ub (by omega : 2 * e₀ + 1 ≠ 0)]
    have hodd_m : Odd (2 * e₀ + 1) := ⟨e₀, rfl⟩
    set ℓ : ℕ := (2 * e₀ + 1).minFac
    have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_dvd₀ : ℓ ∣ 2 * e₀ + 1 := Nat.minFac_dvd (2 * e₀ + 1)
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_ub hodd_m hℓ_dvd₀
    have hℓ_mem₀ : ℓ ∈ (2 * e₀ + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hℓ_pr, hℓ_dvd₀, by omega⟩
    by_cases htwo : ∃ ℓ₂ ∈ (2 * e₀ + 1).primeFactors, ℓ₂ ≠ ℓ
    · obtain ⟨ℓ₂, hℓ₂_mem₀, hℓ₂_ne⟩ := htwo
      have hℓ₂_pr : ℓ₂.Prime := Nat.prime_of_mem_primeFactors hℓ₂_mem₀
      have hℓ₂_odd : Odd ℓ₂ := odd_of_dvd_odd_ub hodd_m (Nat.dvd_of_mem_primeFactors hℓ₂_mem₀)
      refine (finite_odd_perfect_of_bounded_exp_mul_two_primes (E := E) (k₀ := 0)
        hℓ_pr hℓ_odd hℓ₂_pr hℓ₂_odd hℓ₂_ne.symm).subset ?_
      rintro n ⟨hodd, hperf, P, hall⟩
      obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
      refine ⟨hodd, hperf, P, ?_, ?_⟩
      · intro q hq
        have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
        rw [hfact_ne q hqp]
        exact Finset.le_sup (f := fun e ↦ 2 * e) (hall q hq)
      · have hempty : P.m.primeFactors.filter (fun q ↦ ¬ (ℓ * ℓ₂ ∣ n.factorization q + 1)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro q hq hnot
          have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
          have hmemS := hall q hq
          have hℓ_dvd : ℓ ∣ 2 * P.m.factorization q + 1 :=
            Nat.dvd_of_mem_primeFactors (by rw [hpf_eq _ hmemS]; exact hℓ_mem₀)
          have hℓ₂_dvd : ℓ₂ ∣ 2 * P.m.factorization q + 1 :=
            Nat.dvd_of_mem_primeFactors (by rw [hpf_eq _ hmemS]; exact hℓ₂_mem₀)
          have hmul := ((Nat.coprime_primes hℓ_pr hℓ₂_pr).mpr hℓ₂_ne.symm).mul_dvd_of_dvd_of_dvd
            hℓ_dvd hℓ₂_dvd
          exact hnot (by rw [hfact_ne q hqp]; exact hmul)
        rw [hempty, Finset.card_empty]
    · push Not at htwo
      refine (finite_odd_perfect_of_bounded_all_prime_pow_ge2 (E := E) hℓ_pr hℓ_odd).subset ?_
      rintro n ⟨hodd, hperf, P, hall⟩
      obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
      refine ⟨hodd, hperf, P, fun q hq ↦ ?_⟩
      have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
      have hmemS := hall q hq
      obtain ⟨he_ge1, he_not_pr, _⟩ := hS _ hmemS
      have hpow_eq : 2 * P.m.factorization q + 1 =
          ℓ ^ (2 * P.m.factorization q + 1).factorization ℓ := by
        refine eq_prime_pow_factorization_of_prime_dvd_eq_ub (by omega) fun r hr hr_dvd ↦ ?_
        have hrmem : r ∈ (2 * P.m.factorization q + 1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hr, hr_dvd, by omega⟩
        exact htwo r (by rw [← hpf_eq _ hmemS]; exact hrmem)
      set r : ℕ := (2 * P.m.factorization q + 1).factorization ℓ
      have hr_ge2 : 2 ≤ r := by
        by_contra hlt
        have hcases : r = 0 ∨ r = 1 := by omega
        rcases hcases with hr0 | hr1
        · rw [hr0, pow_zero] at hpow_eq; omega
        · rw [hr1, pow_one] at hpow_eq; exact he_not_pr (hpow_eq ▸ hℓ_pr)
      refine ⟨?_, r, hr_ge2, hpow_eq⟩
      rw [hfact_ne q hqp]
      exact Finset.le_sup (f := fun e ↦ 2 * e) hmemS

/-- **Same-radical mod-3 composite corollary** (specialization of
`finite_odd_perfect_same_radical_composite_pure_mathlib` to `∀ ℓ ∈ R₀.primeFactors, ℓ % 4 = 3`). -/
theorem finite_odd_perfect_same_radical_mod3_composite_pure_mathlib {S : Finset ℕ} {R₀ : ℕ}
    (_hR₀ : ∀ ℓ ∈ R₀.primeFactors, ℓ % 4 = 3)
    (hS : ∀ e ∈ S, 1 ≤ e ∧ ¬ (2 * e + 1).Prime ∧ radical (2 * e + 1) = R₀) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      ∀ q ∈ P.m.primeFactors, P.m.factorization q ∈ S}.Finite :=
  finite_odd_perfect_same_radical_composite_pure_mathlib hS

/-- **[LANDMARK THEOREM — Unconditional Pure-Mathlib Finiteness for ALL Composite `2e + 1`]**:
For EVERY `e ≥ 1` such that `2 * e + 1` is NOT prime — covering 100% of ALL composite `2e + 1`,
including BOTH products of distinct odd primes AND ALL odd prime powers `ℓ ^ r` with `r ≥ 2`
(for BOTH `ℓ ≡ 1` and `ℓ ≡ 3 (mod 4)`) — the set of odd perfect numbers `n = p ^ α * m ^ 2`
with uniform square exponent `∀ q ∈ m.primeFactors, v_q(m) = e` (with `p` and `α` completely
unbounded) is **FINITE**. -/
theorem uniform_opn_finiteness_all_composite_and_prime_pow_ge2 {e : ℕ}
    (he : 1 ≤ e) (hnot_prime : ¬ (2 * e + 1).Prime) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      ∃ (P : OddPerfectParams n), ∀ q ∈ P.m.primeFactors, P.m.factorization q = e}.Finite := by
  have hodd_m : Odd (2 * e + 1) := ⟨e, rfl⟩
  set ℓ : ℕ := (2 * e + 1).minFac
  have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ 2 * e + 1 := Nat.minFac_dvd (2 * e + 1)
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_ub hodd_m hℓ_dvd
  by_cases htwo : ∃ ℓ₂ ∈ (2 * e + 1).primeFactors, ℓ₂ ≠ ℓ
  · obtain ⟨ℓ₂, hℓ₂_mem, hℓ₂_ne⟩ := htwo
    have hℓ₂_pr : ℓ₂.Prime := Nat.prime_of_mem_primeFactors hℓ₂_mem
    have hℓ₂_dvd : ℓ₂ ∣ 2 * e + 1 := Nat.dvd_of_mem_primeFactors hℓ₂_mem
    have hℓ₂_odd : Odd ℓ₂ := odd_of_dvd_odd_ub hodd_m hℓ₂_dvd
    have hmul_dvd : ℓ * ℓ₂ ∣ 2 * e + 1 :=
      ((Nat.coprime_primes hℓ_pr hℓ₂_pr).mpr hℓ₂_ne.symm).mul_dvd_of_dvd_of_dvd hℓ_dvd hℓ₂_dvd
    refine (finite_odd_perfect_of_bounded_exp_mul_two_primes (E := 2 * e) (k₀ := 0)
      hℓ_pr hℓ_odd hℓ₂_pr hℓ₂_odd hℓ₂_ne.symm).subset ?_
    rintro n ⟨hodd, hperf, P, hunif⟩
    obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
    refine ⟨hodd, hperf, P, ?_, ?_⟩
    · intro q hq
      have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
      rw [hfact_ne q hqp, hunif q hq]
    · have hempty : P.m.primeFactors.filter (fun q ↦ ¬ (ℓ * ℓ₂ ∣ n.factorization q + 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hnot
        have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
        exact hnot (by rw [hfact_ne q hqp, hunif q hq]; exact hmul_dvd)
      rw [hempty, Finset.card_empty]
  · push Not at htwo
    have hpow_eq : 2 * e + 1 = ℓ ^ (2 * e + 1).factorization ℓ := by
      refine eq_prime_pow_factorization_of_prime_dvd_eq_ub (by omega) fun r hr hr_dvd ↦ ?_
      exact htwo r (Nat.mem_primeFactors.mpr ⟨hr, hr_dvd, by omega⟩)
    set r : ℕ := (2 * e + 1).factorization ℓ
    have hr_ge2 : 2 ≤ r := by
      by_contra hlt
      have hcases : r = 0 ∨ r = 1 := by omega
      rcases hcases with hr0 | hr1
      · rw [hr0, pow_zero] at hpow_eq; omega
      · rw [hr1, pow_one] at hpow_eq; exact hnot_prime (hpow_eq ▸ hℓ_pr)
    refine (finite_odd_perfect_of_bounded_all_prime_pow_ge2 (E := 2 * e) hℓ_pr hℓ_odd).subset ?_
    rintro n ⟨hodd, hperf, P, hunif⟩
    obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
    refine ⟨hodd, hperf, P, fun q hq ↦ ?_⟩
    have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
    exact ⟨by rw [hfact_ne q hqp, hunif q hq], r, hr_ge2, by rw [hunif q hq]; exact hpow_eq⟩

/-- **Unconditional bounded-`α` finiteness for ALL uniform exponents `e ≥ 1`** (including
prime `2 * e + 1`). -/
theorem uniform_opn_finiteness_bounded_alpha {e A : ℕ} (he : 1 ≤ e) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧
      ∃ (P : OddPerfectParams n), P.α ≤ A ∧
        ∀ q ∈ P.m.primeFactors, P.m.factorization q = e}.Finite := by
  have hodd_m : Odd (2 * e + 1) := ⟨e, rfl⟩
  set ℓ : ℕ := (2 * e + 1).minFac
  have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
  have hℓ_dvd : ℓ ∣ 2 * e + 1 := Nat.minFac_dvd (2 * e + 1)
  have hℓ_odd : Odd ℓ := odd_of_dvd_odd_ub hodd_m hℓ_dvd
  set K : ℕ := max (A + (2 * e) * (2 * e / 1) + 1) ((2 * e) * (A / 1) + 1)
  refine (dickson_odd_perfect_omega_le_finite K).subset ?_
  rintro n ⟨hodd, hperf, P, hαA, hunif⟩
  obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
  have hQ : ∀ q ∈ P.m.primeFactors, n.factorization q = 2 * e := fun q hq ↦ by
    have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
    rw [hfact_ne q hqp, hunif q hq]
  have hle := (odd_perfect_uniform_Q_regular_omega_le hodd hperf P hQ hℓ_pr hℓ_odd le_rfl
    (by simpa [pow_one] using hℓ_dvd)).1
  have hK : max (P.α + 2 * e * (2 * e / 1) + 1) (2 * e * (P.α / 1) + 1) ≤ K := by
    apply max_le
    · exact le_trans (by omega) (le_max_left _ _)
    · have hmul : 2 * e * (P.α / 1) ≤ 2 * e * (A / 1) :=
        Nat.mul_le_mul_left (2 * e) (Nat.div_le_div_right hαA)
      exact le_trans (by omega) (le_max_right _ _)
  exact ⟨hodd, hperf, le_trans hle hK⟩

/-- **[MASTER SYNTHESIS — All Uniform Exponents `e ≥ 1` in 100% Pure Mathlib]**:
For EVERY `e ≥ 1`:
1. If `2 * e + 1 = ℓ ^ r` (`ℓ` prime, `r ≥ 1`), then unconditionally `P.p ≠ ℓ` (Block 2);
2. If `¬ (2 * e + 1).Prime` (ALL composite `2e + 1`, including ALL prime powers `ℓ ^ r`, `r ≥ 2`),
   the set of uniform-`e` OPNs is FINITE with `P.p` and `P.α` completely unbounded (Blocks 1–3);
3. For EVERY `A : ℕ` (including prime `2e + 1`), the set of uniform-`e` OPNs with `P.α ≤ A`
   is FINITE;
4. For EVERY `e ≥ 1` (including prime `2e + 1`, with `P.α` completely unbounded), the set of
   occurring Euler primes `P.p` is FINITE (Block 4). -/
theorem uniform_opn_all_e_master_pure_mathlib {e : ℕ} (he : 1 ≤ e) :
    (∀ ℓ r : ℕ, ℓ.Prime → 1 ≤ r → 2 * e + 1 = ℓ ^ r →
      ∀ (n : ℕ) (P : OddPerfectParams n), Odd n → Nat.Perfect n →
        (∀ q ∈ P.m.primeFactors, P.m.factorization q = e) → P.p ≠ ℓ) ∧
    (¬ (2 * e + 1).Prime →
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        ∃ (P : OddPerfectParams n), ∀ q ∈ P.m.primeFactors, P.m.factorization q = e}.Finite) ∧
    (∀ A : ℕ,
      {n : ℕ | Odd n ∧ Nat.Perfect n ∧
        ∃ (P : OddPerfectParams n), P.α ≤ A ∧
          ∀ q ∈ P.m.primeFactors, P.m.factorization q = e}.Finite) ∧
    {p : ℕ | ∃ (n : ℕ) (P : OddPerfectParams n),
      Odd n ∧ Nat.Perfect n ∧ P.p = p ∧
      ∀ q ∈ P.m.primeFactors, P.m.factorization q = e}.Finite := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ℓ r hℓ hr hpow n P hodd hperf hunif
    exact no_odd_perfect_uniform_prime_pow_euler_eq_ell hodd hperf P hℓ hr
      (fun q hq ↦ by rw [hunif q hq]; exact hpow)
  · exact uniform_opn_finiteness_all_composite_and_prime_pow_ge2 he
  · intro A
    exact uniform_opn_finiteness_bounded_alpha he
  · have hodd_m : Odd (2 * e + 1) := ⟨e, rfl⟩
    set ℓ : ℕ := (2 * e + 1).minFac
    have hℓ_pr : ℓ.Prime := Nat.minFac_prime (by omega)
    have hℓ_dvd : ℓ ∣ 2 * e + 1 := Nat.minFac_dvd (2 * e + 1)
    have hℓ_odd : Odd ℓ := odd_of_dvd_odd_ub hodd_m hℓ_dvd
    refine (finite_euler_primes_of_bounded_exp_and_ell_pow (E := 2 * e) (k₀ := 0)
      hℓ_pr hℓ_odd le_rfl).subset ?_
    rintro p ⟨n, P, hodd, hperf, hpeq, hunif⟩
    obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ub P
    refine ⟨n, P, hodd, hperf, hpeq, ?_, ?_⟩
    · intro q hq
      have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
      rw [hfact_ne q hqp, hunif q hq]
    · have hempty : P.m.primeFactors.filter (fun q ↦ ¬ ℓ ^ 1 ∣ n.factorization q + 1) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq hnot
        have hqp : q ≠ P.p := fun h ↦ hp_not_m (h ▸ hq)
        rw [hfact_ne q hqp, hunif q hq, pow_one] at hnot
        exact hnot hℓ_dvd
      rw [hempty, Finset.card_empty]

/-- **Anti-spoof & sharpness certification on Descartes' spoof `D = 198585576189`**:
`D = 61 ^ 1 * (3 * 7 * 11 * 13 * 19) ^ 2` has uniform square exponent `e = 1` (`2 * 1 + 1 = 3`,
prime, demonstrating sharpness of the composite hypothesis), satisfies `61 % 4 = 1`, `61 % 3 = 1`,
violates the `ℓ = 3` Valuation Cap (`v_3(D) = 2 < 3 = #{7, 13, 19}`), and fails `Nat.Perfect D`. -/
theorem descartesSpoof_uniform_bounded_exp_filter :
    let D := (spoofValue descartesSpoof).natAbs
    D = 61 ^ 1 * (3 * 7 * 11 * 13 * 19) ^ 2 ∧
    (∀ q ∈ ({3, 7, 11, 13, 19} : Finset ℕ), D.factorization q = 2 ∧ 2 * 1 + 1 = 3) ∧
    Nat.Prime 3 ∧
    D.factorization 61 = 1 ∧ 61 % 4 = 1 ∧ 61 % 3 = 1 ∧
    D.factorization 3 = 2 ∧
    (∀ q ∈ ({7, 13, 19} : Finset ℕ),
      q ∈ D.primeFactors ∧ q % 3 = 1 ∧ 3 ∣ D.factorization q + 1) ∧
    ¬ Nat.Perfect D := by
  dsimp only
  have hD : (spoofValue descartesSpoof).natAbs = 198585576189 := by
    unfold descartesSpoof spoofValue; norm_num
  have hfact_pow : ∀ {p k r : ℕ}, p.Prime → ¬ (p ∣ r) → r ≠ 0 →
      (p ^ k * r).factorization p = k := by
    intro p k r hp hndvd hr0
    rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hr0, add_apply,
      hp.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
  have hppcc := descartesSpoof_prime_pow_conservation_filter.1
  have hnot_perf : ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs :=
    descartesSpoof_true_radical_eq_and_not_perfect.2
  refine ⟨by rw [hD]; norm_num, ?_, Nat.prime_three, ?_, by decide, by decide,
    hppcc.1, hppcc.2, hnot_perf⟩
  · intro q hq
    rw [hD]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by rw [show (198585576189 : ℕ) = 3 ^ 2 * 22065064021 by norm_num]
                exact hfact_pow Nat.prime_three (by norm_num) (by norm_num), rfl⟩
    · exact ⟨by rw [show (198585576189 : ℕ) = 7 ^ 2 * 4052766861 by norm_num]
                exact hfact_pow (by norm_num) (by norm_num) (by norm_num), rfl⟩
    · exact ⟨by rw [show (198585576189 : ℕ) = 11 ^ 2 * 1641203109 by norm_num]
                exact hfact_pow (by norm_num) (by norm_num) (by norm_num), rfl⟩
    · exact ⟨by rw [show (198585576189 : ℕ) = 13 ^ 2 * 1175062581 by norm_num]
                exact hfact_pow (by norm_num) (by norm_num) (by norm_num), rfl⟩
    · exact ⟨by rw [show (198585576189 : ℕ) = 19 ^ 2 * 550098549 by norm_num]
                exact hfact_pow (by norm_num) (by norm_num) (by norm_num), rfl⟩
  · rw [hD, show (198585576189 : ℕ) = 61 ^ 1 * 3255501249 by norm_num]
    exact hfact_pow (by norm_num) (by norm_num) (by norm_num)

end Strategy.Proofs
