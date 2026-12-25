module

public import Strategy.Proofs.MultiEllSmoothBarrier
public import Strategy.Proofs.EulerPrimePivotPack
import Mathlib.Tactic.NormNum.Prime

/-!
# Corollaries of the multi-`ℓ` smooth barrier

* `factorization_sigma_eq_zero_of_freePart_eq_one` (B2): a prime `r` of the avoid-set receives no
  valuation from a component `q` whose `a_q + 1` is `PS`-smooth.
* `avoidSet_primes_dvd_euler_form` (C): every `r ∈ avoidSet` divides `σ(p^{b_p-1})/2` or some
  `σ(q^{b_q-1})` with `b_q ≠ 1`, `q ≠ p`, `q ≠ r`.
* `partPow_avoidSet_dvd_half_succ` (B1): for `α = 1` and all `q ≠ p` smooth,
  `∏_{r ∈ avoidSet} r^{a_r} ∣ (p+1)/2`.
* `pivot_not_mem_avoidSet` (B1): under the same smoothness hypothesis the unique `α = 1` pivot
  `q*` (with `p ∣ σ(q*^{a*})`) is **not** in the avoid-set.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped sigma

/-! ### (B2) -/

/-- If the `PS`-free part of `a + 1` is `1`, the avoid-set prime `r` has `v_r σ(q^a) = 0`. -/
theorem factorization_sigma_eq_zero_of_freePart_eq_one {PS : Finset ℕ}
    (hPS : ∀ ℓ ∈ PS, ℓ.Prime) {r q a : ℕ} (hr : r.Prime) (hrP : r ∉ PS)
    (hrav : ∀ ℓ ∈ PS, r % ℓ ≠ 1) (hq : q.Prime) (hfree : freePart PS (a + 1) = 1) :
    (σ 1 (q ^ a)).factorization r = 0 := by
  rw [factorization_sigma_eq_freePart hPS hr hrP hrav hq, hfree]
  simp

theorem not_dvd_sigma_of_freePart_eq_one {PS : Finset ℕ}
    (hPS : ∀ ℓ ∈ PS, ℓ.Prime) {r q a : ℕ} (hr : r.Prime) (hrP : r ∉ PS)
    (hrav : ∀ ℓ ∈ PS, r % ℓ ≠ 1) (hq : q.Prime) (hfree : freePart PS (a + 1) = 1) :
    ¬ r ∣ σ 1 (q ^ a) := fun h => by
  have h0 := factorization_sigma_eq_zero_of_freePart_eq_one hPS hr hrP hrav hq hfree
  have h1 := (hr.dvd_iff_one_le_factorization (sigma_prime_pow_pos hq a).ne').mp h
  omega

/-! ### Euler form helpers -/

theorem freePart_two {PS : Finset ℕ} (h2 : 2 ∉ PS) : freePart PS 2 = 2 := by
  unfold freePart
  rw [Nat.Prime.primeFactors Nat.prime_two]
  simp only [Finset.filter_singleton, h2, not_false_eq_true, ite_true, Finset.prod_singleton,
    Nat.prime_two.factorization_self, pow_one]

theorem sigma_prime_pow_one {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 1) = p + 1 := by
  rw [Assumptions.Proofs.sigma_one_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

theorem sigma_prime_pow_zero {q : ℕ} : σ 1 (q ^ 0) = 1 := by simp

/-- Euler form for `α = 1`, restricted to components with non-trivial free part. -/
theorem partPow_avoidSet_dvd_alpha_one {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) (h2 : 2 ∉ PS)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα : P.α = 1) :
    partPow n (avoidSet PS n) ∣ ((P.p + 1) / 2) *
      ∏ q ∈ (n.primeFactors.erase P.p).filter
          (fun q => freePart PS (n.factorization q + 1) ≠ 1),
        σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1)) := by
  have h := partPow_avoidSet_dvd_euler_form hPS h2 hodd hperf P
  rw [hα, freePart_two h2, show 2 - 1 = 1 from rfl, sigma_prime_pow_one P.hp_prime] at h
  rw [Finset.prod_filter_of_ne]
  · exact h
  · intro q _ hne hfree
    exact hne (by rw [hfree]; simp)

/-- **Cor B1 (first half).** `α = 1` and every `q ≠ p` has `PS`-smooth `a_q + 1`:
`∏_{r ∈ avoidSet} r^{a_r} ∣ (p+1)/2`. -/
theorem partPow_avoidSet_dvd_half_succ {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) (h2 : 2 ∉ PS)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα : P.α = 1)
    (hE : ∀ q ∈ n.primeFactors, q ≠ P.p → freePart PS (n.factorization q + 1) = 1) :
    partPow n (avoidSet PS n) ∣ (P.p + 1) / 2 := by
  have h := partPow_avoidSet_dvd_alpha_one hPS h2 hodd hperf P hα
  have hempty : (n.primeFactors.erase P.p).filter
      (fun q => freePart PS (n.factorization q + 1) ≠ 1) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hq
    have := Finset.mem_erase.mp hq
    exact not_not.mpr (hE q this.2 this.1)
  rwa [hempty, Finset.prod_empty, mul_one] at h

/-! ### (C) global consequence -/

/-- **Global consequence.** Every prime `r` of the avoid-set divides `σ(p^{b_p-1})/2`, or divides
`σ(q^{b_q-1})` for some `q ≠ p, r` with `b_q ≠ 1` (i.e. `q ∉ E`). -/
theorem avoidSet_primes_dvd_euler_form {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) (h2 : 2 ∉ PS)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) {r : ℕ}
    (hr : r ∈ avoidSet PS n) :
    r ∣ σ 1 (P.p ^ (freePart PS (P.α + 1) - 1)) / 2 ∨
      ∃ q ∈ n.primeFactors.erase P.p, freePart PS (n.factorization q + 1) ≠ 1 ∧ q ≠ r ∧
        r ∣ σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1)) := by
  have hdvd := partPow_avoidSet_dvd_euler_form hPS h2 hodd hperf P
  obtain ⟨hrn, _, _⟩ := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hrn
  have hr1 : r ∣ partPow n (avoidSet PS n) := by
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hr)
    exact dvd_pow_self r (hrp.factorization_pos_of_dvd hodd.pos.ne'
      (Nat.dvd_of_mem_primeFactors hrn)).ne'
  have hr2 := hr1.trans hdvd
  rcases (Nat.Prime.dvd_mul hrp).mp hr2 with h | h
  · exact Or.inl h
  · right
    obtain ⟨q, hq, hrq⟩ := Prime.exists_mem_finset_dvd (Nat.Prime.prime hrp) h
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2
    refine ⟨q, hq, ?_, ?_, hrq⟩
    · intro hfree
      rw [hfree, sigma_prime_pow_zero] at hrq
      exact hrp.one_lt.ne' (Nat.dvd_one.mp hrq)
    · rintro rfl
      have hcop := coprime_prime_sigma_one_prime_pow hqp (freePart PS (n.factorization q + 1) - 1)
      exact hrp.one_lt.ne' (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl q) hrq))

/-! ### (B1) pivot chain -/

/-- `2 σ(q^a) < 3 q^a` for primes `q ≥ 3`. -/
theorem two_mul_sigma_lt_three_mul {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (a : ℕ) :
    2 * σ 1 (q ^ a) < 3 * q ^ a := by
  have h := one_add_pred_mul_sigma_one_prime_pow hq a
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  have hX : 0 < (t + 1) ^ a := pow_pos (by omega) a
  rw [pow_succ, Nat.add_sub_cancel] at h
  generalize σ 1 ((t + 1) ^ a) = S at h ⊢
  generalize (t + 1) ^ a = X at h hX ⊢
  by_contra hcon
  push Not at hcon
  have h1 : t * (3 * X) ≤ t * (2 * S) := Nat.mul_le_mul_left t hcon
  nlinarith

/-- **Cor B1 (pivot).** `α = 1`, every `q ≠ p` has `PS`-smooth `a_q + 1`. Then the unique Euler
pivot `q*` (`p ∣ σ(q*^{a*})`) is not in `avoidSet PS n`: otherwise `q*^{a*} ∣ (p+1)/2`, so
`2 q*^{a*} ≤ p + 1` while `p ≤ σ(q*^{a*}) < (3/2) q*^{a*}`. -/
theorem pivot_not_mem_avoidSet {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) (h2 : 2 ∉ PS)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hα : P.α = 1)
    (hE : ∀ q ∈ n.primeFactors, q ≠ P.p → freePart PS (n.factorization q + 1) = 1) :
    ∃ q ∈ P.m.primeFactors, q.Prime ∧ q ≠ P.p ∧ P.p ∣ σ 1 (q ^ n.factorization q) ∧
      q ∉ avoidSet PS n := by
  obtain ⟨q, hqm, hqp, hqne, hpdvd, -, -⟩ := pivot_params_unique_pivot P hα
  have hfac := factorization_eq_two_mul_of_mem_m P hqm
  rw [← hfac] at hpdvd
  refine ⟨q, hqm, hqp, hqne, hpdvd, fun hS => ?_⟩
  have hqn := mem_primeFactors_n_of_mem_m P hqm
  have hpart := partPow_avoidSet_dvd_half_succ hPS h2 hodd hperf P hα hE
  have hqa : q ^ n.factorization q ∣ (P.p + 1) / 2 :=
    (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hS).trans hpart
  have hp4 := P.hp4
  have hle1 : q ^ n.factorization q ≤ (P.p + 1) / 2 :=
    Nat.le_of_dvd (by omega) hqa
  have hle2 : P.p ≤ σ 1 (q ^ n.factorization q) :=
    Nat.le_of_dvd (sigma_prime_pow_pos hqp _) hpdvd
  have hq3 : 3 ≤ q := by
    have h2q : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd)
        (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hqn))
    have := hqp.two_le
    omega
  have hlt := two_mul_sigma_lt_three_mul hqp hq3 (n.factorization q)
  have hapos : 0 < n.factorization q :=
    hqp.factorization_pos_of_dvd hodd.pos.ne' (Nat.dvd_of_mem_primeFactors hqn)
  have hq1 : q ≤ q ^ n.factorization q := Nat.le_self_pow hapos.ne' q
  omega

end Strategy.Proofs
