module

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.CharacterParityLaws

/-!
# Classical gap fillers: `ℓ ∤ N` local obstructions (Kanold / Touchard style)

For `σ(N) = 2N` and an odd prime `ℓ ∤ N`, no prime-power component `q ^ a ∥ N` may have
`ℓ ∣ σ(q ^ a)`.  We prove the general-`ℓ` obstructions
- `q ≡ -1 [ℓ]` forces `a` even;
- `q ≡ 1 [ℓ]` forces `ℓ ∤ a + 1`;

and specialize them to the Euler prime `p` (odd exponent `α`, so *every* `ℓ ∣ p + 1` divides `N`)
and to `ℓ = 3, 5, 7`.  The Euler-prime versions use the odd exponent of `p` and the primality of
`p` (they fail for no spoof by accident but are not exclusions: they are constraints).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions.Proofs Finset Strategy
open scoped sigma

/-- `Nat.Perfect n` gives `σ 1 n = 2 n`. -/
theorem sigma_eq_two_mul_of_perfect {n : ℕ} (h : Nat.Perfect n) : σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul h.2).mp h

/-- Each prime-power component's `σ` divides `σ N`. -/
theorem sigma_prime_pow_dvd_sigma {N q : ℕ} (hN : N ≠ 0) (hq : q ∈ N.primeFactors) :
    σ 1 (q ^ N.factorization q) ∣ σ 1 N := by
  rw [sigma_one_eq_prod_primeFactors hN]
  exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ N.factorization q)) hq

/-- An odd prime dividing a component `σ(q ^ v_q(N))` of a perfect `N` divides `N`. -/
theorem prime_dvd_of_dvd_sigma_prime_pow {N q ℓ : ℕ} (hN : N ≠ 0) (hperf : σ 1 N = 2 * N)
    (hq : q ∈ N.primeFactors) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (h : ℓ ∣ σ 1 (q ^ N.factorization q)) : ℓ ∣ N := by
  have h1 := h.trans (sigma_prime_pow_dvd_sigma hN hq)
  rw [hperf] at h1
  rcases (Nat.Prime.dvd_mul hℓ).mp h1 with h2 | h2
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h2) hℓ2
  · exact h2

/-- Even-length geometric sums factor through `1 + x`. -/
theorem sum_range_two_mul_pow (x k : ℕ) :
    ∑ i ∈ range (2 * k), x ^ i = (1 + x) * ∑ j ∈ range k, x ^ (2 * j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

/-- `ℓ ∣ q + 1` and `a` odd give `ℓ ∣ σ(q ^ a)`. -/
theorem dvd_sigma_pow_of_dvd_succ_of_odd {q ℓ a : ℕ} (hq : q.Prime) (hℓ : ℓ ∣ q + 1)
    (ha : Odd a) : ℓ ∣ σ 1 (q ^ a) := by
  obtain ⟨k, rfl⟩ := ha
  rw [sigma_one_prime_pow hq, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, sum_range_two_mul_pow,
    add_comm 1 q]
  exact Dvd.dvd.mul_right hℓ _

/-- `q ≡ 1 [ℓ]` and `ℓ ∣ a + 1` give `ℓ ∣ σ(q ^ a)`. -/
theorem dvd_sigma_pow_of_mod_one {q ℓ a : ℕ} (hq : q.Prime) (hq1 : q % ℓ = 1)
    (ha : ℓ ∣ a + 1) : ℓ ∣ σ 1 (q ^ a) := by
  rw [← ZMod.natCast_eq_zero_iff, sigma_one_prime_pow hq, Nat.cast_sum]
  have hqc : (q : ZMod ℓ) = 1 := by
    rw [← ZMod.natCast_mod, hq1]; simp
  simp only [Nat.cast_pow, hqc, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  have := (ZMod.natCast_eq_zero_iff (a + 1) ℓ).mpr ha
  simpa using this

/-- Local obstruction at `q ≡ -1 [ℓ]`: if `ℓ ∤ N` then `v_q(N)` is even. -/
theorem even_factorization_of_dvd_succ {N q ℓ : ℕ} (hN : N ≠ 0) (hperf : σ 1 N = 2 * N)
    (hq : q ∈ N.primeFactors) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdiv : ℓ ∣ q + 1)
    (hnd : ¬ ℓ ∣ N) : Even (N.factorization q) := by
  by_contra hne
  have hodd : Odd (N.factorization q) := Nat.not_even_iff_odd.mp hne
  exact hnd (prime_dvd_of_dvd_sigma_prime_pow hN hperf hq hℓ hℓ2
    (dvd_sigma_pow_of_dvd_succ_of_odd (Nat.prime_of_mem_primeFactors hq) hdiv hodd))

/-- Local obstruction at `q ≡ 1 [ℓ]`: if `ℓ ∤ N` then `ℓ ∤ v_q(N) + 1`. -/
theorem not_dvd_factorization_succ_of_mod_one {N q ℓ : ℕ} (hN : N ≠ 0) (hperf : σ 1 N = 2 * N)
    (hq : q ∈ N.primeFactors) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hmod : q % ℓ = 1)
    (hnd : ¬ ℓ ∣ N) : ¬ ℓ ∣ N.factorization q + 1 := by
  intro h
  exact hnd (prime_dvd_of_dvd_sigma_prime_pow hN hperf hq hℓ hℓ2
    (dvd_sigma_pow_of_mod_one (Nat.prime_of_mem_primeFactors hq) hmod h))

/-! ### Euler prime -/

/-- `v_p(n) = α` for the Euler prime. -/
theorem euler_factorization_eq {n : ℕ} (P : OddPerfectParams n) : n.factorization P.p = P.α := by
  have h : n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p :=
    congrArg (fun x : ℕ => x.factorization P.p) P.hn_eq
  have hm0 : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have hpm : ¬ P.p ∣ P.m := (Nat.Prime.coprime_iff_not_dvd P.hp_prime).mp P.hcop
  rw [h, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm0)]
  simp [Nat.factorization_pow, P.hp_prime.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hpm]

theorem euler_prime_mem_primeFactors {n : ℕ} (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := by
    rw [P.hn_eq]
    exact mul_ne_zero (pow_ne_zero _ P.hp_prime.ne_zero)
      (pow_ne_zero _ (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne')
  have hα : 0 < P.α := by have := P.hα4; omega
  refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn0⟩
  have h : (P.p ∣ n) = (P.p ∣ P.p ^ P.α * P.m ^ 2) := congrArg (fun x : ℕ => P.p ∣ x) P.hn_eq
  rw [h]
  exact Dvd.dvd.mul_right (dvd_pow_self P.p hα.ne') _

theorem euler_alpha_odd {n : ℕ} (P : OddPerfectParams n) : Odd P.α :=
  Nat.odd_iff.mpr (by have := P.hα4; omega)

/-- **Euler-prime obstruction (≡ -1).** If `ℓ` is an odd prime with `ℓ ∣ p + 1`, then `ℓ ∣ n`
(because `α` is odd, so `p + 1 ∣ σ(p ^ α)`). -/
theorem euler_prime_succ_dvd_n {n ℓ : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hdiv : ℓ ∣ P.p + 1) : ℓ ∣ n := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have := prime_dvd_of_dvd_sigma_prime_pow (q := P.p) hn0 (sigma_eq_two_mul_of_perfect hperf)
    (euler_prime_mem_primeFactors P) hℓ hℓ2 (by
      rw [euler_factorization_eq]
      exact dvd_sigma_pow_of_dvd_succ_of_odd P.hp_prime hdiv (euler_alpha_odd P))
  exact this

/-- **Euler-prime obstruction (≡ 1).** If `p ≡ 1 [ℓ]` and `ℓ ∣ α + 1` then `ℓ ∣ n`. -/
theorem euler_prime_mod_one_dvd_n {n ℓ : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hmod : P.p % ℓ = 1) (hdiv : ℓ ∣ P.α + 1) : ℓ ∣ n := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  exact prime_dvd_of_dvd_sigma_prime_pow (q := P.p) hn0 (sigma_eq_two_mul_of_perfect hperf)
    (euler_prime_mem_primeFactors P) hℓ hℓ2 (by
      rw [euler_factorization_eq]
      exact dvd_sigma_pow_of_mod_one P.hp_prime hmod hdiv)

/-- If `3 ∤ n`: `p ≡ 1 [MOD 12]` and `α ≢ 2 [MOD 3]`. -/
theorem euler_prime_of_not_three_dvd {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (h3 : ¬ 3 ∣ n) : P.p % 12 = 1 ∧ P.α % 3 ≠ 2 := by
  have hp4 := P.hp4
  have hp3 : P.p % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ P.p := Nat.dvd_of_mod_eq_zero h0
    have h3p := (Nat.prime_dvd_prime_iff_eq Nat.prime_three P.hp_prime).mp this
    omega
  have hp32 : P.p % 3 ≠ 2 := fun h =>
    h3 (euler_prime_succ_dvd_n hperf P Nat.prime_three (by norm_num) (by omega))
  refine ⟨by omega, fun h => h3 ?_⟩
  exact euler_prime_mod_one_dvd_n hperf P Nat.prime_three (by norm_num) (by omega) (by omega)

/-- If `5 ∤ n`: `p ≢ 4 [MOD 5]` and `¬ (p ≡ 1 [MOD 5] ∧ α ≡ 4 [MOD 5])`. -/
theorem euler_prime_of_not_five_dvd {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (h5 : ¬ 5 ∣ n) : P.p % 5 ≠ 4 ∧ ¬ (P.p % 5 = 1 ∧ P.α % 5 = 4) := by
  have h5p : Nat.Prime 5 := by norm_num
  refine ⟨fun h => h5 (euler_prime_succ_dvd_n hperf P h5p (by norm_num) (by omega)),
    fun ⟨h1, h2⟩ => h5 (euler_prime_mod_one_dvd_n hperf P h5p (by norm_num) h1 (by omega))⟩

/-- If `7 ∤ n`: `p ≢ 6 [MOD 7]` and `¬ (p ≡ 1 [MOD 7] ∧ α ≡ 6 [MOD 7])`. -/
theorem euler_prime_of_not_seven_dvd {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (h7 : ¬ 7 ∣ n) : P.p % 7 ≠ 6 ∧ ¬ (P.p % 7 = 1 ∧ P.α % 7 = 6) := by
  have h7p : Nat.Prime 7 := by norm_num
  refine ⟨fun h => h7 (euler_prime_succ_dvd_n hperf P h7p (by norm_num) (by omega)),
    fun ⟨h1, h2⟩ => h7 (euler_prime_mod_one_dvd_n hperf P h7p (by norm_num) h1 (by omega))⟩


/-! ### Non-Euler components `q ∣ m` -/

/-- `v_q(n) = 2 v_q(m)` for `q ∣ m`. -/
theorem factorization_eq_two_mul_of_mem_m {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : n.factorization q = 2 * P.m.factorization q := by
  have hm0 : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have hpm : ¬ P.p ∣ P.m := (Nat.Prime.coprime_iff_not_dvd P.hp_prime).mp P.hcop
  have hqp : q ≠ P.p := by
    rintro rfl
    exact hpm (Nat.dvd_of_mem_primeFactors hq)
  have h : n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q :=
    congrArg (fun x : ℕ => x.factorization q) P.hn_eq
  rw [h, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm0)]
  simp [Nat.factorization_pow, P.hp_prime.factorization, Ne.symm hqp]

theorem mem_primeFactors_n_of_mem_m {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : q ∈ n.primeFactors := by
  have hm0 : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have hn0 : n ≠ 0 := by
    rw [P.hn_eq]
    exact mul_ne_zero (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm0)
  refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq, ?_, hn0⟩
  have h : (q ∣ n) = (q ∣ P.p ^ P.α * P.m ^ 2) := congrArg (fun x : ℕ => q ∣ x) P.hn_eq
  rw [h]
  exact Dvd.dvd.mul_left (dvd_pow (Nat.dvd_of_mem_primeFactors hq) (by norm_num)) _

/-- **Kanold-type obstruction on `m`.** If `ℓ ∤ n` (odd prime `ℓ`) and `q ∣ m` with
`q ≡ 1 [ℓ]`, then `ℓ ∤ 2 v_q(m) + 1`. -/
theorem not_dvd_two_mul_factorization_succ_of_mod_one {n q ℓ : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hmod : q % ℓ = 1) (hnd : ¬ ℓ ∣ n) : ¬ ℓ ∣ 2 * P.m.factorization q + 1 := by
  have := not_dvd_factorization_succ_of_mod_one hperf.2.ne' (sigma_eq_two_mul_of_perfect hperf)
    (mem_primeFactors_n_of_mem_m P hq) hℓ hℓ2 hmod hnd
  rwa [factorization_eq_two_mul_of_mem_m P hq] at this

/-- `3 ∤ n`: no `q ∣ m` with `q ≡ 1 [MOD 3]` has `v_q(m) ≡ 1 [MOD 3]`. -/
theorem m_exponent_of_not_three_dvd {n q : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (h3 : ¬ 3 ∣ n) (hmod : q % 3 = 1) :
    P.m.factorization q % 3 ≠ 1 := fun h =>
  not_dvd_two_mul_factorization_succ_of_mod_one hperf P hq Nat.prime_three (by norm_num) hmod h3
    (by omega)

/-- `5 ∤ n`: no `q ∣ m` with `q ≡ 1 [MOD 5]` has `v_q(m) ≡ 2 [MOD 5]`. -/
theorem m_exponent_of_not_five_dvd {n q : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (h5 : ¬ 5 ∣ n) (hmod : q % 5 = 1) :
    P.m.factorization q % 5 ≠ 2 := fun h =>
  not_dvd_two_mul_factorization_succ_of_mod_one hperf P hq (by norm_num) (by norm_num) hmod h5
    (by omega)

/-- `7 ∤ n`: no `q ∣ m` with `q ≡ 1 [MOD 7]` has `v_q(m) ≡ 3 [MOD 7]`. -/
theorem m_exponent_of_not_seven_dvd {n q : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) (h7 : ¬ 7 ∣ n) (hmod : q % 7 = 1) :
    P.m.factorization q % 7 ≠ 3 := fun h =>
  not_dvd_two_mul_factorization_succ_of_mod_one hperf P hq (by norm_num) (by norm_num) hmod h7
    (by omega)


/-- **Mod-3 forcing.** If `3 ∤ n` then either the Euler pair satisfies `p ≡ 1`, `α ≡ 1 [MOD 3]`,
or some `q ∣ m` with `q ≡ 1 [MOD 3]` has `v_q(m) ≡ 2 [MOD 3]`. (From `mod_three_law`.) -/
theorem three_not_dvd_forces_exponent_class {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : ¬ 3 ∣ n) :
    (P.p % 3 = 1 ∧ P.α % 3 = 1) ∨
      ∃ q ∈ P.m.primeFactors, q % 3 = 1 ∧ P.m.factorization q % 3 = 2 := by
  have hlaw := mod_three_law hperf.2.ne' h3 (sigma_eq_two_mul_of_perfect hperf)
  have hne : nuOneMod3 n ≠ 0 := by
    intro h0
    rw [h0] at hlaw
    exact (Nat.not_even_iff_odd.mpr hlaw) ⟨0, rfl⟩
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at hq
  obtain ⟨hqn, hq3, hqv⟩ := hq
  by_cases hqp : q = P.p
  · subst hqp
    left
    rw [euler_factorization_eq] at hqv
    exact ⟨hq3, hqv⟩
  · right
    have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hqn
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqn
    have h : (q ∣ n) = (q ∣ P.p ^ P.α * P.m ^ 2) := congrArg (fun x : ℕ => q ∣ x) P.hn_eq
    rw [h] at hqdvd
    have hqm : q ∣ P.m := by
      rcases (Nat.Prime.dvd_mul hqprime).mp hqdvd with h1 | h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hqprime P.hp_prime).mp
          (hqprime.dvd_of_dvd_pow h1)) hqp
      · exact hqprime.dvd_of_dvd_pow h1
    have hm0 : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
    have hmem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqprime, hqm, hm0⟩
    refine ⟨q, hmem, hq3, ?_⟩
    rw [factorization_eq_two_mul_of_mem_m P hmem] at hqv
    omega

end Strategy.Proofs
