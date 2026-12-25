module

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.ClassicalGapFillers
public import Strategy.Proofs.SigmaGraphConnectivityAndFlow

/-!
# Multi-`ℓ` smooth barrier

Let `𝒫` be a finite set of primes and write `a + 1 = M * b` with `M` `𝒫`-smooth.  For a prime
`r ∤ M` such that no prime `ℓ ∣ M` divides `r - 1`, we prove (for *every* prime `q`, including
`q = r`, and both for `r ∣ q - 1` and `r ∤ q - 1`)
`v_r σ(q ^ a) = v_r σ(q ^ (b - 1))`  (`factorization_sigma_eq_of_smooth`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped sigma

/-- A geometric sum of length `M` is prime to `r` when `r ∤ M` and `gcd(M, r - 1) = 1`. -/
theorem not_dvd_geom_sum_of_smooth {r M : ℕ} (hr : r.Prime) (hM0 : M ≠ 0) (hrM : ¬ r ∣ M)
    (hM : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ¬ ℓ ∣ r - 1) (x : ℕ) :
    ¬ r ∣ ∑ j ∈ range M, x ^ j := by
  intro h
  have := Fact.mk hr
  have h0 : ((∑ j ∈ range M, x ^ j : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  by_cases hy1 : (x : ZMod r) = 1
  · rw [hy1] at h0
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
    exact hrM ((ZMod.natCast_eq_zero_iff _ _).1 (by exact_mod_cast h0))
  · have hM1 : (x : ZMod r) ^ M = 1 := by
      have := geom_sum_mul (x : ZMod r) M
      rw [h0, zero_mul] at this
      exact sub_eq_zero.mp this.symm
    have hy0 : (x : ZMod r) ≠ 0 := by
      intro hy
      rw [hy, zero_pow hM0] at hM1
      exact zero_ne_one hM1
    have hr1 : (x : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
    have hcop : Nat.Coprime M (r - 1) :=
      Nat.coprime_of_dvd fun k hk hkM hkr => hM k hk hkM hkr
    have := (pow_gcd_eq_one (M := ZMod r)).mpr ⟨hM1, hr1⟩
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact hy1 (by simpa using this)

/-- Splitting of `σ(q ^ a)` along `a + 1 = M * b`. -/
theorem sigma_prime_pow_split {q a M b : ℕ} (hq : q.Prime) (hab : a + 1 = M * b) :
    σ 1 (q ^ a) = (∑ i ∈ range M, (q ^ b) ^ i) * σ 1 (q ^ (b - 1)) := by
  have hb : b ≠ 0 := by rintro rfl; simp at hab
  rw [Assumptions.Proofs.sigma_one_prime_pow hq, Assumptions.Proofs.sigma_one_prime_pow hq, hab,
    sum_range_mul_eq q b M, Nat.sub_add_cancel (Nat.pos_of_ne_zero hb)]

theorem sigma_prime_pow_pos {q : ℕ} (hq : q.Prime) (a : ℕ) : 0 < σ 1 (q ^ a) := by
  rw [Assumptions.Proofs.sigma_one_prime_pow hq, sum_range_succ']
  simp

/-- **Core smooth-barrier lemma.** If `a + 1 = M * b`, `r ∤ M` and every prime `ℓ ∣ M` has
`ℓ ∤ r - 1`, then `v_r σ(q ^ a) = v_r σ(q ^ (b - 1))`, for every prime `q`. -/
theorem factorization_sigma_eq_of_smooth {r q a M b : ℕ} (hr : r.Prime) (hq : q.Prime)
    (hab : a + 1 = M * b) (hrM : ¬ r ∣ M)
    (hM : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ M → ¬ ℓ ∣ r - 1) :
    (σ 1 (q ^ a)).factorization r = (σ 1 (q ^ (b - 1))).factorization r := by
  have hM0 : M ≠ 0 := by rintro rfl; simp at hab
  have hG := not_dvd_geom_sum_of_smooth hr hM0 hrM hM (q ^ b)
  rw [sigma_prime_pow_split hq hab, Nat.factorization_mul
    (Nat.pos_of_ne_zero (by rintro h; exact hG (h ▸ dvd_zero r))).ne'
    (sigma_prime_pow_pos hq _).ne']
  simp [Nat.factorization_eq_zero_of_not_dvd hG]


/-! ### `𝒫`-smooth / `𝒫`-free decomposition -/

/-- `𝒫`-smooth part of `N`: the product of the prime-power components of `N` at primes in `𝒫`. -/
@[expose] def smoothPart (PS : Finset ℕ) (N : ℕ) : ℕ :=
  ∏ q ∈ N.primeFactors.filter (· ∈ PS), q ^ N.factorization q

/-- `𝒫`-free part of `N`: the product of the prime-power components of `N` at primes not in `𝒫`. -/
@[expose] def freePart (PS : Finset ℕ) (N : ℕ) : ℕ :=
  ∏ q ∈ N.primeFactors.filter (· ∉ PS), q ^ N.factorization q

theorem smoothPart_mul_freePart (PS : Finset ℕ) {N : ℕ} (hN : N ≠ 0) :
    smoothPart PS N * freePart PS N = N := by
  unfold smoothPart freePart
  rw [Finset.prod_filter_mul_prod_filter_not]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hN]
  rw [Finsupp.prod, Nat.support_factorization]

theorem prime_mem_of_dvd_smoothPart {PS : Finset ℕ} {N ℓ : ℕ} (hℓ : ℓ.Prime)
    (h : ℓ ∣ smoothPart PS N) : ℓ ∈ PS := by
  unfold smoothPart at h
  obtain ⟨q, hq, hℓq⟩ := Prime.exists_mem_finset_dvd (Nat.Prime.prime hℓ) h
  rw [Finset.mem_filter] at hq
  have hqp := Nat.prime_of_mem_primeFactors hq.1
  have : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hqp).mp (hℓ.dvd_of_dvd_pow hℓq)
  exact this ▸ hq.2

theorem freePart_ne_zero (PS : Finset ℕ) (N : ℕ) : freePart PS N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

theorem smoothPart_ne_zero (PS : Finset ℕ) (N : ℕ) : smoothPart PS N ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

/-- Primes `r ∣ n` outside `𝒫` with `r ≢ 1 [ℓ]` for every `ℓ ∈ PS`. -/
@[expose] def avoidSet (PS : Finset ℕ) (n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun r => r ∉ PS ∧ ∀ ℓ ∈ PS, r % ℓ ≠ 1

private theorem not_dvd_pred_of_mod_ne_one {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (h : r % ℓ ≠ 1) : ¬ ℓ ∣ r - 1 := by
  rintro ⟨c, hc⟩
  have : r = ℓ * c + 1 := by have := hr.one_lt; omega
  apply h
  rw [this, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hℓ.one_lt

/-- **Smooth barrier (per prime).** For `r ∈ avoidSet PS n` and every prime `q` and exponent `a`,
`v_r σ(q ^ a) = v_r σ(q ^ (b - 1))`, `b = freePart PS (a + 1)`. -/
theorem factorization_sigma_eq_freePart {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) {r q a : ℕ}
    (hr : r.Prime) (hrP : r ∉ PS) (hrav : ∀ ℓ ∈ PS, r % ℓ ≠ 1) (hq : q.Prime) :
    (σ 1 (q ^ a)).factorization r =
      (σ 1 (q ^ (freePart PS (a + 1) - 1))).factorization r := by
  refine factorization_sigma_eq_of_smooth hr hq
    (smoothPart_mul_freePart PS (Nat.succ_ne_zero a)).symm ?_ ?_
  · intro h
    exact hrP (prime_mem_of_dvd_smoothPart hr h)
  · intro ℓ hℓ hdvd
    have hmem := prime_mem_of_dvd_smoothPart hℓ hdvd
    exact not_dvd_pred_of_mod_ne_one hr (hPS ℓ hmem) (hrav ℓ hmem)

/-! ### Valuation conservation and the product divisibility -/

/-- Valuation conservation (all primes `r`): `∑_q v_r σ(q^{a_q}) = v_r 2 + v_r n`. -/
theorem valuation_conservation_sigma {n : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n) (r : ℕ) :
    ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r =
      (2 : ℕ).factorization r + n.factorization r := by
  have hne : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ≠ 0 := fun q hq =>
    (sigma_prime_pow_pos (Nat.prime_of_mem_primeFactors hq) _).ne'
  have h : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization r =
      (2 * n).factorization r := by
    rw [← Assumptions.Proofs.sigma_one_eq_prod_primeFactors hn, hσ]
  rw [Nat.factorization_prod hne, sum_apply, Nat.factorization_mul two_ne_zero hn,
    add_apply] at h
  exact h

/-- Prime-power part of `n` supported on `C`, factorization. -/
theorem factorization_partPow' {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (r : ℕ) :
    (partPow n C).factorization r = if r ∈ C then n.factorization r else 0 := by
  unfold partPow
  rw [Nat.factorization_prod fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero, sum_apply]
  have h : ∀ q ∈ C, (q ^ n.factorization q).factorization r =
      if q = r then n.factorization q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (hC hq)).factorization]
    simp [Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']

/-- The `𝒫`-free pivot product `∏_q σ(q ^ (b_q - 1))`. -/
@[expose] def freeSigmaProd (PS : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors, σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1))

theorem freeSigmaProd_ne_zero (PS : Finset ℕ) (n : ℕ) : freeSigmaProd PS n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq =>
    (sigma_prime_pow_pos (Nat.prime_of_mem_primeFactors hq) _).ne'

/-- **Valuation equality on `avoidSet`.** For `r ∈ avoidSet PS n` (odd perfect `n`),
`v_r(∏_q σ(q^{b_q-1})) = v_r(n)`. -/
theorem factorization_freeSigmaProd {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) {n r : ℕ}
    (hn : n ≠ 0) (hσ : σ 1 n = 2 * n) (hr2 : r ≠ 2) (hr : r ∈ avoidSet PS n) :
    (freeSigmaProd PS n).factorization r = n.factorization r := by
  obtain ⟨hrn, hrP, hrav⟩ := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hrn
  have hne : ∀ q ∈ n.primeFactors,
      σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1)) ≠ 0 := fun q hq =>
    (sigma_prime_pow_pos (Nat.prime_of_mem_primeFactors hq) _).ne'
  unfold freeSigmaProd
  rw [Nat.factorization_prod hne, sum_apply]
  have h1 : ∀ q ∈ n.primeFactors,
      (σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1))).factorization r =
        (σ 1 (q ^ n.factorization q)).factorization r := fun q hq =>
    (factorization_sigma_eq_freePart hPS hrp hrP hrav (Nat.prime_of_mem_primeFactors hq)).symm
  rw [Finset.sum_congr rfl h1, valuation_conservation_sigma hn hσ r,
    Nat.prime_two.factorization, Finsupp.single_apply]
  simp [hr2]

/-- **Multi-`ℓ` smooth barrier (product form).** For an odd perfect `n` and a set `𝒫` of primes,
`∏_{r ∈ avoidSet PS n} r ^ a_r ∣ ∏_{q ∣ n} σ(q ^ (b_q - 1))` where `b_q` is the `𝒫`-free part of
`a_q + 1`. -/
theorem partPow_avoidSet_dvd_freeSigmaProd {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) {n : ℕ}
    (hodd : Odd n) (hσ : σ 1 n = 2 * n) :
    partPow n (avoidSet PS n) ∣ freeSigmaProd PS n := by
  have hn : n ≠ 0 := hodd.pos.ne'
  have hsub : avoidSet PS n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpp : partPow n (avoidSet PS n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hq =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hsub hq)).ne_zero
  refine (Nat.factorization_le_iff_dvd hpp (freeSigmaProd_ne_zero PS n)).mp fun r => ?_
  rw [factorization_partPow' hsub]
  by_cases hr : r ∈ avoidSet PS n
  · simp only [hr, ite_true]
    have hr2 : r ≠ 2 := by
      rintro rfl
      have h2 := Nat.dvd_of_mem_primeFactors (hsub hr)
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    exact (factorization_freeSigmaProd hPS hn hσ hr2 hr).ge
  · simp only [hr, ite_false]; exact Nat.zero_le _


/-- `partPow n C` is odd when `n` is odd. -/
theorem not_two_dvd_partPow {n : ℕ} (hodd : Odd n) {C : Finset ℕ} (hC : C ⊆ n.primeFactors) :
    ¬ 2 ∣ partPow n C := by
  intro h
  unfold partPow at h
  obtain ⟨q, hq, h2⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h
  have h2q : 2 = q :=
    (Nat.prime_dvd_prime_iff_eq Nat.prime_two (Nat.prime_of_mem_primeFactors (hC hq))).mp
      (Nat.prime_two.dvd_of_dvd_pow h2)
  have hqn := Nat.dvd_of_mem_primeFactors (hC hq)
  rw [← h2q] at hqn
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqn)

/-- **Multi-`ℓ` smooth barrier, Euler form** (strategist A round 3, Thm B). With `P` the Euler
parametrization of an odd perfect `n` and `PS` a finite set of *odd* primes,
`∏_{r ∈ avoidSet PS n} r ^ a_r ∣ (σ(p ^ (b_p - 1)) / 2) * ∏_{q ≠ p} σ(q ^ (b_q - 1))`,
`b_q` = `PS`-free part of `a_q + 1`. -/
theorem partPow_avoidSet_dvd_euler_form {PS : Finset ℕ} (hPS : ∀ ℓ ∈ PS, ℓ.Prime) (h2 : 2 ∉ PS)
    {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    partPow n (avoidSet PS n) ∣
      (σ 1 (P.p ^ (freePart PS (P.α + 1) - 1)) / 2) *
        ∏ q ∈ n.primeFactors.erase P.p,
          σ 1 (q ^ (freePart PS (n.factorization q + 1) - 1)) := by
  have hσ := sigma_eq_two_mul_of_perfect hperf
  have hmain := partPow_avoidSet_dvd_freeSigmaProd hPS hodd hσ
  have hsub : avoidSet PS n ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpmem := euler_prime_mem_primeFactors P
  unfold freeSigmaProd at hmain
  rw [← Finset.mul_prod_erase _ _ hpmem, euler_factorization_eq] at hmain
  -- `b_p` is even
  have hbeven : 2 ∣ freePart PS (P.α + 1) := by
    have hα : 2 ∣ smoothPart PS (P.α + 1) * freePart PS (P.α + 1) := by
      rw [smoothPart_mul_freePart PS (Nat.succ_ne_zero P.α)]
      have := P.hα4
      omega
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hα with h | h
    · exact absurd (prime_mem_of_dvd_smoothPart Nat.prime_two h) h2
    · exact h
  obtain ⟨c, hc⟩ := hbeven
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact freePart_ne_zero PS (P.α + 1) (by simpa using hc)
  have hodd' : Odd (freePart PS (P.α + 1) - 1) := ⟨c - 1, by omega⟩
  have hp2 : 2 ∣ P.p + 1 := by have := P.hp4; omega
  obtain ⟨Y, hY⟩ := dvd_sigma_pow_of_dvd_succ_of_odd P.hp_prime hp2 hodd'
  rw [hY, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hY, mul_assoc] at hmain
  have hcop : Nat.Coprime (partPow n (avoidSet PS n)) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (not_two_dvd_partPow hodd hsub)).symm
  exact hcop.dvd_of_dvd_mul_left hmain

end Strategy.Proofs
