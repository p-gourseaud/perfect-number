module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.NormNum.Prime

/-!
# Primality ablation harness (Descartes' spoof)

`FormalParams N` is the Euler-form data `N = p ^ α * m ^ 2` of an odd perfect number in which
the true `σ (p ^ α)` is replaced by the pseudo-sum `σ̃(p, α) = ∑_{i ≤ α} p ^ i`, and **without**
the hypothesis that `p` is prime.  The only arithmetic input is the equation
`σ̃(p, α) * σ(m ^ 2) = 2 * N` (`(E)`).

* `formal_valuation_conservation`: the analogue of `valuation_conservation` (1.2) holds for
  every `FormalParams` (hence for the spoof): it is a *spoof-valid* lemma.
* `descartesFormal`: Descartes' spoof `198585576189 = 22021 * (3 * 7 * 11 * 13) ^ 2` is a
  `FormalParams` instance.
* `descartes_not_even_val_61`, `not_forall_formal_even_val_of_ne_euler`: the analogue of
  `even_val_of_ne_euler` (1.4) **fails** for the spoof at `r = 61`; `22021 = 19 ^ 2 * 61` is not
  prime, and `factorization_euler_prime` also fails.  Both are *primality-needing* lemmas.
* `voight_spoof`: Voight's signed spoof `P = -127`, `m = 9 * 7 * 11 * 19` satisfies `(E)` with
  `|P|` prime, so only positivity separates it from a genuine odd perfect number.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-- Pseudo divisor sum `σ̃(p, α) = ∑_{i ≤ α} p ^ i` (equal to `σ 1 (p ^ α)` only if `p` is prime). -/
@[expose] def sigmaTilde (p α : ℕ) : ℕ := ∑ i ∈ range (α + 1), p ^ i

/-- Euler-form data of a *formal* odd perfect number: no primality of `p`, pseudo-`σ` on `p ^ α`. -/
structure FormalParams (N : ℕ) where
  /-- Formal Euler "prime" (not assumed prime). -/
  p : ℕ
  /-- Formal Euler exponent. -/
  α : ℕ
  /-- Square root of the square part. -/
  m : ℕ
  hm_pos : 0 < m
  hp4 : p % 4 = 1
  hα4 : α % 4 = 1
  hcop : Nat.Coprime p m
  hN : N = p ^ α * m ^ 2
  /-- Equation `(E)`: `σ̃(p, α) * σ(m ^ 2) = 2 * N`. -/
  hE : sigmaTilde p α * σ 1 (m ^ 2) = 2 * N

theorem sigmaTilde_ne_zero (p α : ℕ) : sigmaTilde p α ≠ 0 := by
  unfold sigmaTilde
  rw [sum_range_succ']
  simp

/-- **Spoof-valid analogue of 1.2**: `v_r σ̃(p, α) + ∑_{q ∣ m} v_r σ(q ^ (2 a_q)) = v_r N`. -/
theorem formal_valuation_conservation {N : ℕ} (F : FormalParams N) {r : ℕ} (hr2 : r ≠ 2) :
    (sigmaTilde F.p F.α).factorization r +
      ∑ q ∈ F.m.primeFactors, (σ 1 (q ^ (2 * F.m.factorization q))).factorization r =
      N.factorization r := by
  have hm0 : F.m ≠ 0 := F.hm_pos.ne'
  have hm2 : F.m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hp0 : F.p ≠ 0 := by
    have := F.hp4
    omega
  have hN0 : N ≠ 0 := by
    rw [F.hN]
    exact mul_ne_zero (pow_ne_zero _ hp0) hm2
  have hprod : σ 1 (F.m ^ 2) =
      ∏ q ∈ F.m.primeFactors, σ 1 (q ^ (2 * F.m.factorization q)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2]
    show ∏ q ∈ (F.m ^ 2).primeFactors, σ 1 (q ^ ((F.m ^ 2).factorization q)) = _
    rw [Nat.primeFactors_pow _ (by norm_num)]
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [Nat.factorization_pow]
    simp
  have hne : ∀ q ∈ F.m.primeFactors, σ 1 (q ^ (2 * F.m.factorization q)) ≠ 0 := fun q hq =>
    (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  have hσ0 : σ 1 (F.m ^ 2) ≠ 0 := (sigma_pos _ _ hm2).ne'
  have h : (sigmaTilde F.p F.α * σ 1 (F.m ^ 2)).factorization r = (2 * N).factorization r := by
    rw [F.hE]
  rw [Nat.factorization_mul (sigmaTilde_ne_zero _ _) hσ0, hprod, Nat.factorization_prod hne,
    Nat.factorization_mul two_ne_zero hN0, add_apply, add_apply, sum_apply,
    Nat.prime_two.factorization, Finsupp.single_apply] at h
  simpa [hr2] using h

/-! ### Descartes' spoof -/

private theorem sigma_one_sq_prime {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
  rw [sigma_apply_prime_pow hq]
  simp [sum_range_succ]

private theorem sigma_descartes_m :
    σ 1 ((3 * 7 * 11 * 13) ^ 2) = 13 * 57 * 133 * 183 := by
  have e : (3 * 7 * 11 * 13) ^ 2 = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 := by norm_num
  rw [e, isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
    sigma_one_sq_prime (by norm_num), sigma_one_sq_prime (by norm_num),
    sigma_one_sq_prime (by norm_num), sigma_one_sq_prime (by norm_num)]
  norm_num

/-- **Descartes' spoof** `198585576189 = 22021 * (3 * 7 * 11 * 13) ^ 2` as a `FormalParams`
instance (a definition, not a global instance). -/
@[expose] def descartesFormal : FormalParams 198585576189 where
  p := 22021
  α := 1
  m := 3 * 7 * 11 * 13
  hm_pos := by norm_num
  hp4 := by norm_num
  hα4 := by norm_num
  hcop := by norm_num [Nat.Coprime]
  hN := by norm_num
  hE := by
    rw [sigma_descartes_m]
    norm_num [sigmaTilde, sum_range_succ]

/-- The Euler "prime" of Descartes' spoof is not prime: `22021 = 61 * 19 ^ 2`. -/
theorem descartes_p_not_prime : ¬ Nat.Prime 22021 := by norm_num

/-- 1.2-analogue holds for the spoof (it is a consequence of `(E)` only). -/
theorem descartes_valuation_conservation {r : ℕ} (hr2 : r ≠ 2) :
    (sigmaTilde 22021 1).factorization r +
      ∑ q ∈ (3 * 7 * 11 * 13).primeFactors,
        (σ 1 (q ^ (2 * (3 * 7 * 11 * 13).factorization q))).factorization r =
      (198585576189).factorization r :=
  formal_valuation_conservation descartesFormal hr2

private theorem descartes_factorization_61 : (198585576189).factorization 61 = 1 := by
  have e : (198585576189 : ℕ) = 61 * (19 * 3003) ^ 2 := by norm_num
  have hp : Nat.Prime 61 := by norm_num
  have hnd : ¬ 61 ∣ 19 * 3003 := by norm_num
  rw [e, Nat.factorization_mul (by norm_num) (by norm_num), add_apply, Nat.factorization_pow,
    hp.factorization]
  simp [Nat.factorization_eq_zero_of_not_dvd hnd]

/-- **1.4-analogue fails at `r = 61`**: `v_61 (198585576189) = 1` is odd, although `61 ≠ 22021`. -/
theorem descartes_not_even_val_61 : ¬ Even ((198585576189).factorization 61) := by
  rw [descartes_factorization_61]
  decide

/-- The 1.4-analogue (`even_val_of_ne_euler`) is **false** for `FormalParams` (primality is
needed). -/
theorem not_forall_formal_even_val_of_ne_euler :
    ¬ ∀ (N : ℕ) (F : FormalParams N) (r : ℕ), r.Prime → r ≠ F.p → Even (N.factorization r) :=
  fun h => descartes_not_even_val_61 (h _ descartesFormal 61 (by norm_num) (by decide))

/-- The `factorization_euler_prime` analogue also fails: `v_{22021} N = 0 ≠ α = 1`. -/
theorem descartes_factorization_p_ne_alpha :
    (198585576189).factorization 22021 ≠ 1 := by
  rw [Nat.factorization_eq_zero_of_not_prime _ descartes_p_not_prime]
  decide

/-! ### Voight's signed spoof -/

/-- **Voight's spoof**: `P = -127`, `m = 3 ^ 2 * 7 * 11 * 19` satisfies `(E)` over `ℤ`
(`(1 + P) σ(m ^ 2) = 2 P m ^ 2`), `P ≡ 1 [MOD 4]`, `|P|` is prime, but `P < 0`. -/
theorem voight_spoof :
    (1 + (-127 : ℤ)) * (σ 1 ((9 * 7 * 11 * 19) ^ 2) : ℤ) = 2 * (-127) * (9 * 7 * 11 * 19) ^ 2 ∧
      (-127 : ℤ) % 4 = 1 ∧ Nat.Prime 127 ∧ (-127 : ℤ) < 0 ∧
      Nat.Coprime 127 (9 * 7 * 11 * 19) := by
  have e : (9 * 7 * 11 * 19) ^ 2 = 3 ^ 4 * 7 ^ 2 * 11 ^ 2 * 19 ^ 2 := by norm_num
  have hs : σ 1 ((9 * 7 * 11 * 19) ^ 2) = 121 * 57 * 133 * 381 := by
    rw [e, isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      isMultiplicative_sigma.map_mul_of_coprime (by norm_num),
      sigma_one_sq_prime (by norm_num), sigma_one_sq_prime (by norm_num),
      sigma_one_sq_prime (by norm_num), sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
    simp [sum_range_succ]
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num [Nat.Coprime]⟩
  rw [hs]
  norm_num

end Strategy.Proofs
