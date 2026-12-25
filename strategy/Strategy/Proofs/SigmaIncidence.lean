module

public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Strategy.CanonicalForm
public import Strategy.Proofs.NagellLjunggren

/-!
# Sigma-incidence calculus for an odd perfect number

For an odd perfect number `n` with `a_q = n.factorization q`, the prime factorization of
`σ 1 n = 2 * n` yields the *valuation conservation law*
`∑_{q ∣ n} v_r (σ 1 (q ^ a_q)) = v_r n` for every odd prime `r`.

* `valuation_conservation` (1.2);
* `even_val_of_ne_euler` (1.4): `v_r n` is even for every prime `r ≠ p` (uses `OddPerfectParams`);
* `parity_cover` (1.5): an odd `r`-valuation of a `σ`-factor is never alone;
* `support_nonempty` (1.6): every prime `q ≥ 5` dividing `n`, `q ≠ p`, has a prime `r` with
  odd `v_r σ(q ^ a_q)` (Ljunggren);
* `pivot_parity` (1.8): the number of `q` with odd `v_p σ(q ^ a_q)` is odd.

Anti-spoof: 1.4 and 1.8 use primality of `p` (through `OddPerfectParams`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions.Proofs Finset
open scoped sigma

/-- **1.2 Valuation conservation**: for an odd perfect `n` and an odd prime `r`,
`∑_{q ∣ n} v_r (σ (q ^ a_q)) = v_r n`. -/
theorem valuation_conservation {n : ℕ} (_hodd : Odd n) (hperf : Nat.Perfect n)
    {r : ℕ} (_hr : r.Prime) (hr2 : r ≠ 2) :
    ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r =
      n.factorization r := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hsig : σ 1 n = 2 * n := by
    have h := (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).1 hperf
    rwa [sigma_one_apply]
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0]
    rfl
  have hne : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ≠ 0 := fun q hq =>
    (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  have h : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization r =
      (2 * n).factorization r := by rw [← hprod, hsig]
  rw [Nat.factorization_prod hne, sum_apply,
    Nat.factorization_mul two_ne_zero hn0, add_apply, Nat.prime_two.factorization,
    Finsupp.single_apply] at h
  simpa [hr2] using h


/-- Factorization of `n = p ^ α * m ^ 2` at a prime `r`. -/
private theorem factorization_euler_form {n : ℕ} (P : OddPerfectParams n) (r : ℕ) :
    n.factorization r = (if r = P.p then P.α else 0) + 2 * (P.s * P.u * P.v).factorization r := by
  have hs : P.s ≠ 0 := P.hs_pos.ne'
  have hu : P.u ≠ 0 := P.hu_pos.ne'
  have hv : P.v ≠ 0 := P.hv_pos.ne'
  have hm : P.s * P.u * P.v ≠ 0 := mul_ne_zero (mul_ne_zero hs hu) hv
  have hn : n = P.p ^ P.α * (P.s * P.u * P.v) ^ 2 := P.hn_eq
  have h1 : n.factorization r =
      (P.p ^ P.α * (P.s * P.u * P.v) ^ 2).factorization r := by rw [← hn]
  rw [h1, Nat.factorization_mul (pow_ne_zero _ P.hp_prime.ne_zero) (pow_ne_zero _ hm),
    add_apply, Nat.factorization_pow, Nat.factorization_pow, P.hp_prime.factorization]
  simp only [smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases h : P.p = r
  · simp [h]
  · simp [Ne.symm h]

/-- The Euler prime does not divide `m`. -/
private theorem factorization_m_euler {n : ℕ} (P : OddPerfectParams n) :
    (P.s * P.u * P.v).factorization P.p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd ((Nat.Prime.coprime_iff_not_dvd P.hp_prime).1 P.hcop)

/-- The Euler exponent is the exact `p`-adic valuation of `n`. -/
theorem factorization_euler_prime {n : ℕ} (P : OddPerfectParams n) :
    n.factorization P.p = P.α := by
  rw [factorization_euler_form P, factorization_m_euler P]
  simp

/-- **1.4** For every prime `r ≠ p` (`p` the Euler prime), `v_r n` is even. -/
theorem even_val_of_ne_euler {n : ℕ} (P : OddPerfectParams n) {r : ℕ} (_hr : r.Prime)
    (hrp : r ≠ P.p) : Even (n.factorization r) := by
  rw [factorization_euler_form P]
  simp only [hrp, ite_false, zero_add]
  exact even_two_mul _

/-- **1.8 Pivot parity**: with `p` the Euler prime, the number of `q ∣ n` such that
`v_p σ(q ^ a_q)` is odd is odd (the sum equals `α`, which is `≡ 1 [MOD 4]`). -/
theorem pivot_parity {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    Odd (n.primeFactors.filter
      fun q => Odd ((σ 1 (q ^ n.factorization q)).factorization P.p)).card := by
  have hp2 : P.p ≠ 2 := by
    intro h
    have := P.hp4
    omega
  have h := valuation_conservation hodd hperf P.hp_prime hp2
  rw [factorization_euler_prime P] at h
  rw [← Finset.odd_sum_iff_odd_card_odd (s := n.primeFactors)
    (fun q => (σ 1 (q ^ n.factorization q)).factorization P.p), h]
  have := P.hα4
  rw [Nat.odd_iff]
  omega

/-- **1.5 Parity cover**: for an odd prime `r ≠ p`, an odd `r`-valuation of a factor
`σ(q ^ a_q)` forces another `q' ≠ q` with the same property. -/
theorem parity_cover {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ P.p) {q : ℕ} (hq : q ∈ n.primeFactors)
    (hodd_q : Odd ((σ 1 (q ^ n.factorization q)).factorization r)) :
    ∃ q' ∈ n.primeFactors, q' ≠ q ∧ Odd ((σ 1 (q' ^ n.factorization q')).factorization r) := by
  by_contra hcon
  push Not at hcon
  have hcons := valuation_conservation hodd hperf hr hr2
  have hev := even_val_of_ne_euler P hr hrp
  rw [← hcons, ← Finset.add_sum_erase _ _ hq] at hev
  have hrest : Even (∑ x ∈ n.primeFactors.erase q,
      (σ 1 (x ^ n.factorization x)).factorization r) := by
    rw [Finset.even_sum_iff_even_card_odd]
    have hempty : (n.primeFactors.erase q).filter
        (fun x => Odd ((σ 1 (x ^ n.factorization x)).factorization r)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun x hx => ?_
      rw [mem_erase] at hx
      exact Nat.not_odd_iff_even.mpr (hcon x hx.2 hx.1)
    rw [hempty]
    simp only [Finset.card_empty]
    exact ⟨0, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hodd_q) ((Nat.even_add.mp hev).mpr hrest)


/-- `σ 1 (q ^ (2 e))` is odd for odd `q`. -/
private theorem odd_sigma_pow_even {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (e : ℕ) :
    Odd (σ 1 (q ^ (2 * e))) := by
  have hqo : Odd q := hq.odd_of_ne_two hq2
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : σ 1 (q ^ (2 * (e + 1))) =
        σ 1 (q ^ (2 * e)) + (q ^ (2 * e + 1) + q ^ (2 * e + 2)) := by
      rw [sigma_one_prime_pow hq, sigma_one_prime_pow hq,
        show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by ring, sum_range_succ, sum_range_succ]
      exact add_assoc _ _ _
    rw [h1]
    refine ih.add_even ?_
    have : Odd (q ^ (2 * e + 1)) := hqo.pow
    have h2 : Odd (q ^ (2 * e + 2)) := hqo.pow
    exact Odd.add_odd this h2

/-- **1.6 Support non-emptiness** (Ljunggren): for a prime `q ≥ 5` dividing `n`, `q ≠ p`,
some odd prime `r` has odd valuation in `σ(q ^ a_q)`. -/
theorem support_nonempty {n : ℕ} (P : OddPerfectParams n) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hqn : q ∣ n) (hqp : q ≠ P.p) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ Odd ((σ 1 (q ^ n.factorization q)).factorization r) := by
  have hn0 : n ≠ 0 := by
    intro h0
    have hn := P.hn_eq
    have hs := P.hs_pos
    have hu := P.hu_pos
    have hv := P.hv_pos
    have hp := P.hp_prime.pos
    have hpos : 0 < P.p ^ P.α * (P.s * P.u * P.v) ^ 2 := by positivity
    omega
  have hev := even_val_of_ne_euler P hq hqp
  obtain ⟨e, he⟩ := hev
  have hpos : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0 hqn
  have hq2 : q ≠ 2 := by omega
  by_contra hcon
  push Not at hcon
  have hsq : IsSquare (σ 1 (q ^ n.factorization q)) := by
    rw [Nat.isSquare_iff_even_factorization]
    intro r hr
    by_cases hr2 : r = 2
    · subst hr2
      have hodd : Odd (σ 1 (q ^ n.factorization q)) := by
        have := odd_sigma_pow_even hq hq2 e
        rwa [show n.factorization q = 2 * e by omega]
      have : ¬ 2 ∣ σ 1 (q ^ n.factorization q) := by
        rw [← even_iff_two_dvd]
        exact Nat.not_even_iff_odd.mpr hodd
      rw [Nat.factorization_eq_zero_of_not_dvd this]
      exact ⟨0, rfl⟩
    · exact hcon r hr hr2
  obtain ⟨x, hx⟩ := hsq
  exact no_sq_sigma_prime_pow_even_of_prime_ge_five (k := n.factorization q + 1) hq hq5
    (by rw [he]; exact ⟨e, by ring⟩) (by omega) (by rw [Nat.add_sub_cancel, hx, sq])


/-- **1.3** `v_r (σ (r ^ a)) = 0` for a prime `r`. -/
theorem valuation_sigma_self_pow {r : ℕ} (hr : r.Prime) (a : ℕ) :
    (σ 1 (r ^ a)).factorization r = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun h => hr.one_lt.ne' ?_
  exact Nat.eq_one_of_dvd_coprimes (coprime_prime_sigma_one_prime_pow hr a) (dvd_refl r) h

/-- **1.7a** For an odd prime `r ≠ p`, the number of `q ∣ n` with odd `v_r σ(q ^ a_q)` is even. -/
theorem even_card_odd_support {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hrp : r ≠ P.p) :
    Even (n.primeFactors.filter
      fun q => Odd ((σ 1 (q ^ n.factorization q)).factorization r)).card := by
  rw [← Finset.even_sum_iff_even_card_odd (s := n.primeFactors)
    (fun q => (σ 1 (q ^ n.factorization q)).factorization r),
    valuation_conservation hodd hperf hr hr2]
  exact even_val_of_ne_euler P hr hrp

/-- **1.7 Collision corollary**: for a prime `q ≥ 5`, `q ∣ n`, `q ≠ p`, there is an odd prime `r`
with odd `v_r σ(q ^ a_q)` and either `r = p` (pivot) or a second prime `q' ≠ q` collides on `r`. -/
theorem collision_or_pivot {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqn : q ∣ n)
    (hqp : q ≠ P.p) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ Odd ((σ 1 (q ^ n.factorization q)).factorization r) ∧
      (r = P.p ∨ ∃ q' ∈ n.primeFactors, q' ≠ q ∧
        Odd ((σ 1 (q' ^ n.factorization q')).factorization r)) := by
  obtain ⟨r, hr, hr2, hrodd⟩ := support_nonempty P hq hq5 hqn hqp
  refine ⟨r, hr, hr2, hrodd, ?_⟩
  by_cases hrp : r = P.p
  · exact Or.inl hrp
  · have hqmem : q ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, hqn, fun h => by
        have := P.hn_eq
        have hs := P.hs_pos
        have hu := P.hu_pos
        have hv := P.hv_pos
        have hp := P.hp_prime.pos
        have hpos : 0 < P.p ^ P.α * (P.s * P.u * P.v) ^ 2 := by positivity
        omega⟩
    exact Or.inr (parity_cover hodd hperf P hr hr2 hrp hqmem hrodd)

end Strategy.Proofs
