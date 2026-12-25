module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Strategy.CanonicalForm
public import Strategy.Proofs.SigmaIncidence

/-!
# Quadratic-reciprocity orientation of the `σ`-digraph

If a prime `r` divides `σ 1 (q ^ (2 e))` for a prime `q ≠ r`, then `q` is a square modulo `r`
(`legendreSym r q = 1`).  For two primes `≡ 3 [MOD 4]`, reciprocity forbids a 2-cycle
`r ∣ σ(q ^ 2e)`, `q ∣ σ(r ^ 2f)`.

* `isSquare_zmod_of_dvd_sigma_even` (3.1, ring-theoretic form);
* `legendreSym_eq_one_of_dvd_sigma_even` (3.1);
* `no_two_cycle_three_mod_four` (3.2);
* `even_val_of_three_mod_four` and `no_two_cycle_odd_perfect` (3.3, odd perfect corollary).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions.Proofs Finset
open scoped sigma

/-- **3.1 (square form)**: if a prime `r` divides `σ 1 (q ^ (2 e))` with `q` prime, then
`q` is a square in `ZMod r`. -/
theorem isSquare_zmod_of_dvd_sigma_even {q r e : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hdvd : r ∣ σ 1 (q ^ (2 * e))) : IsSquare (q : ZMod r) := by
  have := Fact.mk hr
  have h0 : ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
  rw [sigma_one_prime_pow hq] at h0
  push_cast at h0
  have h1 : (q : ZMod r) ^ (2 * e + 1) = 1 := by
    have := geom_sum_mul (q : ZMod r) (2 * e + 1)
    rw [h0, zero_mul] at this
    exact (sub_eq_zero.mp this.symm)
  refine ⟨(q : ZMod r) ^ (e + 1), ?_⟩
  calc (q : ZMod r) = (q : ZMod r) ^ (2 * e + 1) * q := by rw [h1, one_mul]
    _ = (q : ZMod r) ^ (e + 1) * (q : ZMod r) ^ (e + 1) := by rw [← pow_succ, ← pow_add]; ring_nf

/-- **3.1**: for primes `q ≠ r`, `r ∣ σ 1 (q ^ (2 e))` implies `legendreSym r q = 1`. -/
theorem legendreSym_eq_one_of_dvd_sigma_even {q r e : ℕ} [Fact r.Prime] (hq : q.Prime)
    (hqr : q ≠ r) (hdvd : r ∣ σ 1 (q ^ (2 * e))) : legendreSym r (q : ℤ) = 1 := by
  have hr : r.Prime := Fact.out
  have hne : ((q : ℤ) : ZMod r) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hqr ((Nat.prime_dvd_prime_iff_eq hr hq).mp h).symm
  rw [legendreSym.eq_one_iff r hne, Int.cast_natCast]
  exact isSquare_zmod_of_dvd_sigma_even hq hr hdvd

/-- **3.2**: no 2-cycle between primes `≡ 3 [MOD 4]` in the digraph `q → r ⇔ r ∣ σ(q ^ 2e)`. -/
theorem no_two_cycle_three_mod_four {q r e f : ℕ} (hq : q.Prime) (hr : r.Prime)
    (hq4 : q % 4 = 3) (hr4 : r % 4 = 3) (h1 : r ∣ σ 1 (q ^ (2 * e)))
    (h2 : q ∣ σ 1 (r ^ (2 * f))) : False := by
  have := Fact.mk hq
  have := Fact.mk hr
  have hqr : q ≠ r := by
    rintro rfl
    exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (coprime_prime_sigma_one_prime_pow hq (2 * e))
      (dvd_refl q) h1)
  have a1 := legendreSym_eq_one_of_dvd_sigma_even (r := r) hq hqr h1
  have a2 := legendreSym_eq_one_of_dvd_sigma_even (r := q) hr (Ne.symm hqr) h2
  have hrec := legendreSym.quadratic_reciprocity_three_mod_four (p := q) (q := r) hq4 hr4
  rw [a1, a2] at hrec
  exact absurd hrec (by decide)

/-- **3.3 (a)**: in an odd perfect number, every prime `≡ 3 [MOD 4]` has even exponent. -/
theorem even_val_of_three_mod_four {n : ℕ} (P : OddPerfectParams n) {q : ℕ} (hq : q.Prime)
    (hq4 : q % 4 = 3) : Even (n.factorization q) := by
  refine even_val_of_ne_euler P hq ?_
  intro h
  have := P.hp4
  omega

/-- **3.3 (b)**: no 2-cycles among the primes `≡ 3 [MOD 4]` dividing an odd perfect number. -/
theorem no_two_cycle_odd_perfect {n : ℕ} (P : OddPerfectParams n) {q r : ℕ} (hq : q.Prime)
    (hr : r.Prime) (hq4 : q % 4 = 3) (hr4 : r % 4 = 3)
    (h1 : r ∣ σ 1 (q ^ n.factorization q)) (h2 : q ∣ σ 1 (r ^ n.factorization r)) : False := by
  obtain ⟨e, he⟩ := even_val_of_three_mod_four P hq hq4
  obtain ⟨f, hf⟩ := even_val_of_three_mod_four P hr hr4
  rw [he, ← two_mul] at h1
  rw [hf, ← two_mul] at h2
  exact no_two_cycle_three_mod_four hq hr hq4 hr4 h1 h2

end Strategy.Proofs
