module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm

/-!
# Character parity laws for perfect numbers (mod 4/8, mod 3, small primes)

Elementary congruence constraints for `N = p ^ α * m ^ 2` with `σ(N) = 2 N`
(all valid for the Descartes spoof as well; they are constraints, not exclusions):
- `parity_law_mod8`, `forced_three_mod_four_prime`: mod-4/8 law and forced `r ≡ 3 [MOD 4]`;
- `mod_three_law`: parity of `#{q : q ≡ 1 [3], v_q(N) ≡ 1 [3]}` when `3 ∤ N`;
- `three_dvd_sigma_pow_two_mul_iff`, `five_dvd_sigma_pow_two_mul_iff`.
-/

public section

namespace Strategy.Proofs

open Strategy

open ArithmeticFunction Assumptions.Proofs Finset
open scoped sigma

/-- Number of primes `q ∣ m` with `q ≡ 1 [MOD 4]` and odd `v_q(m)`. -/
@[expose] def nuOneMod4 (m : ℕ) : ℕ :=
  (m.primeFactors.filter fun q => q % 4 = 1 ∧ Odd (m.factorization q)).card

/-- Alternating geometric sum in a commutative ring. -/
theorem sum_neg_one_pow_range_odd {R : Type*} [CommRing R] (e : ℕ) :
    ∑ i ∈ range (2 * e + 1), (-1 : R) ^ i = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      Odd.neg_one_pow ⟨e, rfl⟩, Even.neg_one_pow ⟨e + 1, by ring⟩]
    ring

/-- `σ(q^{2e})` in `ZMod 4`, `q` an odd prime. -/
theorem sigma_pow_two_mul_zmod4 {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) (e : ℕ) :
    ((σ 1 (q ^ (2 * e)) : ℕ) : ZMod 4) = if q % 4 = 1 ∧ Odd e then -1 else 1 := by
  rw [sigma_one_prime_pow hq, Nat.cast_sum]
  simp only [Nat.cast_pow]
  have hqc : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h4 with h | h
  · rw [hqc, h]
    simp only [Nat.cast_one, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    rcases Nat.even_or_odd e with ⟨f, rfl⟩ | ⟨f, rfl⟩
    · have : ¬ Odd (f + f) := by simp
      simp only [true_and, this, ite_false]
      push_cast
      rw [show (2 * (f + f) + 1 : ZMod 4) = 4 * f + 1 by ring,
        show (4 : ZMod 4) = 0 from rfl]
      simp
    · simp only [true_and, show Odd (2 * f + 1) from ⟨f, rfl⟩, ite_true]
      push_cast
      rw [show (2 * (2 * f + 1) + 1 : ZMod 4) = 4 * f + 3 by ring,
        show (4 : ZMod 4) = 0 from rfl]
      simp
      decide
  · have h31 : q % 4 ≠ 1 := by omega
    simp only [h31, false_and, ite_false]
    rw [hqc, h]
    have h3 : ((3 : ℕ) : ZMod 4) = -1 := by decide
    rw [h3]
    exact sum_neg_one_pow_range_odd e


/-- `σ(m²) ≡ (-1)^{ν₁(m)} [MOD 4]` for odd `m`. -/
theorem sigma_sq_zmod4 {m : ℕ} (hm : Odd m) :
    ((σ 1 (m ^ 2) : ℕ) : ZMod 4) = (-1) ^ nuOneMod4 m := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hm20 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow m (by norm_num), Nat.cast_prod]
  have hfac : ∀ q ∈ m.primeFactors, ((σ 1 (q ^ ((m ^ 2).factorization q)) : ℕ) : ZMod 4) =
      if q % 4 = 1 ∧ Odd (m.factorization q) then -1 else 1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hqo : q % 2 = 1 := by
      obtain ⟨c, hc⟩ := hm
      obtain ⟨d, hd⟩ := hqm
      rcases Nat.even_or_odd q with ⟨r, hr⟩ | ho
      · exfalso
        have : Even (q * d) := ⟨r * d, by rw [hr]; ring⟩
        rw [← hd] at this
        exact (Nat.not_even_iff_odd.mpr ⟨c, hc⟩) this
      · exact Nat.odd_iff.mp ho
    rw [Nat.factorization_pow]
    simpa using sigma_pow_two_mul_zmod4 hqp hqo (m.factorization q)
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one]
  simp only [mul_one]
  rfl

/-- Euler factor: for `p = 4a+1` prime and `α = 4t+1`, `σ(p^α) = 2 S` with
`S ≡ 2 (a + t) + 1 [MOD 4]`. -/
theorem euler_half_sigma_zmod4 {p a : ℕ} (hp : p.Prime) (hpa : p = 4 * a + 1) (t : ℕ) :
    ∃ S : ℕ, σ 1 (p ^ (4 * t + 1)) = 2 * S ∧ (S : ZMod 4) = 2 * ((a + t : ℕ) : ZMod 4) + 1 := by
  have hgeom : ∀ (x : ℕ) (k : ℕ),
      ∑ i ∈ range (2 * k), x ^ i = (1 + x) * ∑ j ∈ range k, x ^ (2 * j) := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      ring
  refine ⟨(2 * a + 1) * ∑ j ∈ range (2 * t + 1), p ^ (2 * j), ?_, ?_⟩
  · rw [sigma_one_prime_pow hp, show 4 * t + 1 + 1 = 2 * (2 * t + 1) by ring, hgeom, hpa]
    ring
  · have hT : ((∑ j ∈ range (2 * t + 1), p ^ (2 * j) : ℕ) : ZMod 4) = 2 * t + 1 := by
      push_cast
      have hpc : (p : ZMod 4) = 1 := by
        rw [hpa]; push_cast
        rw [show (4 : ZMod 4) = 0 from rfl]; simp
      simp [hpc]
    push_cast at hT ⊢
    rw [hT]
    have h4 : (4 : ZMod 4) = 0 := rfl
    linear_combination ((a : ZMod 4) * t) * h4

theorem zmod4_two_mul_add_one_of_even {x : ℕ} (hx : Even x) :
    2 * (x : ZMod 4) + 1 = 1 := by
  obtain ⟨c, rfl⟩ := hx
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination (c : ZMod 4) * h4

theorem zmod4_two_mul_add_one_of_odd {x : ℕ} (hx : Odd x) :
    2 * (x : ZMod 4) + 1 = -1 := by
  obtain ⟨c, rfl⟩ := hx
  push_cast
  have h4 : (4 : ZMod 4) = 0 := rfl
  linear_combination ((c : ZMod 4) + 1) * h4

theorem zmod4_sq_of_odd {m : ℕ} (hm : Odd m) : ((m : ZMod 4)) ^ 2 = 1 := by
  have hc : (m : ZMod 4) = ((m % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod m 4).symm
  have h4 : m % 4 = 1 ∨ m % 4 = 3 := by
    have := Nat.odd_iff.mp hm
    omega
  rcases h4 with h | h <;> rw [hc, h] <;> decide

/-- **Mod-4/8 parity law.** For `N = p^α m²` perfect, `p` prime, `p ≡ α ≡ 1 [MOD 4]`, `m` odd,
`gcd(p, m) = 1`: with `ν₁ = #{q ∣ m prime, q ≡ 1 [MOD 4], v_q(m) odd}`,
`Even ν₁ ↔ (p ≡ 1 ∧ α ≡ 1) ∨ (p ≡ 5 ∧ α ≡ 5) [MOD 8]`. -/
theorem parity_law_mod8 {p α m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hm : Odd m) (hcop : Nat.Coprime p m)
    (hperf : σ 1 (p ^ α * m ^ 2) = 2 * (p ^ α * m ^ 2)) :
    Even (nuOneMod4 m) ↔ (p % 8 = 1 ∧ α % 8 = 1) ∨ (p % 8 = 5 ∧ α % 8 = 5) := by
  obtain ⟨a, ha⟩ : ∃ a, p = 4 * a + 1 := ⟨p / 4, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, α = 4 * t + 1 := ⟨α / 4, by omega⟩
  subst ht
  obtain ⟨S, hS, hSc⟩ := euler_half_sigma_zmod4 hp ha t
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ hcop), hS] at hperf
  have hmul : S * σ 1 (m ^ 2) = p ^ (4 * t + 1) * m ^ 2 := by
    have : 2 * (S * σ 1 (m ^ 2)) = 2 * (p ^ (4 * t + 1) * m ^ 2) := by
      rw [← hperf]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  have hc := congrArg (fun x : ℕ => (x : ZMod 4)) hmul
  simp only [Nat.cast_mul, Nat.cast_pow] at hc
  rw [hSc, sigma_sq_zmod4 hm, zmod4_sq_of_odd hm] at hc
  have hpc : (p : ZMod 4) = 1 := by
    rw [ha]; push_cast
    rw [show (4 : ZMod 4) = 0 from rfl]; simp
  rw [hpc] at hc
  simp only [one_pow, mul_one] at hc
  have key : Even (nuOneMod4 m) ↔ Even (a + t) := by
    rcases Nat.even_or_odd (nuOneMod4 m) with hν | hν <;>
      rcases Nat.even_or_odd (a + t) with hat | hat
    · exact iff_of_true hν hat
    · rw [zmod4_two_mul_add_one_of_odd hat, hν.neg_one_pow] at hc
      exact absurd hc (by decide)
    · rw [zmod4_two_mul_add_one_of_even hat, hν.neg_one_pow] at hc
      exact absurd hc (by decide)
    · exact iff_of_false (Nat.not_even_iff_odd.mpr hν) (Nat.not_even_iff_odd.mpr hat)
  rw [key, Nat.even_iff]
  omega


/-- Corollary of the mod-8 law: mixed residues `(p, α) ≡ (5, 1)` or `(1, 5) [MOD 8]` force a prime
`q ≡ 1 [MOD 4]` with odd `v_q(m)`. -/
theorem exists_prime_one_mod_four_odd_val {p α m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hα4 : α % 4 = 1) (hm : Odd m) (hcop : Nat.Coprime p m)
    (hperf : σ 1 (p ^ α * m ^ 2) = 2 * (p ^ α * m ^ 2))
    (hmix : (p % 8 = 5 ∧ α % 8 = 1) ∨ (p % 8 = 1 ∧ α % 8 = 5)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 1 ∧ Odd (m.factorization q) := by
  have hlaw := parity_law_mod8 hp hp4 hα4 hm hcop hperf
  have hne : nuOneMod4 m ≠ 0 := by
    intro h0
    have : Even (nuOneMod4 m) := by rw [h0]; exact ⟨0, rfl⟩
    have := hlaw.mp this
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  rw [Finset.mem_filter] at hq
  exact ⟨q, Nat.prime_of_mem_primeFactors hq.1, Nat.dvd_of_mem_primeFactors hq.1, hq.2.1, hq.2.2⟩

/-- Specialization: `p ≡ 5`, `α ≡ 1 [MOD 8]`. -/
theorem exists_prime_one_mod_four_odd_val_of_mod8 {p α m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hα4 : α % 4 = 1) (hm : Odd m) (hcop : Nat.Coprime p m)
    (hperf : σ 1 (p ^ α * m ^ 2) = 2 * (p ^ α * m ^ 2))
    (hp8 : p % 8 = 5) (hα8 : α % 8 = 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 1 ∧ Odd (m.factorization q) :=
  exists_prime_one_mod_four_odd_val hp hp4 hα4 hm hcop hperf (Or.inl ⟨hp8, hα8⟩)

/-- A positive integer `≡ 3 [MOD 4]` has a prime factor `≡ 3 [MOD 4]` to an odd power. -/
theorem exists_prime_three_mod_four_odd_factorization {x : ℕ} (hx : x % 4 = 3) :
    ∃ r : ℕ, r.Prime ∧ r % 4 = 3 ∧ Odd (x.factorization r) := by
  have hx0 : x ≠ 0 := by rintro rfl; omega
  by_contra hcon
  push Not at hcon
  have hprod : ((x : ℕ) : ZMod 4) = ∏ r ∈ x.primeFactors, ((r : ZMod 4)) ^ (x.factorization r) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx0]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hone : ∀ r ∈ x.primeFactors, ((r : ZMod 4)) ^ (x.factorization r) = 1 := by
    intro r hr
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hrx : r ∣ x := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r % 2 = 1 := by
      rcases hrp.eq_two_or_odd with h2 | h2
      · exfalso
        subst h2
        obtain ⟨d, hd⟩ := hrx
        omega
      · exact h2
    have hrc : (r : ZMod 4) = ((r % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod r 4).symm
    have h4 : r % 4 = 1 ∨ r % 4 = 3 := by omega
    rcases h4 with h | h
    · rw [hrc, h]; simp
    · have hev : Even (x.factorization r) := by
        exact hcon r hrp h
      rw [hrc, h]
      have h3 : ((3 : ℕ) : ZMod 4) = -1 := by decide
      rw [h3]
      exact hev.neg_one_pow
  rw [Finset.prod_congr rfl hone, Finset.prod_const_one] at hprod
  have := (ZMod.natCast_eq_natCast_iff' x 1 4).mp (by simpa using hprod)
  omega

/-- `q ≡ 1 [MOD 4]`, `e` odd: some prime `r ≡ 3 [MOD 4]` divides `σ(q^{2e})` to an odd power. -/
theorem exists_prime_three_mod_four_odd_val_sigma {q e : ℕ} (hq : q.Prime) (hq4 : q % 4 = 1)
    (he : Odd e) :
    ∃ r : ℕ, r.Prime ∧ r % 4 = 3 ∧ Odd ((σ 1 (q ^ (2 * e))).factorization r) := by
  have hc := sigma_pow_two_mul_zmod4 hq (by omega) e
  simp only [hq4, he, and_self, ite_true] at hc
  have h3 : (σ 1 (q ^ (2 * e))) % 4 = 3 := by
    have := (ZMod.natCast_eq_natCast_iff' (σ 1 (q ^ (2 * e))) 3 4).mp (by rw [hc]; decide)
    omega
  exact exists_prime_three_mod_four_odd_factorization h3

/-- `σ(q^{2 v_q(m)}) ∣ σ(m²)` for each prime `q ∣ m`. -/
theorem sigma_pow_dvd_sigma_sq {m q : ℕ} (hm : m ≠ 0) (hq : q ∈ m.primeFactors) :
    σ 1 (q ^ (2 * m.factorization q)) ∣ σ 1 (m ^ 2) := by
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hm), Nat.primeFactors_pow m (by norm_num)]
  have := Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ ((m ^ 2).factorization q))) hq
  simpa [Nat.factorization_pow] using this

/-- **L1 + L2 chain.** Under mixed residues `(p, α) ≡ (5, 1)` or `(1, 5) [MOD 8]`, `m` has a prime
`q ≡ 1 [MOD 4]` with odd `v_q(m)` and a prime `r ≡ 3 [MOD 4]` dividing `m` with
`v_r(σ(q^{2 v_q(m)}))` odd. -/
theorem forced_three_mod_four_prime {p α m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hα4 : α % 4 = 1) (hm : Odd m) (hcop : Nat.Coprime p m)
    (hperf : σ 1 (p ^ α * m ^ 2) = 2 * (p ^ α * m ^ 2))
    (hmix : (p % 8 = 5 ∧ α % 8 = 1) ∨ (p % 8 = 1 ∧ α % 8 = 5)) :
    ∃ q r : ℕ, q.Prime ∧ q ∣ m ∧ q % 4 = 1 ∧ Odd (m.factorization q) ∧
      r.Prime ∧ r % 4 = 3 ∧ r ∣ m ∧
      Odd ((σ 1 (q ^ (2 * m.factorization q))).factorization r) := by
  obtain ⟨q, hqp, hqm, hq4, hqo⟩ :=
    exists_prime_one_mod_four_odd_val hp hp4 hα4 hm hcop hperf hmix
  obtain ⟨r, hrp, hr4, hro⟩ := exists_prime_three_mod_four_odd_val_sigma hqp hq4 hqo
  refine ⟨q, r, hqp, hqm, hq4, hqo, hrp, hr4, ?_, hro⟩
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqm, hm0⟩
  have hrσ : r ∣ σ 1 (q ^ (2 * m.factorization q)) := by
    have hpos : 0 < (σ 1 (q ^ (2 * m.factorization q))).factorization r := hro.pos
    exact (hrp.dvd_iff_one_le_factorization (by
      intro h0; rw [h0] at hpos; simp at hpos)).mpr hpos
  have hrσm : r ∣ σ 1 (m ^ 2) := hrσ.trans (sigma_pow_dvd_sigma_sq hm0 hqmem)
  rw [isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow _ _ hcop)] at hperf
  have hr2 : r ∣ 2 * (p ^ α * m ^ 2) := by
    rw [← hperf]; exact Dvd.dvd.mul_left hrσm _
  rcases (Nat.Prime.dvd_mul hrp).mp hr2 with h2 | h2
  · have := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2
    omega
  · rcases (Nat.Prime.dvd_mul hrp).mp h2 with h3 | h3
    · have := (Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h3)
      omega
    · exact hrp.dvd_of_dvd_pow h3


/-! ### The mod-3 law for `3 ∤ N` -/

/-- Number of primes `q ∣ N` with `q ≡ 1 [MOD 3]` and `v_q(N) ≡ 1 [MOD 3]`. -/
@[expose] def nuOneMod3 (N : ℕ) : ℕ :=
  (N.primeFactors.filter fun q => q % 3 = 1 ∧ N.factorization q % 3 = 1).card

/-- Alternating geometric sum `∑_{i ≤ n} (-1)^i`. -/
theorem sum_neg_one_pow_range {R : Type*} [CommRing R] (n : ℕ) :
    ∑ i ∈ range (n + 1), (-1 : R) ^ i = if Even n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : Even n
    · have h' : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      have hodd : Odd (n + 1) := Nat.not_even_iff_odd.mp h'
      simp only [h, h', ite_true, ite_false, hodd.neg_one_pow]
      ring
    · have h' : Even (n + 1) := by rw [Nat.even_add_one]; exact h
      simp only [h, h', ite_true, ite_false, h'.neg_one_pow]
      ring

/-- `σ(q^a)` in `ZMod 3` for a prime `q ≢ 0 [MOD 3]`. -/
theorem sigma_pow_zmod3 {q : ℕ} (hq : q.Prime) (h3 : q % 3 ≠ 0) (a : ℕ) :
    ((σ 1 (q ^ a) : ℕ) : ZMod 3) =
      if q % 3 = 1 then ((a : ZMod 3) + 1) else if Even a then 1 else 0 := by
  rw [sigma_one_prime_pow hq, Nat.cast_sum]
  simp only [Nat.cast_pow]
  have hqc : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod q 3).symm
  have h12 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h12 with h | h
  · have hq1 : (q : ZMod 3) = 1 := by rw [hqc, h]; simp
    simp only [hq1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, h, ite_true]
    push_cast
    rfl
  · have h31 : q % 3 ≠ 1 := by omega
    have hq2 : (q : ZMod 3) = -1 := by rw [hqc, h]; decide
    rw [hq2, sum_neg_one_pow_range a]
    simp only [h31, ite_false]

/-- Per-prime facts used by the mod-3 law. -/
theorem sigma_pow_zmod3_of_ne_zero {q : ℕ} (hq : q.Prime) (h3 : q % 3 ≠ 0) (a : ℕ)
    (hne : ((σ 1 (q ^ a) : ℕ) : ZMod 3) ≠ 0) :
    ((σ 1 (q ^ a) : ℕ) : ZMod 3) = (if q % 3 = 1 ∧ a % 3 = 1 then -1 else 1) ∧
      ((q : ZMod 3)) ^ a = 1 := by
  rw [sigma_pow_zmod3 hq h3 a] at hne ⊢
  have hqc : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod q 3).symm
  have hac : (a : ZMod 3) = ((a % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod a 3).symm
  have h12 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases h12 with h | h
  · have hq1 : (q : ZMod 3) = 1 := by rw [hqc, h]; simp
    refine ⟨?_, by rw [hq1]; exact one_pow a⟩
    simp only [h, true_and, ite_true] at hne ⊢
    have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rw [hac] at hne ⊢
    rcases ha with ha | ha | ha
    · rw [ha]; decide
    · rw [ha]; decide
    · rw [ha] at hne; exact absurd (by decide) hne
  · have h31 : q % 3 ≠ 1 := by omega
    by_cases hev : Even a
    · refine ⟨by simp [hev, h31], ?_⟩
      have hq2 : (q : ZMod 3) = -1 := by rw [hqc, h]; decide
      rw [hq2]
      exact hev.neg_one_pow
    · exfalso
      apply hne
      simp [hev, h31]

/-- **Mod-3 law.** If `σ(N) = 2N` and `3 ∤ N`, then
`#{q ∣ N prime : q ≡ 1 [MOD 3], v_q(N) ≡ 1 [MOD 3]}` is odd. -/
theorem mod_three_law {N : ℕ} (hN : N ≠ 0) (h3 : ¬ 3 ∣ N) (hperf : σ 1 N = 2 * N) :
    Odd (nuOneMod3 N) := by
  have hq3 : ∀ q ∈ N.primeFactors, q % 3 ≠ 0 := by
    intro q hq h0
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have h3q : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hqp).mp this
    exact h3 (h3q ▸ hqN)
  have hNc : (N : ZMod 3) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact h3
  have hσc : ((σ 1 N : ℕ) : ZMod 3) ≠ 0 := by
    rw [hperf]; push_cast
    generalize (N : ZMod 3) = x at hNc ⊢
    revert x; decide
  have hσprod : ((σ 1 N : ℕ) : ZMod 3) =
      ∏ q ∈ N.primeFactors, ((σ 1 (q ^ N.factorization q) : ℕ) : ZMod 3) := by
    rw [sigma_one_eq_prod_primeFactors hN, Nat.cast_prod]
  have hNprod : (N : ZMod 3) = ∏ q ∈ N.primeFactors, ((q : ZMod 3)) ^ N.factorization q := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN]
    rw [Finsupp.prod, Nat.support_factorization]
    push_cast
    rfl
  have hne : ∀ q ∈ N.primeFactors, ((σ 1 (q ^ N.factorization q) : ℕ) : ZMod 3) ≠ 0 := by
    rw [hσprod] at hσc
    exact Finset.prod_ne_zero_iff.mp hσc
  have hfac : ∀ q ∈ N.primeFactors,
      ((σ 1 (q ^ N.factorization q) : ℕ) : ZMod 3) =
        (if q % 3 = 1 ∧ N.factorization q % 3 = 1 then -1 else 1) ∧
      ((q : ZMod 3)) ^ N.factorization q = 1 := fun q hq =>
    sigma_pow_zmod3_of_ne_zero (Nat.prime_of_mem_primeFactors hq) (hq3 q hq) _ (hne q hq)
  have hN1 : (N : ZMod 3) = 1 := by
    rw [hNprod, Finset.prod_congr rfl (fun q hq => (hfac q hq).2), Finset.prod_const_one]
  have hσ1 : ((σ 1 N : ℕ) : ZMod 3) = (-1) ^ nuOneMod3 N := by
    rw [hσprod, Finset.prod_congr rfl (fun q hq => (hfac q hq).1), Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one]
    simp only [mul_one]
    rfl
  have heq : ((-1 : ZMod 3)) ^ nuOneMod3 N = -1 := by
    rw [← hσ1, hperf]; push_cast; rw [hN1]; decide
  rcases Nat.even_or_odd (nuOneMod3 N) with hev | hod
  · rw [hev.neg_one_pow] at heq
    exact absurd heq (by decide)
  · exact hod


/-! ### Small-prime divisibility criteria for `σ(q^{2e})` -/

/-- If the base is `0` in `ZMod n` (and `n ≥ 2`... here `n = 3, 5`), `σ(q^a) ≡ 1`. -/
theorem sigma_pow_cast_of_cast_zero {q : ℕ} (hq : q.Prime) (n : ℕ) (hz : (q : ZMod n) = 0)
    (a : ℕ) : ((σ 1 (q ^ a) : ℕ) : ZMod n) = 1 := by
  rw [sigma_one_prime_pow hq, Nat.cast_sum, sum_range_succ']
  simp [hz]

/-- `3 ∣ σ(q^{2e}) ↔ q ≡ 1 [MOD 3] ∧ e ≡ 1 [MOD 3]`. -/
theorem three_dvd_sigma_pow_two_mul_iff {q : ℕ} (hq : q.Prime) (e : ℕ) :
    3 ∣ σ 1 (q ^ (2 * e)) ↔ q % 3 = 1 ∧ e % 3 = 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hqc : (q : ZMod 3) = ((q % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod q 3).symm
  have hec : (e : ZMod 3) = ((e % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod e 3).symm
  by_cases h0 : q % 3 = 0
  · have hz : (q : ZMod 3) = 0 := by rw [hqc, h0]; simp
    rw [sigma_pow_cast_of_cast_zero hq 3 hz]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · rw [sigma_pow_zmod3 hq h0]
    by_cases h1 : q % 3 = 1
    · simp only [h1, true_and, ite_true]
      push_cast
      rw [hec]
      rcases (by omega : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2) with h | h | h <;> rw [h] <;> decide
    · have hev : Even (2 * e) := ⟨e, by ring⟩
      simp only [h1, hev, false_and, ite_false, ite_true, iff_false]
      decide

/-- A nonzero, non-`1` element of `ZMod 5` has `x^(2e+1) ≠ 1`. -/
theorem zmod5_pow_odd_ne_one (x : ZMod 5) (h0 : x ≠ 0) (h1 : x ≠ 1) (e : ℕ) :
    x ^ (2 * e + 1) ≠ 1 := by
  have key : ∀ x : ZMod 5, x ≠ 0 → x ≠ 1 → x ^ 2 = 1 ∨ (x ^ 2 = -1 ∧ -x ≠ 1) := by decide
  rw [pow_succ, pow_mul]
  rcases key x h0 h1 with h | ⟨h, h'⟩
  · rw [h]; simpa using h1
  · rw [h]
    rcases neg_one_pow_eq_or (ZMod 5) e with h2 | h2 <;> rw [h2]
    · simpa using h1
    · simpa using h'

/-- `5 ∣ σ(q^{2e}) ↔ q ≡ 1 [MOD 5] ∧ e ≡ 2 [MOD 5]`. -/
theorem five_dvd_sigma_pow_two_mul_iff {q : ℕ} (hq : q.Prime) (e : ℕ) :
    5 ∣ σ 1 (q ^ (2 * e)) ↔ q % 5 = 1 ∧ e % 5 = 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have hqc : (q : ZMod 5) = ((q % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod q 5).symm
  have hec : (e : ZMod 5) = ((e % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod e 5).symm
  by_cases h0 : q % 5 = 0
  · have hz : (q : ZMod 5) = 0 := by rw [hqc, h0]; simp
    rw [sigma_pow_cast_of_cast_zero hq 5 hz]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; omega
  · by_cases h1 : q % 5 = 1
    · have hq1 : (q : ZMod 5) = 1 := by rw [hqc, h1]; simp
      rw [sigma_one_prime_pow hq, Nat.cast_sum]
      simp only [Nat.cast_pow, hq1, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
      push_cast
      rw [hec]
      simp only [h1, true_and]
      rcases (by omega : e % 5 = 0 ∨ e % 5 = 1 ∨ e % 5 = 2 ∨ e % 5 = 3 ∨ e % 5 = 4) with
        h | h | h | h | h <;> rw [h] <;> decide
    · have hx0 : (q : ZMod 5) ≠ 0 := by
        rw [hqc]
        rcases (by omega : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) with h | h | h <;> rw [h] <;> decide
      have hx1 : (q : ZMod 5) ≠ 1 := by
        rw [hqc]
        rcases (by omega : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) with h | h | h <;> rw [h] <;> decide
      have hgs := geom_sum_mul (q : ZMod 5) (2 * e + 1)
      rw [sigma_one_prime_pow hq, Nat.cast_sum]
      simp only [Nat.cast_pow]
      simp only [h1, false_and, iff_false]
      intro hz
      rw [hz, zero_mul] at hgs
      exact zmod5_pow_odd_ne_one _ hx0 hx1 e (sub_eq_zero.mp hgs.symm)


/-! ### Wrapper for the canonical parametrization -/

/-- The mod-4/8 parity law for an odd perfect number with canonical parameters `P`. -/
theorem parity_law_mod8_of_params {n : ℕ} (P : OddPerfectParams n) (hn : Odd n)
    (hperf : σ 1 n = 2 * n) :
    Even (nuOneMod4 P.m) ↔
      (P.p % 8 = 1 ∧ P.α % 8 = 1) ∨ (P.p % 8 = 5 ∧ P.α % 8 = 5) := by
  have hn' : n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
  have hmodd : Odd P.m := by
    rw [hn'] at hn
    have h2 : Odd (P.m ^ 2) := (Nat.odd_mul.mp hn).2
    by_contra hne
    have hev : Even P.m := Nat.not_odd_iff_even.mp hne
    exact (Nat.not_even_iff_odd.mpr h2) (Nat.even_pow.mpr ⟨hev, by norm_num⟩)
  rw [hn'] at hperf
  exact parity_law_mod8 P.hp_prime P.hp4 P.hα4 hmodd P.hcop hperf

end Strategy.Proofs
