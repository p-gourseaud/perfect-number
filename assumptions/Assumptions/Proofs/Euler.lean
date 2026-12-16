module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Assumptions.OddPerfect

/-!
# Preuve du théorème d'Euler sur les nombres parfaits impairs

Démontre `Assumptions.EulerOddPerfectStmt` (1747 / pub. 1849) sans `sorry` et décharge
la typeclass `Assumptions.AssumeEulerOddPerfect`.

Cf. `litterature/1849_Euler_Forme-parfaits-impairs.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-- Formule explicite de `σ 1 (p ^ e)` pour `p` premier. -/
theorem sigma_one_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = ∑ i ∈ range (e + 1), p ^ i := by
  simpa using (sigma_apply_prime_pow (k := 1) (i := e) hp)

/-- Multiplicativité de `σ 1` sur la factorisation première d'un entier non nul. -/
theorem sigma_one_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  exact isMultiplicative_sigma.map_prod (fun q ↦ q ^ n.factorization q) n.primeFactors
    fun p hp q hq hpq ↦
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _

private theorem sigma_one_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) (e : ℕ) :
    σ 1 (p ^ e) % 2 = (e + 1) % 2 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have hpow : p ^ (e + 1) % 2 = 1 := Nat.odd_iff.mp (hodd.pow)
    rw [hpow]
    omega

/-- Pour un premier impair `p`, `σ 1 (p ^ e)` est pair si et seulement si `e` est impair. -/
theorem even_sigma_one_prime_pow_iff {p : ℕ} (hp : p.Prime) (hodd : Odd p) (e : ℕ) :
    Even (σ 1 (p ^ e)) ↔ Odd e := by
  rw [Nat.even_iff, Nat.odd_iff, sigma_one_prime_pow_mod_two hp hodd e]
  omega

/-- Si `e` est impair et `p` est premier, alors `p + 1 ∣ σ 1 (p ^ e)`. -/
theorem one_add_dvd_sigma_one_prime_pow_of_odd {p : ℕ} (hp : p.Prime) {e : ℕ} (he : Odd e) :
    p + 1 ∣ σ 1 (p ^ e) := by
  rcases he with ⟨k, rfl⟩
  rw [sigma_one_prime_pow hp]
  induction k with
  | zero =>
    simp [sum_range_succ, add_comm]
  | succ k ih =>
    have hsplit : 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 2 := by omega
    rw [hsplit, sum_range_succ, sum_range_succ, add_assoc]
    refine dvd_add ih ?_
    have hpow : p ^ (2 * k + 1 + 1) + p ^ (2 * k + 1 + 1 + 1) =
        p ^ (2 * k + 1 + 1) * (p + 1) := by
      rw [pow_succ]
      ring
    rw [hpow]
    exact dvd_mul_left (p + 1) _

private theorem sigma_one_prime_pow_mod_four_of_mod_four_eq_one
    {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) % 4 = (e + 1) % 4 := by
  rw [sigma_one_prime_pow hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp4, one_pow]
    omega

private theorem odd_prod_of_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ s, Odd (f x)) : Odd (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self a s)).mul (ih fun x hx ↦ h x (mem_insert_of_mem hx))

/-- **Théorème d'Euler (1747 / pub. 1849)** : tout nombre parfait impair s'écrit
`n = p ^ α * m ^ 2` avec `p` premier, `gcd(p, m) = 1`, `p ≡ 1 [MOD 4]` et `α ≡ 1 [MOD 4]`. -/
theorem euler_odd_perfect : EulerOddPerfectStmt := by
  intro n hodd hperf
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hsigma : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) :=
    sigma_one_eq_prod_primeFactors hn0
  have h2dvd : 2 ∣ σ 1 n := by rw [hsigma]; exact dvd_mul_right 2 n
  have h4ndvd : ¬ (4 ∣ σ 1 n) := by
    intro h4
    rw [hsigma] at h4
    rcases h4 with ⟨k, hk⟩
    have hev : Even n := ⟨k, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) hev
  have hq_odd : ∀ q ∈ n.primeFactors, Odd q := by
    intro q hq
    have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    rcases Nat.even_or_odd q with hqev | hqod
    · exfalso
      have h2n : 2 ∣ n := dvd_trans (even_iff_two_dvd.mp hqev) hqdvd
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2n)
    · exact hqod
  let S : Finset ℕ := n.primeFactors.filter fun q ↦ Odd (n.factorization q)
  have hS_nonempty : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hall_odd : Odd (σ 1 n) := by
      rw [hprod]
      refine odd_prod_of_odd n.primeFactors _ fun q hq ↦ ?_
      have hqnot : q ∉ S := by simp [hS]
      have hqev_exp : ¬ Odd (n.factorization q) := by
        intro hqod_exp
        exact hqnot (mem_filter.mpr ⟨hq, hqod_exp⟩)
      have hnot_ev : ¬ Even (σ 1 (q ^ n.factorization q)) := by
        rw [even_sigma_one_prime_pow_iff (Nat.prime_of_mem_primeFactors hq) (hq_odd q hq)]
        exact hqev_exp
      exact Nat.not_even_iff_odd.mp hnot_ev
    exact (Nat.not_even_iff_odd.mpr hall_odd) (even_iff_two_dvd.mpr h2dvd)
  obtain ⟨p, hpS⟩ := hS_nonempty
  have hp_mem : p ∈ n.primeFactors := (mem_filter.mp hpS).1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hq_odd p hp_mem
  have hα_odd : Odd (n.factorization p) := (mem_filter.mp hpS).2
  have hS_unique : ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
    intro q hq hqp
    by_contra hq_not_ev
    have hq_odd_exp : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hq_not_ev
    have h2p : 2 ∣ σ 1 (p ^ n.factorization p) :=
      even_iff_two_dvd.mp ((even_sigma_one_prime_pow_iff hp_prime hp_odd _).mpr hα_odd)
    have h2q : 2 ∣ σ 1 (q ^ n.factorization q) :=
      even_iff_two_dvd.mp
        ((even_sigma_one_prime_pow_iff (Nat.prime_of_mem_primeFactors hq) (hq_odd q hq) _).mpr
          hq_odd_exp)
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hmul_dvd : σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
      rw [hprod]
      have hpair : ∏ x ∈ ({p, q} : Finset ℕ), σ 1 (x ^ n.factorization x) =
          σ 1 (p ^ n.factorization p) * σ 1 (q ^ n.factorization q) := by
        rw [prod_pair hqp.symm]
      rw [← hpair]
      exact prod_dvd_prod_of_subset {p, q} n.primeFactors _ hsub
    have h4 : 4 ∣ σ 1 n := dvd_trans (mul_dvd_mul h2p h2q) hmul_dvd
    exact h4ndvd h4
  let m : ℕ := ∏ q ∈ n.primeFactors.erase p, q ^ (n.factorization q / 2)
  have hcop : Nat.Coprime p m := by
    refine Nat.Coprime.prod_right fun q hq ↦ ?_
    have hqp : q ≠ p := (mem_erase.mp hq).1
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
    exact ((Nat.coprime_primes hp_prime hq_prime).mpr hqp.symm).pow_right _
  have hfact_eq : n = p ^ n.factorization p * m ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization, ← mul_prod_erase n.primeFactors _ hp_mem]
    congr 1
    dsimp only [m]
    rw [← prod_pow]
    refine prod_congr rfl fun q hq ↦ ?_
    have hq_ev : Even (n.factorization q) :=
      hS_unique q (mem_erase.mp hq).2 (mem_erase.mp hq).1
    rw [← pow_mul]
    congr 1
    rcases hq_ev with ⟨r, hr⟩
    omega
  have hp_sigma_dvd : σ 1 (p ^ n.factorization p) ∣ σ 1 n := by
    rw [hprod]
    exact dvd_prod_of_mem _ hp_mem
  have hp_not4 : ¬ (4 ∣ σ 1 (p ^ n.factorization p)) := fun h ↦ h4ndvd (dvd_trans h hp_sigma_dvd)
  have hp4 : p % 4 = 1 := by
    have hpm2 : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hcases with h1 | h3
    · exact h1
    · exfalso
      have h4_p1 : 4 ∣ p + 1 := by omega
      exact hp_not4 (dvd_trans h4_p1 (one_add_dvd_sigma_one_prime_pow_of_odd hp_prime hα_odd))
  have hα4 : n.factorization p % 4 = 1 := by
    have hmod := sigma_one_prime_pow_mod_four_of_mod_four_eq_one hp_prime hp4 (n.factorization p)
    have hα_m2 : n.factorization p % 2 = 1 := Nat.odd_iff.mp hα_odd
    have hnot0 : σ 1 (p ^ n.factorization p) % 4 ≠ 0 := by
      intro h0
      exact hp_not4 (Nat.dvd_of_mod_eq_zero h0)
    omega
  exact ⟨p, n.factorization p, m, hp_prime, hcop, hp4, hα4, hfact_eq⟩

/-- Décharge automatique de `AssumeEulerOddPerfect`. -/
instance : AssumeEulerOddPerfect := ⟨euler_odd_perfect⟩

end Assumptions.Proofs
