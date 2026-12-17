module

public import Assumptions.Proofs.Sylvester
public import Assumptions.Proofs.SylvesterOmega
public import Strategy.Proofs.GrunAndMinFac
public import Strategy.Proofs.OmegaSixAndLowerBound
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.CyclotomicAndGraph
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Socle pour `ω(n) ≥ 6` sous `15 ∣ n` (Kühnel 1949, passe 1)

Démontre intégralement en Lean 4 (**100 % sur `ℕ` / `ℤ`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :

## Bloc A — Socle `_k6`, abondance, découpage cyclotomique et vérificateurs `fuel : ℕ`
- Helpers arithmétiques et factorisation d'Euler (`_k6`) ;
- Bornes d'abondance (`abundancy_upper_bound_k6`, `abundancy_upper_bound_five_k6`,
  `abundancy_lower_bound_subset_k6`, `abundancy_bound_three_k6`, `non_euler_has_killer_successor_k6`,
  `euler_succ_mem_k6`) ;
- Identité cyclotomique sur `ℕ` (`div_sigma_prime_pow_cyclotomic_k6`), `phi5_not_square_k6`,
  et congruences de valuation modulo `9` et `25` (`v_mod_three_lt_k6`, `v_mod_five_lt_k6`) ;
- Vérificateurs `@[expose] def` dirigés par `fuel : ℕ` (`powModFuelK6`, `powModK6`, `isPrimeK6`,
  `smoothListK6`, `smoothUpToK6`) et leurs théorèmes de correction.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Polynomial
open scoped sigma

/-! ### Bloc A.1 — Auxiliaires arithmétiques et factorisation d'Euler (`_k6`) -/

theorem odd_of_dvd_odd_k6 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

theorem m_pos_k6 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

theorem sigma_one_eq_two_mul_k6 {n : ℕ} (hperf : Nat.Perfect n) :
    σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf

theorem self_le_sigma_one_k6 {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

theorem pred_mul_sigma_lt_mul_pow_k6 {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q - 1) * σ 1 (q ^ e) < q * q ^ e := by
  have hgeom := sigma_one_prime_pow_geom_eq hq e
  rw [pow_succ'] at hgeom
  omega

theorem odd_prime_mem_primeFactors_k6 {n q : ℕ} (hodd : Odd n) (hq : q ∈ n.primeFactors) :
    q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_dvd_odd_k6 hodd (Nat.dvd_of_mem_primeFactors hq)
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  exact ⟨hq_prime, hq_odd, by omega⟩

theorem odd_perfect_factorization_spec_k6 {n : ℕ} (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (P.p ∈ n.primeFactors ∧ n.factorization P.p = P.α ∧ 1 ≤ P.α) ∧
    (∀ q ∈ n.primeFactors, q ≠ P.p → Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q % 4 = 3 → q ≠ P.p ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hm0 : P.m ≠ 0 := (m_pos_k6 P).ne'
  have hp_mem : P.p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨P.hp_prime, ?_, hn0⟩
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
  have hn_fact_eq : ∀ q : ℕ, n.factorization q = P.α * P.p.factorization q + 2 * P.m.factorization q := by
    intro q
    conv_lhs => rw [P.hn_eq]
    rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm0)]
    simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hnp : n.factorization P.p = P.α := by
    rw [hn_fact_eq P.p, P.hp_prime.factorization_self, mul_one]
    have hmp : P.m.factorization P.p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (P.hp_prime.coprime_iff_not_dvd.mp P.hcop)
    rw [hmp, mul_zero, add_zero]
  have hnon_euler : ∀ q ∈ n.primeFactors, q ≠ P.p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq hqp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpq : P.p.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hq_prime P.hp_prime).mp h)
    have hnq : n.factorization q = 2 * P.m.factorization q := by
      rw [hn_fact_eq q, hpq, mul_zero, zero_add]
    have hnq1 : 1 ≤ n.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    exact ⟨⟨P.m.factorization q, by omega⟩, by omega⟩
  refine ⟨⟨hp_mem, hnp, hα1⟩, hnon_euler, fun q hq hq4 ↦ ?_⟩
  have hqp : q ≠ P.p := by have := P.hp4; omega
  exact ⟨hqp, hnon_euler q hq hqp⟩

theorem sigma_even_exp_factors_in_n_k6 {n q e r : ℕ} (hperf : Nat.Perfect n)
    (hq : q ∈ n.primeFactors) (hdvd_sigma : σ 1 (q ^ e) ∣ σ 1 (q ^ n.factorization q))
    (hr : r.Prime) (hr_odd : Odd r) (hr_dvd : r ∣ σ 1 (q ^ e)) :
    r ∈ n.primeFactors ∧ r ≠ q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← sigma_one_eq_two_mul_k6 hperf, sigma_one_eq_prod_primeFactors hn0]
    exact Finset.dvd_prod_of_mem _ hq
  have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd (dvd_trans hdvd_sigma hσ_dvd)
  have hr_n : r ∣ n := hr_odd.coprime_two_right.dvd_of_dvd_mul_left hr_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn0⟩
  have hrq : r ≠ q := by
    intro h
    subst h
    have hcop := coprime_prime_sigma_one_prime_pow hq_prime e
    exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hr_dvd)
  exact ⟨hr_mem, hrq⟩

theorem sigma_pow_sub_one_dvd_sigma_pow_k6 {q d e : ℕ} (hq : q.Prime) (hd : 3 ≤ d)
    (hdvd : d ∣ e + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ e) := by
  have hd_sub : d - 1 + 1 = d := by omega
  rcases hdvd with ⟨k, hk⟩
  refine ⟨∑ j ∈ Finset.range k, (q ^ d) ^ j, ?_⟩
  have h1 : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
    have h := sigma_one_prime_pow_geom_eq hq (d - 1)
    rwa [hd_sub] at h
  have hqd_sub : q ^ d - 1 = (q - 1) * σ 1 (q ^ (d - 1)) := by omega
  have h2 : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := sigma_one_prime_pow_geom_eq hq e
  have hgeom : ∀ A m : ℕ, 1 ≤ A → 1 + (A - 1) * ∑ j ∈ Finset.range m, A ^ j = A ^ m := by
    intro A m hA
    induction m with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
      have hA1 : 1 + (A - 1) = A := by omega
      calc
        A ^ m + (A - 1) * A ^ m = (1 + (A - 1)) * A ^ m := by ring
        _ = A * A ^ m := by rw [hA1]
        _ = A ^ m * A := mul_comm _ _
  have h3 := hgeom (q ^ d) k (Nat.one_le_pow d q hq.pos)
  rw [hqd_sub, ← pow_mul, ← hk] at h3
  have h4 : (q - 1) * σ 1 (q ^ e) =
      (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ Finset.range k, (q ^ d) ^ j) := by
    have heq : 1 + (q - 1) * σ 1 (q ^ e) =
        1 + (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ Finset.range k, (q ^ d) ^ j) := by
      rw [h2, ← h3]
      ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by have := hq.two_le; omega) h4

theorem prod_three_of_lt_k6 {q₁ q₂ q₃ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

theorem prod_four_of_lt_k6 {q₁ q₂ q₃ q₄ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ * f q₄ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

theorem prod_five_of_lt_k6 {q₁ q₂ q₃ q₄ q₅ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄, q₅} : Finset ℕ), f q =
      f q₁ * f q₂ * f q₃ * f q₄ * f q₅ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

theorem sigma_one_pow_one_k6 {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 1) = 1 + q := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

theorem sigma_one_pow_two_k6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

theorem sigma_one_pow_four_k6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

theorem sigma_one_pow_six_k6 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 6) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-! ### Bloc A.2 — Bornes d'abondance et graphe des successeurs (`_k6`) -/

theorem abundancy_upper_bound_k6 {n : ℕ} (hperf : Nat.Perfect n) :
    2 * (∏ q ∈ n.primeFactors, (q - 1)) < ∏ q ∈ n.primeFactors, q :=
  (abundancy_radical_totient_bound n hperf).2

theorem abundancy_upper_bound_exact_one_k6 {n q₀ : ℕ} (hperf : Nat.Perfect n)
    (hq₀ : q₀ ∈ n.primeFactors) (hne : (n.primeFactors.erase q₀).Nonempty) :
    2 * q₀ ^ n.factorization q₀ * (∏ q ∈ n.primeFactors.erase q₀, (q - 1)) <
      σ 1 (q₀ ^ n.factorization q₀) * (∏ q ∈ n.primeFactors.erase q₀, q) := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  set S : Finset ℕ := n.primeFactors.erase q₀
  have hprod_lt :
      ∏ q ∈ S, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ S, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one_k6 (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · exact pred_mul_sigma_lt_mul_pow_k6 (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  set A : ℕ := q₀ ^ n.factorization q₀
  set B : ℕ := σ 1 (q₀ ^ n.factorization q₀)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hA_pos : 0 < A := pow_pos hq₀_prime.pos _
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos (self_le_sigma_one_k6 hA_pos)
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hAn : A * (∏ q ∈ S, q ^ n.factorization q) = n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hq₀
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rw [hself] at h
    exact h
  have hBσ : B * (∏ q ∈ S, σ 1 (q ^ n.factorization q)) = 2 * n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_k6 hperf] at h
    exact h
  have hscaled := Nat.mul_lt_mul_of_pos_left hprod_lt hAB_pos
  have hmul :
      (2 * A * ∏ q ∈ S, (q - 1)) * n < (B * ∏ q ∈ S, q) * n := by
    calc
      (2 * A * ∏ q ∈ S, (q - 1)) * n
        = A * (∏ q ∈ S, (q - 1)) * (2 * n) := by ring
      _ = A * (∏ q ∈ S, (q - 1)) * (B * ∏ q ∈ S, σ 1 (q ^ n.factorization q)) := by rw [← hBσ]
      _ = A * B * ((∏ q ∈ S, (q - 1)) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ < A * B * ((∏ q ∈ S, q) * (∏ q ∈ S, q ^ n.factorization q)) := hscaled
      _ = B * (∏ q ∈ S, q) * (A * ∏ q ∈ S, q ^ n.factorization q) := by ring
      _ = (B * ∏ q ∈ S, q) * n := by rw [hAn]
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem abundancy_upper_bound_exact_two_k6 {n q₀ q₁ : ℕ} (hperf : Nat.Perfect n)
    (hq₀ : q₀ ∈ n.primeFactors) (hq₁ : q₁ ∈ n.primeFactors) (hne_q : q₀ ≠ q₁)
    (hne : ((n.primeFactors.erase q₀).erase q₁).Nonempty) :
    2 * q₀ ^ n.factorization q₀ * q₁ ^ n.factorization q₁ *
        (∏ q ∈ (n.primeFactors.erase q₀).erase q₁, (q - 1)) <
      σ 1 (q₀ ^ n.factorization q₀) * σ 1 (q₁ ^ n.factorization q₁) *
        (∏ q ∈ (n.primeFactors.erase q₀).erase q₁, q) := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  set S₀ : Finset ℕ := n.primeFactors.erase q₀
  set S : Finset ℕ := S₀.erase q₁
  have hq₁_S₀ : q₁ ∈ S₀ := Finset.mem_erase.mpr ⟨hne_q.symm, hq₁⟩
  have hprod_lt :
      ∏ q ∈ S, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ S, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_mem : q ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hq).2).2
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one_k6 (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · have hq_mem : q ∈ n.primeFactors := (mem_erase.mp (mem_erase.mp hq).2).2
      exact pred_mul_sigma_lt_mul_pow_k6 (Nat.prime_of_mem_primeFactors hq_mem) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  set A : ℕ := q₀ ^ n.factorization q₀ * q₁ ^ n.factorization q₁
  set B : ℕ := σ 1 (q₀ ^ n.factorization q₀) * σ 1 (q₁ ^ n.factorization q₁)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hq₁_prime : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
  have hA_pos : 0 < A := Nat.mul_pos (pow_pos hq₀_prime.pos _) (pow_pos hq₁_prime.pos _)
  have hB_pos : 0 < B := Nat.mul_pos
    (lt_of_lt_of_le (pow_pos hq₀_prime.pos _) (self_le_sigma_one_k6 (pow_pos hq₀_prime.pos _)))
    (lt_of_lt_of_le (pow_pos hq₁_prime.pos _) (self_le_sigma_one_k6 (pow_pos hq₁_prime.pos _)))
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hAn : A * (∏ q ∈ S, q ^ n.factorization q) = n := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hq₀
    have h2 := Finset.mul_prod_erase S₀ (fun q ↦ q ^ n.factorization q) hq₁_S₀
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rw [hself] at h1
    calc
      A * (∏ q ∈ S, q ^ n.factorization q)
        = q₀ ^ n.factorization q₀ * (q₁ ^ n.factorization q₁ * (∏ q ∈ S, q ^ n.factorization q)) := by ring
      _ = q₀ ^ n.factorization q₀ * (∏ q ∈ S₀, q ^ n.factorization q) := by rw [h2]
      _ = n := h1
  have hBσ : B * (∏ q ∈ S, σ 1 (q ^ n.factorization q)) = 2 * n := by
    have h1 := Finset.mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀
    have h2 := Finset.mul_prod_erase S₀ (fun q ↦ σ 1 (q ^ n.factorization q)) hq₁_S₀
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_k6 hperf] at h1
    calc
      B * (∏ q ∈ S, σ 1 (q ^ n.factorization q))
        = σ 1 (q₀ ^ n.factorization q₀) *
            (σ 1 (q₁ ^ n.factorization q₁) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ = σ 1 (q₀ ^ n.factorization q₀) * (∏ q ∈ S₀, σ 1 (q ^ n.factorization q)) := by rw [h2]
      _ = 2 * n := h1
  have hscaled := Nat.mul_lt_mul_of_pos_left hprod_lt hAB_pos
  have hmul : (2 * A * ∏ q ∈ S, (q - 1)) * n < (B * ∏ q ∈ S, q) * n := by
    calc
      (2 * A * ∏ q ∈ S, (q - 1)) * n
        = A * (∏ q ∈ S, (q - 1)) * (2 * n) := by ring
      _ = A * (∏ q ∈ S, (q - 1)) * (B * ∏ q ∈ S, σ 1 (q ^ n.factorization q)) := by rw [← hBσ]
      _ = A * B * ((∏ q ∈ S, (q - 1)) * (∏ q ∈ S, σ 1 (q ^ n.factorization q))) := by ring
      _ < A * B * ((∏ q ∈ S, q) * (∏ q ∈ S, q ^ n.factorization q)) := hscaled
      _ = B * (∏ q ∈ S, q) * (A * ∏ q ∈ S, q ^ n.factorization q) := by ring
      _ = (B * ∏ q ∈ S, q) * n := by rw [hAn]
  have hres : 2 * A * ∏ q ∈ S, (q - 1) < B * ∏ q ∈ S, q := Nat.lt_of_mul_lt_mul_right hmul
  simpa only [A, B, mul_assoc] using hres

theorem abundancy_lower_bound_subset_k6 {n : ℕ} (hperf : Nat.Perfect n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (L : ℕ → ℕ)
    (hL : ∀ q ∈ T, L q ≤ n.factorization q) :
    ∏ q ∈ T, σ 1 (q ^ L q) ≤ 2 * ∏ q ∈ T, q ^ L q := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hT_le :
      ∏ q ∈ T, (σ 1 (q ^ L q) * q ^ n.factorization q) ≤
        ∏ q ∈ T, (σ 1 (q ^ n.factorization q) * q ^ L q) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun q hq ↦ ?_
    exact abundancy_mono_prime_pow (Nat.prime_of_mem_primeFactors (hT hq)) (hL q hq)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hT_le
  have hsdiff_le :
      ∏ q ∈ n.primeFactors \ T, q ^ n.factorization q ≤
        ∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun q hq ↦ ?_
    exact self_le_sigma_one_k6
      (pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _)
  have hprod_mul := Nat.mul_le_mul hT_le hsdiff_le
  have hn_split :
      (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) * (∏ q ∈ T, q ^ n.factorization q) = n := by
    rw [Finset.prod_sdiff hT]
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact hself
  have hσ_split :
      (∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) *
          (∏ q ∈ T, σ 1 (q ^ n.factorization q)) = 2 * n := by
    rw [Finset.prod_sdiff hT, ← sigma_one_eq_prod_primeFactors hn0,
      sigma_one_eq_two_mul_k6 hperf]
  have hfinal : (∏ q ∈ T, σ 1 (q ^ L q)) * n ≤ (2 * ∏ q ∈ T, q ^ L q) * n := by
    calc
      (∏ q ∈ T, σ 1 (q ^ L q)) * n
        = (∏ q ∈ T, σ 1 (q ^ L q)) *
            ((∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) *
              (∏ q ∈ T, q ^ n.factorization q)) := by
            congr 1
            exact hn_split.symm
      _ = ((∏ q ∈ T, σ 1 (q ^ L q)) * (∏ q ∈ T, q ^ n.factorization q)) *
            (∏ q ∈ n.primeFactors \ T, q ^ n.factorization q) := by ring
      _ ≤ ((∏ q ∈ T, σ 1 (q ^ n.factorization q)) * (∏ q ∈ T, q ^ L q)) *
            (∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) := hprod_mul
      _ = ((∏ q ∈ n.primeFactors \ T, σ 1 (q ^ n.factorization q)) *
            (∏ q ∈ T, σ 1 (q ^ n.factorization q))) * (∏ q ∈ T, q ^ L q) := by ring
      _ = (2 * n) * (∏ q ∈ T, q ^ L q) := by rw [hσ_split]
      _ = (2 * ∏ q ∈ T, q ^ L q) * n := by ring
  exact Nat.le_of_mul_le_mul_right hfinal hpos

private theorem mul_pred_le_of_le_k6 {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ (b - 1) * a := by
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have h1 : b * (a - 1) + b = b * a := by
    calc
      b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [ha1]
  have h2 : (b - 1) * a + a = b * a := by
    calc
      (b - 1) * a + a = (b - 1 + 1) * a := by ring
      _ = b * a := by rw [hb1]
  omega

private theorem prod_abundancy_mono_list_k6 : ∀ (l₁ l₂ : List ℕ) (hlen : l₁.length = l₂.length),
    (∀ i (h : i < l₁.length), l₂[i]'(hlen ▸ h) ≤ l₁[i]) →
    (∀ x ∈ l₂, 2 ≤ x) →
    l₁.prod * (l₂.map (· - 1)).prod ≤ (l₁.map (· - 1)).prod * l₂.prod
  | [], [], _, _, _ => by simp only [List.prod_nil, List.map_nil, mul_one, le_refl]
  | _ :: _, [], hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | [], _ :: _, hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | a :: t₁, b :: t₂, hlen, hle, hb2 => by
    have hlen' : t₁.length = t₂.length := by
      simp only [List.length_cons] at hlen; omega
    have hb_ge2 : 2 ≤ b := hb2 b List.mem_cons_self
    have hba : b ≤ a := hle 0 (by simp only [List.length_cons]; omega)
    have hstep : a * (b - 1) ≤ (a - 1) * b := mul_pred_le_of_le_k6 hb_ge2 hba
    have hih := prod_abundancy_mono_list_k6 t₁ t₂ hlen'
      (fun i hi ↦ hle (i + 1) (by simp only [List.length_cons]; omega))
      (fun x hx ↦ hb2 x (List.mem_cons_of_mem b hx))
    simp only [List.map_cons, List.prod_cons]
    calc
      a * t₁.prod * ((b - 1) * (t₂.map (· - 1)).prod)
        = (a * (b - 1)) * (t₁.prod * (t₂.map (· - 1)).prod) := by ring
      _ ≤ ((a - 1) * b) * ((t₁.map (· - 1)).prod * t₂.prod) := Nat.mul_le_mul hstep hih
      _ = (a - 1) * (t₁.map (· - 1)).prod * (b * t₂.prod) := by ring

private theorem list_prod_pos_k6 : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp only [List.prod_nil]; decide
  | a :: t, h => by
    simp only [List.prod_cons]
    exact Nat.mul_pos (h a List.mem_cons_self)
      (list_prod_pos_k6 t fun x hx ↦ h x (List.mem_cons_of_mem a hx))

theorem abundancy_exact_mono_contra_k6 {A B : ℕ} {L G : List ℕ}
    (hab : 2 * A * (L.map (· - 1)).prod < B * L.prod)
    (hlen : L.length = G.length)
    (hdom : ∀ i (hi : i < L.length), G[i] ≤ L[i])
    (hG2 : ∀ x ∈ G, 2 ≤ x)
    (hG_rat : B * G.prod ≤ 2 * A * (G.map (· - 1)).prod) : False := by
  have hmono : L.prod * (G.map (· - 1)).prod ≤ (L.map (· - 1)).prod * G.prod :=
    prod_abundancy_mono_list_k6 L G hlen hdom hG2
  have hG_pred_pos : 0 < (G.map (· - 1)).prod := by
    refine list_prod_pos_k6 _ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := hG2 x hx
    omega
  have hcontra :
      (B * L.prod) * (G.map (· - 1)).prod < (B * L.prod) * (G.map (· - 1)).prod := by
    calc
      (B * L.prod) * (G.map (· - 1)).prod
        = B * (L.prod * (G.map (· - 1)).prod) := by ring
      _ ≤ B * ((L.map (· - 1)).prod * G.prod) := Nat.mul_le_mul_left B hmono
      _ = (B * G.prod) * (L.map (· - 1)).prod := by ring
      _ ≤ (2 * A * (G.map (· - 1)).prod) * (L.map (· - 1)).prod :=
          Nat.mul_le_mul_right _ hG_rat
      _ = (2 * A * (L.map (· - 1)).prod) * (G.map (· - 1)).prod := by ring
      _ < (B * L.prod) * (G.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hG_pred_pos
  exact lt_irrefl _ hcontra

theorem abundancy_upper_bound_five_k6 {n q₁ q₂ q₃ q₄ q₅ b₁ b₂ b₃ b₄ b₅ : ℕ}
    (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {q₁, q₂, q₃, q₄, q₅})
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hb₁ : 2 ≤ b₁ ∧ b₁ ≤ q₁) (hb₂ : 2 ≤ b₂ ∧ b₂ ≤ q₂) (hb₃ : 2 ≤ b₃ ∧ b₃ ≤ q₃)
    (hb₄ : 2 ≤ b₄ ∧ b₄ ≤ q₄) (hb₅ : 2 ≤ b₅ ∧ b₅ ≤ q₅)
    (hrat : b₁ * b₂ * b₃ * b₄ * b₅ ≤ 2 * ((b₁ - 1) * (b₂ - 1) * (b₃ - 1) * (b₄ - 1) * (b₅ - 1))) :
    False := by
  have hab := abundancy_upper_bound_k6 hperf
  rw [hpf, prod_five_of_lt_k6 h12 h23 h34 h45, prod_five_of_lt_k6 h12 h23 h34 h45] at hab
  refine abundancy_exact_mono_contra_k6 (A := 1) (B := 1)
    (L := [q₁, q₂, q₃, q₄, q₅]) (G := [b₁, b₂, b₃, b₄, b₅]) ?_
    (by simp only [List.length_cons, List.length_nil]) ?_ ?_ ?_
  · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_assoc] using hab
  · intro i hi
    rcases i with _ | _ | _ | _ | _ | i
    · exact hb₁.2
    · exact hb₂.2
    · exact hb₃.2
    · exact hb₄.2
    · exact hb₅.2
    · simp only [List.length_cons, List.length_nil] at hi; omega
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hb₁.1
    · exact hb₂.1
    · exact hb₃.1
    · exact hb₄.1
    · exact hb₅.1
  · simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
      mul_assoc] using hrat

theorem abundancy_bound_three_k6 {n a b c la lb lc : ℕ}
    (hperf : Nat.Perfect n)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors) (hc : c ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c)
    (hla : la ≤ n.factorization a) (hlb : lb ≤ n.factorization b)
    (hlc : lc ≤ n.factorization c)
    (hgt : 2 * (a ^ la * b ^ lb * c ^ lc) < σ 1 (a ^ la) * σ 1 (b ^ lb) * σ 1 (c ^ lc)) :
    False := by
  let L : ℕ → ℕ := fun q ↦ if q = a then la else if q = b then lb else lc
  have hLa : L a = la := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLb : L b = lb := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLc : L c = lc := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hT : ({a, b, c} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have hL : ∀ q ∈ ({a, b, c} : Finset ℕ), L q ≤ n.factorization q := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · rwa [hLa]
    · rwa [hLb]
    · rwa [hLc]
  have hle := abundancy_lower_bound_subset_k6 hperf hT L hL
  rw [prod_three_of_lt_k6 hab hbc, prod_three_of_lt_k6 hab hbc, hLa, hLb, hLc] at hle
  omega

theorem abundancy_bound_four_k6 {n a b c d la lb lc ld : ℕ}
    (hperf : Nat.Perfect n)
    (ha : a ∈ n.primeFactors) (hb : b ∈ n.primeFactors)
    (hc : c ∈ n.primeFactors) (hd : d ∈ n.primeFactors)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hla : la ≤ n.factorization a) (hlb : lb ≤ n.factorization b)
    (hlc : lc ≤ n.factorization c) (hld : ld ≤ n.factorization d)
    (hgt : 2 * (a ^ la * b ^ lb * c ^ lc * d ^ ld) <
      σ 1 (a ^ la) * σ 1 (b ^ lb) * σ 1 (c ^ lc) * σ 1 (d ^ ld)) : False := by
  let L : ℕ → ℕ := fun q ↦ if q = a then la else if q = b then lb else if q = c then lc else ld
  have hLa : L a = la := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLb : L b = lb := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLc : L c = lc := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hLd : L d = ld := by dsimp only [L]; split_ifs <;> first | rfl | omega
  have hT : ({a, b, c, d} : Finset ℕ) ⊆ n.primeFactors := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hL : ∀ q ∈ ({a, b, c, d} : Finset ℕ), L q ≤ n.factorization q := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rwa [hLa]
    · rwa [hLb]
    · rwa [hLc]
    · rwa [hLd]
  have hle := abundancy_lower_bound_subset_k6 hperf hT L hL
  rw [prod_four_of_lt_k6 hab hbc hcd, prod_four_of_lt_k6 hab hbc hcd, hLa, hLb, hLc, hLd] at hle
  omega

theorem non_euler_has_killer_successor_k6 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {q : ℕ} (hq : q ∈ n.primeFactors) (hqp : q ≠ P.p) :
    ∃ d r : ℕ, d.Prime ∧ Odd d ∧ d ∣ n.factorization q + 1 ∧
      r ∈ n.primeFactors ∧ r ≠ q ∧ (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 ∧
      σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) := by
  obtain ⟨_, hnon_euler, _⟩ := odd_perfect_factorization_spec_k6 hperf P
  obtain ⟨hq_ev, _⟩ := hnon_euler q hq hqp
  obtain ⟨hq_prime, hq_odd, _⟩ := odd_prime_mem_primeFactors_k6 hodd hq
  have hsucc_odd : Odd (n.factorization q + 1) := by
    rcases hq_ev with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  set d : ℕ := (n.factorization q + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n.factorization q + 1 := Nat.minFac_dvd _
  have hd_odd : Odd d := odd_of_dvd_odd_k6 hsucc_odd hd_dvd
  have hd3 : 3 ≤ d := by
    have := hd_prime.two_le
    have := Nat.odd_iff.mp hd_odd
    omega
  obtain ⟨r, hr_prime, hr_dvd_phi, hr_mod⟩ :=
    zsigmondy_primitive_divisor q d hq_prime hq_odd hd3
  have hr_ne2 : r ≠ 2 := by
    intro h2
    rw [h2, Nat.mod_eq_of_lt (by omega : 2 < d)] at hr_mod
    omega
  have hr_odd : Odd r := hr_prime.odd_of_ne_two hr_ne2
  have hσ_sub_dvd : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) :=
    sigma_pow_sub_one_dvd_sigma_pow_k6 hq_prime hd3 hd_dvd
  have hr_dvd_σd : r ∣ σ 1 (q ^ (d - 1)) := by
    have hphi_dvd : (Polynomial.cyclotomic d ℤ).eval (q : ℤ) ∣ (σ 1 (q ^ (d - 1)) : ℤ) := by
      rw [cyclotomic_sigma_factorization q (d - 1) hq_prime]
      refine Finset.dvd_prod_of_mem _ ?_
      rw [Finset.mem_erase, Nat.mem_divisors]
      have hd_sub : d - 1 + 1 = d := by omega
      rw [hd_sub]
      exact ⟨by omega, dvd_rfl, by omega⟩
    exact Int.natCast_dvd_natCast.mp (dvd_trans hr_dvd_phi hphi_dvd)
  obtain ⟨hr_mem, hr_ne_q⟩ :=
    sigma_even_exp_factors_in_n_k6 hperf hq hσ_sub_dvd hr_prime hr_odd hr_dvd_σd
  have hd_dvd_r1 : d ∣ r - 1 := by
    refine ⟨r / d, ?_⟩
    have hdiv := Nat.div_add_mod r d
    have := hr_prime.two_le
    omega
  have h2_dvd_r1 : 2 ∣ r - 1 := by
    have := Nat.odd_iff.mp hr_odd
    omega
  have h2d_dvd_r1 : (2 * d) ∣ (r - 1) :=
    hd_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hd_dvd_r1
  have hpow_mod : q ^ d % r = 1 := by
    have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_prime (d - 1)
    have hd_sub : d - 1 + 1 = d := by omega
    rw [hd_sub] at hgeom
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_right hr_dvd_σd (q - 1)
    rw [← hgeom, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_prime.one_lt]
  exact ⟨d, r, hd_prime, hd_odd, hd_dvd, hr_mem, hr_ne_q, h2d_dvd_r1, hpow_mod, hσ_sub_dvd⟩

theorem euler_succ_mem_k6 {n : ℕ} (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    {r : ℕ} (hr : r.Prime) (hr_odd : Odd r) (hr_dvd : r ∣ P.p + 1) :
    r ∈ n.primeFactors ∧ r ≠ P.p := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have hσp_dvd : σ 1 (P.p ^ P.α) ∣ 2 * n := by
    refine ⟨σ 1 (P.m ^ 2), ?_⟩
    have hn_eq : 2 * n = 2 * (P.p ^ P.α * (P.s * P.u * P.v) ^ 2) := congrArg (2 * ·) P.hn_eq
    rw [P.hsigma_p, P.hsigma_m, hn_eq]
    ring
  have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd (dvd_trans hp1_dvd hσp_dvd)
  have hr_n : r ∣ n := hr_odd.coprime_two_right.dvd_of_dvd_mul_left hr_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn0⟩
  have hr_ne_p : r ≠ P.p := by
    intro heq
    rw [heq] at hr_dvd
    have h1 : P.p ∣ 1 := (Nat.dvd_add_right dvd_rfl).mp hr_dvd
    exact P.hp_prime.not_dvd_one h1
  exact ⟨hr_mem, hr_ne_p⟩

/-! ### Bloc A.3 — Découpage cyclotomique sur `ℕ`, `Φ₅` non carré et valuations mod `9` / `25` -/

theorem div_sigma_prime_pow_cyclotomic_k6 {p r : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hr : r.Prime) (hr_odd : Odd r) :
    ∃ A B : ℕ,
      σ 1 (p ^ (2 * r - 1)) = (p + 1) * A * B ∧
      (p - 1) * A = p ^ r - 1 ∧
      (p + 1) * B = p ^ r + 1 ∧
      Odd A ∧ Odd B ∧ 1 < A ∧ 1 < B ∧ Nat.Coprime A B := by
  have hp3 : 3 ≤ p := by
    have := hp.two_le; have := Nat.odd_iff.mp hp_odd; omega
  have hr3 : 3 ≤ r := by
    have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
  obtain ⟨k, hk⟩ := hr_odd
  have hk1 : 1 ≤ k := by omega
  let A : ℕ := σ 1 (p ^ (r - 1))
  let B : ℕ := 1 + ∑ j ∈ Finset.range k, p ^ (2 * j + 1) * (p - 1)
  have hA_eq : (p - 1) * A = p ^ r - 1 := by
    have hgeom := sigma_one_prime_pow_geom_eq hp (r - 1)
    have hr1 : r - 1 + 1 = r := by omega
    rw [hr1] at hgeom
    dsimp only [A]
    omega
  have hB_eq : (p + 1) * B = p ^ r + 1 := by
    have hmul : ∀ m : ℕ, (p + 1) * (1 + ∑ j ∈ Finset.range m, p ^ (2 * j + 1) * (p - 1)) =
        p ^ (2 * m + 1) + 1 := by
      intro m
      induction m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, mul_zero, zero_add,
          pow_one]
      | succ m ih =>
        rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
        have hstep : (p + 1) * (p ^ (2 * m + 1) * (p - 1)) =
            p ^ (2 * (m + 1) + 1) - p ^ (2 * m + 1) := by
          zify [show 1 ≤ p by omega,
            show p ^ (2 * m + 1) ≤ p ^ (2 * (m + 1) + 1) from
              Nat.pow_le_pow_right hp.pos (by omega)]
          ring
        have hle : p ^ (2 * m + 1) ≤ p ^ (2 * (m + 1) + 1) :=
          Nat.pow_le_pow_right hp.pos (by omega)
        have hpos_pow : 1 ≤ p ^ (2 * m + 1) := Nat.one_le_pow _ _ hp.pos
        rw [hstep]
        omega
    rw [hk]
    exact hmul k
  have hA_odd : Odd A := by
    have hne : ¬ Even A := by
      dsimp only [A]
      rw [even_sigma_one_prime_pow_iff hp hp_odd]
      have : Even (r - 1) := Nat.even_iff.mpr (by omega)
      exact Nat.not_odd_iff_even.mpr this
    exact Nat.not_even_iff_odd.mp hne
  have hB_odd : Odd B := by
    have hev_sum : Even (∑ j ∈ Finset.range k, p ^ (2 * j + 1) * (p - 1)) := by
      apply Finset.even_sum
      intro j _
      have hp1_ev : Even (p - 1) := Nat.even_iff.mpr (by have := Nat.odd_iff.mp hp_odd; omega)
      exact hp1_ev.mul_left _
    rcases hev_sum with ⟨t, ht⟩
    exact ⟨t, by dsimp only [B]; omega⟩
  have hA_gt1 : 1 < A := by
    have hpow_ge : 1 ≤ p ^ (r - 1) := Nat.one_le_pow _ _ hp.pos
    have hlt : p ^ (r - 1) < A := by
      dsimp only [A]
      rw [sigma_one_prime_pow hp, Finset.sum_range_succ]
      have hpos0 : 0 < ∑ i ∈ Finset.range (r - 1), p ^ i :=
        Finset.sum_pos (fun i _ ↦ pow_pos hp.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
      omega
    omega
  have hB_gt1 : 1 < B := by
    have h0_mem : 0 ∈ Finset.range k := Finset.mem_range.mpr hk1
    have hterm : p ^ (2 * 0 + 1) * (p - 1) ≤ ∑ j ∈ Finset.range k, p ^ (2 * j + 1) * (p - 1) :=
      Finset.single_le_sum (f := fun j ↦ p ^ (2 * j + 1) * (p - 1))
        (fun _ _ ↦ Nat.zero_le _) h0_mem
    have hge : 1 ≤ p ^ (2 * 0 + 1) * (p - 1) :=
      Nat.mul_pos (pow_pos hp.pos _) (by omega)
    dsimp only [B]
    omega
  have hσ_eq : σ 1 (p ^ (2 * r - 1)) = (p + 1) * A * B := by
    have hgeom := sigma_one_prime_pow_geom_eq hp (2 * r - 1)
    have h2r : 2 * r - 1 + 1 = 2 * r := by omega
    rw [h2r] at hgeom
    have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
    have hprod_eq : (p ^ r - 1) * (p ^ r + 1) = p ^ (2 * r) - 1 := by
      zify [hpr_pos, Nat.one_le_pow (2 * r) p hp.pos]
      ring
    have hmul : (p - 1) * σ 1 (p ^ (2 * r - 1)) = (p - 1) * ((p + 1) * A * B) := by
      calc
        (p - 1) * σ 1 (p ^ (2 * r - 1)) = p ^ (2 * r) - 1 := by omega
        _ = (p ^ r - 1) * (p ^ r + 1) := hprod_eq.symm
        _ = ((p - 1) * A) * ((p + 1) * B) := by rw [hA_eq, hB_eq]
        _ = (p - 1) * ((p + 1) * A * B) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
  have hcop : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g : ℕ := Nat.gcd A B
    have hgA : g ∣ A := Nat.gcd_dvd_left A B
    have hgB : g ∣ B := Nat.gcd_dvd_right A B
    have hg_odd : Odd g := odd_of_dvd_odd_k6 hA_odd hgA
    have hg_sub : g ∣ p ^ r - 1 := hA_eq ▸ dvd_mul_of_dvd_right hgA (p - 1)
    have hg_add : g ∣ p ^ r + 1 := hB_eq ▸ dvd_mul_of_dvd_right hgB (p + 1)
    have hg_two : g ∣ 2 := by
      have hpr_pos : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.pos
      have hdiff : (p ^ r + 1) - (p ^ r - 1) = 2 := by omega
      rw [← hdiff]
      exact Nat.dvd_sub hg_add hg_sub
    have hle2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg_two
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_two (by decide)
    have := Nat.odd_iff.mp hg_odd
    omega
  exact ⟨A, B, hσ_eq, hA_eq, hB_eq, hA_odd, hB_odd, hA_gt1, hB_gt1, hcop⟩

theorem sigma_two_mul_sub_one_dvd_of_dvd_k6 {p r α : ℕ} (hp : p.Prime)
    (hr : 2 ≤ r) (hdvd : 2 * r ∣ α + 1) :
    σ 1 (p ^ (2 * r - 1)) ∣ σ 1 (p ^ α) :=
  sigma_pow_sub_one_dvd_sigma_pow_k6 hp (by omega) hdvd

theorem sigma_two_mul_sub_one_dvd_of_dvd_half_k6 {p r α : ℕ} (hp : p.Prime)
    (hr : 2 ≤ r) (h2 : 2 ∣ α + 1) (hdvd : r ∣ (α + 1) / 2) :
    σ 1 (p ^ (2 * r - 1)) ∣ σ 1 (p ^ α) := by
  refine sigma_two_mul_sub_one_dvd_of_dvd_k6 hp hr ?_
  rcases h2 with ⟨t, ht⟩
  have hdiv : (α + 1) / 2 = t := by
    rw [ht, Nat.mul_div_right _ (by decide)]
  rw [hdiv] at hdvd
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by rw [ht, hk, mul_assoc]⟩

theorem phi5_not_square_k6 {q : ℕ} (hq : 3 < q) :
    (2 * q ^ 2 + q) ^ 2 < 4 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) ∧
      4 * (1 + q + q ^ 2 + q ^ 3 + q ^ 4) < (2 * q ^ 2 + q + 1) ^ 2 := by
  have hq4 : 4 ≤ q := by omega
  constructor <;> nlinarith

theorem v_mod_three_lt_k6 {q : ℕ} :
    (q % 3 = 1 → (1 + q + q ^ 2) % 9 = 3) ∧
      (q % 3 = 2 → (1 + q + q ^ 2) % 3 = 1) := by
  constructor
  · intro h1
    have hlt : q % 9 < 9 := Nat.mod_lt q (by decide)
    have h9 : q % 9 = 1 ∨ q % 9 = 4 ∨ q % 9 = 7 := by omega
    rw [Nat.add_mod, Nat.add_mod 1 q, sq, Nat.mul_mod]
    rcases h9 with h | h | h <;> rw [h]
  · intro h2
    rw [Nat.add_mod, Nat.add_mod 1 q, sq, Nat.mul_mod, h2]

theorem v_mod_five_lt_k6 {q : ℕ} :
    (q % 5 = 1 → (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 5) ∧
      (q % 5 ≠ 0 → q % 5 ≠ 1 → (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 5 = 1) := by
  constructor
  · intro h1
    have hlt : q % 25 < 25 := Nat.mod_lt q (by decide)
    have h25 : q % 25 = 1 ∨ q % 25 = 6 ∨ q % 25 = 11 ∨ q % 25 = 16 ∨ q % 25 = 21 := by omega
    have hpow2 : q ^ 2 % 25 = (q % 25) * (q % 25) % 25 := by rw [sq, Nat.mul_mod]
    have hpow3 : q ^ 3 % 25 = (q ^ 2 % 25) * (q % 25) % 25 := by rw [pow_succ, Nat.mul_mod]
    have hpow4 : q ^ 4 % 25 = (q ^ 3 % 25) * (q % 25) % 25 := by rw [pow_succ, Nat.mul_mod]
    rw [Nat.add_mod (1 + q + q ^ 2 + q ^ 3), hpow4,
      Nat.add_mod (1 + q + q ^ 2), hpow3,
      Nat.add_mod (1 + q), hpow2,
      Nat.add_mod 1 q]
    rcases h25 with h | h | h | h | h <;> rw [h]
  · intro h0 h1
    have hlt : q % 5 < 5 := Nat.mod_lt q (by decide)
    have h5 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by omega
    have hpow2 : q ^ 2 % 5 = (q % 5) * (q % 5) % 5 := by rw [sq, Nat.mul_mod]
    have hpow3 : q ^ 3 % 5 = (q ^ 2 % 5) * (q % 5) % 5 := by rw [pow_succ, Nat.mul_mod]
    have hpow4 : q ^ 4 % 5 = (q ^ 3 % 5) * (q % 5) % 5 := by rw [pow_succ, Nat.mul_mod]
    rw [Nat.add_mod (1 + q + q ^ 2 + q ^ 3), hpow4,
      Nat.add_mod (1 + q + q ^ 2), hpow3,
      Nat.add_mod (1 + q), hpow2,
      Nat.add_mod 1 q]
    rcases h5 with h | h | h <;> rw [h]

/-! ### Bloc A.4 — Vérificateurs `Bool` dirigés par `fuel : ℕ` (`@[expose] def`) -/

@[expose] def powModFuelK6 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := powModFuelK6 f ((a * a) % m) (e / 2) m
      if e % 2 = 0 then half else (a * half) % m

@[expose] def powModK6 (a e m : ℕ) : ℕ := powModFuelK6 32 a e m

theorem powModFuelK6_eq :
    ∀ f a e m : ℕ, e < 2 ^ f → powModFuelK6 f a e m = a ^ e % m
  | 0, a, e, m, hlt => by
    have he0 : e = 0 := by simp only [pow_zero] at hlt; omega
    subst he0
    simp only [powModFuelK6, pow_zero]
  | f + 1, a, e, m, hlt => by
    simp only [powModFuelK6]
    split_ifs with he0 he2
    · rw [he0, pow_zero]
    · have hdiv_lt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuelK6_eq f ((a * a) % m) (e / 2) m hdiv_lt, ← Nat.pow_mod, ← sq, ← pow_mul]
      congr 2
      omega
    · have hdiv_lt : e / 2 < 2 ^ f := by
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      rw [powModFuelK6_eq f ((a * a) % m) (e / 2) m hdiv_lt, ← Nat.pow_mod, Nat.mul_mod_mod, ← sq,
        ← pow_mul, ← pow_succ']
      congr 2
      omega

theorem powModK6_eq {a e m : ℕ} (he : e < 2 ^ 32) : powModK6 a e m = a ^ e % m :=
  powModFuelK6_eq 32 a e m he

@[expose] def hasDivWheelFuelK6 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d =>
    if n < d * d then false
    else if n % d == 0 || n % (d + 2) == 0 then true
    else hasDivWheelFuelK6 n f (d + 6)

@[expose] def isPrimeK6 (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else !hasDivWheelFuelK6 n (n / 6 + 1) 5

private theorem prime_of_hasDivWheelFuelK6_false (n : ℕ) (hn5 : 5 ≤ n)
    (hn2 : n % 2 ≠ 0) (hn3 : n % 3 ≠ 0) :
    ∀ f d : ℕ, 5 ≤ d → d % 6 = 5 →
      (∀ k : ℕ, 2 ≤ k → k < d → ¬ (k ∣ n)) →
      hasDivWheelFuelK6 n f d = false → n.Prime
  | 0, _, _, _, _, h => by simp only [hasDivWheelFuelK6] at h; contradiction
  | f + 1, d, hd5, hd6, hnodiv, h => by
    simp only [hasDivWheelFuelK6] at h
    split_ifs at h with hlt hmod
    · refine Nat.prime_def_lt'.mpr ⟨by omega, fun k hk2 hkn hk_dvd ↦ ?_⟩
      have hkd : d ≤ k := by
        by_contra hk_lt
        exact hnodiv k hk2 (by omega) hk_dvd
      rcases hk_dvd with ⟨m, hm⟩
      have hm2 : 2 ≤ m := by
        by_contra hm1
        have hm_cases : m = 0 ∨ m = 1 := by omega
        rcases hm_cases with rfl | rfl
        · simp only [mul_zero] at hm; omega
        · simp only [mul_one] at hm; omega
      have hmd : d ≤ m := by
        by_contra hm_lt
        exact hnodiv m hm2 (by omega) ⟨k, by rw [hm, mul_comm]⟩
      have hmul : d * d ≤ k * m := Nat.mul_le_mul hkd hmd
      omega
    · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hmod
      have hd_ndvd : ¬ (d ∣ n) := fun hdvd ↦ hmod.1 (Nat.mod_eq_zero_of_dvd hdvd)
      have hd2_ndvd : ¬ ((d + 2) ∣ n) := fun hdvd ↦ hmod.2 (Nat.mod_eq_zero_of_dvd hdvd)
      have hd1_ndvd : ¬ ((d + 1) ∣ n) := by
        intro hdvd
        have h2d1 : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
        obtain ⟨t, ht⟩ := dvd_trans h2d1 hdvd
        omega
      have hd3_ndvd : ¬ ((d + 3) ∣ n) := by
        intro hdvd
        have h2d3 : 2 ∣ d + 3 := ⟨(d + 3) / 2, by omega⟩
        obtain ⟨t, ht⟩ := dvd_trans h2d3 hdvd
        omega
      have hd4_ndvd : ¬ ((d + 4) ∣ n) := by
        intro hdvd
        have h3d4 : 3 ∣ d + 4 := ⟨(d + 4) / 3, by omega⟩
        obtain ⟨t, ht⟩ := dvd_trans h3d4 hdvd
        omega
      have hd5_ndvd : ¬ ((d + 5) ∣ n) := by
        intro hdvd
        have h2d5 : 2 ∣ d + 5 := ⟨(d + 5) / 2, by omega⟩
        obtain ⟨t, ht⟩ := dvd_trans h2d5 hdvd
        omega
      refine prime_of_hasDivWheelFuelK6_false n hn5 hn2 hn3 f (d + 6) (by omega) (by omega) ?_ h
      intro k hk2 hkd6
      have hcases : k < d ∨ k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by
        omega
      rcases hcases with hlt_d | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hnodiv k hk2 hlt_d
      · exact hd_ndvd
      · exact hd1_ndvd
      · exact hd2_ndvd
      · exact hd3_ndvd
      · exact hd4_ndvd
      · exact hd5_ndvd

private theorem hasDivWheelFuelK6_false_of_prime (n : ℕ) (hp : n.Prime) (hn5 : 5 ≤ n) :
    ∀ f d : ℕ, 5 ≤ d → (d + 2 < n ∨ (n < d * d ∧ 1 ≤ f)) → n < d + 6 * f →
      hasDivWheelFuelK6 n f d = false
  | 0, d, _, hdn, hlt => by omega
  | f + 1, d, hd5, hdn, hlt => by
    simp only [hasDivWheelFuelK6]
    split_ifs with hsq hmod
    · rfl
    · exfalso
      simp only [Bool.or_eq_true, beq_iff_eq] at hmod
      rcases hdn with hd_lt | ⟨hn_lt_sq, _⟩
      · rcases hmod with h0 | h2
        · have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero h0
          rcases hp.eq_one_or_self_of_dvd d hd_dvd with h1 | hself <;> omega
        · have hd2_dvd : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero h2
          rcases hp.eq_one_or_self_of_dvd (d + 2) hd2_dvd with h1 | hself <;> omega
      · exact absurd hn_lt_sq hsq
    · refine hasDivWheelFuelK6_false_of_prime n hp hn5 f (d + 6) (by omega) ?_ (by omega)
      left
      have hd2 : d * d ≤ n := by omega
      have h5d : 5 * d ≤ d * d := Nat.mul_le_mul_right d hd5
      omega

theorem isPrimeK6_sound (n : ℕ) : isPrimeK6 n = true ↔ n.Prime := by
  unfold isPrimeK6
  split_ifs with hn2 h23 hdiv23
  · constructor
    · intro h; exact absurd h (by decide)
    · intro hp; have := hp.two_le; omega
  · simp only [Bool.or_eq_true, beq_iff_eq] at h23
    rcases h23 with rfl | rfl
    · exact ⟨fun _ ↦ Nat.prime_two, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ Nat.prime_three, fun _ ↦ rfl⟩
  · simp only [Bool.or_eq_true, beq_iff_eq] at h23 hdiv23
    constructor
    · intro h; exact absurd h (by decide)
    · intro hp
      rcases hdiv23 with h0 | h0
      · have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 2 h2n with h1 | hself <;> omega
      · have h3n : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
        rcases hp.eq_one_or_self_of_dvd 3 h3n with h1 | hself <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23 hdiv23
    have hn5 : 5 ≤ n := by omega
    simp only [Bool.not_eq_true']
    constructor
    · intro h
      refine prime_of_hasDivWheelFuelK6_false n hn5 hdiv23.1 hdiv23.2 (n / 6 + 1) 5
        (by decide) (by decide) (fun k hk2 hk5 ↦ ?_) h
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · intro hdvd; exact hdiv23.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · intro hdvd; exact hdiv23.2 (Nat.mod_eq_zero_of_dvd hdvd)
      · intro hdvd
        have h24 : 2 ∣ 4 := by decide
        exact hdiv23.1 (Nat.mod_eq_zero_of_dvd (dvd_trans h24 hdvd))
    · intro hp
      refine hasDivWheelFuelK6_false_of_prime n hp hn5 (n / 6 + 1) 5 (by decide) ?_ (by omega)
      rcases (by omega : n = 5 ∨ n = 7 ∨ 7 < n) with rfl | rfl | hgt
      · right; exact ⟨by decide, by decide⟩
      · right; exact ⟨by decide, by decide⟩
      · left; omega

@[expose] def stripPowK6 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => if x % p = 0 then stripPowK6 p f (x / p) else x

@[expose] def smoothListK6 (ps : List ℕ) (x : ℕ) : Bool :=
  (ps.foldl (fun acc p ↦ if 1 < p then stripPowK6 p 45 acc else acc) x) == 1

theorem stripPowK6_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ f y : ℕ, 0 < y →
      0 < stripPowK6 p f y ∧ stripPowK6 p f y ≤ y ∧ stripPowK6 p f y ∣ y ∧
      (y < 2 ^ f → ¬ (p ∣ stripPowK6 p f y))
  | 0, y, hy => by
    simp only [stripPowK6, pow_zero]
    exact ⟨hy, le_rfl, dvd_rfl, fun hlt ↦ by omega⟩
  | f + 1, y, hy => by
    simp only [stripPowK6]
    split_ifs with hmod
    · have hdvd_p : p ∣ y := Nat.dvd_of_mod_eq_zero hmod
      have hdiv_pos : 0 < y / p := Nat.div_pos (Nat.le_of_dvd hy hdvd_p) (by omega)
      have hdiv_le : y / p ≤ y := Nat.div_le_self y p
      have hih := stripPowK6_spec hp f (y / p) hdiv_pos
      refine ⟨hih.1, le_trans hih.2.1 hdiv_le, dvd_trans hih.2.2.1 (Nat.div_dvd_of_dvd hdvd_p), ?_⟩
      intro hlt
      have hdiv_lt : y / p < 2 ^ f := by
        have h2 : 2 * (y / p) ≤ p * (y / p) := Nat.mul_le_mul_right _ hp
        have hmul : p * (y / p) = y := Nat.mul_div_cancel' hdvd_p
        have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
        omega
      exact hih.2.2.2 hdiv_lt
    · refine ⟨hy, le_rfl, dvd_rfl, fun _ hdvd ↦ hmod (Nat.mod_eq_zero_of_dvd hdvd)⟩

private theorem stripPowK6_zero {p : ℕ} (hp : 1 < p) :
    ∀ f : ℕ, stripPowK6 p f 0 = 0
  | 0 => rfl
  | f + 1 => by
    simp only [stripPowK6, Nat.zero_mod, ↓reduceIte, Nat.zero_div]
    exact stripPowK6_zero hp f

private theorem prime_dvd_of_dvd_before_stripPowK6 {p r : ℕ} (hr : r.Prime) :
    ∀ f y : ℕ, r ∣ y → r ∣ p ∨ r ∣ stripPowK6 p f y
  | 0, y, hry => Or.inr hry
  | f + 1, y, hry => by
    simp only [stripPowK6]
    split_ifs with hmod
    · have hy_eq : p * (y / p) = y := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
      rw [← hy_eq] at hry
      rcases hr.dvd_mul.mp hry with hrp | hryp
      · exact Or.inl hrp
      · exact prime_dvd_of_dvd_before_stripPowK6 hr f (y / p) hryp
    · exact Or.inr hry

theorem smoothListK6_eq_true_of_primes_mem {ps : List ℕ}
    (hps : ∀ p ∈ ps, 2 ≤ p) :
    ∀ acc : ℕ, 0 < acc → acc < 2 ^ 45 →
      (∀ r : ℕ, r.Prime → r ∣ acc → r ∈ ps) →
      smoothListK6 ps acc = true := by
  induction ps with
  | nil =>
    intro acc hpos _ hr_mem
    simp only [smoothListK6, List.foldl_nil, beq_iff_eq]
    by_contra hne1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hne1
    exact List.not_mem_nil (hr_mem r hr_prime hr_dvd)
  | cons p t ih =>
    intro acc hpos hlt hr_mem
    have hp2 : 2 ≤ p := hps p List.mem_cons_self
    have hstep := stripPowK6_spec hp2 45 acc hpos
    have ht2 : ∀ q ∈ t, 2 ≤ q := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    have hih := ih ht2 (stripPowK6 p 45 acc) hstep.1 (lt_of_le_of_lt hstep.2.1 hlt) (by
      intro r hr_prime hr_dvd
      have hr_acc : r ∣ acc := dvd_trans hr_dvd hstep.2.2.1
      rcases List.mem_cons.mp (hr_mem r hr_prime hr_acc) with rfl | hmem_t
      · exact absurd hr_dvd (hstep.2.2.2 hlt)
      · exact hmem_t)
    simpa only [smoothListK6, List.foldl_cons, show 1 < p by omega, ↓reduceIte] using hih

private theorem foldl_stripPowK6_pos :
    ∀ (ps : List ℕ) (acc : ℕ),
      (ps.foldl (fun a p ↦ if 1 < p then stripPowK6 p 45 a else a) acc) = 1 →
      0 < acc
  | [], acc, h => by
    simp only [List.foldl_nil] at h
    omega
  | p :: t, acc, h => by
    simp only [List.foldl_cons] at h
    have hnext := foldl_stripPowK6_pos t _ h
    split_ifs at hnext with hp1
    · by_contra h0
      have hacc0 : acc = 0 := by omega
      subst hacc0
      rw [stripPowK6_zero hp1 45] at hnext
      omega
    · exact hnext

private theorem foldl_stripPowK6_dvd {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    ∀ (acc r : ℕ), r.Prime → r ∣ acc →
      (ps.foldl (fun a p ↦ if 1 < p then stripPowK6 p 45 a else a) acc) = 1 →
      r ∈ ps := by
  induction ps with
  | nil =>
    intro acc r hr hrac h
    simp only [List.foldl_nil] at h
    rw [h] at hrac
    exact absurd hrac hr.not_dvd_one
  | cons p t ih =>
    intro acc r hr hrac h
    have hp_prime : p.Prime := hps p List.mem_cons_self
    have ht_prime : ∀ q ∈ t, q.Prime := fun q hq ↦ hps q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, hp_prime.one_lt, ↓reduceIte] at h
    rcases prime_dvd_of_dvd_before_stripPowK6 hr 45 acc hrac with hrp | hr_strip
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hr hp_prime).mp hrp))
    · exact List.mem_cons.mpr (Or.inr (ih ht_prime (stripPowK6 p 45 acc) r hr hr_strip h))

theorem smoothListK6_sound {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) {x : ℕ}
    (hsmooth : smoothListK6 ps x = true) :
    0 < x ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ∈ ps := by
  unfold smoothListK6 at hsmooth
  simp only [beq_iff_eq] at hsmooth
  exact ⟨foldl_stripPowK6_pos ps x hsmooth,
    fun r hr hrx ↦ foldl_stripPowK6_dvd hps x r hr hrx hsmooth⟩

@[expose] def stripUpToFuelK6 (B : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, d, x =>
    if x ≤ 1 then x
    else if B < d then x
    else stripUpToFuelK6 B f (d + 1) (stripPowK6 d 45 x)

@[expose] def smoothUpToK6 (B x : ℕ) : Bool :=
  0 < x && (stripUpToFuelK6 B B 2 x == 1)

private theorem stripUpToFuelK6_eq_one_of_primes_le (B : ℕ) :
    ∀ f d x : ℕ, 2 ≤ d → 0 < x → x < 2 ^ 45 → B < d + f →
      (∀ r : ℕ, r.Prime → r ∣ x → d ≤ r ∧ r ≤ B) →
      stripUpToFuelK6 B f d x = 1
  | 0, d, x, _, _, _, hlt, hr_mem => by
    simp only [stripUpToFuelK6]
    by_contra hx_ne1
    obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hx_ne1
    obtain ⟨hdr, hrB⟩ := hr_mem r hr_prime hr_dvd
    omega
  | f + 1, d, x, hd2, hx_pos, hx_lt, hlt, hr_mem => by
    simp only [stripUpToFuelK6]
    split_ifs with hx1 hBd
    · omega
    · by_contra hx_ne1
      obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hx_ne1
      obtain ⟨hdr, hrB⟩ := hr_mem r hr_prime hr_dvd
      omega
    · have hstep := stripPowK6_spec hd2 45 x hx_pos
      refine stripUpToFuelK6_eq_one_of_primes_le B f (d + 1) (stripPowK6 d 45 x)
        (by omega) hstep.1 (lt_of_le_of_lt hstep.2.1 hx_lt) (by omega) ?_
      intro r hr_prime hr_dvd
      have hr_x : r ∣ x := dvd_trans hr_dvd hstep.2.2.1
      obtain ⟨hdr, hrB⟩ := hr_mem r hr_prime hr_x
      refine ⟨?_, hrB⟩
      by_contra hdr1
      have hrd : r = d := by omega
      subst hrd
      exact hstep.2.2.2 hx_lt hr_dvd

private theorem prime_le_of_stripUpToFuelK6_eq_one (B : ℕ) :
    ∀ f d x : ℕ, 0 < d → ∀ r : ℕ, r.Prime → r ∣ x → stripUpToFuelK6 B f d x = 1 → r ≤ B
  | 0, _, x, _, r, hr, hrx, h => by
    simp only [stripUpToFuelK6] at h
    rw [h] at hrx
    exact absurd hrx hr.not_dvd_one
  | f + 1, d, x, hd_pos, r, hr, hrx, h => by
    simp only [stripUpToFuelK6] at h
    split_ifs at h with hx1 hBd
    · rw [h] at hrx
      exact absurd hrx hr.not_dvd_one
    · rw [h] at hrx
      exact absurd hrx hr.not_dvd_one
    · rcases prime_dvd_of_dvd_before_stripPowK6 hr 45 x hrx with hrd | hr_strip
      · have hle : r ≤ d := Nat.le_of_dvd hd_pos hrd
        omega
      · exact prime_le_of_stripUpToFuelK6_eq_one B f (d + 1) (stripPowK6 d 45 x) (by omega) r hr hr_strip h

theorem smoothUpToK6_eq_true_of_primes_le {B x : ℕ} (hx_pos : 0 < x) (hx_lt : x < 2 ^ 45)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ x → r ≤ B) :
    smoothUpToK6 B x = true := by
  unfold smoothUpToK6
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨hx_pos, stripUpToFuelK6_eq_one_of_primes_le B B 2 x (by decide) hx_pos hx_lt (by omega) ?_⟩
  intro r hr hrx
  exact ⟨hr.two_le, hprimes r hr hrx⟩

theorem smoothUpToK6_sound {B x : ℕ} (hsmooth : smoothUpToK6 B x = true) :
    0 < x ∧ ∀ r : ℕ, r.Prime → r ∣ x → r ≤ B := by
  unfold smoothUpToK6 at hsmooth
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsmooth
  exact ⟨hsmooth.1, fun r hr hrx ↦
    prime_le_of_stripUpToFuelK6_eq_one B B 2 x (by decide) r hr hrx hsmooth.2⟩

/-! ### Bloc B.0 — Lemmes cyclotomiques d'ordre `3` et `5` (`M_p, M_{p^2}, M_{p^3}`) -/

private theorem three_pairwise_coprime_gt_one_dvd_two_primes_contra_k6 {a b M₁ M₂ M₃ : ℕ}
    (h1 : 1 < M₁) (h2 : 1 < M₂) (h3 : 1 < M₃)
    (hc12 : Nat.Coprime M₁ M₂) (hc13 : Nat.Coprime M₁ M₃) (hc23 : Nat.Coprime M₂ M₃)
    (hdvd1 : ∀ p : ℕ, p.Prime → p ∣ M₁ → p = a ∨ p = b)
    (hdvd2 : ∀ p : ℕ, p.Prime → p ∣ M₂ → p = a ∨ p = b)
    (hdvd3 : ∀ p : ℕ, p.Prime → p ∣ M₃ → p = a ∨ p = b) : False := by
  obtain ⟨p₁, hp₁, hp₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₁ ≠ 1)
  obtain ⟨p₂, hp₂, hp₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₂ ≠ 1)
  obtain ⟨p₃, hp₃, hp₃_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₃ ≠ 1)
  rcases hdvd1 p₁ hp₁ hp₁_dvd with rfl | rfl <;>
    rcases hdvd2 p₂ hp₂ hp₂_dvd with h2eq | h2eq <;>
    rcases hdvd3 p₃ hp₃ hp₃_dvd with h3eq | h3eq
  · exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h2eq ▸ hp₂_dvd))
  · exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h2eq ▸ hp₂_dvd))
  · exact hp₁.not_dvd_one (hc13.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h3eq ▸ hp₃_dvd))
  · exact hp₂.not_dvd_one (hc23.gcd_eq_one ▸ Nat.dvd_gcd hp₂_dvd (by rw [h2eq, ← h3eq]; exact hp₃_dvd))
  · exact hp₂.not_dvd_one (hc23.gcd_eq_one ▸ Nat.dvd_gcd hp₂_dvd (by rw [h2eq, ← h3eq]; exact hp₃_dvd))
  · exact hp₁.not_dvd_one (hc13.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h3eq ▸ hp₃_dvd))
  · exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h2eq ▸ hp₂_dvd))
  · exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (h2eq ▸ hp₂_dvd))

private theorem two_pairwise_coprime_gt_one_dvd_one_prime_contra_k6 {a M₁ M₂ : ℕ}
    (h1 : 1 < M₁) (h2 : 1 < M₂) (hc12 : Nat.Coprime M₁ M₂)
    (hdvd1 : ∀ p : ℕ, p.Prime → p ∣ M₁ → p = a)
    (hdvd2 : ∀ p : ℕ, p.Prime → p ∣ M₂ → p = a) : False := by
  obtain ⟨p₁, hp₁, hp₁_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₁ ≠ 1)
  obtain ⟨p₂, hp₂, hp₂_dvd⟩ := Nat.exists_prime_and_dvd (by omega : M₂ ≠ 1)
  have heq1 := hdvd1 p₁ hp₁ hp₁_dvd
  have heq2 := hdvd2 p₂ hp₂ hp₂_dvd
  subst heq1
  exact hp₁.not_dvd_one (hc12.gcd_eq_one ▸ Nat.dvd_gcd hp₁_dvd (heq2 ▸ hp₂_dvd))

private theorem geom_sum_mod_eq_of_mod_one_k6 {x d : ℕ} (hx : x % d = 1) :
    ∀ m : ℕ, (∑ i ∈ Finset.range m, x ^ i) % d = m % d
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty]
  | m + 1 => by
    rw [Finset.sum_range_succ, Nat.add_mod, geom_sum_mod_eq_of_mod_one_k6 hx m,
      Nat.pow_mod, hx, one_pow, ← Nat.add_mod]

private theorem three_dvd_sigma_of_mod_three_eq_one_k6 {q e : ℕ} (hq : q.Prime) (hq3 : q % 3 = 1)
    (h3 : 3 ∣ σ 1 (q ^ e)) : 3 ∣ e + 1 := by
  rw [sigma_one_prime_pow hq] at h3
  have hmod := geom_sum_mod_eq_of_mod_one_k6 hq3 (e + 1)
  exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h3)

private theorem geom_sum_step_three_k6 {x m : ℕ} :
    (1 + x + x ^ 2) * (∑ j ∈ Finset.range m, (x ^ 3) ^ j) =
      ∑ i ∈ Finset.range (3 * m), x ^ i := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_add, mul_one]
    have hsplit :
        ∑ i ∈ Finset.range (3 * k + 3), x ^ i =
          (∑ i ∈ Finset.range (3 * k), x ^ i) +
            (x ^ (3 * k) + x ^ (3 * k + 1) + x ^ (3 * k + 2)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit]
    congr 1
    rw [← pow_mul]
    ring

private theorem twentyseven_dvd_exp_of_twentyseven_dvd_sigma_k6 {q e : ℕ} (hq : q.Prime)
    (hq3 : q % 3 = 1) (h27 : 27 ∣ σ 1 (q ^ e)) : 27 ∣ e + 1 := by
  have h3_dvd : 3 ∣ σ 1 (q ^ e) := dvd_trans (by decide : 3 ∣ 27) h27
  have h3e : 3 ∣ e + 1 := three_dvd_sigma_of_mod_three_eq_one_k6 hq hq3 h3_dvd
  rcases h3e with ⟨m, hm⟩
  have hσ_eq : σ 1 (q ^ e) = (1 + q + q ^ 2) * ∑ j ∈ Finset.range m, (q ^ 3) ^ j := by
    rw [sigma_one_prime_pow hq, hm, geom_sum_step_three_k6]
  have h9_dvd : 9 ∣ σ 1 (q ^ e) := dvd_trans (by decide : 9 ∣ 27) h27
  have hphi3_mod9 : (1 + q + q ^ 2) % 9 = 3 := v_mod_three_lt_k6.1 hq3
  have h3m_dvd : 3 ∣ ∑ j ∈ Finset.range m, (q ^ 3) ^ j := by
    rw [hσ_eq] at h9_dvd
    have hndvd9 : ¬ (9 ∣ 1 + q + q ^ 2) := fun h ↦ by
      have := Nat.mod_eq_zero_of_dvd h
      omega
    obtain ⟨t, ht⟩ := h9_dvd
    have h3_phi : 3 ∣ 1 + q + q ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
    rcases h3_phi with ⟨a, ha⟩
    have ha3 : a % 3 ≠ 0 := by
      intro ha0
      apply hndvd9
      rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨b, hb⟩
      exact ⟨b, by rw [ha, hb]; ring⟩
    have heq_mul : a * ∑ j ∈ Finset.range m, (q ^ 3) ^ j = 3 * t := by
      have h1 : 3 * (a * ∑ j ∈ Finset.range m, (q ^ 3) ^ j) = 3 * (3 * t) := by
        calc
          3 * (a * ∑ j ∈ Finset.range m, (q ^ 3) ^ j)
            = (3 * a) * ∑ j ∈ Finset.range m, (q ^ 3) ^ j := by ring
          _ = (1 + q + q ^ 2) * ∑ j ∈ Finset.range m, (q ^ 3) ^ j := by rw [← ha]
          _ = 9 * t := ht
          _ = 3 * (3 * t) := by ring
      exact Nat.mul_left_cancel (by decide) h1
    have h3_prod : 3 ∣ a * ∑ j ∈ Finset.range m, (q ^ 3) ^ j := ⟨t, heq_mul⟩
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3_prod with h3a | h3s
    · exact absurd (Nat.mod_eq_zero_of_dvd h3a) ha3
    · exact h3s
  have hq3_mod3 : (q ^ 3) % 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one, Nat.mul_mod, Nat.mul_mod q q, hq3]
  have h3_m : 3 ∣ m := by
    have hmod_sum := geom_sum_mod_eq_of_mod_one_k6 hq3_mod3 m
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h3m_dvd)
  rcases h3_m with ⟨k, hk⟩
  have hσ_eq2 : σ 1 (q ^ e) =
      (1 + q + q ^ 2) * (1 + q ^ 3 + q ^ 6) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j := by
    have hsum_m :
        ∑ j ∈ Finset.range (3 * k), (q ^ 3) ^ j =
          (1 + q ^ 3 + (q ^ 3) ^ 2) * ∑ j ∈ Finset.range k, ((q ^ 3) ^ 3) ^ j :=
      (geom_sum_step_three_k6).symm
    rw [hσ_eq, hk, hsum_m]
    have h6 : (q ^ 3) ^ 2 = q ^ 6 := by ring
    have h9 : (q ^ 3) ^ 3 = q ^ 9 := by ring
    rw [h6, h9]
    ring
  have hphi9_mod9 : (1 + q ^ 3 + q ^ 6) % 9 = 3 := by
    have h1 := v_mod_three_lt_k6.1 hq3_mod3
    have h6 : (q ^ 3) ^ 2 = q ^ 6 := by ring
    rwa [h6] at h1
  have h3_k_sum : 3 ∣ ∑ j ∈ Finset.range k, (q ^ 9) ^ j := by
    rw [hσ_eq2] at h27
    rcases Nat.dvd_of_mod_eq_zero (by omega : (1 + q + q ^ 2) % 3 = 0) with ⟨a, ha⟩
    rcases Nat.dvd_of_mod_eq_zero (by omega : (1 + q ^ 3 + q ^ 6) % 3 = 0) with ⟨b, hb⟩
    have ha3 : a % 3 ≠ 0 := by
      intro ha0; rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨c, hc⟩
      have : (1 + q + q ^ 2) % 9 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, by rw [ha, hc]; ring⟩
      omega
    have hb3 : b % 3 ≠ 0 := by
      intro hb0; rcases Nat.dvd_of_mod_eq_zero hb0 with ⟨c, hc⟩
      have : (1 + q ^ 3 + q ^ 6) % 9 = 0 := Nat.mod_eq_zero_of_dvd ⟨c, by rw [hb, hc]; ring⟩
      omega
    obtain ⟨t, ht⟩ := h27
    have heq_mul : 9 * (3 * t) = 9 * ((a * b) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j) := by
      calc
        9 * (3 * t) = 27 * t := by ring
        _ = (1 + q + q ^ 2) * (1 + q ^ 3 + q ^ 6) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j := ht.symm
        _ = (3 * a) * (3 * b) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j := by rw [ha, hb]
        _ = 9 * ((a * b) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j) := by ring
    have h3_prod : 3 ∣ (a * b) * ∑ j ∈ Finset.range k, (q ^ 9) ^ j :=
      ⟨t, (Nat.mul_left_cancel (by decide) heq_mul).symm⟩
    rcases (by decide : Nat.Prime 3).dvd_mul.mp h3_prod with h3ab | h3s
    · rcases (by decide : Nat.Prime 3).dvd_mul.mp h3ab with h3a | h3b
      · exact absurd (Nat.mod_eq_zero_of_dvd h3a) ha3
      · exact absurd (Nat.mod_eq_zero_of_dvd h3b) hb3
    · exact h3s
  have hq9_mod3 : (q ^ 9) % 3 = 1 := by
    have h9 : q ^ 9 = (q ^ 3) ^ 3 := by ring
    rw [h9, pow_succ, pow_succ, pow_one, Nat.mul_mod, Nat.mul_mod (q ^ 3) (q ^ 3), hq3_mod3]
  have h3_k : 3 ∣ k := by
    have hmod_sum := geom_sum_mod_eq_of_mod_one_k6 hq9_mod3 k
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h3_k_sum)
  rcases h3_k with ⟨c, hc⟩
  exact ⟨c, by rw [hm, hk, hc]; ring⟩

private theorem m3_props_k6 {x : ℕ} (hx3 : 3 ≤ x) (hx_mod3 : x % 3 = 1) :
    let M := (1 + x + x ^ 2) / 3
    3 * M = 1 + x + x ^ 2 ∧ 1 < M ∧ Odd M ∧ ¬ (3 ∣ M) ∧ ¬ (5 ∣ M) ∧ M ∣ x ^ 3 - 1 := by
  intro M
  have hmod9 : (1 + x + x ^ 2) % 9 = 3 := v_mod_three_lt_k6.1 hx_mod3
  have h3_dvd : 3 ∣ 1 + x + x ^ 2 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3M : 3 * M = 1 + x + x ^ 2 := Nat.mul_div_cancel' h3_dvd
  have hgt1 : 1 < M := by
    have : 13 ≤ 1 + x + x ^ 2 := by
      have : 9 ≤ x ^ 2 := by nlinarith
      omega
    omega
  have hodd : Odd M := by
    have hodd_sum : Odd (1 + x + x ^ 2) := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k + 2 * k ^ 2, by rw [hk]; ring⟩
      · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | hM
    · exfalso
      have hev : Even (3 * M) := ⟨3 * k, by rw [hk]; ring⟩
      rw [h3M] at hev
      exact (Nat.not_even_iff_odd.mpr hodd_sum) hev
    · exact hM
  have hndvd3 : ¬ (3 ∣ M) := by
    intro h3
    rcases h3 with ⟨k, hk⟩
    have : (1 + x + x ^ 2) % 9 = 0 := Nat.mod_eq_zero_of_dvd ⟨k, by rw [← h3M, hk]; ring⟩
    omega
  have hndvd5 : ¬ (5 ∣ M) := by
    intro h5
    have h5_sum : 5 ∣ 1 + x + x ^ 2 := dvd_trans h5 ⟨3, by rw [mul_comm, h3M]⟩
    have hmod5 : (1 + x + x ^ 2) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5_sum
    have hlt5 : x % 5 < 5 := Nat.mod_lt x (by decide)
    have hcases : x % 5 = 0 ∨ x % 5 = 1 ∨ x % 5 = 2 ∨ x % 5 = 3 ∨ x % 5 = 4 := by omega
    rw [Nat.add_mod, Nat.add_mod 1 x, sq, Nat.mul_mod] at hmod5
    rcases hcases with h | h | h | h | h <;> rw [h] at hmod5 <;> contradiction
  have hdvd_cube : M ∣ x ^ 3 - 1 := by
    have hx3_ge1 : 1 ≤ x ^ 3 := Nat.one_le_pow 3 x (by omega)
    have hid : (x - 1) * (1 + x + x ^ 2) = x ^ 3 - 1 := by
      zify [show 1 ≤ x by omega, hx3_ge1]
      ring
    exact ⟨3 * (x - 1), by rw [← hid, ← h3M]; ring⟩
  exact ⟨h3M, hgt1, hodd, hndvd3, hndvd5, hdvd_cube⟩

private theorem m3_coprime_of_dvd_pred_k6 {x y : ℕ} (hy1 : 1 ≤ y) (hndvd3 : ¬ (3 ∣ (1 + y + y ^ 2) / 3))
    (h3_dvd : 3 ∣ 1 + y + y ^ 2) (hdiv : x ∣ y - 1) (hx_dvd : x ∣ (1 + y + y ^ 2) / 3) :
    x = 1 := by
  have hx_sum : x ∣ 1 + y + y ^ 2 := dvd_trans hx_dvd ⟨3, by rw [mul_comm, Nat.mul_div_cancel' h3_dvd]⟩
  have hid : (y - 1) * (y + 2) + 3 = 1 + y + y ^ 2 := by
    zify [hy1]
    ring
  have hx_mul : x ∣ (y - 1) * (y + 2) := dvd_mul_of_dvd_left hdiv (y + 2)
  have hx_3 : x ∣ 3 := by
    have : (1 + y + y ^ 2) - (y - 1) * (y + 2) = 3 := by omega
    rw [← this]
    exact Nat.dvd_sub hx_sum hx_mul
  have hle3 : x ≤ 3 := Nat.le_of_dvd (by decide) hx_3
  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_3 (by decide)
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl
  · rfl
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_3) (by decide)
  · exact absurd hx_dvd hndvd3

theorem cyclotomic_three_chain_contra_k6 {n q₃ q₄ q₅ q : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hq_mem : q ∈ n.primeFactors) (hq_ne3 : q ≠ 3) (hq_ne5 : q ≠ 5)
    (hq3 : q % 3 = 1) (h27 : 27 ∣ σ 1 (q ^ n.factorization q)) : False := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_ge7 : 5 < q := by
    rw [hpf] at hq_mem
    simp only [mem_insert, mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hq_ne3
    · exact absurd rfl hq_ne5
    · exact h53
    · omega
    · omega
  have h27_exp := twentyseven_dvd_exp_of_twentyseven_dvd_sigma_k6 hq_prime hq3 h27
  have hσ26_dvd : σ 1 (q ^ 26) ∣ σ 1 (q ^ n.factorization q) := by
    simpa only [show (27 : ℕ) - 1 = 26 by decide] using
      sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 27) hq_prime (by decide) h27_exp
  have hq3_mod3 : q ^ 3 % 3 = 1 := by
    rw [pow_succ, pow_succ, pow_one, Nat.mul_mod, Nat.mul_mod q q, hq3]
  have hq9_mod3 : q ^ 9 % 3 = 1 := by
    have h9 : q ^ 9 = (q ^ 3) ^ 3 := by ring
    rw [h9, pow_succ, pow_succ, pow_one, Nat.mul_mod, Nat.mul_mod (q ^ 3) (q ^ 3), hq3_mod3]
  have hq_pow3_ge3 : 3 ≤ q ^ 3 := le_trans (by omega : 3 ≤ q) (Nat.le_self_pow (by decide) q)
  have hq_pow9_ge3 : 3 ≤ q ^ 9 := le_trans (by omega : 3 ≤ q) (Nat.le_self_pow (by decide) q)
  obtain ⟨h3M1, hM1_gt1, hM1_odd, hM1_nd3, hM1_nd5, hM1_cube⟩ := m3_props_k6 (by omega) hq3
  obtain ⟨h3M2, hM2_gt1, hM2_odd, hM2_nd3, hM2_nd5, hM2_cube⟩ := m3_props_k6 hq_pow3_ge3 hq3_mod3
  obtain ⟨h3M3, hM3_gt1, hM3_odd, hM3_nd3, hM3_nd5, _⟩ := m3_props_k6 hq_pow9_ge3 hq9_mod3
  set M₁ : ℕ := (1 + q + q ^ 2) / 3
  set M₂ : ℕ := (1 + q ^ 3 + (q ^ 3) ^ 2) / 3
  set M₃ : ℕ := (1 + q ^ 9 + (q ^ 9) ^ 2) / 3
  have hσ26_eq : σ 1 (q ^ 26) = 27 * M₁ * M₂ * M₃ := by
    have hsum1 : σ 1 (q ^ 26) = (1 + q + q ^ 2) * ∑ j ∈ Finset.range 9, (q ^ 3) ^ j := by
      rw [sigma_one_prime_pow hq_prime, show (26 : ℕ) + 1 = 3 * 9 by decide,
        ← geom_sum_step_three_k6]
    have hsum2 :
        ∑ j ∈ Finset.range 9, (q ^ 3) ^ j =
          (1 + q ^ 3 + (q ^ 3) ^ 2) * ∑ j ∈ Finset.range 3, ((q ^ 3) ^ 3) ^ j := by
      rw [show (9 : ℕ) = 3 * 3 by decide, ← geom_sum_step_three_k6]
    have hsum3 : ∑ j ∈ Finset.range 3, ((q ^ 3) ^ 3) ^ j = 1 + q ^ 9 + (q ^ 9) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have h9 : (q ^ 3) ^ 3 = q ^ 9 := by ring
      rw [h9]
      ring
    rw [hsum1, hsum2, hsum3, ← h3M1, ← h3M2, ← h3M3]
    ring
  have hM1_dvd_σ : M₁ ∣ σ 1 (q ^ 26) := ⟨27 * M₂ * M₃, by rw [hσ26_eq]; ring⟩
  have hM2_dvd_σ : M₂ ∣ σ 1 (q ^ 26) := ⟨27 * M₁ * M₃, by rw [hσ26_eq]; ring⟩
  have hM3_dvd_σ : M₃ ∣ σ 1 (q ^ 26) := ⟨27 * M₁ * M₂, by rw [hσ26_eq]; ring⟩
  have hq3_dvd_q9 : q ^ 3 - 1 ∣ q ^ 9 - 1 := by
    have h9 : q ^ 9 - 1 = (q ^ 3 - 1) * (1 + q ^ 3 + (q ^ 3) ^ 2) := by
      zify [Nat.one_le_pow 3 q hq_prime.pos, Nat.one_le_pow 9 q hq_prime.pos]
      ring
    exact ⟨1 + q ^ 3 + (q ^ 3) ^ 2, h9⟩
  have h3_dvd2 : 3 ∣ 1 + q ^ 3 + (q ^ 3) ^ 2 := ⟨M₂, h3M2.symm⟩
  have h3_dvd3 : 3 ∣ 1 + q ^ 9 + (q ^ 9) ^ 2 := ⟨M₃, h3M3.symm⟩
  have hc12 : Nat.Coprime M₁ M₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m3_coprime_of_dvd_pred_k6 (Nat.one_le_pow 3 q hq_prime.pos) hM2_nd3 h3_dvd2
      (dvd_trans (Nat.gcd_dvd_left M₁ M₂) hM1_cube) (Nat.gcd_dvd_right M₁ M₂)
  have hc13 : Nat.Coprime M₁ M₃ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m3_coprime_of_dvd_pred_k6 (Nat.one_le_pow 9 q hq_prime.pos) hM3_nd3 h3_dvd3
      (dvd_trans (dvd_trans (Nat.gcd_dvd_left M₁ M₃) hM1_cube) hq3_dvd_q9) (Nat.gcd_dvd_right M₁ M₃)
  have hc23 : Nat.Coprime M₂ M₃ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rw [show (q ^ 3) ^ 3 = q ^ 9 by ring] at hM2_cube
    exact m3_coprime_of_dvd_pred_k6 (Nat.one_le_pow 9 q hq_prime.pos) hM3_nd3 h3_dvd3
      (dvd_trans (Nat.gcd_dvd_left M₂ M₃) hM2_cube) (Nat.gcd_dvd_right M₂ M₃)
  have hmem_two : ∀ a b : ℕ, (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ q → r = a ∨ r = b) →
      False := by
    intro a b hab
    have hprime_in : ∀ (M : ℕ), Odd M → ¬ (3 ∣ M) → ¬ (5 ∣ M) → M ∣ σ 1 (q ^ 26) →
        ∀ p : ℕ, p.Prime → p ∣ M → p = a ∨ p = b := by
      intro M hModd hMnd3 hMnd5 hMdvd p hp hpM
      have hp_odd : Odd p := odd_of_dvd_odd_k6 hModd hpM
      have hp_dvd_σ : p ∣ σ 1 (q ^ 26) := dvd_trans hpM hMdvd
      obtain ⟨hp_mem, hp_ne_q⟩ := sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ26_dvd hp hp_odd hp_dvd_σ
      have hp_ne3 : p ≠ 3 := fun h ↦ hMnd3 (h ▸ hpM)
      have hp_ne5 : p ≠ 5 := fun h ↦ hMnd5 (h ▸ hpM)
      exact hab p hp_mem hp_ne3 hp_ne5 hp_ne_q
    exact three_pairwise_coprime_gt_one_dvd_two_primes_contra_k6 hM1_gt1 hM2_gt1 hM3_gt1
      hc12 hc13 hc23
      (hprime_in M₁ hM1_odd hM1_nd3 hM1_nd5 hM1_dvd_σ)
      (hprime_in M₂ hM2_odd hM2_nd3 hM2_nd5 hM2_dvd_σ)
      (hprime_in M₃ hM3_odd hM3_nd3 hM3_nd5 hM3_dvd_σ)
  rw [hpf] at hq_mem
  simp only [mem_insert, mem_singleton] at hq_mem
  rcases hq_mem with h | h | rfl | rfl | rfl
  · exact hq_ne3 h
  · exact hq_ne5 h
  · refine hmem_two q₄ q₅ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq | exact Or.inl rfl | exact Or.inr rfl
  · refine hmem_two q₃ q₅ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq | exact Or.inl rfl | exact Or.inr rfl
  · refine hmem_two q₃ q₄ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq | exact Or.inl rfl | exact Or.inr rfl

private theorem five_dvd_sigma_of_mod_five_eq_one_k6 {q e : ℕ} (hq : q.Prime) (hq5 : q % 5 = 1)
    (h5 : 5 ∣ σ 1 (q ^ e)) : 5 ∣ e + 1 := by
  rw [sigma_one_prime_pow hq] at h5
  have hmod := geom_sum_mod_eq_of_mod_one_k6 hq5 (e + 1)
  exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h5)

private theorem geom_sum_step_five_k6 {x m : ℕ} :
    (1 + x + x ^ 2 + x ^ 3 + x ^ 4) * (∑ j ∈ Finset.range m, (x ^ 5) ^ j) =
      ∑ i ∈ Finset.range (5 * m), x ^ i := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_add, mul_one]
    have hsplit :
        ∑ i ∈ Finset.range (5 * k + 5), x ^ i =
          (∑ i ∈ Finset.range (5 * k), x ^ i) +
            (x ^ (5 * k) + x ^ (5 * k + 1) + x ^ (5 * k + 2) + x ^ (5 * k + 3) +
              x ^ (5 * k + 4)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit]
    congr 1
    rw [← pow_mul]
    ring

private theorem twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6 {q e : ℕ} (hq : q.Prime)
    (hq5 : q % 5 = 1) (h25 : 25 ∣ σ 1 (q ^ e)) : 25 ∣ e + 1 := by
  have h5_dvd : 5 ∣ σ 1 (q ^ e) := dvd_trans (by decide : 5 ∣ 25) h25
  have h5e : 5 ∣ e + 1 := five_dvd_sigma_of_mod_five_eq_one_k6 hq hq5 h5_dvd
  rcases h5e with ⟨m, hm⟩
  have hσ_eq : σ 1 (q ^ e) = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range m, (q ^ 5) ^ j := by
    rw [sigma_one_prime_pow hq, hm, geom_sum_step_five_k6]
  have hphi5_mod25 : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 5 := v_mod_five_lt_k6.1 hq5
  have h5m_dvd : 5 ∣ ∑ j ∈ Finset.range m, (q ^ 5) ^ j := by
    rw [hσ_eq] at h25
    rcases Nat.dvd_of_mod_eq_zero (by omega : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 5 = 0) with ⟨a, ha⟩
    have ha5 : a % 5 ≠ 0 := by
      intro ha0; rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨b, hb⟩
      have : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 0 :=
        Nat.mod_eq_zero_of_dvd ⟨b, by rw [ha, hb]; ring⟩
      omega
    obtain ⟨t, ht⟩ := h25
    have heq_mul : 5 * (5 * t) = 5 * (a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j) := by
      calc
        5 * (5 * t) = 25 * t := by ring
        _ = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range m, (q ^ 5) ^ j := ht.symm
        _ = 5 * (a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j) := by rw [ha]; ring
    have h5_prod : 5 ∣ a * ∑ j ∈ Finset.range m, (q ^ 5) ^ j :=
      ⟨t, (Nat.mul_left_cancel (by decide) heq_mul).symm⟩
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_prod with h5a | h5s
    · exact absurd (Nat.mod_eq_zero_of_dvd h5a) ha5
    · exact h5s
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have h5_m : 5 ∣ m := by
    have hmod_sum := geom_sum_mod_eq_of_mod_one_k6 hq5_mod5 m
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h5m_dvd)
  rcases h5_m with ⟨k, hk⟩
  exact ⟨k, by rw [hm, hk]; ring⟩

private theorem onetwentyfive_dvd_exp_of_onetwentyfive_dvd_sigma_k6 {q e : ℕ} (hq : q.Prime)
    (hq5 : q % 5 = 1) (h125 : 125 ∣ σ 1 (q ^ e)) : 125 ∣ e + 1 := by
  have h25_dvd : 25 ∣ σ 1 (q ^ e) := dvd_trans (by decide : 25 ∣ 125) h125
  have h25e : 25 ∣ e + 1 := twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6 hq hq5 h25_dvd
  rcases h25e with ⟨k, hk⟩
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have hq25_mod5 : q ^ 25 % 5 = 1 := by
    have h25 : q ^ 25 = (q ^ 5) ^ 5 := by ring
    have h2 : (q ^ 5) ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5_mod5]
    have h4 : (q ^ 5) ^ 4 % 5 = 1 := by
      have : (q ^ 5) ^ 4 = (q ^ 5) ^ 2 * (q ^ 5) ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [h25, pow_succ, Nat.mul_mod, h4, hq5_mod5]
  have hσ_eq : σ 1 (q ^ e) =
      (1 + q + q ^ 2 + q ^ 3 + q ^ 4) *
        (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) *
        ∑ j ∈ Finset.range k, (q ^ 25) ^ j := by
    have h1 : σ 1 (q ^ e) = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range (5 * k), (q ^ 5) ^ j := by
      rw [sigma_one_prime_pow hq, show e + 1 = 5 * (5 * k) by rw [hk]; ring,
        geom_sum_step_five_k6]
    have h2 :
        ∑ j ∈ Finset.range (5 * k), (q ^ 5) ^ j =
          (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) *
            ∑ j ∈ Finset.range k, ((q ^ 5) ^ 5) ^ j :=
      (geom_sum_step_five_k6).symm
    rw [h1, h2, show (q ^ 5) ^ 5 = q ^ 25 by ring]
    ring
  have hphi1_mod25 := v_mod_five_lt_k6.1 hq5
  have hphi2_mod25 := v_mod_five_lt_k6.1 hq5_mod5
  rcases Nat.dvd_of_mod_eq_zero (by omega : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 5 = 0) with ⟨a, ha⟩
  rcases Nat.dvd_of_mod_eq_zero
    (by omega : (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) % 5 = 0) with ⟨b, hb⟩
  have ha5 : a % 5 ≠ 0 := by
    intro ha0; rcases Nat.dvd_of_mod_eq_zero ha0 with ⟨c, hc⟩
    have : (1 + q + q ^ 2 + q ^ 3 + q ^ 4) % 25 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨c, by rw [ha, hc]; ring⟩
    omega
  have hb5 : b % 5 ≠ 0 := by
    intro hb0; rcases Nat.dvd_of_mod_eq_zero hb0 with ⟨c, hc⟩
    have : (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) % 25 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨c, by rw [hb, hc]; ring⟩
    omega
  have h5_ksum : 5 ∣ ∑ j ∈ Finset.range k, (q ^ 25) ^ j := by
    rw [hσ_eq] at h125
    obtain ⟨t, ht⟩ := h125
    have heq_mul : 25 * (5 * t) = 25 * ((a * b) * ∑ j ∈ Finset.range k, (q ^ 25) ^ j) := by
      calc
        25 * (5 * t) = 125 * t := by ring
        _ = (1 + q + q ^ 2 + q ^ 3 + q ^ 4) *
              (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) *
              ∑ j ∈ Finset.range k, (q ^ 25) ^ j := ht.symm
        _ = (5 * a) * (5 * b) * ∑ j ∈ Finset.range k, (q ^ 25) ^ j := by rw [ha, hb]
        _ = 25 * ((a * b) * ∑ j ∈ Finset.range k, (q ^ 25) ^ j) := by ring
    have h5_prod : 5 ∣ (a * b) * ∑ j ∈ Finset.range k, (q ^ 25) ^ j :=
      ⟨t, (Nat.mul_left_cancel (by decide) heq_mul).symm⟩
    rcases (by decide : Nat.Prime 5).dvd_mul.mp h5_prod with h5ab | h5s
    · rcases (by decide : Nat.Prime 5).dvd_mul.mp h5ab with h5a | h5b
      · exact absurd (Nat.mod_eq_zero_of_dvd h5a) ha5
      · exact absurd (Nat.mod_eq_zero_of_dvd h5b) hb5
    · exact h5s
  have h5_k : 5 ∣ k := by
    have hmod_sum := geom_sum_mod_eq_of_mod_one_k6 hq25_mod5 k
    exact Nat.dvd_of_mod_eq_zero (by rw [← hmod_sum]; exact Nat.mod_eq_zero_of_dvd h5_ksum)
  rcases h5_k with ⟨c, hc⟩
  exact ⟨c, by rw [hk, hc]; ring⟩

private theorem m5_props_k6 {x : ℕ} (hx5 : 5 ≤ x) (hx_mod5 : x % 5 = 1) (hx_mod3 : x % 3 ≠ 0) :
    let M := (1 + x + x ^ 2 + x ^ 3 + x ^ 4) / 5
    5 * M = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 ∧
      1 < M ∧ Odd M ∧ ¬ (3 ∣ M) ∧ ¬ (5 ∣ M) ∧ M ∣ x ^ 5 - 1 := by
  intro M
  have hmod25 := v_mod_five_lt_k6.1 hx_mod5
  have h5_dvd : 5 ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := Nat.dvd_of_mod_eq_zero (by omega)
  have h5M : 5 * M = 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := Nat.mul_div_cancel' h5_dvd
  have hgt1 : 1 < M := by
    have : 11 ≤ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
      have : 25 ≤ x ^ 2 := by nlinarith
      omega
    omega
  have hodd : Odd M := by
    have hodd_sum : Odd (1 + x + x ^ 2 + x ^ 3 + x ^ 4) := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨8 * k ^ 4 + 4 * k ^ 3 + 2 * k ^ 2 + k, by rw [hk]; ring⟩
      · exact ⟨8 * k ^ 4 + 20 * k ^ 3 + 20 * k ^ 2 + 10 * k + 2, by rw [hk]; ring⟩
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | hM
    · exfalso
      have hev : Even (5 * M) := ⟨5 * k, by rw [hk]; ring⟩
      rw [h5M] at hev
      exact (Nat.not_even_iff_odd.mpr hodd_sum) hev
    · exact hM
  have hndvd3 : ¬ (3 ∣ M) := by
    intro h3
    have h3_sum : 3 ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4 := dvd_trans h3 ⟨5, by rw [mul_comm, h5M]⟩
    have hmod3 := Nat.mod_eq_zero_of_dvd h3_sum
    have hlt3 : x % 3 < 3 := Nat.mod_lt x (by decide)
    have hcases : x % 3 = 1 ∨ x % 3 = 2 := by omega
    have h2 : x ^ 2 % 3 = (x % 3) * (x % 3) % 3 := by rw [sq, Nat.mul_mod]
    have h3p : x ^ 3 % 3 = (x ^ 2 % 3) * (x % 3) % 3 := by rw [pow_succ, Nat.mul_mod]
    have h4p : x ^ 4 % 3 = (x ^ 3 % 3) * (x % 3) % 3 := by rw [pow_succ, Nat.mul_mod]
    rw [Nat.add_mod (1 + x + x ^ 2 + x ^ 3), h4p, Nat.add_mod (1 + x + x ^ 2), h3p,
      Nat.add_mod (1 + x), h2, Nat.add_mod 1 x] at hmod3
    rcases hcases with h | h <;> rw [h] at hmod3 <;> contradiction
  have hndvd5 : ¬ (5 ∣ M) := by
    intro h5
    rcases h5 with ⟨k, hk⟩
    have : (1 + x + x ^ 2 + x ^ 3 + x ^ 4) % 25 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨k, by rw [← h5M, hk]; ring⟩
    omega
  have hdvd_five : M ∣ x ^ 5 - 1 := by
    have hx5_ge1 : 1 ≤ x ^ 5 := Nat.one_le_pow 5 x (by omega)
    have hid : (x - 1) * (1 + x + x ^ 2 + x ^ 3 + x ^ 4) = x ^ 5 - 1 := by
      zify [show 1 ≤ x by omega, hx5_ge1]
      ring
    exact ⟨5 * (x - 1), by rw [← hid, ← h5M]; ring⟩
  exact ⟨h5M, hgt1, hodd, hndvd3, hndvd5, hdvd_five⟩

private theorem m5_coprime_of_dvd_pred_k6 {x y : ℕ} (hy1 : 1 ≤ y)
    (hndvd5 : ¬ (5 ∣ (1 + y + y ^ 2 + y ^ 3 + y ^ 4) / 5))
    (h5_dvd : 5 ∣ 1 + y + y ^ 2 + y ^ 3 + y ^ 4)
    (hdiv : x ∣ y - 1) (hx_dvd : x ∣ (1 + y + y ^ 2 + y ^ 3 + y ^ 4) / 5) : x = 1 := by
  have hx_sum : x ∣ 1 + y + y ^ 2 + y ^ 3 + y ^ 4 :=
    dvd_trans hx_dvd ⟨5, by rw [mul_comm, Nat.mul_div_cancel' h5_dvd]⟩
  have hid : (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) + 5 = 1 + y + y ^ 2 + y ^ 3 + y ^ 4 := by
    zify [hy1]
    ring
  have hx_mul : x ∣ (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) :=
    dvd_mul_of_dvd_left hdiv (y ^ 3 + 2 * y ^ 2 + 3 * y + 4)
  have hx_5 : x ∣ 5 := by
    have : (1 + y + y ^ 2 + y ^ 3 + y ^ 4) - (y - 1) * (y ^ 3 + 2 * y ^ 2 + 3 * y + 4) = 5 := by
      omega
    rw [← this]
    exact Nat.dvd_sub hx_sum hx_mul
  have hle5 : x ≤ 5 := Nat.le_of_dvd (by decide) hx_5
  have hx_pos : 0 < x := Nat.pos_of_dvd_of_pos hx_5 (by decide)
  rcases (by omega : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exfalso; exact absurd (Nat.mod_eq_zero_of_dvd hx_5) (by decide)
  · exact absurd hx_dvd hndvd5

private theorem prime_dvd_phi5_mod_five_k6 {x r : ℕ} (hr : r.Prime) (hr5 : r ≠ 5)
    (hdvd : r ∣ 1 + x + x ^ 2 + x ^ 3 + x ^ 4) : r % 5 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hsum0 : (1 + (x : ZMod r) + (x : ZMod r) ^ 2 + (x : ZMod r) ^ 3 + (x : ZMod r) ^ 4) = 0 := by
    have h0 : ((1 + x + x ^ 2 + x ^ 3 + x ^ 4 : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ r).mpr hdvd
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow] using h0
  have hx5 : (x : ZMod r) ^ 5 = 1 := by
    have hfac : (x : ZMod r) ^ 5 - 1 =
        ((x : ZMod r) - 1) *
          (1 + (x : ZMod r) + (x : ZMod r) ^ 2 + (x : ZMod r) ^ 3 + (x : ZMod r) ^ 4) := by
      ring
    rw [hsum0, mul_zero] at hfac
    exact sub_eq_zero.mp hfac
  have hx_ne1 : (x : ZMod r) ≠ 1 := by
    intro hx1
    rw [hx1, one_pow, one_pow, one_pow] at hsum0
    have h5_zero : ((5 : ℕ) : ZMod r) = 0 := by
      simpa only [show (1 : ZMod r) + 1 + 1 + 1 + 1 = ((5 : ℕ) : ZMod r) by norm_num] using hsum0
    have hr_dvd5 : r ∣ 5 := (ZMod.natCast_eq_zero_iff 5 r).mp h5_zero
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd r hr_dvd5 with h1 | h5
    · exact absurd h1 hr.ne_one
    · exact hr5 h5
  have hx_ne0 : (x : ZMod r) ≠ 0 := by
    intro hx0
    simp only [hx0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsum0
    exact one_ne_zero hsum0
  have hcop : Nat.Coprime x r := by
    rw [Nat.coprime_comm]
    refine hr.coprime_iff_not_dvd.mpr fun hrx ↦ hx_ne0 ?_
    exact (ZMod.natCast_eq_zero_iff x r).mpr hrx
  set u : (ZMod r)ˣ := ZMod.unitOfCoprime x hcop
  have hu_coe : (u : ZMod r) = (x : ZMod r) := ZMod.coe_unitOfCoprime x hcop
  have hu5 : u ^ 5 = 1 := by
    ext
    simpa only [Units.val_pow_eq_pow_val, hu_coe, Units.val_one] using hx5
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    apply hx_ne1
    simp only [← hu_coe, hu1, Units.val_one]
  have hord_dvd : orderOf u ∣ 5 := orderOf_dvd_iff_pow_eq_one.mpr hu5
  have hord_ne1 : orderOf u ≠ 1 := fun h1 ↦ hu_ne1 (orderOf_eq_one_iff.mp h1)
  have hord5 : orderOf u = 5 := by
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd (orderOf u) hord_dvd with h1 | h5
    · exact absurd h1 hord_ne1
    · exact h5
  have h5_dvd_r1 : 5 ∣ r - 1 := by
    rw [← hord5, ← ZMod.card_units r]
    exact orderOf_dvd_card
  rcases h5_dvd_r1 with ⟨t, ht⟩
  have hr2 : 2 ≤ r := hr.two_le
  have hr_eq : r = 5 * t + 1 := by omega
  rw [hr_eq, Nat.mul_add_mod]

theorem cyclotomic_five_chain_contra_k6 {n q₃ q₄ q₅ q : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅)
    (hq_mem : q ∈ n.primeFactors) (hq_ne3 : q ≠ 3) (hq_ne5 : q ≠ 5)
    (hq5 : q % 5 = 1) (h125 : 125 ∣ σ 1 (q ^ n.factorization q)) : False := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_ge7 : 5 < q := by
    rw [hpf] at hq_mem
    simp only [mem_insert, mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hq_ne3
    · exact absurd rfl hq_ne5
    · exact h53
    · omega
    · omega
  have hq_mod3 : q % 3 ≠ 0 := fun h0 ↦ by
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq_prime.eq_one_or_self_of_dvd 3 this with h1 | h3
    · omega
    · exact hq_ne3 h3.symm
  have h125_exp := onetwentyfive_dvd_exp_of_onetwentyfive_dvd_sigma_k6 hq_prime hq5 h125
  have hσ124_dvd : σ 1 (q ^ 124) ∣ σ 1 (q ^ n.factorization q) := by
    simpa only [show (125 : ℕ) - 1 = 124 by decide] using
      sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 125) hq_prime (by decide) h125_exp
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have hq25_mod5 : q ^ 25 % 5 = 1 := by
    have h25 : q ^ 25 = (q ^ 5) ^ 5 := by ring
    have h2 : (q ^ 5) ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5_mod5]
    have h4 : (q ^ 5) ^ 4 % 5 = 1 := by
      have : (q ^ 5) ^ 4 = (q ^ 5) ^ 2 * (q ^ 5) ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [h25, pow_succ, Nat.mul_mod, h4, hq5_mod5]
  have hq5_mod3 : q ^ 5 % 3 ≠ 0 := fun h0 ↦ hq_mod3 <| by
    have h3 : 3 ∣ q ^ 5 := Nat.dvd_of_mod_eq_zero h0
    exact Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  have hq25_mod3 : q ^ 25 % 3 ≠ 0 := fun h0 ↦ hq_mod3 <| by
    have h3 : 3 ∣ q ^ 25 := Nat.dvd_of_mod_eq_zero h0
    exact Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  have hq_pow5_ge5 : 5 ≤ q ^ 5 := le_trans (by omega : 5 ≤ q) (Nat.le_self_pow (by decide) q)
  have hq_pow25_ge5 : 5 ≤ q ^ 25 := le_trans (by omega : 5 ≤ q) (Nat.le_self_pow (by decide) q)
  obtain ⟨h5M1, hM1_gt1, hM1_odd, hM1_nd3, hM1_nd5, hM1_five⟩ :=
    m5_props_k6 (by omega) hq5 hq_mod3
  obtain ⟨h5M2, hM2_gt1, hM2_odd, hM2_nd3, hM2_nd5, hM2_five⟩ :=
    m5_props_k6 hq_pow5_ge5 hq5_mod5 hq5_mod3
  obtain ⟨h5M3, hM3_gt1, hM3_odd, hM3_nd3, hM3_nd5, _⟩ :=
    m5_props_k6 hq_pow25_ge5 hq25_mod5 hq25_mod3
  set M₁ : ℕ := (1 + q + q ^ 2 + q ^ 3 + q ^ 4) / 5
  set M₂ : ℕ := (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) / 5
  set M₃ : ℕ := (1 + q ^ 25 + (q ^ 25) ^ 2 + (q ^ 25) ^ 3 + (q ^ 25) ^ 4) / 5
  have hσ124_eq : σ 1 (q ^ 124) = 125 * M₁ * M₂ * M₃ := by
    have hsum1 : σ 1 (q ^ 124) =
        (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range 25, (q ^ 5) ^ j := by
      rw [sigma_one_prime_pow hq_prime, show (124 : ℕ) + 1 = 5 * 25 by decide,
        ← geom_sum_step_five_k6]
    have hsum2 :
        ∑ j ∈ Finset.range 25, (q ^ 5) ^ j =
          (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) *
            ∑ j ∈ Finset.range 5, ((q ^ 5) ^ 5) ^ j := by
      rw [show (25 : ℕ) = 5 * 5 by decide, ← geom_sum_step_five_k6]
    have hsum3 : ∑ j ∈ Finset.range 5, ((q ^ 5) ^ 5) ^ j =
        1 + q ^ 25 + (q ^ 25) ^ 2 + (q ^ 25) ^ 3 + (q ^ 25) ^ 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      have h25 : (q ^ 5) ^ 5 = q ^ 25 := by ring
      rw [h25]
      ring
    rw [hsum1, hsum2, hsum3, ← h5M1, ← h5M2, ← h5M3]
    ring
  have hM1_dvd_σ : M₁ ∣ σ 1 (q ^ 124) := ⟨125 * M₂ * M₃, by rw [hσ124_eq]; ring⟩
  have hM2_dvd_σ : M₂ ∣ σ 1 (q ^ 124) := ⟨125 * M₁ * M₃, by rw [hσ124_eq]; ring⟩
  have hM3_dvd_σ : M₃ ∣ σ 1 (q ^ 124) := ⟨125 * M₁ * M₂, by rw [hσ124_eq]; ring⟩
  have hq5_dvd_q25 : q ^ 5 - 1 ∣ q ^ 25 - 1 := by
    have h25 : q ^ 25 - 1 =
        (q ^ 5 - 1) * (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) := by
      zify [Nat.one_le_pow 5 q hq_prime.pos, Nat.one_le_pow 25 q hq_prime.pos]
      ring
    exact ⟨1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4, h25⟩
  have h5_dvd2 : 5 ∣ 1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 := ⟨M₂, h5M2.symm⟩
  have h5_dvd3 : 5 ∣ 1 + q ^ 25 + (q ^ 25) ^ 2 + (q ^ 25) ^ 3 + (q ^ 25) ^ 4 := ⟨M₃, h5M3.symm⟩
  have hc12 : Nat.Coprime M₁ M₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m5_coprime_of_dvd_pred_k6 (Nat.one_le_pow 5 q hq_prime.pos) hM2_nd5 h5_dvd2
      (dvd_trans (Nat.gcd_dvd_left M₁ M₂) hM1_five) (Nat.gcd_dvd_right M₁ M₂)
  have hc13 : Nat.Coprime M₁ M₃ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m5_coprime_of_dvd_pred_k6 (Nat.one_le_pow 25 q hq_prime.pos) hM3_nd5 h5_dvd3
      (dvd_trans (dvd_trans (Nat.gcd_dvd_left M₁ M₃) hM1_five) hq5_dvd_q25)
      (Nat.gcd_dvd_right M₁ M₃)
  have hc23 : Nat.Coprime M₂ M₃ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    rw [show (q ^ 5) ^ 5 = q ^ 25 by ring] at hM2_five
    exact m5_coprime_of_dvd_pred_k6 (Nat.one_le_pow 25 q hq_prime.pos) hM3_nd5 h5_dvd3
      (dvd_trans (Nat.gcd_dvd_left M₂ M₃) hM2_five) (Nat.gcd_dvd_right M₂ M₃)
  have hmem_two : ∀ a b : ℕ, (∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ q → r = a ∨ r = b) →
      False := by
    intro a b hab
    have hprime_in : ∀ (M : ℕ), Odd M → ¬ (3 ∣ M) → ¬ (5 ∣ M) → M ∣ σ 1 (q ^ 124) →
        ∀ p : ℕ, p.Prime → p ∣ M → p = a ∨ p = b := by
      intro M hModd hMnd3 hMnd5 hMdvd p hp hpM
      have hp_odd : Odd p := odd_of_dvd_odd_k6 hModd hpM
      have hp_dvd_σ : p ∣ σ 1 (q ^ 124) := dvd_trans hpM hMdvd
      obtain ⟨hp_mem, hp_ne_q⟩ :=
        sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ124_dvd hp hp_odd hp_dvd_σ
      have hp_ne3 : p ≠ 3 := fun h ↦ hMnd3 (h ▸ hpM)
      have hp_ne5 : p ≠ 5 := fun h ↦ hMnd5 (h ▸ hpM)
      exact hab p hp_mem hp_ne3 hp_ne5 hp_ne_q
    exact three_pairwise_coprime_gt_one_dvd_two_primes_contra_k6 hM1_gt1 hM2_gt1 hM3_gt1
      hc12 hc13 hc23
      (hprime_in M₁ hM1_odd hM1_nd3 hM1_nd5 hM1_dvd_σ)
      (hprime_in M₂ hM2_odd hM2_nd3 hM2_nd5 hM2_dvd_σ)
      (hprime_in M₃ hM3_odd hM3_nd3 hM3_nd5 hM3_dvd_σ)
  rw [hpf] at hq_mem
  simp only [mem_insert, mem_singleton] at hq_mem
  rcases hq_mem with h | h | rfl | rfl | rfl
  · exact hq_ne3 h
  · exact hq_ne5 h
  · refine hmem_two q₄ q₅ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq |
        exact Or.inl rfl | exact Or.inr rfl
  · refine hmem_two q₃ q₅ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq |
        exact Or.inl rfl | exact Or.inr rfl
  · refine hmem_two q₃ q₄ fun r hr hr3 hr5 hrq ↦ ?_
    rw [hpf] at hr
    simp only [mem_insert, mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hr3 | exact absurd rfl hr5 | exact absurd rfl hrq |
        exact Or.inl rfl | exact Or.inr rfl

private theorem cyclotomic_five_two_contra_k6 {n q a : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hq_mem : q ∈ n.primeFactors)
    (hq5 : q % 5 = 1) (h25 : 25 ∣ σ 1 (q ^ n.factorization q))
    (honly : ∀ r ∈ n.primeFactors, r ≠ 3 → r ≠ 5 → r ≠ q → r % 5 = 1 → r = a) : False := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_ge11 : 11 ≤ q := by
    have := hq_prime.two_le
    have hq_odd := (odd_prime_mem_primeFactors_k6 hodd hq_mem).2.1
    have := Nat.odd_iff.mp hq_odd
    omega
  have hq_mod3 : q % 3 ≠ 0 := fun h0 ↦ by
    have : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hq_prime.eq_one_or_self_of_dvd 3 this with h1 | h3 <;> omega
  have h25_exp := twentyfive_dvd_exp_of_twentyfive_dvd_sigma_k6 hq_prime hq5 h25
  have hσ24_dvd : σ 1 (q ^ 24) ∣ σ 1 (q ^ n.factorization q) := by
    simpa only [show (25 : ℕ) - 1 = 24 by decide] using
      sigma_pow_sub_one_dvd_sigma_pow_k6 (d := 25) hq_prime (by decide) h25_exp
  have hq5_mod5 : q ^ 5 % 5 = 1 := by
    have h2 : q ^ 2 % 5 = 1 := by rw [sq, Nat.mul_mod, hq5]
    have h4 : q ^ 4 % 5 = 1 := by
      have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
      rw [this, Nat.mul_mod, h2]
    rw [pow_succ, Nat.mul_mod, h4, hq5]
  have hq5_mod3 : q ^ 5 % 3 ≠ 0 := fun h0 ↦ hq_mod3 <| by
    have h3 : 3 ∣ q ^ 5 := Nat.dvd_of_mod_eq_zero h0
    exact Nat.mod_eq_zero_of_dvd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3)
  have hq_pow5_ge5 : 5 ≤ q ^ 5 := le_trans (by omega : 5 ≤ q) (Nat.le_self_pow (by decide) q)
  obtain ⟨h5M1, hM1_gt1, hM1_odd, hM1_nd3, hM1_nd5, hM1_five⟩ :=
    m5_props_k6 (by omega) hq5 hq_mod3
  obtain ⟨h5M2, hM2_gt1, hM2_odd, hM2_nd3, hM2_nd5, _⟩ :=
    m5_props_k6 hq_pow5_ge5 hq5_mod5 hq5_mod3
  set M₁ : ℕ := (1 + q + q ^ 2 + q ^ 3 + q ^ 4) / 5
  set M₂ : ℕ := (1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4) / 5
  have hσ24_eq : σ 1 (q ^ 24) = 25 * M₁ * M₂ := by
    have hsum1 : σ 1 (q ^ 24) =
        (1 + q + q ^ 2 + q ^ 3 + q ^ 4) * ∑ j ∈ Finset.range 5, (q ^ 5) ^ j := by
      rw [sigma_one_prime_pow hq_prime, show (24 : ℕ) + 1 = 5 * 5 by decide,
        ← geom_sum_step_five_k6]
    have hsum2 : ∑ j ∈ Finset.range 5, (q ^ 5) ^ j =
        1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      ring
    rw [hsum1, hsum2, ← h5M1, ← h5M2]
    ring
  have hM1_dvd_σ : M₁ ∣ σ 1 (q ^ 24) := ⟨25 * M₂, by rw [hσ24_eq]; ring⟩
  have hM2_dvd_σ : M₂ ∣ σ 1 (q ^ 24) := ⟨25 * M₁, by rw [hσ24_eq]; ring⟩
  have h5_dvd2 : 5 ∣ 1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 := ⟨M₂, h5M2.symm⟩
  have hc12 : Nat.Coprime M₁ M₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    exact m5_coprime_of_dvd_pred_k6 (Nat.one_le_pow 5 q hq_prime.pos) hM2_nd5 h5_dvd2
      (dvd_trans (Nat.gcd_dvd_left M₁ M₂) hM1_five) (Nat.gcd_dvd_right M₁ M₂)
  have hprime_in1 : ∀ p : ℕ, p.Prime → p ∣ M₁ → p = a := by
    intro p hp hpM
    have hp_odd : Odd p := odd_of_dvd_odd_k6 hM1_odd hpM
    obtain ⟨hp_mem, hp_ne_q⟩ :=
      sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ24_dvd hp hp_odd (dvd_trans hpM hM1_dvd_σ)
    have hp_ne3 : p ≠ 3 := fun h ↦ hM1_nd3 (h ▸ hpM)
    have hp_ne5 : p ≠ 5 := fun h ↦ hM1_nd5 (h ▸ hpM)
    have hp_phi : p ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 :=
      dvd_trans hpM ⟨5, by rw [mul_comm, h5M1]⟩
    exact honly p hp_mem hp_ne3 hp_ne5 hp_ne_q (prime_dvd_phi5_mod_five_k6 hp hp_ne5 hp_phi)
  have hprime_in2 : ∀ p : ℕ, p.Prime → p ∣ M₂ → p = a := by
    intro p hp hpM
    have hp_odd : Odd p := odd_of_dvd_odd_k6 hM2_odd hpM
    obtain ⟨hp_mem, hp_ne_q⟩ :=
      sigma_even_exp_factors_in_n_k6 hperf hq_mem hσ24_dvd hp hp_odd (dvd_trans hpM hM2_dvd_σ)
    have hp_ne3 : p ≠ 3 := fun h ↦ hM2_nd3 (h ▸ hpM)
    have hp_ne5 : p ≠ 5 := fun h ↦ hM2_nd5 (h ▸ hpM)
    have hp_phi : p ∣ 1 + q ^ 5 + (q ^ 5) ^ 2 + (q ^ 5) ^ 3 + (q ^ 5) ^ 4 :=
      dvd_trans hpM ⟨5, by rw [mul_comm, h5M2]⟩
    exact honly p hp_mem hp_ne3 hp_ne5 hp_ne_q (prime_dvd_phi5_mod_five_k6 hp hp_ne5 hp_phi)
  exact two_pairwise_coprime_gt_one_dvd_one_prime_contra_k6 hM1_gt1 hM2_gt1 hc12 hprime_in1 hprime_in2

/-! ### Bloc B.1 — Tables exactes (`@[expose] def`) & Classification (`five_primes_classification_k6`) -/

@[expose] def unboundedPairsGe17K6 : List (ℕ × ℕ) :=
  ([19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
    113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
    227, 229, 233, 239, 241, 251].map (17, ·)) ++
  ([23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89].map (19, ·)) ++
  ([29, 31, 37, 41, 43, 47].map (23, ·)) ++
  [(29, 31)]

@[expose] def boundedPairsGe17K6 : List (ℕ × ℕ × ℕ) :=
  ([(257, 65535), (263, 9581), (269, 5277), (271, 4607), (277, 3364), (281, 2867), (283, 2673),
    (293, 2020), (307, 1535), (311, 1442), (313, 1401), (317, 1326), (331, 1126), (337, 1061),
    (347, 973), (349, 957), (353, 928), (359, 889), (367, 844), (373, 813), (379, 786), (383, 770),
    (389, 746), (397, 718), (401, 706), (409, 682), (419, 656), (421, 651), (431, 629), (433, 624),
    (439, 612), (443, 605), (449, 594), (457, 580), (461, 574), (463, 571), (467, 565), (479, 548),
    (487, 538), (491, 533), (499, 524), (503, 520), (509, 514)].map fun p ↦ (17, p.1, p.2)) ++
  ([(97, 9215), (101, 1919), (103, 1398), (107, 925), (109, 797), (113, 632), (127, 390),
    (131, 356), (137, 318), (139, 308), (149, 268), (151, 261), (157, 245), (163, 232),
    (167, 224), (173, 214), (179, 205), (181, 203)].map fun p ↦ (19, p.1, p.2)) ++
  ([(53, 963), (59, 334), (61, 281), (67, 198), (71, 169), (73, 159), (79, 136), (83, 126),
    (89, 114), (97, 103)].map fun p ↦ (23, p.1, p.2)) ++
  ([(37, 488), (41, 210), (43, 169), (47, 126), (53, 96), (59, 81), (61, 77), (67, 69)].map
    fun p ↦ (29, p.1, p.2)) ++
  ([(37, 230), (41, 142), (43, 122), (47, 98), (53, 79), (59, 68), (61, 66)].map
    fun p ↦ (31, p.1, p.2)) ++
  ([(41, 80), (43, 73), (47, 64), (53, 55)].map fun p ↦ (37, p.1, p.2)) ++
  ([(43, 61), (47, 55)].map fun p ↦ (41, p.1, p.2))

@[expose] def unboundedPairsQ13K6 : List (ℕ × ℕ) :=
  [17, 19, 23, 29, 31, 37, 41, 43].map (13, ·)

@[expose] def boundedPairsQ13K6 : List (ℕ × ℕ × ℕ) :=
  [(47, 1370), (53, 314), (59, 194), (61, 175), (67, 139), (71, 124), (73, 118), (79, 105),
    (83, 99), (89, 91)].map fun p ↦ (13, p.1, p.2)

@[expose] def unboundedPairsQ11K6 : List (ℕ × ℕ) :=
  [13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97].map (11, ·)

@[expose] def boundedPairsQ11K6 : List (ℕ × ℕ × ℕ) :=
  [(101, 9999), (103, 3399), (107, 1514), (109, 1199), (113, 861), (127, 466), (131, 419),
    (137, 367), (139, 353), (149, 302), (151, 294), (157, 273), (163, 257), (167, 247),
    (173, 235), (179, 225), (181, 222), (191, 208), (193, 206), (197, 202)].map
    fun p ↦ (11, p.1, p.2)

private def classifyPairCheckK6 (A B q₃ q₄ : ℕ) (unb : List (ℕ × ℕ)) (bnd : List (ℕ × ℕ × ℕ)) : Bool :=
  if A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1) < B * q₃ * q₄ * (q₄ + 2) then
    if A * (q₃ - 1) * (q₄ - 1) ≤ B * q₃ * q₄ then
      unb.any (fun p ↦ p.1 == q₃ && p.2 == q₄)
    else
      let D := A * (q₃ - 1) * (q₄ - 1) - B * q₃ * q₄
      let m := (A * (q₃ - 1) * (q₄ - 1) - 1) / D
      bnd.any (fun t ↦ t.1 == q₃ && t.2.1 == q₄ && t.2.2 == m)
  else true

private def classifyRangeK6 (A B q₃ : ℕ) (unb : List (ℕ × ℕ)) (bnd : List (ℕ × ℕ × ℕ))
    (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    (!isPrimeK6 lo || classifyPairCheckK6 A B q₃ lo unb bnd) &&
      classifyRangeK6 A B q₃ unb bnd (lo + 1) k

private theorem classifyPairCheckK6_of_range {A B q₃ : ℕ}
    {unb : List (ℕ × ℕ)} {bnd : List (ℕ × ℕ × ℕ)} {lo : ℕ} :
    ∀ k q₄ : ℕ, classifyRangeK6 A B q₃ unb bnd lo k = true → lo ≤ q₄ → q₄ < lo + k → q₄.Prime →
      classifyPairCheckK6 A B q₃ q₄ unb bnd = true
  | 0, _, _, hlo, hlt, _ => by omega
  | k + 1, q₄, hchk, hlo, hlt, hqp => by
    simp only [classifyRangeK6, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hp := (isPrimeK6_sound lo).mpr hqp
      rcases hchk.1 with hnotp | hok
      · rw [hp] at hnotp; contradiction
      · exact hok
    · exact classifyPairCheckK6_of_range k q₄ hchk.2 (by omega) (by omega) hqp

private theorem pair_from_classifyPairCheckK6 {A B q₃ q₄ q₅ : ℕ}
    {unb : List (ℕ × ℕ)} {bnd : List (ℕ × ℕ × ℕ)}
    (hq4_lt : q₄ + 2 ≤ q₅)
    (hab : A * (q₃ - 1) * (q₄ - 1) * (q₅ - 1) < B * q₃ * q₄ * q₅)
    (hchk : classifyPairCheckK6 A B q₃ q₄ unb bnd = true) :
    (q₃, q₄) ∈ unb ∨ ∃ m₅, (q₃, q₄, m₅) ∈ bnd ∧ q₅ ≤ m₅ := by
  have hq5_pos : 0 < q₅ := by omega
  have hmono : q₅ * (q₄ + 1) ≤ (q₅ - 1) * (q₄ + 2) := by
    have := mul_pred_le_of_le_k6 (a := q₄ + 2) (b := q₅) (by omega) hq4_lt
    simpa only [show q₄ + 2 - 1 = q₄ + 1 by omega] using this
  have hlt_mul :
      (A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅ < (B * q₃ * q₄ * (q₄ + 2)) * q₅ := by
    calc
      (A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅
        = (A * (q₃ - 1) * (q₄ - 1)) * (q₅ * (q₄ + 1)) := by ring
      _ ≤ (A * (q₃ - 1) * (q₄ - 1)) * ((q₅ - 1) * (q₄ + 2)) :=
          Nat.mul_le_mul_left _ hmono
      _ = (A * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) * (q₄ + 2) := by ring
      _ < (B * q₃ * q₄ * q₅) * (q₄ + 2) := Nat.mul_lt_mul_of_pos_right hab (by omega)
      _ = (B * q₃ * q₄ * (q₄ + 2)) * q₅ := by ring
  have hlt1 : A * (q₃ - 1) * (q₄ - 1) * (q₄ + 1) < B * q₃ * q₄ * (q₄ + 2) :=
    Nat.lt_of_mul_lt_mul_right hlt_mul
  unfold classifyPairCheckK6 at hchk
  simp only [hlt1, ↓reduceIte] at hchk
  split_ifs at hchk with hle
  · left
    rw [List.any_eq_true] at hchk
    obtain ⟨⟨x, y⟩, hmem, hxy⟩ := hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hxy
    rcases hxy with ⟨rfl, rfl⟩
    exact hmem
  · right
    set D : ℕ := A * (q₃ - 1) * (q₄ - 1) - B * q₃ * q₄
    set m : ℕ := (A * (q₃ - 1) * (q₄ - 1) - 1) / D
    have hD_pos : 0 < D := by omega
    have hDq5 : D * q₅ ≤ A * (q₃ - 1) * (q₄ - 1) - 1 := by
      have h1 : A * (q₃ - 1) * (q₄ - 1) = D + B * q₃ * q₄ := by omega
      have h2 : (D + B * q₃ * q₄) * (q₅ - 1) < B * q₃ * q₄ * q₅ := by
        simpa only [← h1] using hab
      have hsub : (D + B * q₃ * q₄) * (q₅ - 1) + (D + B * q₃ * q₄) = (D + B * q₃ * q₄) * q₅ := by
        zify [hq5_pos]
        ring
      have h4 : D * q₅ < D + B * q₃ * q₄ := by
        have hsum : (D + B * q₃ * q₄) * q₅ = D * q₅ + B * q₃ * q₄ * q₅ := by ring
        omega
      omega
    have hq5_le_m : q₅ ≤ m := (Nat.le_div_iff_mul_le hD_pos).mpr (by simpa only [mul_comm] using hDq5)
    rw [List.any_eq_true] at hchk
    obtain ⟨⟨x, y, z⟩, hmem, hxyz⟩ := hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hxyz
    rcases hxyz with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨m, hmem, hq5_le_m⟩

private theorem classifyRange_17_1 :
    classifyRangeK6 16 15 17 unboundedPairsGe17K6 boundedPairsGe17K6 19 125 = true := by decide
private theorem classifyRange_17_2 :
    classifyRangeK6 16 15 17 unboundedPairsGe17K6 boundedPairsGe17K6 144 125 = true := by decide
private theorem classifyRange_17_3 :
    classifyRangeK6 16 15 17 unboundedPairsGe17K6 boundedPairsGe17K6 269 125 = true := by decide
private theorem classifyRange_17_4 :
    classifyRangeK6 16 15 17 unboundedPairsGe17K6 boundedPairsGe17K6 394 120 = true := by decide
private theorem classifyRange_19_1 :
    classifyRangeK6 16 15 19 unboundedPairsGe17K6 boundedPairsGe17K6 21 90 = true := by decide
private theorem classifyRange_19_2 :
    classifyRangeK6 16 15 19 unboundedPairsGe17K6 boundedPairsGe17K6 111 85 = true := by decide
private theorem classifyRange_23 :
    classifyRangeK6 16 15 23 unboundedPairsGe17K6 boundedPairsGe17K6 25 85 = true := by decide
private theorem classifyRange_29 :
    classifyRangeK6 16 15 29 unboundedPairsGe17K6 boundedPairsGe17K6 31 45 = true := by decide
private theorem classifyRange_31 :
    classifyRangeK6 16 15 31 unboundedPairsGe17K6 boundedPairsGe17K6 33 35 = true := by decide
private theorem classifyRange_37 :
    classifyRangeK6 16 15 37 unboundedPairsGe17K6 boundedPairsGe17K6 39 20 = true := by decide
private theorem classifyRange_41 :
    classifyRangeK6 16 15 41 unboundedPairsGe17K6 boundedPairsGe17K6 43 10 = true := by decide
private theorem classifyRange_13 :
    classifyRangeK6 72 65 13 unboundedPairsQ13K6 boundedPairsQ13K6 17 75 = true := by decide
private theorem classifyRange_11_1 :
    classifyRangeK6 10 9 11 unboundedPairsQ11K6 boundedPairsQ11K6 13 100 = true := by decide
private theorem classifyRange_11_2 :
    classifyRangeK6 10 9 11 unboundedPairsQ11K6 boundedPairsQ11K6 113 90 = true := by decide

theorem five_primes_classification_k6 {n q₃ q₄ q₅ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hpf : n.primeFactors = {3, 5, q₃, q₄, q₅})
    (h53 : 5 < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) :
    q₃ ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) ∧
    (17 ≤ q₃ →
      (q₃, q₄) ∈ unboundedPairsGe17K6 ∨
        ∃ m₅, (q₃, q₄, m₅) ∈ boundedPairsGe17K6 ∧ q₅ ≤ m₅) ∧
    (q₃ = 13 →
      ((13, q₄) ∈ unboundedPairsQ13K6 ∨
          ∃ m₅, (13, q₄, m₅) ∈ boundedPairsQ13K6 ∧ q₅ ≤ m₅) ∧
        (n.factorization 3 = 2 ∨ (P.p = 5 ∧ P.α = 1))) ∧
    (q₃ = 11 →
      q₄ = 13 ∨
        (P.p = 5 ∧ P.α = 1 ∧
          ((11, q₄) ∈ unboundedPairsQ11K6 ∨
            ∃ m₅, (11, q₄, m₅) ∈ boundedPairsQ11K6 ∧ q₅ ≤ m₅))) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hmem3 : (3 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or]
  have hmem5 : (5 : ℕ) ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem3' : q₃ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem4 : q₄ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, true_or, or_true]
  have hmem5' : q₅ ∈ n.primeFactors := by
    rw [hpf]; simp only [mem_insert, mem_singleton, or_true]
  obtain ⟨hp3, hodd3, _⟩ := odd_prime_mem_primeFactors_k6 hodd hmem3'
  obtain ⟨hp4, hodd4, _⟩ := odd_prime_mem_primeFactors_k6 hodd hmem4
  obtain ⟨hp5, hodd5, _⟩ := odd_prime_mem_primeFactors_k6 hodd hmem5'
  have h7_not_mem : (7 : ℕ) ∉ n.primeFactors := by
    intro h7
    have h105 : 105 ∣ n := by
      have h3d : 3 ∣ n := Nat.dvd_of_mem_primeFactors hmem3
      have h5d : 5 ∣ n := Nat.dvd_of_mem_primeFactors hmem5
      have h7d : 7 ∣ n := Nat.dvd_of_mem_primeFactors h7
      have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
      exact (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7d
    exact sylvester_not_dvd_105 n hodd hperf h105
  have hq3_ne7 : q₃ ≠ 7 := by
    intro h
    subst h
    exact h7_not_mem hmem3'
  have hq3_ge11 : 11 ≤ q₃ := by
    have := Nat.odd_iff.mp hodd3
    have hne9 : q₃ ≠ 9 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
    omega
  have hq4_ge : q₃ + 2 ≤ q₄ := by
    have := Nat.odd_iff.mp hodd3
    have := Nat.odd_iff.mp hodd4
    omega
  have hq5_ge : q₄ + 2 ≤ q₅ := by
    have := Nat.odd_iff.mp hodd4
    have := Nat.odd_iff.mp hodd5
    omega
  have hq3_le41 : q₃ ≤ 41 := by
    by_contra hgt
    have hq3_odd : 43 ≤ q₃ := by
      have := Nat.odd_iff.mp hodd3
      omega
    have hq3_mod2 := Nat.odd_iff.mp hodd3
    rcases (by omega : q₃ = 43 ∨ 45 ≤ q₃) with rfl | h45_le
    · have hq4_ge47 : 47 ≤ q₄ := by
        have := Nat.odd_iff.mp hodd4
        have hne45 : q₄ ≠ 45 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
        omega
      have hq5_ge53 : 53 ≤ q₅ := by
        have := Nat.odd_iff.mp hodd5
        have hne49 : q₅ ≠ 49 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        have hne51 : q₅ ≠ 51 := fun h ↦ by rw [h] at hp5; exact absurd hp5 (by decide)
        omega
      exact abundancy_upper_bound_five_k6 (b₁ := 3) (b₂ := 5) (b₃ := 43) (b₄ := 47) (b₅ := 53)
        hperf hpf (by decide) h53 h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩
        ⟨by decide, hq4_ge47⟩ ⟨by decide, hq5_ge53⟩ (by decide)
    · have hq3_ge47 : 47 ≤ q₃ := by
        have := Nat.odd_iff.mp hodd3
        have hne45 : q₃ ≠ 45 := fun h ↦ by rw [h] at hp3; exact absurd hp3 (by decide)
        omega
      have hq4_ge49 : 49 ≤ q₄ := by omega
      have hq5_ge51 : 51 ≤ q₅ := by omega
      exact abundancy_upper_bound_five_k6 (b₁ := 3) (b₂ := 5) (b₃ := 47) (b₄ := 49) (b₅ := 51)
        hperf hpf (by decide) h53 h34 h45
        ⟨by decide, le_rfl⟩ ⟨by decide, le_rfl⟩ ⟨by decide, hq3_ge47⟩
        ⟨by decide, hq4_ge49⟩ ⟨by decide, hq5_ge51⟩ (by decide)
  have hq3_mem : q₃ ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by
    have hp3_check : isPrimeK6 q₃ = true := (isPrimeK6_sound q₃).mpr hp3
    have hfin : ∀ x ∈ List.range 42, 11 ≤ x → isPrimeK6 x = true →
        x ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41] : List ℕ) := by decide
    exact hfin q₃ (List.mem_range.mpr (by omega)) hq3_ge11 hp3_check
  have hab5 : 16 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1) < 15 * q₃ * q₄ * q₅ := by
    have h := abundancy_upper_bound_k6 hperf
    rw [hpf, prod_five_of_lt_k6 (by decide) h53 h34 h45,
      prod_five_of_lt_k6 (by decide) h53 h34 h45] at h
    have h3s : (3 : ℕ) - 1 = 2 := by decide
    have h5s : (5 : ℕ) - 1 = 4 := by decide
    rw [h3s, h5s] at h
    linarith
  have hge17 : 17 ≤ q₃ →
      (q₃, q₄) ∈ unboundedPairsGe17K6 ∨
        ∃ m₅, (q₃, q₄, m₅) ∈ boundedPairsGe17K6 ∧ q₅ ≤ m₅ := by
    intro h17
    have hq3_sub : q₃ = 17 ∨ q₃ = 19 ∨ q₃ = 23 ∨ q₃ = 29 ∨ q₃ = 31 ∨ q₃ = 37 ∨ q₃ = 41 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq3_mem
      rcases hq3_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hmono : q₅ * (q₄ + 1) ≤ (q₅ - 1) * (q₄ + 2) := by
      have := mul_pred_le_of_le_k6 (a := q₄ + 2) (b := q₅) (by omega) hq5_ge
      simpa only [show q₄ + 2 - 1 = q₄ + 1 by omega] using this
    have hlt_q4 : 16 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1) < 15 * q₃ * q₄ * (q₄ + 2) := by
      have hmul :
          (16 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅ < (15 * q₃ * q₄ * (q₄ + 2)) * q₅ := by
        calc
          (16 * (q₃ - 1) * (q₄ - 1) * (q₄ + 1)) * q₅
            = (16 * (q₃ - 1) * (q₄ - 1)) * (q₅ * (q₄ + 1)) := by ring
          _ ≤ (16 * (q₃ - 1) * (q₄ - 1)) * ((q₅ - 1) * (q₄ + 2)) :=
              Nat.mul_le_mul_left _ hmono
          _ = (16 * (q₃ - 1) * (q₄ - 1) * (q₅ - 1)) * (q₄ + 2) := by ring
          _ < (15 * q₃ * q₄ * q₅) * (q₄ + 2) := Nat.mul_lt_mul_of_pos_right hab5 (by omega)
          _ = (15 * q₃ * q₄ * (q₄ + 2)) * q₅ := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    rcases hq3_sub with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hq4_ub : q₄ ≤ 510 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      have hchk : classifyPairCheckK6 16 15 17 q₄ unboundedPairsGe17K6 boundedPairsGe17K6 = true := by
        rcases (by omega : q₄ < 144 ∨ (144 ≤ q₄ ∧ q₄ < 269) ∨ (269 ≤ q₄ ∧ q₄ < 394) ∨ 394 ≤ q₄) with
          h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
        · exact classifyPairCheckK6_of_range 125 q₄ classifyRange_17_1 (by omega) h1 hp4
        · exact classifyPairCheckK6_of_range 125 q₄ classifyRange_17_2 h1 h2 hp4
        · exact classifyPairCheckK6_of_range 125 q₄ classifyRange_17_3 h1 h2 hp4
        · exact classifyPairCheckK6_of_range 120 q₄ classifyRange_17_4 h1 (by omega) hp4
      exact pair_from_classifyPairCheckK6 hq5_ge hab5 hchk
    · have hq4_ub : q₄ ≤ 190 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      have hchk : classifyPairCheckK6 16 15 19 q₄ unboundedPairsGe17K6 boundedPairsGe17K6 = true := by
        rcases (by omega : q₄ < 111 ∨ 111 ≤ q₄) with h1 | h1
        · exact classifyPairCheckK6_of_range 90 q₄ classifyRange_19_1 (by omega) h1 hp4
        · exact classifyPairCheckK6_of_range 85 q₄ classifyRange_19_2 h1 (by omega) hp4
      exact pair_from_classifyPairCheckK6 hq5_ge hab5 hchk
    · have hq4_ub : q₄ ≤ 102 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      exact pair_from_classifyPairCheckK6 hq5_ge hab5
        (classifyPairCheckK6_of_range 85 q₄ classifyRange_23 (by omega) (by omega) hp4)
    · have hq4_ub : q₄ ≤ 68 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      exact pair_from_classifyPairCheckK6 hq5_ge hab5
        (classifyPairCheckK6_of_range 45 q₄ classifyRange_29 (by omega) (by omega) hp4)
    · have hq4_ub : q₄ ≤ 62 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      exact pair_from_classifyPairCheckK6 hq5_ge hab5
        (classifyPairCheckK6_of_range 35 q₄ classifyRange_31 (by omega) (by omega) hp4)
    · have hq4_ub : q₄ ≤ 53 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      exact pair_from_classifyPairCheckK6 hq5_ge hab5
        (classifyPairCheckK6_of_range 20 q₄ classifyRange_37 (by omega) (by omega) hp4)
    · have hq4_ub : q₄ ≤ 49 := by zify [show 1 ≤ q₄ by omega] at hlt_q4; nlinarith
      exact pair_from_classifyPairCheckK6 hq5_ge hab5
        (classifyPairCheckK6_of_range 10 q₄ classifyRange_41 (by omega) (by omega) hp4)
  have hq13 : q₃ = 13 →
      ((13, q₄) ∈ unboundedPairsQ13K6 ∨
          ∃ m₅, (13, q₄, m₅) ∈ boundedPairsQ13K6 ∧ q₅ ≤ m₅) ∧
        (n.factorization 3 = 2 ∨ (P.p = 5 ∧ P.α = 1)) := by
    rintro rfl
    obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ := odd_perfect_factorization_spec_k6 hperf P
    obtain ⟨h3_nep, h3_ev, h3_ge2⟩ := hmod3 3 hmem3 (by decide)
    have hcond : n.factorization 3 = 2 ∨ (P.p = 5 ∧ P.α = 1) := by
      by_contra hnot
      have h3_ge4 : 4 ≤ n.factorization 3 := by
        obtain ⟨k, hk⟩ := h3_ev
        omega
      have h5_ge2 : 2 ≤ n.factorization 5 := by
        by_cases hp5_eq : P.p = 5
        · have hα_ne1 : P.α ≠ 1 := fun h1 ↦ hnot (Or.inr ⟨hp5_eq, h1⟩)
          have hα5 : 5 ≤ P.α := by have := P.hα4; omega
          rw [← hp5_eq, hnp]
          omega
        · exact (hnon_euler 5 hmem5 (Ne.symm hp5_eq)).2
      have h13_ge2 : 2 ≤ n.factorization 13 := by
        by_cases hp13_eq : P.p = 13
        · have hα_ne1 : P.α ≠ 1 := by
            intro hα1
            have h7_dvd : 7 ∣ P.p + 1 := by rw [hp13_eq]; decide
            have h7_mem := (euler_succ_mem_k6 hperf P (by decide) (by decide) h7_dvd).1
            exact h7_not_mem h7_mem
          have hα5 : 5 ≤ P.α := by have := P.hα4; omega
          rw [← hp13_eq, hnp]
          omega
        · exact (hnon_euler 13 hmem3' (Ne.symm hp13_eq)).2
      have hσ3 : σ 1 (3 ^ 4) = 121 := by
        rw [sigma_one_pow_four_k6 (by decide : Nat.Prime 3)]; norm_num
      have hσ5 : σ 1 (5 ^ 2) = 31 := by
        rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 5)]; norm_num
      have hσ13 : σ 1 (13 ^ 2) = 183 := by
        rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 13)]; norm_num
      refine abundancy_bound_three_k6 hperf hmem3 hmem5 hmem3' (by decide) (by decide)
        h3_ge4 h5_ge2 h13_ge2 ?_
      rw [hσ3, hσ5, hσ13]
      norm_num
    have hab13 : 72 * (13 - 1) * (q₄ - 1) * (q₅ - 1) < 65 * 13 * q₄ * q₅ := by
      rcases hcond with hv3 | ⟨hp5_eq, hα1⟩
      · have hne : (n.primeFactors.erase 3).Nonempty := ⟨5, Finset.mem_erase.mpr ⟨by decide, hmem5⟩⟩
        have h := abundancy_upper_bound_exact_one_k6 hperf hmem3 hne
        have her : n.primeFactors.erase 3 = {5, 13, q₄, q₅} := by
          ext x
          rw [Finset.mem_erase, hpf]
          simp only [mem_insert, mem_singleton]
          omega
        have hσ3 : σ 1 (3 ^ 2) = 13 := by
          rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 3)]; norm_num
        rw [her, prod_four_of_lt_k6 (by decide) h34 h45,
          prod_four_of_lt_k6 (by decide) h34 h45, hv3, hσ3] at h
        linarith
      · have hne : (n.primeFactors.erase 5).Nonempty := ⟨3, Finset.mem_erase.mpr ⟨by decide, hmem3⟩⟩
        have h := abundancy_upper_bound_exact_one_k6 hperf hmem5 hne
        have her : n.primeFactors.erase 5 = {3, 13, q₄, q₅} := by
          ext x
          rw [Finset.mem_erase, hpf]
          simp only [mem_insert, mem_singleton]
          omega
        have hv5 : n.factorization 5 = 1 := by rw [← hp5_eq, hnp, hα1]
        have hσ5 : σ 1 (5 ^ 1) = 6 := by
          rw [sigma_one_pow_one_k6 (by decide : Nat.Prime 5)]
        rw [her, prod_four_of_lt_k6 (by decide) h34 h45,
          prod_four_of_lt_k6 (by decide) h34 h45, hv5, hσ5] at h
        linarith
    have hq4_ub : q₄ ≤ 89 := by
      have hmono : q₅ * (q₄ + 1) ≤ (q₅ - 1) * (q₄ + 2) := by
        have := mul_pred_le_of_le_k6 (a := q₄ + 2) (b := q₅) (by omega) hq5_ge
        simpa only [show q₄ + 2 - 1 = q₄ + 1 by omega] using this
      have hmul :
          (864 * (q₄ - 1) * (q₄ + 1)) * q₅ < (845 * q₄ * (q₄ + 2)) * q₅ := by
        calc
          (864 * (q₄ - 1) * (q₄ + 1)) * q₅
            = (864 * (q₄ - 1)) * (q₅ * (q₄ + 1)) := by ring
          _ ≤ (864 * (q₄ - 1)) * ((q₅ - 1) * (q₄ + 2)) :=
              Nat.mul_le_mul_left _ hmono
          _ = (72 * (13 - 1) * (q₄ - 1) * (q₅ - 1)) * (q₄ + 2) := by ring
          _ < (65 * 13 * q₄ * q₅) * (q₄ + 2) := Nat.mul_lt_mul_of_pos_right hab13 (by omega)
          _ = (845 * q₄ * (q₄ + 2)) * q₅ := by ring
      have hlt_q4 : 864 * (q₄ - 1) * (q₄ + 1) < 845 * q₄ * (q₄ + 2) :=
        Nat.lt_of_mul_lt_mul_right hmul
      zify [show 1 ≤ q₄ by omega] at hlt_q4
      nlinarith
    have hq4_mod2 := Nat.odd_iff.mp hodd4
    have hne15 : q₄ ≠ 15 := fun h ↦ by rw [h] at hp4; exact absurd hp4 (by decide)
    have hchk : classifyPairCheckK6 72 65 13 q₄ unboundedPairsQ13K6 boundedPairsQ13K6 = true :=
      classifyPairCheckK6_of_range 75 q₄ classifyRange_13 (by omega) (by omega) hp4
    exact ⟨pair_from_classifyPairCheckK6 hq5_ge hab13 hchk, hcond⟩
  have hq11 : q₃ = 11 →
      q₄ = 13 ∨
        (P.p = 5 ∧ P.α = 1 ∧
          ((11, q₄) ∈ unboundedPairsQ11K6 ∨
            ∃ m₅, (11, q₄, m₅) ∈ boundedPairsQ11K6 ∧ q₅ ≤ m₅)) := by
    rintro rfl
    by_cases hq4_13 : q₄ = 13
    · exact Or.inl hq4_13
    · right
      obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ := odd_perfect_factorization_spec_k6 hperf P
      obtain ⟨h3_nep, h3_ev, h3_ge2⟩ := hmod3 3 hmem3 (by decide)
      obtain ⟨h11_nep, h11_ev, h11_ge2⟩ := hmod3 11 hmem3' (by decide)
      have h3_ne2 : n.factorization 3 ≠ 2 := by
        intro hv3
        have h13_dvd : 13 ∣ σ 1 (3 ^ 2) := by
          rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 3)]
          norm_num
        have hσ_dvd : σ 1 (3 ^ 2) ∣ σ 1 (3 ^ n.factorization 3) := by rw [hv3]
        obtain ⟨h13_mem, _⟩ :=
          sigma_even_exp_factors_in_n_k6 hperf hmem3 hσ_dvd (by decide) (by decide) h13_dvd
        rw [hpf] at h13_mem
        simp only [mem_insert, mem_singleton] at h13_mem
        rcases h13_mem with h | h | h | h | h <;> omega
      have h3_ge4 : 4 ≤ n.factorization 3 := by
        obtain ⟨k, hk⟩ := h3_ev
        omega
      have hp5_a1 : P.p = 5 ∧ P.α = 1 := by
        by_contra hnot
        have h5_ge2 : 2 ≤ n.factorization 5 := by
          by_cases hp5_eq : P.p = 5
          · have hα_ne1 : P.α ≠ 1 := fun h1 ↦ hnot ⟨hp5_eq, h1⟩
            have hα5 : 5 ≤ P.α := by have := P.hα4; omega
            rw [← hp5_eq, hnp]
            omega
          · exact (hnon_euler 5 hmem5 (Ne.symm hp5_eq)).2
        have hσ3 : σ 1 (3 ^ 4) = 121 := by
          rw [sigma_one_pow_four_k6 (by decide : Nat.Prime 3)]; norm_num
        have hσ5 : σ 1 (5 ^ 2) = 31 := by
          rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 5)]; norm_num
        have hσ11 : σ 1 (11 ^ 2) = 133 := by
          rw [sigma_one_pow_two_k6 (by decide : Nat.Prime 11)]; norm_num
        refine abundancy_bound_three_k6 hperf hmem3 hmem5 hmem3' (by decide) (by decide)
          h3_ge4 h5_ge2 h11_ge2 ?_
        rw [hσ3, hσ5, hσ11]
        norm_num
      refine ⟨hp5_a1.1, hp5_a1.2, ?_⟩
      have hab11 : 10 * (11 - 1) * (q₄ - 1) * (q₅ - 1) < 9 * 11 * q₄ * q₅ := by
        have hne : (n.primeFactors.erase 5).Nonempty := ⟨3, Finset.mem_erase.mpr ⟨by decide, hmem3⟩⟩
        have h := abundancy_upper_bound_exact_one_k6 hperf hmem5 hne
        have her : n.primeFactors.erase 5 = {3, 11, q₄, q₅} := by
          ext x
          rw [Finset.mem_erase, hpf]
          simp only [mem_insert, mem_singleton]
          omega
        have hv5 : n.factorization 5 = 1 := by rw [← hp5_a1.1, hnp, hp5_a1.2]
        have hσ5 : σ 1 (5 ^ 1) = 6 := by rw [sigma_one_pow_one_k6 (by decide : Nat.Prime 5)]
        rw [her, prod_four_of_lt_k6 (by decide) h34 h45,
          prod_four_of_lt_k6 (by decide) h34 h45, hv5, hσ5] at h
        linarith
      have hq4_ub : q₄ ≤ 198 := by
        have hmono : q₅ * (q₄ + 1) ≤ (q₅ - 1) * (q₄ + 2) := by
          have := mul_pred_le_of_le_k6 (a := q₄ + 2) (b := q₅) (by omega) hq5_ge
          simpa only [show q₄ + 2 - 1 = q₄ + 1 by omega] using this
        have hmul :
            (100 * (q₄ - 1) * (q₄ + 1)) * q₅ < (99 * q₄ * (q₄ + 2)) * q₅ := by
          calc
            (100 * (q₄ - 1) * (q₄ + 1)) * q₅
              = (100 * (q₄ - 1)) * (q₅ * (q₄ + 1)) := by ring
            _ ≤ (100 * (q₄ - 1)) * ((q₅ - 1) * (q₄ + 2)) :=
                Nat.mul_le_mul_left _ hmono
            _ = (10 * (11 - 1) * (q₄ - 1) * (q₅ - 1)) * (q₄ + 2) := by ring
            _ < (9 * 11 * q₄ * q₅) * (q₄ + 2) := Nat.mul_lt_mul_of_pos_right hab11 (by omega)
            _ = (99 * q₄ * (q₄ + 2)) * q₅ := by ring
        have hlt_q4 : 100 * (q₄ - 1) * (q₄ + 1) < 99 * q₄ * (q₄ + 2) :=
          Nat.lt_of_mul_lt_mul_right hmul
        zify [show 1 ≤ q₄ by omega] at hlt_q4
        nlinarith
      have hchk : classifyPairCheckK6 10 9 11 q₄ unboundedPairsQ11K6 boundedPairsQ11K6 = true := by
        rcases (by omega : q₄ < 113 ∨ 113 ≤ q₄) with h1 | h1
        · exact classifyPairCheckK6_of_range 100 q₄ classifyRange_11_1 (by omega) h1 hp4
        · exact classifyPairCheckK6_of_range 90 q₄ classifyRange_11_2 h1 (by omega) hp4
      exact pair_from_classifyPairCheckK6 hq5_ge hab11 hchk
  exact ⟨hq3_mem, hge17, hq13, hq11⟩

end Strategy.Proofs
