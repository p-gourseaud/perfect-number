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

end Strategy.Proofs
