module

public import Assumptions.OddPerfect
import Assumptions.Proofs.Euler
import Assumptions.Proofs.Sylvester
import Assumptions.Proofs.AcquaahKonyagin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Preuve du théorème de Sylvester (1888) : `ω(N) ≥ 5`

Démontre `Assumptions.SylvesterOmegaGeFiveStmt` sans `sorry` ni `axiom` custom à partir de la
forme d'Euler (`Assumptions.Proofs.euler_odd_perfect`) et de `105 ∤ N`
(`Assumptions.Proofs.sylvester_not_dvd_105`), et décharge automatiquement la typeclass
`Assumptions.AssumeSylvesterOmegaGeFive`.

Plan de la preuve :
- **Bloc A** : socle Euler, parité et fermeture des facteurs premiers de `σ(q ^ e)` et `p + 1` ;
- **Bloc B** : bornes d'abondance purement sur `ℕ` (`∏ (q - 1) / q`, borne exacte en un premier,
  minoration sur un sous-ensemble de facteurs premiers) ;
- **Bloc C** : lemme de type Zsigmondy élémentaire pour diviseur premier impair `d ∣ e + 1` ;
- **Bloc D** : analyse modulo `5` et grande dichotomie pour `{3, 5, q₃, q₄}` ;
- **Bloc E** : élimination des cas `3 ∤ N`, `ω(N) ≤ 3`, `{3, 7, q₃, q₄}`, `{3, 5, 11, q₄}`,
  `{3, 5, 13, q₄}`, `{3, 5, q₃, q₄}` (`17 ≤ q₃ < q₄`) et synthèse finale.

Cf. `litterature/1888_Sylvester_Facteurs-premiers-parfaits-impairs.md`.
-/

public section

namespace Assumptions.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-! ### Utilitaires généraux -/

private theorem odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem self_le_sigma_one {m : ℕ} (hm : 0 < m) : m ≤ σ 1 m := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private theorem prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hpx⟩ := ih h
      exact ⟨x, mem_insert_of_mem hx, hpx⟩

private theorem sigma_one_eq_two_mul_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    σ 1 n = 2 * n := by
  rw [sigma_one_apply]
  exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf

private theorem primeFactors_nonempty_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    n.primeFactors.Nonempty := by
  have hne0 : n ≠ 0 := hperf.2.ne'
  have hne1 : n ≠ 1 := by
    intro h1
    have hσ := sigma_one_eq_two_mul_of_perfect hperf
    rw [h1] at hσ
    simp only [sigma_one_apply, Nat.divisors_one, sum_singleton, mul_one] at hσ
    omega
  exact ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne1, Nat.minFac_dvd n, hne0⟩⟩

/-! ### Bloc A — Socle Euler & fermeture -/

/-- **L1** : Tout facteur premier d'un entier impair est premier, impair et `≥ 3`. -/
private theorem odd_prime_mem_primeFactors_ge_three {n q : ℕ}
    (hodd : Odd n) (hq : q ∈ n.primeFactors) : q.Prime ∧ Odd q ∧ 3 ≤ q := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_odd : Odd q := odd_of_dvd_odd hodd (Nat.dvd_of_mem_primeFactors hq)
  have hq2 : 2 ≤ q := hq_prime.two_le
  have hq_mod : q % 2 = 1 := Nat.odd_iff.mp hq_odd
  exact ⟨hq_prime, hq_odd, by omega⟩

/-- **L2** : Propriétés de la factorisation d'un nombre parfait impair vis-à-vis de son premier
d'Euler `p`. -/
private theorem euler_prime_mem_and_non_euler_even {n p α m : ℕ}
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hp4 : p % 4 = 1) (hα4 : α % 4 = 1) (hn_eq : n = p ^ α * m ^ 2) :
    (p ∈ n.primeFactors ∧ n.factorization p = α ∧ 1 ≤ α) ∧
    (∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, q % 4 = 3 → q ≠ p ∧ Even (n.factorization q) ∧ 2 ≤ n.factorization q) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hα1 : 1 ≤ α := by omega
  have hm0 : m ≠ 0 := by
    intro hm
    rw [hm, zero_pow (by decide), mul_zero] at hn_eq
    exact hn0 hn_eq
  have hp_mem : p ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hn0⟩
    rw [hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (m ^ 2)
  have hn_fact_eq : ∀ q : ℕ, n.factorization q = α * p.factorization q + 2 * m.factorization q := by
    intro q
    rw [hn_eq, Nat.factorization_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm0)]
    simp only [FunLike.coe_add, Pi.add_apply, Nat.factorization_pow, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  have hnp : n.factorization p = α := by
    rw [hn_fact_eq p, hp.factorization_self, mul_one]
    have hmp : m.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp hcop)
    rw [hmp, mul_zero, add_zero]
  have hnon_euler : ∀ q ∈ n.primeFactors, q ≠ p →
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq hqp
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpq : p.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦
        hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp h)
    have hnq : n.factorization q = 2 * m.factorization q := by
      rw [hn_fact_eq q, hpq, mul_zero, zero_add]
    have hnq1 : 1 ≤ n.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hq)
    exact ⟨⟨m.factorization q, by omega⟩, by omega⟩
  refine ⟨⟨hp_mem, hnp, hα1⟩, hnon_euler, fun q hq hq4 ↦ ?_⟩
  have hqp : q ≠ p := by omega
  exact ⟨hqp, hnon_euler q hq hqp⟩

/-- **L3** : Tout diviseur premier impair de `σ 1 (q ^ v_q(n))` appartient à `n.primeFactors` et
est distinct de `q`. -/
private theorem prime_mem_primeFactors_of_dvd_sigma_pow {n q r : ℕ}
    (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors)
    (hr : r.Prime) (hr_odd : Odd r) (hdvd : r ∣ σ 1 (q ^ n.factorization q)) :
    r ∈ n.primeFactors ∧ r ≠ q := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hσ_dvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← sigma_one_eq_two_mul_of_perfect hperf, sigma_one_eq_prod_primeFactors hn0]
    exact dvd_prod_of_mem _ hq
  have hr_2n : r ∣ 2 * n := dvd_trans hdvd hσ_dvd
  have hr_n : r ∣ n := hr_odd.coprime_two_right.dvd_of_dvd_mul_left hr_2n
  have hr_mem : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hr_n, hn0⟩
  have hrq : r ≠ q := by
    intro h
    subst h
    have hcop := prime_coprime_sigma_one_prime_pow hr (n.factorization r)
    exact (hr.coprime_iff_not_dvd.mp hcop) hdvd
  exact ⟨hr_mem, hrq⟩

/-- **L3b** : Tout diviseur premier impair de `p + 1` (où `p` est le premier d'Euler de `n`)
appartient à `n.primeFactors` et est distinct de `p`. -/
private theorem prime_mem_primeFactors_of_dvd_euler_succ {n p α m r : ℕ}
    (hperf : Nat.Perfect n) (hp : p.Prime) (hcop : Nat.Coprime p m)
    (hp4 : p % 4 = 1) (hα4 : α % 4 = 1) (hn_eq : n = p ^ α * m ^ 2)
    (hr : r.Prime) (hr_odd : Odd r) (hdvd : r ∣ p + 1) :
    r ∈ n.primeFactors ∧ r ≠ p := by
  obtain ⟨⟨hp_mem, hnp, _⟩, _, _⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  have hα_odd : Odd α := Nat.odd_iff.mpr (by omega)
  have hp1_dvd : p + 1 ∣ σ 1 (p ^ n.factorization p) := by
    rw [hnp]
    exact one_add_dvd_sigma_one_prime_pow_of_odd hp hα_odd
  exact prime_mem_primeFactors_of_dvd_sigma_pow hperf hp_mem hr hr_odd (dvd_trans hdvd hp1_dvd)

/-! ### Bloc B — Bornes d'abondance purement sur `ℕ` -/

/-- **L4** : Monotonie de `x ↦ x / (x - 1)` sans division sur `ℕ`. -/
private theorem mul_pred_le_of_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have ha1 : a - 1 + 1 = a := by omega
  have hb1 : b - 1 + 1 = b := by omega
  have h1 : b * (a - 1) + b = b * a := by
    calc
      b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [ha1]
  have h2 : a * (b - 1) + a = a * b := by
    calc
      a * (b - 1) + a = a * (b - 1 + 1) := by ring
      _ = a * b := by rw [hb1]
  have h3 : b * a = a * b := mul_comm b a
  omega

/-- Inégalité stricte élémentaire `(q - 1) * σ 1 (q ^ e) < q * q ^ e` pour `q` premier. -/
private theorem pred_mul_sigma_lt_mul_pow {q : ℕ} (hq : q.Prime) (e : ℕ) :
    (q - 1) * σ 1 (q ^ e) < q * q ^ e := by
  have hgeom := sigma_one_prime_pow_geom_eq hq e
  rw [pow_succ'] at hgeom
  omega

/-- **L5** : Borne d'abondance globale `2 * ∏ (q - 1) < ∏ q` pour tout nombre parfait `n`. -/
private theorem abundancy_upper_bound_primeFactors {n : ℕ} (hperf : Nat.Perfect n) :
    2 * (∏ q ∈ n.primeFactors, (q - 1)) < ∏ q ∈ n.primeFactors, q := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  have hne : n.primeFactors.Nonempty := primeFactors_nonempty_of_perfect hperf
  have hprod_lt :
      ∏ q ∈ n.primeFactors, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ n.primeFactors, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · exact pred_mul_sigma_lt_mul_pow (Nat.prime_of_mem_primeFactors hq) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_of_perfect hperf]
  have hn_eq : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    have h := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact h
  rw [hσ_eq, hn_eq] at hprod_lt
  have hmul : (2 * ∏ q ∈ n.primeFactors, (q - 1)) * n < (∏ q ∈ n.primeFactors, q) * n := by
    calc
      (2 * ∏ q ∈ n.primeFactors, (q - 1)) * n
        = (∏ q ∈ n.primeFactors, (q - 1)) * (2 * n) := by ring
      _ < (∏ q ∈ n.primeFactors, q) * n := hprod_lt
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- **L6** : Borne d'abondance exacte en un premier `q₀ ∈ n.primeFactors` fixé. -/
private theorem abundancy_upper_bound_exact_one {n q₀ : ℕ} (hperf : Nat.Perfect n)
    (hq₀ : q₀ ∈ n.primeFactors) (hne : (n.primeFactors.erase q₀).Nonempty) :
    2 * q₀ ^ n.factorization q₀ * (∏ q ∈ n.primeFactors.erase q₀, (q - 1)) <
      σ 1 (q₀ ^ n.factorization q₀) * (∏ q ∈ n.primeFactors.erase q₀, q) := by
  have hpos : 0 < n := hperf.2
  have hn0 : n ≠ 0 := hpos.ne'
  let S := n.primeFactors.erase q₀
  have hprod_lt :
      ∏ q ∈ S, ((q - 1) * σ 1 (q ^ n.factorization q)) <
        ∏ q ∈ S, (q * q ^ n.factorization q) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_) hne
    · have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2
      have hσ_pos : 0 < σ 1 (q ^ n.factorization q) :=
        lt_of_lt_of_le (pow_pos hq_prime.pos _) (self_le_sigma_one (pow_pos hq_prime.pos _))
      exact Nat.mul_pos (by have := hq_prime.two_le; omega) hσ_pos
    · exact pred_mul_sigma_lt_mul_pow (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2) _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod_lt
  let A : ℕ := q₀ ^ n.factorization q₀
  let B : ℕ := σ 1 (q₀ ^ n.factorization q₀)
  have hq₀_prime : q₀.Prime := Nat.prime_of_mem_primeFactors hq₀
  have hA_pos : 0 < A := pow_pos hq₀_prime.pos _
  have hB_pos : 0 < B := lt_of_lt_of_le hA_pos (self_le_sigma_one hA_pos)
  have hAB_pos : 0 < A * B := Nat.mul_pos hA_pos hB_pos
  have hAn : A * (∏ q ∈ S, q ^ n.factorization q) = n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ q ^ n.factorization q) hq₀
    have hself := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hself
    rw [hself] at h
    exact h
  have hBσ : B * (∏ q ∈ S, σ 1 (q ^ n.factorization q)) = 2 * n := by
    have h := Finset.mul_prod_erase n.primeFactors (fun q ↦ σ 1 (q ^ n.factorization q)) hq₀
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_of_perfect hperf] at h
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

/-- **L7** : Minoration d'abondance sur un sous-ensemble `T ⊆ n.primeFactors` avec exposants
minorés `L q ≤ n.factorization q`. -/
private theorem abundancy_lower_bound_subset {n : ℕ} (hperf : Nat.Perfect n)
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
    exact self_le_sigma_one (pow_pos (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1).pos _)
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
      sigma_one_eq_two_mul_of_perfect hperf]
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

/-! ### Bloc C — Mini-Zsigmondy élémentaire pour diviseur premier impair `d` -/

private theorem geom_sum_nat_identity (A k : ℕ) (hA : 1 ≤ A) :
    1 + (A - 1) * ∑ j ∈ range k, A ^ j = A ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ← add_assoc, ih, pow_succ]
    have hA1 : 1 + (A - 1) = A := by omega
    calc
      A ^ k + (A - 1) * A ^ k = (1 + (A - 1)) * A ^ k := by ring
      _ = A * A ^ k := by rw [hA1]
      _ = A ^ k * A := mul_comm _ _

/-- **L8** : Si `d ∣ e + 1` (avec `1 ≤ d`), alors `σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ e)`. -/
private theorem sigma_prime_pow_dvd_of_succ_dvd {q d e : ℕ} (hq : q.Prime) (hd : 1 ≤ d)
    (hdvd : d ∣ e + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ e) := by
  rcases hdvd with ⟨k, hk⟩
  refine ⟨∑ j ∈ range k, (q ^ d) ^ j, ?_⟩
  have h1 : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
    have h := sigma_one_prime_pow_geom_eq hq (d - 1)
    rwa [Nat.sub_add_cancel hd] at h
  have hqd_sub : q ^ d - 1 = (q - 1) * σ 1 (q ^ (d - 1)) := by omega
  have h2 : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := sigma_one_prime_pow_geom_eq hq e
  have h3 : 1 + (q ^ d - 1) * ∑ j ∈ range k, (q ^ d) ^ j = (q ^ d) ^ k :=
    geom_sum_nat_identity (q ^ d) k (Nat.one_le_pow d q hq.pos)
  rw [hqd_sub, ← pow_mul, ← hk] at h3
  have h4 : (q - 1) * σ 1 (q ^ e) =
      (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ range k, (q ^ d) ^ j) := by
    have heq : 1 + (q - 1) * σ 1 (q ^ e) =
        1 + (q - 1) * (σ 1 (q ^ (d - 1)) * ∑ j ∈ range k, (q ^ d) ^ j) := by
      rw [h2, ← h3]
      ring
    omega
  exact Nat.eq_of_mul_eq_mul_left (by have := hq.two_le; omega) h4

/-- **L9** : Tout diviseur premier `r` de `σ 1 (q ^ (d - 1))` (pour `q, d` premiers) vérifie
`q ^ d % r = 1` et soit `(r = d ∧ q % d = 1)`, soit `d ∣ r - 1`. -/
private theorem prime_dvd_sigma_prime_pow_sub_one_imp {q d r : ℕ}
    (hq : q.Prime) (hd : d.Prime) (hr : r.Prime)
    (hdvd : r ∣ σ 1 (q ^ (d - 1))) :
    q ^ d % r = 1 ∧ ((r = d ∧ q % d = 1) ∨ d ∣ r - 1) := by
  have hd1 : 1 ≤ d := hd.one_le
  have hgeom : 1 + (q - 1) * σ 1 (q ^ (d - 1)) = q ^ d := by
    have h := sigma_one_prime_pow_geom_eq hq (d - 1)
    rwa [Nat.sub_add_cancel hd1] at h
  rcases dvd_mul_of_dvd_right hdvd (q - 1) with ⟨t, ht⟩
  have hqd_mod : q ^ d % r = 1 := by
    rw [← hgeom, ht, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.one_lt]
  refine ⟨hqd_mod, ?_⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact d.Prime := ⟨hd⟩
  have hqd_zmod : (q : ZMod r) ^ d = 1 := by
    have hmod : q ^ d ≡ 1 [MOD r] := by
      change q ^ d % r = 1 % r
      rw [hqd_mod, Nat.mod_eq_of_lt hr.one_lt]
    have hcast : ((q ^ d : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff (q ^ d) 1 r).mpr hmod
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hq_ne0 : (q : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hd.ne_zero] at hqd_zmod
    exact zero_ne_one hqd_zmod
  by_cases hq1 : (q : ZMod r) = 1
  · left
    have hσ_z0 : ((σ 1 (q ^ (d - 1)) : ℕ) : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hσ_sum : ((σ 1 (q ^ (d - 1)) : ℕ) : ZMod r) = (d : ZMod r) := by
      rw [sigma_one_prime_pow hq (d - 1), Nat.sub_add_cancel hd1, Nat.cast_sum]
      calc
        ∑ i ∈ range d, ((q ^ i : ℕ) : ZMod r)
          = ∑ i ∈ range d, (q : ZMod r) ^ i := by simp only [Nat.cast_pow]
        _ = ∑ _i ∈ range d, (1 : ZMod r) := by
            refine sum_congr rfl fun i _ ↦ ?_
            rw [hq1, one_pow]
        _ = (d : ZMod r) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
    have hd_z0 : (d : ZMod r) = 0 := by rw [← hσ_sum, hσ_z0]
    have hrd_dvd : r ∣ d := (ZMod.natCast_eq_zero_iff d r).mp hd_z0
    have hrd : r = d := (Nat.prime_dvd_prime_iff_eq hr hd).mp hrd_dvd
    subst hrd
    have hq_mod : q % r = 1 := by
      have hcast : ((q : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
        simpa only [Nat.cast_one] using hq1
      have hmeq : q ≡ 1 [MOD r] := (ZMod.natCast_eq_natCast_iff q 1 r).mp hcast
      change q % r = 1 % r at hmeq
      rwa [Nat.mod_eq_of_lt hr.one_lt] at hmeq
    exact ⟨rfl, hq_mod⟩
  · right
    have hord : orderOf (q : ZMod r) = d := orderOf_eq_prime hqd_zmod hq1
    have hdvd_card : orderOf (q : ZMod r) ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hq_ne0
    rwa [hord] at hdvd_card

/-- **L10** : Pour `q` premier et `d` premier impair, `d ^ 2 ∤ σ 1 (q ^ (d - 1))`. -/
private theorem not_sq_dvd_sigma_prime_pow_sub_one {q d : ℕ}
    (hq : q.Prime) (hd : d.Prime) (hd_odd : Odd d) :
    ¬ (d ^ 2 ∣ σ 1 (q ^ (d - 1))) := by
  intro hdvd2
  have hd_dvd : d ∣ σ 1 (q ^ (d - 1)) := dvd_trans (dvd_pow_self d (by decide)) hdvd2
  have h9 := (prime_dvd_sigma_prime_pow_sub_one_imp hq hd hd hd_dvd).2
  have hqd1 : q % d = 1 := by
    rcases h9 with ⟨_, h1⟩ | hdiv
    · exact h1
    · exfalso
      have hd2 : 2 ≤ d := hd.two_le
      have hle := Nat.le_of_dvd (by omega) hdiv
      omega
  set t : ℕ := q / d
  have hq_eq : q = 1 + t * d := by
    have hdiv : d * t + 1 = q := by
      have h := Nat.div_add_mod q d
      rw [hqd1] at h
      exact h
    have hmul : d * t = t * d := mul_comm d t
    omega
  have hd2_zero : (d : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow]
    exact ZMod.natCast_self (d ^ 2)
  have hpow : ∀ i : ℕ, (q : ZMod (d ^ 2)) ^ i =
      1 + (i : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) := by
    intro i
    induction i with
    | zero => simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    | succ i ih =>
      rw [pow_succ (q : ZMod (d ^ 2)) i, ih]
      have hq_z : (q : ZMod (d ^ 2)) = 1 + (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) := by
        rw [hq_eq]
        push_cast
        rfl
      rw [hq_z]
      calc
        (1 + (i : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2))) *
            (1 + (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)))
          = 1 + ((i : ZMod (d ^ 2)) + 1) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) +
              (i : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) ^ 2 *
                ((d : ZMod (d ^ 2)) * (d : ZMod (d ^ 2))) := by ring
        _ = 1 + ((i + 1 : ℕ) : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) := by
              rw [hd2_zero, mul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  have hsum : (∑ i ∈ range d, (q : ZMod (d ^ 2)) ^ i) = (d : ZMod (d ^ 2)) := by
    simp_rw [hpow]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hmul_sum :
        ∑ x ∈ range d, (x : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) =
          ((∑ x ∈ range d, x : ℕ) : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2)) := by
      rw [Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hmul_sum, Finset.sum_range_id]
    have heven : Even (d - 1) := by
      have := Nat.odd_iff.mp hd_odd
      exact Nat.even_iff.mpr (by omega)
    rcases heven with ⟨k, hk⟩
    have hdiv2 : d * (d - 1) / 2 = d * k := by
      have : d * (d - 1) = 2 * (d * k) := by rw [hk]; ring
      rw [this, Nat.mul_div_right _ (by decide)]
    rw [hdiv2]
    push_cast
    calc
      (d : ZMod (d ^ 2)) +
          (d : ZMod (d ^ 2)) * (k : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) * (d : ZMod (d ^ 2))
        = (d : ZMod (d ^ 2)) + (k : ZMod (d ^ 2)) * (t : ZMod (d ^ 2)) *
            ((d : ZMod (d ^ 2)) * (d : ZMod (d ^ 2))) := by ring
      _ = (d : ZMod (d ^ 2)) := by rw [hd2_zero, mul_zero, add_zero]
  have hσ_z0 : ((σ 1 (q ^ (d - 1)) : ℕ) : ZMod (d ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd2
  have hσ_eq : ((σ 1 (q ^ (d - 1)) : ℕ) : ZMod (d ^ 2)) = ∑ i ∈ range d, (q : ZMod (d ^ 2)) ^ i := by
    rw [sigma_one_prime_pow hq (d - 1), Nat.sub_add_cancel hd.one_le, Nat.cast_sum]
    simp only [Nat.cast_pow]
  rw [hσ_eq, hsum] at hσ_z0
  have hd2_dvd_d : d ^ 2 ∣ d := (ZMod.natCast_eq_zero_iff d (d ^ 2)).mp hσ_z0
  have hle : d ^ 2 ≤ d := Nat.le_of_dvd hd.pos hd2_dvd_d
  have hd2 : 2 ≤ d := hd.two_le
  have hlt : d < d * d := by
    calc
      d = d * 1 := (mul_one d).symm
      _ < d * d := Nat.mul_lt_mul_of_pos_left hd.one_lt hd.pos
  rw [sq] at hle
  omega

/-- **L11** : Mini-Zsigmondy élémentaire : pour `q, d` premiers impairs, `σ 1 (q ^ (d - 1))`
possède un diviseur premier primitif `r` vérifiant `2 * d ∣ r - 1` et `q ^ d % r = 1`. -/
private theorem exists_primitive_prime_dvd_sigma_sub_one {q d : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hd : d.Prime) (hd_odd : Odd d) :
    ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ q ∧ r ≠ d ∧
      r ∣ σ 1 (q ^ (d - 1)) ∧ (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 := by
  let S : ℕ := σ 1 (q ^ (d - 1))
  have hd1 : 1 ≤ d := hd.one_le
  have hS_odd : Odd S := by
    have hnot_odd : ¬ Odd (d - 1) := by
      have := Nat.odd_iff.mp hd_odd
      rw [Nat.odd_iff]
      omega
    have hnot_ev : ¬ Even S := by
      dsimp only [S]
      rw [even_sigma_one_prime_pow_iff hq hq_odd (d - 1)]
      exact hnot_odd
    exact Nat.not_even_iff_odd.mp hnot_ev
  have hd_lt_S : d < S := by
    dsimp only [S]
    rw [sigma_one_prime_pow hq (d - 1), Nat.sub_add_cancel hd1]
    calc
      d = ∑ _i ∈ range d, (1 : ℕ) := by rw [sum_const, card_range, smul_eq_mul, mul_one]
      _ < ∑ i ∈ range d, q ^ i := by
        refine Finset.sum_lt_sum (fun i _ ↦ Nat.one_le_pow i q hq.pos) ?_
        refine ⟨1, mem_range.mpr hd.one_lt, ?_⟩
        rw [pow_one]
        exact hq.one_lt
  let M : ℕ := if d ∣ S then S / d else S
  have hM_dvd : M ∣ S := by
    dsimp only [M]
    split_ifs with h
    · exact Nat.div_dvd_of_dvd h
    · exact dvd_rfl
  have hd_ndvd_M : ¬ (d ∣ M) := by
    dsimp only [M]
    split_ifs with h
    · intro hdM
      have hd2 : d ^ 2 ∣ S := by
        rw [sq, ← Nat.mul_div_cancel' h]
        exact mul_dvd_mul_left d hdM
      exact not_sq_dvd_sigma_prime_pow_sub_one hq hd hd_odd hd2
    · exact h
  have hM_gt1 : 1 < M := by
    dsimp only [M]
    split_ifs with h
    · have hmul : d * (S / d) = S := Nat.mul_div_cancel' h
      by_contra hle
      have hle1 : S / d ≤ 1 := by omega
      have : S ≤ d := by
        calc
          S = d * (S / d) := hmul.symm
          _ ≤ d * 1 := Nat.mul_le_mul_left d hle1
          _ = d := mul_one d
      omega
    · exact lt_trans hd.one_lt hd_lt_S
  let r : ℕ := M.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_M : r ∣ M := Nat.minFac_dvd M
  have hr_dvd_S : r ∣ S := dvd_trans hr_dvd_M hM_dvd
  have hr_odd : Odd r := odd_of_dvd_odd hS_odd hr_dvd_S
  have hr_ne_d : r ≠ d := by
    intro h
    rw [h] at hr_dvd_M
    exact hd_ndvd_M hr_dvd_M
  have hr_ne_q : r ≠ q := by
    intro h
    rw [h] at hr_dvd_S
    exact (hq.coprime_iff_not_dvd.mp (prime_coprime_sigma_one_prime_pow hq (d - 1))) hr_dvd_S
  obtain ⟨hqd_mod, hcases⟩ := prime_dvd_sigma_prime_pow_sub_one_imp hq hd hr_prime hr_dvd_S
  have hd_dvd_r1 : d ∣ r - 1 := by
    rcases hcases with ⟨heq, _⟩ | hdiv
    · exact absurd heq hr_ne_d
    · exact hdiv
  have h2_dvd_r1 : 2 ∣ r - 1 := by
    have := Nat.odd_iff.mp hr_odd
    omega
  have h2d_dvd_r1 : (2 * d) ∣ (r - 1) :=
    hd_odd.coprime_two_left.mul_dvd_of_dvd_of_dvd h2_dvd_r1 hd_dvd_r1
  exact ⟨r, hr_prime, hr_odd, hr_ne_q, hr_ne_d, hr_dvd_S, h2d_dvd_r1, hqd_mod⟩

/-- **L12a** : Lemme tueur pour un nombre parfait impair : tout diviseur premier impair `d` de
`v_q(n) + 1` force un facteur premier `r ∈ n.primeFactors \ {q}` avec `2 * d ∣ r - 1` et
`q ^ d % r = 1`. -/
private theorem killer_lemma_for_odd_perfect {n q d : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hq : q ∈ n.primeFactors)
    (hd : d.Prime) (hd_odd : Odd d) (hdvd : d ∣ n.factorization q + 1) :
    ∃ r ∈ n.primeFactors, r ≠ q ∧ (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 := by
  obtain ⟨hq_prime, hq_odd, _⟩ := odd_prime_mem_primeFactors_ge_three hodd hq
  obtain ⟨r, hr_prime, hr_odd, _, _, hr_dvd_sub, h2d_dvd, hqd_mod⟩ :=
    exists_primitive_prime_dvd_sigma_sub_one hq_prime hq_odd hd hd_odd
  have hsub_dvd : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ n.factorization q) :=
    sigma_prime_pow_dvd_of_succ_dvd hq_prime hd.one_le hdvd
  obtain ⟨hr_mem, hr_ne_q⟩ :=
    prime_mem_primeFactors_of_dvd_sigma_pow hperf hq hr_prime hr_odd (dvd_trans hr_dvd_sub hsub_dvd)
  exact ⟨r, hr_mem, hr_ne_q, h2d_dvd, hqd_mod⟩

/-- **L12b** : Tout facteur premier non-Euler `q ≠ p` d'un nombre parfait impair possède un
successeur tueur `(d, r)` avec `d` premier impair, `r ∈ n.primeFactors \ {q}`, `2 * d ∣ r - 1` et
`q ^ d % r = 1`. -/
private theorem non_euler_has_killer_successor {n p α m q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hn_eq : n = p ^ α * m ^ 2) (hq : q ∈ n.primeFactors) (hqp : q ≠ p) :
    ∃ d r : ℕ, d.Prime ∧ Odd d ∧ r ∈ n.primeFactors ∧ r ≠ q ∧
      (2 * d) ∣ (r - 1) ∧ q ^ d % r = 1 := by
  obtain ⟨_, hnon_euler, _⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  obtain ⟨hq_ev, hq_ge2⟩ := hnon_euler q hq hqp
  have hsucc_odd : Odd (n.factorization q + 1) := by
    rcases hq_ev with ⟨k, hk⟩
    exact ⟨k, by omega⟩
  let d : ℕ := (n.factorization q + 1).minFac
  have hd_prime : d.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : d ∣ n.factorization q + 1 := Nat.minFac_dvd _
  have hd_odd : Odd d := odd_of_dvd_odd hsucc_odd hd_dvd
  obtain ⟨r, hr_mem, hr_ne_q, h2d_dvd, hqd_mod⟩ :=
    killer_lemma_for_odd_perfect hodd hperf hq hd_prime hd_odd hd_dvd
  exact ⟨d, r, hd_prime, hd_odd, hr_mem, hr_ne_q, h2d_dvd, hqd_mod⟩

/-! ### Bloc D — Analyse modulo `5` & Grande Dichotomie pour `{3, 5, q₃, q₄}` -/

private theorem sigma_one_prime_pow_mod_five_of_mod_five_eq_one
    {q : ℕ} (hq : q.Prime) (hq5 : q % 5 = 1) (e : ℕ) :
    σ 1 (q ^ e) % 5 = (e + 1) % 5 := by
  rw [sigma_one_prime_pow hq]
  induction e with
  | zero => simp only [zero_add, range_one, sum_singleton, pow_zero]
  | succ e ih =>
    rw [sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hq5, one_pow]
    omega

/-- **L13a** : Pour `q` premier et `e` pair, si `5 ∣ σ 1 (q ^ e)` alors `q % 5 = 1` et
`5 ∣ e + 1`. -/
private theorem five_dvd_sigma_prime_pow_of_even {q e : ℕ}
    (hq : q.Prime) (he : Even e) (h5 : 5 ∣ σ 1 (q ^ e)) :
    q % 5 = 1 ∧ 5 ∣ (e + 1) := by
  have hgeom : 1 + (q - 1) * σ 1 (q ^ e) = q ^ (e + 1) := sigma_one_prime_pow_geom_eq hq e
  rcases dvd_mul_of_dvd_right h5 (q - 1) with ⟨t, ht⟩
  have hpow_mod : q ^ (e + 1) % 5 = 1 := by
    rw [← hgeom, ht, Nat.add_mul_mod_self_left]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow_z : (q : ZMod 5) ^ (e + 1) = 1 := by
    have hmeq : q ^ (e + 1) ≡ 1 [MOD 5] := hpow_mod
    have hcast : ((q ^ (e + 1) : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff (q ^ (e + 1)) 1 5).mpr hmeq
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hq_ne0 : (q : ZMod 5) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero e)] at hpow_z
    exact zero_ne_one hpow_z
  have hord_e : orderOf (q : ZMod 5) ∣ e + 1 := orderOf_dvd_of_pow_eq_one hpow_z
  have hord_4 : orderOf (q : ZMod 5) ∣ 4 := ZMod.orderOf_dvd_card_sub_one hq_ne0
  have he1_odd : Odd (e + 1) := by
    rcases he with ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  have hcop : Nat.Coprime (e + 1) 4 := by
    simpa only [show (4 : ℕ) = 2 ^ 2 by rfl] using he1_odd.coprime_two_right.pow_right 2
  have hord_1 : orderOf (q : ZMod 5) ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hord_e hord_4
  have hq_z1 : (q : ZMod 5) = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_1)
  have hq5 : q % 5 = 1 := by
    have hcast : ((q : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
      simpa only [Nat.cast_one] using hq_z1
    exact (ZMod.natCast_eq_natCast_iff q 1 5).mp hcast
  have hσ_mod := sigma_one_prime_pow_mod_five_of_mod_five_eq_one hq hq5 e
  have h5_e1 : 5 ∣ e + 1 := by
    have h0 : σ 1 (q ^ e) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact ⟨hq5, h5_e1⟩

/-- **L13b** : Pour `p` premier et `α % 4 = 1`, si `5 ∣ σ 1 (p ^ α)` alors soit `p % 5 = 4`, soit
`p % 5 = 1 ∧ 5 ∣ α + 1`. -/
private theorem five_dvd_sigma_prime_pow_of_mod_four_eq_one {p α : ℕ}
    (hp : p.Prime) (hα4 : α % 4 = 1) (h5 : 5 ∣ σ 1 (p ^ α)) :
    p % 5 = 4 ∨ (p % 5 = 1 ∧ 5 ∣ (α + 1)) := by
  have hgeom : 1 + (p - 1) * σ 1 (p ^ α) = p ^ (α + 1) := sigma_one_prime_pow_geom_eq hp α
  rcases dvd_mul_of_dvd_right h5 (p - 1) with ⟨t, ht⟩
  have hpow_mod : p ^ (α + 1) % 5 = 1 := by
    rw [← hgeom, ht, Nat.add_mul_mod_self_left]
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hpow_z : (p : ZMod 5) ^ (α + 1) = 1 := by
    have hmeq : p ^ (α + 1) ≡ 1 [MOD 5] := hpow_mod
    have hcast : ((p ^ (α + 1) : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff (p ^ (α + 1)) 1 5).mpr hmeq
    simpa only [Nat.cast_pow, Nat.cast_one] using hcast
  have hp_ne0 : (p : ZMod 5) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero α)] at hpow_z
    exact zero_ne_one hpow_z
  have hord_α : orderOf (p : ZMod 5) ∣ α + 1 := orderOf_dvd_of_pow_eq_one hpow_z
  have hord_4 : orderOf (p : ZMod 5) ∣ 4 := ZMod.orderOf_dvd_card_sub_one hp_ne0
  have hord_ne4 : orderOf (p : ZMod 5) ≠ 4 := by
    intro h4
    rw [h4] at hord_α
    have : (α + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hord_α
    omega
  have hord_dvd2 : orderOf (p : ZMod 5) ∣ 2 := by
    have hle : orderOf (p : ZMod 5) ≤ 4 := Nat.le_of_dvd (by decide) hord_4
    have hpos : 0 < orderOf (p : ZMod 5) := Nat.pos_of_dvd_of_pos hord_4 (by decide)
    interval_cases h : orderOf (p : ZMod 5)
    · exact one_dvd 2
    · exact dvd_rfl
    · exact absurd hord_4 (by decide)
    · exact absurd rfl hord_ne4
  have hp2_z : (p : ZMod 5) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd2
  have hp2_mod : p ^ 2 % 5 = 1 := by
    have hcast : ((p ^ 2 : ℕ) : ZMod 5) = ((1 : ℕ) : ZMod 5) := by
      simpa only [Nat.cast_pow, Nat.cast_one] using hp2_z
    exact (ZMod.natCast_eq_natCast_iff (p ^ 2) 1 5).mp hcast
  have hp5_cases : p % 5 = 4 ∨ p % 5 = 1 := by
    rw [sq, Nat.mul_mod] at hp2_mod
    have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
    interval_cases h : p % 5
    · simp at hp2_mod
    · exact Or.inr rfl
    · simp at hp2_mod
    · simp at hp2_mod
    · exact Or.inl rfl
  rcases hp5_cases with h4 | h1
  · exact Or.inl h4
  · right
    have hσ_mod := sigma_one_prime_pow_mod_five_of_mod_five_eq_one hp h1 α
    have h0 : σ 1 (p ^ α) % 5 = 0 := Nat.mod_eq_zero_of_dvd h5
    exact ⟨h1, Nat.dvd_of_mod_eq_zero (by omega)⟩

/-- **L14 (Grande Dichotomie)** : Si `n` est un nombre parfait impair avec
`n.primeFactors = {3, 5, q₃, q₄}` (`11 ≤ q₃ < q₄`) et premier d'Euler `p`, alors soit
`q₃ % 10 = 1 ∧ q₄ % 10 = 1`, soit `p ∈ {q₃, q₄} ∧ p % 20 = 9`. -/
private theorem grand_dichotomy_three_five_four_primes {n p α m q₃ q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hp4 : p % 4 = 1) (hα4 : α % 4 = 1)
    (hn_eq : n = p ^ α * m ^ 2)
    (h11 : 11 ≤ q₃) (hqlt : q₃ < q₄)
    (hpf : n.primeFactors = {3, 5, q₃, q₄}) :
    (q₃ % 10 = 1 ∧ q₄ % 10 = 1) ∨ (p ∈ ({q₃, q₄} : Finset ℕ) ∧ p % 20 = 9) := by
  have hn0 : n ≠ 0 := hperf.2.ne'
  obtain ⟨⟨_, hnp, _⟩, hnon_euler, hmod3⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  have h5_mem : 5 ∈ n.primeFactors := by rw [hpf]; simp
  have h5_dvd_σ : 5 ∣ ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_eq_two_mul_of_perfect hperf]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h5_mem) 2
  obtain ⟨q, hq_mem, h5_dvd_σq⟩ := prime_dvd_finset_prod n.primeFactors _ (by decide) h5_dvd_σ
  obtain ⟨hq_prime, hq_odd, _⟩ := odd_prime_mem_primeFactors_ge_three hodd hq_mem
  have hq_ne5 : q ≠ 5 := by
    intro h
    subst h
    exact ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
      (prime_coprime_sigma_one_prime_pow (by decide) _)) h5_dvd_σq
  have hq_ne3 : q ≠ 3 := by
    intro h
    subst h
    have h3_ev : Even (n.factorization 3) := (hmod3 3 hq_mem rfl).2.1
    have h3_5 := (five_dvd_sigma_prime_pow_of_even (by decide) h3_ev h5_dvd_σq).1
    omega
  have hq_in : q = q₃ ∨ q = q₄ := by
    rw [hpf] at hq_mem
    simp only [mem_insert, mem_singleton] at hq_mem
    rcases hq_mem with rfl | rfl | rfl | rfl
    · exact absurd rfl hq_ne3
    · exact absurd rfl hq_ne5
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hboth_of_five : q % 5 = 1 → 5 ∣ n.factorization q + 1 →
      q₃ % 10 = 1 ∧ q₄ % 10 = 1 := by
    intro hq5 h5_dvd
    have hq10 : q % 10 = 1 := by
      have := Nat.odd_iff.mp hq_odd
      omega
    obtain ⟨r, hr_mem, hr_ne_q, h10_dvd, _⟩ :=
      killer_lemma_for_odd_perfect hodd hperf hq_mem (by decide) (by decide) h5_dvd
    have hr_in : r = q₃ ∨ r = q₄ := by
      rw [hpf] at hr_mem
      simp only [mem_insert, mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl
      · exfalso
        have hle := Nat.le_of_dvd (by decide) h10_dvd
        omega
      · exfalso
        have hle := Nat.le_of_dvd (by decide) h10_dvd
        omega
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hr10 : r % 10 = 1 := by
      rcases h10_dvd with ⟨k, hk⟩
      have hr_ge : 11 ≤ r := by rcases hr_in with rfl | rfl <;> omega
      omega
    rcases hq_in with rfl | rfl <;> rcases hr_in with rfl | rfl
    · exact absurd rfl hr_ne_q
    · exact ⟨hq10, hr10⟩
    · exact ⟨hr10, hq10⟩
    · exact absurd rfl hr_ne_q
  by_cases hqp : q = p
  · subst hqp
    have h5_pα : 5 ∣ σ 1 (q ^ α) := by rwa [← hnp]
    rcases five_dvd_sigma_prime_pow_of_mod_four_eq_one hp hα4 h5_pα with h4 | ⟨h1, h5_α⟩
    · right
      refine ⟨?_, by omega⟩
      simp only [mem_insert, mem_singleton]
      exact hq_in
    · left
      rw [← hnp] at h5_α
      exact hboth_of_five h1 h5_α
  · left
    obtain ⟨hq_ev, _⟩ := hnon_euler q hq_mem hqp
    obtain ⟨hq5, h5_dvd⟩ := five_dvd_sigma_prime_pow_of_even hq_prime hq_ev h5_dvd_σq
    exact hboth_of_five hq5 h5_dvd

/-! ### Bloc E — Utilitaires d'élimination et cas `3 ∤ N`, `ω ≤ 3`, `{3, 7, q₃, q₄}` -/

private theorem abundancy_bound_two {a₁ a₂ q₁ q₂ : ℕ}
    (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (h₁ : a₁ ≤ q₁) (h₂ : a₂ ≤ q₂)
    (hlt : 2 * ((q₁ - 1) * (q₂ - 1)) < q₁ * q₂) :
    2 * ((a₁ - 1) * (a₂ - 1)) < a₁ * a₂ := by
  have m1 := mul_pred_le_of_le ha₁ h₁
  have m2 := mul_pred_le_of_le ha₂ h₂
  have hmul : 2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1))) ≤
      2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1))) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul m1 m2)
  have ha_pos : 0 < a₁ * a₂ := Nat.mul_pos (by omega) (by omega)
  have hfinal : (2 * ((a₁ - 1) * (a₂ - 1))) * (q₁ * q₂) < (a₁ * a₂) * (q₁ * q₂) := by
    calc
      (2 * ((a₁ - 1) * (a₂ - 1))) * (q₁ * q₂)
        = 2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1))) := by ring
      _ ≤ 2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1))) := hmul
      _ = (a₁ * a₂) * (2 * ((q₁ - 1) * (q₂ - 1))) := by ring
      _ < (a₁ * a₂) * (q₁ * q₂) := Nat.mul_lt_mul_of_pos_left hlt ha_pos
  exact Nat.lt_of_mul_lt_mul_right hfinal

private theorem abundancy_bound_three {a₁ a₂ a₃ q₁ q₂ q₃ : ℕ}
    (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (ha₃ : 2 ≤ a₃)
    (h₁ : a₁ ≤ q₁) (h₂ : a₂ ≤ q₂) (h₃ : a₃ ≤ q₃)
    (hlt : 2 * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1)) < q₁ * q₂ * q₃) :
    2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1)) < a₁ * a₂ * a₃ := by
  have m1 := mul_pred_le_of_le ha₁ h₁
  have m2 := mul_pred_le_of_le ha₂ h₂
  have m3 := mul_pred_le_of_le ha₃ h₃
  have hmul : 2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1)) * (q₃ * (a₃ - 1))) ≤
      2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1)) * (a₃ * (q₃ - 1))) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3)
  have ha_pos : 0 < a₁ * a₂ * a₃ := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hfinal :
      (2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1))) * (q₁ * q₂ * q₃) <
        (a₁ * a₂ * a₃) * (q₁ * q₂ * q₃) := by
    calc
      (2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1))) * (q₁ * q₂ * q₃)
        = 2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1)) * (q₃ * (a₃ - 1))) := by ring
      _ ≤ 2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1)) * (a₃ * (q₃ - 1))) := hmul
      _ = (a₁ * a₂ * a₃) * (2 * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1))) := by ring
      _ < (a₁ * a₂ * a₃) * (q₁ * q₂ * q₃) := Nat.mul_lt_mul_of_pos_left hlt ha_pos
  exact Nat.lt_of_mul_lt_mul_right hfinal

private theorem abundancy_bound_four {a₁ a₂ a₃ a₄ q₁ q₂ q₃ q₄ : ℕ}
    (ha₁ : 2 ≤ a₁) (ha₂ : 2 ≤ a₂) (ha₃ : 2 ≤ a₃) (ha₄ : 2 ≤ a₄)
    (h₁ : a₁ ≤ q₁) (h₂ : a₂ ≤ q₂) (h₃ : a₃ ≤ q₃) (h₄ : a₄ ≤ q₄)
    (hlt : 2 * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1)) < q₁ * q₂ * q₃ * q₄) :
    2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1) * (a₄ - 1)) < a₁ * a₂ * a₃ * a₄ := by
  have m1 := mul_pred_le_of_le ha₁ h₁
  have m2 := mul_pred_le_of_le ha₂ h₂
  have m3 := mul_pred_le_of_le ha₃ h₃
  have m4 := mul_pred_le_of_le ha₄ h₄
  have hmul :
      2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1)) * (q₃ * (a₃ - 1)) * (q₄ * (a₄ - 1))) ≤
        2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1)) * (a₃ * (q₃ - 1)) * (a₄ * (q₄ - 1))) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul m1 m2) m3) m4)
  have ha_pos : 0 < a₁ * a₂ * a₃ * a₄ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
  have hfinal :
      (2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1) * (a₄ - 1))) * (q₁ * q₂ * q₃ * q₄) <
        (a₁ * a₂ * a₃ * a₄) * (q₁ * q₂ * q₃ * q₄) := by
    calc
      (2 * ((a₁ - 1) * (a₂ - 1) * (a₃ - 1) * (a₄ - 1))) * (q₁ * q₂ * q₃ * q₄)
        = 2 * ((q₁ * (a₁ - 1)) * (q₂ * (a₂ - 1)) * (q₃ * (a₃ - 1)) * (q₄ * (a₄ - 1))) := by ring
      _ ≤ 2 * ((a₁ * (q₁ - 1)) * (a₂ * (q₂ - 1)) * (a₃ * (q₃ - 1)) * (a₄ * (q₄ - 1))) := hmul
      _ = (a₁ * a₂ * a₃ * a₄) * (2 * ((q₁ - 1) * (q₂ - 1) * (q₃ - 1) * (q₄ - 1))) := by ring
      _ < (a₁ * a₂ * a₃ * a₄) * (q₁ * q₂ * q₃ * q₄) := Nat.mul_lt_mul_of_pos_left hlt ha_pos
  exact Nat.lt_of_mul_lt_mul_right hfinal

private theorem prod_pair_of_lt {a b : ℕ} (hab : a < b) (f : ℕ → ℕ) :
    ∏ x ∈ ({a, b} : Finset ℕ), f x = f a * f b := by
  rw [prod_pair (by omega)]

private theorem prod_three_of_lt {a b c : ℕ} (hab : a < b) (hbc : b < c) (f : ℕ → ℕ) :
    ∏ x ∈ ({a, b, c} : Finset ℕ), f x = f a * f b * f c := by
  have ha : a ∉ ({b, c} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  rw [prod_insert ha, prod_pair (by omega), mul_assoc]

private theorem prod_four_of_lt {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (f : ℕ → ℕ) :
    ∏ x ∈ ({a, b, c, d} : Finset ℕ), f x = f a * f b * f c * f d := by
  have ha : a ∉ ({b, c, d} : Finset ℕ) := by
    simp only [mem_insert, mem_singleton]
    omega
  rw [prod_insert ha, prod_three_of_lt hbc hcd f]
  ring

private theorem eq_pair_lt_of_card_two {s : Finset ℕ} (hc : s.card = 2) :
    ∃ a b : ℕ, a < b ∧ s = {a, b} := by
  have hlen : (s.sort (· ≤ ·)).length = 2 := by rw [Finset.length_sort, hc]
  have hp := Finset.pairwise_sort s (· ≤ ·)
  have hnd := Finset.sort_nodup s (· ≤ ·)
  have htf := Finset.sort_toFinset s (· ≤ ·)
  match hL : s.sort (· ≤ ·) with
  | [a, b] =>
    rw [hL] at hp hnd htf
    have hab_le : a ≤ b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hab_ne : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
    refine ⟨a, b, by omega, ?_⟩
    rw [← htf]
    simp
  | [] | [_] | _ :: _ :: _ :: _ =>
    rw [hL] at hlen
    simp at hlen

private theorem eq_triple_lt_of_card_three {s : Finset ℕ} (hc : s.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ s = {a, b, c} := by
  have hlen : (s.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hc]
  have hp := Finset.pairwise_sort s (· ≤ ·)
  have hnd := Finset.sort_nodup s (· ≤ ·)
  have htf := Finset.sort_toFinset s (· ≤ ·)
  match hL : s.sort (· ≤ ·) with
  | [a, b, c] =>
    rw [hL] at hp hnd htf
    have hp1 := List.pairwise_cons.mp hp
    have hp2 := List.pairwise_cons.mp hp1.2
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab_le : a ≤ b := hp1.1 b (by simp)
    have hbc_le : b ≤ c := hp2.1 c (by simp)
    have hab_ne : a ≠ b := fun h ↦ hnd1.1 (by simp [h])
    have hbc_ne : b ≠ c := fun h ↦ hnd2.1 (by simp [h])
    refine ⟨a, b, c, by omega, by omega, ?_⟩
    rw [← htf]
    simp
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hlen
    simp at hlen

private theorem eq_quad_lt_of_card_four {s : Finset ℕ} (hc : s.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ s = {a, b, c, d} := by
  have hlen : (s.sort (· ≤ ·)).length = 4 := by rw [Finset.length_sort, hc]
  have hp := Finset.pairwise_sort s (· ≤ ·)
  have hnd := Finset.sort_nodup s (· ≤ ·)
  have htf := Finset.sort_toFinset s (· ≤ ·)
  match hL : s.sort (· ≤ ·) with
  | [a, b, c, d] =>
    rw [hL] at hp hnd htf
    have hp1 := List.pairwise_cons.mp hp
    have hp2 := List.pairwise_cons.mp hp1.2
    have hp3 := List.pairwise_cons.mp hp2.2
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hnd3 := List.nodup_cons.mp hnd2.2
    have hab_le : a ≤ b := hp1.1 b (by simp)
    have hbc_le : b ≤ c := hp2.1 c (by simp)
    have hcd_le : c ≤ d := hp3.1 d (by simp)
    have hab_ne : a ≠ b := fun h ↦ hnd1.1 (by simp [h])
    have hbc_ne : b ≠ c := fun h ↦ hnd2.1 (by simp [h])
    have hcd_ne : c ≠ d := fun h ↦ hnd3.1 (by simp [h])
    refine ⟨a, b, c, d, by omega, by omega, by omega, ?_⟩
    rw [← htf]
    simp
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
    rw [hL] at hlen
    simp at hlen

private theorem not_three_five_seven_mem {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (h3 : 3 ∈ n.primeFactors) (h5 : 5 ∈ n.primeFactors) (h7 : 7 ∈ n.primeFactors) : False := by
  have h3d : 3 ∣ n := Nat.dvd_of_mem_primeFactors h3
  have h5d : 5 ∣ n := Nat.dvd_of_mem_primeFactors h5
  have h7d : 7 ∣ n := Nat.dvd_of_mem_primeFactors h7
  have h15d : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3d h5d
  have h105d : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15d h7d
  exact sylvester_not_dvd_105 n hodd hperf h105d

private theorem not_two_mul_odd_prime_dvd_two_pow {d k : ℕ}
    (hd : d.Prime) (hd_odd : Odd d) (h : 2 * d ∣ 2 ^ (k + 1)) : False := by
  rw [pow_succ'] at h
  have hd2k : d ∣ 2 ^ k := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h
  have hd2 : d ∣ 2 := hd.dvd_of_dvd_pow hd2k
  have hle := Nat.le_of_dvd (by decide) hd2
  have h2 := hd.two_le
  have hmod := Nat.odd_iff.mp hd_odd
  omega

private theorem eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow {d p k m : ℕ}
    (hd : d.Prime) (hd_odd : Odd d) (hp : p.Prime)
    (h : 2 * d ∣ 2 ^ (k + 1) * p ^ m) : d = p := by
  rw [pow_succ', mul_assoc] at h
  have hd' : d ∣ 2 ^ k * p ^ m := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h
  have hdp : d ∣ p ^ m := (hd_odd.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hd'
  exact (Nat.prime_dvd_prime_iff_eq hd hp).mp (hd.dvd_of_dvd_pow hdp)

private theorem eq_or_eq_of_two_mul_odd_prime_dvd_thirty {d : ℕ}
    (hd : d.Prime) (h : 2 * d ∣ 30) : d = 3 ∨ d = 5 := by
  have h15 : d ∣ 3 * 5 := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h
  rcases hd.dvd_mul.mp h15 with h3 | h5
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd (by decide)).mp h3)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd (by decide)).mp h5)

private theorem seven_pow_five_mod_eleven : 7 ^ 5 % 11 = 10 := by
  calc
    7 ^ 5 % 11 = (7 ^ 2 * 7 ^ 2 * 7) % 11 := by ring_nf
    _ = ((7 ^ 2 % 11) * (7 ^ 2 % 11) % 11 * (7 % 11)) % 11 := by
        rw [Nat.mul_mod, Nat.mul_mod (7 ^ 2)]
    _ = 10 := by decide

private theorem five_pow_seven_mod_twentynine : 5 ^ 7 % 29 = 28 := by
  have h2 : 5 ^ 2 % 29 = 25 := by decide
  have h4 : 5 ^ 4 % 29 = 16 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Nat.mul_mod, h2]
  have h6 : 5 ^ 6 % 29 = 23 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, pow_add, Nat.mul_mod, h4, h2]
  rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h6]

private theorem five_pow_eleven_mod_twentythree : 5 ^ 11 % 23 = 22 := by
  have h2 : 5 ^ 2 % 23 = 2 := by decide
  have h4 : 5 ^ 4 % 23 = 4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Nat.mul_mod, h2]
  have h8 : 5 ^ 8 % 23 = 16 := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, Nat.mul_mod, h4]
  have h10 : 5 ^ 10 % 23 = 9 := by
    rw [show (10 : ℕ) = 8 + 2 by rfl, pow_add, Nat.mul_mod, h8, h2]
  rw [show (11 : ℕ) = 10 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h10]

private theorem three_pow_seven_mod_twentynine : 3 ^ 7 % 29 = 12 := by
  have h3 : 3 ^ 3 % 29 = 27 := by decide
  have h6 : 3 ^ 6 % 29 = 4 := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, Nat.mul_mod, h3]
  rw [show (7 : ℕ) = 6 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h6]

private theorem three_pow_eleven_mod_eightynine : 3 ^ 11 % 89 = 37 := by
  have h4 : 3 ^ 4 % 89 = 81 := by decide
  have h5 : 3 ^ 5 % 89 = 65 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h4]
  have h10 : 3 ^ 10 % 89 = 42 := by
    rw [show (10 : ℕ) = 5 + 5 by rfl, pow_add, Nat.mul_mod, h5]
  rw [show (11 : ℕ) = 10 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h10]

private theorem three_pow_thirtyseven_mod_onefortynine : 3 ^ 37 % 149 = 44 := by
  have h4 : 3 ^ 4 % 149 = 81 := by decide
  have h5 : 3 ^ 5 % 149 = 94 := by
    rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h4]
  have h8 : 3 ^ 8 % 149 = 5 := by
    rw [show (8 : ℕ) = 4 + 4 by rfl, pow_add, Nat.mul_mod, h4]
  have h16 : 3 ^ 16 % 149 = 25 := by
    rw [show (16 : ℕ) = 8 + 8 by rfl, pow_add, Nat.mul_mod, h8]
  have h32 : 3 ^ 32 % 149 = 29 := by
    rw [show (32 : ℕ) = 16 + 16 by rfl, pow_add, Nat.mul_mod, h16]
  rw [show (37 : ℕ) = 32 + 5 by rfl, pow_add, Nat.mul_mod, h32, h5]

private theorem next_odd_prime_ge {a b : ℕ} (hb_prime : b.Prime) (hb_odd : Odd b) (hab : a < b) :
    (a ≥ 5 → 7 ≤ b) ∧ (a ≥ 7 → 11 ≤ b) ∧ (a ≥ 11 → 13 ≤ b) ∧
    (a ≥ 13 → 17 ≤ b) ∧ (a ≥ 17 → 19 ≤ b) ∧ (a ≥ 31 → 37 ≤ b) := by
  have hb_mod := Nat.odd_iff.mp hb_odd
  refine ⟨fun h ↦ by omega, fun h ↦ ?_, fun h ↦ by omega, fun h ↦ ?_, fun h ↦ by omega, fun h ↦ ?_⟩
  · by_contra hlt
    have h9 : b = 9 := by omega
    rw [h9] at hb_prime
    exact absurd hb_prime (by decide)
  · by_contra hlt
    have h15 : b = 15 := by omega
    rw [h15] at hb_prime
    exact absurd hb_prime (by decide)
  · by_contra hlt
    have hcases : b = 33 ∨ b = 35 := by omega
    rcases hcases with rfl | rfl <;> exact absurd hb_prime (by decide)

/-- Aucun nombre parfait impair n'a `ω(n) ≤ 2`. -/
private theorem not_omega_le_two {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) :
    ¬ (omega n ≤ 2) := by
  intro hle
  have hne := primeFactors_nonempty_of_perfect hperf
  have hcard_pos : 0 < n.primeFactors.card := hne.card_pos
  have h5 := abundancy_upper_bound_primeFactors hperf
  have hcases : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by
    unfold omega at hle
    omega
  rcases hcases with h1 | h2
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    rw [ha, prod_singleton, prod_singleton] at h5
    have ha3 : 3 ≤ a := (odd_prime_mem_primeFactors_ge_three hodd (by rw [ha]; simp)).2.2
    omega
  · obtain ⟨a, b, hab, hpf⟩ := eq_pair_lt_of_card_two h2
    rw [hpf, prod_pair_of_lt hab, prod_pair_of_lt hab] at h5
    have ha3 : 3 ≤ a := (odd_prime_mem_primeFactors_ge_three hodd (by rw [hpf]; simp)).2.2
    have hb_odd : Odd b := (odd_prime_mem_primeFactors_ge_three hodd (by rw [hpf]; simp)).2.1
    have hb5 : 5 ≤ b := by have := Nat.odd_iff.mp hb_odd; omega
    have hbad := abundancy_bound_two (by decide : 2 ≤ 3) (by decide : 2 ≤ 5) ha3 hb5 h5
    omega

/-- **L15** : Si `3 ∤ n`, aucun nombre parfait impair ne vérifie `ω(n) ≤ 4`. -/
private theorem not_omega_le_four_of_not_three_dvd {n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n) : ¬ (omega n ≤ 4) := by
  intro hle
  have hgt2 : ¬ (omega n ≤ 2) := not_omega_le_two hodd hperf
  have h5 := abundancy_upper_bound_primeFactors hperf
  have hge5 : ∀ q ∈ n.primeFactors, 5 ≤ q := by
    intro q hq
    obtain ⟨_, hq_odd, hq3⟩ := odd_prime_mem_primeFactors_ge_three hodd hq
    have hq_ne3 : q ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have := Nat.odd_iff.mp hq_odd
    omega
  have hcases : n.primeFactors.card = 3 ∨ n.primeFactors.card = 4 := by
    unfold omega at hle hgt2
    omega
  rcases hcases with h3c | h4c
  · obtain ⟨a, b, c, hab, hbc, hpf⟩ := eq_triple_lt_of_card_three h3c
    rw [hpf, prod_three_of_lt hab hbc, prod_three_of_lt hab hbc] at h5
    have ha5 : 5 ≤ a := hge5 a (by rw [hpf]; simp)
    obtain ⟨hb_p, hb_o, _⟩ := odd_prime_mem_primeFactors_ge_three hodd (q := b) (by rw [hpf]; simp)
    obtain ⟨hc_p, hc_o, _⟩ := odd_prime_mem_primeFactors_ge_three hodd (q := c) (by rw [hpf]; simp)
    have hb7 : 7 ≤ b := (next_odd_prime_ge hb_p hb_o hab).1 ha5
    have hc11 : 11 ≤ c := (next_odd_prime_ge hc_p hc_o hbc).2.1 hb7
    have hbad := abundancy_bound_three (by decide : 2 ≤ 5) (by decide : 2 ≤ 7)
      (by decide : 2 ≤ 11) ha5 hb7 hc11 h5
    omega
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hpf⟩ := eq_quad_lt_of_card_four h4c
    rw [hpf, prod_four_of_lt hab hbc hcd, prod_four_of_lt hab hbc hcd] at h5
    have ha5 : 5 ≤ a := hge5 a (by rw [hpf]; simp)
    obtain ⟨hb_p, hb_o, _⟩ := odd_prime_mem_primeFactors_ge_three hodd (q := b) (by rw [hpf]; simp)
    obtain ⟨hc_p, hc_o, _⟩ := odd_prime_mem_primeFactors_ge_three hodd (q := c) (by rw [hpf]; simp)
    obtain ⟨hd_p, hd_o, _⟩ := odd_prime_mem_primeFactors_ge_three hodd (q := d) (by rw [hpf]; simp)
    have hb7 : 7 ≤ b := (next_odd_prime_ge hb_p hb_o hab).1 ha5
    have hc11 : 11 ≤ c := (next_odd_prime_ge hc_p hc_o hbc).2.1 hb7
    have hd13 : 13 ≤ d := (next_odd_prime_ge hd_p hd_o hcd).2.2.1 hc11
    have hbad := abundancy_bound_four (by decide : 2 ≤ 5) (by decide : 2 ≤ 7)
      (by decide : 2 ≤ 11) (by decide : 2 ≤ 13) ha5 hb7 hc11 hd13 h5
    omega

/-- **L16** : Si `3 ∣ n`, aucun nombre parfait impair ne vérifie `ω(n) = 3`. -/
private theorem not_omega_eq_three_of_three_dvd {n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : 3 ∣ n) : omega n ≠ 3 := by
  intro h3c
  obtain ⟨q₁, q₂, q₃, h12, h23, hpf⟩ := eq_triple_lt_of_card_three h3c
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_three_of_lt h12 h23, prod_three_of_lt h12 h23] at h5
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hperf.2.ne'⟩
  obtain ⟨hq₁_p, hq₁_o, hq₁_3⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₁) (by rw [hpf]; simp)
  obtain ⟨hq₂_p, hq₂_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₂) (by rw [hpf]; simp)
  obtain ⟨hq₃_p, hq₃_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₃) (by rw [hpf]; simp)
  have hq₁ : q₁ = 3 := by
    rw [hpf] at h3_mem
    simp only [mem_insert, mem_singleton] at h3_mem
    omega
  subst hq₁
  have hq₂ : q₂ = 5 := by
    by_contra hne
    have hq₂_mod := Nat.odd_iff.mp hq₂_o
    have hq₂_ge7 : 7 ≤ q₂ := by omega
    have hq₃_ge11 : 11 ≤ q₃ := (next_odd_prime_ge hq₃_p hq₃_o h23).2.1 hq₂_ge7
    have hbad := abundancy_bound_three (by decide : 2 ≤ 3) (by decide : 2 ≤ 7)
      (by decide : 2 ≤ 11) le_rfl hq₂_ge7 hq₃_ge11 h5
    omega
  subst hq₂
  have hq₃_ne7 : q₃ ≠ 7 := by
    intro h
    subst h
    exact not_three_five_seven_mem hodd hperf (by rw [hpf]; simp) (by rw [hpf]; simp)
      (by rw [hpf]; simp)
  have hq₃_le16 : q₃ ≤ 16 := by
    by_contra hgt
    have h17 : 17 ≤ q₃ := by omega
    have hbad := abundancy_bound_three (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 17) le_rfl le_rfl h17 h5
    omega
  have hq₃_cases : q₃ = 11 ∨ q₃ = 13 := by
    have hq₃_ge11 : 11 ≤ q₃ := by
      have h7 := (next_odd_prime_ge hq₃_p hq₃_o h23).1 le_rfl
      have hmod := Nat.odd_iff.mp hq₃_o
      by_contra hlt
      have h9 : q₃ = 9 := by omega
      rw [h9] at hq₃_p
      exact absurd hq₃_p (by decide)
    have hmod := Nat.odd_iff.mp hq₃_o
    by_contra hneither
    have h15 : q₃ = 15 := by omega
    rw [h15] at hq₃_p
    exact absurd hq₃_p (by decide)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hq₃_eq_p : q₃ = p := by
    by_contra hne
    obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, _⟩ :=
      non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq (by rw [hpf]; simp) hne
    rw [hpf] at hr_mem
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 1) hd hd_odd h2d
    · exact hr_ne rfl
  subst hq₃_eq_p
  rcases hq₃_cases with rfl | rfl
  · omega
  · have h7_mem : 7 ∈ n.primeFactors :=
      (prime_mem_primeFactors_of_dvd_euler_succ hperf hp hcop hp4 hα4 hn_eq
        (by decide) (by decide) (by decide : 7 ∣ 13 + 1)).1
    rw [hpf] at h7_mem
    simp only [mem_insert, mem_singleton] at h7_mem
    omega

/-- **L17** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 7, q₃, q₄}` avec
`11 ≤ q₃ < q₄`. -/
private theorem not_four_primes_three_seven {n q₃ q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (h11 : 11 ≤ q₃) (hqlt : q₃ < q₄)
    (hpf : n.primeFactors = {3, 7, q₃, q₄}) : False := by
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by omega) hqlt,
    prod_four_of_lt (by decide) (by omega) hqlt] at h5
  obtain ⟨hq₃_p, hq₃_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₃) (by rw [hpf]; simp)
  obtain ⟨hq₄_p, hq₄_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  obtain ⟨⟨hp_mem, _, _⟩, _, hmod3⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  have h7_ne_p : 7 ≠ p := (hmod3 7 (by rw [hpf]; simp) rfl).1
  have hq₃_le16 : q₃ ≤ 16 := by
    by_contra hgt
    have h17 : 17 ≤ q₃ := by omega
    have h19 : 19 ≤ q₄ := (next_odd_prime_ge hq₄_p hq₄_o hqlt).2.2.2.2.1 h17
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 7)
      (by decide : 2 ≤ 17) (by decide : 2 ≤ 19) le_rfl le_rfl h17 h19 h5
    omega
  have hq₃_cases : q₃ = 11 ∨ q₃ = 13 := by
    have hmod := Nat.odd_iff.mp hq₃_o
    by_contra hneither
    have h15 : q₃ = 15 := by omega
    rw [h15] at hq₃_p
    exact absurd hq₃_p (by decide)
  rcases hq₃_cases with rfl | rfl
  · have hq₄_le28 : q₄ ≤ 28 := by
      by_contra hgt
      have h29 : 29 ≤ q₄ := by omega
      have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 7)
        (by decide : 2 ≤ 11) (by decide : 2 ≤ 29) le_rfl le_rfl le_rfl h29 h5
      omega
    have hq₄_cases : q₄ = 13 ∨ q₄ = 17 ∨ q₄ = 19 ∨ q₄ = 23 := by
      interval_cases q₄
      all_goals first
        | exact absurd hq₄_p (by decide)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
    rcases hq₄_cases with rfl | rfl | rfl | rfl
    · obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
        non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
          (by rw [hpf]; simp) h7_ne_p
      rw [hpf] at hr_mem
      simp only [mem_insert, mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
      · exact hr_ne rfl
      · have hd5 : d = 5 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 0) (m := 1) hd hd_odd (by decide) h2d
        rw [hd5, seven_pow_five_mod_eleven] at hpow
        omega
      · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 1) (m := 1) hd hd_odd (by decide) h2d
        rw [hd3] at hpow
        exact absurd hpow (by decide)
    · obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
        non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
          (by rw [hpf]; simp) h7_ne_p
      rw [hpf] at hr_mem
      simp only [mem_insert, mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
      · exact hr_ne rfl
      · have hd5 : d = 5 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 0) (m := 1) hd hd_odd (by decide) h2d
        rw [hd5, seven_pow_five_mod_eleven] at hpow
        omega
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 3) hd hd_odd h2d
    · rw [hpf] at hp_mem
      simp only [mem_insert, mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl <;> omega
    · rw [hpf] at hp_mem
      simp only [mem_insert, mem_singleton] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl <;> omega
  · have hq₄_le22 : q₄ ≤ 22 := by
      by_contra hgt
      have h23 : 23 ≤ q₄ := by omega
      have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 7)
        (by decide : 2 ≤ 13) (by decide : 2 ≤ 23) le_rfl le_rfl le_rfl h23 h5
      omega
    have hq₄_cases : q₄ = 17 ∨ q₄ = 19 := by
      interval_cases q₄
      all_goals first
        | exact absurd hq₄_p (by decide)
        | exact Or.inl rfl
        | exact Or.inr rfl
    rcases hq₄_cases with rfl | rfl
    · obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
        non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
          (by rw [hpf]; simp) h7_ne_p
      rw [hpf] at hr_mem
      simp only [mem_insert, mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
      · exact hr_ne rfl
      · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 1) (m := 1) hd hd_odd (by decide) h2d
        rw [hd3] at hpow
        exact absurd hpow (by decide)
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 3) hd hd_odd h2d
    · have h19_ne_p : 19 ≠ p := (hmod3 19 (by rw [hpf]; simp) rfl).1
      obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
        non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
          (by rw [hpf]; simp) h19_ne_p
      rw [hpf] at hr_mem
      simp only [mem_insert, mem_singleton] at hr_mem
      rcases hr_mem with rfl | rfl | rfl | rfl
      · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
      · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 0) (m := 1) hd hd_odd (by decide) h2d
        rw [hd3, Nat.pow_mod] at hpow
        exact absurd hpow (by decide)
      · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 1) (m := 1) hd hd_odd (by decide) h2d
        rw [hd3, Nat.pow_mod] at hpow
        exact absurd hpow (by decide)
      · exact hr_ne rfl

private theorem eq_or_eq_of_two_mul_odd_prime_dvd_two_pow_mul_two_primes
    {d p₁ p₂ k : ℕ} (hd : d.Prime) (hd_odd : Odd d) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h : 2 * d ∣ 2 ^ (k + 1) * (p₁ * p₂)) : d = p₁ ∨ d = p₂ := by
  rw [pow_succ', mul_assoc] at h
  have hd' : d ∣ 2 ^ k * (p₁ * p₂) := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h
  have hdp : d ∣ p₁ * p₂ := (hd_odd.coprime_two_right.pow_right k).dvd_of_dvd_mul_left hd'
  rcases hd.dvd_mul.mp hdp with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hd hp₁).mp h1)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hd hp₂).mp h2)

private theorem eleven_pow_three_mod_thirtyone : 11 ^ 3 % 31 = 29 := by
  have h2 : 11 ^ 2 % 31 = 28 := by decide
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h2]

private theorem eleven_pow_five_mod_thirtyone : 11 ^ 5 % 31 = 6 := by
  have h2 : 11 ^ 2 % 31 = 28 := by decide
  rw [show (5 : ℕ) = 3 + 2 by rfl, pow_add, Nat.mul_mod, eleven_pow_three_mod_thirtyone, h2]

private theorem eleven_pow_five_mod_fortyone : 11 ^ 5 % 41 = 3 := by
  have h2 : 11 ^ 2 % 41 = 39 := by decide
  have h4 : 11 ^ 4 % 41 = 4 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Nat.mul_mod, h2]
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h4]

private theorem eleven_pow_three_mod_sixtyone : 11 ^ 3 % 61 = 50 := by
  have h2 : 11 ^ 2 % 61 = 60 := by decide
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h2]

private theorem eleven_pow_five_mod_sixtyone : 11 ^ 5 % 61 = 11 := by
  have h2 : 11 ^ 2 % 61 = 60 := by decide
  have h4 : 11 ^ 4 % 61 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Nat.mul_mod, h2]
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h4]

private theorem eleven_pow_five_mod_seventyone : 11 ^ 5 % 71 = 23 := by
  have h2 : 11 ^ 2 % 71 = 50 := by decide
  have h4 : 11 ^ 4 % 71 = 15 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, Nat.mul_mod, h2]
  rw [show (5 : ℕ) = 4 + 1 by rfl, pow_add, pow_one, Nat.mul_mod, h4]

private theorem eleven_pow_seven_mod_seventyone : 11 ^ 7 % 71 = 14 := by
  have h2 : 11 ^ 2 % 71 = 50 := by decide
  rw [show (7 : ℕ) = 5 + 2 by rfl, pow_add, Nat.mul_mod, eleven_pow_five_mod_seventyone, h2]

private theorem not_three_killer_target_29_89_149 {d r : ℕ}
    (hd : d.Prime) (hd_odd : Odd d) (hr : r = 29 ∨ r = 89 ∨ r = 149)
    (h2d : 2 * d ∣ r - 1) (hpow : 3 ^ d % r = 1) : False := by
  rcases hr with rfl | rfl | rfl
  · have hd7 : d = 7 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 1) (m := 1) hd hd_odd (by decide) h2d
    rw [hd7, three_pow_seven_mod_twentynine] at hpow
    omega
  · have hd11 : d = 11 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 2) (m := 1) hd hd_odd (by decide) h2d
    rw [hd11, three_pow_eleven_mod_eightynine] at hpow
    omega
  · have hd37 : d = 37 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 1) (m := 1) hd hd_odd (by decide) h2d
    rw [hd37, three_pow_thirtyseven_mod_onefortynine] at hpow
    omega

/-- **L18a** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 11, q₄}` avec
`11 < q₄`. -/
private theorem not_four_primes_three_five_eleven {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h11lt : 11 < q₄)
    (hpf : n.primeFactors = {3, 5, 11, q₄}) : False := by
  obtain ⟨hq₄_p, _, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  obtain ⟨_, hnon_euler, hmod3⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  have h3_mem : 3 ∈ n.primeFactors := by rw [hpf]; simp
  have h5_mem : 5 ∈ n.primeFactors := by rw [hpf]; simp
  have h11_mem : 11 ∈ n.primeFactors := by rw [hpf]; simp
  have hgd := grand_dichotomy_three_five_four_primes hodd hperf hp hcop hp4 hα4 hn_eq
    le_rfl h11lt hpf
  have hq₄_ne13 : q₄ ≠ 13 := by
    intro h13
    subst h13
    rcases hgd with ⟨_, h1⟩ | ⟨hp_in, hp20⟩
    · omega
    · simp only [mem_insert, mem_singleton] at hp_in
      omega
  have h3_ge4 : 4 ≤ n.factorization 3 := by
    obtain ⟨_, h3_ev, h3_ge2⟩ := hmod3 3 h3_mem rfl
    by_contra hlt
    have hv3 : n.factorization 3 = 2 := by
      rcases h3_ev with ⟨k, hk⟩
      omega
    have hσ9 : σ 1 (3 ^ 2) = 13 := by
      rw [sigma_one_prime_pow (by decide) 2]
      decide
    have h13_dvd : 13 ∣ σ 1 (3 ^ n.factorization 3) := by
      rw [hv3, hσ9]
    have h13_mem : 13 ∈ n.primeFactors :=
      (prime_mem_primeFactors_of_dvd_sigma_pow hperf h3_mem (by decide) (by decide) h13_dvd).1
    rw [hpf] at h13_mem
    simp only [mem_insert, mem_singleton] at h13_mem
    omega
  have h5_ge1 : 1 ≤ n.factorization 5 :=
    ((by decide : Nat.Prime 5).dvd_iff_one_le_factorization hperf.2.ne').mp
      (Nat.dvd_of_mem_primeFactors h5_mem)
  have h11_ne_p : 11 ≠ p := (hmod3 11 h11_mem rfl).1
  have h11_ge2 : 2 ≤ n.factorization 11 := (hmod3 11 h11_mem rfl).2.2
  by_cases h5_ge2 : 2 ≤ n.factorization 5
  · let T : Finset ℕ := {3, 5, 11}
    let L : ℕ → ℕ := fun q ↦ if q = 3 then 4 else 2
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      rw [hpf]
      simp only [T, mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> omega
    have hL : ∀ q ∈ T, L q ≤ n.factorization q := by
      intro q hq
      simp only [T, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact h3_ge4
      · exact h5_ge2
      · exact h11_ge2
    have hlb := abundancy_lower_bound_subset hperf hT L hL
    dsimp only [T] at hlb
    rw [prod_three_of_lt (by decide) (by decide), prod_three_of_lt (by decide) (by decide)] at hlb
    dsimp only [L] at hlb
    have hσ3 : σ 1 (3 ^ 4) = 121 := by rw [sigma_one_prime_pow (by decide) 4]; decide
    have hσ5 : σ 1 (5 ^ 2) = 31 := by rw [sigma_one_prime_pow (by decide) 2]; decide
    have hσ11 : σ 1 (11 ^ 2) = 133 := by rw [sigma_one_prime_pow (by decide) 2]; decide
    rw [show (if (3 : ℕ) = 3 then 4 else 2) = 4 by decide,
      show (if (5 : ℕ) = 3 then 4 else 2) = 2 by decide,
      show (if (11 : ℕ) = 3 then 4 else 2) = 2 by decide, hσ3, hσ5, hσ11] at hlb
    omega
  · have hv5 : n.factorization 5 = 1 := by omega
    have hp5 : p = 5 := by
      by_contra hne
      have hge2 := (hnon_euler 5 h5_mem (Ne.symm hne)).2
      omega
    have hq₄_mod10 : q₄ % 10 = 1 := by
      rcases hgd with ⟨_, h1⟩ | ⟨_, hp20⟩
      · exact h1
      · omega
    have herase : n.primeFactors.erase 5 = {3, 11, q₄} := by
      ext x
      simp only [hpf, mem_erase, mem_insert, mem_singleton]
      omega
    have hub := abundancy_upper_bound_exact_one hperf h5_mem ⟨3, by rw [herase]; simp⟩
    rw [hv5, herase, prod_three_of_lt (by decide) h11lt, prod_three_of_lt (by decide) h11lt] at hub
    have hσ5 : σ 1 (5 ^ 1) = 6 := by rw [sigma_one_prime_pow (by decide) 1]; decide
    rw [hσ5] at hub
    have hq₄_le99 : q₄ ≤ 99 := by omega
    have hq₄_eq : q₄ = 10 * (q₄ / 10) + 1 := by omega
    set k := q₄ / 10
    have hk_lo : 2 ≤ k := by omega
    have hk_hi : k ≤ 9 := by omega
    have hq₄_cases : q₄ = 31 ∨ q₄ = 41 ∨ q₄ = 61 ∨ q₄ = 71 := by
      interval_cases k <;> rw [hq₄_eq] at hq₄_p ⊢
      all_goals first
        | exact absurd hq₄_p (by decide)
        | exact Or.inl rfl
        | exact Or.inr (Or.inl rfl)
        | exact Or.inr (Or.inr (Or.inl rfl))
        | exact Or.inr (Or.inr (Or.inr rfl))
    obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
      non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq h11_mem h11_ne_p
    rw [hpf] at hr_mem
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 1) hd hd_odd h2d
    · exact hr_ne rfl
    · rcases hq₄_cases with rfl | rfl | rfl | rfl
      · rcases eq_or_eq_of_two_mul_odd_prime_dvd_two_pow_mul_two_primes
            (p₁ := 3) (p₂ := 5) (k := 0) hd hd_odd (by decide) (by decide) h2d with rfl | rfl
        · rw [eleven_pow_three_mod_thirtyone] at hpow
          omega
        · rw [eleven_pow_five_mod_thirtyone] at hpow
          omega
      · have hd5 : d = 5 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
          (k := 2) (m := 1) hd hd_odd (by decide) h2d
        rw [hd5, eleven_pow_five_mod_fortyone] at hpow
        omega
      · rcases eq_or_eq_of_two_mul_odd_prime_dvd_two_pow_mul_two_primes
            (p₁ := 3) (p₂ := 5) (k := 1) hd hd_odd (by decide) (by decide) h2d with rfl | rfl
        · rw [eleven_pow_three_mod_sixtyone] at hpow
          omega
        · rw [eleven_pow_five_mod_sixtyone] at hpow
          omega
      · rcases eq_or_eq_of_two_mul_odd_prime_dvd_two_pow_mul_two_primes
            (p₁ := 5) (p₂ := 7) (k := 0) hd hd_odd (by decide) (by decide) h2d with rfl | rfl
        · rw [eleven_pow_five_mod_seventyone] at hpow
          omega
        · rw [eleven_pow_seven_mod_seventyone] at hpow
          omega

/-- **L18b** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 13, q₄}` avec
`13 < q₄`. -/
private theorem not_four_primes_three_five_thirteen {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h13lt : 13 < q₄)
    (hpf : n.primeFactors = {3, 5, 13, q₄}) : False := by
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  obtain ⟨_, hnon_euler, hmod3⟩ :=
    euler_prime_mem_and_non_euler_even hperf hp hcop hp4 hα4 hn_eq
  have h3_mem : 3 ∈ n.primeFactors := by rw [hpf]; simp
  have h5_mem : 5 ∈ n.primeFactors := by rw [hpf]; simp
  have h13_mem : 13 ∈ n.primeFactors := by rw [hpf]; simp
  have hgd := grand_dichotomy_three_five_four_primes hodd hperf hp hcop hp4 hα4 hn_eq
    (by decide) h13lt hpf
  have hp_eq : p = q₄ ∧ q₄ % 20 = 9 := by
    rcases hgd with ⟨h13_1, _⟩ | ⟨hp_in, hp20⟩
    · omega
    · simp only [mem_insert, mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · omega
      · exact ⟨rfl, hp20⟩
  obtain ⟨hp_q₄, hq₄_mod20⟩ := hp_eq
  have h5_ne_p : 5 ≠ p := by omega
  have h13_ne_p : 13 ≠ p := by omega
  have h3_ev : Even (n.factorization 3) := (hmod3 3 h3_mem rfl).2.1
  have h3_ge2 : 2 ≤ n.factorization 3 := (hmod3 3 h3_mem rfl).2.2
  have h5_ge2 : 2 ≤ n.factorization 5 := (hnon_euler 5 h5_mem h5_ne_p).2
  have h13_ge2 : 2 ≤ n.factorization 13 := (hnon_euler 13 h13_mem h13_ne_p).2
  by_cases h3_ge4 : 4 ≤ n.factorization 3
  · let T : Finset ℕ := {3, 5, 13}
    let L : ℕ → ℕ := fun q ↦ if q = 3 then 4 else 2
    have hT : T ⊆ n.primeFactors := by
      intro q hq
      rw [hpf]
      simp only [T, mem_insert, mem_singleton] at hq ⊢
      rcases hq with rfl | rfl | rfl <;> omega
    have hL : ∀ q ∈ T, L q ≤ n.factorization q := by
      intro q hq
      simp only [T, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact h3_ge4
      · exact h5_ge2
      · exact h13_ge2
    have hlb := abundancy_lower_bound_subset hperf hT L hL
    dsimp only [T] at hlb
    rw [prod_three_of_lt (by decide) (by decide), prod_three_of_lt (by decide) (by decide)] at hlb
    dsimp only [L] at hlb
    have hσ3 : σ 1 (3 ^ 4) = 121 := by rw [sigma_one_prime_pow (by decide) 4]; decide
    have hσ5 : σ 1 (5 ^ 2) = 31 := by rw [sigma_one_prime_pow (by decide) 2]; decide
    have hσ13 : σ 1 (13 ^ 2) = 183 := by rw [sigma_one_prime_pow (by decide) 2]; decide
    rw [show (if (3 : ℕ) = 3 then 4 else 2) = 4 by decide,
      show (if (5 : ℕ) = 3 then 4 else 2) = 2 by decide,
      show (if (13 : ℕ) = 3 then 4 else 2) = 2 by decide, hσ3, hσ5, hσ13] at hlb
    omega
  · have hv3 : n.factorization 3 = 2 := by
      rcases h3_ev with ⟨k, hk⟩
      omega
    have herase : n.primeFactors.erase 3 = {5, 13, q₄} := by
      ext x
      simp only [hpf, mem_erase, mem_insert, mem_singleton]
      omega
    have hub := abundancy_upper_bound_exact_one hperf h3_mem ⟨5, by rw [herase]; simp⟩
    rw [hv3, herase, prod_three_of_lt (by decide) h13lt, prod_three_of_lt (by decide) h13lt] at hub
    have hσ3 : σ 1 (3 ^ 2) = 13 := by rw [sigma_one_prime_pow (by decide) 2]; decide
    rw [hσ3] at hub
    have hq₄_eq29 : q₄ = 29 := by omega
    subst hq₄_eq29
    obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
      non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq h5_mem h5_ne_p
    rw [hpf] at hr_mem
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
    · exact hr_ne rfl
    · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
        (k := 1) (m := 1) hd hd_odd (by decide) h2d
      rw [hd3] at hpow
      exact absurd hpow (by decide)
    · have hd7 : d = 7 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
        (k := 1) (m := 1) hd hd_odd (by decide) h2d
      rw [hd7, five_pow_seven_mod_twentynine] at hpow
      omega

private theorem not_prime_of_mul {n a b : ℕ} (hab : n = a * b) (ha : 1 < a) (hb : 1 < b) :
    ¬ n.Prime := by
  intro hp
  rcases hp.eq_one_or_self_of_dvd a ⟨b, hab⟩ with h1 | hself
  · omega
  · have hlt : a < a * b := by
      calc
        a = a * 1 := (mul_one a).symm
        _ < a * b := Nat.mul_lt_mul_of_pos_left hb (by omega)
    omega

private theorem prime_mod20_eq_9_le_255 {q : ℕ} (hq : q.Prime) (h17 : 17 < q) (h255 : q ≤ 255)
    (hmod : q % 20 = 9) : (q = 29 ∨ q = 89 ∨ q = 149) ∨ q = 109 ∨ q = 229 := by
  have hq_eq : q = 20 * (q / 20) + 9 := by omega
  set k := q / 20
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ 12 := by omega
  interval_cases k <;> rw [hq_eq] at hq ⊢
  · exact Or.inl (Or.inl rfl)
  · exact absurd hq (not_prime_of_mul (a := 7) (b := 7) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 23) rfl (by omega) (by omega))
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 43) rfl (by omega) (by omega))
  · exact Or.inl (Or.inr (Or.inr rfl))
  · exact absurd hq (not_prime_of_mul (a := 13) (b := 13) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 63) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 11) (b := 19) rfl (by omega) (by omega))
  · exact Or.inr (Or.inr rfl)
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 83) rfl (by omega) (by omega))

private theorem prime_between_11_and_30 {q : ℕ} (hq : q.Prime) (h11 : 11 ≤ q) (h30 : q ≤ 30) :
    q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 := by
  interval_cases q
  · exact Or.inl rfl
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 6) rfl (by omega) (by omega))
  · exact Or.inr (Or.inl rfl)
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 7) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 5) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 8) rfl (by omega) (by omega))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 9) rfl (by omega) (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 10) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 7) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 11) rfl (by omega) (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 12) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 5) (b := 5) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 13) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 3) (b := 9) rfl (by omega) (by omega))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 14) rfl (by omega) (by omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact absurd hq (not_prime_of_mul (a := 2) (b := 15) rfl (by omega) (by omega))

/-- **L18c** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 17, q₄}` avec
`17 < q₄`. -/
private theorem not_four_primes_three_five_seventeen {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h17lt : 17 < q₄)
    (hpf : n.primeFactors = {3, 5, 17, q₄}) : False := by
  obtain ⟨hq₄_p, _, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hgd := grand_dichotomy_three_five_four_primes hodd hperf hp hcop hp4 hα4 hn_eq
    (by decide) h17lt hpf
  have hp_eq : p = q₄ ∧ q₄ % 20 = 9 := by
    rcases hgd with ⟨h17_1, _⟩ | ⟨hp_in, hp20⟩
    · omega
    · simp only [mem_insert, mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · omega
      · exact ⟨rfl, hp20⟩
  obtain ⟨hp_q₄, hq₄_mod20⟩ := hp_eq
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by decide) h17lt,
    prod_four_of_lt (by decide) (by decide) h17lt] at h5
  have hq₄_le255 : q₄ ≤ 255 := by
    by_contra hgt
    have h256 : 256 ≤ q₄ := by omega
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 17) (by decide : 2 ≤ 256) le_rfl le_rfl le_rfl h256 h5
    omega
  have hq₄_cases := prime_mod20_eq_9_le_255 hq₄_p h17lt hq₄_le255 hq₄_mod20
  rcases hq₄_cases with h29 | rfl | rfl
  · have h3_ne_p : 3 ≠ p := by omega
    obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
      non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
        (by rw [hpf]; simp) h3_ne_p
    rw [hpf] at hr_mem
    simp only [mem_insert, mem_singleton] at hr_mem
    rcases hr_mem with rfl | rfl | rfl | rfl
    · exact hr_ne rfl
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 1) hd hd_odd h2d
    · exact not_two_mul_odd_prime_dvd_two_pow (k := 3) hd hd_odd h2d
    · exact not_three_killer_target_29_89_149 hd hd_odd h29 h2d hpow
  · subst hp_q₄
    have h11_mem : 11 ∈ n.primeFactors :=
      (prime_mem_primeFactors_of_dvd_euler_succ hperf hp hcop hp4 hα4 hn_eq
        (by decide) (by decide) (by decide : 11 ∣ 109 + 1)).1
    rw [hpf] at h11_mem
    simp only [mem_insert, mem_singleton] at h11_mem
    omega
  · subst hp_q₄
    have h23_mem : 23 ∈ n.primeFactors :=
      (prime_mem_primeFactors_of_dvd_euler_succ hperf hp hcop hp4 hα4 hn_eq
        (by decide) (by decide) (by decide : 23 ∣ 229 + 1)).1
    rw [hpf] at h23_mem
    simp only [mem_insert, mem_singleton] at h23_mem
    omega

/-- **L18d** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 19, q₄}` avec
`19 < q₄`. -/
private theorem not_four_primes_three_five_nineteen {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h19lt : 19 < q₄)
    (hpf : n.primeFactors = {3, 5, 19, q₄}) : False := by
  obtain ⟨hq₄_p, _, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hgd := grand_dichotomy_three_five_four_primes hodd hperf hp hcop hp4 hα4 hn_eq
    (by decide) h19lt hpf
  have hq₄_mod20 : q₄ % 20 = 9 := by
    rcases hgd with ⟨h19_1, _⟩ | ⟨hp_in, hp20⟩
    · omega
    · simp only [mem_insert, mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · omega
      · exact hp20
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by decide) h19lt,
    prod_four_of_lt (by decide) (by decide) h19lt] at h5
  have hq₄_le95 : q₄ ≤ 95 := by
    by_contra hgt
    have h96 : 96 ≤ q₄ := by omega
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 19) (by decide : 2 ≤ 96) le_rfl le_rfl le_rfl h96 h5
    omega
  have hq₄_eq : q₄ = 20 * (q₄ / 20) + 9 := by omega
  set k := q₄ / 20
  have hk_lo : 1 ≤ k := by omega
  have hk_hi : k ≤ 4 := by omega
  have hq₄_cases : q₄ = 29 ∨ q₄ = 89 ∨ q₄ = 149 := by
    interval_cases k <;> rw [hq₄_eq] at hq₄_p ⊢
    all_goals first
      | exact absurd hq₄_p (by decide)
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
  have h3_ne_p : 3 ≠ p := by omega
  obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
    non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
      (by rw [hpf]; simp) h3_ne_p
  rw [hpf] at hr_mem
  simp only [mem_insert, mem_singleton] at hr_mem
  rcases hr_mem with rfl | rfl | rfl | rfl
  · exact hr_ne rfl
  · exact not_two_mul_odd_prime_dvd_two_pow (k := 1) hd hd_odd h2d
  · have hd3 : d = 3 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 0) (m := 2) hd hd_odd (by decide) h2d
    rw [hd3] at hpow
    exact absurd hpow (by decide)
  · exact not_three_killer_target_29_89_149 hd hd_odd hq₄_cases h2d hpow

/-- **L18e** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 23, q₄}` avec
`23 < q₄`. -/
private theorem not_four_primes_three_five_twentythree {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h23lt : 23 < q₄)
    (hpf : n.primeFactors = {3, 5, 23, q₄}) : False := by
  obtain ⟨hq₄_p, _, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have hgd := grand_dichotomy_three_five_four_primes hodd hperf hp hcop hp4 hα4 hn_eq
    (by decide) h23lt hpf
  have hp_eq : p = q₄ ∧ q₄ % 20 = 9 := by
    rcases hgd with ⟨h23_1, _⟩ | ⟨hp_in, hp20⟩
    · omega
    · simp only [mem_insert, mem_singleton] at hp_in
      rcases hp_in with rfl | rfl
      · omega
      · exact ⟨rfl, hp20⟩
  obtain ⟨hp_q₄, hq₄_mod20⟩ := hp_eq
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by decide) h23lt,
    prod_four_of_lt (by decide) (by decide) h23lt] at h5
  have hq₄_le50 : q₄ ≤ 50 := by
    by_contra hgt
    have h51 : 51 ≤ q₄ := by omega
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 23) (by decide : 2 ≤ 51) le_rfl le_rfl le_rfl h51 h5
    omega
  have hq₄_29 : q₄ = 29 := by
    have hcases : q₄ = 29 ∨ q₄ = 49 := by omega
    rcases hcases with rfl | rfl
    · rfl
    · exact absurd hq₄_p (by decide)
  subst hq₄_29
  have h5_ne_p : 5 ≠ p := by omega
  obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
    non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
      (by rw [hpf]; simp) h5_ne_p
  rw [hpf] at hr_mem
  simp only [mem_insert, mem_singleton] at hr_mem
  rcases hr_mem with rfl | rfl | rfl | rfl
  · exact not_two_mul_odd_prime_dvd_two_pow (k := 0) hd hd_odd h2d
  · exact hr_ne rfl
  · have hd11 : d = 11 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 0) (m := 1) hd hd_odd (by decide) h2d
    rw [hd11, five_pow_eleven_mod_twentythree] at hpow
    omega
  · have hd7 : d = 7 := eq_of_two_mul_odd_prime_dvd_two_pow_mul_prime_pow
      (k := 1) (m := 1) hd hd_odd (by decide) h2d
    rw [hd7, five_pow_seven_mod_twentynine] at hpow
    omega

/-- **L18f** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, 29, q₄}` avec
`29 < q₄`. -/
private theorem not_four_primes_three_five_twentynine {n q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h29lt : 29 < q₄)
    (hpf : n.primeFactors = {3, 5, 29, q₄}) : False := by
  obtain ⟨hq₄_p, hq₄_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by decide) h29lt,
    prod_four_of_lt (by decide) (by decide) h29lt] at h5
  have hq₄_le34 : q₄ ≤ 34 := by
    by_contra hgt
    have h35 : 35 ≤ q₄ := by omega
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 29) (by decide : 2 ≤ 35) le_rfl le_rfl le_rfl h35 h5
    omega
  have hq₄_31 : q₄ = 31 := by
    have hmod := Nat.odd_iff.mp hq₄_o
    have hcases : q₄ = 31 ∨ q₄ = 33 := by omega
    rcases hcases with rfl | rfl
    · rfl
    · exact absurd hq₄_p (by decide)
  subst hq₄_31
  obtain ⟨p, α, m, hp, hcop, hp4, hα4, hn_eq⟩ := euler_odd_perfect n hodd hperf
  have h3_ne_p : 3 ≠ p := by omega
  obtain ⟨d, r, hd, hd_odd, hr_mem, hr_ne, h2d, hpow⟩ :=
    non_euler_has_killer_successor hodd hperf hp hcop hp4 hα4 hn_eq
      (by rw [hpf]; simp) h3_ne_p
  rw [hpf] at hr_mem
  simp only [mem_insert, mem_singleton] at hr_mem
  rcases hr_mem with rfl | rfl | rfl | rfl
  · exact hr_ne rfl
  · exact not_two_mul_odd_prime_dvd_two_pow (k := 1) hd hd_odd h2d
  · exact not_three_killer_target_29_89_149 hd hd_odd (Or.inl rfl) h2d hpow
  · rcases eq_or_eq_of_two_mul_odd_prime_dvd_thirty hd h2d with rfl | rfl <;>
      exact absurd hpow (by decide)

/-- **L18** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, 5, q₃, q₄}` avec
`11 ≤ q₃ < q₄`. -/
private theorem not_four_primes_three_five {n q₃ q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (h11 : 11 ≤ q₃) (hqlt : q₃ < q₄)
    (hpf : n.primeFactors = {3, 5, q₃, q₄}) : False := by
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by decide) (by omega) hqlt,
    prod_four_of_lt (by decide) (by omega) hqlt] at h5
  obtain ⟨hq₃_p, _, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₃) (by rw [hpf]; simp)
  obtain ⟨hq₄_p, hq₄_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  have hq₃_le30 : q₃ ≤ 30 := by
    by_contra hgt
    have h31 : 31 ≤ q₃ := by omega
    have h37 : 37 ≤ q₄ := (next_odd_prime_ge hq₄_p hq₄_o hqlt).2.2.2.2.2 h31
    have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 5)
      (by decide : 2 ≤ 31) (by decide : 2 ≤ 37) le_rfl le_rfl h31 h37 h5
    omega
  rcases prime_between_11_and_30 hq₃_p h11 hq₃_le30 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_four_primes_three_five_eleven hodd hperf hqlt hpf
  · exact not_four_primes_three_five_thirteen hodd hperf hqlt hpf
  · exact not_four_primes_three_five_seventeen hodd hperf hqlt hpf
  · exact not_four_primes_three_five_nineteen hodd hperf hqlt hpf
  · exact not_four_primes_three_five_twentythree hodd hperf hqlt hpf
  · exact not_four_primes_three_five_twentynine hodd hperf hqlt hpf

/-- **L19** : Aucun nombre parfait impair ne possède `n.primeFactors = {3, q₂, q₃, q₄}` avec
`11 ≤ q₂ < q₃ < q₄`. -/
private theorem not_four_primes_three_ge_eleven {n q₂ q₃ q₄ : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n)
    (h11 : 11 ≤ q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄)
    (hpf : n.primeFactors = {3, q₂, q₃, q₄}) : False := by
  have h5 := abundancy_upper_bound_primeFactors hperf
  rw [hpf, prod_four_of_lt (by omega) h23 h34, prod_four_of_lt (by omega) h23 h34] at h5
  obtain ⟨hq₃_p, hq₃_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₃) (by rw [hpf]; simp)
  obtain ⟨hq₄_p, hq₄_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₄) (by rw [hpf]; simp)
  have h13 : 13 ≤ q₃ := (next_odd_prime_ge hq₃_p hq₃_o h23).2.2.1 h11
  have h17 : 17 ≤ q₄ := (next_odd_prime_ge hq₄_p hq₄_o h34).2.2.2.1 h13
  have hbad := abundancy_bound_four (by decide : 2 ≤ 3) (by decide : 2 ≤ 11)
    (by decide : 2 ≤ 13) (by decide : 2 ≤ 17) le_rfl h11 h13 h17 h5
  omega

/-- **L20** : Si `3 ∣ n`, aucun nombre parfait impair ne vérifie `ω(n) = 4`. -/
private theorem not_omega_eq_four_of_three_dvd {n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : 3 ∣ n) : omega n ≠ 4 := by
  intro h4c
  obtain ⟨q₁, q₂, q₃, q₄, h12, h23, h34, hpf⟩ := eq_quad_lt_of_card_four h4c
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hperf.2.ne'⟩
  obtain ⟨_, _, hq₁_3⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₁) (by rw [hpf]; simp)
  obtain ⟨hq₂_p, hq₂_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₂) (by rw [hpf]; simp)
  obtain ⟨hq₃_p, hq₃_o, _⟩ :=
    odd_prime_mem_primeFactors_ge_three hodd (q := q₃) (by rw [hpf]; simp)
  have hq₁ : q₁ = 3 := by
    rw [hpf] at h3_mem
    simp only [mem_insert, mem_singleton] at h3_mem
    omega
  subst hq₁
  have hq₂_cases : q₂ = 5 ∨ q₂ = 7 ∨ 11 ≤ q₂ := by
    have hmod := Nat.odd_iff.mp hq₂_o
    by_contra hnone
    have h9 : q₂ = 9 := by omega
    rw [h9] at hq₂_p
    exact absurd hq₂_p (by decide)
  rcases hq₂_cases with rfl | rfl | h11
  · have hq₃_ne7 : q₃ ≠ 7 := by
      intro h
      subst h
      exact not_three_five_seven_mem hodd hperf (by rw [hpf]; simp) (by rw [hpf]; simp)
        (by rw [hpf]; simp)
    have hq₃_ge11 : 11 ≤ q₃ := by
      have hmod := Nat.odd_iff.mp hq₃_o
      by_contra hlt
      have h9 : q₃ = 9 := by omega
      rw [h9] at hq₃_p
      exact absurd hq₃_p (by decide)
    exact not_four_primes_three_five hodd hperf hq₃_ge11 h34 hpf
  · have hq₃_ge11 : 11 ≤ q₃ := (next_odd_prime_ge hq₃_p hq₃_o h23).2.1 le_rfl
    exact not_four_primes_three_seven hodd hperf hq₃_ge11 h34 hpf
  · exact not_four_primes_three_ge_eleven hodd hperf h11 h23 h34 hpf

/-- **Théorème de Sylvester (1888)** : tout nombre parfait impair possède au moins `5` facteurs
premiers distincts (`ω(n) ≥ 5`). -/
theorem sylvester_omega_ge_five : SylvesterOmegaGeFiveStmt := by
  intro n hodd hperf
  by_contra hlt
  have hle4 : omega n ≤ 4 := by omega
  by_cases h3 : 3 ∣ n
  · have hgt2 : ¬ (omega n ≤ 2) := not_omega_le_two hodd hperf
    have hne3 : omega n ≠ 3 := not_omega_eq_three_of_three_dvd hodd hperf h3
    have hne4 : omega n ≠ 4 := not_omega_eq_four_of_three_dvd hodd hperf h3
    omega
  · exact not_omega_le_four_of_not_three_dvd hodd hperf h3 hle4

instance : AssumeSylvesterOmegaGeFive := ⟨sylvester_omega_ge_five⟩

end Assumptions.Proofs
