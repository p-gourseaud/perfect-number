module

public import Assumptions.Proofs.Sylvester
public import Strategy.Proofs.OmegaSixBase
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.EvenExponentsObstructions
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.MultiComponentABC
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Relèvement de la borne inférieure des nombres parfaits impairs à `10 ^ 17`

Démontre intégralement en Lean 4 (**100 % sur `ℕ`**, zéro `ℝ`, zéro `sorry`, zéro `axiom`) :

## Bloc 0 — Socle `_lt17`, `div_radical_m_spec_lt17`, lemmes `5 ≤ ω(m)` et partition en 7 branches
## Bloc 1 — `984555 ≤ P.m`, `1136867 ≤ P.index` (`α = 1`), `5 ≤ P.α` et coupures `10 ^ 17`
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Socle privé (`_lt17`) -/

private theorem m_pos_lt17 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_lt17 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem index_odd_lt17 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) : Odd P.index := by
  have hd_dvd_n : P.index ∣ n := by
    conv_rhs => rw [P.hn_eq]
    have hd_dvd_m2 : P.index ∣ P.m ^ 2 := by
      dsimp only [OddPerfectParams.index, OddPerfectParams.m]
      exact ⟨P.s * P.v ^ 2, by ring⟩
    exact dvd_mul_of_dvd_right hd_dvd_m2 _
  exact odd_of_dvd_odd_lt17 hodd hd_dvd_n

private theorem two_mul_m_sq_eq_index_mul_sigma_p_lt17 {n : ℕ} (P : OddPerfectParams n) :
    2 * P.m ^ 2 = P.index * σ 1 (P.p ^ P.α) := by
  rw [P.hsigma_p]
  dsimp only [OddPerfectParams.m, OddPerfectParams.index]
  ring

private theorem prime_pow_lt_sigma_lt17 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem euler_mul_m_sq_le_n_lt17 {n : ℕ} (P : OddPerfectParams n) :
    P.p * P.m ^ 2 ≤ n := by
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hp_le : P.p ≤ P.p ^ P.α := by
    calc
      P.p = P.p ^ 1 := (pow_one P.p).symm
      _ ≤ P.p ^ P.α := Nat.pow_le_pow_right P.hp_prime.pos hα1
  calc
    P.p * P.m ^ 2 ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul_right _ hp_le
    _ = n := P.hn_eq.symm

private theorem sigma_m_component_dvd_two_mul_lt17 {n q : ℕ} (P : OddPerfectParams n)
    (hq : q ∈ P.m.primeFactors) : σ 1 (q ^ (2 * P.m.factorization q)) ∣ 2 * n := by
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 (m_pos_lt17 P).ne'
  have hprod : σ 1 (P.m ^ 2) = ∏ r ∈ P.m.primeFactors, σ 1 (r ^ (2 * P.m.factorization r)) := by
    rw [sigma_one_eq_prod_primeFactors hm20, Nat.primeFactors_pow P.m (by decide)]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have hdvd_σm : σ 1 (q ^ (2 * P.m.factorization q)) ∣ σ 1 (P.m ^ 2) := by
    rw [hprod]
    exact Finset.dvd_prod_of_mem _ hq
  have hσm_dvd : σ 1 (P.m ^ 2) ∣ 2 * n := by
    refine ⟨σ 1 (P.p ^ P.α), ?_⟩
    have hn2 : 2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := congrArg (2 * ·) P.hn_eq
    rw [P.hsigma_p, P.hsigma_m, hn2]
    ring
  exact dvd_trans hdvd_σm hσm_dvd

private theorem sigma_p_dvd_two_mul_lt17 {n : ℕ} (P : OddPerfectParams n) :
    σ 1 (P.p ^ P.α) ∣ 2 * n := by
  refine ⟨σ 1 (P.m ^ 2), ?_⟩
  have hn2 : 2 * n = 2 * (P.p ^ P.α * P.m ^ 2) := congrArg (2 * ·) P.hn_eq
  rw [P.hsigma_p, P.hsigma_m, hn2]
  ring

private theorem odd_prime_dvd_n_of_dvd_two_mul_lt17 {n r : ℕ} (hr : r.Prime) (hr_ne2 : r ≠ 2)
    (hdvd : r ∣ 2 * n) : r ∣ n := by
  rcases hr.dvd_mul.mp hdvd with h2 | hn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2) hr_ne2
  · exact hn

private theorem odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 {n r : ℕ}
    (P : OddPerfectParams n) (hr : r.Prime) (hr_dvd : r ∣ n) (hr_nep : r ≠ P.p) :
    r ∈ P.m.primeFactors := by
  rw [P.hn_eq] at hr_dvd
  rcases hr.dvd_mul.mp hr_dvd with hrp | hrm2
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hr P.hp_prime).mp (hr.dvd_of_dvd_pow hrp)) hr_nep
  · exact Nat.mem_primeFactors.mpr ⟨hr, hr.dvd_of_dvd_pow hrm2, (m_pos_lt17 P).ne'⟩

private theorem sigma_one_pow_two_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = 1 + q + q ^ 2 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_four_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 4) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_six_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 6) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

private theorem sigma_one_pow_eight_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 8) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 + q ^ 7 + q ^ 8 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private theorem sigma_one_pow_ten_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 10) =
      1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 + q ^ 7 + q ^ 8 + q ^ 9 + q ^ 10 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private theorem sigma_one_pow_twelve_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 12) =
      1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 + q ^ 7 + q ^ 8 + q ^ 9 + q ^ 10 +
        q ^ 11 + q ^ 12 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private theorem sigma_one_pow_fourteen_lt17 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 14) =
      1 + q + q ^ 2 + q ^ 3 + q ^ 4 + q ^ 5 + q ^ 6 + q ^ 7 + q ^ 8 + q ^ 9 + q ^ 10 +
        q ^ 11 + q ^ 12 + q ^ 13 + q ^ 14 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]

private theorem pairwise_lt_sort_lt17 (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at hle hnd ⊢
  intro i j hi hj hij
  exact lt_of_le_of_ne (hle i j hi hj hij) (hnd i j hi hj hij)

private theorem prod_three_of_lt_lt17 {q₁ q₂ q₃ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem prod_four_of_lt_lt17 {q₁ q₂ q₃ q₄ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄} : Finset ℕ), f q = f q₁ * f q₂ * f q₃ * f q₄ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem prod_five_of_lt_lt17 {q₁ q₂ q₃ q₄ q₅ : ℕ}
    (h12 : q₁ < q₂) (h23 : q₂ < q₃) (h34 : q₃ < q₄) (h45 : q₄ < q₅) (f : ℕ → ℕ) :
    ∏ q ∈ ({q₁, q₂, q₃, q₄, q₅} : Finset ℕ), f q =
      f q₁ * f q₂ * f q₃ * f q₄ * f q₅ := by
  rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
      Finset.prod_insert (by simp only [mem_singleton]; omega),
      Finset.prod_singleton]
  ring

private theorem radical_factorization_eq_lt17 (m q : ℕ) :
    (radical m).factorization q = if q ∈ m.primeFactors then 1 else 0 := by
  unfold radical
  rw [Nat.factorization_prod_apply fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  have hsum : ∑ p ∈ m.primeFactors, p.factorization q =
      ∑ p ∈ m.primeFactors, if q = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_ite_eq]

private theorem div_radical_m_spec_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    let k := P.m / radical P.m
    k * radical P.m = P.m ∧
    0 < k ∧
    Odd k ∧
    k ∣ n ∧
    (∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1) ∧
    15 ≤ k ∧
    ¬ k.Prime ∧
    (∀ q : ℕ, q ∣ k → q.Prime → 3 * q ≤ k) ∧
    (3 ∈ P.m.primeFactors → k.factorization 3 = 0 → P.m.factorization 3 = 1) := by
  intro k
  have hm_pos : 0 < P.m := m_pos_lt17 P
  have hm0 : P.m ≠ 0 := hm_pos.ne'
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  have hm_eq : k * radical P.m = P.m := Nat.div_mul_cancel hrad_dvd
  have hk_pos : 0 < k := by
    by_contra hk0
    have hz : k = 0 := Nat.eq_zero_of_not_pos hk0
    rw [hz, zero_mul] at hm_eq
    omega
  have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
  have hk_dvd_n : k ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hk_dvd_m (by decide)) _
  have hk_odd : Odd k := odd_of_dvd_odd_lt17 hodd hk_dvd_n
  have hfact : ∀ q ∈ P.m.primeFactors, P.m.factorization q = k.factorization q + 1 := by
    intro q hq
    rw [← hm_eq, Nat.factorization_mul hk_pos.ne' hrad_pos.ne', FunLike.coe_add, Pi.add_apply,
      radical_factorization_eq_lt17 P.m q]
    simp only [hq, ↓reduceIte]
  have hk_ge15 : 15 ≤ k := by
    have h15rad : 15 * radical P.m ≤ k * radical P.m := by
      rw [hm_eq]
      exact (fifteen_mul_radical_m_le n hodd hperf P).1
    exact Nat.le_of_mul_le_mul_right h15rad hrad_pos
  have hk_not_prime : ¬ k.Prime := by
    intro hk_prime
    have hk_mem : k ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hk_prime, hk_dvd_m, hm0⟩
    have hk_e : P.m.factorization k = 2 := by
      rw [hfact k hk_mem, hk_prime.factorization_self]
    have hrest : ∀ q ∈ P.m.primeFactors, q ≠ k → P.m.factorization q = 1 := by
      intro q hq hqk
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hkq : k.factorization q = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hdvd
        exact hqk ((Nat.prime_dvd_prime_iff_eq hq_prime hk_prime).mp hdvd)
      rw [hfact q hq, hkq, zero_add]
    exact no_odd_perfect_brauer n hodd hperf P hk_mem hk_e hrest
  have hq_mul : ∀ q : ℕ, q ∣ k → q.Prime → 3 * q ≤ k := by
    intro q hq_dvd hq_prime
    rcases hq_dvd with ⟨t, ht⟩
    have ht0 : t ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ht
      omega
    have ht1 : t ≠ 1 := by
      intro h1
      rw [h1, mul_one] at ht
      exact hk_not_prime (ht ▸ hq_prime)
    have ht_odd : Odd t := odd_of_dvd_odd_lt17 hk_odd ⟨q, by rw [ht, mul_comm]⟩
    have ht3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
    calc
      3 * q ≤ t * q := Nat.mul_le_mul_right q ht3
      _ = k := by rw [ht, mul_comm]
  have h3_spec : 3 ∈ P.m.primeFactors → k.factorization 3 = 0 → P.m.factorization 3 = 1 := by
    intro h3_mem hk3
    rw [hfact 3 h3_mem, hk3, zero_add]
  exact ⟨hm_eq, hk_pos, hk_odd, hk_dvd_n, hfact, hk_ge15, hk_not_prime, hq_mul, h3_spec⟩

private theorem rad_ge_prod_four_of_mem_lt17 {m a b c d : ℕ}
    (ha : a ∈ m.primeFactors) (hb : b ∈ m.primeFactors)
    (hc : c ∈ m.primeFactors) (hd : d ∈ m.primeFactors)
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    a * b * c * d ≤ radical m := by
  unfold radical
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  rw [← prod_four_of_lt_lt17 hab hbc hcd (fun q ↦ q)]
  exact Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)

private theorem rad_ge_prod_five_of_mem_lt17 {m a b c d e : ℕ}
    (ha : a ∈ m.primeFactors) (hb : b ∈ m.primeFactors)
    (hc : c ∈ m.primeFactors) (hd : d ∈ m.primeFactors) (he : e ∈ m.primeFactors)
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) :
    a * b * c * d * e ≤ radical m := by
  unfold radical
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ m.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  rw [← prod_five_of_lt_lt17 hab hbc hcd hde (fun q ↦ q)]
  exact Finset.prod_le_prod_of_subset_of_one_le hsub
    (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)

private theorem m_factor_odd_prime_ge_three_lt17 {n w : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hw : w ∈ P.m.primeFactors) :
    w.Prime ∧ Odd w ∧ 3 ≤ w := by
  have hp : w.Prime := Nat.prime_of_mem_primeFactors hw
  have hdvd_n : w ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hw) (by decide)) _
  have hod : Odd w := odd_of_dvd_odd_lt17 hodd hdvd_n
  have := hp.two_le; have := Nat.odd_iff.mp hod
  exact ⟨hp, hod, by omega⟩

private theorem rad_ge_mul_five_of_four_mem_lt17 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hωm : 5 ≤ omega P.m) {S : Finset ℕ} (hS : S ⊆ P.m.primeFactors)
    (hcard : S.card = 4) (h3 : 3 ∈ S) :
    5 * (∏ q ∈ S, q) ≤ radical P.m := by
  have hne : (P.m.primeFactors \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hle := Finset.card_le_card hempty
    change omega P.m ≤ S.card at hle
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_mem : w ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hw).1
  have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
  have hw_ne3 : w ≠ 3 := fun h ↦ hw_notS (h ▸ h3)
  obtain ⟨_, hw_odd, hw3⟩ := m_factor_odd_prime_ge_three_lt17 hodd P hw_mem
  have hw5 : 5 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
  have hprod_pos : 0 < ∏ q ∈ P.m.primeFactors \ S, q :=
    Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
  have hw_le_prod : 5 ≤ ∏ q ∈ P.m.primeFactors \ S, q :=
    le_trans hw5 (Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hw))
  have hrad_eq : radical P.m = (∏ q ∈ P.m.primeFactors \ S, q) * (∏ q ∈ S, q) := by
    unfold radical
    exact (Finset.prod_sdiff hS).symm
  rw [hrad_eq]
  exact Nat.mul_le_mul_right _ hw_le_prod

private theorem rad_ge_mul_seven_of_three_five_mem_lt17 {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hωm : 5 ≤ omega P.m) {S : Finset ℕ}
    (hS : S ⊆ P.m.primeFactors) (hcard : S.card = 4) (h3 : 3 ∈ S) (h5 : 5 ∈ S) :
    7 * (∏ q ∈ S, q) ≤ radical P.m := by
  have hne : (P.m.primeFactors \ S).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    have hle := Finset.card_le_card hempty
    change omega P.m ≤ S.card at hle
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_mem : w ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hw).1
  have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
  have hw_ne3 : w ≠ 3 := fun h ↦ hw_notS (h ▸ h3)
  have hw_ne5 : w ≠ 5 := fun h ↦ hw_notS (h ▸ h5)
  obtain ⟨_, hw_odd, hw3⟩ := m_factor_odd_prime_ge_three_lt17 hodd P hw_mem
  have hw7 : 7 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
  have hprod_pos : 0 < ∏ q ∈ P.m.primeFactors \ S, q :=
    Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
  have hw_le_prod : 7 ≤ ∏ q ∈ P.m.primeFactors \ S, q :=
    le_trans hw7 (Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hw))
  have hrad_eq : radical P.m = (∏ q ∈ P.m.primeFactors \ S, q) * (∏ q ∈ S, q) := by
    unfold radical
    exact (Finset.prod_sdiff hS).symm
  rw [hrad_eq]
  exact Nat.mul_le_mul_right _ hw_le_prod

private theorem rad_ge_mul_thirtyfive_of_three_mem_lt17 {n : ℕ} (hodd : Odd n)
    (P : OddPerfectParams n) (hωm : 5 ≤ omega P.m) {S : Finset ℕ}
    (hS : S ⊆ P.m.primeFactors) (hcard : S.card = 3) (h3 : 3 ∈ S) :
    35 * (∏ q ∈ S, q) ≤ radical P.m := by
  set T : Finset ℕ := P.m.primeFactors \ S
  have hcard_sum : S.card + T.card = P.m.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hS]
  have hT_card : 2 ≤ T.card := by change 5 ≤ P.m.primeFactors.card at hωm; omega
  set Lt : List ℕ := T.sort (· ≤ ·)
  have hLt_len : 2 ≤ Lt.length := by rw [Finset.length_sort]; exact hT_card
  have hLt_lt : Lt.Pairwise (· < ·) := pairwise_lt_sort_lt17 T
  set w₁ := Lt[0]'(by omega)
  set w₂ := Lt[1]'(by omega)
  have hw12 : w₁ < w₂ := (List.pairwise_iff_getElem.mp hLt_lt) 0 1 (by omega) (by omega) (by omega)
  have hw₁_T : w₁ ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hw₂_T : w₂ ∈ T := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hw₁_ne3 : w₁ ≠ 3 := fun h ↦ (Finset.mem_sdiff.mp hw₁_T).2 (h ▸ h3)
  obtain ⟨_, hw₁_odd, hw₁_3⟩ := m_factor_odd_prime_ge_three_lt17 hodd P (Finset.mem_sdiff.mp hw₁_T).1
  obtain ⟨_, hw₂_odd, _⟩ := m_factor_odd_prime_ge_three_lt17 hodd P (Finset.mem_sdiff.mp hw₂_T).1
  have hw₁_5 : 5 ≤ w₁ := by have := Nat.odd_iff.mp hw₁_odd; omega
  have hw₂_7 : 7 ≤ w₂ := by have := Nat.odd_iff.mp hw₂_odd; omega
  have hsub_T : ({w₁, w₂} : Finset ℕ) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have h35_le_T : 35 ≤ ∏ q ∈ T, q := by
    have h1 : 35 ≤ w₁ * w₂ := Nat.mul_le_mul hw₁_5 hw₂_7
    have hpair : ∏ q ∈ ({w₁, w₂} : Finset ℕ), q = w₁ * w₂ := Finset.prod_pair (by omega)
    rw [← hpair] at h1
    exact le_trans h1 (Finset.prod_le_prod_of_subset_of_one_le hsub_T
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).one_le))
  have hrad_eq : radical P.m = (∏ q ∈ T, q) * (∏ q ∈ S, q) := by
    unfold radical
    exact (Finset.prod_sdiff hS).symm
  rw [hrad_eq]
  exact Nat.mul_le_mul_right _ h35_le_T

private theorem odd_prime_ge_five_of_gt3_lt17 {x : ℕ} (_hx : x.Prime) (hx_odd : Odd x) (h3 : 3 < x) :
    5 ≤ x := by have := Nat.odd_iff.mp hx_odd; omega

private theorem odd_prime_ge_seven_of_gt5_lt17 {x : ℕ} (_hx : x.Prime) (hx_odd : Odd x) (h5 : 5 < x) :
    7 ≤ x := by have := Nat.odd_iff.mp hx_odd; omega

private theorem odd_prime_ge_eleven_of_gt7_lt17 {x : ℕ} (hx : x.Prime) (hx_odd : Odd x) (h7 : 7 < x) :
    11 ≤ x := by
  have := Nat.odd_iff.mp hx_odd
  have hne9 : x ≠ 9 := fun h ↦ by rw [h] at hx; exact absurd hx (by decide)
  omega

private theorem odd_prime_ge_thirteen_of_gt11_lt17 {x : ℕ} (_hx : x.Prime) (hx_odd : Odd x)
    (h11 : 11 < x) : 13 ≤ x := by have := Nat.odd_iff.mp hx_odd; omega

private theorem odd_prime_ge_seventeen_of_gt13_lt17 {x : ℕ} (hx : x.Prime) (hx_odd : Odd x)
    (h13 : 13 < x) : 17 ≤ x := by
  have := Nat.odd_iff.mp hx_odd
  have hne15 : x ≠ 15 := fun h ↦ by rw [h] at hx; exact absurd hx (by decide)
  omega

private theorem odd_prime_ge_nineteen_of_gt17_lt17 {x : ℕ} (_hx : x.Prime) (hx_odd : Odd x)
    (h17 : 17 < x) : 19 ≤ x := by have := Nat.odd_iff.mp hx_odd; omega

private theorem odd_prime_ge_twentythree_of_gt19_lt17 {x : ℕ} (hx : x.Prime) (hx_odd : Odd x)
    (h19 : 19 < x) : 23 ≤ x := by
  have := Nat.odd_iff.mp hx_odd
  have hne21 : x ≠ 21 := fun h ↦ by rw [h] at hx; exact absurd hx (by decide)
  omega

private theorem m_primeFactors_sorted_spec_lt17 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    let Lm := P.m.primeFactors.sort (· ≤ ·)
    Lm.Pairwise (· < ·) ∧
    ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n ∧
      Lm[i] ∈ P.m.primeFactors := by
  intro Lm
  refine ⟨pairwise_lt_sort_lt17 P.m.primeFactors, fun i hi ↦ ?_⟩
  have hmem : Lm[i] ∈ P.m.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  have hp : Lm[i].Prime := Nat.prime_of_mem_primeFactors hmem
  have hdvd_m : Lm[i] ∣ P.m := Nat.dvd_of_mem_primeFactors hmem
  have hdvd_n : Lm[i] ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_right (dvd_pow hdvd_m (by decide)) _
  have hod : Odd Lm[i] := odd_of_dvd_odd_lt17 hodd hdvd_n
  have := hp.two_le; have := Nat.odd_iff.mp hod
  exact ⟨hp, hod, by omega, hdvd_n, hmem⟩

private theorem rad_erase_ge_four_prod_lt17 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hcard5 : 5 ≤ P.m.primeFactors.card) {B : ℕ}
    (hprod4 : ∀ L : List ℕ, (hlen : 4 ≤ L.length) → L.Pairwise (· < ·) →
      (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n ∧
        L[i] ∈ P.m.primeFactors) →
      B ≤ L[0]'(by omega) * L[1]'(by omega) * L[2]'(by omega) * L[3]'(by omega)) :
    ∀ r ∈ P.m.primeFactors, B * r ≤ radical P.m := by
  intro r hr
  set E : Finset ℕ := P.m.primeFactors.erase r
  have hE_card : 4 ≤ E.card := by
    rw [Finset.card_erase_of_mem hr]
    omega
  set Le : List ℕ := E.sort (· ≤ ·)
  have hLe_len : 4 ≤ Le.length := by rw [Finset.length_sort]; exact hE_card
  have hLe_lt : Le.Pairwise (· < ·) := pairwise_lt_sort_lt17 E
  have hLe_info : ∀ i (hi : i < Le.length), Le[i].Prime ∧ Odd Le[i] ∧ 3 ≤ Le[i] ∧
      Le[i] ∣ n ∧ Le[i] ∈ P.m.primeFactors := by
    intro i hi
    have hmemE : Le[i] ∈ E := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have hmem : Le[i] ∈ P.m.primeFactors := Finset.mem_of_mem_erase hmemE
    obtain ⟨hp, hod, h3⟩ := m_factor_odd_prime_ge_three_lt17 hodd P hmem
    have hdvd_n : Le[i] ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hmem) (by decide)) _
    exact ⟨hp, hod, h3, hdvd_n, hmem⟩
  have hB : B ≤ Le[0] * Le[1] * Le[2] * Le[3] := hprod4 Le hLe_len hLe_lt hLe_info
  have h01 : Le[0] < Le[1] := (List.pairwise_iff_getElem.mp hLe_lt) 0 1 (by omega) (by omega) (by omega)
  have h12 : Le[1] < Le[2] := (List.pairwise_iff_getElem.mp hLe_lt) 1 2 (by omega) (by omega) (by omega)
  have h23 : Le[2] < Le[3] := (List.pairwise_iff_getElem.mp hLe_lt) 2 3 (by omega) (by omega) (by omega)
  have hsubE : ({Le[0], Le[1], Le[2], Le[3]} : Finset ℕ) ⊆ E := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
  have hprod_le_E : Le[0] * Le[1] * Le[2] * Le[3] ≤ ∏ q ∈ E, q := by
    rw [← prod_four_of_lt_lt17 h01 h12 h23 (fun q ↦ q)]
    exact Finset.prod_le_prod_of_subset_of_one_le hsubE
      (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).one_le)
  have hrad_split : radical P.m = r * ∏ q ∈ E, q := by
    unfold radical
    exact (Finset.mul_prod_erase P.m.primeFactors (fun q ↦ q) hr).symm
  rw [hrad_split, mul_comm B r]
  exact Nat.mul_le_mul_left r (le_trans hB hprod_le_E)

private theorem p_ne_mul_four_lt17 {n : ℕ} (P : OddPerfectParams n) (hp_ne5 : P.p ≠ 5) :
    P.p = 13 ∨ P.p = 17 ∨ 29 ≤ P.p := by
  have hp_ge5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_mod : P.p % 4 = 1 := P.hp4
  by_cases h29 : 29 ≤ P.p
  · exact Or.inr (Or.inr h29)
  · have hcases : P.p = 5 ∨ P.p = 9 ∨ P.p = 13 ∨ P.p = 17 ∨ P.p = 21 ∨ P.p = 25 := by omega
    rcases hcases with h5 | h9 | h13 | h17 | h21 | h25
    · exact absurd h5 hp_ne5
    · exact absurd (h9 ▸ P.hp_prime) (by norm_num)
    · exact Or.inl h13
    · exact Or.inr (Or.inl h17)
    · exact absurd (h21 ▸ P.hp_prime) (by norm_num)
    · exact absurd (h25 ▸ P.hp_prime) (by norm_num)

private theorem p_eq_13_forces_seven_dvd_lt17 {n : ℕ} (P : OddPerfectParams n) (hp13 : P.p = 13) :
    7 ∣ n := by
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
    one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd
  have h7_14 : 7 ∣ P.p + 1 := by rw [hp13]; decide
  exact odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
    (dvd_trans (dvd_trans h7_14 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))

private theorem radical_m_ge_branches_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    (3 ∣ n ∧ 5 ∣ n ∧ ¬ (7 ∣ n) ∧ P.p = 5 ∧
      (∀ r ∈ P.m.primeFactors, 7293 * r ≤ radical P.m) ∧ 138567 ≤ radical P.m) ∨
    (3 ∣ n ∧ 5 ∣ n ∧ ¬ (7 ∣ n) ∧ P.p = 17 ∧
      (∀ r ∈ P.m.primeFactors, 2145 * r ≤ radical P.m) ∧ 40755 ≤ radical P.m) ∨
    (3 ∣ n ∧ 5 ∣ n ∧ ¬ (7 ∣ n) ∧ 29 ≤ P.p ∧
      (∀ r ∈ P.m.primeFactors, 2145 * r ≤ radical P.m) ∧ 36465 ≤ radical P.m) ∨
    (3 ∣ n ∧ ¬ (5 ∣ n) ∧ 7 ∣ n ∧ P.p = 13 ∧
      (∀ r ∈ P.m.primeFactors, 3927 * r ≤ radical P.m) ∧ 74613 ≤ radical P.m) ∨
    (3 ∣ n ∧ ¬ (5 ∣ n) ∧ P.p = 17 ∧
      (∀ r ∈ P.m.primeFactors, 3003 * r ≤ radical P.m) ∧ 57057 ≤ radical P.m) ∨
    (3 ∣ n ∧ ¬ (5 ∣ n) ∧ 29 ≤ P.p ∧
      (∀ r ∈ P.m.primeFactors, 3003 * r ≤ radical P.m) ∧ 51051 ≤ radical P.m) ∨
    (¬ (3 ∣ n) ∧ 5 ≤ P.p ∧ 37182145 ≤ radical P.m) := by
  have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hm_card5 : 5 ≤ P.m.primeFactors.card := by change 5 ≤ omega P.m; omega
  set Lm : List ℕ := P.m.primeFactors.sort (· ≤ ·)
  have hLm_len5 : 5 ≤ Lm.length := by rw [Finset.length_sort]; exact hm_card5
  obtain ⟨hLm_lt, hLm_info⟩ := m_primeFactors_sorted_spec_lt17 hodd P
  change Lm.Pairwise (· < ·) at hLm_lt
  change ∀ i (hi : i < Lm.length), Lm[i].Prime ∧ Odd Lm[i] ∧ 3 ≤ Lm[i] ∧ Lm[i] ∣ n ∧
    Lm[i] ∈ P.m.primeFactors at hLm_info
  have hp5_ge : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hp_ne_m : ∀ x, x ∈ P.m.primeFactors → x ≠ P.p := fun x hx hxp ↦
    (omega_and_radical_eq_of_params n P).2.1 (hxp ▸ hx)
  by_cases h3 : 3 ∣ n
  · by_cases h5 : 5 ∣ n
    · have h7 : ¬ (7 ∣ n) := by
        intro h7_dvd
        have h15 : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
        have h105 : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7_dvd
        exact sylvester_not_dvd_105 n hodd hperf h105
      have h_four_7293 : P.p = 5 → ∀ L : List ℕ, (hlen : 4 ≤ L.length) → L.Pairwise (· < ·) →
          (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n ∧
            L[i] ∈ P.m.primeFactors) →
          7293 ≤ L[0]'(by omega) * L[1]'(by omega) * L[2]'(by omega) * L[3]'(by omega) := by
        intro hp5 L hlen hlt hinfo
        have h01 := (List.pairwise_iff_getElem.mp hlt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hlt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hlt) 2 3 (by omega) (by omega) (by omega)
        have h0 := hinfo 0 (by omega); have h1 := hinfo 1 (by omega)
        have h2 := hinfo 2 (by omega); have h3' := hinfo 3 (by omega)
        have hx1_ne5 : L[1] ≠ 5 := fun hx ↦ hp_ne_m _ h1.2.2.2.2 (hp5 ▸ hx)
        have hx1_ne7 : L[1] ≠ 7 := fun hx ↦ h7 (hx ▸ h1.2.2.2.1)
        have hx1_5 := odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1 (lt_of_le_of_lt h0.2.2.1 h01)
        have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1 (lt_of_le_of_ne hx1_5 hx1_ne5.symm)
        have hx1_11 := odd_prime_ge_eleven_of_gt7_lt17 h1.1 h1.2.1 (lt_of_le_of_ne hx1_7 hx1_ne7.symm)
        have hx2_13 := odd_prime_ge_thirteen_of_gt11_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_11 h12)
        have hx3_17 := odd_prime_ge_seventeen_of_gt13_lt17 h3'.1 h3'.2.1 (lt_of_le_of_lt hx2_13 h23)
        calc
          7293 = 3 * 11 * 13 * 17 := by norm_num
          _ ≤ L[0] * L[1] * L[2] * L[3] :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0.2.2.1 hx1_11) hx2_13) hx3_17
      have h_four_2145 : ∀ L : List ℕ, (hlen : 4 ≤ L.length) → L.Pairwise (· < ·) →
          (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n ∧
            L[i] ∈ P.m.primeFactors) →
          2145 ≤ L[0]'(by omega) * L[1]'(by omega) * L[2]'(by omega) * L[3]'(by omega) := by
        intro L hlen hlt hinfo
        have h01 := (List.pairwise_iff_getElem.mp hlt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hlt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hlt) 2 3 (by omega) (by omega) (by omega)
        have h0 := hinfo 0 (by omega); have h1 := hinfo 1 (by omega)
        have h2 := hinfo 2 (by omega); have h3' := hinfo 3 (by omega)
        have hx1_5 := odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1 (lt_of_le_of_lt h0.2.2.1 h01)
        have hx2_ne7 : L[2] ≠ 7 := fun hx ↦ h7 (hx ▸ h2.2.2.2.1)
        have hx2_7 := odd_prime_ge_seven_of_gt5_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_5 h12)
        have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_ne hx2_7 hx2_ne7.symm)
        have hx3_13 := odd_prime_ge_thirteen_of_gt11_lt17 h3'.1 h3'.2.1 (lt_of_le_of_lt hx2_11 h23)
        calc
          2145 = 3 * 5 * 11 * 13 := by norm_num
          _ ≤ L[0] * L[1] * L[2] * L[3] :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0.2.2.1 hx1_5) hx2_11) hx3_13
      by_cases hp5 : P.p = 5
      · left
        have h4 := h_four_7293 hp5 Lm (by omega) hLm_lt hLm_info
        have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
        have h4_info := hLm_info 4 (by omega)
        have h3_info := hLm_info 3 (by omega)
        have h3_17 : 17 ≤ Lm[3] := by
          have := hLm_info 0 (by omega); have h1 := hLm_info 1 (by omega)
          have h2 := hLm_info 2 (by omega)
          have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
          have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
          have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
          have hx1_ne5 : Lm[1] ≠ 5 := fun hx ↦ hp_ne_m _ h1.2.2.2.2 (hp5 ▸ hx)
          have hx1_ne7 : Lm[1] ≠ 7 := fun hx ↦ h7 (hx ▸ h1.2.2.2.1)
          have hx1_11 := odd_prime_ge_eleven_of_gt7_lt17 h1.1 h1.2.1
            (lt_of_le_of_ne (odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
              (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
                (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)) hx1_ne5.symm)) hx1_ne7.symm)
          exact odd_prime_ge_seventeen_of_gt13_lt17 h3_info.1 h3_info.2.1
            (lt_of_le_of_lt (odd_prime_ge_thirteen_of_gt11_lt17 h2.1 h2.2.1
              (lt_of_le_of_lt hx1_11 h12)) h23)
        have h4_19 := odd_prime_ge_nineteen_of_gt17_lt17 h4_info.1 h4_info.2.1 (lt_of_le_of_lt h3_17 h34)
        have hrad5 : 138567 ≤ radical P.m := by
          have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
          have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
          have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
          have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
            (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
            h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
          calc
            138567 = 7293 * 19 := by norm_num
            _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_19
            _ ≤ radical P.m := hle
        exact ⟨h3, h5, h7, hp5, rad_erase_ge_four_prod_lt17 hodd P hm_card5 (h_four_7293 hp5), hrad5⟩
      · rcases p_ne_mul_four_lt17 P hp5 with hp13 | hp17 | hp29
        · exact absurd (p_eq_13_forces_seven_dvd_lt17 P hp13) h7
        · right; left
          have h4 := h_four_2145 Lm (by omega) hLm_lt hLm_info
          have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
          have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
          have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
          have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
          have h3_info := hLm_info 3 (by omega); have h4_info := hLm_info 4 (by omega)
          have h3_13 : 13 ≤ Lm[3] := by
            have h1 := hLm_info 1 (by omega); have h2 := hLm_info 2 (by omega)
            have hx1_5 := odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
              (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)
            have hx2_ne7 : Lm[2] ≠ 7 := fun hx ↦ h7 (hx ▸ h2.2.2.2.1)
            have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1
              (lt_of_le_of_ne (odd_prime_ge_seven_of_gt5_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_5 h12))
                hx2_ne7.symm)
            exact odd_prime_ge_thirteen_of_gt11_lt17 h3_info.1 h3_info.2.1 (lt_of_le_of_lt hx2_11 h23)
          have h4_ne17 : Lm[4] ≠ 17 := fun hx ↦ hp_ne_m _ h4_info.2.2.2.2 (hp17 ▸ hx)
          have h4_17 := odd_prime_ge_seventeen_of_gt13_lt17 h4_info.1 h4_info.2.1 (lt_of_le_of_lt h3_13 h34)
          have h4_19 := odd_prime_ge_nineteen_of_gt17_lt17 h4_info.1 h4_info.2.1
            (lt_of_le_of_ne h4_17 h4_ne17.symm)
          have hrad5 : 40755 ≤ radical P.m := by
            have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
              (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
              h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
            calc
              40755 = 2145 * 19 := by norm_num
              _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_19
              _ ≤ radical P.m := hle
          exact ⟨h3, h5, h7, hp17, rad_erase_ge_four_prod_lt17 hodd P hm_card5 h_four_2145, hrad5⟩
        · right; right; left
          have h4 := h_four_2145 Lm (by omega) hLm_lt hLm_info
          have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
          have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
          have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
          have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
          have h3_info := hLm_info 3 (by omega); have h4_info := hLm_info 4 (by omega)
          have h3_13 : 13 ≤ Lm[3] := by
            have h1 := hLm_info 1 (by omega); have h2 := hLm_info 2 (by omega)
            have hx1_5 := odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
              (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)
            have hx2_ne7 : Lm[2] ≠ 7 := fun hx ↦ h7 (hx ▸ h2.2.2.2.1)
            have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1
              (lt_of_le_of_ne (odd_prime_ge_seven_of_gt5_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_5 h12))
                hx2_ne7.symm)
            exact odd_prime_ge_thirteen_of_gt11_lt17 h3_info.1 h3_info.2.1 (lt_of_le_of_lt hx2_11 h23)
          have h4_17 := odd_prime_ge_seventeen_of_gt13_lt17 h4_info.1 h4_info.2.1 (lt_of_le_of_lt h3_13 h34)
          have hrad5 : 36465 ≤ radical P.m := by
            have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
              (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
              h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
            calc
              36465 = 2145 * 17 := by norm_num
              _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_17
              _ ≤ radical P.m := hle
          exact ⟨h3, h5, h7, hp29, rad_erase_ge_four_prod_lt17 hodd P hm_card5 h_four_2145, hrad5⟩
    · have hp_ne5 : P.p ≠ 5 := fun hp5 ↦ h5 (by
        rw [← hp5]; conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _)
      have h_four_3927 : P.p = 13 → ∀ L : List ℕ, (hlen : 4 ≤ L.length) → L.Pairwise (· < ·) →
          (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n ∧
            L[i] ∈ P.m.primeFactors) →
          3927 ≤ L[0]'(by omega) * L[1]'(by omega) * L[2]'(by omega) * L[3]'(by omega) := by
        intro hp13 L hlen hlt hinfo
        have h01 := (List.pairwise_iff_getElem.mp hlt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hlt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hlt) 2 3 (by omega) (by omega) (by omega)
        have h0 := hinfo 0 (by omega); have h1 := hinfo 1 (by omega)
        have h2 := hinfo 2 (by omega); have h3' := hinfo 3 (by omega)
        have hx1_ne5 : L[1] ≠ 5 := fun hx ↦ h5 (hx ▸ h1.2.2.2.1)
        have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
          (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1 (lt_of_le_of_lt h0.2.2.1 h01))
            hx1_ne5.symm)
        have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_7 h12)
        have hx3_ne13 : L[3] ≠ 13 := fun hx ↦ hp_ne_m _ h3'.2.2.2.2 (hp13 ▸ hx)
        have hx3_13 := odd_prime_ge_thirteen_of_gt11_lt17 h3'.1 h3'.2.1 (lt_of_le_of_lt hx2_11 h23)
        have hx3_17 := odd_prime_ge_seventeen_of_gt13_lt17 h3'.1 h3'.2.1 (lt_of_le_of_ne hx3_13 hx3_ne13.symm)
        calc
          3927 = 3 * 7 * 11 * 17 := by norm_num
          _ ≤ L[0] * L[1] * L[2] * L[3] :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0.2.2.1 hx1_7) hx2_11) hx3_17
      have h_four_3003 : ∀ L : List ℕ, (hlen : 4 ≤ L.length) → L.Pairwise (· < ·) →
          (∀ i (hi : i < L.length), L[i].Prime ∧ Odd L[i] ∧ 3 ≤ L[i] ∧ L[i] ∣ n ∧
            L[i] ∈ P.m.primeFactors) →
          3003 ≤ L[0]'(by omega) * L[1]'(by omega) * L[2]'(by omega) * L[3]'(by omega) := by
        intro L hlen hlt hinfo
        have h01 := (List.pairwise_iff_getElem.mp hlt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hlt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hlt) 2 3 (by omega) (by omega) (by omega)
        have h0 := hinfo 0 (by omega); have h1 := hinfo 1 (by omega)
        have h2 := hinfo 2 (by omega); have h3' := hinfo 3 (by omega)
        have hx1_ne5 : L[1] ≠ 5 := fun hx ↦ h5 (hx ▸ h1.2.2.2.1)
        have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
          (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1 (lt_of_le_of_lt h0.2.2.1 h01))
            hx1_ne5.symm)
        have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_7 h12)
        have hx3_13 := odd_prime_ge_thirteen_of_gt11_lt17 h3'.1 h3'.2.1 (lt_of_le_of_lt hx2_11 h23)
        calc
          3003 = 3 * 7 * 11 * 13 := by norm_num
          _ ≤ L[0] * L[1] * L[2] * L[3] :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0.2.2.1 hx1_7) hx2_11) hx3_13
      rcases p_ne_mul_four_lt17 P hp_ne5 with hp13 | hp17 | hp29
      · right; right; right; left
        have h7 := p_eq_13_forces_seven_dvd_lt17 P hp13
        have h4 := h_four_3927 hp13 Lm (by omega) hLm_lt hLm_info
        have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
        have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
        have h3_info := hLm_info 3 (by omega); have h4_info := hLm_info 4 (by omega)
        have h3_17 : 17 ≤ Lm[3] := by
          have h1 := hLm_info 1 (by omega); have h2 := hLm_info 2 (by omega)
          have hx1_ne5 : Lm[1] ≠ 5 := fun hx ↦ h5 (hx ▸ h1.2.2.2.1)
          have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
            (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
              (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)) hx1_ne5.symm)
          have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_7 h12)
          have hx3_ne13 : Lm[3] ≠ 13 := fun hx ↦ hp_ne_m _ h3_info.2.2.2.2 (hp13 ▸ hx)
          exact odd_prime_ge_seventeen_of_gt13_lt17 h3_info.1 h3_info.2.1
            (lt_of_le_of_ne (odd_prime_ge_thirteen_of_gt11_lt17 h3_info.1 h3_info.2.1
              (lt_of_le_of_lt hx2_11 h23)) hx3_ne13.symm)
        have h4_19 := odd_prime_ge_nineteen_of_gt17_lt17 h4_info.1 h4_info.2.1 (lt_of_le_of_lt h3_17 h34)
        have hrad5 : 74613 ≤ radical P.m := by
          have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
            (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
            h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
          calc
            74613 = 3927 * 19 := by norm_num
            _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_19
            _ ≤ radical P.m := hle
        exact ⟨h3, h5, h7, hp13, rad_erase_ge_four_prod_lt17 hodd P hm_card5 (h_four_3927 hp13), hrad5⟩
      · right; right; right; right; left
        have h4 := h_four_3003 Lm (by omega) hLm_lt hLm_info
        have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
        have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
        have h3_info := hLm_info 3 (by omega); have h4_info := hLm_info 4 (by omega)
        have h3_13 : 13 ≤ Lm[3] := by
          have h1 := hLm_info 1 (by omega); have h2 := hLm_info 2 (by omega)
          have hx1_ne5 : Lm[1] ≠ 5 := fun hx ↦ h5 (hx ▸ h1.2.2.2.1)
          have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
            (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
              (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)) hx1_ne5.symm)
          have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_7 h12)
          exact odd_prime_ge_thirteen_of_gt11_lt17 h3_info.1 h3_info.2.1 (lt_of_le_of_lt hx2_11 h23)
        have h4_ne17 : Lm[4] ≠ 17 := fun hx ↦ hp_ne_m _ h4_info.2.2.2.2 (hp17 ▸ hx)
        have h4_19 := odd_prime_ge_nineteen_of_gt17_lt17 h4_info.1 h4_info.2.1
          (lt_of_le_of_ne (odd_prime_ge_seventeen_of_gt13_lt17 h4_info.1 h4_info.2.1
            (lt_of_le_of_lt h3_13 h34)) h4_ne17.symm)
        have hrad5 : 57057 ≤ radical P.m := by
          have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
            (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
            h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
          calc
            57057 = 3003 * 19 := by norm_num
            _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_19
            _ ≤ radical P.m := hle
        exact ⟨h3, h5, hp17, rad_erase_ge_four_prod_lt17 hodd P hm_card5 h_four_3003, hrad5⟩
      · right; right; right; right; right; left
        have h4 := h_four_3003 Lm (by omega) hLm_lt hLm_info
        have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
        have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
        have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
        have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
        have h3_info := hLm_info 3 (by omega); have h4_info := hLm_info 4 (by omega)
        have h3_13 : 13 ≤ Lm[3] := by
          have h1 := hLm_info 1 (by omega); have h2 := hLm_info 2 (by omega)
          have hx1_ne5 : Lm[1] ≠ 5 := fun hx ↦ h5 (hx ▸ h1.2.2.2.1)
          have hx1_7 := odd_prime_ge_seven_of_gt5_lt17 h1.1 h1.2.1
            (lt_of_le_of_ne (odd_prime_ge_five_of_gt3_lt17 h1.1 h1.2.1
              (lt_of_le_of_lt (hLm_info 0 (by omega)).2.2.1 h01)) hx1_ne5.symm)
          have hx2_11 := odd_prime_ge_eleven_of_gt7_lt17 h2.1 h2.2.1 (lt_of_le_of_lt hx1_7 h12)
          exact odd_prime_ge_thirteen_of_gt11_lt17 h3_info.1 h3_info.2.1 (lt_of_le_of_lt hx2_11 h23)
        have h4_17 := odd_prime_ge_seventeen_of_gt13_lt17 h4_info.1 h4_info.2.1 (lt_of_le_of_lt h3_13 h34)
        have hrad5 : 51051 ≤ radical P.m := by
          have hle := rad_ge_prod_five_of_mem_lt17 (hLm_info 0 (by omega)).2.2.2.2
            (hLm_info 1 (by omega)).2.2.2.2 (hLm_info 2 (by omega)).2.2.2.2
            h3_info.2.2.2.2 h4_info.2.2.2.2 h01 h12 h23 h34
          calc
            51051 = 3003 * 17 := by norm_num
            _ ≤ (Lm[0] * Lm[1] * Lm[2] * Lm[3]) * Lm[4] := Nat.mul_le_mul h4 h4_17
            _ ≤ radical P.m := hle
        exact ⟨h3, h5, hp29, rad_erase_ge_four_prod_lt17 hodd P hm_card5 h_four_3003, hrad5⟩
  · right; right; right; right; right; right
    have hωn8 : 8 ≤ omega n := eight_le_omega_of_not_three_dvd n hodd hperf h3
    have hLm_len7 : 7 ≤ Lm.length := by rw [Finset.length_sort]; change 7 ≤ omega P.m; omega
    have h01 := (List.pairwise_iff_getElem.mp hLm_lt) 0 1 (by omega) (by omega) (by omega)
    have h12 := (List.pairwise_iff_getElem.mp hLm_lt) 1 2 (by omega) (by omega) (by omega)
    have h23 := (List.pairwise_iff_getElem.mp hLm_lt) 2 3 (by omega) (by omega) (by omega)
    have h34 := (List.pairwise_iff_getElem.mp hLm_lt) 3 4 (by omega) (by omega) (by omega)
    have h45 := (List.pairwise_iff_getElem.mp hLm_lt) 4 5 (by omega) (by omega) (by omega)
    have h56 := (List.pairwise_iff_getElem.mp hLm_lt) 5 6 (by omega) (by omega) (by omega)
    have ha := hLm_info 0 (by omega); have hb := hLm_info 1 (by omega)
    have hc := hLm_info 2 (by omega); have hd := hLm_info 3 (by omega)
    have he := hLm_info 4 (by omega); have hf := hLm_info 5 (by omega)
    have hg := hLm_info 6 (by omega)
    have ha_ne3 : Lm[0] ≠ 3 := fun ha3 ↦ h3 (ha3 ▸ ha.2.2.2.1)
    have ha5 := odd_prime_ge_five_of_gt3_lt17 ha.1 ha.2.1 (lt_of_le_of_ne ha.2.2.1 ha_ne3.symm)
    have hb7 := odd_prime_ge_seven_of_gt5_lt17 hb.1 hb.2.1 (lt_of_le_of_lt ha5 h01)
    have hc11 := odd_prime_ge_eleven_of_gt7_lt17 hc.1 hc.2.1 (lt_of_le_of_lt hb7 h12)
    have hd13 := odd_prime_ge_thirteen_of_gt11_lt17 hd.1 hd.2.1 (lt_of_le_of_lt hc11 h23)
    have he17 := odd_prime_ge_seventeen_of_gt13_lt17 he.1 he.2.1 (lt_of_le_of_lt hd13 h34)
    have hf19 := odd_prime_ge_nineteen_of_gt17_lt17 hf.1 hf.2.1 (lt_of_le_of_lt he17 h45)
    have hg23 := odd_prime_ge_twentythree_of_gt19_lt17 hg.1 hg.2.1 (lt_of_le_of_lt hf19 h56)
    have hrad_le : Lm[0] * Lm[1] * Lm[2] * Lm[3] * Lm[4] * Lm[5] * Lm[6] ≤ radical P.m := by
      unfold radical
      have hsub : ({Lm[0], Lm[1], Lm[2], Lm[3], Lm[4], Lm[5], Lm[6]} : Finset ℕ) ⊆ P.m.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ha.2.2.2.2
        · exact hb.2.2.2.2
        · exact hc.2.2.2.2
        · exact hd.2.2.2.2
        · exact he.2.2.2.2
        · exact hf.2.2.2.2
        · exact hg.2.2.2.2
      have hprod_eq : ∏ q ∈ ({Lm[0], Lm[1], Lm[2], Lm[3], Lm[4], Lm[5], Lm[6]} : Finset ℕ), q =
          Lm[0] * Lm[1] * Lm[2] * Lm[3] * Lm[4] * Lm[5] * Lm[6] := by
        rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
          Finset.prod_pair (by omega)]
        ring
      rw [← hprod_eq]
      exact Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
    have hprod : 37182145 ≤ Lm[0] * Lm[1] * Lm[2] * Lm[3] * Lm[4] * Lm[5] * Lm[6] :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul ha5 hb7) hc11) hd13) he17) hf19) hg23
    exact ⟨h3, hp5_ge, le_trans hprod hrad_le⟩

/-! ### Bloc 1 — `984555 ≤ P.m`, `1136867 ≤ P.index` (`α = 1`) et coupures `10 ^ 17` -/

private theorem m_ge_984555_three_five_dvd_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : ¬ (7 ∣ n)) (hp17 : 17 ≤ P.p)
    (hrad36465 : 36465 ≤ radical P.m) : 984555 ≤ P.m := by
  obtain ⟨hm_eq, _, hk_odd, hk_dvd_n, hfact, _, hk_not_prime, _, _⟩ :=
    div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  by_cases hk27 : 27 ≤ k
  · calc
      984555 = 27 * 36465 := by norm_num
      _ ≤ k * radical P.m := Nat.mul_le_mul hk27 hrad36465
      _ = P.m := hm_eq
  · have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
    have hk_cases : k = 15 ∨ k = 17 ∨ k = 19 ∨ k = 21 ∨ k = 23 ∨ k = 25 := by omega
    have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
    have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hωm5 : 5 ≤ omega P.m := by omega
    rcases hk_cases with hk | hk | hk | hk | hk | hk
    · have h3_mem : 3 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 15) (hk ▸ hk_dvd_m), hm0⟩
      have h5_mem : 5 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide : 5 ∣ 15) (hk ▸ hk_dvd_m), hm0⟩
      have h5_e : P.m.factorization 5 = 2 := by
        rw [hfact 5 h5_mem, hk, show (15 : ℕ) = 3 * 5 by norm_num,
          Nat.factorization_mul (by decide) (by decide), FunLike.coe_add, Pi.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 ∣ 3)),
          (by norm_num : Nat.Prime 5).factorization_self, zero_add]
      have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 11 * 71 := by
        rw [h5_e, sigma_one_pow_four_lt17 (by norm_num : Nat.Prime 5)]; norm_num
      have h781_2n : 11 * 71 ∣ 2 * n := hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem
      have h11_n : 11 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (dvd_trans (by decide : 11 ∣ 11 * 71) h781_2n)
      have h71_n : 71 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (dvd_trans (by decide : 71 ∣ 11 * 71) h781_2n)
      have h11_mem : 11 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h11_n
          (by have := P.hp4; omega)
      have h71_mem : 71 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h71_n
          (by have := P.hp4; omega)
      set S : Finset ℕ := {3, 5, 11, 71}
      have hS_sub : S ⊆ P.m.primeFactors := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hne : (P.m.primeFactors \ S).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        have hle := Finset.card_le_card hempty
        have hS_card : S.card = 4 := by decide
        change omega P.m ≤ S.card at hle
        omega
      obtain ⟨w, hw⟩ := hne
      have hw_mem : w ∈ P.m.primeFactors := (Finset.mem_sdiff.mp hw).1
      have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
      obtain ⟨hw_prime, hw_odd, _⟩ := m_factor_odd_prime_ge_three_lt17 hodd P hw_mem
      have hw_n : w ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hw_mem) (by decide)) _
      have hw_ne3 : w ≠ 3 := fun h ↦ hw_notS (by simp [S, h])
      have hw_ne5 : w ≠ 5 := fun h ↦ hw_notS (by simp [S, h])
      have hw_ne7 : w ≠ 7 := fun h ↦ h7 (h ▸ hw_n)
      have hw_ne9 : w ≠ 9 := fun h ↦ by rw [h] at hw_prime; exact absurd hw_prime (by decide)
      have hw_ne11 : w ≠ 11 := fun h ↦ hw_notS (by simp [S, h])
      have hw13 : 13 ≤ w := by have := Nat.odd_iff.mp hw_odd; omega
      have hprod_pos : 0 < ∏ q ∈ P.m.primeFactors \ S, q :=
        Finset.prod_pos fun q hq ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1).pos
      have h13_le_diff : 13 ≤ ∏ q ∈ P.m.primeFactors \ S, q :=
        le_trans hw13 (Nat.le_of_dvd hprod_pos (Finset.dvd_prod_of_mem _ hw))
      have hS_prod : ∏ q ∈ S, q = 11715 := by decide
      have hrad_ge : 13 * 11715 ≤ radical P.m := by
        have hrad_eq : radical P.m = (∏ q ∈ P.m.primeFactors \ S, q) * (∏ q ∈ S, q) := by
          unfold radical; exact (Finset.prod_sdiff hS_sub).symm
        rw [hrad_eq, hS_prod]
        exact Nat.mul_le_mul_right 11715 h13_le_diff
      calc
        984555 ≤ 15 * (13 * 11715) := by norm_num
        _ ≤ k * radical P.m := by rw [hk]; exact Nat.mul_le_mul_left 15 hrad_ge
        _ = P.m := hm_eq
    · exact absurd (hk ▸ (by norm_num : Nat.Prime 17)) hk_not_prime
    · have h19_mem : 19 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk ▸ hk_dvd_m, hm0⟩
      have h19_e : P.m.factorization 19 = 2 := by
        rw [hfact 19 h19_mem, hk, (by norm_num : Nat.Prime 19).factorization_self]
      have hσ : σ 1 (19 ^ (2 * P.m.factorization 19)) = 151 * 911 := by
        rw [h19_e, sigma_one_pow_four_lt17 (by norm_num : Nat.Prime 19)]; norm_num
      have h911_n : 911 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (dvd_trans (by decide : 911 ∣ 151 * 911) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h19_mem))
      have h911_mem : 911 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h911_n
          (by have := P.hp4; omega)
      have h3_mem : 3 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
      have h5_mem : 5 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h5 (by have := P.hp4; omega)
      have hrad : 259635 ≤ radical P.m := by
        calc
          259635 = 3 * 5 * 19 * 911 := by norm_num
          _ ≤ radical P.m := rad_ge_prod_four_of_mem_lt17 h3_mem h5_mem h19_mem h911_mem
              (by decide) (by decide) (by decide)
      calc
        984555 ≤ 19 * 259635 := by norm_num
        _ ≤ k * radical P.m := by rw [hk]; exact Nat.mul_le_mul_left 19 hrad
        _ = P.m := hm_eq
    · exfalso
      exact h7 (dvd_trans (by decide : 7 ∣ 21) (hk ▸ hk_dvd_n))
    · exact absurd (hk ▸ (by norm_num : Nat.Prime 23)) hk_not_prime
    · have h5_mem : 5 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide : 5 ∣ 25) (hk ▸ hk_dvd_m), hm0⟩
      have h5_e : P.m.factorization 5 = 3 := by
        rw [hfact 5 h5_mem, hk, show (25 : ℕ) = 5 ^ 2 by norm_num,
          (by norm_num : Nat.Prime 5).factorization_pow, Finsupp.single_eq_same]
      have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 19531 := by
        rw [h5_e, sigma_one_pow_six_lt17 (by norm_num : Nat.Prime 5)]; norm_num
      have h19531_n : 19531 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem)
      have h19531_mem : 19531 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h19531_n
          (by have := P.hp4; omega)
      have h3_mem : 3 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
      have hrad : 292965 ≤ radical P.m := by
        have hsub : ({3, 5, 19531} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        calc
          292965 = 3 * 5 * 19531 := by norm_num
          _ ≤ radical P.m := by
            unfold radical
            rw [← prod_three_of_lt_lt17 (by decide) (by decide) (fun q ↦ q)]
            exact Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
      calc
        984555 ≤ 25 * 292965 := by norm_num
        _ ≤ k * radical P.m := by rw [hk]; exact Nat.mul_le_mul_left 25 hrad
        _ = P.m := hm_eq

/-- **[Bloc 1 — Théorème 1 (`984555 ≤ P.m`)]** :
Pour tout nombre parfait impair `n = p ^ α * m ^ 2`, on a inconditionnellement `984555 ≤ P.m`. -/
theorem m_ge_984555 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) : 984555 ≤ P.m := by
  rcases radical_m_ge_branches_lt17 hodd hperf P with
    ⟨_, _, _, _, _, hrad⟩ | ⟨h3, h5, h7, _, _, hrad⟩ | ⟨h3, h5, h7, _, _, hrad⟩ |
    ⟨_, _, _, _, _, hrad⟩ | ⟨h3, h5, _, _, hrad⟩ | ⟨h3, h5, _, _, hrad⟩ | ⟨h3, _, hrad⟩
  · have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    omega
  · exact m_ge_984555_three_five_dvd_lt17 hodd hperf P h3 h5 h7 (by omega) (by omega)
  · exact m_ge_984555_three_five_dvd_lt17 hodd hperf P h3 h5 h7 (by omega) hrad
  · have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
    omega
  · obtain ⟨hm_eq, _, hk_odd, hk_dvd_n, hfact, hk_ge15, hk_not_prime, _, _⟩ :=
      div_radical_m_spec_lt17 hodd hperf P
    set k : ℕ := P.m / radical P.m
    by_cases hk21 : 21 ≤ k
    · calc
        984555 ≤ 21 * 57057 := by norm_num
        _ ≤ k * radical P.m := Nat.mul_le_mul hk21 hrad
        _ = P.m := hm_eq
    · have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      have hk_ne15 : k ≠ 15 := fun h15 ↦ h5 (dvd_trans (by decide : 5 ∣ 15) (h15 ▸ hk_dvd_n))
      have hk_ne17 : k ≠ 17 := fun h17 ↦ hk_not_prime (h17 ▸ by norm_num)
      have hk19 : k = 19 := by omega
      have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
      have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
      have h19_mem : 19 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk19 ▸ hk_dvd_m, hm0⟩
      have h19_e : P.m.factorization 19 = 2 := by
        rw [hfact 19 h19_mem, hk19, (by norm_num : Nat.Prime 19).factorization_self]
      have hσ : σ 1 (19 ^ (2 * P.m.factorization 19)) = 151 * 911 := by
        rw [h19_e, sigma_one_pow_four_lt17 (by norm_num : Nat.Prime 19)]; norm_num
      have h911_n : 911 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (dvd_trans (by decide : 911 ∣ 151 * 911) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h19_mem))
      have h911_mem : 911 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h911_n
          (by have := P.hp4; omega)
      have h3_mem : 3 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
      have hrad51927 : 51927 ≤ radical P.m := by
        have hsub : ({3, 19, 911} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        calc
          51927 = 3 * 19 * 911 := by norm_num
          _ ≤ radical P.m := by
            unfold radical
            rw [← prod_three_of_lt_lt17 (by decide) (by decide) (fun q ↦ q)]
            exact Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
      calc
        984555 ≤ 19 * 51927 := by norm_num
        _ ≤ k * radical P.m := by rw [hk19]; exact Nat.mul_le_mul_left 19 hrad51927
        _ = P.m := hm_eq
  · obtain ⟨hm_eq, _, hk_odd, hk_dvd_n, hfact, hk_ge15, hk_not_prime, _, _⟩ :=
      div_radical_m_spec_lt17 hodd hperf P
    set k : ℕ := P.m / radical P.m
    by_cases hk21 : 21 ≤ k
    · calc
        984555 ≤ 21 * 51051 := by norm_num
        _ ≤ k * radical P.m := Nat.mul_le_mul hk21 hrad
        _ = P.m := hm_eq
    · have hk_mod2 : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      have hk_ne15 : k ≠ 15 := fun h15 ↦ h5 (dvd_trans (by decide : 5 ∣ 15) (h15 ▸ hk_dvd_n))
      have hk_ne17 : k ≠ 17 := fun h17 ↦ hk_not_prime (h17 ▸ by norm_num)
      have hk19 : k = 19 := by omega
      have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
      have hk_dvd_m : k ∣ P.m := ⟨radical P.m, hm_eq.symm⟩
      have h19_mem : 19 ∈ P.m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨by norm_num, hk19 ▸ hk_dvd_m, hm0⟩
      have h19_e : P.m.factorization 19 = 2 := by
        rw [hfact 19 h19_mem, hk19, (by norm_num : Nat.Prime 19).factorization_self]
      have hσ : σ 1 (19 ^ (2 * P.m.factorization 19)) = 151 * 911 := by
        rw [h19_e, sigma_one_pow_four_lt17 (by norm_num : Nat.Prime 19)]; norm_num
      have h911_n : 911 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide)
          (dvd_trans (by decide : 911 ∣ 151 * 911) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h19_mem))
      have h911_mem : 911 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P (by norm_num) h911_n
          (by have := P.hp4; omega)
      have h3_mem : 3 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
      have hrad51927 : 51927 ≤ radical P.m := by
        have hsub : ({3, 19, 911} : Finset ℕ) ⊆ P.m.primeFactors := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        calc
          51927 = 3 * 19 * 911 := by norm_num
          _ ≤ radical P.m := by
            unfold radical
            rw [← prod_three_of_lt_lt17 (by decide) (by decide) (fun q ↦ q)]
            exact Finset.prod_le_prod_of_subset_of_one_le hsub
              (fun q hq _ ↦ (Nat.prime_of_mem_primeFactors hq).one_le)
      calc
        984555 ≤ 19 * 51927 := by norm_num
        _ ≤ k * radical P.m := by rw [hk19]; exact Nat.mul_le_mul_left 19 hrad51927
        _ = P.m := hm_eq
  · have h25 := twentyfive_mul_radical_m_le_of_not_three_dvd n hodd hperf P h3
    omega

/-- **[Bloc 1 — Théorème 2 (`1136867 ≤ P.index` pour `α = 1`)]** :
Pour tout nombre parfait impair avec `P.α = 1`, on a inconditionnellement `1136867 ≤ P.index` et
`1136867 * P.p < 2 * P.m ^ 2`. -/
theorem alpha_one_index_ge_1136867 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1) :
    1136867 ≤ P.index ∧ 1136867 * P.p < 2 * P.m ^ 2 := by
  have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
  have h4sv2 := (alpha_one_dris_window_unconditional n hodd hperf P hα1).2.1
  have h4m2_eq : 4 * P.m ^ 2 = (4 * P.s * P.v ^ 2) * P.index := by
    dsimp only [OddPerfectParams.m, OddPerfectParams.index]
    ring
  have h4sv2' : 4 * P.s * P.v ^ 2 ≤ 3 * P.index + 3 := by
    dsimp only [OddPerfectParams.index]
    linarith
  have hlb : 4 * 984555 ^ 2 ≤ 3 * P.index ^ 2 + 3 * P.index := by
    calc
      4 * 984555 ^ 2 ≤ 4 * P.m ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm_ge 2)
      _ = (4 * P.s * P.v ^ 2) * P.index := h4m2_eq
      _ ≤ (3 * P.index + 3) * P.index := Nat.mul_le_mul_right P.index h4sv2'
      _ = 3 * P.index ^ 2 + 3 * P.index := by ring
  have hd_odd : Odd P.index := index_odd_lt17 hodd P
  have hd_ge : 1136867 ≤ P.index := by
    by_contra hlt
    have hmod : P.index % 2 = 1 := Nat.odd_iff.mp hd_odd
    have hd_le : P.index ≤ 1136865 := by omega
    have hsq_le : P.index ^ 2 ≤ 1136865 ^ 2 := Nat.pow_le_pow_left hd_le 2
    have hub : 3 * P.index ^ 2 + 3 * P.index ≤ 3 * 1136865 ^ 2 + 3 * 1136865 :=
      Nat.add_le_add (Nat.mul_le_mul_left 3 hsq_le) (Nat.mul_le_mul_left 3 hd_le)
    have hnum : 3 * 1136865 ^ 2 + 3 * 1136865 < 4 * 984555 ^ 2 := by norm_num
    exact absurd (le_trans hlb hub) (not_le_of_gt hnum)
  have hp_lt_σp : P.p < σ 1 (P.p ^ P.α) := by
    have h := prime_pow_lt_sigma_lt17 P.hp_prime (by omega : 1 ≤ P.α)
    conv_lhs at h => rw [hα1, pow_one]
    exact h
  have hprod_lt : 1136867 * P.p < 2 * P.m ^ 2 := by
    rw [two_mul_m_sq_eq_index_mul_sigma_p_lt17 P]
    calc
      1136867 * P.p < 1136867 * σ 1 (P.p ^ P.α) := Nat.mul_lt_mul_of_pos_left hp_lt_σp (by decide)
      _ ≤ P.index * σ 1 (P.p ^ P.α) := Nat.mul_le_mul_right _ hd_ge
  exact ⟨hd_ge, hprod_lt⟩

private theorem not_three_dvd_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : ¬ (3 ∣ n)) : 10 ^ 17 ≤ n := by
  rcases radical_m_ge_branches_lt17 hodd hperf P with
    ⟨h3', _, _⟩ | ⟨h3', _, _⟩ | ⟨h3', _, _⟩ | ⟨h3', _, _⟩ | ⟨h3', _, _⟩ | ⟨h3', _, _⟩ |
    ⟨_, hp5, hrad⟩
  · exact absurd h3' h3
  · exact absurd h3' h3
  · exact absurd h3' h3
  · exact absurd h3' h3
  · exact absurd h3' h3
  · exact absurd h3' h3
  · have h25 := twentyfive_mul_radical_m_le_of_not_three_dvd n hodd hperf P h3
    have hm_ge : 25 * 37182145 ≤ P.m := le_trans (Nat.mul_le_mul_left 25 hrad) h25
    calc
      10 ^ 17 ≤ 5 * (25 * 37182145) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P

private theorem alpha_ge_five_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) : 10 ^ 17 ≤ n := by
  have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
  by_cases h3 : 3 ∣ n
  · by_cases hp5 : P.p = 5
    · have hα_ne5 : P.α ≠ 5 := by
        intro hα5_eq
        have hσ : σ 1 (P.p ^ P.α) = 3906 := by
          rw [hp5, hα5_eq, sigma_one_prime_pow (by norm_num : Nat.Prime 5)]
          norm_num
        have h7_2n : 7 ∣ 2 * n :=
          dvd_trans (by decide : 7 ∣ 3906) (hσ ▸ sigma_p_dvd_two_mul_lt17 P)
        have h7_n : 7 ∣ n := odd_prime_dvd_n_of_dvd_two_mul_lt17 (by norm_num) (by decide) h7_2n
        have h5_n : 5 ∣ n := by
          rw [← hp5]; conv_rhs => rw [P.hn_eq]
          exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
        have h15_n : 15 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5_n
        have h105_n : 105 ∣ n := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15_n h7_n
        exact sylvester_not_dvd_105 n hodd hperf h105_n
      have hα9 : 9 ≤ P.α := by have := P.hα4; omega
      calc
        10 ^ 17 ≤ 5 ^ 9 * 984555 ^ 2 := by norm_num
        _ ≤ P.p ^ P.α * P.m ^ 2 := by
          rw [hp5]
          exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hα9) (Nat.pow_le_pow_left hm_ge 2)
        _ = n := P.hn_eq.symm
    · have hp13 : 13 ≤ P.p := by
        rcases p_ne_mul_four_lt17 P hp5 with h13 | h17 | h29 <;> omega
      calc
        10 ^ 17 ≤ 13 ^ 5 * 984555 ^ 2 := by norm_num
        _ ≤ P.p ^ P.α * P.m ^ 2 := Nat.mul_le_mul
          (le_trans (Nat.pow_le_pow_left hp13 5) (Nat.pow_le_pow_right P.hp_prime.pos hα5))
          (Nat.pow_le_pow_left hm_ge 2)
        _ = n := P.hn_eq.symm
  · exact not_three_dvd_forces_n_ge_10e17_lt17 hodd hperf P h3

private theorem large_prime_in_m_forces_n_ge_10e17_lt17 {n r : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr_mem : r ∈ P.m.primeFactors)
    (hr2384 : 2384 ≤ r) : 10 ^ 17 ≤ n := by
  have h15 := (fifteen_mul_radical_m_le n hodd hperf P).1
  rcases radical_m_ge_branches_lt17 hodd hperf P with
    ⟨_, _, _, hp5, hrad4, _⟩ | ⟨_, _, _, hp17, hrad4, _⟩ | ⟨_, _, _, hp29, hrad4, _⟩ |
    ⟨_, _, _, hp13, hrad4, _⟩ | ⟨_, _, hp17, hrad4, _⟩ | ⟨_, _, hp29, hrad4, _⟩ |
    ⟨h3, _, _⟩
  · have hm_ge : 15 * (7293 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 7293 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 5 * (15 * (7293 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp5]; exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 15 * (2145 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 2145 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 17 * (15 * (2145 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 15 * (2145 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 2145 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 29 * (15 * (2145 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 15 * (3927 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 3927 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 13 * (15 * (3927 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp13]; exact Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 15 * (3003 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 3003 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 17 * (15 * (3003 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 15 * (3003 * 2384) ≤ P.m :=
      le_trans (Nat.mul_le_mul_left 15 (le_trans (Nat.mul_le_mul_left 3003 hr2384) (hrad4 r hr_mem))) h15
    calc
      10 ^ 17 ≤ 29 * (15 * (3003 * 2384)) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · exact not_three_dvd_forces_n_ge_10e17_lt17 hodd hperf P h3

private theorem large_prime_dvd_n_forces_n_ge_10e17_lt17 {n r : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hr103163 : 103163 ≤ r)
    (hr_dvd : r ∣ n) : 10 ^ 17 ≤ n := by
  by_cases hrp : r = P.p
  · have hm_ge : 984555 ≤ P.m := m_ge_984555 n hodd hperf P
    calc
      10 ^ 17 ≤ 103163 * 984555 ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [← hrp]; exact Nat.mul_le_mul hr103163 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hr_mem : r ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr hr_dvd hrp
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by omega)

private theorem large_q_dvd_k_forces_n_ge_10e17_lt17 {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hq_prime : q.Prime) (hq113 : 113 ≤ q)
    (hq_dvd_k : q ∣ P.m / radical P.m) : 10 ^ 17 ≤ n := by
  obtain ⟨hm_eq, _, _, _, _, _, _, hq_mul, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  have hk_ge : 3 * q ≤ P.m / radical P.m := hq_mul q hq_dvd_k hq_prime
  have hq_dvd_m : q ∣ P.m := dvd_trans hq_dvd_k ⟨radical P.m, hm_eq.symm⟩
  have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, (m_pos_lt17 P).ne'⟩
  rcases radical_m_ge_branches_lt17 hodd hperf P with
    ⟨_, _, _, hp5, hrad4, _⟩ | ⟨_, _, _, hp17, hrad4, _⟩ | ⟨_, _, _, hp29, hrad4, _⟩ |
    ⟨_, _, _, hp13, hrad4, _⟩ | ⟨_, _, hp17, hrad4, _⟩ | ⟨_, _, hp29, hrad4, _⟩ |
    ⟨h3, _, _⟩
  · have hm_ge : 3 * 7293 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 7293 * 113 ^ 2 ≤ 3 * q * (7293 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 7293 * 113 ^ 2 ≤ 3 * 7293 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (7293 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 5 * (3 * 7293 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp5]; exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 3 * 2145 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 2145 * 113 ^ 2 ≤ 3 * q * (2145 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 2145 * 113 ^ 2 ≤ 3 * 2145 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (2145 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 17 * (3 * 2145 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 3 * 2145 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 2145 * 113 ^ 2 ≤ 3 * q * (2145 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 2145 * 113 ^ 2 ≤ 3 * 2145 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (2145 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 29 * (3 * 2145 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 3 * 3927 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 3927 * 113 ^ 2 ≤ 3 * q * (3927 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 3927 * 113 ^ 2 ≤ 3 * 3927 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (3927 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 13 * (3 * 3927 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp13]; exact Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 3 * 3003 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 3003 * 113 ^ 2 ≤ 3 * q * (3003 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 3003 * 113 ^ 2 ≤ 3 * 3003 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (3003 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 17 * (3 * 3003 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm_ge : 3 * 3003 * 113 ^ 2 ≤ P.m := by
      rw [← hm_eq]
      calc
        3 * 3003 * 113 ^ 2 ≤ 3 * q * (3003 * q) := by
          have hq2 : 113 ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq113 2
          calc
            3 * 3003 * 113 ^ 2 ≤ 3 * 3003 * q ^ 2 := Nat.mul_le_mul_left _ hq2
            _ = 3 * q * (3003 * q) := by ring
        _ ≤ (P.m / radical P.m) * radical P.m := Nat.mul_le_mul hk_ge (hrad4 q hq_mem)
    calc
      10 ^ 17 ≤ 29 * (3 * 3003 * 113 ^ 2) ^ 2 := by norm_num
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · exact not_three_dvd_forces_n_ge_10e17_lt17 hodd hperf P h3

/-! ### Bloc 2 — Premiers intermédiaires `17 ≤ q ≤ 109` divisant `k = P.m / radical P.m` -/

private theorem small_primes_b2_all_lt17 :
    ([11, 13, 29, 31, 61, 131, 151, 211, 491, 691, 701, 911, 4271, 5581, 14621, 17351,
      21491, 24061, 26881].all isPrimeK6) = true := by decide

private theorem prime_of_mem_small_primes_b2_lt17 {r : ℕ}
    (hr : r ∈ ([11, 13, 29, 31, 61, 131, 151, 211, 491, 691, 701, 911, 4271, 5581, 14621,
      17351, 21491, 24061, 26881] : List ℕ)) : r.Prime :=
  (isPrimeK6_sound r).mp (List.all_eq_true.mp small_primes_b2_all_lt17 r hr)

private theorem wp_88741_lt17 : Nat.Prime 88741 := by norm_num
private theorem wp_292561_lt17 : Nat.Prime 292561 := by norm_num
private theorem wp_732541_lt17 : Nat.Prime 732541 := by norm_num
private theorem wp_579281_lt17 : Nat.Prime 579281 := by norm_num
private theorem wp_3500201_lt17 : Nat.Prime 3500201 := by norm_num
private theorem wp_28792661_lt17 : Nat.Prime 28792661 := by norm_num
private theorem wp_39449441_lt17 : Nat.Prime 39449441 := by norm_num
private theorem wp_48037081_lt17 : Nat.Prime 48037081 := by norm_num
private theorem wp_262321_lt17 : Nat.Prime 262321 := by norm_num
private theorem wp_10332211_lt17 : Nat.Prime 10332211 := by norm_num
private theorem wp_627091_lt17 : Nat.Prime 627091 := by norm_num
private theorem wp_25646167_lt17 : Nat.Prime 25646167 := by norm_num
private theorem wp_70841_lt17 : Nat.Prime 70841 := by norm_num
private theorem wp_5336717_lt17 : Nat.Prime 5336717 := by norm_num

private theorem mem_primes_17_to_109_lt17 {q : ℕ} (hq : q.Prime) (h17 : 17 ≤ q) (h113 : q < 113) :
    q ∈ ([17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101,
      103, 107, 109] : List ℕ) := by
  have hchk : ∀ x ∈ Finset.Icc 17 112,
      !isPrimeK6 x || x ∈ ([17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
        83, 89, 97, 101, 103, 107, 109] : List ℕ) := by decide
  have h := hchk q (Finset.mem_Icc.mpr ⟨h17, by omega⟩)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with hnot | hmem
  · rw [(isPrimeK6_sound q).mpr hq] at hnot
    contradiction
  · exact hmem

private theorem sigma4_group_a_lt17 {q : ℕ}
    (hq : q ∈ ([17, 23, 29, 41, 43, 47, 53, 67, 73, 79, 83, 97, 109] : List ℕ)) :
    ∃ r, r.Prime ∧ 2384 ≤ r ∧ r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ∧
      10 ^ 17 ≤ r * (3 * q * 36465) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨88741, wp_88741_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨292561, wp_292561_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨732541, wp_732541_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨579281, wp_579281_lt17, by norm_num, ⟨5, by norm_num⟩, by norm_num⟩
  · exact ⟨3500201, wp_3500201_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨14621, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, ⟨341, by norm_num⟩, by norm_num⟩
  · exact ⟨5581, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, ⟨1441, by norm_num⟩, by norm_num⟩
  · exact ⟨26881, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, ⟨761, by norm_num⟩, by norm_num⟩
  · exact ⟨28792661, wp_28792661_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨39449441, wp_39449441_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨48037081, wp_48037081_lt17, by norm_num, ⟨1, by norm_num⟩, by norm_num⟩
  · exact ⟨262321, wp_262321_lt17, by norm_num, ⟨341, by norm_num⟩, by norm_num⟩
  · exact ⟨24061, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, ⟨5921, by norm_num⟩, by norm_num⟩

private theorem sigma4_group_b_lt17 {q : ℕ}
    (hq : q ∈ ([31, 37, 61, 103, 107] : List ℕ)) :
    ∃ r, r.Prime ∧ r % 4 = 3 ∧ 2384 ≤ r ∧ r ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨17351, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, ⟨55, by norm_num⟩⟩
  · exact ⟨4271, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, ⟨451, by norm_num⟩⟩
  · exact ⟨21491, prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, ⟨655, by norm_num⟩⟩
  · exact ⟨10332211, wp_10332211_lt17, by norm_num, by norm_num, ⟨11, by norm_num⟩⟩
  · exact ⟨627091, wp_627091_lt17, by norm_num, by norm_num, ⟨211, by norm_num⟩⟩

private theorem sigma4_group_c_lt17 {q : ℕ}
    (hq : q ∈ ([19, 59, 71, 89, 101] : List ℕ)) :
    ∃ t₁ t₂, t₁.Prime ∧ t₂.Prime ∧ 3 < t₁ ∧ t₁ < t₂ ∧ t₁ % 4 = 3 ∧ t₂ % 4 = 3 ∧
      t₁ ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ∧ t₂ ∣ 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ∧
      10 ^ 17 ≤ 5 * (3 * q * (5 * (3 * q * t₁ * t₂))) ^ 2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact ⟨151, 911, prime_of_mem_small_primes_b2_lt17 (by decide),
      prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num, ⟨911, by norm_num⟩, ⟨151, by norm_num⟩, by norm_num⟩
  · exact ⟨11, 151, prime_of_mem_small_primes_b2_lt17 (by decide),
      prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num, ⟨1120571, by norm_num⟩, ⟨81631, by norm_num⟩, by norm_num⟩
  · exact ⟨11, 211, prime_of_mem_small_primes_b2_lt17 (by decide),
      prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num, ⟨2343155, by norm_num⟩, ⟨122155, by norm_num⟩, by norm_num⟩
  · exact ⟨131, 691, prime_of_mem_small_primes_b2_lt17 (by decide),
      prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num, ⟨484391, by norm_num⟩, ⟨91831, by norm_num⟩, by norm_num⟩
  · exact ⟨31, 491, prime_of_mem_small_primes_b2_lt17 (by decide),
      prime_of_mem_small_primes_b2_lt17 (by decide), by norm_num, by norm_num, by norm_num,
      by norm_num, ⟨3390355, by norm_num⟩, ⟨214055, by norm_num⟩, by norm_num⟩

private theorem rad_ge_36465_of_p_ge29_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hp29 : 29 ≤ P.p) : 36465 ≤ radical P.m := by
  rcases radical_m_ge_branches_lt17 hodd hperf P with
    ⟨_, _, _, hp5, _, _⟩ | ⟨_, _, _, hp17, _, _⟩ | ⟨_, _, _, _, _, hrad⟩ |
    ⟨_, _, _, hp13, _, _⟩ | ⟨_, _, hp17, _, _⟩ | ⟨_, _, _, _, hrad⟩ | ⟨_, _, hrad⟩
  · omega
  · omega
  · exact hrad
  · omega
  · omega
  · exact le_trans (by norm_num) hrad
  · exact le_trans (by norm_num) hrad

private theorem mid_prime_vq_one_forces_n_ge_10e17_lt17 {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (h3 : 3 ∣ n)
    (hq_prime : q.Prime) (hq17 : 17 ≤ q) (hq113 : q < 113)
    (hq_e1 : (P.m / radical P.m).factorization q = 1) (hq_dvd_k : q ∣ P.m / radical P.m) :
    10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, _, _, _, hfact, _, _, hq_mul, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  have hk_ge : 3 * q ≤ P.m / radical P.m := hq_mul q hq_dvd_k hq_prime
  have hq_dvd_m : q ∣ P.m := dvd_trans hq_dvd_k ⟨radical P.m, hm_eq.symm⟩
  have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩
  have hq_e : P.m.factorization q = 2 := by
    have := hfact q hq_mem
    rw [hq_e1] at this
    exact this
  have hσ_eq : σ 1 (q ^ (2 * P.m.factorization q)) = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
    rw [hq_e, sigma_one_pow_four_lt17 hq_prime]
  have hσ_dvd : 1 + q + q ^ 2 + q ^ 3 + q ^ 4 ∣ 2 * n :=
    hσ_eq ▸ sigma_m_component_dvd_two_mul_lt17 P hq_mem
  have hmem := mem_primes_17_to_109_lt17 hq_prime hq17 hq113
  have hsplit : q ∈ ([17, 23, 29, 41, 43, 47, 53, 67, 73, 79, 83, 97, 109] : List ℕ) ∨
      q ∈ ([31, 37, 61, 103, 107] : List ℕ) ∨
      q ∈ ([19, 59, 71, 89, 101] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    omega
  rcases hsplit with ha | hb | hc
  · obtain ⟨r, hr_prime, hr2384, hr_dvd, hineq⟩ := sigma4_group_a_lt17 ha
    have hr_ne2 : r ≠ 2 := by omega
    have hr_n : r ∣ n := odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime hr_ne2 (dvd_trans hr_dvd hσ_dvd)
    by_cases hrp : r = P.p
    · have hp29 : 29 ≤ P.p := by omega
      have hrad : 36465 ≤ radical P.m := rad_ge_36465_of_p_ge29_lt17 hodd hperf P hp29
      have hm_ge : 3 * q * 36465 ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul hk_ge hrad
      calc
        10 ^ 17 ≤ r * (3 * q * 36465) ^ 2 := hineq
        _ ≤ P.p * P.m ^ 2 := by rw [hrp]; exact Nat.mul_le_mul_left P.p (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hr_mem : r ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hrp
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem hr2384
  · obtain ⟨r, hr_prime, hr4, hr2384, hr_dvd⟩ := sigma4_group_b_lt17 hb
    have hr_ne2 : r ≠ 2 := by omega
    have hr_n : r ∣ n := odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime hr_ne2 (dvd_trans hr_dvd hσ_dvd)
    have hr_nep : r ≠ P.p := by have := P.hp4; omega
    have hr_mem : r ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hr_nep
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem hr2384
  · obtain ⟨t₁, t₂, ht₁, ht₂, h3_t1, ht12, ht₁4, ht₂4, ht₁_dvd, ht₂_dvd, hineq⟩ :=
      sigma4_group_c_lt17 hc
    have ht₁_n : t₁ ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 ht₁ (by omega) (dvd_trans ht₁_dvd hσ_dvd)
    have ht₂_n : t₂ ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 ht₂ (by omega) (dvd_trans ht₂_dvd hσ_dvd)
    have ht₁_mem : t₁ ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P ht₁ ht₁_n (by have := P.hp4; omega)
    have ht₂_mem : t₂ ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P ht₂ ht₂_n (by have := P.hp4; omega)
    have h3_mem : 3 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
    have ht₁_ne_q : t₁ ≠ q := by
      intro heq; subst heq
      have hcop := coprime_prime_sigma_one_prime_pow hq_prime 4
      rw [sigma_one_pow_four_lt17 hq_prime] at hcop
      exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl ht₁_dvd)
    have ht₂_ne_q : t₂ ≠ q := by
      intro heq; subst heq
      have hcop := coprime_prime_sigma_one_prime_pow hq_prime 4
      rw [sigma_one_pow_four_lt17 hq_prime] at hcop
      exact hq_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl ht₂_dvd)
    set S : Finset ℕ := {3, q, t₁, t₂}
    have hS_sub : S ⊆ P.m.primeFactors := by
      intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hS_card : S.card = 4 := by
      have hne3q : (3 : ℕ) ≠ q := by omega
      have hne3t1 : (3 : ℕ) ≠ t₁ := by omega
      have hne3t2 : (3 : ℕ) ≠ t₂ := by omega
      have hneqt1 : q ≠ t₁ := ht₁_ne_q.symm
      have hneqt2 : q ≠ t₂ := ht₂_ne_q.symm
      have hnet12 : t₁ ≠ t₂ := by omega
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton]; omega),
        Finset.card_insert_of_notMem (by simp only [mem_singleton]; omega),
        Finset.card_singleton]
    have hS_prod : ∏ x ∈ S, x = 3 * q * t₁ * t₂ := by
      have hne3q : (3 : ℕ) ≠ q := by omega
      have hne3t1 : (3 : ℕ) ≠ t₁ := by omega
      have hne3t2 : (3 : ℕ) ≠ t₂ := by omega
      have hneqt1 : q ≠ t₁ := ht₁_ne_q.symm
      have hneqt2 : q ≠ t₂ := ht₂_ne_q.symm
      have hnet12 : t₁ ≠ t₂ := by omega
      dsimp only [S]
      rw [Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
        Finset.prod_insert (by simp only [mem_insert, mem_singleton]; omega),
        Finset.prod_insert (by simp only [mem_singleton]; omega),
        Finset.prod_singleton]
      ring
    have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hωm5 : 5 ≤ omega P.m := by omega
    have hrad_ge := rad_ge_mul_five_of_four_mem_lt17 hodd P hωm5 hS_sub hS_card
      (by simp only [S, Finset.mem_insert, true_or])
    rw [hS_prod] at hrad_ge
    have hm_ge : 3 * q * (5 * (3 * q * t₁ * t₂)) ≤ P.m := by
      rw [← hm_eq]
      exact Nat.mul_le_mul hk_ge hrad_ge
    have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
    calc
      10 ^ 17 ≤ 5 * (3 * q * (5 * (3 * q * t₁ * t₂))) ^ 2 := hineq
      _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
      _ ≤ n := euler_mul_m_sq_le_n_lt17 P

private theorem q_sq_dvd_k_roberts_lt17 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (hq_mem : q ∈ P.m.primeFactors) (hq_sq_dvd : q ^ 2 ∣ P.m / radical P.m)
    (hq_cases : q = 29 ∨ q = 31) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, _, h3_spec⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hq_le_k : q ^ 2 ≤ k := Nat.le_of_dvd hk_pos hq_sq_dvd
  have h3_ndvd_k : ¬ (3 ∣ k) := by
    intro h3k
    have hcop : Nat.Coprime 3 (q ^ 2) := by
      rcases hq_cases with rfl | rfl <;> decide
    have hmul : 3 * q ^ 2 ∣ k := hcop.mul_dvd_of_dvd_of_dvd h3k hq_sq_dvd
    have hle := Nat.le_of_dvd hk_pos hmul
    rcases hq_cases with rfl | rfl <;> omega
  have h13_ndvd_k : ¬ (13 ∣ k) := by
    intro h13k
    have hcop : Nat.Coprime 13 (q ^ 2) := by
      rcases hq_cases with rfl | rfl <;> decide
    have hmul : 13 * q ^ 2 ∣ k := hcop.mul_dvd_of_dvd_of_dvd h13k hq_sq_dvd
    have hle := Nat.le_of_dvd hk_pos hmul
    rcases hq_cases with rfl | rfl <;> omega
  have h3_mem : 3 ∈ P.m.primeFactors :=
    odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
  have hk3 : k.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd h3_ndvd_k
  have hm3 : P.m.factorization 3 = 1 := h3_spec h3_mem hk3
  obtain ⟨h13_n, _, _, _⟩ := ((roberts_touchard_congruence_refinement n hodd hperf P).2.2 h3).2.1 hm3
  by_cases hp13 : P.p = 13
  · rcases radical_m_ge_branches_lt17 hodd hperf P with
      ⟨_, _, _, hp5, _, _⟩ | ⟨_, _, _, hp17, _, _⟩ | ⟨_, _, _, hp29, _, _⟩ |
      ⟨_, _, _, _, hrad4, _⟩ | ⟨_, _, hp17, _, _⟩ | ⟨_, _, hp29, _, _⟩ | ⟨h3', _, _⟩
    · omega
    · omega
    · omega
    · have hrad_ge : 3927 * q ≤ radical P.m := hrad4 q hq_mem
      have hm_ge : q ^ 2 * (3927 * q) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul hq_le_k hrad_ge
      have h29_le : 29 ≤ q := by omega
      have hq3_ge : 29 ^ 2 * (3927 * 29) ≤ q ^ 2 * (3927 * q) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h29_le 2) (Nat.mul_le_mul_left 3927 h29_le)
      calc
        10 ^ 17 ≤ 13 * (29 ^ 2 * (3927 * 29)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by
          rw [hp13]
          exact Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left (le_trans hq3_ge hm_ge) 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · omega
    · omega
    · exact absurd h3 h3'
  · have h13_prime : Nat.Prime 13 := prime_of_mem_small_primes_b2_lt17 (by decide)
    have h13_mem : 13 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h13_prime h13_n (Ne.symm hp13)
    have hk13 : k.factorization 13 = 0 := Nat.factorization_eq_zero_of_not_dvd h13_ndvd_k
    have hm13 : P.m.factorization 13 = 1 := by
      have := hfact 13 h13_mem
      rw [hk13, zero_add] at this
      exact this
    have hσ13 : σ 1 (13 ^ (2 * P.m.factorization 13)) = 3 * 61 := by
      rw [hm13, sigma_one_pow_two_lt17 h13_prime]; norm_num
    have h61_prime : Nat.Prime 61 := prime_of_mem_small_primes_b2_lt17 (by decide)
    have h61_n : 61 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h61_prime (by decide)
        (dvd_trans (by decide : 61 ∣ 3 * 61) (hσ13 ▸ sigma_m_component_dvd_two_mul_lt17 P h13_mem))
    have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
    have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
    have hωm5 : 5 ≤ omega P.m := by omega
    by_cases hp61 : P.p = 61
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h31_prime : Nat.Prime 31 := prime_of_mem_small_primes_b2_lt17 (by decide)
        have h31_n : 31 ∣ n := by
          have h31_62 : 31 ∣ P.p + 1 := by rw [hp61]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h31_prime (by decide)
            (dvd_trans (dvd_trans h31_62 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        rcases hq_cases with rfl | rfl
        · have h31_mem : 31 ∈ P.m.primeFactors :=
            odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h31_prime h31_n (by omega)
          set S : Finset ℕ := {3, 13, 29, 31}
          have hS_sub : S ⊆ P.m.primeFactors := by
            intro x hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption
          have hS_card : S.card = 4 := by decide
          have hS_prod : ∏ x ∈ S, x = 35061 := by decide
          have hrad := rad_ge_mul_five_of_four_mem_lt17 hodd P hωm5 hS_sub hS_card
            (by simp only [S, Finset.mem_insert, true_or])
          rw [hS_prod] at hrad
          have hm_ge : 29 ^ 2 * (5 * 35061) ≤ P.m := by
            rw [← hm_eq]
            exact Nat.mul_le_mul hq_le_k hrad
          calc
            10 ^ 17 ≤ 61 * (29 ^ 2 * (5 * 35061)) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp61]; exact Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · set S : Finset ℕ := {3, 13, 31}
          have hS_sub : S ⊆ P.m.primeFactors := by
            intro x hx
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hS_card : S.card = 3 := by decide
          have hS_prod : ∏ x ∈ S, x = 1209 := by decide
          have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
            (by simp only [S, Finset.mem_insert, true_or])
          rw [hS_prod] at hrad
          have hm_ge : 31 ^ 2 * (35 * 1209) ≤ P.m := by
            rw [← hm_eq]
            exact Nat.mul_le_mul hq_le_k hrad
          calc
            10 ^ 17 ≤ 61 * (31 ^ 2 * (35 * 1209)) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp61]; exact Nat.mul_le_mul_left 61 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have h61_mem : 61 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h61_prime h61_n (Ne.symm hp61)
      set S : Finset ℕ := {3, 13, q, 61}
      have hS_sub : S ⊆ P.m.primeFactors := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hS_card : S.card = 4 := by
        rcases hq_cases with rfl | rfl <;> decide
      have hS_prod : ∏ x ∈ S, x = 3 * 13 * q * 61 := by
        rcases hq_cases with rfl | rfl <;> decide
      have hrad := rad_ge_mul_five_of_four_mem_lt17 hodd P hωm5 hS_sub hS_card
        (by simp only [S, Finset.mem_insert, true_or])
      rw [hS_prod] at hrad
      have hm_ge : q ^ 2 * (5 * (3 * 13 * q * 61)) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul hq_le_k hrad
      have h29_le : 29 ≤ q := by omega
      have hq_lb : 29 ^ 2 * (5 * (3 * 13 * 29 * 61)) ≤ q ^ 2 * (5 * (3 * 13 * q * 61)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h29_le 2)
          (Nat.mul_le_mul_left 5 (Nat.mul_le_mul_right 61 (Nat.mul_le_mul_left (3 * 13) h29_le)))
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      calc
        10 ^ 17 ≤ 5 * (29 ^ 2 * (5 * (3 * 13 * 29 * 61))) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left (le_trans hq_lb hm_ge) 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P

private theorem q_sq_dvd_k_forces_n_ge_10e17_lt17 {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (hq_prime : q.Prime) (hq17 : 17 ≤ q) (hq113 : q < 113)
    (hq_e2 : (P.m / radical P.m).factorization q = 2) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, _, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hq_sq_dvd : q ^ 2 ∣ k :=
    (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
  have hq_le_k : q ^ 2 ≤ k := Nat.le_of_dvd hk_pos hq_sq_dvd
  have hq_le43 : q ≤ 43 := by nlinarith
  have hq_dvd_m : q ∣ P.m := dvd_trans (dvd_trans (dvd_pow_self q (by decide)) hq_sq_dvd)
    ⟨radical P.m, hm_eq.symm⟩
  have hq_mem : q ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_m, hm0⟩
  have hq_e : P.m.factorization q = 3 := by
    have := hfact q hq_mem
    change P.m.factorization q = k.factorization q + 1 at this
    omega
  have hmem := mem_primes_17_to_109_lt17 hq_prime hq17 hq113
  have hcases : q = 17 ∨ q = 19 ∨ q = 23 ∨ (q = 29 ∨ q = 31) ∨ (q = 37 ∨ q = 41 ∨ q = 43) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  rcases hcases with rfl | rfl | rfl | h29_31 | h37_43
  · have hσ : σ 1 (17 ^ (2 * P.m.factorization 17)) = 25646167 := by
      rw [hq_e, sigma_one_pow_six_lt17 hq_prime]; norm_num
    have hr_n : 25646167 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_25646167_lt17 (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P hq_mem)
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_25646167_lt17 (by norm_num) hr_n
  · have hσ : σ 1 (19 ^ (2 * P.m.factorization 19)) = 701 * 70841 := by
      rw [hq_e, sigma_one_pow_six_lt17 hq_prime]; norm_num
    have hr_n : 70841 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_70841_lt17 (by decide)
        (dvd_trans (by decide : 70841 ∣ 701 * 70841) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P hq_mem))
    by_cases hrp : 70841 = P.p
    · have hrad : 36465 ≤ radical P.m := rad_ge_36465_of_p_ge29_lt17 hodd hperf P (by omega)
      have hm_ge : 361 * 36465 ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (by omega : 361 ≤ k) hrad
      calc
        10 ^ 17 ≤ 70841 * (361 * 36465) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by
          rw [← hrp]; exact Nat.mul_le_mul_left 70841 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hr_mem : 70841 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P wp_70841_lt17 hr_n hrp
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)
  · have hσ : σ 1 (23 ^ (2 * P.m.factorization 23)) = 29 * 5336717 := by
      rw [hq_e, sigma_one_pow_six_lt17 hq_prime]; norm_num
    have hr_n : 5336717 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_5336717_lt17 (by decide)
        (dvd_trans (by decide : 5336717 ∣ 29 * 5336717) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P hq_mem))
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_5336717_lt17 (by norm_num) hr_n
  · exact q_sq_dvd_k_roberts_lt17 hodd hperf P h3 hk_lt hq_mem hq_sq_dvd h29_31
  · have h37_le : 37 ≤ q := by omega
    rcases radical_m_ge_branches_lt17 hodd hperf P with
      ⟨_, _, _, hp5, hrad4, _⟩ | ⟨_, _, _, hp17, hrad4, _⟩ | ⟨_, _, _, hp29, hrad4, _⟩ |
      ⟨_, _, _, hp13, hrad4, _⟩ | ⟨_, _, hp17, hrad4, _⟩ | ⟨_, _, hp29, hrad4, _⟩ |
      ⟨h3', _, _⟩
    · have hm_ge : 37 ^ 2 * (7293 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 7293 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 5 * (37 ^ 2 * (7293 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by rw [hp5]; exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hm_ge : 37 ^ 2 * (2145 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 2145 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 17 * (37 ^ 2 * (2145 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hm_ge : 37 ^ 2 * (2145 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 2145 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 29 * (37 ^ 2 * (2145 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hm_ge : 37 ^ 2 * (3927 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 3927 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 13 * (37 ^ 2 * (3927 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by rw [hp13]; exact Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hm_ge : 37 ^ 2 * (3003 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 3003 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 17 * (37 ^ 2 * (3003 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hm_ge : 37 ^ 2 * (3003 * 37) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul (le_trans (Nat.pow_le_pow_left h37_le 2) hq_le_k)
          (le_trans (Nat.mul_le_mul_left 3003 h37_le) (hrad4 q hq_mem))
      calc
        10 ^ 17 ≤ 29 * (37 ^ 2 * (3003 * 37)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · exact absurd h3 h3'

private theorem non_friable_q_forces_n_ge_10e17_lt17 {n q : ℕ} (hodd : Odd n)
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (h3 : 3 ∣ n)
    (hk_lt : P.m / radical P.m < 1883) (hq_mem : q ∈ (P.m / radical P.m).primeFactors)
    (hq17 : 17 ≤ q) : 10 ^ 17 ≤ n := by
  obtain ⟨_, hk_pos, _, _, _, _, _, _, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_k : q ∣ k := Nat.dvd_of_mem_primeFactors hq_mem
  by_cases hq113 : 113 ≤ q
  · exact large_q_dvd_k_forces_n_ge_10e17_lt17 hodd hperf P hq_prime hq113 hq_dvd_k
  · have hq_lt113 : q < 113 := by omega
    have hq_e_ge1 : 1 ≤ k.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hk_pos.ne').mp hq_dvd_k
    have hq_not_ge3 : ¬ (3 ≤ k.factorization q) := by
      intro h3e
      have hpow_dvd : q ^ 3 ∣ k :=
        (hq_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr h3e
      have hle : q ^ 3 ≤ k := Nat.le_of_dvd hk_pos hpow_dvd
      have h17_3 : 17 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq17 3
      have h1883 : 1883 ≤ 17 ^ 3 := by norm_num
      omega
    have hq_e_cases : k.factorization q = 1 ∨ k.factorization q = 2 := by omega
    rcases hq_e_cases with h1 | h2
    · exact mid_prime_vq_one_forces_n_ge_10e17_lt17 hodd hperf P h3 hq_prime hq17 hq_lt113
        h1 hq_dvd_k
    · exact q_sq_dvd_k_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt hq_prime hq17 hq_lt113 h2

/-! ### Bloc 3 — Friables `{3, 5, 7, 11, 13}` (`k < 1883`) et borne `10 ^ 17 ≤ n` -/

private theorem small_primes_b3_all_lt17 :
    ([5, 7, 11, 13, 19, 23, 29, 31, 37, 43, 71, 83, 179, 191, 263, 379, 467, 757, 829, 1063,
      2557, 2801, 3221, 3851, 4561, 4733, 5113, 14713, 19531, 30941].all isPrimeK6) = true := by
  decide

private theorem prime_of_mem_small_primes_b3_lt17 {r : ℕ}
    (hr : r ∈ ([5, 7, 11, 13, 19, 23, 29, 31, 37, 43, 71, 83, 179, 191, 263, 379, 467, 757,
      829, 1063, 2557, 2801, 3221, 3851, 4561, 4733, 5113, 14713, 19531, 30941] : List ℕ)) :
    r.Prime :=
  (isPrimeK6_sound r).mp (List.all_eq_true.mp small_primes_b3_all_lt17 r hr)

private theorem wp_45319_lt17 : Nat.Prime 45319 := by norm_num
private theorem wp_797161_lt17 : Nat.Prime 797161 := by norm_num
private theorem wp_1772893_lt17 : Nat.Prime 1772893 := by norm_num
private theorem wp_5229043_lt17 : Nat.Prime 5229043 := by norm_num
private theorem wp_12207031_lt17 : Nat.Prime 12207031 := by norm_num

private theorem k_dvd_13_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (h13 : 13 ∣ P.m / radical P.m) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, hq_mul, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have h13_prime : Nat.Prime 13 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hk_ge39 : 39 ≤ k := hq_mul 13 h13 h13_prime
  have h13_dvd_m : 13 ∣ P.m := dvd_trans h13 ⟨radical P.m, hm_eq.symm⟩
  have h13_mem : 13 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨h13_prime, h13_dvd_m, hm0⟩
  have he_ge1 : 1 ≤ k.factorization 13 :=
    (h13_prime.dvd_iff_one_le_factorization hk_pos.ne').mp h13
  have he_lt3 : k.factorization 13 < 3 := by
    by_contra h3e
    have hpow : 13 ^ 3 ∣ k := (h13_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hk_pos hpow
    omega
  have he_cases : k.factorization 13 = 1 ∨ k.factorization 13 = 2 := by omega
  rcases he_cases with h1 | h2
  · have hm13 : P.m.factorization 13 = 2 := by
      have := hfact 13 h13_mem
      change P.m.factorization 13 = k.factorization 13 + 1 at this
      omega
    have hσ : σ 1 (13 ^ (2 * P.m.factorization 13)) = 30941 := by
      rw [hm13, sigma_one_pow_four_lt17 h13_prime]; norm_num
    have hr_prime : Nat.Prime 30941 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have hr_n : 30941 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h13_mem)
    by_cases hrp : 30941 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h191_prime : Nat.Prime 191 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h191_n : 191 ∣ n := by
          have h191_30942 : 191 ∣ P.p + 1 := by rw [← hrp]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h191_prime (by decide)
            (dvd_trans (dvd_trans h191_30942 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h3_mem : 3 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by rw [← hrp]; decide)
        have h191_mem : 191 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h191_prime h191_n (by rw [← hrp]; decide)
        set S : Finset ℕ := {3, 13, 191}
        have hS_sub : S ⊆ P.m.primeFactors := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hS_card : S.card = 3 := by decide
        have hS_prod : ∏ x ∈ S, x = 7449 := by decide
        have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
        have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
        have hωm5 : 5 ≤ omega P.m := by omega
        have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
          (by simp only [S, Finset.mem_insert, true_or])
        rw [hS_prod] at hrad
        have hm_ge : 39 * (35 * 7449) ≤ P.m := by
          rw [← hm_eq]
          exact Nat.mul_le_mul hk_ge39 hrad
        calc
          10 ^ 17 ≤ 30941 * (39 * (35 * 7449)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← hrp]; exact Nat.mul_le_mul_left 30941 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hr_mem : 30941 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hrp
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)
  · have hm13 : P.m.factorization 13 = 3 := by
      have := hfact 13 h13_mem
      change P.m.factorization 13 = k.factorization 13 + 1 at this
      omega
    have hσ : σ 1 (13 ^ (2 * P.m.factorization 13)) = 5229043 := by
      rw [hm13, sigma_one_pow_six_lt17 h13_prime]; norm_num
    have hr_n : 5229043 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_5229043_lt17 (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h13_mem)
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_5229043_lt17 (by norm_num) hr_n

private theorem k_dvd_11_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (h11 : 11 ∣ P.m / radical P.m) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, hq_mul, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have h11_prime : Nat.Prime 11 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hk_ge33 : 33 ≤ k := hq_mul 11 h11 h11_prime
  have h11_dvd_m : 11 ∣ P.m := dvd_trans h11 ⟨radical P.m, hm_eq.symm⟩
  have h11_mem : 11 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨h11_prime, h11_dvd_m, hm0⟩
  have he_ge1 : 1 ≤ k.factorization 11 :=
    (h11_prime.dvd_iff_one_le_factorization hk_pos.ne').mp h11
  have he_lt4 : k.factorization 11 < 4 := by
    by_contra h4e
    have hpow : 11 ^ 4 ∣ k := (h11_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hk_pos hpow
    omega
  have he_cases : k.factorization 11 = 1 ∨ k.factorization 11 = 2 ∨ k.factorization 11 = 3 := by omega
  rcases he_cases with h1 | h2 | h3'
  · have hm11 : P.m.factorization 11 = 2 := by
      have := hfact 11 h11_mem
      change P.m.factorization 11 = k.factorization 11 + 1 at this
      omega
    have hσ : σ 1 (11 ^ (2 * P.m.factorization 11)) = 5 * 3221 := by
      rw [hm11, sigma_one_pow_four_lt17 h11_prime]; norm_num
    have h5_prime : Nat.Prime 5 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have hr_prime : Nat.Prime 3221 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h5_n : 5 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h5_prime (by decide)
        (dvd_trans (by decide : 5 ∣ 5 * 3221) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h11_mem))
    have hr_n : 3221 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime (by decide)
        (dvd_trans (by decide : 3221 ∣ 5 * 3221) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h11_mem))
    by_cases hrp : 3221 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h179_prime : Nat.Prime 179 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h179_n : 179 ∣ n := by
          have h179_3222 : 179 ∣ P.p + 1 := by rw [← hrp]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h179_prime (by decide)
            (dvd_trans (dvd_trans h179_3222 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h3_mem : 3 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by omega)
        have h5_mem : 5 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h5_prime h5_n (by omega)
        have h179_mem : 179 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h179_prime h179_n (by omega)
        set S : Finset ℕ := {3, 5, 11, 179}
        have hS_sub : S ⊆ P.m.primeFactors := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hS_card : S.card = 4 := by decide
        have hS_prod : ∏ x ∈ S, x = 29535 := by decide
        have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
        have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
        have hωm5 : 5 ≤ omega P.m := by omega
        have hrad := rad_ge_mul_seven_of_three_five_mem_lt17 hodd P hωm5 hS_sub hS_card
          (by simp only [S, Finset.mem_insert, true_or])
          (by simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true])
        rw [hS_prod] at hrad
        have hm_ge : 33 * (7 * 29535) ≤ P.m := by
          rw [← hm_eq]
          exact Nat.mul_le_mul hk_ge33 hrad
        calc
          10 ^ 17 ≤ 3221 * (33 * (7 * 29535)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← hrp]; exact Nat.mul_le_mul_left 3221 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hr_mem : 3221 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hrp
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)
  · have hm11 : P.m.factorization 11 = 3 := by
      have := hfact 11 h11_mem
      change P.m.factorization 11 = k.factorization 11 + 1 at this
      omega
    have hσ : σ 1 (11 ^ (2 * P.m.factorization 11)) = 43 * 45319 := by
      rw [hm11, sigma_one_pow_six_lt17 h11_prime]; norm_num
    have hr_n : 45319 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_45319_lt17 (by decide)
        (dvd_trans (by decide : 45319 ∣ 43 * 45319) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h11_mem))
    have hr_nep : 45319 ≠ P.p := by have := P.hp4; omega
    have hr_mem : 45319 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P wp_45319_lt17 hr_n hr_nep
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)
  · have hm11 : P.m.factorization 11 = 4 := by
      have := hfact 11 h11_mem
      change P.m.factorization 11 = k.factorization 11 + 1 at this
      omega
    have hσ : σ 1 (11 ^ (2 * P.m.factorization 11)) = 7 * 19 * 1772893 := by
      rw [hm11, sigma_one_pow_eight_lt17 h11_prime]; norm_num
    have hr_n : 1772893 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_1772893_lt17 (by decide)
        (dvd_trans (by decide : 1772893 ∣ 7 * 19 * 1772893)
          (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h11_mem))
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_1772893_lt17 (by norm_num) hr_n

private theorem k_dvd_7_v2_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n)
    (h7_mem : 7 ∈ P.m.primeFactors) (hm7 : P.m.factorization 7 = 3)
    (hk49 : 49 ≤ P.m / radical P.m) (hm_eq : (P.m / radical P.m) * radical P.m = P.m) :
    10 ^ 17 ≤ n := by
  have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hωm5 : 5 ≤ omega P.m := by omega
  have h7_prime : Nat.Prime 7 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hσ : σ 1 (7 ^ (2 * P.m.factorization 7)) = 29 * 4733 := by
    rw [hm7, sigma_one_pow_six_lt17 h7_prime]; norm_num
  have hr_prime : Nat.Prime 4733 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hr_n : 4733 ∣ n :=
    odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime (by decide)
      (dvd_trans (by decide : 4733 ∣ 29 * 4733) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h7_mem))
  by_cases hrp : 4733 = P.p
  · by_cases hα5 : 5 ≤ P.α
    · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
    · have hα1 : P.α = 1 := by have := P.hα4; omega
      have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
        one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
      have h29_prime : Nat.Prime 29 := prime_of_mem_small_primes_b3_lt17 (by decide)
      have h263_prime : Nat.Prime 263 := prime_of_mem_small_primes_b3_lt17 (by decide)
      have h29_n : 29 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 h29_prime (by decide)
          (dvd_trans (by decide : 29 ∣ 29 * 4733) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h7_mem))
      have h263_n : 263 ∣ n := by
        have h263_4734 : 263 ∣ P.p + 1 := by rw [← hrp]; decide
        exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h263_prime (by decide)
          (dvd_trans (dvd_trans h263_4734 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
      have h3_mem : 3 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by rw [← hrp]; decide)
      have h29_mem : 29 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h29_prime h29_n (by rw [← hrp]; decide)
      have h263_mem : 263 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h263_prime h263_n (by rw [← hrp]; decide)
      set S : Finset ℕ := {3, 7, 29, 263}
      have hS_sub : S ⊆ P.m.primeFactors := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hS_card : S.card = 4 := by decide
      have hS_prod : ∏ x ∈ S, x = 160167 := by decide
      have hrad := rad_ge_mul_five_of_four_mem_lt17 hodd P hωm5 hS_sub hS_card
        (by simp only [S, Finset.mem_insert, true_or])
      rw [hS_prod] at hrad
      have hm_ge : 49 * (5 * 160167) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul hk49 hrad
      calc
        10 ^ 17 ≤ 4733 * (49 * (5 * 160167)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by
          rw [← hrp]; exact Nat.mul_le_mul_left 4733 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hr_mem : 4733 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hrp
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)

private theorem k_dvd_7_v3_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n)
    (h7_mem : 7 ∈ P.m.primeFactors) (hm7 : P.m.factorization 7 = 4)
    (hk343 : 343 ≤ P.m / radical P.m) (hm_eq : (P.m / radical P.m) * radical P.m = P.m) :
    10 ^ 17 ≤ n := by
  have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hωm5 : 5 ≤ omega P.m := by omega
  have h7_prime : Nat.Prime 7 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hσ : σ 1 (7 ^ (2 * P.m.factorization 7)) = 3 ^ 2 * 19 * 37 * 1063 := by
    rw [hm7, sigma_one_pow_eight_lt17 h7_prime]; norm_num
  have h19_prime : Nat.Prime 19 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have h1063_prime : Nat.Prime 1063 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have h19_n : 19 ∣ n :=
    odd_prime_dvd_n_of_dvd_two_mul_lt17 h19_prime (by decide)
      (dvd_trans (by decide : 19 ∣ 3 ^ 2 * 19 * 37 * 1063)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h7_mem))
  have h1063_n : 1063 ∣ n :=
    odd_prime_dvd_n_of_dvd_two_mul_lt17 h1063_prime (by decide)
      (dvd_trans (by decide : 1063 ∣ 3 ^ 2 * 19 * 37 * 1063)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h7_mem))
  have h3_mem : 3 ∈ P.m.primeFactors :=
    odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
  have h19_mem : 19 ∈ P.m.primeFactors :=
    odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h19_prime h19_n (by have := P.hp4; omega)
  have h1063_mem : 1063 ∈ P.m.primeFactors :=
    odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h1063_prime h1063_n (by have := P.hp4; omega)
  set S : Finset ℕ := {3, 7, 19, 1063}
  have hS_sub : S ⊆ P.m.primeFactors := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hS_card : S.card = 4 := by decide
  have hS_prod : ∏ x ∈ S, x = 424137 := by decide
  have hrad := rad_ge_mul_five_of_four_mem_lt17 hodd P hωm5 hS_sub hS_card
    (by simp only [S, Finset.mem_insert, true_or])
  rw [hS_prod] at hrad
  have hm_ge : 343 * (5 * 424137) ≤ P.m := by
    rw [← hm_eq]
    exact Nat.mul_le_mul hk343 hrad
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  calc
    10 ^ 17 ≤ 5 * (343 * (5 * 424137)) ^ 2 := by norm_num
    _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
    _ ≤ n := euler_mul_m_sq_le_n_lt17 P

private theorem k_dvd_7_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (h7 : 7 ∣ P.m / radical P.m) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, hq_mul, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have h7_prime : Nat.Prime 7 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have hk_ge21 : 21 ≤ k := hq_mul 7 h7 h7_prime
  have h7_dvd_m : 7 ∣ P.m := dvd_trans h7 ⟨radical P.m, hm_eq.symm⟩
  have h7_mem : 7 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨h7_prime, h7_dvd_m, hm0⟩
  have he_ge1 : 1 ≤ k.factorization 7 :=
    (h7_prime.dvd_iff_one_le_factorization hk_pos.ne').mp h7
  have he_lt4 : k.factorization 7 < 4 := by
    by_contra h4e
    have hpow : 7 ^ 4 ∣ k := (h7_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hk_pos hpow
    omega
  have he_cases : k.factorization 7 = 1 ∨ k.factorization 7 = 2 ∨ k.factorization 7 = 3 := by omega
  rcases he_cases with h1 | h2 | h3'
  · have hm7 : P.m.factorization 7 = 2 := by
      have := hfact 7 h7_mem
      change P.m.factorization 7 = k.factorization 7 + 1 at this
      omega
    have hσ : σ 1 (7 ^ (2 * P.m.factorization 7)) = 2801 := by
      rw [hm7, sigma_one_pow_four_lt17 h7_prime]; norm_num
    have hr_prime : Nat.Prime 2801 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have hr_n : 2801 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 hr_prime (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h7_mem)
    by_cases hrp : 2801 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h467_prime : Nat.Prime 467 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h467_n : 467 ∣ n := by
          have h467_2802 : 467 ∣ P.p + 1 := by rw [← hrp]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h467_prime (by decide)
            (dvd_trans (dvd_trans h467_2802 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h3_mem : 3 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by omega)
        have h467_mem : 467 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h467_prime h467_n (by omega)
        set S : Finset ℕ := {3, 7, 467}
        have hS_sub : S ⊆ P.m.primeFactors := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hS_card : S.card = 3 := by decide
        have hS_prod : ∏ x ∈ S, x = 9807 := by decide
        have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
        have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
        have hωm5 : 5 ≤ omega P.m := by omega
        have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
          (by simp only [S, Finset.mem_insert, true_or])
        rw [hS_prod] at hrad
        have hm_ge : 21 * (35 * 9807) ≤ P.m := by
          rw [← hm_eq]
          exact Nat.mul_le_mul hk_ge21 hrad
        calc
          10 ^ 17 ≤ 2801 * (21 * (35 * 9807)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← hrp]; exact Nat.mul_le_mul_left 2801 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have hr_mem : 2801 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P hr_prime hr_n hrp
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P hr_mem (by norm_num)
  · have hm7 : P.m.factorization 7 = 3 := by
      have := hfact 7 h7_mem
      change P.m.factorization 7 = k.factorization 7 + 1 at this
      omega
    have h49_dvd : 7 ^ 2 ∣ k := (h7_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    exact k_dvd_7_v2_lt17 hodd hperf P h3 h7_mem hm7 (Nat.le_of_dvd hk_pos h49_dvd) hm_eq
  · have hm7 : P.m.factorization 7 = 4 := by
      have := hfact 7 h7_mem
      change P.m.factorization 7 = k.factorization 7 + 1 at this
      omega
    have h343_dvd : 7 ^ 3 ∣ k := (h7_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    exact k_dvd_7_v3_lt17 hodd hperf P h3 h7_mem hm7 (Nat.le_of_dvd hk_pos h343_dvd) hm_eq

private theorem k_dvd_5_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (hk_sub : (P.m / radical P.m).primeFactors ⊆ {3, 5})
    (h5 : 5 ∣ P.m / radical P.m) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, hk_pos, _, _, hfact, _, _, _, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  have h5_prime : Nat.Prime 5 := prime_of_mem_small_primes_b3_lt17 (by decide)
  have h5_dvd_m : 5 ∣ P.m := dvd_trans h5 ⟨radical P.m, hm_eq.symm⟩
  have h5_mem : 5 ∈ P.m.primeFactors := Nat.mem_primeFactors.mpr ⟨h5_prime, h5_dvd_m, hm0⟩
  have h5_nep : (5 : ℕ) ≠ P.p := fun h ↦
    (omega_and_radical_eq_of_params n P).2.1 (h ▸ h5_mem)
  have he_ge1 : 1 ≤ k.factorization 5 :=
    (h5_prime.dvd_iff_one_le_factorization hk_pos.ne').mp h5
  have he_lt5 : k.factorization 5 < 5 := by
    by_contra h5e
    have hpow : 5 ^ 5 ∣ k := (h5_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    have hle := Nat.le_of_dvd hk_pos hpow
    omega
  have he_cases : k.factorization 5 = 1 ∨ k.factorization 5 = 2 ∨ k.factorization 5 = 3 ∨
      k.factorization 5 = 4 := by omega
  rcases he_cases with h1 | h2 | h3' | h4
  · have hm5 : P.m.factorization 5 = 2 := by
      have := hfact 5 h5_mem
      change P.m.factorization 5 = k.factorization 5 + 1 at this
      omega
    have hσ5 : σ 1 (5 ^ (2 * P.m.factorization 5)) = 11 * 71 := by
      rw [hm5, sigma_one_pow_four_lt17 h5_prime]; norm_num
    have h71_prime : Nat.Prime 71 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h71_n : 71 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h71_prime (by decide)
        (dvd_trans (by decide : 71 ∣ 11 * 71) (hσ5 ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem))
    have h71_mem : 71 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h71_prime h71_n (by have := P.hp4; omega)
    have h71_ndvd_k : ¬ (71 ∣ k) := by
      intro hd
      have hmem := Nat.mem_primeFactors.mpr ⟨h71_prime, hd, hk_pos.ne'⟩
      have h := hk_sub hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      omega
    have hk71 : k.factorization 71 = 0 := Nat.factorization_eq_zero_of_not_dvd h71_ndvd_k
    have hm71 : P.m.factorization 71 = 1 := by
      have := hfact 71 h71_mem
      change P.m.factorization 71 = k.factorization 71 + 1 at this
      omega
    have hσ71 : σ 1 (71 ^ (2 * P.m.factorization 71)) = 5113 := by
      rw [hm71, sigma_one_pow_two_lt17 h71_prime]; norm_num
    have h5113_prime : Nat.Prime 5113 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h5113_n : 5113 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h5113_prime (by decide)
        (hσ71 ▸ sigma_m_component_dvd_two_mul_lt17 P h71_mem)
    by_cases h5113_p : 5113 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h2557_prime : Nat.Prime 2557 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h2557_n : 2557 ∣ n := by
          have h2557_5114 : 2557 ∣ P.p + 1 := by rw [← h5113_p]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h2557_prime (by decide)
            (dvd_trans (dvd_trans h2557_5114 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h2557_mem : 2557 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h2557_prime h2557_n (by omega)
        exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h2557_mem (by norm_num)
    · have h5113_mem : 5113 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h5113_prime h5113_n h5113_p
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h5113_mem (by norm_num)
  · have hm5 : P.m.factorization 5 = 3 := by
      have := hfact 5 h5_mem
      change P.m.factorization 5 = k.factorization 5 + 1 at this
      omega
    have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 19531 := by
      rw [hm5, sigma_one_pow_six_lt17 h5_prime]; norm_num
    have h19531_prime : Nat.Prime 19531 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h19531_n : 19531 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h19531_prime (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem)
    have h19531_mem : 19531 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h19531_prime h19531_n (by have := P.hp4; omega)
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h19531_mem (by norm_num)
  · have hm5 : P.m.factorization 5 = 4 := by
      have := hfact 5 h5_mem
      change P.m.factorization 5 = k.factorization 5 + 1 at this
      omega
    have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 19 * 31 * 829 := by
      rw [hm5, sigma_one_pow_eight_lt17 h5_prime]; norm_num
    have h19_prime : Nat.Prime 19 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h31_prime : Nat.Prime 31 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h829_prime : Nat.Prime 829 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h19_n : 19 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h19_prime (by decide)
        (dvd_trans (by decide : 19 ∣ 19 * 31 * 829) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem))
    have h31_n : 31 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h31_prime (by decide)
        (dvd_trans (by decide : 31 ∣ 19 * 31 * 829) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem))
    have h829_n : 829 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h829_prime (by decide)
        (dvd_trans (by decide : 829 ∣ 19 * 31 * 829) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem))
    have h3_mem : 3 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
    have h19_mem : 19 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h19_prime h19_n (by have := P.hp4; omega)
    have h31_mem : 31 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h31_prime h31_n (by have := P.hp4; omega)
    have h125_dvd : 5 ^ 3 ∣ k := (h5_prime.pow_dvd_iff_le_factorization hk_pos.ne').mpr (by omega)
    have hk125 : 125 ≤ k := Nat.le_of_dvd hk_pos h125_dvd
    by_cases h829_p : 829 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h83_prime : Nat.Prime 83 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h83_n : 83 ∣ n := by
          have h83_830 : 83 ∣ P.p + 1 := by rw [← h829_p]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h83_prime (by decide)
            (dvd_trans (dvd_trans h83_830 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h83_mem : 83 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h83_prime h83_n (by rw [← h829_p]; decide)
        have hrad : 3 * 5 * 19 * 31 * 83 ≤ radical P.m :=
          rad_ge_prod_five_of_mem_lt17 h3_mem h5_mem h19_mem h31_mem h83_mem
            (by decide) (by decide) (by decide) (by decide)
        have hm_ge : 125 * (3 * 5 * 19 * 31 * 83) ≤ P.m := by
          rw [← hm_eq]
          exact Nat.mul_le_mul hk125 hrad
        calc
          10 ^ 17 ≤ 829 * (125 * (3 * 5 * 19 * 31 * 83)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← h829_p]; exact Nat.mul_le_mul_left 829 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have h829_mem : 829 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h829_prime h829_n h829_p
      have hrad : 3 * 5 * 19 * 31 * 829 ≤ radical P.m :=
        rad_ge_prod_five_of_mem_lt17 h3_mem h5_mem h19_mem h31_mem h829_mem
          (by decide) (by decide) (by decide) (by decide)
      have hm_ge : 125 * (3 * 5 * 19 * 31 * 829) ≤ P.m := by
        rw [← hm_eq]
        exact Nat.mul_le_mul hk125 hrad
      have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
      calc
        10 ^ 17 ≤ 5 * (125 * (3 * 5 * 19 * 31 * 829)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp5 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
  · have hm5 : P.m.factorization 5 = 5 := by
      have := hfact 5 h5_mem
      change P.m.factorization 5 = k.factorization 5 + 1 at this
      omega
    have hσ : σ 1 (5 ^ (2 * P.m.factorization 5)) = 12207031 := by
      rw [hm5, sigma_one_pow_ten_lt17 h5_prime]; norm_num
    have hr_n : 12207031 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_12207031_lt17 (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h5_mem)
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_12207031_lt17 (by norm_num) hr_n

private theorem k_pow_3_forces_n_ge_10e17_lt17 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (h3 : 3 ∣ n) (hk_lt : P.m / radical P.m < 1883)
    (hk_pow : P.m / radical P.m = 3 ^ (P.m / radical P.m).factorization 3) : 10 ^ 17 ≤ n := by
  have hm0 : P.m ≠ 0 := (m_pos_lt17 P).ne'
  obtain ⟨hm_eq, _, _, _, hfact, hk_ge15, _, _, _⟩ := div_radical_m_spec_lt17 hodd hperf P
  set k : ℕ := P.m / radical P.m
  set a : ℕ := k.factorization 3
  have ha_ge3 : 3 ≤ a := by
    by_contra ha_lt3
    have hpow9 : 3 ^ a ≤ 3 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
    have hle9 : k ≤ 9 := hk_pow ▸ hpow9
    omega
  have ha_le6 : a ≤ 6 := by
    by_contra ha_gt6
    have h7_le : 7 ≤ a := by omega
    have hpow : 3 ^ 7 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) h7_le
    have hk_val : k = 3 ^ a := hk_pow
    have h2187 : (3 : ℕ) ^ 7 = 2187 := by norm_num
    omega
  have h3_mem : 3 ∈ P.m.primeFactors :=
    odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P Nat.prime_three h3 (by have := P.hp4; omega)
  have hωn6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have hω_eq : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
  have hωm5 : 5 ≤ omega P.m := by omega
  have ha_cases : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
  rcases ha_cases with ha3 | ha4 | ha5 | ha6
  · have hk27 : k = 27 := by rw [hk_pow, ha3]; norm_num
    have hm3 : P.m.factorization 3 = 4 := by
      have := hfact 3 h3_mem
      change P.m.factorization 3 = a + 1 at this
      omega
    have hσ3 : σ 1 (3 ^ (2 * P.m.factorization 3)) = 13 * 757 := by
      rw [hm3, sigma_one_pow_eight_lt17 Nat.prime_three]; norm_num
    have h13_prime : Nat.Prime 13 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h757_prime : Nat.Prime 757 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h13_n : 13 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h13_prime (by decide)
        (dvd_trans (by decide : 13 ∣ 13 * 757) (hσ3 ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    have h757_n : 757 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h757_prime (by decide)
        (dvd_trans (by decide : 757 ∣ 13 * 757) (hσ3 ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    by_cases h757_p : 757 = P.p
    · by_cases hα5 : 5 ≤ P.α
      · exact alpha_ge_five_forces_n_ge_10e17_lt17 hodd hperf P hα5
      · have hα1 : P.α = 1 := by have := P.hα4; omega
        have hp1_dvd : P.p + 1 ∣ σ 1 (P.p ^ P.α) :=
          one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime (Nat.odd_iff.mpr (by omega))
        have h379_prime : Nat.Prime 379 := prime_of_mem_small_primes_b3_lt17 (by decide)
        have h379_n : 379 ∣ n := by
          have h379_758 : 379 ∣ P.p + 1 := by rw [← h757_p]; decide
          exact odd_prime_dvd_n_of_dvd_two_mul_lt17 h379_prime (by decide)
            (dvd_trans (dvd_trans h379_758 hp1_dvd) (sigma_p_dvd_two_mul_lt17 P))
        have h13_mem : 13 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h13_prime h13_n (by omega)
        have h379_mem : 379 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h379_prime h379_n (by omega)
        set S : Finset ℕ := {3, 13, 379}
        have hS_sub : S ⊆ P.m.primeFactors := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hS_card : S.card = 3 := by decide
        have hS_prod : ∏ x ∈ S, x = 14781 := by decide
        have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
          (by simp only [S, Finset.mem_insert, true_or])
        rw [hS_prod] at hrad
        have hm_ge : 27 * (35 * 14781) ≤ P.m := by
          rw [← hm_eq, hk27]
          exact Nat.mul_le_mul_left 27 hrad
        calc
          10 ^ 17 ≤ 757 * (27 * (35 * 14781)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← h757_p]; exact Nat.mul_le_mul_left 757 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have h757_mem : 757 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h757_prime h757_n h757_p
      have h757_ndvd_k : ¬ (757 ∣ k) := by rw [hk27]; decide
      have hk757 : k.factorization 757 = 0 := Nat.factorization_eq_zero_of_not_dvd h757_ndvd_k
      have hm757 : P.m.factorization 757 = 1 := by
        have := hfact 757 h757_mem
        change P.m.factorization 757 = k.factorization 757 + 1 at this
        omega
      have hσ757 : σ 1 (757 ^ (2 * P.m.factorization 757)) = 3 * 13 * 14713 := by
        rw [hm757, sigma_one_pow_two_lt17 h757_prime]; norm_num
      have h14713_prime : Nat.Prime 14713 := prime_of_mem_small_primes_b3_lt17 (by decide)
      have h14713_n : 14713 ∣ n :=
        odd_prime_dvd_n_of_dvd_two_mul_lt17 h14713_prime (by decide)
          (dvd_trans (by decide : 14713 ∣ 3 * 13 * 14713)
            (hσ757 ▸ sigma_m_component_dvd_two_mul_lt17 P h757_mem))
      by_cases h14713_p : 14713 = P.p
      · have h13_mem : 13 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h13_prime h13_n (by omega)
        set S : Finset ℕ := {3, 13, 757}
        have hS_sub : S ⊆ P.m.primeFactors := by
          intro x hx
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hS_card : S.card = 3 := by decide
        have hS_prod : ∏ x ∈ S, x = 29523 := by decide
        have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
          (by simp only [S, Finset.mem_insert, true_or])
        rw [hS_prod] at hrad
        have hm_ge : 27 * (35 * 29523) ≤ P.m := by
          rw [← hm_eq, hk27]
          exact Nat.mul_le_mul_left 27 hrad
        calc
          10 ^ 17 ≤ 14713 * (27 * (35 * 29523)) ^ 2 := by norm_num
          _ ≤ P.p * P.m ^ 2 := by
            rw [← h14713_p]; exact Nat.mul_le_mul_left 14713 (Nat.pow_le_pow_left hm_ge 2)
          _ ≤ n := euler_mul_m_sq_le_n_lt17 P
      · have h14713_mem : 14713 ∈ P.m.primeFactors :=
          odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h14713_prime h14713_n h14713_p
        exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h14713_mem (by norm_num)
  · have hm3 : P.m.factorization 3 = 5 := by
      have := hfact 3 h3_mem
      change P.m.factorization 3 = a + 1 at this
      omega
    have hσ : σ 1 (3 ^ (2 * P.m.factorization 3)) = 23 * 3851 := by
      rw [hm3, sigma_one_pow_ten_lt17 Nat.prime_three]; norm_num
    have h3851_prime : Nat.Prime 3851 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h3851_n : 3851 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h3851_prime (by decide)
        (dvd_trans (by decide : 3851 ∣ 23 * 3851) (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    have h3851_mem : 3851 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h3851_prime h3851_n (by have := P.hp4; omega)
    exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h3851_mem (by norm_num)
  · have hm3 : P.m.factorization 3 = 6 := by
      have := hfact 3 h3_mem
      change P.m.factorization 3 = a + 1 at this
      omega
    have hσ : σ 1 (3 ^ (2 * P.m.factorization 3)) = 797161 := by
      rw [hm3, sigma_one_pow_twelve_lt17 Nat.prime_three]; norm_num
    have hr_n : 797161 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 wp_797161_lt17 (by decide)
        (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem)
    exact large_prime_dvd_n_forces_n_ge_10e17_lt17 hodd hperf P wp_797161_lt17 (by norm_num) hr_n
  · have hk729 : k = 729 := by rw [hk_pow, ha6]; norm_num
    have hm3 : P.m.factorization 3 = 7 := by
      have := hfact 3 h3_mem
      change P.m.factorization 3 = a + 1 at this
      omega
    have hσ : σ 1 (3 ^ (2 * P.m.factorization 3)) = 11 ^ 2 * 13 * 4561 := by
      rw [hm3, sigma_one_pow_fourteen_lt17 Nat.prime_three]; norm_num
    have h11_prime : Nat.Prime 11 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h13_prime : Nat.Prime 13 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h4561_prime : Nat.Prime 4561 := prime_of_mem_small_primes_b3_lt17 (by decide)
    have h11_n : 11 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h11_prime (by decide)
        (dvd_trans (by decide : 11 ∣ 11 ^ 2 * 13 * 4561)
          (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    have h13_n : 13 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h13_prime (by decide)
        (dvd_trans (by decide : 13 ∣ 11 ^ 2 * 13 * 4561)
          (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    have h4561_n : 4561 ∣ n :=
      odd_prime_dvd_n_of_dvd_two_mul_lt17 h4561_prime (by decide)
        (dvd_trans (by decide : 4561 ∣ 11 ^ 2 * 13 * 4561)
          (hσ ▸ sigma_m_component_dvd_two_mul_lt17 P h3_mem))
    have h11_mem : 11 ∈ P.m.primeFactors :=
      odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h11_prime h11_n (by have := P.hp4; omega)
    by_cases h4561_p : 4561 = P.p
    · have h13_mem : 13 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h13_prime h13_n (by omega)
      set S : Finset ℕ := {3, 11, 13}
      have hS_sub : S ⊆ P.m.primeFactors := by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hS_card : S.card = 3 := by decide
      have hS_prod : ∏ x ∈ S, x = 429 := by decide
      have hrad := rad_ge_mul_thirtyfive_of_three_mem_lt17 hodd P hωm5 hS_sub hS_card
        (by simp only [S, Finset.mem_insert, true_or])
      rw [hS_prod] at hrad
      have hm_ge : 729 * (35 * 429) ≤ P.m := by
        rw [← hm_eq, hk729]
        exact Nat.mul_le_mul_left 729 hrad
      calc
        10 ^ 17 ≤ 4561 * (729 * (35 * 429)) ^ 2 := by norm_num
        _ ≤ P.p * P.m ^ 2 := by
          rw [← h4561_p]; exact Nat.mul_le_mul_left 4561 (Nat.pow_le_pow_left hm_ge 2)
        _ ≤ n := euler_mul_m_sq_le_n_lt17 P
    · have h4561_mem : 4561 ∈ P.m.primeFactors :=
        odd_prime_mem_m_primeFactors_of_dvd_n_ne_p_lt17 P h4561_prime h4561_n h4561_p
      exact large_prime_in_m_forces_n_ge_10e17_lt17 hodd hperf P h4561_mem (by norm_num)

/-- **[Bloc 3 — Borne inférieure `10 ^ 17 ≤ n` (`GoalNoOddPerfectBelowStmt (10 ^ 17)`)]** :
Aucun nombre parfait impair n'est strictement inférieur à `10 ^ 17`. -/
theorem no_odd_perfect_below_10_pow_17 : GoalNoOddPerfectBelowStmt (10 ^ 17) := by
  intro n hlt hodd hperf
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hge : 10 ^ 17 ≤ n := by
    by_cases h3 : 3 ∣ n
    · obtain ⟨hm_eq, hk_pos, hk_odd, hk_dvd_n, _, hk_ge15, _, _, _⟩ :=
        div_radical_m_spec_lt17 hodd hperf P
      set k : ℕ := P.m / radical P.m
      by_cases hk1883 : 1883 ≤ k
      · rcases radical_m_ge_branches_lt17 hodd hperf P with
          ⟨_, _, _, hp5, _, hrad⟩ | ⟨_, _, _, hp17, _, hrad⟩ | ⟨_, _, _, hp29, _, hrad⟩ |
          ⟨_, _, _, hp13, _, hrad⟩ | ⟨_, _, hp17, _, hrad⟩ | ⟨_, _, hp29, _, hrad⟩ |
          ⟨h3', _, _⟩
        · have hm_ge : 1883 * 138567 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 5 * (1883 * 138567) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp5]; exact Nat.mul_le_mul_left 5 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · have hm_ge : 1883 * 40755 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 17 * (1883 * 40755) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · have hm_ge : 1883 * 36465 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 29 * (1883 * 36465) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · have hm_ge : 1883 * 74613 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 13 * (1883 * 74613) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp13]; exact Nat.mul_le_mul_left 13 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · have hm_ge : 1883 * 57057 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 17 * (1883 * 57057) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := by rw [hp17]; exact Nat.mul_le_mul_left 17 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · have hm_ge : 1883 * 51051 ≤ P.m := by
            rw [← hm_eq]; exact Nat.mul_le_mul hk1883 hrad
          calc
            10 ^ 17 ≤ 29 * (1883 * 51051) ^ 2 := by norm_num
            _ ≤ P.p * P.m ^ 2 := Nat.mul_le_mul hp29 (Nat.pow_le_pow_left hm_ge 2)
            _ ≤ n := euler_mul_m_sq_le_n_lt17 P
        · exact absurd h3 h3'
      · have hk_lt : k < 1883 := by omega
        by_cases hnonf : ∃ q ∈ k.primeFactors, q ∉ ({3, 5, 7, 11, 13} : Finset ℕ)
        · obtain ⟨q, hq_mem, hq_not⟩ := hnonf
          have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
          have hq_dvd := Nat.dvd_of_mem_primeFactors hq_mem
          have hq_odd := odd_of_dvd_odd_lt17 hk_odd hq_dvd
          have hq17 : 17 ≤ q := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_not
            have := hq_prime.two_le; have := Nat.odd_iff.mp hq_odd
            have hne9 : q ≠ 9 := fun h ↦ by rw [h] at hq_prime; exact absurd hq_prime (by decide)
            have hne15 : q ≠ 15 := fun h ↦ by rw [h] at hq_prime; exact absurd hq_prime (by decide)
            omega
          exact non_friable_q_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt hq_mem hq17
        · push Not at hnonf
          by_cases h13 : 13 ∣ k
          · exact k_dvd_13_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt h13
          · by_cases h11 : 11 ∣ k
            · exact k_dvd_11_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt h11
            · by_cases h7 : 7 ∣ k
              · exact k_dvd_7_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt h7
              · by_cases h5 : 5 ∣ k
                · have hk_sub35 : k.primeFactors ⊆ {3, 5} := by
                    intro q hq
                    have hq_mem := hnonf q hq
                    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
                    rcases hq_mem with rfl | rfl | rfl | rfl | rfl
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd hq_dvd h7
                    · exact absurd hq_dvd h11
                    · exact absurd hq_dvd h13
                  exact k_dvd_5_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt hk_sub35 h5
                · have hk_sub3 : k.primeFactors ⊆ {3} := by
                    intro q hq
                    have hq_mem := hnonf q hq
                    have hq_dvd := Nat.dvd_of_mem_primeFactors hq
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem ⊢
                    rcases hq_mem with rfl | rfl | rfl | rfl | rfl
                    · rfl
                    · exact absurd hq_dvd h5
                    · exact absurd hq_dvd h7
                    · exact absurd hq_dvd h11
                    · exact absurd hq_dvd h13
                  have hk_pf : k.primeFactors = {3} := by
                    apply Finset.Subset.antisymm hk_sub3
                    intro q hq
                    rw [Finset.mem_singleton] at hq; subst hq
                    have hne1 : k ≠ 1 := by omega
                    obtain ⟨q', hq'_prime, hq'_dvd⟩ := Nat.exists_prime_and_dvd hne1
                    have hq'_mem : q' ∈ k.primeFactors :=
                      Nat.mem_primeFactors.mpr ⟨hq'_prime, hq'_dvd, hk_pos.ne'⟩
                    have hq'_eq3 : q' = 3 := Finset.mem_singleton.mp (hk_sub3 hq'_mem)
                    rwa [← hq'_eq3]
                  have hk_pow : k = 3 ^ (k.factorization 3) := by
                    have hself := Nat.prod_factorization_pow_eq_self hk_pos.ne'
                    rw [Finsupp.prod, Nat.support_factorization, hk_pf, Finset.prod_singleton] at hself
                    exact hself.symm
                  exact k_pow_3_forces_n_ge_10e17_lt17 hodd hperf P h3 hk_lt hk_pow
    · exact not_three_dvd_forces_n_ge_10e17_lt17 hodd hperf P h3
  exact absurd hlt (not_lt_of_ge hge)

/-! ### Bloc 4 — Décharge `GoalNoOddPerfectBelow (10 ^ 17)` et filtre anti-*spoof* -/

instance instGoalNoOddPerfectBelow_10_pow_17 : GoalNoOddPerfectBelow (10 ^ 17) :=
  ⟨no_odd_perfect_below_10_pow_17⟩

/-- **[Bloc 4 — Filtre anti-*spoof* sur `descartesSpoof`]** :
Le *spoof* de Descartes `198585576189 = 3² · 7² · 11² · 13² · 22021¹` est rejeté par la
non-primalité de `22021`, la non-perfection, `57057 < 984555`, `819 < 1136867` et
`198585576189 < 10 ^ 17`. -/
theorem descartesSpoof_tight_lower_bound_filter :
    (spoofValue descartesSpoof).natAbs = 198585576189 ∧
    ¬ Nat.Prime 22021 ∧
    ¬ Nat.Perfect (spoofValue descartesSpoof).natAbs ∧
    omega (spoofValue descartesSpoof).natAbs = 6 ∧
    57057 < 984555 ∧
    819 < 1136867 ∧
    (spoofValue descartesSpoof).natAbs < 10 ^ 17 := by
  obtain ⟨hval, hnp22021, hnp_perf, _, hω, _⟩ := descartesSpoof_kuhnel_and_lower_bound_filter
  refine ⟨hval, hnp22021, hnp_perf, hω, by norm_num, by norm_num, ?_⟩
  rw [hval]
  norm_num

end Strategy.Proofs
