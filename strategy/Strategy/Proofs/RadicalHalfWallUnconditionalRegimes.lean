module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Assumptions.Helpers
public import Assumptions.OddPerfect
public import Strategy.CanonicalForm
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.RadicalRegimeCore
public import Strategy.Proofs.BigOmegaLinearBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Track 4 — Unconditional Exact Tier C (`(radical n) ^ 2 < n`) Structural Atlas & Product Pinch

Proves seven 100% unconditional theorems characterizing the exact `1/2` radical wall
(`(radical n) ^ 2 < n`, Tier C) and closing infinite structural regimes in pure `ℕ` (plus
the `ℝ` logarithmic product pinch destroying all polylogarithmic-`p` Tier C adversaries):

1. **`odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp`**:
   For ANY odd composite `2 * e + 1 ≥ 15` (`p ∣ σ(q ^ (2 * e))`), `(radical n) ^ 2 < n`
   unconditionally, via the zero-cyclotomic geometric-sum factorization
   `σ(q^(2e)) = (∑_{i < b} q^i) * (∑_{j < r₀} q^(j*b))`.
2. **`odd_perfect_radical_sq_of_euler_gen_exp_four`**:
   For `e = 4` (`2 * e + 1 = 9`), `(radical n) ^ 2 < 2 * n` unconditionally, and strictly
   `(radical n) ^ 2 < n` whenever ANY second prime `r ≠ q` has `2 ≤ m.factorization r`,
   whenever `15 ≤ omega n` (via `BigOmegaLinearBounds` `51/19`), or under explicit
   `OchemRaoUpdatedLowerBoundStmt`.
3. **`odd_perfect_radical_sq_lt_self_of_e2_f_ge_two`**:
   For `α = 1, e = 2, q ^ 2 ∣ (p + 1) / 2`, `(radical n) ^ 2 < n` unconditionally.
4. **`odd_perfect_radical_sq_lt_self_of_non_dominant_sqfree_part`**:
   `p ^ 3 * M₁ ^ 2 < n → (radical n) ^ 2 < n` unconditionally (three-term log budget).
5. **`odd_perfect_radical_sq_lt_self_of_high_omega`** &
   **`odd_perfect_not_three_dvd_radical_sq_lt_self_of_high_omega`**:
   High-`ω` exact Tier C from `BigOmegaLinearBounds` (`51/19` and `78/29` when `¬ (3 ∣ n)`).
6. **`odd_perfect_tier_C_product_pinch`**:
   If `n ≤ (radical n) ^ 2`, then `α = 1`, `n ≤ p ^ 2 * P₁(m) ^ (2 * ω(m))`,
   `n.minFac ^ (13 * ω(m)) ≤ p ^ 19 * n.minFac ^ 64`,
   `13 * ω(m) ≤ 19 * log p / log p₁ + 64`,
   `log n ≤ 2 * log p + ((38 / 13) * log p / log p₁ + 128 / 13) * log P₁(m)`,
   and when `p = P₁(n)`, `√((13 / 38) * log n * log p₁) ≤ log p + 3 * log p₁`.
7. **`no_odd_perfect_euler_prime_eq_phi3_and_two_sq_sub_one`**:
   4-line unconditional kill of the tightest `e_q = 1` Pell stratum
   `p = q ^ 2 + q + 1 ∧ p + 1 = 2 * v ^ 2`.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero new global `instance` (`IMP-06`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Core Pure-`ℕ` Helpers (`radical`, `K = m / rad(m)`, `bigOmega`, `P₁`, Geometric Sums) -/

private theorem m_pos_of_euler {n p α m : ℕ} (hperf : Nat.Perfect n) (hn : n = p ^ α * m ^ 2) :
    0 < m := by
  have hn_pos : 0 < n := hperf.2
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_pow (by decide), mul_zero] at hn; omega
  · exact hm

private theorem odd_of_dvd_odd_hw {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem one_lt_of_perfect_hw {n : ℕ} (hperf : Nat.Perfect n) : 1 < n := by
  have hpos : 0 < n := hperf.2
  by_contra hle
  have hn1 : n = 1 := by omega
  subst hn1
  have hσ := (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf
  simp only [Nat.divisors_one, Finset.sum_singleton, mul_one] at hσ
  omega

private theorem euler_primeFactors_omega_radical {n p α m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : 1 ≤ α) (hn : n = p ^ α * m ^ 2) :
    n.primeFactors = insert p m.primeFactors ∧
    p ∉ m.primeFactors ∧
    omega n = omega m + 1 ∧
    radical n = p * radical m := by
  have hm_pos : 0 < m := m_pos_of_euler hperf hn
  have hpf : n.primeFactors = insert p m.primeFactors := by
    rw [hn, Nat.primeFactors_mul (pow_ne_zero α hp.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
      Nat.primeFactors_prime_pow (by omega) hp, Nat.primeFactors_pow m (by decide),
      Finset.singleton_union]
  have hp_not_mem : p ∉ m.primeFactors := by
    intro hmem
    exact hp.not_dvd_one
      (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors hmem))
  have hom : omega n = omega m + 1 := by
    unfold omega
    rw [hpf, Finset.card_insert_of_notMem hp_not_mem]
  have hrad : radical n = p * radical m := by
    unfold radical
    rw [hpf, Finset.prod_insert hp_not_mem]
  exact ⟨hpf, hp_not_mem, hom, hrad⟩

private theorem radical_sq_lt_self_of_alpha_ge_five {n p α m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα5 : 5 ≤ α) (hn : n = p ^ α * m ^ 2) :
    (radical n) ^ 2 < n := by
  have hm_pos : 0 < m := m_pos_of_euler hperf hn
  have hrad_eq : radical n = p * radical m :=
    (euler_primeFactors_omega_radical hperf hp hcop (by omega) hn).2.2.2
  have hrad_le_m : radical m ≤ m := Nat.le_of_dvd hm_pos (radical_dvd_self hm_pos.ne').1
  have hp2_lt : p ^ 2 < p ^ α := by
    calc
      p ^ 2 < p ^ 5 := Nat.pow_lt_pow_right hp.one_lt (by decide)
      _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα5
  calc
    (radical n) ^ 2 = p ^ 2 * (radical m) ^ 2 := by rw [hrad_eq]; ring
    _ ≤ p ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le_m 2)
    _ < p ^ α * m ^ 2 := Nat.mul_lt_mul_of_pos_right hp2_lt (pow_pos hm_pos 2)
    _ = n := hn.symm

private theorem K_sq_mul_rad_sq_eq_of_alpha_one {n p m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    let K := m / radical m
    0 < K ∧ K * radical m = m ∧ K ^ 2 * (radical n) ^ 2 = p * n := by
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  obtain ⟨hrad_dvd, _⟩ := radical_dvd_self hm_pos.ne'
  set K := m / radical m
  have hKm : K * radical m = m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpK
    · rw [h0, zero_mul] at hKm; omega
    · exact hpK
  have hrad_eq : radical n = p * radical m :=
    (euler_primeFactors_omega_radical hperf hp hcop le_rfl hn1).2.2.2
  refine ⟨hK_pos, hKm, ?_⟩
  calc
    K ^ 2 * (radical n) ^ 2 = p * (p * (K * radical m) ^ 2) := by rw [hrad_eq]; ring
    _ = p * (p * m ^ 2) := by rw [hKm]
    _ = p * n := by rw [← hn]

private theorem radical_sq_lt_mul_of_p_lt_mul_K_sq {n p m c : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hlt : p < c * (m / radical m) ^ 2) :
    (radical n) ^ 2 < c * n := by
  obtain ⟨hK_pos, _, hid⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
  have hmul : (m / radical m) ^ 2 * (radical n) ^ 2 < (m / radical m) ^ 2 * (c * n) := by
    calc
      (m / radical m) ^ 2 * (radical n) ^ 2 = p * n := hid
      _ < (c * (m / radical m) ^ 2) * n := Nat.mul_lt_mul_of_pos_right hlt hperf.2
      _ = (m / radical m) ^ 2 * (c * n) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem radical_sq_lt_self_of_p_lt_K_sq {n p m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hlt : p < (m / radical m) ^ 2) :
    (radical n) ^ 2 < n := by
  simpa only [one_mul] using
    radical_sq_lt_mul_of_p_lt_mul_K_sq (c := 1) hperf hp hcop hn (by simpa only [one_mul] using hlt)

private theorem prime_pow_pred_dvd_K {m q : ℕ} (hm0 : m ≠ 0) (hq_mem : q ∈ m.primeFactors) :
    q ^ (m.factorization q - 1) ∣ m / radical m := by
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm0
  set K := m / radical m
  have hKm : K * radical m = m := Nat.div_mul_cancel hrad_dvd
  have hK_pos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | hpK
    · rw [h0, zero_mul] at hKm; omega
    · exact hpK
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hrad_fact : (radical m).factorization q = 1 := by
    unfold radical
    rw [Nat.factorization_prod_apply fun r hr ↦ (Nat.prime_of_mem_primeFactors hr).ne_zero]
    have hsum : ∑ r ∈ m.primeFactors, r.factorization q =
        ∑ r ∈ m.primeFactors, if q = r then 1 else 0 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [(Nat.prime_of_mem_primeFactors hr).factorization, Finsupp.single_apply]
    rw [hsum, Finset.sum_ite_eq]
    simp only [hq_mem, ↓reduceIte]
  have hK_fact : K.factorization q = m.factorization q - 1 := by
    have hmul : (K * radical m).factorization q = K.factorization q + (radical m).factorization q := by
      rw [Nat.factorization_mul hK_pos.ne' hrad_pos.ne', add_apply]
    rw [hKm, hrad_fact] at hmul
    omega
  exact (hq_p.pow_dvd_iff_le_factorization hK_pos.ne').mpr (by omega)

private theorem geom_sum_mul_eq (q b : ℕ) :
    ∀ r : ℕ, ∑ k ∈ range (r * b), q ^ k =
      (∑ i ∈ range b, q ^ i) * (∑ j ∈ range r, q ^ (j * b))
  | 0 => by simp
  | r + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, geom_sum_mul_eq q b r, Finset.sum_range_succ, mul_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_add, mul_comm]

private theorem bigOmega_mul_hw {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private theorem bigOmega_prime_pow_hw {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prod_primes_hw {S : Finset ℕ} (hpr : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q) = S.card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty]
    unfold bigOmega
    simp only [Nat.primeFactorsList_one, List.length_nil]
  | insert a S ha ih =>
    have ha_p : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hS_p : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    have hS_ne : (∏ q ∈ S, q) ≠ 0 := (Finset.prod_pos fun q hq ↦ (hS_p q hq).pos).ne'
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      bigOmega_mul_hw ha_p.ne_zero hS_ne,
      show bigOmega a = 1 from by simpa only [pow_one] using bigOmega_prime_pow_hw ha_p 1,
      ih hS_p, add_comm]

private theorem bigOmega_eq_sum_factorization_hw {m : ℕ} (hm : m ≠ 0) :
    bigOmega m = ∑ q ∈ m.primeFactors, m.factorization q := by
  have hprod : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hm
  conv_lhs => rw [← hprod]
  have hgo : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) →
      bigOmega (∏ q ∈ S, q ^ m.factorization q) = ∑ q ∈ S, m.factorization q := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, Finset.sum_empty]
      unfold bigOmega
      simp only [Nat.primeFactorsList_one, List.length_nil]
    | insert a S ha ih =>
      intro hpr
      have ha_p : a.Prime := hpr a (Finset.mem_insert_self a S)
      have hS_p : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
      have hS_ne : (∏ q ∈ S, q ^ m.factorization q) ≠ 0 :=
        (Finset.prod_pos fun q hq ↦ pow_pos (hS_p q hq).pos _).ne'
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        bigOmega_mul_hw (pow_pos ha_p.pos _).ne' hS_ne,
        bigOmega_prime_pow_hw ha_p, ih hS_p]
  exact hgo m.primeFactors fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem bigOmega_alpha_one_identity {n p m : ℕ} (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2) :
    bigOmega n + 1 = 2 * omega n + 2 * bigOmega (m / radical m) ∧
    bigOmega m = bigOmega (m / radical m) + omega m := by
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  obtain ⟨hrad_dvd, hrad_pos⟩ := radical_dvd_self hm_pos.ne'
  obtain ⟨hK_pos, hKm, _⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
  have hom : omega n = omega m + 1 :=
    (euler_primeFactors_omega_radical hperf hp hcop le_rfl hn1).2.2.1
  have hbo_rad : bigOmega (radical m) = omega m := by
    unfold radical omega
    exact bigOmega_prod_primes_hw fun q hq ↦ Nat.prime_of_mem_primeFactors hq
  have hbo_m : bigOmega m = bigOmega (m / radical m) + omega m := by
    conv_lhs => rw [← hKm]
    rw [bigOmega_mul_hw hK_pos.ne' hrad_pos.ne', hbo_rad]
  have hbo_n : bigOmega n = 1 + 2 * bigOmega m := by
    rw [hn, bigOmega_mul_hw hp.ne_zero (pow_ne_zero 2 hm_pos.ne'),
      show bigOmega p = 1 from by simpa only [pow_one] using bigOmega_prime_pow_hw hp 1,
      sq, bigOmega_mul_hw hm_pos.ne' hm_pos.ne']
    ring
  exact ⟨by omega, hbo_m⟩

private theorem pow_length_le_prod_hw {c : ℕ} :
    ∀ L : List ℕ, (∀ r ∈ L, c ≤ r) → c ^ L.length ≤ L.prod
  | [], _ => by simp
  | r :: rest, h => by
    simp only [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h r List.mem_cons_self)
      (pow_length_le_prod_hw rest fun x hx ↦ h x (List.mem_cons_of_mem r hx))

private theorem minFac_pow_bigOmega_le_of_dvd {n K : ℕ} (hK0 : K ≠ 0) (hKn : K ∣ n) :
    n.minFac ^ bigOmega K ≤ K := by
  unfold bigOmega
  have hle : ∀ r ∈ K.primeFactorsList, n.minFac ≤ r := by
    intro r hr
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactorsList hr
    have hr_dvd : r ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactorsList hr) hKn
    exact Nat.minFac_le_of_dvd hr_p.two_le hr_dvd
  calc
    n.minFac ^ K.primeFactorsList.length ≤ K.primeFactorsList.prod :=
      pow_length_le_prod_hw K.primeFactorsList hle
    _ = K := Nat.prod_primeFactorsList hK0

private theorem le_nthLargestPrimeFactor_one_hw {m q : ℕ} (hq : q ∈ m.primeFactors) :
    q ≤ nthLargestPrimeFactor m 1 := by
  have hne : m.primeFactors.Nonempty := ⟨q, hq⟩
  unfold nthLargestPrimeFactor
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
  cases hL : m.primeFactors.sort (· ≥ ·) with
  | nil =>
    have hlen := Finset.length_sort (s := m.primeFactors) (r := (· ≥ ·))
    rw [hL, List.length_nil] at hlen
    exact absurd hlen.symm hne.card_pos.ne'
  | cons a rest =>
    simp only [List.getD_cons_zero]
    have hmem : q ∈ a :: rest := by
      rw [← hL]
      exact (Finset.mem_sort (s := m.primeFactors) (r := (· ≥ ·))).mpr hq
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact le_rfl
    · have hpair : (a :: rest).Pairwise (· ≥ ·) := by
        rw [← hL]
        exact Finset.pairwise_sort m.primeFactors (· ≥ ·)
      exact (List.pairwise_cons.mp hpair).1 q hrest

/-! ### Block 2 — Theorem 1: Unconditional Exact Tier C for ALL Odd Composite `2 * e + 1 ≥ 15` -/

/-- **[Blueprint #4.1 — Unconditional Exact Tier C for ALL Composite `2 * e + 1 ≥ 15` in `H1`]**
Uses the zero-cyclotomic geometric-sum factorization
`σ(q^(2e)) = (∑_{i < b} q^i) * (∑_{j < r₀} q^(j * b))` (`r₀ = (2e + 1).minFac ≥ 3`,
`b = (2e + 1) / r₀ ≥ 5`): both factors are strictly `< q ^ (2e - 2) ≤ (m / rad(m)) ^ 2`,
forcing `p < K ^ 2` and hence `(radical n) ^ 2 < n` unconditionally! -/
theorem odd_perfect_radical_sq_lt_self_of_composite_euler_gen_exp
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (p m q : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors)
    (hp_dvd : p ∣ σ 1 (q ^ (2 * m.factorization q)))
    (hcomp : ¬ (2 * m.factorization q + 1).Prime)
    (h15 : 15 ≤ 2 * m.factorization q + 1) :
    (radical n) ^ 2 < n := by
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) p
  have hq_odd : Odd q := odd_of_dvd_odd_hw hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  set e : ℕ := m.factorization q
  set M : ℕ := 2 * e + 1
  set r₀ : ℕ := M.minFac
  set b : ℕ := M / r₀
  have hr₀_p : r₀.Prime := Nat.minFac_prime (by omega)
  have hr₀_dvd : r₀ ∣ M := Nat.minFac_dvd M
  have hrb : r₀ * b = M := Nat.mul_div_cancel' hr₀_dvd
  have hM_odd : Odd M := ⟨e, by omega⟩
  have hr₀_odd : Odd r₀ := odd_of_dvd_odd_hw hM_odd hr₀_dvd
  have hr₀_ge3 : 3 ≤ r₀ := by have := hr₀_p.two_le; have := Nat.odd_iff.mp hr₀_odd; omega
  have hr₀_sq_le : r₀ ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hcomp
  have hr₀_le_b : r₀ ≤ b := by
    have : r₀ * r₀ ≤ r₀ * b := by rw [← sq, hrb]; exact hr₀_sq_le
    exact Nat.le_of_mul_le_mul_left this hr₀_p.pos
  have hb_odd : Odd b := odd_of_dvd_odd_hw hM_odd ⟨r₀, by rw [← hrb, mul_comm]⟩
  have hb_ge5 : 5 ≤ b := by
    have hb_m2 := Nat.odd_iff.mp hb_odd
    by_contra hlt5
    have hb3 : b = 3 := by omega
    have hr3 : r₀ = 3 := by omega
    have hM9 : M = 9 := by rw [← hrb, hr3, hb3]
    omega
  set A : ℕ := ∑ i ∈ range b, q ^ i
  set B : ℕ := ∑ j ∈ range r₀, q ^ (j * b)
  have hσ_eq : σ 1 (q ^ (2 * e)) = A * B := by
    rw [sigma_one_prime_pow hq_p, show 2 * e + 1 = r₀ * b from hrb.symm]
    exact geom_sum_mul_eq q b r₀
  have hA_pos : 0 < A :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq_p.pos i) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hB_pos : 0 < B :=
    Finset.sum_pos (fun j _ ↦ pow_pos hq_p.pos (j * b)) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hA_lt : A < q ^ (2 * e - 2) := by
    have hgeom : 1 + (q - 1) * A = q ^ b := by
      have h := one_add_pred_mul_geom_sum hq_p.one_le (b - 1)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)] at h
    have hA_lt_qb : A < q ^ b := by
      have : 2 * A ≤ (q - 1) * A := Nat.mul_le_mul_right A (by omega)
      omega
    exact lt_of_lt_of_le hA_lt_qb (Nat.pow_le_pow_right hq_p.pos (by
      have : 3 * b ≤ r₀ * b := Nat.mul_le_mul_right b hr₀_ge3
      omega))
  have hB_lt : B < q ^ (2 * e - 2) := by
    have hqb_ge2 : 2 ≤ q ^ b := by
      calc
        2 ≤ 3 := by decide
        _ ≤ q := hq3
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ b := Nat.pow_le_pow_right hq_p.pos (by omega)
    have hB_eq : B = ∑ j ∈ range r₀, (q ^ b) ^ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm b j]
    have hgeom := one_add_pred_mul_geom_sum (by omega : 1 ≤ q ^ b) (r₀ - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ r₀), ← hB_eq] at hgeom
    have hr_split : (r₀ - 1) * b + b = r₀ * b := by
      rw [← add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ r₀)]
    have hB_lt_2 : B < 2 * q ^ ((r₀ - 1) * b) := by
      have hmul : (q ^ b - 1) * B < (q ^ b - 1) * (2 * q ^ ((r₀ - 1) * b)) := by
        have hqb_le : q ^ b ≤ 2 * (q ^ b - 1) := by omega
        have hpow_split : (q ^ b) ^ r₀ = q ^ b * q ^ ((r₀ - 1) * b) := by
          rw [← pow_mul, mul_comm b r₀, ← hr_split, pow_add, mul_comm]
        calc
          (q ^ b - 1) * B < (q ^ b) ^ r₀ := by omega
          _ = q ^ b * q ^ ((r₀ - 1) * b) := hpow_split
          _ ≤ (2 * (q ^ b - 1)) * q ^ ((r₀ - 1) * b) := Nat.mul_le_mul_right _ hqb_le
          _ = (q ^ b - 1) * (2 * q ^ ((r₀ - 1) * b)) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hexp : (r₀ - 1) * b ≤ 2 * e - 4 := by
      have : (r₀ - 1) * b + b = M := hr_split.trans hrb
      omega
    have hq2_gt2 : 2 < q ^ 2 := by
      have : 9 ≤ q ^ 2 := by
        calc
          9 = 3 ^ 2 := by decide
          _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      omega
    calc
      B < 2 * q ^ ((r₀ - 1) * b) := hB_lt_2
      _ ≤ 2 * q ^ (2 * e - 4) := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hq_p.pos hexp)
      _ < q ^ 2 * q ^ (2 * e - 4) := Nat.mul_lt_mul_of_pos_right hq2_gt2 (pow_pos hq_p.pos _)
      _ = q ^ (2 + (2 * e - 4)) := (pow_add q 2 (2 * e - 4)).symm
      _ = q ^ (2 * e - 2) := by congr 1; omega
  have hp_lt_q : p < q ^ (2 * e - 2) := by
    rw [hσ_eq] at hp_dvd
    rcases hp.dvd_mul.mp hp_dvd with hpA | hpB
    · exact lt_of_le_of_lt (Nat.le_of_dvd hA_pos hpA) hA_lt
    · exact lt_of_le_of_lt (Nat.le_of_dvd hB_pos hpB) hB_lt
  have hq_le_K : q ^ (e - 1) ≤ m / radical m :=
    Nat.le_of_dvd (K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn).1
      (prime_pow_pred_dvd_K hm_pos.ne' hq_mem)
  have hp_lt_K2 : p < (m / radical m) ^ 2 := by
    calc
      p < q ^ (2 * e - 2) := hp_lt_q
      _ = (q ^ (e - 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      _ ≤ (m / radical m) ^ 2 := Nat.pow_le_pow_left hq_le_K 2
  exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2

/-! ### Block 3 — Theorem 2: Exact `1/2` Wall & Strict Tier C for `e = 4` (`2 * e + 1 = 9`) -/

/-- **[Blueprint #4.2 — Exact `1/2` Wall for `e = 4` (`2 * e + 1 = 9`), Strict Tier C Whenever `K > q^3`]**
From `σ(q^8) = (q^2 + q + 1) * (q^6 + q^3 + 1)`:
- unconditionally `(radical n) ^ 2 < 2 * n`;
- strictly `(radical n) ^ 2 < n` if ANY second prime `r ≠ q` has `2 ≤ m.factorization r`;
- strictly `(radical n) ^ 2 < n` if `15 ≤ omega n` (unconditionally via `BigOmegaLinearBounds`);
- strictly `(radical n) ^ 2 < n` under explicit `OchemRaoUpdatedLowerBoundStmt`. -/
theorem odd_perfect_radical_sq_of_euler_gen_exp_four
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (p m q : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors) (he4 : m.factorization q = 4)
    (hp_dvd : p ∣ σ 1 (q ^ 8)) :
    (radical n) ^ 2 < 2 * n ∧
    ((∃ r ∈ m.primeFactors, r ≠ q ∧ 2 ≤ m.factorization r) → (radical n) ^ 2 < n) ∧
    (15 ≤ omega n → (radical n) ^ 2 < n) ∧
    (OchemRaoUpdatedLowerBoundStmt → (radical n) ^ 2 < n) := by
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) p
  have hq_odd : Odd q := odd_of_dvd_odd_hw hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hσ8 : σ 1 (q ^ 8) = (q ^ 2 + q + 1) * (q ^ 6 + q ^ 3 + 1) := by
    rw [sigma_one_prime_pow hq_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  have hp_le : p ≤ q ^ 6 + q ^ 3 + 1 := by
    rw [hσ8] at hp_dvd
    rcases hp.dvd_mul.mp hp_dvd with h1 | h2
    · have hle := Nat.le_of_dvd (by positivity) h1
      have hq2_le : q ^ 2 ≤ q ^ 6 := Nat.pow_le_pow_right hq_p.pos (by decide)
      have hq1_le : q ≤ q ^ 3 := by
        simpa only [pow_one] using Nat.pow_le_pow_right hq_p.pos (by decide : 1 ≤ 3)
      omega
    · exact Nat.le_of_dvd (by positivity) h2
  have hp_lt_2q6 : p < 2 * q ^ 6 := by
    have hq3_ge27 : 27 ≤ q ^ 3 := by
      calc
        27 = 3 ^ 3 := by decide
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hq3 3
    have hq6_eq : q ^ 6 = q ^ 3 * q ^ 3 := by ring
    nlinarith
  set K := m / radical m
  have hK_pos : 0 < K := (K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn).1
  have hq3_dvd_K : q ^ 3 ∣ K := by
    have h := prime_pow_pred_dvd_K hm_pos.ne' hq_mem
    rwa [he4] at h
  have hq3_le_K : q ^ 3 ≤ K := Nat.le_of_dvd hK_pos hq3_dvd_K
  have hpart1 : (radical n) ^ 2 < 2 * n := by
    refine radical_sq_lt_mul_of_p_lt_mul_K_sq hperf hp hcop hn ?_
    calc
      p < 2 * q ^ 6 := hp_lt_2q6
      _ = 2 * (q ^ 3) ^ 2 := by ring
      _ ≤ 2 * K ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hq3_le_K 2)
  have hpart2 : (∃ r ∈ m.primeFactors, r ≠ q ∧ 2 ≤ m.factorization r) → (radical n) ^ 2 < n := by
    rintro ⟨r, hr_mem, hr_neq, hr_e2⟩
    have hr_p : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_dvd_n : r ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hr_mem) (by decide)) p
    have hr_odd : Odd r := odd_of_dvd_odd_hw hodd hr_dvd_n
    have hr3 : 3 ≤ r := by have := hr_p.two_le; have := Nat.odd_iff.mp hr_odd; omega
    have hr_dvd_K : r ∣ K := by
      have h := prime_pow_pred_dvd_K hm_pos.ne' hr_mem
      exact dvd_trans (dvd_pow_self r (by omega)) h
    have hcop_qr : Nat.Coprime (q ^ 3) r :=
      ((Nat.coprime_primes hq_p hr_p).mpr hr_neq.symm).pow_left 3
    have hq3r_dvd_K : q ^ 3 * r ∣ K := hcop_qr.mul_dvd_of_dvd_of_dvd hq3_dvd_K hr_dvd_K
    have h3q3_le_K : 3 * q ^ 3 ≤ K := by
      calc
        3 * q ^ 3 = q ^ 3 * 3 := by ring
        _ ≤ q ^ 3 * r := Nat.mul_le_mul_left _ hr3
        _ ≤ K := Nat.le_of_dvd hK_pos hq3r_dvd_K
    have hp_lt_K2 : p < K ^ 2 := by
      calc
        p < 2 * q ^ 6 := hp_lt_2q6
        _ < 9 * q ^ 6 := Nat.mul_lt_mul_of_pos_right (by decide) (pow_pos hq_p.pos 6)
        _ = (3 * q ^ 3) ^ 2 := by ring
        _ ≤ K ^ 2 := Nat.pow_le_pow_left h3q3_le_K 2
    exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2
  have hex_of_bigOmegaK_ge4 : 4 ≤ bigOmega K → ∃ r ∈ m.primeFactors, r ≠ q ∧ 2 ≤ m.factorization r := by
    intro hK4
    by_contra hno
    push Not at hno
    have hbo_m_eq : bigOmega m = bigOmega K + omega m :=
      (bigOmega_alpha_one_identity hperf hp hcop hn).2
    have hsum_eq := bigOmega_eq_sum_factorization_hw hm_pos.ne'
    have hsplit : m.factorization q + ∑ r ∈ m.primeFactors.erase q, m.factorization r =
        ∑ r ∈ m.primeFactors, m.factorization r :=
      Finset.add_sum_erase m.primeFactors (fun r ↦ m.factorization r) hq_mem
    have hrest_le : ∑ r ∈ m.primeFactors.erase q, m.factorization r ≤ (m.primeFactors.erase q).card := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hr_neq : r ≠ q := (Finset.mem_erase.mp hr).1
      have hr_mem : r ∈ m.primeFactors := (Finset.mem_erase.mp hr).2
      have := hno r hr_mem hr_neq
      omega
    have hcard : (m.primeFactors.erase q).card + 1 = omega m := by
      unfold omega
      exact Finset.card_erase_add_one hq_mem
    omega
  have hbo_id : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K :=
    (bigOmega_alpha_one_identity hperf hp hcop hn).1
  have hpart3 : 15 ≤ omega n → (radical n) ^ 2 < n := by
    intro h15
    have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
    have hK4 : 4 ≤ bigOmega K := by omega
    exact hpart2 (hex_of_bigOmegaK_ge4 hK4)
  have hpart4 : OchemRaoUpdatedLowerBoundStmt → (radical n) ^ 2 < n := by
    intro hOR
    have hlin := (hOR n hodd hperf).2.2
    have hK4 : 4 ≤ bigOmega K := by omega
    exact hpart2 (hex_of_bigOmegaK_ge4 hK4)
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

/-! ### Block 4 — Theorem 3: Unconditional Exact Tier C for `α = 1, e = 2, q ^ 2 ∣ (p + 1) / 2` -/

/-- **[Blueprint #4.3 — Unconditional Exact Tier C for `α = 1, e = 2, q ^ 2 ∣ (p + 1) / 2`]**
Reduces `k * (p + 1) = q^2 * (q^2 + q + 1) + (k + q + 1)` mod `q^2`, rules out `k = q^2 - q - 1`
via the exact Euclidean remainder `(q^2 - q - 1) * (q^2 + 2q + 4) + (7q + 5) = σ(q^4)`, and
obtains `k > 2 * q^2`, forcing `p < q^2 ≤ (m / rad(m))^2` and `(radical n) ^ 2 < n`! -/
theorem odd_perfect_radical_sq_lt_self_of_e2_f_ge_two
    (n p m q : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hn : n = p * m ^ 2)
    (hq_mem : q ∈ m.primeFactors) (he2 : m.factorization q = 2)
    (hp_dvd : p ∣ σ 1 (q ^ 4))
    (hq2_dvd_h : q ^ 2 ∣ (p + 1) / 2) :
    (radical n) ^ 2 < n := by
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd_n : q ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mem_primeFactors hq_mem) (by decide)) p
  have hq_odd : Odd q := odd_of_dvd_odd_hw hodd hq_dvd_n
  have hq3 : 3 ≤ q := by have := hq_p.two_le; have := Nat.odd_iff.mp hq_odd; omega
  have hp_odd : Odd p := odd_of_dvd_odd_hw hodd (hn ▸ dvd_mul_right p (m ^ 2))
  have h2h : 2 * ((p + 1) / 2) = p + 1 := by
    obtain ⟨t, ht⟩ := hp_odd; omega
  have hq2_dvd_p1 : q ^ 2 ∣ p + 1 := by
    rw [← h2h]
    exact dvd_mul_of_dvd_right hq2_dvd_h 2
  have hσ4 : σ 1 (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [sigma_one_prime_pow hq_p]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  set k : ℕ := σ 1 (q ^ 4) / p
  have hkp : k * p = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [← hσ4]
    exact Nat.div_mul_cancel hp_dvd
  have hσ4_odd : Odd (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
    obtain ⟨t, rfl⟩ := hq_odd
    exact ⟨8 * t ^ 4 + 20 * t ^ 3 + 20 * t ^ 2 + 10 * t + 2, by ring⟩
  have hk_odd : Odd k := odd_of_dvd_odd_hw hσ4_odd ⟨p, hkp.symm⟩
  have hq2_dvd_sum : q ^ 2 ∣ k + q + 1 := by
    have hid : k * (p + 1) = q ^ 2 * (q ^ 2 + q + 1) + (k + q + 1) := by
      calc
        k * (p + 1) = k * p + k := by ring
        _ = (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) + k := by rw [hkp]
        _ = q ^ 2 * (q ^ 2 + q + 1) + (k + q + 1) := by ring
    exact (Nat.dvd_add_right (dvd_mul_right (q ^ 2) _)).mp
      (hid ▸ dvd_mul_of_dvd_right hq2_dvd_p1 k)
  obtain ⟨t, ht⟩ := hq2_dvd_sum
  have hsum_odd : Odd (k + q + 1) := by
    obtain ⟨a, ha⟩ := hk_odd
    obtain ⟨b, hb⟩ := hq_odd
    exact ⟨a + b + 1, by omega⟩
  have ht_odd : Odd t := odd_of_dvd_odd_hw hsum_odd ⟨q ^ 2, by rw [ht, mul_comm]⟩
  have ht_ne1 : t ≠ 1 := by
    intro ht1
    rw [ht1, mul_one] at ht
    have hq2_ge : q + 1 ≤ q ^ 2 := by nlinarith
    have hk_eq : k = q ^ 2 - q - 1 := by omega
    have hrem_id : k * (q ^ 2 + 2 * q + 4) + (7 * q + 5) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
      have hk_add : k + (q + 1) = q ^ 2 := by omega
      nlinarith
    have hk_dvd_rem : k ∣ 7 * q + 5 := by
      have hk_dvd_σ : k ∣ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := ⟨p, hkp.symm⟩
      rw [← hrem_id] at hk_dvd_σ
      exact (Nat.dvd_add_right (dvd_mul_right k _)).mp hk_dvd_σ
    have hk_le_rem : k ≤ 7 * q + 5 := Nat.le_of_dvd (by omega) hk_dvd_rem
    have hq_le8 : q ≤ 8 := by nlinarith
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 := by
      have := Nat.odd_iff.mp hq_odd; omega
    rcases hq_cases with rfl | rfl | rfl
    · have hk5 : k = 5 := by omega
      rw [hk5] at hk_dvd_rem
      exact absurd hk_dvd_rem (by decide)
    · have hk19 : k = 19 := by omega
      rw [hk19] at hk_dvd_rem
      exact absurd hk_dvd_rem (by decide)
    · have hk41 : k = 41 := by omega
      rw [hk41] at hk_dvd_rem
      exact absurd hk_dvd_rem (by decide)
  have ht_ge3 : 3 ≤ t := by have := Nat.odd_iff.mp ht_odd; omega
  have hk_gt_2q2 : 2 * q ^ 2 < k := by
    have h3q2 : 3 * q ^ 2 ≤ q ^ 2 * t := by rw [mul_comm]; exact Nat.mul_le_mul_left (q ^ 2) ht_ge3
    nlinarith
  have hσ4_lt : q ^ 4 + q ^ 3 + q ^ 2 + q + 1 < 2 * q ^ 4 := by nlinarith
  have hp_lt_q2 : p < q ^ 2 := by
    have hmul : 2 * q ^ 2 * p < 2 * q ^ 2 * q ^ 2 := by
      calc
        2 * q ^ 2 * p < k * p := Nat.mul_lt_mul_of_pos_right hk_gt_2q2 hp.pos
        _ = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := hkp
        _ < 2 * q ^ 4 := hσ4_lt
        _ = 2 * q ^ 2 * q ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hq_le_K : q ≤ m / radical m := by
    have hdvd := prime_pow_pred_dvd_K hm_pos.ne' hq_mem
    rw [he2, show 2 - 1 = 1 by decide, pow_one] at hdvd
    exact Nat.le_of_dvd (K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn).1 hdvd
  have hp_lt_K2 : p < (m / radical m) ^ 2 :=
    lt_of_lt_of_le hp_lt_q2 (Nat.pow_le_pow_left hq_le_K 2)
  exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2

/-! ### Block 5 — Theorem 4: Non-Dominant Squarefree Part `M₁` Forces Exact Tier C -/

/-- **[Blueprint #4.4 — Unconditional Three-Term Log Budget: Non-Dominant `M₁` Forces Exact Tier C]**
Let `M₁ := ∏_{q ∈ m.primeFactors, v_q(m) = 1} q`. Because `M_ge2 := m / M₁ ≤ (m / rad(m)) ^ 2`,
the condition `p ^ 3 * M₁ ^ 2 < n` unconditionally forces `(radical n) ^ 2 < n`! -/
theorem odd_perfect_radical_sq_lt_self_of_non_dominant_sqfree_part
    (n : ℕ) (_hodd : Odd n) (hperf : Nat.Perfect n)
    (p α m : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hdom : p ^ 3 * (∏ q ∈ m.primeFactors.filter (fun q ↦ m.factorization q = 1), q) ^ 2 < n) :
    (radical n) ^ 2 < n := by
  have hα_cases : α = 1 ∨ 5 ≤ α := by omega
  rcases hα_cases with rfl | hα5
  · rw [pow_one] at hn
    have hm_pos : 0 < m := m_pos_of_euler hperf (show n = p ^ 1 * m ^ 2 by simpa only [pow_one] using hn)
    set S₁ := m.primeFactors.filter (fun q ↦ m.factorization q = 1)
    set S₂ := m.primeFactors.filter (fun q ↦ 2 ≤ m.factorization q)
    set M₁ := ∏ q ∈ S₁, q
    set M₂ := ∏ q ∈ S₂, q ^ m.factorization q
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : S₁ ∪ S₂ = m.primeFactors := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hq
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq
        have hge1 : 1 ≤ m.factorization q :=
          (hq_p.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq)
        by_cases h1 : m.factorization q = 1
        · exact Or.inl ⟨hq, h1⟩
        · exact Or.inr ⟨hq, by omega⟩
    have hm_eq : m = M₁ * M₂ := by
      have hprod : ∏ q ∈ m.primeFactors, q ^ m.factorization q = m := by
        simpa only [Finsupp.prod, Nat.support_factorization] using
          Nat.prod_factorization_pow_eq_self hm_pos.ne'
      rw [← hprod, ← hunion, Finset.prod_union hdisj]
      congr 1
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      rw [(Finset.mem_filter.mp hq).2, pow_one]
    have hM₁_pos : 0 < M₁ := Finset.prod_pos fun q hq ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos
    have hp_lt_M₂ : p < M₂ := by
      have hsq : p ^ 2 < M₂ ^ 2 := by
        have hmul : (p * M₁ ^ 2) * p ^ 2 < (p * M₁ ^ 2) * M₂ ^ 2 := by
          calc
            (p * M₁ ^ 2) * p ^ 2 = p ^ 3 * M₁ ^ 2 := by ring
            _ < n := hdom
            _ = p * m ^ 2 := hn
            _ = p * (M₁ * M₂) ^ 2 := by rw [hm_eq]
            _ = (p * M₁ ^ 2) * M₂ ^ 2 := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq
    set K := m / radical m
    have hK_eq : K = ∏ q ∈ S₂, q ^ (m.factorization q - 1) := by
      obtain ⟨_, hKm, _⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
      have hrad_pos : 0 < radical m := (radical_dvd_self hm_pos.ne').2
      have hprod_eq : (∏ q ∈ S₂, q ^ (m.factorization q - 1)) * radical m = m := by
        unfold radical
        rw [← hunion, Finset.prod_union hdisj]
        conv_rhs => rw [hm_eq]
        have hS₂_eq : (∏ q ∈ S₂, q ^ (m.factorization q - 1)) * (∏ q ∈ S₂, q) = M₂ := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun q hq ↦ ?_
          have h2 : 2 ≤ m.factorization q := (Finset.mem_filter.mp hq).2
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        calc
          (∏ q ∈ S₂, q ^ (m.factorization q - 1)) * ((∏ q ∈ S₁, q) * ∏ q ∈ S₂, q)
            = M₁ * ((∏ q ∈ S₂, q ^ (m.factorization q - 1)) * (∏ q ∈ S₂, q)) := by ring
          _ = M₁ * M₂ := by rw [hS₂_eq]
      exact Nat.eq_of_mul_eq_mul_right hrad_pos (hKm.trans hprod_eq.symm)
    have hM₂_le_K2 : M₂ ≤ K ^ 2 := by
      rw [hK_eq, ← Finset.prod_pow]
      refine Finset.prod_le_prod fun q hq ↦ ?_
      have hq_p : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have h2 : 2 ≤ m.factorization q := (Finset.mem_filter.mp hq).2
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hq_p.pos (by omega)
    have hp_lt_K2 : p < K ^ 2 := lt_of_lt_of_le hp_lt_M₂ hM₂_le_K2
    exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2
  · exact radical_sq_lt_self_of_alpha_ge_five hperf hp hcop hα5 hn

/-! ### Block 6 — Theorem 5: High-`ω` Exact Tier C (General `51/19` and `3 ∤ n` `78/29`) -/

/-- **[Blueprint #4.5a — Unconditional High-`ω` Exact Tier C (`51/19`)]**:
Combines `BigOmegaLinearBounds.odd_perfect_bigOmega_ge_51_19` (`13 * ω(n) - 77 ≤ 38 * Ω(K)`)
with `n.minFac ^ Ω(K) ≤ K`: `p ^ 19 < n.minFac ^ (13 * ω(n) - 77)` unconditionally forces
`(radical n) ^ 2 < n`! -/
theorem odd_perfect_radical_sq_lt_self_of_high_omega
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (p α m : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hω : 77 < 13 * omega n)
    (hp_lt : p ^ 19 < n.minFac ^ (13 * omega n - 77)) :
    (radical n) ^ 2 < n := by
  have hα_cases : α = 1 ∨ 5 ≤ α := by omega
  rcases hα_cases with rfl | hα5
  · rw [pow_one] at hn
    obtain ⟨hK_pos, hKm, _⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
    set K := m / radical m
    have hbo_id : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K :=
      (bigOmega_alpha_one_identity hperf hp hcop hn).1
    have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
    have hK_dvd_n : K ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow ⟨radical m, hKm.symm⟩ (by decide)) p
    have hmf_pow : n.minFac ^ bigOmega K ≤ K := minFac_pow_bigOmega_le_of_dvd hK_pos.ne' hK_dvd_n
    have h1_lt_n : 1 < n := one_lt_of_perfect_hw hperf
    have hmf_pos : 0 < n.minFac := (Nat.minFac_prime (by omega)).pos
    have hexp : 13 * omega n - 77 ≤ 38 * bigOmega K := by omega
    have hp19_lt : p ^ 19 < (K ^ 2) ^ 19 := by
      calc
        p ^ 19 < n.minFac ^ (13 * omega n - 77) := hp_lt
        _ ≤ n.minFac ^ (38 * bigOmega K) := Nat.pow_le_pow_right hmf_pos hexp
        _ = ((n.minFac ^ bigOmega K) ^ 2) ^ 19 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (K ^ 2) ^ 19 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hmf_pow 2) 19
    have hp_lt_K2 : p < K ^ 2 := lt_of_pow_lt_pow_left₀ 19 (Nat.zero_le _) hp19_lt
    exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2
  · exact radical_sq_lt_self_of_alpha_ge_five hperf hp hcop hα5 hn

/-- **[Blueprint #4.5b — Unconditional High-`ω` Exact Tier C for `3 ∤ n` (`78/29`)]**:
Combines `BigOmegaLinearBounds.odd_perfect_not_three_dvd_bigOmega_ge_78_29`
(`10 * ω(n) - 20 ≤ 29 * Ω(K)`) with `n.minFac ^ Ω(K) ≤ K`:
`p ^ 29 < n.minFac ^ (20 * ω(n) - 40)` unconditionally forces `(radical n) ^ 2 < n`!
(Note `7 ≤ omega n` holds unconditionally when `¬ (3 ∣ n)`, so `40 < 20 * omega n` is automatic.) -/
theorem odd_perfect_not_three_dvd_radical_sq_lt_self_of_high_omega
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (hnot3 : ¬ (3 ∣ n))
    (p α m : ℕ) (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hp_lt : p ^ 29 < n.minFac ^ (20 * omega n - 40)) :
    (radical n) ^ 2 < n := by
  have hα_cases : α = 1 ∨ 5 ≤ α := by omega
  rcases hα_cases with rfl | hα5
  · rw [pow_one] at hn
    obtain ⟨hK_pos, hKm, _⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
    set K := m / radical m
    have hbo_id : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K :=
      (bigOmega_alpha_one_identity hperf hp hcop hn).1
    have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hperf hnot3
    have hK_dvd_n : K ∣ n := by
      rw [hn]
      exact dvd_mul_of_dvd_right (dvd_pow ⟨radical m, hKm.symm⟩ (by decide)) p
    have hmf_pow : n.minFac ^ bigOmega K ≤ K := minFac_pow_bigOmega_le_of_dvd hK_pos.ne' hK_dvd_n
    have h1_lt_n : 1 < n := one_lt_of_perfect_hw hperf
    have hmf_pos : 0 < n.minFac := (Nat.minFac_prime (by omega)).pos
    have hexp : 20 * omega n - 40 ≤ 58 * bigOmega K := by omega
    have hp29_lt : p ^ 29 < (K ^ 2) ^ 29 := by
      calc
        p ^ 29 < n.minFac ^ (20 * omega n - 40) := hp_lt
        _ ≤ n.minFac ^ (58 * bigOmega K) := Nat.pow_le_pow_right hmf_pos hexp
        _ = ((n.minFac ^ bigOmega K) ^ 2) ^ 29 := by rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (K ^ 2) ^ 29 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hmf_pow 2) 29
    have hp_lt_K2 : p < K ^ 2 := lt_of_pow_lt_pow_left₀ 29 (Nat.zero_le _) hp29_lt
    exact radical_sq_lt_self_of_p_lt_K_sq hperf hp hcop hn hp_lt_K2
  · exact radical_sq_lt_self_of_alpha_ge_five hperf hp hcop hα5 hn

/-! ### Block 7 — Theorem 6: Unconditional Tier C Product Pinch (`ℕ` & `ℝ` Log Pinch) -/

/-- **[Blueprint #4.6 — Unconditional Tier C Product Pinch (Kills Polylog `p` When `p = P₁(n)`)]**:
If an odd perfect number `n = p ^ α * m ^ 2` fails exact Tier C (`n ≤ (radical n) ^ 2`), then:
1. `α = 1`;
2. `n ≤ p ^ 2 * P₁(m) ^ (2 * ω(m))` (pure `ℕ`);
3. `n.minFac ^ (13 * ω(m)) ≤ p ^ 19 * n.minFac ^ 64` (pure `ℕ`, zero subtraction);
4. `13 * ω(m) ≤ 19 * (log p / log p₁) + 64`;
5. `log n ≤ 2 * log p + ((38 / 13) * (log p / log p₁) + 128 / 13) * log P₁(m)`;
6. If `p = P₁(n)`, then `√((13 / 38) * log n * log p₁) ≤ log p + 3 * log p₁`
   (unconditionally refuting every polylogarithmic-`p` Tier C adversary!). -/
theorem odd_perfect_tier_C_product_pinch
    (n p α m : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hp : p.Prime) (hcop : Nat.Coprime p m) (hα : α % 4 = 1) (hn : n = p ^ α * m ^ 2)
    (hfail : n ≤ (radical n) ^ 2) :
    α = 1 ∧
    n ≤ p ^ 2 * (nthLargestPrimeFactor m 1) ^ (2 * omega m) ∧
    n.minFac ^ (13 * omega m) ≤ p ^ 19 * n.minFac ^ 64 ∧
    (13 : ℝ) * (omega m : ℝ) ≤ 19 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 64 ∧
    Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) +
      ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
        Real.log (nthLargestPrimeFactor m 1 : ℝ) ∧
    (p = nthLargestPrimeFactor n 1 →
      Real.sqrt ((13 : ℝ) / 38 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤
        Real.log (p : ℝ) + 3 * Real.log (n.minFac : ℝ)) := by
  have hα1 : α = 1 := by
    by_contra hne1
    have hα5 : 5 ≤ α := by omega
    have hlt := radical_sq_lt_self_of_alpha_ge_five hperf hp hcop hα5 hn
    omega
  subst hα1
  rw [pow_one] at hn
  have hn1 : n = p ^ 1 * m ^ 2 := by simpa only [pow_one] using hn
  have hm_pos : 0 < m := m_pos_of_euler hperf hn1
  obtain ⟨hK_pos, hKm, hK_id⟩ := K_sq_mul_rad_sq_eq_of_alpha_one hperf hp hcop hn
  set K := m / radical m
  have hK2_le_p : K ^ 2 ≤ p := by
    have hmul : K ^ 2 * n ≤ p * n := by
      calc
        K ^ 2 * n ≤ K ^ 2 * (radical n) ^ 2 := Nat.mul_le_mul_left _ hfail
        _ = p * n := hK_id
    exact Nat.le_of_mul_le_mul_right hmul hperf.2
  have hm_gt1 : 1 < m := by
    by_contra hle
    have hm1 : m = 1 := by omega
    have hnp : n = p := by rw [hn, hm1, one_pow, mul_one]
    exact perfect_not_prime_pow hperf (hnp ▸ hp.isPrimePow)
  have hm_pf_ne : m.primeFactors.Nonempty := by
    refine ⟨m.minFac, (Nat.mem_primeFactors_of_ne_zero hm_pos.ne').mpr
      ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩⟩
  set P1m := nthLargestPrimeFactor m 1
  have hP1m_mem : P1m ∈ m.primeFactors := nthLargestPrimeFactor_one_mem_primeFactors hm_pf_ne
  have hP1m_p : P1m.Prime := Nat.prime_of_mem_primeFactors hP1m_mem
  have hrad_m_le : radical m ≤ P1m ^ omega m := by
    unfold radical omega
    calc
      ∏ q ∈ m.primeFactors, q ≤ ∏ _q ∈ m.primeFactors, P1m :=
        Finset.prod_le_prod fun q hq ↦ le_nthLargestPrimeFactor_one_hw hq
      _ = P1m ^ m.primeFactors.card := Finset.prod_const P1m
  have hn_prod_le : n ≤ p ^ 2 * P1m ^ (2 * omega m) := by
    calc
      n = p * m ^ 2 := hn
      _ = p * (K * radical m) ^ 2 := by rw [hKm]
      _ = p * K ^ 2 * (radical m) ^ 2 := by ring
      _ ≤ p * p * (P1m ^ omega m) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left p hK2_le_p) (Nat.pow_le_pow_left hrad_m_le 2)
      _ = p ^ 2 * P1m ^ (2 * omega m) := by rw [← pow_mul, mul_comm (omega m) 2]; ring
  have hom_eq : omega n = omega m + 1 :=
    (euler_primeFactors_omega_radical hperf hp hcop le_rfl hn1).2.2.1
  have hbo_id : bigOmega n + 1 = 2 * omega n + 2 * bigOmega K :=
    (bigOmega_alpha_one_identity hperf hp hcop hn).1
  have h51 := odd_perfect_bigOmega_ge_51_19 n hodd hperf
  have h13_le : 13 * omega m ≤ 38 * bigOmega K + 64 := by omega
  have hK_dvd_n : K ∣ n := by
    rw [hn]
    exact dvd_mul_of_dvd_right (dvd_pow ⟨radical m, hKm.symm⟩ (by decide)) p
  have hmf_pow : n.minFac ^ bigOmega K ≤ K := minFac_pow_bigOmega_le_of_dvd hK_pos.ne' hK_dvd_n
  have h1_lt_n : 1 < n := one_lt_of_perfect_hw hperf
  have hmf_p : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_odd : Odd n.minFac := odd_of_dvd_odd_hw hodd (Nat.minFac_dvd n)
  have hmf_ge3 : 3 ≤ n.minFac := by have := hmf_p.two_le; have := Nat.odd_iff.mp hmf_odd; omega
  have hnat_pinch : n.minFac ^ (13 * omega m) ≤ p ^ 19 * n.minFac ^ 64 := by
    calc
      n.minFac ^ (13 * omega m) ≤ n.minFac ^ (38 * bigOmega K + 64) :=
          Nat.pow_le_pow_right hmf_p.pos h13_le
      _ = ((n.minFac ^ bigOmega K) ^ 2) ^ 19 * n.minFac ^ 64 := by
          rw [pow_add, ← pow_mul, ← pow_mul]; congr 2; ring
      _ ≤ (K ^ 2) ^ 19 * n.minFac ^ 64 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hmf_pow 2) 19)
      _ ≤ p ^ 19 * n.minFac ^ 64 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK2_le_p 19)
  have hL1_pos : 0 < Real.log (n.minFac : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n.minFac))
  have hLp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.one_lt)
  have hLP1m_pos : 0 < Real.log (P1m : ℝ) :=
    Real.log_pos (by exact_mod_cast hP1m_p.one_lt)
  have hreal_om :
      (13 : ℝ) * (omega m : ℝ) ≤ 19 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 64 := by
    have hcast : ((n.minFac : ℝ) ^ (13 * omega m)) ≤ (p : ℝ) ^ 19 * (n.minFac : ℝ) ^ 64 := by
      exact_mod_cast hnat_pinch
    have hlog := Real.log_le_log (pow_pos (by exact_mod_cast hmf_p.pos) _) hcast
    rw [Real.log_mul (pow_ne_zero 19 (by exact_mod_cast hp.ne_zero))
      (pow_ne_zero 64 (by exact_mod_cast hmf_p.ne_zero)),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    refine le_of_mul_le_mul_right ?_ hL1_pos
    have hcancel : Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (n.minFac : ℝ) =
        Real.log (p : ℝ) := div_mul_cancel₀ _ hL1_pos.ne'
    linarith
  have hlog_n :
      Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) +
        ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
          Real.log (P1m : ℝ) := by
    have hcast : (n : ℝ) ≤ (p : ℝ) ^ 2 * (P1m : ℝ) ^ (2 * omega m) := by
      exact_mod_cast hn_prod_le
    have hlog := Real.log_le_log (by exact_mod_cast hperf.2) hcast
    rw [Real.log_mul (pow_ne_zero 2 (by exact_mod_cast hp.ne_zero))
      (pow_ne_zero _ (by exact_mod_cast hP1m_p.ne_zero)),
      Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have h2om : (2 : ℝ) * (omega m : ℝ) ≤
        (38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13 := by
      linarith
    have hmul : (2 : ℝ) * (omega m : ℝ) * Real.log (P1m : ℝ) ≤
        ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
          Real.log (P1m : ℝ) :=
      mul_le_mul_of_nonneg_right h2om hLP1m_pos.le
    linarith
  have hp_eq_P1 :
      p = nthLargestPrimeFactor n 1 →
        Real.sqrt ((13 : ℝ) / 38 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ)) ≤
          Real.log (p : ℝ) + 3 * Real.log (n.minFac : ℝ) := by
    intro hp_P1
    have hP1m_in_n : P1m ∈ n.primeFactors := by
      rw [(euler_primeFactors_omega_radical hperf hp hcop le_rfl hn1).1]
      exact Finset.mem_insert_of_mem hP1m_mem
    have hP1m_le_p : P1m ≤ p := by
      rw [hp_P1]
      exact le_nthLargestPrimeFactor_one_hw hP1m_in_n
    have hLP1m_le : Real.log (P1m : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by exact_mod_cast hP1m_p.pos) (by exact_mod_cast hP1m_le_p)
    have hcoef_nonneg :
        0 ≤ (38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13 := by
      have : 0 ≤ Real.log (p : ℝ) / Real.log (n.minFac : ℝ) := div_nonneg hLp_pos.le hL1_pos.le
      linarith
    have hlog_n_p :
        Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) +
          ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
            Real.log (p : ℝ) := by
      calc
        Real.log (n : ℝ) ≤ 2 * Real.log (p : ℝ) +
            ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
              Real.log (P1m : ℝ) := hlog_n
        _ ≤ 2 * Real.log (p : ℝ) +
            ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
              Real.log (p : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hLP1m_le hcoef_nonneg]
    have hsq_le :
        (13 : ℝ) / 38 * Real.log (n : ℝ) * Real.log (n.minFac : ℝ) ≤
          (Real.log (p : ℝ) + 3 * Real.log (n.minFac : ℝ)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hlog_n_p
        (show 0 ≤ (13 : ℝ) / 38 * Real.log (n.minFac : ℝ) by positivity)
      have hcancel : Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (n.minFac : ℝ) =
          Real.log (p : ℝ) := div_mul_cancel₀ _ hL1_pos.ne'
      have hLL : 0 ≤ Real.log (p : ℝ) * Real.log (n.minFac : ℝ) := mul_nonneg hLp_pos.le hL1_pos.le
      have hL1sq : 0 ≤ Real.log (n.minFac : ℝ) ^ 2 := sq_nonneg _
      have hrhs_eq :
          (2 * Real.log (p : ℝ) +
            ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
              Real.log (p : ℝ)) * ((13 : ℝ) / 38 * Real.log (n.minFac : ℝ)) =
            Real.log (p : ℝ) ^ 2 + (77 : ℝ) / 19 * (Real.log (p : ℝ) * Real.log (n.minFac : ℝ)) := by
        have h1 : Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (p : ℝ) *
            Real.log (n.minFac : ℝ) = Real.log (p : ℝ) ^ 2 := by
          calc
            Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (p : ℝ) *
                Real.log (n.minFac : ℝ)
              = (Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (n.minFac : ℝ)) *
                  Real.log (p : ℝ) := by ring
            _ = Real.log (p : ℝ) * Real.log (p : ℝ) := by rw [hcancel]
            _ = Real.log (p : ℝ) ^ 2 := by ring
        calc
          (2 * Real.log (p : ℝ) +
              ((38 : ℝ) / 13 * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) + 128 / 13) *
                Real.log (p : ℝ)) * ((13 : ℝ) / 38 * Real.log (n.minFac : ℝ))
            = (Real.log (p : ℝ) / Real.log (n.minFac : ℝ) * Real.log (p : ℝ) *
                Real.log (n.minFac : ℝ)) +
              (77 : ℝ) / 19 * (Real.log (p : ℝ) * Real.log (n.minFac : ℝ)) := by ring
          _ = Real.log (p : ℝ) ^ 2 +
              (77 : ℝ) / 19 * (Real.log (p : ℝ) * Real.log (n.minFac : ℝ)) := by rw [h1]
      nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq_le⟩
  exact ⟨rfl, hn_prod_le, hnat_pinch, hreal_om, hlog_n, hp_eq_P1⟩

/-! ### Block 8 — Theorem 7: 4-Line Unconditional Kill of Tightest `e_q = 1` Pell Stratum `(k = 1, s = 1)` -/

/-- **[Blueprint #4.7 — Unconditional Kill of `(k = 1, s = 1)` Pell Stratum]**
No odd perfect number with `α = 1` satisfies `p = q ^ 2 + q + 1` and `p + 1 = 2 * v ^ 2`
for a prime `q`: `q * (q + 1) = 2 * (v - 1) * (v + 1)` forces `0 < v - 1 < v + 1 < q` for
every prime `q ≥ 7`, killing both infinite Pell orbits of `8 * v^2 - (2 * q + 1)^2 = 7`. -/
theorem no_odd_perfect_euler_prime_eq_phi3_and_two_sq_sub_one
    (n p m q v : ℕ) (_hodd : Odd n) (_hperf : Nat.Perfect n)
    (_hp : p.Prime) (_hcop : Nat.Coprime p m) (hp4 : p % 4 = 1) (_hn : n = p * m ^ 2)
    (hq : q.Prime) (hp_eq : p = q ^ 2 + q + 1) (hv_eq : p + 1 = 2 * v ^ 2) :
    False := by
  have h2v2 : 2 * v ^ 2 = q ^ 2 + q + 2 := by omega
  by_cases hq7 : 7 ≤ q
  · have hv2 : 2 ≤ v := by nlinarith
    have hv1_lt : v + 1 < q := by
      by_contra hle
      have hq1_le : q - 1 ≤ v := by omega
      have hsq : (q - 1) ^ 2 ≤ v ^ 2 := Nat.pow_le_pow_left hq1_le 2
      have h2 : 2 * (q - 1) ^ 2 ≤ q ^ 2 + q + 2 := by omega
      have hexp : (q - 1) ^ 2 + 2 * q = q ^ 2 + 1 := by
        zify [show 1 ≤ q by omega]; ring
      nlinarith
    have hfac : q * (q + 1) = 2 * ((v - 1) * (v + 1)) := by
      have hdiff : (v - 1) * (v + 1) + 1 = v ^ 2 := by
        zify [show 1 ≤ v by omega]; ring
      nlinarith
    have hq_dvd_prod : q ∣ 2 * ((v - 1) * (v + 1)) := ⟨q + 1, hfac.symm⟩
    have hq_ndvd2 : ¬ (q ∣ 2) := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
    rcases hq.dvd_mul.mp ((hq.dvd_mul.mp hq_dvd_prod).resolve_left hq_ndvd2) with h1 | h2
    · have := Nat.le_of_dvd (by omega) h1; omega
    · have := Nat.le_of_dvd (by omega) h2; omega
  · have hq_cases : q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by have := hq.two_le; omega
    rcases hq_cases with rfl | rfl | rfl | rfl | rfl
    · omega
    · have hv2_7 : v ^ 2 = 7 := by omega
      have hv_lt3 : v < 3 := by nlinarith
      have hv_gt2 : 2 < v := by nlinarith
      omega
    · exact absurd hq (by decide)
    · omega
    · exact absurd hq (by decide)

end Strategy.Proofs
