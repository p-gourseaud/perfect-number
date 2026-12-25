module

public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.BigOperators.Ring.Nat
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Logic.Relation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic

/-!
# Strong connectivity of the `σ`-digraph of a number with `σ n = 2 n`

For `n > 1` with `σ 1 n = 2 * n` (in particular an odd perfect number), the digraph on
`S = n.primeFactors` with edges `q → r ⇔ r ∣ σ(q ^ a_q)` is strongly connected
(`sigma_graph_strongly_connected`).

Proof: for a nonempty edge-closed `C ⊆ S` put `N_C = ∏_{q ∈ C} q ^ a_q`.  Then
`σ(N_C) ∣ 2 * N_C` (a valuation count using conservation `∑_S v_r σ(q^a_q) = v_r (2n)`), while if
`C ≠ S` the cofactor forces `σ(N_C) < 2 * N_C`; but `N_C < σ(N_C)`: contradiction.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset
open scoped sigma

/-- Edge `q → r` of the `σ`-digraph: `q, r ∣ n` primes and `r ∣ σ(q ^ a_q)`. -/
@[expose] def sigmaEdge (n q r : ℕ) : Prop :=
  q ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧ r ∣ σ 1 (q ^ n.factorization q)

/-- Prime-power part of `n` supported on `C`. -/
@[expose] def partPow (n : ℕ) (C : Finset ℕ) : ℕ := ∏ q ∈ C, q ^ n.factorization q

private theorem partPow_ne_zero {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) :
    partPow n C ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero

private theorem sigma_partPow {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) :
    σ 1 (partPow n C) = ∏ q ∈ C, σ 1 (q ^ n.factorization q) := by
  refine isMultiplicative_sigma.map_prod (fun q => q ^ n.factorization q) C ?_
  intro x hx y hy hxy
  exact Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hC hx))
      (Nat.prime_of_mem_primeFactors (hC hy))).mpr hxy)

private theorem factorization_partPow {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (r : ℕ) :
    (partPow n C).factorization r = if r ∈ C then n.factorization r else 0 := by
  unfold partPow
  rw [Nat.factorization_prod fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero, sum_apply]
  have h : ∀ q ∈ C, (q ^ n.factorization q).factorization r =
      if q = r then n.factorization q else 0 := by
    intro q hq
    rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (hC hq)).factorization]
    simp [Finsupp.single_apply, eq_comm]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq']


/-- Valuation conservation for any `n ≠ 0` with `σ n = 2 n` (all primes `r`, including `2`). -/
private theorem valuation_conservation_gen {n : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n) (r : ℕ) :
    ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r =
      (2 : ℕ).factorization r + n.factorization r := by
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn]
    rfl
  have hne : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ≠ 0 := fun q hq =>
    (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero)).ne'
  have h : (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization r =
      (2 * n).factorization r := by rw [← hprod, hσ]
  rw [Nat.factorization_prod hne, sum_apply, Nat.factorization_mul two_ne_zero hn, add_apply]
    at h
  exact h

/-- `σ N > N` for `N > 1`. -/
private theorem lt_sigma_of_one_lt {N : ℕ} (hN : 1 < N) : N < σ 1 N := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h1 : 1 ∈ N.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hN
  have := Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) h1
  omega

/-- `σ(N_C) ∣ 2 N_C` for an edge-closed `C ⊆ S`. -/
private theorem sigma_partPow_dvd {n : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    {C : Finset ℕ} (hC : C ⊆ n.primeFactors)
    (hcl : ∀ q ∈ C, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ n.factorization q) → r ∈ C) :
    σ 1 (partPow n C) ∣ 2 * partPow n C := by
  have hne : ∀ q ∈ C, σ 1 (q ^ n.factorization q) ≠ 0 := fun q hq =>
    (sigma_pos _ _ (pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hC hq)).ne_zero)).ne'
  have hP0 := partPow_ne_zero hC
  refine (Nat.factorization_le_iff_dvd (sigma_pos _ _ hP0).ne' (mul_ne_zero two_ne_zero hP0)).mp ?_
  intro r
  rw [sigma_partPow hC, Nat.factorization_prod hne, Nat.factorization_mul two_ne_zero hP0,
    sum_apply, add_apply, factorization_partPow hC]
  have hcons := valuation_conservation_gen hn hσ r
  have hsub : ∑ q ∈ C, (σ 1 (q ^ n.factorization q)).factorization r ≤
      ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r :=
    Finset.sum_le_sum_of_subset hC
  by_cases hrC : r ∈ C
  · simp only [hrC, ↓reduceIte]
    omega
  · simp only [hrC, ↓reduceIte, add_zero]
    by_cases hrS : r ∈ n.primeFactors
    · have h0 : ∑ q ∈ C, (σ 1 (q ^ n.factorization q)).factorization r = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        by_contra hne0
        have hpos : 0 < (σ 1 (q ^ n.factorization q)).factorization r := Nat.pos_of_ne_zero hne0
        have hdvd : r ∣ σ 1 (q ^ n.factorization q) :=
          Nat.dvd_of_factorization_pos hne0
        exact hrC (hcl q hq r hrS hdvd)
      omega
    · have : n.factorization r = 0 := by
        by_contra h
        exact hrS (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr h)
      omega


private theorem no_dvd_between {a x : ℕ} (h1 : a < x) (h2 : x < 2 * a) (hd : x ∣ 2 * a) :
    False := by
  obtain ⟨k, hk⟩ := hd
  rcases k with _ | _ | k
  · omega
  · omega
  · nlinarith

private theorem aux_lt {a b x y : ℕ} (ha : 0 < a) (hxy : x * y = 2 * (b * a)) (hb : b < y) :
    x < 2 * a := by
  by_contra h
  push Not at h
  nlinarith

private theorem one_lt_partPow {n : ℕ} {C : Finset ℕ} (hC : C ⊆ n.primeFactors)
    (hne : C.Nonempty) : 1 < partPow n C := by
  obtain ⟨q, hq⟩ := hne
  have hqp := Nat.prime_of_mem_primeFactors (hC hq)
  have hdvd : q ^ n.factorization q ∣ partPow n C :=
    Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hq
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (partPow_ne_zero hC)) hdvd
  have hpos : 1 ≤ n.factorization q := by
    have := Nat.mem_primeFactors.mp (hC hq)
    exact hqp.factorization_pos_of_dvd this.2.2 this.2.1
  have h2 : q ≤ q ^ n.factorization q := Nat.le_self_pow (by omega) q
  have := hqp.two_le
  omega


/-- A nonempty edge-closed set of prime divisors is all of `n.primeFactors`. -/
theorem closed_eq_primeFactors {n : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    {C : Finset ℕ} (hC : C ⊆ n.primeFactors) (hne : C.Nonempty)
    (hcl : ∀ q ∈ C, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ n.factorization q) → r ∈ C) :
    C = n.primeFactors := by
  by_contra hCS
  have hD : (n.primeFactors \ C).Nonempty :=
    Finset.sdiff_nonempty.mpr fun h => hCS (Finset.Subset.antisymm hC h)
  have hDsub : n.primeFactors \ C ⊆ n.primeFactors := Finset.sdiff_subset
  have hnS : n = partPow n n.primeFactors := Nat.prod_primeFactors_pow_factorization hn
  have hsplit : partPow n n.primeFactors = partPow n (n.primeFactors \ C) * partPow n C :=
    (Finset.prod_sdiff hC).symm
  have hσsplit : σ 1 (partPow n n.primeFactors) =
      σ 1 (partPow n (n.primeFactors \ C)) * σ 1 (partPow n C) := by
    rw [sigma_partPow subset_rfl, sigma_partPow hDsub, sigma_partPow hC]
    exact (Finset.prod_sdiff hC).symm
  have hdvd := sigma_partPow_dvd hn hσ hC hcl
  have h1C := one_lt_partPow hC hne
  have h1D := one_lt_partPow hDsub hD
  have hlt1 := lt_sigma_of_one_lt h1C
  have hlt2 := lt_sigma_of_one_lt h1D
  have hxy : σ 1 (partPow n C) * σ 1 (partPow n (n.primeFactors \ C)) =
      2 * (partPow n (n.primeFactors \ C) * partPow n C) := by
    rw [mul_comm, ← hσsplit, ← hsplit, ← hnS, hσ]
  have hlt := aux_lt (by omega) hxy hlt2
  exact no_dvd_between hlt1 hlt hdvd

/-- **L3**: for `n > 1` with `σ n = 2 n`, the `σ`-digraph on `n.primeFactors` is strongly
connected: any prime divisor reaches any other. -/
theorem sigma_graph_strongly_connected {n : ℕ} (hn : 1 < n) (hσ : σ 1 n = 2 * n) :
    ∀ u ∈ n.primeFactors, ∀ v ∈ n.primeFactors, Relation.ReflTransGen (sigmaEdge n) u v := by
  classical
  intro u hu v hv
  let C : Finset ℕ := n.primeFactors.filter fun w => Relation.ReflTransGen (sigmaEdge n) u w
  have hCsub : C ⊆ n.primeFactors := Finset.filter_subset _ _
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩
  have hcl : ∀ q ∈ C, ∀ r ∈ n.primeFactors, r ∣ σ 1 (q ^ n.factorization q) → r ∈ C := by
    intro q hq r hr hdvd
    obtain ⟨hqS, hqr⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hr, hqr.tail ⟨hqS, hr, hdvd⟩⟩
  have hall := closed_eq_primeFactors (by omega) hσ hCsub ⟨u, huC⟩ hcl
  have hvC : v ∈ C := by rw [hall]; exact hv
  exact (Finset.mem_filter.mp hvC).2

/-- **L3 for perfect numbers** (in particular odd perfect numbers). -/
theorem sigma_graph_strongly_connected_of_perfect {n : ℕ} (hperf : Nat.Perfect n) :
    ∀ u ∈ n.primeFactors, ∀ v ∈ n.primeFactors, Relation.ReflTransGen (sigmaEdge n) u v := by
  have hσ : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hn : 1 < n := by
    rcases Nat.lt_or_ge 1 n with h | h
    · exact h
    · have : n = 1 := by have := hperf.2; omega
      subst this
      simp at hσ
  exact sigma_graph_strongly_connected hn hσ


/-! ### L4 — primes dividing `(x ^ (ℓ ^ c) - 1) / (x - 1)` -/

/-- **L4 (core)**: a prime `r ≠ ℓ` dividing `∑_{i < ℓ ^ c} x ^ i` satisfies `r ≡ 1 [ℓ]`. -/
theorem dvd_pred_of_prime_dvd_geom_sum {ℓ c x r : ℕ} (hℓ : ℓ.Prime)
    (hr : r.Prime) (hrℓ : r ≠ ℓ) (h : r ∣ ∑ i ∈ range (ℓ ^ c), x ^ i) : ℓ ∣ r - 1 := by
  have := Fact.mk hr
  have h0 : ((∑ i ∈ range (ℓ ^ c), x ^ i : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  have h1 : (x : ZMod r) ^ (ℓ ^ c) = 1 := by
    have := geom_sum_mul (x : ZMod r) (ℓ ^ c)
    rw [h0, zero_mul] at this
    exact sub_eq_zero.mp this.symm
  have hy0 : (x : ZMod r) ≠ 0 := by
    intro hy
    rw [hy, zero_pow (pow_ne_zero c hℓ.ne_zero)] at h1
    exact zero_ne_one h1
  by_cases hy1 : (x : ZMod r) = 1
  · exfalso
    rw [hy1] at h0
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h0
    have h2 : ((ℓ ^ c : ℕ) : ZMod r) = 0 := by exact_mod_cast h0
    have h3 : r ∣ ℓ ^ c := (ZMod.natCast_eq_zero_iff _ _).1 h2
    exact hrℓ ((Nat.prime_dvd_prime_iff_eq hr hℓ).1 (hr.dvd_of_dvd_pow h3))
  · have hord : orderOf (x : ZMod r) ∣ ℓ ^ c := orderOf_dvd_of_pow_eq_one h1
    obtain ⟨j, _, hj'⟩ := (Nat.dvd_prime_pow hℓ).1 hord
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero, orderOf_eq_one_iff] at hj'
      exact hy1 hj'
    have hℓo : ℓ ∣ orderOf (x : ZMod r) := by
      rw [hj']
      exact dvd_pow_self ℓ hj0
    exact hℓo.trans (ZMod.orderOf_dvd_card_sub_one hy0)


/-- Splitting a geometric sum of length `ℓ * k`. -/
theorem sum_range_mul_eq (q k ℓ : ℕ) :
    ∑ i ∈ range (ℓ * k), q ^ i = (∑ i ∈ range ℓ, (q ^ k) ^ i) * ∑ j ∈ range k, q ^ j := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, add_mul]
    congr 1
    rw [← pow_mul, mul_comm k ℓ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_add]

private theorem sigma_pow_dvd_sigma {n q : ℕ} (hn : n ≠ 0) (hq : q ∈ n.primeFactors) :
    σ 1 (q ^ n.factorization q) ∣ σ 1 n := by
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn]
    rfl
  rw [hprod]
  exact Finset.dvd_prod_of_mem (fun q => σ 1 (q ^ n.factorization q)) hq

/-- The cyclotomic-type cofactor `Q_ℓ(q) = ∑_{i < ℓ} (q ^ ((a_q + 1) / ℓ)) ^ i`
`= (q ^ (a_q + 1) - 1) / (q ^ ((a_q + 1) / ℓ) - 1)` (when `ℓ ∣ a_q + 1`). -/
@[expose] def sigmaQ (n ℓ q : ℕ) : ℕ :=
  ∑ i ∈ range ℓ, (q ^ ((n.factorization q + 1) / ℓ)) ^ i

theorem sigmaQ_ne_zero (n ℓ q : ℕ) (hℓ : ℓ ≠ 0) : sigmaQ n ℓ q ≠ 0 := by
  unfold sigmaQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
  rw [sum_range_succ']
  simp

/-- `Q_ℓ(q) ∣ σ(q ^ a_q)` when `ℓ ∣ a_q + 1`. -/
theorem sigmaQ_dvd_sigma {n ℓ q : ℕ} (hqp : q.Prime) (hdiv : ℓ ∣ n.factorization q + 1) :
    sigmaQ n ℓ q ∣ σ 1 (q ^ n.factorization q) := by
  obtain ⟨k, hk⟩ := hdiv
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    omega
  have hk' : (n.factorization q + 1) / ℓ = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hℓ0)
  have hσq : σ 1 (q ^ n.factorization q) =
      (∑ i ∈ range ℓ, (q ^ k) ^ i) * ∑ j ∈ range k, q ^ j := by
    rw [sigma_one_apply_prime_pow hqp, hk, sum_range_mul_eq]
  unfold sigmaQ
  rw [hk', hσq]
  exact dvd_mul_right _ _

/-- `Q_ℓ(q) ≠ 1` for `ℓ ≥ 2` prime `q`, `ℓ ∣ a_q + 1`. -/
theorem sigmaQ_ne_one {n ℓ q : ℕ} (hqp : q.Prime) (hℓ : 2 ≤ ℓ)
    (hdiv : ℓ ∣ n.factorization q + 1) : sigmaQ n ℓ q ≠ 1 := by
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  have hk' : (n.factorization q + 1) / ℓ = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (by omega)
  obtain ⟨m, hm⟩ : ∃ m, ℓ = m + 2 := ⟨ℓ - 2, by omega⟩
  have hx : 2 ≤ q ^ k := by
    calc 2 ≤ q := hqp.two_le
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right hqp.pos (Nat.pos_of_ne_zero hk0)
  have h1 : (q ^ k) ^ (m + 1) ≥ 2 := le_trans hx (Nat.le_self_pow (by omega) _)
  unfold sigmaQ
  rw [hk', hm, sum_range_succ, sum_range_succ]
  omega

/-- Prime factors of `Q_ℓ(q)` divide `n` and are `≡ 1 [ℓ]` (when `ℓ ∤ n`). -/
theorem prime_dvd_sigmaQ {n ℓ q r : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓn : ¬ ℓ ∣ n) (hq : q ∈ n.primeFactors)
    (hdiv : ℓ ∣ n.factorization q + 1) (hr : r.Prime) (hrQ : r ∣ sigmaQ n ℓ q) :
    r ∣ n ∧ r % ℓ = 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hdvd2n : r ∣ 2 * n := by
    rw [← hσ]
    exact hrQ.trans ((sigmaQ_dvd_sigma hqp hdiv).trans (sigma_pow_dvd_sigma hn hq))
  have hrℓ : r ≠ ℓ := by
    rintro rfl
    rcases (Nat.Prime.dvd_mul hℓ).1 hdvd2n with h2 | h2
    · exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h2)
    · exact hℓn h2
  obtain ⟨k, hk⟩ := hdiv
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hk' : (n.factorization q + 1) / ℓ = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hℓ0)
  have hmod : ℓ ∣ r - 1 := by
    refine dvd_pred_of_prime_dvd_geom_sum (c := 1) (x := q ^ k) hℓ hr hrℓ ?_
    rw [pow_one]
    unfold sigmaQ at hrQ
    rwa [hk'] at hrQ
  have hr_ne2 : r ≠ 2 := by
    intro h
    rw [h] at hmod
    have : ℓ ∣ 1 := by simpa using hmod
    exact hℓ.one_lt.ne' (Nat.dvd_one.1 this)
  have hrn : r ∣ n := by
    rcases (Nat.Prime.dvd_mul hr).1 hdvd2n with h2 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 h2) hr_ne2
    · exact h2
  refine ⟨hrn, ?_⟩
  obtain ⟨t, ht⟩ := hmod
  have hge := hr.one_lt
  have : r = ℓ * t + 1 := by omega
  rw [this, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt hℓ.one_lt

/-- **L4 (OPN corollary)**: if `σ n = 2 n`, `ℓ` is an odd prime with `ℓ ∤ n`, and `ℓ ∣ a_q + 1` for
some prime `q ∣ n`, then some prime `r ≡ 1 [ℓ]` divides `n` (and `σ(q ^ a_q)`). -/
theorem exists_prime_dvd_mod_one {n ℓ q : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓn : ¬ ℓ ∣ n) (hq : q ∈ n.primeFactors)
    (hdiv : ℓ ∣ n.factorization q + 1) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % ℓ = 1 ∧ r ∣ σ 1 (q ^ n.factorization q) := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hQ1 := sigmaQ_ne_one (n := n) hqp hℓ.two_le hdiv
  have hr := Nat.minFac_prime hQ1
  have hrQ := Nat.minFac_dvd (sigmaQ n ℓ q)
  obtain ⟨h1, h2⟩ := prime_dvd_sigmaQ hn hσ hℓ hℓ2 hℓn hq hdiv hr hrQ
  exact ⟨_, hr, h1, h2, hrQ.trans (sigmaQ_dvd_sigma hqp hdiv)⟩

/-- **L4 (product law)**: if `σ n = 2 n`, `ℓ` odd prime, `ℓ ∤ n`, then
`∏_{q : ℓ ∣ a_q + 1} Q_ℓ(q)` divides `∏_{r ∣ n, r ≡ 1 [ℓ]} r ^ a_r`. -/
theorem prod_sigmaQ_dvd {n ℓ : ℕ} (hn : n ≠ 0) (hσ : σ 1 n = 2 * n)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓn : ¬ ℓ ∣ n) :
    ∏ q ∈ n.primeFactors.filter (fun q => ℓ ∣ n.factorization q + 1), sigmaQ n ℓ q ∣
      partPow n (n.primeFactors.filter fun r => r % ℓ = 1) := by
  classical
  set T := n.primeFactors.filter (fun q => ℓ ∣ n.factorization q + 1) with hT
  set U := n.primeFactors.filter (fun r => r % ℓ = 1) with hU
  have hUsub : U ⊆ n.primeFactors := Finset.filter_subset _ _
  have hTsub : T ⊆ n.primeFactors := Finset.filter_subset _ _
  have hQne : ∀ q ∈ T, sigmaQ n ℓ q ≠ 0 := fun q _ => sigmaQ_ne_zero n ℓ q hℓ.ne_zero
  have hL0 : ∏ q ∈ T, sigmaQ n ℓ q ≠ 0 := Finset.prod_ne_zero_iff.mpr hQne
  have hprod : σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn]
    rfl
  have hLdvd : ∏ q ∈ T, sigmaQ n ℓ q ∣ 2 * n := by
    rw [← hσ, hprod]
    refine (Finset.prod_dvd_prod_of_dvd (sigmaQ n ℓ)
      (fun q => σ 1 (q ^ n.factorization q)) fun q hq => ?_).trans ?_
    · exact sigmaQ_dvd_sigma (Nat.prime_of_mem_primeFactors (hTsub hq))
        (Finset.mem_filter.mp hq).2
    · exact Finset.prod_dvd_prod_of_subset _ _ _ hTsub
  refine (Nat.factorization_le_iff_dvd hL0 (partPow_ne_zero hUsub)).mp ?_
  intro r
  by_cases hr : r.Prime
  · by_cases hrU : r ∈ U
    · rw [factorization_partPow hUsub]
      simp only [hrU, ↓reduceIte]
      have h2 := (Nat.factorization_le_iff_dvd hL0 (mul_ne_zero two_ne_zero hn)).mpr hLdvd r
      rw [Nat.factorization_mul two_ne_zero hn, add_apply, Nat.prime_two.factorization,
        Finsupp.single_apply] at h2
      have hr2 : r ≠ 2 := by
        rintro rfl
        have := (Finset.mem_filter.mp hrU).2
        have h3 : ℓ ≠ 0 := hℓ.ne_zero
        have h4 := hℓ.two_le
        have h5 : 3 ≤ ℓ := by omega
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega
      simpa [hr2] using h2
    · have : (∏ q ∈ T, sigmaQ n ℓ q).factorization r = 0 := by
        by_contra hne
        have hdvd : r ∣ ∏ q ∈ T, sigmaQ n ℓ q := Nat.dvd_of_factorization_pos hne
        obtain ⟨q, hqT, hrq⟩ := hr.prime.exists_mem_finset_dvd hdvd
        obtain ⟨hqS, hqdiv⟩ := Finset.mem_filter.mp hqT
        obtain ⟨h1, h2⟩ := prime_dvd_sigmaQ hn hσ hℓ hℓ2 hℓn hqS hqdiv hr hrq
        exact hrU (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, h1, hn⟩, h2⟩)
      rw [this]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hr]
    exact Nat.zero_le _

end Strategy.Proofs
