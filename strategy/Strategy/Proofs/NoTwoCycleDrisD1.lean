module

public import Strategy.CanonicalForm
public import Strategy.Proofs.NoTwoCycleDris
public import Strategy.Proofs.NagellLjunggren
public import Assumptions.Proofs.Euler
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# General-`H` polynomial bound (`notwo_D1`), `α = 5` specialization, and large-`q` Dris bound

Proves unconditionally (zero `sorry`, zero `axiom`):

1. `notwo_D1`: for every odd perfect parametrization `P`,
   `4 * 9 ^ (P.α - 1) * P.p ^ (2 * P.α + 1) < 625 * 16 ^ (P.α - 1) * P.m ^ 4`.
2. `notwo_D2_alpha_five`: when `P.α = 5`,
   `P.p ^ 11 < 1561 * P.m ^ 4 ∧ P.p ^ 21 < 1561 * n ^ 2`.
3. `notwo_B2_large_q_dris`: when `5 ≤ P.α`, `pivotSet P = {q}`, and `P.p + 2 ≤ q`,
   the full Dris inequality `P.p ^ P.α < P.m` holds.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped sigma

/-! ### Block 1 — `S`-part splitting and geometric-sum bounds -/

/-- `S`-part decomposition of a nonzero natural number `n`. -/
theorem notwo_split_part (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) {n : ℕ} (hn : n ≠ 0) :
    ∃ w : ℕ, 0 < w ∧ n = (∏ q ∈ S, q ^ n.factorization q) * w ∧ ∀ r ∈ S, ¬ r ∣ w := by
  classical
  refine ⟨∏ q ∈ n.primeFactors \ S, q ^ n.factorization q, ?_, ?_, ?_⟩
  · exact Finset.prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1).pos _
  · have h1 : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn
    have h2 : ∏ q ∈ S, q ^ n.factorization q =
        ∏ q ∈ n.primeFactors ∩ S, q ^ n.factorization q := by
      symm
      apply Finset.prod_subset Finset.inter_subset_right
      intro q hqS hqn
      have hnd : ¬ q ∣ n := fun hd =>
        hqn (Finset.mem_inter.2 ⟨Nat.mem_primeFactors.2 ⟨hS q hqS, hd, hn⟩, hqS⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    rw [h2, Finset.prod_inter_mul_prod_sdiff, h1]
  · intro r hr hrd
    obtain ⟨q, hq, hrq⟩ := (hS r hr).prime.exists_mem_finset_dvd hrd
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.1 hq).1
    have : r = q := (Nat.prime_dvd_prime_iff_eq (hS r hr) hqp).1 ((hS r hr).dvd_of_dvd_pow hrq)
    exact (Finset.mem_sdiff.1 hq).2 (this ▸ hr)

/-- Even-length geometric sum factorization `∑_{i < 2t} p^i = (1 + p) ∑_{j < t} (p^2)^j`. -/
theorem notwo_geom_two (p t : ℕ) :
    ∑ i ∈ range (2 * t), p ^ i = (1 + p) * ∑ j ∈ range t, (p ^ 2) ^ j := by
  induction t with
  | zero => simp only [mul_zero, range_zero, sum_empty]
  | succ t ih =>
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ _ t]
    ring

/-- Geometric sum identity `(∑_{j < t} (d + 1)^j) * d + 1 = (d + 1)^t`. -/
theorem notwo_geom_d (d t : ℕ) : (∑ j ∈ range t, (d + 1) ^ j) * d + 1 = (d + 1) ^ t := by
  induction t with
  | zero => simp only [range_zero, sum_empty, zero_mul, zero_add, pow_zero]
  | succ t ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [ih]

/-- `24 R < 25 p^(2t-2)` for `R = ∑_{j<t} p^{2j}`, `p ≥ 5`, `1 ≤ t`. -/
theorem notwo_R_bound {p t : ℕ} (hp5 : 5 ≤ p) (ht : 1 ≤ t) :
    24 * ∑ j ∈ range t, (p ^ 2) ^ j < 25 * p ^ (2 * t - 2) := by
  obtain ⟨d, hd⟩ : ∃ d, p ^ 2 = d + 1 :=
    ⟨p ^ 2 - 1, by have : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega); omega⟩
  have h25 : 25 ≤ p ^ 2 := by nlinarith
  rw [hd]
  have hg := notwo_geom_d d t
  have hY : (d + 1) ^ t = (d + 1) * p ^ (2 * t - 2) := by
    rw [← hd, ← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hY] at hg
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ j ∈ range t, (d + 1) ^ j := ⟨_, rfl⟩
  rw [← hR] at hg ⊢
  have hdpos : 0 < d := by omega
  have h1 : R * d < (d + 1) * p ^ (2 * t - 2) := by omega
  have h2 : 24 * (R * d) < 24 * ((d + 1) * p ^ (2 * t - 2)) := by omega
  have h3 : 24 * ((d + 1) * p ^ (2 * t - 2)) ≤ 25 * d * p ^ (2 * t - 2) := by
    have : 24 * (d + 1) ≤ 25 * d := by omega
    calc 24 * ((d + 1) * p ^ (2 * t - 2)) = (24 * (d + 1)) * p ^ (2 * t - 2) := by ring
      _ ≤ (25 * d) * p ^ (2 * t - 2) := Nat.mul_le_mul_right _ this
  have h4 : d * (24 * R) < d * (25 * p ^ (2 * t - 2)) := by
    calc d * (24 * R) = 24 * (R * d) := by ring
      _ < 24 * ((d + 1) * p ^ (2 * t - 2)) := h2
      _ ≤ 25 * d * p ^ (2 * t - 2) := h3
      _ = d * (25 * p ^ (2 * t - 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_left h4

/-! ### Block 2 — Per-prime congruences, `J₁` split, and product bounds -/

/-- The `J₁` condition for a prime `q ∈ S₀`. -/
@[expose] def notwoJ (q c a k : ℕ) : Prop := Even a ∧ 2 ≤ c ∧ (q - 1) * k + 1 = q ^ c

/-- Integer characterization of `notwoJ`. -/
theorem notwoJ_iff {q c a k : ℕ} (hq1 : 1 ≤ q) :
    notwoJ q c a k ↔ Even a ∧ 2 ≤ c ∧ ((q : ℤ) - 1) * k + 1 = (q : ℤ) ^ c := by
  unfold notwoJ
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h
    have := congrArg (Nat.cast : ℕ → ℤ) h
    push_cast [Nat.cast_sub hq1] at this
    exact this
  · intro h
    have : (((q - 1) * k + 1 : ℕ) : ℤ) = ((q ^ c : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hq1]; exact h
    exact_mod_cast this

/-- Per-prime bound (L3). -/
theorem notwo_prime_bound {q c a k : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hodd : Odd a → ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k - 1)
    (hev : Even a → ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k + 1)
    (hLj : Even a → k = 1 → 5 ≤ q → False) :
    (notwoJ q c a k ∧ q ^ c ≤ q * k) ∨
      (¬ notwoJ q c a k ∧ ((q = 3 ∧ q ^ c ≤ 3 * k) ∨ (5 ≤ q ∧ 3 * q ^ c ≤ 4 * k))) := by
  have hq35 : q = 3 ∨ 5 ≤ q := by
    rcases (by omega : q = 3 ∨ q = 4 ∨ 5 ≤ q) with h | h | h
    · exact Or.inl h
    · subst h; norm_num at hq
    · exact Or.inr h
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (q : ℤ) ^ c := ⟨_, rfl⟩
  have hMpos : 0 < M := by rw [hM]; positivity
  have hqZ : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hkZ : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hMge : (q : ℤ) ≤ M := by
    rw [hM]
    calc (q : ℤ) = (q : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℤ) ^ c := pow_le_pow_right₀ (by omega) hc
  have hq1 : ((q : ℤ) - 1) ∣ M - 1 := by
    have := sub_dvd_pow_sub_pow (q : ℤ) 1 c
    rw [one_pow] at this
    rw [hM]; exact this
  have hJiff := notwoJ_iff (q := q) (c := c) (a := a) (k := k) (by omega)
  rw [← hM] at hJiff
  rcases Nat.even_or_odd a with hae | hao
  · obtain ⟨j, hj⟩ := hev hae
    rw [← hM] at hj
    have hjpos : 0 < j := by
      by_contra h
      push Not at h
      nlinarith
    rcases (by omega : j = 1 ∨ 2 ≤ j) with hj1 | hj2
    · subst hj1
      rw [mul_one] at hj
      by_cases hc2 : 2 ≤ c
      · left
        refine ⟨hJiff.2 ⟨hae, hc2, hj⟩, ?_⟩
        have : M ≤ (q : ℤ) * k := by nlinarith
        rw [hM] at this
        exact_mod_cast this
      · right
        have hc1 : c = 1 := by omega
        subst hc1
        rw [pow_one] at hM
        have hk1 : k = 1 := by
          have : ((q : ℤ) - 1) * (k - 1) = 0 := by rw [hM] at hj; linarith
          rcases mul_eq_zero.1 this with h | h
          · omega
          · omega
        refine ⟨fun hJ => by have := hJ.2.1; omega, ?_⟩
        rcases hq35 with h3 | h5
        · left; refine ⟨h3, ?_⟩; subst hk1; subst h3; norm_num
        · exact (hLj hae hk1 h5).elim
    · right
      have hdiv : ((q : ℤ) - 1) ∣ j - 1 := by
        have h1 : ((q : ℤ) - 1) ∣ (M - 1) * j := dvd_mul_of_dvd_left hq1 j
        have h2 := dvd_sub (dvd_mul_right ((q : ℤ) - 1) (k : ℤ)) h1
        have h3 : ((q : ℤ) - 1) * k - (M - 1) * j = j - 1 := by linarith [hj]
        rwa [h3] at h2
      have hle := Int.le_of_dvd (by omega) hdiv
      have hMk : M ≤ k := by
        by_contra h
        push Not at h
        nlinarith
      refine ⟨fun hJ => ?_, ?_⟩
      · have h3 := (hJiff.1 hJ).2.2
        nlinarith
      · rcases hq35 with h3 | h5
        · left; refine ⟨h3, ?_⟩
          have : M ≤ 3 * (k : ℤ) := by omega
          rw [hM] at this; exact_mod_cast this
        · right; refine ⟨h5, ?_⟩
          have : 3 * M ≤ 4 * (k : ℤ) := by omega
          rw [hM] at this; exact_mod_cast this
  · right
    obtain ⟨j, hj⟩ := hodd hao
    rw [← hM] at hj
    have hjpos : 0 < j := by
      by_contra h
      push Not at h
      nlinarith
    have hdiv : ((q : ℤ) - 1) ∣ j + 1 := by
      have h1 : ((q : ℤ) - 1) ∣ (M - 1) * j := dvd_mul_of_dvd_left hq1 j
      have h2 := dvd_sub (dvd_mul_right ((q : ℤ) - 1) (k : ℤ)) h1
      have h3 : ((q : ℤ) - 1) * k - (M - 1) * j = j + 1 := by linarith [hj]
      rwa [h3] at h2
    have hle := Int.le_of_dvd (by omega) hdiv
    refine ⟨fun hJ => ?_, ?_⟩
    · exact (Nat.not_even_iff_odd.2 hao) hJ.1
    · rcases hq35 with h3 | h5
      · left; refine ⟨h3, ?_⟩
        subst h3
        have hj1 : 1 ≤ j := by push_cast at hle; omega
        have : M ≤ 3 * (k : ℤ) := by
          push_cast at hj
          nlinarith
        rw [hM] at this; exact_mod_cast this
      · right; refine ⟨h5, ?_⟩
        have h5Z : (5 : ℤ) ≤ q := by exact_mod_cast h5
        have : 3 * M ≤ 4 * (k : ℤ) := by
          by_contra h
          push Not at h
          have hj2 : (q : ℤ) - 2 ≤ j := by omega
          have h1 : M * ((q : ℤ) - 2) ≤ M * j := mul_le_mul_of_nonneg_left hj2 hMpos.le
          have h2 : (4 * (k : ℤ)) * ((q : ℤ) - 1) < 3 * M * ((q : ℤ) - 1) := by
            by_contra h'
            push Not at h'
            nlinarith
          nlinarith
        rw [hM] at this; exact_mod_cast this

/-- Congruences for a prime `q ∈ S₀` (L2). -/
theorem notwo_congr {p q e c a k : ℕ} (hq : q.Prime) (hc : c ≤ 2 * e)
    (hσ : σ 1 (q ^ (2 * e)) = p ^ a * k) (hpq : ((q : ℤ) ^ c) ∣ (p : ℤ) + 1) :
    (Odd a → ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k - 1) ∧
      (Even a → ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k + 1) := by
  have hid := notwo_sigma_mul_pred_int hq (2 * e)
  rw [hσ] at hid
  push_cast at hid
  have hpa : ((q : ℤ) ^ c) ∣ (p : ℤ) ^ a - (-1) ^ a := by
    have := sub_dvd_pow_sub_pow (p : ℤ) (-1) a
    rw [sub_neg_eq_add] at this
    exact hpq.trans this
  have h1 : ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k * ((p : ℤ) ^ a - (-1) ^ a) :=
    dvd_mul_of_dvd_right hpa _
  have h2 : ((q : ℤ) ^ c) ∣ (q : ℤ) ^ (2 * e + 1) := pow_dvd_pow _ (by omega)
  have h3 : ((q : ℤ) - 1) * k * ((p : ℤ) ^ a - (-1) ^ a) =
      ((q : ℤ) ^ (2 * e + 1) - 1) - ((q : ℤ) - 1) * k * (-1) ^ a := by
    rw [← hid]; ring
  rw [h3] at h1
  have h4 := dvd_sub h2 h1
  have h5 : (q : ℤ) ^ (2 * e + 1) - (((q : ℤ) ^ (2 * e + 1) - 1) - ((q : ℤ) - 1) * k * (-1) ^ a)
      = 1 + ((q : ℤ) - 1) * k * (-1) ^ a := by ring
  rw [h5] at h4
  constructor
  · intro ha
    rw [Odd.neg_one_pow ha] at h4
    have : ((q : ℤ) ^ c) ∣ -(((q : ℤ) - 1) * k - 1) := by
      have : -(((q : ℤ) - 1) * k - 1) = 1 + ((q : ℤ) - 1) * k * (-1) := by ring
      rw [this]; exact h4
    exact (dvd_neg).1 this
  · intro ha
    rw [Even.neg_one_pow ha] at h4
    have : 1 + ((q : ℤ) - 1) * k * 1 = ((q : ℤ) - 1) * k + 1 := by ring
    rw [this] at h4
    exact h4

/-- Auxiliary product bound when all factors satisfy the `4/3` bound. -/
theorem notwo_prod_aux (B : Finset ℕ) (x g k : ℕ → ℕ)
    (hB : ∀ q ∈ B, 3 * x q ≤ 4 * (g q * k q)) :
    3 ^ B.card * ∏ q ∈ B, x q ≤ 4 ^ B.card * ((∏ q ∈ B, g q) * ∏ q ∈ B, k q) := by
  have h1 : ∏ q ∈ B, (3 * x q) ≤ ∏ q ∈ B, (4 * (g q * k q)) :=
    Finset.prod_le_prod hB
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.prod_mul_distrib] at h1
  exact h1

/-- Product bound (L4 core): at most one prime (namely `3`) uses the weaker constant `9`. -/
theorem notwo_prod_bound (A : Finset ℕ) (x g k : ℕ → ℕ)
    (h4 : ∀ q ∈ A, q ≠ 3 → 3 * x q ≤ 4 * (g q * k q))
    (h9 : ∀ q ∈ A, 3 * x q ≤ 9 * (g q * k q)) :
    4 * 3 ^ A.card * ∏ q ∈ A, x q ≤ 9 * 4 ^ A.card * ((∏ q ∈ A, g q) * ∏ q ∈ A, k q) := by
  classical
  by_cases h3 : 3 ∈ A
  · have hcard : A.card = (A.erase 3).card + 1 := (Finset.card_erase_add_one h3).symm
    have hx := Finset.mul_prod_erase A x h3
    have hg := Finset.mul_prod_erase A g h3
    have hk := Finset.mul_prod_erase A k h3
    have hB := notwo_prod_aux (A.erase 3) x g k
      (fun q hq => h4 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
    have h39 := h9 3 h3
    rw [hcard, ← hx, ← hg, ← hk]
    calc 4 * 3 ^ ((A.erase 3).card + 1) * (x 3 * ∏ q ∈ A.erase 3, x q)
        = 4 * ((3 * x 3) * (3 ^ (A.erase 3).card * ∏ q ∈ A.erase 3, x q)) := by ring
      _ ≤ 4 * ((9 * (g 3 * k 3)) *
            (4 ^ (A.erase 3).card * ((∏ q ∈ A.erase 3, g q) * ∏ q ∈ A.erase 3, k q))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h39 hB)
      _ = 9 * 4 ^ ((A.erase 3).card + 1) *
            ((g 3 * ∏ q ∈ A.erase 3, g q) * (k 3 * ∏ q ∈ A.erase 3, k q)) := by ring
  · have hB := notwo_prod_aux A x g k
      (fun q hq => h4 q hq (fun h => h3 (h ▸ hq)))
    calc 4 * 3 ^ A.card * ∏ q ∈ A, x q = 4 * (3 ^ A.card * ∏ q ∈ A, x q) := by ring
      _ ≤ 4 * (4 ^ A.card * ((∏ q ∈ A, g q) * ∏ q ∈ A, k q)) := Nat.mul_le_mul_left _ hB
      _ ≤ 9 * 4 ^ A.card * ((∏ q ∈ A, g q) * ∏ q ∈ A, k q) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (4 ^ A.card) (by decide : 4 ≤ 9))

/-- Lifting `notwo_prod_bound` from cardinality `s ≤ α` to exponent `α - 1`. -/
theorem notwo_prod_bound_alpha {s α H0 M : ℕ} (hα : 1 ≤ α) (hs : s ≤ α)
    (h : 4 * 3 ^ s * H0 ≤ 9 * 4 ^ s * M) :
    3 ^ (α - 1) * H0 ≤ 3 * 4 ^ (α - 1) * M := by
  have h1 : 4 * 3 ^ α * H0 ≤ 9 * 4 ^ α * M := by
    have hpow3 : 3 ^ (α - s) * 3 ^ s = 3 ^ α := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have hpow4 : 4 ^ (α - s) * 4 ^ s = 4 ^ α := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    have h34 : 3 ^ (α - s) ≤ 4 ^ (α - s) := Nat.pow_le_pow_left (by decide) _
    calc 4 * 3 ^ α * H0 = 3 ^ (α - s) * (4 * 3 ^ s * H0) := by rw [← hpow3]; ring
      _ ≤ 3 ^ (α - s) * (9 * 4 ^ s * M) := Nat.mul_le_mul_left _ h
      _ ≤ 4 ^ (α - s) * (9 * 4 ^ s * M) := Nat.mul_le_mul_right _ h34
      _ = 9 * 4 ^ α * M := by rw [← hpow4]; ring
  have hα1 : α = (α - 1) + 1 := by omega
  rw [hα1] at h1
  have h12 : 12 * (3 ^ (α - 1) * H0) ≤ 12 * (3 * 4 ^ (α - 1) * M) := by
    calc 12 * (3 ^ (α - 1) * H0) = 4 * 3 ^ ((α - 1) + 1) * H0 := by ring
      _ ≤ 9 * 4 ^ ((α - 1) + 1) * M := h1
      _ = 12 * (3 * 4 ^ (α - 1) * M) := by ring
  exact Nat.le_of_mul_le_mul_left h12 (by decide)

/-- Pure `ℕ` final combination step for `notwo_D1`. -/
theorem notwo_D1_combine {α p H0 HR K0 G m : ℕ}
    (hα : 1 ≤ α) (hH0pos : 0 < H0) (hK0pos : 0 < K0) (hmpos : 0 < m)
    (hH0 : 3 ^ (α - 1) * H0 ≤ 3 * 4 ^ (α - 1) * (G * K0))
    (hG : G ^ 2 < p)
    (hmain : K0 * p ^ (2 * α) < 4 * H0 * HR * m ^ 2)
    (hR : 24 * HR < 25 * p ^ (α - 1)) :
    4 * 9 ^ (α - 1) * p ^ (2 * α + 1) < 625 * 16 ^ (α - 1) * m ^ 4 := by
  have h9pow : (3 ^ (α - 1)) ^ 2 = 9 ^ (α - 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h16pow : (4 ^ (α - 1)) ^ 2 = 16 ^ (α - 1) := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hH0sq : 9 ^ (α - 1) * H0 ^ 2 < 9 * 16 ^ (α - 1) * p * K0 ^ 2 := by
    have hsq := Nat.pow_le_pow_left hH0 2
    have hpos : 0 < 9 * 16 ^ (α - 1) * K0 ^ 2 :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by decide) _)) (pow_pos hK0pos 2)
    calc 9 ^ (α - 1) * H0 ^ 2 = (3 ^ (α - 1) * H0) ^ 2 := by rw [mul_pow, h9pow]
      _ ≤ (3 * 4 ^ (α - 1) * (G * K0)) ^ 2 := hsq
      _ = (9 * 16 ^ (α - 1) * K0 ^ 2) * G ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, h16pow]; ring
      _ < (9 * 16 ^ (α - 1) * K0 ^ 2) * p := Nat.mul_lt_mul_of_pos_left hG hpos
      _ = 9 * 16 ^ (α - 1) * p * K0 ^ 2 := by ring
  have hstep2 : 6 * K0 * p ^ (α + 1) < 25 * H0 * m ^ 2 := by
    have hHm : 0 < H0 * m ^ 2 := Nat.mul_pos hH0pos (pow_pos hmpos 2)
    have h6 : p ^ (α - 1) * (6 * K0 * p ^ (α + 1)) < p ^ (α - 1) * (25 * H0 * m ^ 2) := by
      have hp2α : p ^ (α - 1) * p ^ (α + 1) = p ^ (2 * α) := by
        rw [← pow_add]; congr 1; omega
      calc p ^ (α - 1) * (6 * K0 * p ^ (α + 1)) = 6 * (K0 * p ^ (2 * α)) := by
            rw [← hp2α]; ring
        _ < 6 * (4 * H0 * HR * m ^ 2) := Nat.mul_lt_mul_of_pos_left hmain (by decide)
        _ = (H0 * m ^ 2) * (24 * HR) := by ring
        _ < (H0 * m ^ 2) * (25 * p ^ (α - 1)) := Nat.mul_lt_mul_of_pos_left hR hHm
        _ = p ^ (α - 1) * (25 * H0 * m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left h6
  have hsq2 : (6 * K0 * p ^ (α + 1)) ^ 2 < (25 * H0 * m ^ 2) ^ 2 :=
    Nat.pow_lt_pow_left hstep2 (by decide)
  have hp2α2 : (p ^ (α + 1)) ^ 2 = p * p ^ (2 * α + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1; omega
  have hfin : (9 * K0 ^ 2 * p) * (4 * 9 ^ (α - 1) * p ^ (2 * α + 1)) <
      (9 * K0 ^ 2 * p) * (625 * 16 ^ (α - 1) * m ^ 4) := by
    have h9pos : 0 < 9 ^ (α - 1) := pow_pos (by decide) _
    have hm4pos : 0 < 625 * m ^ 4 := Nat.mul_pos (by decide) (pow_pos hmpos 4)
    calc (9 * K0 ^ 2 * p) * (4 * 9 ^ (α - 1) * p ^ (2 * α + 1))
        = 9 ^ (α - 1) * (6 * K0 * p ^ (α + 1)) ^ 2 := by
          rw [mul_pow, mul_pow, hp2α2]; ring
      _ < 9 ^ (α - 1) * (25 * H0 * m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left hsq2 h9pos
      _ = (625 * m ^ 4) * (9 ^ (α - 1) * H0 ^ 2) := by ring
      _ < (625 * m ^ 4) * (9 * 16 ^ (α - 1) * p * K0 ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hH0sq hm4pos
      _ = (9 * K0 ^ 2 * p) * (625 * 16 ^ (α - 1) * m ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin

/-! ### Block 3 — Pivot factorization bridge, Theorem D1, and `α = 5` corollary -/

/-- Pivot factorization bridge: extracts `K, T` from `notwo_general` on `pivotSet P` together with
the exact exponent sum `∑_{q ∈ S_p} a_q = P.α` and factorization `K = ∏_{q ∈ S_p} k_q`. -/
theorem notwo_pivot_factorization {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (H w : ℕ) (hHw : P.s * P.v ^ 2 = H * w)
    (hwS : ∀ r ∈ pivotSet P, ¬ r ∣ w)
    (hHS : ∀ r : ℕ, r.Prime → r ∣ H → r ∈ pivotSet P) :
    ∃ K T : ℕ, Odd (K * T) ∧
      (∑ q ∈ pivotSet P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α ∧
      K = ∏ q ∈ pivotSet P,
        (σ 1 (q ^ (2 * P.m.factorization q)) /
          P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ∧
      K * T * (P.p ^ P.α) ^ 2 < 4 * H * P.m ^ 2 := by
  classical
  have hp := P.hp_prime
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hSsub : pivotSet P ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hnS : ∀ q ∈ P.m.primeFactors, q ∉ pivotSet P →
      ¬ P.p ∣ σ 1 (q ^ (2 * P.m.factorization q)) := fun q hq hnq hd =>
    hnq (Finset.mem_filter.2 ⟨hq, hd⟩)
  obtain ⟨Q, b, K, T, _, _, hmQb, hQdef, hK, _, _, _, hKTodd, _, _, hA2⟩ :=
    notwo_general hodd P (pivotSet P) hSsub hnS H w hHw hwS hHS
  have hSpr : ∀ q ∈ pivotSet P, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (hSsub hq)
  have hcopQb : Nat.Coprime Q b := by
    refine Nat.coprime_of_dvd fun r hr hrQ hrb => ?_
    rw [hQdef] at hrQ
    obtain ⟨q, hqS, hrq⟩ := hr.prime.exists_mem_finset_dvd hrQ
    have hr_eq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr (hSpr q hqS)).1 (hr.dvd_of_dvd_pow hrq)
    subst hr_eq
    have hrQ' : r ^ P.m.factorization r ∣ Q := by
      rw [hQdef]; exact Finset.dvd_prod_of_mem _ hqS
    have hrm : r ^ (P.m.factorization r + 1) ∣ P.m := by
      rw [pow_succ]
      conv_rhs => rw [hmQb]
      exact mul_dvd_mul hrQ' hrb
    have hle := (hr.pow_dvd_iff_le_factorization hm0).1 hrm
    omega
  have hσm : σ 1 (P.m ^ 2) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by
    rw [hmQb, mul_pow]
    exact isMultiplicative_sigma.map_mul_of_coprime (hcopQb.pow 2 2)
  have hpa0 : 0 < P.p ^ P.α := pow_pos hp.pos _
  have hKs : K * σ 1 (b ^ 2) = P.s * P.u ^ 2 := by
    have h1 : P.p ^ P.α * (K * σ 1 (b ^ 2)) = P.p ^ P.α * (P.s * P.u ^ 2) := by
      calc P.p ^ P.α * (K * σ 1 (b ^ 2)) = σ 1 (Q ^ 2) * σ 1 (b ^ 2) := by rw [hK]; ring
        _ = σ 1 (P.m ^ 2) := hσm.symm
        _ = P.p ^ P.α * (P.s * P.u ^ 2) := by rw [P.hsigma_m]; ring
    exact Nat.eq_of_mul_eq_mul_left hpa0 h1
  have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by
    show (P.s * P.u * P.v) ^ 2 = _; ring
  have hKcop : Nat.Coprime P.p K := by
    have hKdvd : K ∣ P.m ^ 2 := by
      rw [hm2, ← hKs]
      exact ⟨(P.s * P.v ^ 2) * σ 1 (b ^ 2), by ring⟩
    exact (P.hcop.pow_right 2).coprime_dvd_right hKdvd
  have hpndK : ¬ P.p ∣ K := (Nat.Prime.coprime_iff_not_dvd hp).1 hKcop
  have hK0 : K ≠ 0 := by
    rintro rfl
    exact hpndK (dvd_zero _)
  have hσQ : P.p ^ P.α * K = ∏ q ∈ pivotSet P, σ 1 (q ^ (2 * P.m.factorization q)) := by
    rw [← hK, hQdef]
    exact notwo_sigma_prod_sq (pivotSet P) hSpr _
  have hsum_a :
      (∑ q ∈ pivotSet P, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) = P.α := by
    have hfac := congrArg (fun x => x.factorization P.p) hσQ
    rw [Nat.factorization_mul hpa0.ne' hK0, add_apply, hp.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpndK, add_zero] at hfac
    rw [Nat.factorization_prod_apply (fun q hq => (notwo_sigma_pos (hSpr q hq) _).ne')] at hfac
    exact hfac.symm
  have hKprod : K = ∏ q ∈ pivotSet P,
      (σ 1 (q ^ (2 * P.m.factorization q)) /
        P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) := by
    have h1 : P.p ^ P.α * K = P.p ^ P.α * ∏ q ∈ pivotSet P,
        (σ 1 (q ^ (2 * P.m.factorization q)) /
          P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) := by
      rw [hσQ]
      have hsplit : ∀ q ∈ pivotSet P,
          σ 1 (q ^ (2 * P.m.factorization q)) =
            P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p *
              (σ 1 (q ^ (2 * P.m.factorization q)) /
                P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) := fun q _ =>
        (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
      rw [Finset.prod_congr rfl hsplit, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        hsum_a]
    exact Nat.eq_of_mul_eq_mul_left hpa0 h1
  exact ⟨K, T, hKTodd, hsum_a, hKprod, hA2⟩

/-- **Theorem D1**: Unconditional general-`H` bound
`4 * 9 ^ (P.α - 1) * P.p ^ (2 * P.α + 1) < 625 * 16 ^ (P.α - 1) * P.m ^ 4`. -/
theorem notwo_D1 {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n) :
    4 * 9 ^ (P.α - 1) * P.p ^ (2 * P.α + 1) < 625 * 16 ^ (P.α - 1) * P.m ^ 4 := by
  classical
  have _ := hperf
  have hp := P.hp_prime
  have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm0 : P.m ≠ 0 := hmpos.ne'
  -- Decompose `h = P.s * P.v ^ 2 = F₀ * R`
  set t : ℕ := (P.α + 1) / 2
  have ht1 : 1 ≤ t := by have := P.hα4; omega
  have h2t : 2 * t = P.α + 1 := by have := P.hα4; omega
  have h2t2 : 2 * t - 2 = P.α - 1 := by omega
  set F₀ : ℕ := (P.p + 1) / 2
  have h2F0 : 2 * F₀ = P.p + 1 := by have := P.hp4; omega
  have hF0pos : 0 < F₀ := by omega
  have hF0lt : F₀ < P.p := by omega
  set R : ℕ := ∑ j ∈ Finset.range t, (P.p ^ 2) ^ j
  have hRpos : 0 < R :=
    Finset.sum_pos (fun j _ => pow_pos (pow_pos hp.pos 2) j) ⟨0, Finset.mem_range.2 ht1⟩
  set h : ℕ := P.s * P.v ^ 2
  have hhpos : 0 < h := Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)
  have hhEq : h = F₀ * R := by
    have h1 : 2 * h = 2 * (F₀ * R) := by
      calc 2 * h = 2 * P.s * P.v ^ 2 := by ring
        _ = σ 1 (P.p ^ P.α) := P.hsigma_p.symm
        _ = ∑ i ∈ Finset.range (P.α + 1), P.p ^ i := sigma_one_apply_prime_pow hp
        _ = ∑ i ∈ Finset.range (2 * t), P.p ^ i := by rw [h2t]
        _ = (1 + P.p) * R := notwo_geom_two P.p t
        _ = 2 * (F₀ * R) := by rw [show 1 + P.p = 2 * F₀ by omega]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
  -- Pivot set and per-prime quantities
  set Sp : Finset ℕ := pivotSet P
  have hSsub : Sp ⊆ P.m.primeFactors := Finset.filter_subset _ _
  have hSpr : ∀ q ∈ Sp, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hSsub hq)
  set e : ℕ → ℕ := fun q => P.m.factorization q
  set a : ℕ → ℕ := fun q => (σ 1 (q ^ (2 * e q))).factorization P.p
  set k : ℕ → ℕ := fun q => σ 1 (q ^ (2 * e q)) / P.p ^ a q
  set c' : ℕ → ℕ := fun q => F₀.factorization q
  set H : ℕ := ∏ q ∈ Sp, q ^ h.factorization q
  obtain ⟨w, _, hHw, hwS⟩ := notwo_split_part Sp hSpr hhpos.ne'
  have hHS : ∀ r : ℕ, r.Prime → r ∣ H → r ∈ Sp := by
    intro r hr hrd
    obtain ⟨q, hqS, hrq⟩ := hr.prime.exists_mem_finset_dvd hrd
    have hreq : r = q :=
      (Nat.prime_dvd_prime_iff_eq hr (hSpr q hqS)).1 (hr.dvd_of_dvd_pow hrq)
    exact hreq ▸ hqS
  obtain ⟨K, T, hKTodd, hsum_a, hKprod, hA2⟩ := notwo_pivot_factorization hodd P H w hHw hwS hHS
  -- Split `H = H₀' * H_R`
  set S₀ : Finset ℕ := Sp.filter (fun q => q ∣ F₀)
  have hS0sub : S₀ ⊆ Sp := Finset.filter_subset _ _
  have hS0pr : ∀ q ∈ S₀, q.Prime := fun q hq => hSpr q (hS0sub hq)
  set H₀' : ℕ := ∏ q ∈ S₀, q ^ c' q
  set HR : ℕ := ∏ q ∈ Sp, q ^ R.factorization q
  have hHsplit : H = H₀' * HR := by
    have hfac : ∀ q ∈ Sp, q ^ h.factorization q = q ^ c' q * q ^ R.factorization q := by
      intro q _
      rw [hhEq, Nat.factorization_mul hF0pos.ne' hRpos.ne', add_apply, pow_add]
    have hF0part : ∏ q ∈ Sp, q ^ c' q = H₀' := by
      symm
      apply Finset.prod_subset hS0sub
      intro q hqS hqn0
      have hnd : ¬ q ∣ F₀ := fun hd => hqn0 (Finset.mem_filter.2 ⟨hqS, hd⟩)
      rw [show c' q = 0 from Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]
    calc H = ∏ q ∈ Sp, (q ^ c' q * q ^ R.factorization q) := Finset.prod_congr rfl hfac
      _ = (∏ q ∈ Sp, q ^ c' q) * HR := Finset.prod_mul_distrib
      _ = H₀' * HR := by rw [hF0part]
  have hH0pos : 0 < H₀' := Finset.prod_pos fun q hq => pow_pos (hS0pr q hq).pos _
  have hH0leF0 : H₀' ≤ F₀ := by
    obtain ⟨w0, _, hw0, _⟩ := notwo_split_part S₀ hS0pr hF0pos.ne'
    exact Nat.le_of_dvd hF0pos ⟨w0, hw0⟩
  have hHRleR : HR ≤ R := by
    obtain ⟨wR, _, hwR, _⟩ := notwo_split_part Sp hSpr hRpos.ne'
    exact Nat.le_of_dvd hRpos ⟨wR, hwR⟩
  have h24HR : 24 * HR < 25 * P.p ^ (P.α - 1) := by
    have hRlt := notwo_R_bound hp5 ht1
    rw [h2t2] at hRlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 24 hHRleR) hRlt
  -- Bounds on `K₀` and `S₀.card`
  set K₀ : ℕ := ∏ q ∈ S₀, k q
  have hkpos : ∀ q ∈ Sp, 1 ≤ k q := by
    intro q hq
    have hσ := notwo_sigma_pos (hSpr q hq) (2 * e q)
    have hmul : P.p ^ a q * k q = σ 1 (q ^ (2 * e q)) := Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
    rcases Nat.eq_zero_or_pos (k q) with h0 | hpos
    · rw [h0, mul_zero] at hmul; omega
    · exact hpos
  have hK0pos : 0 < K₀ := Finset.prod_pos fun q hq => hkpos q (hS0sub hq)
  have hK0leK : K₀ ≤ K := by
    rw [hKprod, ← Finset.prod_sdiff hS0sub]
    have h1 : 1 ≤ ∏ q ∈ Sp \ S₀, k q :=
      Finset.one_le_prod fun q hq => hkpos q (Finset.mem_sdiff.1 hq).1
    calc K₀ = 1 * K₀ := (one_mul K₀).symm
      _ ≤ (∏ q ∈ Sp \ S₀, k q) * K₀ := Nat.mul_le_mul_right K₀ h1
  have hS0card : S₀.card ≤ P.α := by
    have h1 : S₀.card ≤ Sp.card := Finset.card_le_card hS0sub
    have h2 : Sp.card ≤ ∑ q ∈ Sp, a q := by
      have ha1 : ∀ q ∈ Sp, 1 ≤ a q := fun q hq =>
        Nat.Prime.factorization_pos_of_dvd hp (notwo_sigma_pos (hSpr q hq) _).ne'
          (Finset.mem_filter.1 hq).2
      calc Sp.card = ∑ _q ∈ Sp, 1 := by simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ q ∈ Sp, a q := Finset.sum_le_sum ha1
    exact le_trans h1 (le_trans h2 hsum_a.le)
  -- Per-prime bound on `S₀` and `J₁` split
  have hmn : P.m ∣ n :=
    (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
  have hm2 : P.m ^ 2 = h * (P.s * P.u ^ 2) := by
    show (P.s * P.u * P.v) ^ 2 = _; ring
  have hpb : ∀ q ∈ S₀,
      (notwoJ q (c' q) (a q) (k q) ∧ q ^ c' q ≤ q * k q) ∨
        (¬ notwoJ q (c' q) (a q) (k q) ∧
          ((q = 3 ∧ q ^ c' q ≤ 3 * k q) ∨ (5 ≤ q ∧ 3 * q ^ c' q ≤ 4 * k q))) := by
    intro q hq0
    have hqS : q ∈ Sp := hS0sub hq0
    have hqm : q ∈ P.m.primeFactors := hSsub hqS
    have hqp : q.Prime := hSpr q hqS
    have hqodd : Odd q := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans hmn)
    have hq3 : 3 ≤ q := by have := hqp.two_le; obtain ⟨r, hr⟩ := hqodd; omega
    have hqF0 : q ∣ F₀ := (Finset.mem_filter.1 hq0).2
    have hc1 : 1 ≤ c' q := Nat.Prime.factorization_pos_of_dvd hqp hF0pos.ne' hqF0
    have hcdF0 : q ^ c' q ∣ F₀ := Nat.ordProj_dvd F₀ q
    have hc2e : c' q ≤ 2 * e q := by
      have hcm : q ^ c' q ∣ P.m ^ 2 := by
        rw [hm2, hhEq]
        exact hcdF0.trans (dvd_mul_of_dvd_left (dvd_mul_right F₀ R) _)
      have hfac2 : (P.m ^ 2).factorization q = 2 * e q := by
        rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      rw [← hfac2]
      exact (hqp.pow_dvd_iff_le_factorization (pow_pos hmpos 2).ne').1 hcm
    have hσq : σ 1 (q ^ (2 * e q)) = P.p ^ a q * k q :=
      (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hpqZ : ((q : ℤ) ^ c' q) ∣ (P.p : ℤ) + 1 := by
      have h1 : q ^ c' q ∣ P.p + 1 := by rw [← h2F0]; exact hcdF0.mul_left 2
      have h2 := Int.natCast_dvd_natCast.2 h1
      push_cast at h2
      exact h2
    have hcongr := notwo_congr hqp hc2e hσq hpqZ
    have hLj : Even (a q) → k q = 1 → 5 ≤ q → False := by
      intro hae hk1 hq5
      obtain ⟨r, hr⟩ := hae
      have he1 : 1 ≤ e q :=
        Nat.Prime.factorization_pos_of_dvd hqp hm0 (Nat.dvd_of_mem_primeFactors hqm)
      have hx : σ 1 (q ^ (2 * e q + 1 - 1)) = (P.p ^ r) ^ 2 := by
        rw [Nat.add_sub_cancel, hσq, hk1, mul_one, hr, ← two_mul, mul_comm 2 r, pow_mul]
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp hq5 (odd_two_mul_add_one _)
        (by omega) hx
    exact notwo_prime_bound hqp hq3 hc1 (hkpos q hqS) hcongr.1 hcongr.2 hLj
  set J₁ : Finset ℕ := S₀.filter (fun q => notwoJ q (c' q) (a q) (k q))
  set g : ℕ → ℕ := fun q => if notwoJ q (c' q) (a q) (k q) then q else 1
  set G : ℕ := ∏ q ∈ J₁, q
  have hgprod : ∏ q ∈ S₀, g q = G := by
    have h1 : ∏ q ∈ S₀, (if notwoJ q (c' q) (a q) (k q) then q else 1) =
        ∏ q ∈ S₀.filter (fun q => notwoJ q (c' q) (a q) (k q)), q := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact h1
  have hprod0 := notwo_prod_bound S₀ (fun q => q ^ c' q) g k
    (fun q hq hne3 => by
      dsimp only [g]
      rcases hpb q hq with ⟨hJ, hle⟩ | ⟨hnJ, ⟨h3, _⟩ | ⟨_, hle⟩⟩
      · split_ifs; omega
      · exact (hne3 h3).elim
      · split_ifs; rw [one_mul]; exact hle)
    (fun q hq => by
      dsimp only [g]
      rcases hpb q hq with ⟨hJ, hle⟩ | ⟨hnJ, ⟨_, hle⟩ | ⟨_, hle⟩⟩
      · split_ifs; omega
      · split_ifs; rw [one_mul]; omega
      · split_ifs; rw [one_mul]; omega)
  rw [hgprod] at hprod0
  have hH0bound : 3 ^ (P.α - 1) * H₀' ≤ 3 * 4 ^ (P.α - 1) * (G * K₀) :=
    notwo_prod_bound_alpha hα1 hS0card hprod0
  -- Bound `G ^ 2 < P.p`
  have hGsq : G ^ 2 < P.p := by
    have hJ1sub : J₁ ⊆ S₀ := Finset.filter_subset _ _
    have hG2le : G ^ 2 ≤ H₀' := by
      calc G ^ 2 = ∏ q ∈ J₁, q ^ 2 := by rw [← Finset.prod_pow]
        _ ≤ ∏ q ∈ J₁, q ^ c' q := by
            refine Finset.prod_le_prod fun q hqJ => ?_
            have hqJ' := (Finset.mem_filter.1 hqJ).2
            exact Nat.pow_le_pow_right (hS0pr q (hJ1sub hqJ)).pos hqJ'.2.1
        _ ≤ ∏ q ∈ S₀, q ^ c' q := by
            rw [← Finset.prod_sdiff hJ1sub]
            have h1 : 1 ≤ ∏ q ∈ S₀ \ J₁, q ^ c' q :=
              Finset.one_le_prod fun q hq =>
                Nat.one_le_pow _ _ (hS0pr q (Finset.mem_sdiff.1 hq).1).pos
            calc ∏ q ∈ J₁, q ^ c' q = 1 * ∏ q ∈ J₁, q ^ c' q := (one_mul _).symm
              _ ≤ (∏ q ∈ S₀ \ J₁, q ^ c' q) * ∏ q ∈ J₁, q ^ c' q := Nat.mul_le_mul_right _ h1
    exact lt_of_le_of_lt (le_trans hG2le hH0leF0) hF0lt
  -- Bound `K₀ * P.p ^ (2 * P.α) < 4 * H₀' * HR * P.m ^ 2`
  have hT1 : 1 ≤ T := by
    obtain ⟨t', ht'⟩ := (Nat.odd_mul.1 hKTodd).2
    omega
  have hmain : K₀ * P.p ^ (2 * P.α) < 4 * H₀' * HR * P.m ^ 2 := by
    have hK0KT : K₀ ≤ K * T := calc K₀ ≤ K := hK0leK
      _ = K * 1 := (mul_one K).symm
      _ ≤ K * T := Nat.mul_le_mul_left K hT1
    calc K₀ * P.p ^ (2 * P.α) = K₀ * (P.p ^ P.α) ^ 2 := by rw [← pow_mul, mul_comm P.α 2]
      _ ≤ K * T * (P.p ^ P.α) ^ 2 := Nat.mul_le_mul_right _ hK0KT
      _ < 4 * H * P.m ^ 2 := hA2
      _ = 4 * H₀' * HR * P.m ^ 2 := by rw [hHsplit]; ring
  exact notwo_D1_combine hα1 hH0pos hK0pos hmpos hH0bound hGsq hmain h24HR

/-- **Theorem D2**: Specialization of `notwo_D1` to `P.α = 5`. -/
theorem notwo_D2_alpha_five {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα : P.α = 5) :
    P.p ^ 11 < 1561 * P.m ^ 4 ∧ P.p ^ 21 < 1561 * n ^ 2 := by
  have hD1 := notwo_D1 hodd hperf P
  rw [hα] at hD1
  have h1 : 26244 * P.p ^ 11 < 26244 * (1561 * P.m ^ 4) := by
    have hD1' : 26244 * P.p ^ 11 < 40960000 * P.m ^ 4 := by
      simpa only [show 5 - 1 = 4 by decide, show 2 * 5 + 1 = 11 by decide,
        show 4 * 9 ^ 4 = 26244 by decide, show 625 * 16 ^ 4 = 40960000 by decide] using hD1
    have hcmp : 40960000 * P.m ^ 4 ≤ 26244 * (1561 * P.m ^ 4) := by
      calc 40960000 * P.m ^ 4 ≤ (26244 * 1561) * P.m ^ 4 :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 26244 * (1561 * P.m ^ 4) := by ring
    exact lt_of_lt_of_le hD1' hcmp
  have hpm : P.p ^ 11 < 1561 * P.m ^ 4 := Nat.lt_of_mul_lt_mul_left h1
  have hn2 : n ^ 2 = P.p ^ 10 * P.m ^ 4 := by
    conv_lhs => rw [P.hn_eq]
    rw [hα]
    show (P.p ^ 5 * P.m ^ 2) ^ 2 = P.p ^ 10 * P.m ^ 4
    ring
  have hpn : P.p ^ 21 < 1561 * n ^ 2 := by
    have hp10 : 0 < P.p ^ 10 := pow_pos P.hp_prime.pos 10
    calc P.p ^ 21 = P.p ^ 10 * P.p ^ 11 := by ring
      _ < P.p ^ 10 * (1561 * P.m ^ 4) := Nat.mul_lt_mul_of_pos_left hpm hp10
      _ = 1561 * (P.p ^ 10 * P.m ^ 4) := by ring
      _ = 1561 * n ^ 2 := by rw [hn2]
  exact ⟨hpm, hpn⟩

/-! ### Block 4 — Full Dris inequality for single large pivot (`S_p = {q}`, `q ≥ p + 2`) -/

/-- **Bonus strengthening (`notwo_B2_large_q_dris`)**:
If `5 ≤ P.α`, `pivotSet P = {q}`, and `P.p + 2 ≤ q`, then `P.p ^ P.α < P.m`. -/
theorem notwo_B2_large_q_dris {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : 5 ≤ P.α) {q : ℕ} (hS : pivotSet P = {q})
    (hq : P.p + 2 ≤ q) : P.p ^ P.α < P.m := by
  classical
  have hp := P.hp_prime
  obtain ⟨hqp, _, k, hk, hB1⟩ := notwo_B1 P hS
  have hm0 : P.m ≠ 0 := mul_ne_zero (mul_ne_zero P.hs_pos.ne' P.hu_pos.ne') P.hv_pos.ne'
  have hqS : q ∈ pivotSet P := by rw [hS]; exact Finset.mem_singleton_self q
  have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.1 hqS).1
  have hmn : P.m ∣ n :=
    (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
  have hqodd : Odd q := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans hmn)
  have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hq7 : 7 ≤ q := by omega
  have hq5 : 5 ≤ q := by omega
  obtain ⟨g, hg⟩ : ∃ g, q = g + 1 := ⟨q - 1, by omega⟩
  have hgz : (g : ℤ) = (q : ℤ) - 1 := by rw [hg]; push_cast; ring
  obtain ⟨c, hcdef⟩ : ∃ c, c = padicValNat q (P.s * P.v ^ 2) := ⟨_, rfl⟩
  rw [← hcdef] at hB1
  by_cases hc0 : c = 0
  · have hH : pivotH P = 1 := by
      rw [pivotH, hS, Finset.prod_singleton, ← hcdef, hc0, pow_zero]
    exact notwo_A3 hodd hperf P hα5 hH
  · have hh0 : P.s * P.v ^ 2 ≠ 0 := (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
    have hcd : q ^ c ∣ P.s * P.v ^ 2 := by
      rw [hcdef, Nat.padicValNat_def]; exact pow_multiplicity_dvd _ _
    have hHw : P.s * P.v ^ 2 = q ^ c * (P.s * P.v ^ 2 / q ^ c) := (Nat.mul_div_cancel' hcd).symm
    have hcfac : (P.s * P.v ^ 2).factorization q = c := by
      rw [hcdef, Nat.padicValNat_def]; exact Nat.factorization_def _ hqp
    have hwS : ∀ r ∈ ({q} : Finset ℕ), ¬ r ∣ P.s * P.v ^ 2 / q ^ c := by
      intro r hr
      rw [Finset.mem_singleton] at hr
      subst hr
      have := Nat.coprime_ordCompl hqp hh0
      rw [hcfac] at this
      exact (Nat.Prime.coprime_iff_not_dvd hqp).1 this
    have hHS : ∀ r : ℕ, r.Prime → r ∣ q ^ c → r ∈ ({q} : Finset ℕ) := by
      intro r hr hrd
      rw [Finset.mem_singleton]
      exact (Nat.prime_dvd_prime_iff_eq hr hqp).1 (hr.dvd_of_dvd_pow hrd)
    have hsub : ({q} : Finset ℕ) ⊆ P.m.primeFactors := by
      rw [Finset.singleton_subset_iff]; exact hqm
    have hnS : ∀ r ∈ P.m.primeFactors, r ∉ ({q} : Finset ℕ) →
        ¬ P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)) := by
      intro r hr hrq hd
      apply hrq
      rw [← hS]
      exact Finset.mem_filter.2 ⟨hr, hd⟩
    obtain ⟨Q, b, K, T, _, hb0, hmQb, hQdef, hK, hT, _, hKQ, hKTodd, _, haT, _⟩ :=
      notwo_general hodd P {q} hsub hnS (q ^ c) (P.s * P.v ^ 2 / q ^ c) hHw hwS hHS
    rw [Finset.prod_singleton] at hQdef
    have hQ2 : Q ^ 2 = q ^ (2 * P.m.factorization q) := by
      rw [hQdef, ← pow_mul, mul_comm]
    have hpa0 : 0 < P.p ^ P.α := pow_pos hp.pos _
    have hKk : K = k := by
      rw [hQ2, hk] at hK
      exact (Nat.eq_of_mul_eq_mul_left hpa0 hK).symm
    subst hKk
    have hT0 : 0 < T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · rw [h, mul_zero] at hT; exact absurd hT (pow_pos hb0 2).ne'
      · exact h
    have hKT : K ∣ T := by
      have hc1 : Nat.Coprime q K :=
        (notwo_coprime_sigma hqp (2 * P.m.factorization q)).coprime_dvd_right
          (hQ2 ▸ ⟨P.p ^ P.α, by rw [hK]; ring⟩)
      have hc2 : Nat.Coprime K (Q ^ 2) := by rw [hQ2]; exact hc1.symm.pow_right _
      refine hc2.dvd_of_dvd_mul_left ?_
      rw [← hKQ]; exact ⟨q ^ c * σ 1 (b ^ 2), by ring⟩
    have hKTle : K ≤ T := Nat.le_of_dvd hT0 hKT
    have hAK : P.p ^ P.α * K * g < q * Q ^ 2 := by
      have hid := notwo_sigma_mul_pred_int hqp (2 * P.m.factorization q)
      rw [hk] at hid
      push_cast at hid
      have hid' : ((P.p : ℤ) ^ P.α * K * g) = (q : ℤ) ^ (2 * P.m.factorization q + 1) - 1 := by
        rw [hgz]; exact hid
      have hz : ((P.p ^ P.α * K * g : ℕ) : ℤ) < ((q * Q ^ 2 : ℕ) : ℤ) := by
        push_cast
        have hQ2z : (Q : ℤ) ^ 2 = (q : ℤ) ^ (2 * P.m.factorization q) := by exact_mod_cast hQ2
        rw [hid', hQ2z]
        have : (q : ℤ) ^ (2 * P.m.factorization q + 1) = q * q ^ (2 * P.m.factorization q) := by
          ring
        linarith
      exact_mod_cast hz
    have hI : g * (K * T) * (P.p ^ P.α) ^ 2 < 2 * q * q ^ c * P.m ^ 2 := by
      have := Nat.mul_lt_mul'' hAK haT
      calc g * (K * T) * (P.p ^ P.α) ^ 2 = (P.p ^ P.α * K * g) * (P.p ^ P.α * T) := by ring
        _ < q * Q ^ 2 * (2 * q ^ c * b ^ 2) := this
        _ = 2 * q * q ^ c * P.m ^ 2 := by rw [hmQb, mul_pow]; ring
    have hdvdN : q ^ c ∣ g * K + P.p := by
      have h1 : ((q ^ c : ℕ) : ℤ) ∣ ((g * K + P.p : ℕ) : ℤ) := by
        push_cast; rw [hgz]; exact hB1
      exact Int.natCast_dvd_natCast.1 h1
    have hqc_le : q ^ c ≤ g * K + P.p := Nat.le_of_dvd (by omega) hdvdN
    have hqd : q ∣ g * K + P.p := (dvd_pow_self q hc0).trans hdvdN
    have hqdZ : (q : ℤ) ∣ (P.p : ℤ) - K := by
      have h1 : (q : ℤ) ∣ ((g * K + P.p : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hqd
      have h2 := dvd_sub h1 (dvd_mul_right (q : ℤ) (K : ℤ))
      have h3 : ((g * K + P.p : ℕ) : ℤ) - q * K = (P.p : ℤ) - K := by
        push_cast; rw [hgz]; ring
      rwa [h3] at h2
    have hKgt : P.p < K := by
      rcases lt_trichotomy K P.p with hlt | heq | hgt
      · exfalso
        have := Int.le_of_dvd (by omega) hqdZ
        omega
      · exfalso
        subst heq
        have hx : σ 1 (q ^ (2 * P.m.factorization q + 1 - 1)) = (P.p ^ ((P.α + 1) / 2)) ^ 2 := by
          rw [Nat.add_sub_cancel, hk, ← pow_mul]
          have : P.α + 1 = 2 * ((P.α + 1) / 2) := by have := P.hα4; omega
          rw [mul_comm ((P.α + 1) / 2) 2, ← this, pow_succ]
        have he1 : 1 ≤ P.m.factorization q :=
          Nat.Prime.factorization_pos_of_dvd hqp hm0 (Nat.dvd_of_mem_primeFactors hqm)
        exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp hq5 (odd_two_mul_add_one _)
          (by omega) hx
      · exact hgt
    have hK2q : 2 * q + P.p ≤ K := by
      have hqdN : q ∣ K - P.p := by
        have h1 : (q : ℤ) ∣ (K : ℤ) - P.p := by
          have := dvd_neg.2 hqdZ
          rwa [neg_sub] at this
        have h2 : ((q : ℕ) : ℤ) ∣ ((K - P.p : ℕ) : ℤ) := by
          rw [Nat.cast_sub hKgt.le]; exact h1
        exact Int.natCast_dvd_natCast.1 h2
      obtain ⟨r, hr⟩ := hqdN
      have hr1 : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with h0 | hpos
        · rw [h0, mul_zero] at hr; omega
        · exact hpos
      have hKodd : Odd K := (Nat.odd_mul.1 hKTodd).1
      have hKmod : K % 2 = 1 := Nat.odd_iff.1 hKodd
      have hpmod : P.p % 2 = 1 := by have := P.hp4; omega
      have hqmod : q % 2 = 1 := Nat.odd_iff.1 hqodd
      have hrmod : r % 2 = 0 := by
        have hsub : (K - P.p) % 2 = 0 := by omega
        rw [hr, Nat.mul_mod, hqmod] at hsub
        omega
      have hr2 : 2 ≤ r := by omega
      have h2qr : 2 * q ≤ q * r := by
        calc 2 * q = q * 2 := by ring
          _ ≤ q * r := Nat.mul_le_mul_left q hr2
      omega
    have hT2q : 2 * q + P.p ≤ T := le_trans hK2q hKTle
    have h2qgK : 2 * q ≤ g * K := by
      calc 2 * q ≤ 6 * q := by omega
        _ ≤ g * K := Nat.mul_le_mul (by omega) (by omega)
    have hcoeff : 2 * q * q ^ c ≤ g * (K * T) := by
      calc 2 * q * q ^ c ≤ 2 * q * (g * K + P.p) := Nat.mul_le_mul_left _ hqc_le
        _ = 2 * q * (g * K) + (2 * q) * P.p := by ring
        _ ≤ 2 * q * (g * K) + (g * K) * P.p :=
            Nat.add_le_add_left (Nat.mul_le_mul_right P.p h2qgK) _
        _ = g * K * (2 * q + P.p) := by ring
        _ ≤ g * K * T := Nat.mul_le_mul_left _ hT2q
        _ = g * (K * T) := by ring
    have hsq : (P.p ^ P.α) ^ 2 < P.m ^ 2 := by
      have h1 : (2 * q * q ^ c) * (P.p ^ P.α) ^ 2 < (2 * q * q ^ c) * P.m ^ 2 :=
        lt_of_le_of_lt (Nat.mul_le_mul_right _ hcoeff) hI
      exact Nat.lt_of_mul_lt_mul_left h1
    by_contra hcon
    have : P.m ^ 2 ≤ (P.p ^ P.α) ^ 2 := Nat.pow_le_pow_left (not_lt.1 hcon) 2
    omega

end Strategy.Proofs
