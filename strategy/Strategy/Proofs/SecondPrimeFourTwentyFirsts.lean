module

public import Assumptions.Proofs.Sylvester
public import Strategy.Proofs.OmegaSixComplete
public import Strategy.Proofs.TopPrimesEngine
public import Strategy.Proofs.ZelinskyAndRoberts
public import Strategy.Proofs.RadicalRegimeWorldRecord49_82
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# World-Record `P₂(n)^21 < 2700 * n^4`, Universal `P_k(n)`, and Top-`k` Prime Products (`49/82`)

Proves unconditionally and **100% over `ℕ`** (zero `ℝ`, zero `sorry`, zero `axiom`,
zero `native_decide`, zero new global `instance`):

1. **Headline World Record on `P₂(n)` (`4/21 ≈ 0.190476 < 1/5 = 0.200000`)**:
   - `odd_perfect_second_prime_pow_twentyone_lt`:
     `(nthLargestPrimeFactor n 2) ^ 21 < 2700 * n ^ 4`
     strictly shattering Zelinsky (2019) `P₂(n) ^ 5 < n`.
2. **Universal Pure-`ℕ` Bounds on `P₃(n)` and `P_k(n)` (`k ≥ 3`)**:
   - `odd_perfect_third_prime_pow_thirteen_lt`:
     `(nthLargestPrimeFactor n 3) ^ 13 < 28 * n ^ 2` (`2/13 < 1/6`).
   - `odd_perfect_kth_prime_pow_bound`:
     `3 ≤ k → k ≤ omega n → (nthLargestPrimeFactor n k) ^ (4 * k + 1) < 8 * k ^ 3 * n ^ 2`.
3. **Universal Top-`k` Prime Products (`49/82`), Tight Top-4 Upgrades, and Anti-Spoof Filter**:
   - `odd_perfect_top_k_primes_prod_pow_82_lt`:
     `(∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 82 < n ^ 49`.
   - `odd_perfect_top_four_primes_prod_tight`:
     unconditional `15 ^ 82 * (P₁ P₂ P₃ P₄) ^ 82 < n ^ 49` and conditional (under
     `NielsenOmegaGeTenStmt`) `692835 ^ 82 * (P₁ P₂ P₃ P₄) ^ 82 < n ^ 49`.
   - `descartesSpoof_second_prime_and_top_k_filter`:
     anti-spoof verification on Descartes' odd spoof `198585576189`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 0 — Shared pure-`ℕ` helpers (`_sp21`) -/

private theorem m_pos_sp21 {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem odd_of_dvd_odd_sp21 {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem prime_pow_lt_sigma_sp21 {q : ℕ} (hq : q.Prime) {e : ℕ} (he : 1 ≤ e) :
    q ^ e < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ]
  have hsum_pos : 0 < ∑ i ∈ Finset.range e, q ^ i :=
    Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr he⟩
  omega

private theorem sigma_prime_pow_two_eq_sp21 {q : ℕ} (hq : q.Prime) :
    σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]
  ring

private theorem two_mul_quad_lt_three_sq_sp21 {x : ℕ} (hx : 3 ≤ x) :
    2 * (x ^ 2 + x + 1) < 3 * x ^ 2 := by
  have h1 : 3 * x ≤ x * x := Nat.mul_le_mul_right x hx
  rw [sq]; omega

private theorem sigma_prime_pow_one_eq_sp21 {q : ℕ} (hq : q.Prime) :
    σ 1 q = q + 1 := by
  rw [sigma_one_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm, add_comm]

private theorem two_mul_sigma_lt_three_mul_sp21 {q : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (k : ℕ) :
    2 * σ 1 (q ^ k) < 3 * q ^ k := by
  have hgeom := sigma_one_prime_pow_geom_eq hq k
  have h1 : (q - 1) * σ 1 (q ^ k) < q * q ^ k := by
    rw [pow_succ'] at hgeom
    omega
  have hq_le : 2 * q ≤ 3 * (q - 1) := by omega
  have hmul : q * (2 * σ 1 (q ^ k)) < q * (3 * q ^ k) := by
    calc
      q * (2 * σ 1 (q ^ k)) = (2 * q) * σ 1 (q ^ k) := by ring
      _ ≤ 3 * (q - 1) * σ 1 (q ^ k) := Nat.mul_le_mul_right _ hq_le
      _ = 3 * ((q - 1) * σ 1 (q ^ k)) := by ring
      _ < 3 * (q * q ^ k) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
      _ = q * (3 * q ^ k) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem sigma_one_sq_prod_sp21 {b : ℕ} (hb : 0 < b) :
    σ 1 (b ^ 2) = ∏ r ∈ b.primeFactors, σ 1 (r ^ (2 * b.factorization r)) := by
  rw [sigma_one_eq_prod_primeFactors (pow_ne_zero 2 hb.ne'), Nat.primeFactors_pow b (by decide)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_pow, smul_apply, smul_eq_mul]

private theorem odd_sigma_one_sq_of_odd_sp21 {b : ℕ} (hb_odd : Odd b) : Odd (σ 1 (b ^ 2)) := by
  have hb_pos : 0 < b := by obtain ⟨k, rfl⟩ := hb_odd; omega
  rw [sigma_one_sq_prod_sp21 hb_pos]
  have hodd_prod : ∀ S : Finset ℕ, (∀ r ∈ S, Odd (σ 1 (r ^ (2 * b.factorization r)))) →
      Odd (∏ r ∈ S, σ 1 (r ^ (2 * b.factorization r))) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp only [Finset.prod_empty]; exact odd_one
    | insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun r hr ↦ h r (Finset.mem_insert_of_mem hr))
  refine hodd_prod b.primeFactors fun r hr ↦ ?_
  have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_od : Odd r := odd_of_dvd_odd_sp21 hb_odd (Nat.dvd_of_mem_primeFactors hr)
  rw [sigma_one_prime_pow hr_pr]
  have hsum_odd : ∀ k : ℕ, Odd (∑ i ∈ Finset.range (2 * k + 1), r ^ i) := by
    intro k
    induction k with
    | zero => simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]; exact odd_one
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ]
      have h1 : Odd (r ^ (2 * k + 1)) := hr_od.pow
      have h2 : Odd (r ^ (2 * k + 1 + 1)) := hr_od.pow
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := h1
      obtain ⟨w, hw⟩ := h2
      refine ⟨u + v + w + 1, ?_⟩
      rw [hu, hv, hw]; ring
  exact hsum_odd (b.factorization r)

private theorem prime_dvd_finset_prod_sp21 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private theorem prime_sq_dvd_finset_prod_sp21 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p ^ 2 ∣ f x) ∨ (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ p ∣ f y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hdvd
    exact absurd (dvd_trans (dvd_pow_self p (by decide)) hdvd) hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    by_cases hpa : p ∣ f a
    · by_cases hp2a : p ^ 2 ∣ f a
      · exact Or.inl ⟨a, Finset.mem_insert_self a s, hp2a⟩
      · obtain ⟨u, hu⟩ := hpa
        have hpu : ¬ (p ∣ u) := fun h ↦ hp2a (by rw [sq, hu]; exact mul_dvd_mul_left p h)
        have hp_rest : p ∣ ∏ x ∈ s, f x := by
          have h1 : p * p ∣ p * (u * ∏ x ∈ s, f x) := by rw [← sq, ← mul_assoc, ← hu]; exact hdvd
          have h2 : p ∣ u * ∏ x ∈ s, f x := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
          exact (hp.coprime_iff_not_dvd.mpr hpu).dvd_of_dvd_mul_left h2
        obtain ⟨y, hy, hpy⟩ := prime_dvd_finset_prod_sp21 s f hp hp_rest
        exact Or.inr ⟨a, Finset.mem_insert_self a s, y, Finset.mem_insert_of_mem hy,
          fun h ↦ ha (h ▸ hy), ⟨u, hu⟩, hpy⟩
    · have hp2_rest : p ^ 2 ∣ ∏ x ∈ s, f x :=
        ((hp.coprime_iff_not_dvd.mpr hpa).pow_left 2).dvd_of_dvd_mul_left hdvd
      rcases ih hp2_rest with ⟨x, hx, h2⟩ | ⟨x, hx, y, hy, hne, h1, h2⟩
      · exact Or.inl ⟨x, Finset.mem_insert_of_mem hx, h2⟩
      · exact Or.inr ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hne, h1, h2⟩

private theorem prime_mul_prime_dvd_finset_prod_sp21 {α : Type*} (s : Finset α) (f : α → ℕ)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hdvd : p * q ∣ ∏ x ∈ s, f x) :
    (∃ x ∈ s, p * q ∣ f x) ∨ (∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ p ∣ f x ∧ q ∣ f y) := by
  by_cases hpq : p = q
  · subst hpq
    rw [← sq] at hdvd ⊢
    exact prime_sq_dvd_finset_prod_sp21 s f hp hdvd
  · obtain ⟨x, hx, hpx⟩ := prime_dvd_finset_prod_sp21 s f hp (dvd_trans (dvd_mul_right p q) hdvd)
    obtain ⟨y, hy, hqy⟩ := prime_dvd_finset_prod_sp21 s f hq (dvd_trans (dvd_mul_left q p) hdvd)
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl ⟨x, hx, ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpx hqy⟩
    · exact Or.inr ⟨x, hx, y, hy, hxy, hpx, hqy⟩

private theorem odd_prime_ge_of_gt_sp21 {a b : ℕ} (ha : Odd a) (hb : Odd b) (hab : a < b) :
    a + 2 ≤ b := by
  have := Nat.odd_iff.mp ha
  have := Nat.odd_iff.mp hb
  omega

/-- Unconditional lower bounds on the top 4 prime factors of every odd perfect number,
combining Kühnel (`ω(n) ≥ 6`) and Sylvester (`105 ∤ n`). -/
private theorem top_primes_lower_bounds_sp21 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    6 ≤ omega n ∧ ¬ (105 ∣ n) ∧
    11 ≤ nthLargestPrimeFactor n 4 ∧
    13 ≤ nthLargestPrimeFactor n 3 ∧
    17 ≤ nthLargestPrimeFactor n 2 ∧
    19 ≤ nthLargestPrimeFactor n 1 := by
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  have h105 : ¬ (105 ∣ n) := sylvester_not_dvd_105 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  set P₄ := nthLargestPrimeFactor n 4
  set P₅ := nthLargestPrimeFactor n 5
  set P₆ := nthLargestPrimeFactor n 6
  obtain ⟨_, hP₁_pr, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨_, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  obtain ⟨_, hP₃_pr, hP₃_od, _, _⟩ := hspec.2.1 3 (by decide) (by omega)
  obtain ⟨_, hP₄_pr, hP₄_od, _, hP₄_dvd⟩ := hspec.2.1 4 (by decide) (by omega)
  obtain ⟨_, _, hP₅_od, _, hP₅_dvd⟩ := hspec.2.1 5 (by decide) (by omega)
  obtain ⟨_, _, hP₆_od, hP₆_3, hP₆_dvd⟩ := hspec.2.1 6 (by decide) (by omega)
  have h12 : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have h23 : P₃ < P₂ := hspec.2.2 2 3 (by decide) (by decide) (by omega)
  have h34 : P₄ < P₃ := hspec.2.2 3 4 (by decide) (by decide) (by omega)
  have h45 : P₅ < P₄ := hspec.2.2 4 5 (by decide) (by decide) (by omega)
  have h56 : P₆ < P₅ := hspec.2.2 5 6 (by decide) (by decide) (by omega)
  have hP₅_5 : 5 ≤ P₅ := by have := odd_prime_ge_of_gt_sp21 hP₆_od hP₅_od h56; omega
  have hP₄_7 : 7 ≤ P₄ := by have := odd_prime_ge_of_gt_sp21 hP₅_od hP₄_od h45; omega
  have hP₄_ne7 : P₄ ≠ 7 := by
    intro h7
    have hP₆_eq3 : P₆ = 3 := by
      have := Nat.odd_iff.mp hP₆_od; have := Nat.odd_iff.mp hP₅_od; omega
    have hP₅_eq5 : P₅ = 5 := by
      have := Nat.odd_iff.mp hP₅_od; omega
    change P₆ ∣ n at hP₆_dvd; rw [hP₆_eq3] at hP₆_dvd
    change P₅ ∣ n at hP₅_dvd; rw [hP₅_eq5] at hP₅_dvd
    change P₄ ∣ n at hP₄_dvd; rw [h7] at hP₄_dvd
    have h15 : 3 * 5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hP₆_dvd hP₅_dvd
    have h105d : 105 ∣ n := (by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd h15 hP₄_dvd
    exact h105 h105d
  have hP₄_ne9 : P₄ ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hP₄_pr)
  have hP₄_11 : 11 ≤ P₄ := by have := Nat.odd_iff.mp hP₄_od; omega
  have hP₃_13 : 13 ≤ P₃ := by have := odd_prime_ge_of_gt_sp21 hP₄_od hP₃_od h34; omega
  have hP₂_ne15 : P₂ ≠ 15 := fun h15 ↦ (by decide : ¬ Nat.Prime 15) (h15 ▸ hP₂_pr)
  have hP₂_17 : 17 ≤ P₂ := by
    have := odd_prime_ge_of_gt_sp21 hP₃_od hP₂_od h23
    have := Nat.odd_iff.mp hP₂_od
    omega
  have hP₁_19 : 19 ≤ P₁ := by have := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od h12; omega
  exact ⟨hω6, h105, hP₄_11, hP₃_13, hP₂_17, hP₁_19⟩

/-- Reduction from `A * P₂ ^ 6 < C * n` to `P₂ ^ 21 < 2700 * n ^ 4` when `13 ≤ P₂`. -/
private theorem p2_pow_21_of_mul_pow_6_lt_sp21 {P₂ n A C : ℕ}
    (hP₂ : 13 ≤ P₂) (_hA : 0 < A) (hC : C ^ 4 ≤ 2700 * A ^ 4 * 13 ^ 3)
    (h : A * P₂ ^ 6 < C * n) : P₂ ^ 21 < 2700 * n ^ 4 := by
  have h4 : A ^ 4 * P₂ ^ 24 < C ^ 4 * n ^ 4 := by
    have hpow := Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    have hlhs : (A * P₂ ^ 6) ^ 4 = A ^ 4 * P₂ ^ 24 := by ring
    have hrhs : (C * n) ^ 4 = C ^ 4 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at hpow
  have h13 : 13 ^ 3 ≤ P₂ ^ 3 := Nat.pow_le_pow_left hP₂ 3
  have hmul : (A ^ 4 * 13 ^ 3) * P₂ ^ 21 < (A ^ 4 * 13 ^ 3) * (2700 * n ^ 4) := by
    calc
      (A ^ 4 * 13 ^ 3) * P₂ ^ 21 = A ^ 4 * (13 ^ 3 * P₂ ^ 21) := by ring
      _ ≤ A ^ 4 * (P₂ ^ 3 * P₂ ^ 21) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h13)
      _ = A ^ 4 * P₂ ^ 24 := by ring
      _ < C ^ 4 * n ^ 4 := h4
      _ ≤ (2700 * A ^ 4 * 13 ^ 3) * n ^ 4 := Nat.mul_le_mul_right _ hC
      _ = (A ^ 4 * 13 ^ 3) * (2700 * n ^ 4) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem p2_pow_21_of_pow_6_lt_sp21 {P₂ n C : ℕ}
    (hP₂ : 13 ≤ P₂) (hC : C ^ 4 ≤ 2700 * 13 ^ 3) (h : P₂ ^ 6 < C * n) :
    P₂ ^ 21 < 2700 * n ^ 4 :=
  p2_pow_21_of_mul_pow_6_lt_sp21 hP₂ (by decide : 0 < 1) (by simpa only [one_pow, mul_one] using hC)
    (by simpa only [one_mul] using h)

private theorem primeFactors_le_top_two_sp21 {n : ℕ} (hω2 : 2 ≤ omega n) :
    (∀ r ∈ n.primeFactors, r ≤ nthLargestPrimeFactor n 1) ∧
    (∀ r ∈ n.primeFactors, r ≠ nthLargestPrimeFactor n 1 → r ≤ nthLargestPrimeFactor n 2) := by
  set L := n.primeFactors.sort (· ≥ ·)
  have hlen : L.length = omega n := Finset.length_sort (· ≥ ·)
  have h0 : 0 < L.length := by omega
  have h1 : 1 < L.length := by omega
  have hgetD : ∀ (M : List ℕ) (i d : ℕ) (hi : i < M.length), M.getD i d = M[i] := by
    intro M
    induction M with
    | nil => intro _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | cons hd tl ih =>
      intro i d hi
      cases i with
      | zero => rfl
      | succ i => exact ih i d (Nat.lt_of_succ_lt_succ hi)
  have hP1 : nthLargestPrimeFactor n 1 = L[0]'h0 := by
    unfold nthLargestPrimeFactor
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self]
    exact hgetD L 0 0 h0
  have hP2 : nthLargestPrimeFactor n 2 = L[1]'h1 := by
    unfold nthLargestPrimeFactor
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    exact hgetD L 1 0 h1
  have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort n.primeFactors (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hge
  constructor
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hr)
    rw [hP1]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · exact le_rfl
    · exact hge 0 i h0 hi hipos
  · intro r hr hne
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hr)
    rw [hP2]
    rcases i with _ | i
    · rw [hP1] at hne; exact absurd rfl hne
    · rcases i with _ | j
      · exact le_rfl
      · exact hge 1 (j + 2) h1 hi (by omega)

/-! ### Block 1 — Unified Parity Elimination Engine (`Q ∈ {P₁, P₂}`) -/

/-- Subcase B of the unified engine: a single prime `r ∈ b.primeFactors` satisfies
`P₁ * Q ∣ σ 1 (r ^ (2 * a))`. Automatically `2 ≤ a`, and 1-prime parity closes `P₂ ^ 21 < 2700 * n ^ 4`. -/
private theorem engine_single_prime_sp21 {n P₁ P₂ Q b c r a : ℕ}
    (hP₂_13 : 13 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr_pr : r.Prime) (hr_od : Odd r) (hr3 : 3 ≤ r) (hr_lt_P₂ : r < P₂) (hP₂_od : Odd P₂)
    (ha1 : 1 ≤ a) (hb_pos : 0 < b) (hba : b.factorization r = a)
    (hσb_eq : σ 1 (b ^ 2) = c * P₁ * Q) (hσb_od : Odd (σ 1 (b ^ 2)))
    (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n)
    (hdvd_r : P₁ * Q ∣ σ 1 (r ^ (2 * a))) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha_eq1 : a = 1 := by omega
    rw [ha_eq1, mul_one, sigma_prime_pow_two_eq_sp21 hr_pr] at hdvd_r
    have hr2_le : r + 2 ≤ P₂ := odd_prime_ge_of_gt_sp21 hr_od hP₂_od hr_lt_P₂
    have hlt_prod : r ^ 2 + r + 1 < P₁ * Q := by
      have hsq : (r + 2) ^ 2 ≤ P₁ * Q := by
        rw [sq]
        exact Nat.mul_le_mul (le_trans hr2_le (le_trans hP₂_le_Q hQ_le_P₁)) (le_trans hr2_le hP₂_le_Q)
      have hexp : (r + 2) ^ 2 = r ^ 2 + 4 * r + 4 := by ring
      omega
    have hle := Nat.le_of_dvd (by positivity) hdvd_r
    omega
  set b₀ : ℕ := b / r ^ a
  have hra_dvd : r ^ a ∣ b := by rw [← hba]; exact Nat.ordProj_dvd b r
  have hb_eq : b = b₀ * r ^ a := (Nat.div_mul_cancel hra_dvd).symm
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos hra_dvd) (pow_pos hr_pr.pos a)
  have hcop_b₀r : Nat.Coprime b₀ r := by
    rw [Nat.coprime_comm]
    refine hr_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
    have hra1 : r ^ (a + 1) ∣ b := by
      rw [hb_eq, pow_succ]
      obtain ⟨u, hu⟩ := hdiv
      exact ⟨u, by rw [hu]; ring⟩
    have hle : a + 1 ≤ b.factorization r := (hr_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp hra1
    omega
  set R : ℕ := r ^ (2 * a)
  set sig : ℕ := σ 1 R
  set c₀ : ℕ := σ 1 (b₀ ^ 2)
  set c₁ : ℕ := sig / (P₁ * Q)
  have hb2_eq : b ^ 2 = b₀ ^ 2 * R := by
    dsimp only [R]; rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  have hσb_split : σ 1 (b ^ 2) = c₀ * sig := by
    rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_b₀r.pow_left 2).pow_right (2 * a))]
  have hsig_eq : sig = c₁ * (P₁ * Q) := (Nat.div_mul_cancel hdvd_r).symm
  have hc_eq : c = c₀ * c₁ := by
    have hmul : (P₁ * Q) * c = (P₁ * Q) * (c₀ * c₁) := by
      calc
        (P₁ * Q) * c = c * P₁ * Q := by ring
        _ = σ 1 (b ^ 2) := hσb_eq.symm
        _ = c₀ * (c₁ * (P₁ * Q)) := by rw [hσb_split, hsig_eq]
        _ = (P₁ * Q) * (c₀ * c₁) := by ring
    exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pos hQ_pos) hmul
  have hc₀_od : Odd c₀ := odd_of_dvd_odd_sp21 hσb_od ⟨sig, hσb_split⟩
  have hc₁_pos : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | hp
    · rw [h0, zero_mul] at hsig_eq
      have hpos := prime_pow_lt_sigma_sp21 hr_pr (by omega : 1 ≤ 2 * a)
      dsimp only [sig, R] at hsig_eq; omega
    · exact hp
  have hc₀_le_c : c₀ ≤ c := by
    rw [hc_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀ hc₁_pos
  have h2sig_lt : 2 * sig < 3 * R := two_mul_sigma_lt_three_mul_sp21 hr_pr hr3 (2 * a)
  have h2PQ_lt : 2 * P₁ * Q < 3 * R := by
    have hle : P₁ * Q ≤ sig := by
      rw [hsig_eq]; simpa only [one_mul] using Nat.mul_le_mul_right (P₁ * Q) hc₁_pos
    have h2 : 2 * (P₁ * Q) ≤ 2 * sig := Nat.mul_le_mul_left 2 hle
    rw [mul_assoc]
    exact lt_of_le_of_lt h2 h2sig_lt
  set Δ : ℕ := 2 * b ^ 2 - σ 1 (b ^ 2)
  have hΔ_eq : 2 * b₀ ^ 2 * R = c₀ * sig + Δ := by
    dsimp only [Δ]; rw [mul_assoc, ← hb2_eq, ← hσb_split]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom : 1 + (r - 1) * sig = r * R := by
    have h := sigma_one_prime_pow_geom_eq hr_pr (2 * a)
    rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r - 1) * R + c₀ = c₀ * r * R + (r - 1) * Δ := by
    calc
      2 * b₀ ^ 2 * (r - 1) * R + c₀ = (r - 1) * (2 * b₀ ^ 2 * R) + c₀ := by ring
      _ = (r - 1) * (c₀ * sig + Δ) + c₀ := by rw [hΔ_eq]
      _ = c₀ * (1 + (r - 1) * sig) + (r - 1) * Δ := by ring
      _ = c₀ * (r * R) + (r - 1) * Δ := by rw [hgeom]
      _ = c₀ * r * R + (r - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r - 1) ≠ c₀ * r := by
    intro heq
    have hod : Odd (c₀ * r) := hc₀_od.mul hr_od
    have hev : Even (2 * b₀ ^ 2 * (r - 1)) := ⟨b₀ ^ 2 * (r - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Branch B1: R < c₀ ⇒ 2 * P₂^7 < 6 * n ⇒ P₂^6 < 3 * n
    have hR_lt_c₀ : R < c₀ := by
      have h1 : (2 * b₀ ^ 2 * (r - 1) + 1) * R ≤ c₀ * r * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (2 * b₀ ^ 2 * (r - 1) + 1) * R = 2 * b₀ ^ 2 * (r - 1) * R + R := by ring
      have h3 : 0 < (r - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
      omega
    have h6 : 2 * P₂ ^ 6 < 6 * n := by
      have hP₂_7 : 2 * P₂ ^ 7 < 6 * n := by
        calc
          2 * P₂ ^ 7 = (2 * P₂ * P₂) * (P₂ * P₂ ^ 2 * P₂ ^ 2) := by ring
          _ ≤ (2 * P₁ * Q) * (P₂ * P₁ ^ 2 * Q ^ 2) := by
              refine Nat.mul_le_mul ?_ ?_
              · exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (le_trans hP₂_le_Q hQ_le_P₁)) hP₂_le_Q
              · exact Nat.mul_le_mul (Nat.mul_le_mul_left P₂
                  (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 2))
                  (Nat.pow_le_pow_left hP₂_le_Q 2)
          _ < (3 * R) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
              Nat.mul_lt_mul_of_pos_right h2PQ_lt
                (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
          _ < (3 * c₀) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
              Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hR_lt_c₀ (by decide))
                (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
          _ ≤ (3 * c) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hc₀_le_c)
          _ = 3 * (c * P₂ * P₁ ^ 2 * Q ^ 2) := by ring
          _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
          _ = 6 * n := by ring
      have hle : P₂ ^ 6 ≤ P₂ ^ 7 := Nat.pow_le_pow_right hP₂_pos (by decide)
      omega
    exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) (by omega : P₂ ^ 6 < 3 * n)
  · -- Branch B2: R < r * Δ ⇒ P₂^4 < 54 * c^4 * P₁ * Q ⇒ P₂^22 < 864 * n^4
    have hR_lt_rΔ : R < r * Δ := by
      have hc₀_pos : 0 < c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
      have h1 : (c₀ * r + 1) * R ≤ (2 * b₀ ^ 2 * (r - 1)) * R :=
        Nat.mul_le_mul_right R (by omega)
      have h2 : (c₀ * r + 1) * R = c₀ * r * R + R := by ring
      have h3 : (2 * b₀ ^ 2 * (r - 1)) * R = 2 * b₀ ^ 2 * (r - 1) * R := by ring
      have hR_lt : R < (r - 1) * Δ := by
        rw [h2, h3] at h1
        have hlt1 : c₀ * r * R + R < c₀ * r * R + (r - 1) * Δ := by
          rw [← hid]; exact lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right hc₀_pos)
        exact Nat.lt_of_add_lt_add_left hlt1
      exact lt_trans hR_lt (Nat.mul_lt_mul_of_pos_right (by omega : r - 1 < r) hΔ_pos)
    have hP₂R_lt : P₂ * R < 2 * r * c * P₁ * Q := by
      calc
        P₂ * R < P₂ * (r * Δ) := Nat.mul_lt_mul_of_pos_left hR_lt_rΔ hP₂_pos
        _ = r * (P₂ * Δ) := by ring
        _ < r * (2 * c * P₁ * Q) := Nat.mul_lt_mul_of_pos_left hΔ_lt hr_pr.pos
        _ = 2 * r * c * P₁ * Q := by ring
    have hr4_le_R : r ^ 4 ≤ R := Nat.pow_le_pow_right hr_pr.pos (by omega)
    have hR3_lt : P₂ ^ 4 * R ^ 3 < 16 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
      have h4 : P₂ ^ 4 * R ^ 4 < 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
        have h := Nat.pow_lt_pow_left hP₂R_lt (by decide : 4 ≠ 0)
        have hlhs : (P₂ * R) ^ 4 = P₂ ^ 4 * R ^ 4 := by ring
        have hrhs : (2 * r * c * P₁ * Q) ^ 4 = 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : R * (P₂ ^ 4 * R ^ 3) < R * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by
        calc
          R * (P₂ ^ 4 * R ^ 3) = P₂ ^ 4 * R ^ 4 := by ring
          _ < 16 * r ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := h4
          _ = r ^ 4 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by ring
          _ ≤ R * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_le_mul_right _ hr4_le_R
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hP₂4_lt : P₂ ^ 4 < 54 * c ^ 4 * P₁ * Q := by
      have h3 : 8 * P₁ ^ 3 * Q ^ 3 < 27 * R ^ 3 := by
        have h := Nat.pow_lt_pow_left h2PQ_lt (by decide : 3 ≠ 0)
        have hlhs : (2 * P₁ * Q) ^ 3 = 8 * P₁ ^ 3 * Q ^ 3 := by ring
        have hrhs : (3 * R) ^ 3 = 27 * R ^ 3 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (8 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 < (8 * P₁ ^ 3 * Q ^ 3) * (54 * c ^ 4 * P₁ * Q) := by
        calc
          (8 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 < (27 * R ^ 3) * P₂ ^ 4 :=
              Nat.mul_lt_mul_of_pos_right h3 (pow_pos hP₂_pos 4)
          _ = 27 * (P₂ ^ 4 * R ^ 3) := by ring
          _ < 27 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
          _ = (8 * P₁ ^ 3 * Q ^ 3) * (54 * c ^ 4 * P₁ * Q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2n4 : c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h22 : P₂ ^ 22 < 864 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := by
        have h1 : P₂ ^ 7 ≤ P₁ ^ 7 := Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 7
        have h2 : P₂ ^ 7 ≤ Q ^ 7 := Nat.pow_le_pow_left hP₂_le_Q 7
        calc
          P₂ ^ 22 = P₂ ^ 8 * P₂ ^ 7 * P₂ ^ 7 := by ring
          _ ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
      calc
        P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := hle
        _ = P₂ ^ 4 * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) := by ring
        _ < (54 * c ^ 4 * P₁ * Q) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) :=
            Nat.mul_lt_mul_of_pos_right hP₂4_lt
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 7)) (pow_pos hQ_pos 7))
        _ = 54 * (c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 54 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 864 * n ^ 4 := by ring
    have h13_mul : 13 * P₂ ^ 21 ≤ P₂ ^ 22 := by
      rw [show (22 : ℕ) = 1 + 21 by rfl, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ hP₂_13
    omega

/-- Subcase C1 of the unified engine: two distinct primes `r₁, r₂` with `a₁ = a₂ = 1`,
`P₁ ∣ r₁^2 + r₁ + 1`, `Q ∣ r₂^2 + r₂ + 1`. -/
private theorem engine_two_primes_a1_a1_sp21 {n P₁ P₂ Q b₀ c c₀ c₁ c₂ r₁ r₂ : ℕ}
    (hP₂_13 : 13 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr1_3 : 3 ≤ r₁) (hr1_od : Odd r₁) (hr2_3 : 3 ≤ r₂) (hr2_od : Odd r₂) (hne : r₁ ≠ r₂)
    (hc₀_1 : 1 ≤ c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂) (hc₀_lt : c₀ < 2 * b₀ ^ 2)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * P₁) (hσ2 : r₂ ^ 2 + r₂ + 1 = c₂ * Q)
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 -
      c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  have hc₀_le_c : c₀ ≤ c := by
    rw [hc_eq]
    have h1 : 1 ≤ c₁ * c₂ := Nat.mul_pos hc₁_1 hc₂_1
    have h2 := Nat.mul_le_mul_left c₀ h1
    simpa only [mul_one, mul_assoc] using h2
  have h2n4 : c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
    have hle : c₀ * P₂ * P₁ ^ 2 * Q ^ 2 ≤ c * P₂ * P₁ ^ 2 * Q ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc₀_le_c))
    have h := Nat.pow_lt_pow_left (lt_of_le_of_lt hle h2n_gt) (by decide : 4 ≠ 0)
    have hlhs : (c₀ * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
    have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  -- Helper for small `r_min < 5 * c₀`
  have hsmall : P₂ < 25 * c₀ ^ 2 → P₂ ^ 21 < 2700 * n ^ 4 := by
    intro hlt
    have hsq : P₂ ^ 2 < 625 * c₀ ^ 4 := by
      have h := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      have hrhs : (25 * c₀ ^ 2) ^ 2 = 625 * c₀ ^ 4 := by ring
      rwa [hrhs] at h
    have h22 : P₂ ^ 22 < 10000 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 := by
        calc
          P₂ ^ 22 = P₂ ^ 6 * P₂ ^ 8 * P₂ ^ 8 := by ring
          _ ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 8))
                (Nat.pow_le_pow_left hP₂_le_Q 8)
      calc
        P₂ ^ 22 ≤ P₂ ^ 6 * P₁ ^ 8 * Q ^ 8 := hle
        _ = P₂ ^ 2 * (P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < (625 * c₀ ^ 4) * (P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) :=
            Nat.mul_lt_mul_of_pos_right hsq
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 8)) (pow_pos hQ_pos 8))
        _ = 625 * (c₀ ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 625 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 10000 * n ^ 4 := by ring
    have h13_mul : 13 * P₂ ^ 21 ≤ P₂ ^ 22 := by
      rw [show (22 : ℕ) = 1 + 21 by rfl, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ hP₂_13
    omega
  -- Helper for large `5 * c₀ ≤ min r₁ r₂`
  have hlarge : ∀ u v : ℕ, 3 ≤ u → Odd u → Odd v → u < v → 5 * c₀ ≤ u →
      u * v = r₁ * r₂ → u + v = r₁ + r₂ → P₂ ^ 21 < 2700 * n ^ 4 := by
    intro u v hu3 hu_od hv_od huv h5u hmul_eq hadd_eq
    have huv2 : u + 2 ≤ v := odd_prime_ge_of_gt_sp21 hu_od hv_od huv
    have hv5 : 5 ≤ v := by omega
    have hpoly : u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1) < 3 * u * v ^ 2 := by
      have hpart1 : u ^ 2 * (v + 1) < u * v ^ 2 := by
        have h1 : u * (v + 1) < v ^ 2 := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv2
          have hid : (u + 2 + d) ^ 2 = u * (u + 2 + d + 1) + (u + d * u + 4 + 4 * d + d ^ 2) := by ring
          omega
        calc
          u ^ 2 * (v + 1) = u * (u * (v + 1)) := by ring
          _ < u * v ^ 2 := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      have hpart2 : (u + 1) * (v + 1) < (u - 1) * v ^ 2 := by
        have h1 : u + 1 ≤ 2 * (u - 1) := by omega
        have h2 : 2 * (v + 1) < v ^ 2 := by
          have : 5 * v ≤ v * v := Nat.mul_le_mul_right v hv5
          rw [sq]; omega
        calc
          (u + 1) * (v + 1) ≤ (2 * (u - 1)) * (v + 1) := Nat.mul_le_mul_right _ h1
          _ = (u - 1) * (2 * (v + 1)) := by ring
          _ < (u - 1) * v ^ 2 := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      have hsum : v ^ 2 * (u + 1) + (u - 1) * v ^ 2 = 2 * u * v ^ 2 := by
        have hu_sub : (u - 1) + (u + 1) = 2 * u := by omega
        calc
          v ^ 2 * (u + 1) + (u - 1) * v ^ 2 = ((u - 1) + (u + 1)) * v ^ 2 := by ring
          _ = 2 * u * v ^ 2 := by rw [hu_sub]
      calc
        u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1)
          = u ^ 2 * (v + 1) + (v ^ 2 * (u + 1) + (u + 1) * (v + 1)) := by ring
        _ < u * v ^ 2 + (v ^ 2 * (u + 1) + (u - 1) * v ^ 2) :=
            Nat.add_lt_add hpart1 (Nat.add_lt_add_left hpart2 _)
        _ = 3 * u * v ^ 2 := by rw [hsum]; ring
    have hsym_sq : u ^ 2 * v ^ 2 = r₁ ^ 2 * r₂ ^ 2 := by
      calc u ^ 2 * v ^ 2 = (u * v) ^ 2 := by ring
        _ = (r₁ * r₂) ^ 2 := by rw [hmul_eq]
        _ = r₁ ^ 2 * r₂ ^ 2 := by ring
    have hsym_prod : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) = (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) := by
      have h1 : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) + u * v =
          (u * v) ^ 2 + (u * v) * (u + v) + (u + v) ^ 2 + (u + v) + 1 := by ring
      have h2 : (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + r₁ * r₂ =
          (r₁ * r₂) ^ 2 + (r₁ * r₂) * (r₁ + r₂) + (r₁ + r₂) ^ 2 + (r₁ + r₂) + 1 := by ring
      have h3 : (u ^ 2 + u + 1) * (v ^ 2 + v + 1) + u * v =
          (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) + u * v := by
        rw [h1, hmul_eq, hadd_eq, ← h2]
      exact Nat.add_right_cancel h3
    set Δ := 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 - c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1)
    have h5Δ_gt : 2 * u ^ 2 * v ^ 2 < 5 * Δ := by
      set M := u ^ 2 * v ^ 2
      set E := c₀ * (u ^ 2 * (v + 1) + v ^ 2 * (u + 1) + (u + 1) * (v + 1))
      have hstep : c₀ * M + M ≤ 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        have h := Nat.mul_le_mul_right M (by omega : c₀ + 1 ≤ 2 * b₀ ^ 2)
        have hL : (c₀ + 1) * M = c₀ * M + M := by ring
        have hR : 2 * b₀ ^ 2 * M = 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
          rw [hsym_sq]; ring
        rw [hL, hR] at h; exact h
      have hexp : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) = c₀ * M + E := by
        have h : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) =
            c₀ * ((u ^ 2 + u + 1) * (v ^ 2 + v + 1)) := by rw [hsym_prod]; ring
        dsimp only [M, E]; rw [h]; ring
      have hE_lt : 5 * E < 3 * M := by
        calc
          5 * E < 5 * (c₀ * (3 * u * v ^ 2)) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hpoly hc₀_1) (by decide)
          _ = (5 * c₀) * (3 * u * v ^ 2) := by ring
          _ ≤ u * (3 * u * v ^ 2) := Nat.mul_le_mul_right _ h5u
          _ = 3 * M := by dsimp only [M]; ring
      have hle_sub : c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ ^ 2 + r₂ + 1) ≤ 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        rw [hexp]; omega
      have hΔ_add : Δ + (c₀ * M + E) = 2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ 2 := by
        dsimp only [Δ]; rw [← hexp, Nat.sub_add_cancel hle_sub]
      have h5 : 2 * M < 5 * Δ := by omega
      simpa only [M, mul_assoc] using h5
    have h4cPQ : 4 * c₁ * c₂ * P₁ * Q < 9 * u ^ 2 * v ^ 2 := by
      have h1 : 2 * (r₁ ^ 2 + r₁ + 1) < 3 * r₁ ^ 2 := two_mul_quad_lt_three_sq_sp21 hr1_3
      have h2 : 2 * (r₂ ^ 2 + r₂ + 1) < 3 * r₂ ^ 2 := two_mul_quad_lt_three_sq_sp21 hr2_3
      calc
        4 * c₁ * c₂ * P₁ * Q = (2 * (c₁ * P₁)) * (2 * (c₂ * Q)) := by ring
        _ = (2 * (r₁ ^ 2 + r₁ + 1)) * (2 * (r₂ ^ 2 + r₂ + 1)) := by rw [hσ1, hσ2]
        _ < (3 * r₁ ^ 2) * (3 * r₂ ^ 2) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 9 * (r₁ ^ 2 * r₂ ^ 2) := by ring
        _ = 9 * u ^ 2 * v ^ 2 := by rw [← hsym_sq]; ring
    have h4P₂ : 4 * P₂ < 45 * c₀ := by
      have hmul : (2 * c₁ * c₂ * P₁ * Q) * (4 * P₂) < (2 * c₁ * c₂ * P₁ * Q) * (45 * c₀) := by
        calc
          (2 * c₁ * c₂ * P₁ * Q) * (4 * P₂) = 2 * P₂ * (4 * c₁ * c₂ * P₁ * Q) := by ring
          _ < 2 * P₂ * (9 * u ^ 2 * v ^ 2) := Nat.mul_lt_mul_of_pos_left h4cPQ (by omega)
          _ = 9 * P₂ * (2 * u ^ 2 * v ^ 2) := by ring
          _ < 9 * P₂ * (5 * Δ) := Nat.mul_lt_mul_of_pos_left h5Δ_gt (by omega)
          _ = 45 * (P₂ * Δ) := by ring
          _ < 45 * (2 * c * P₁ * Q) := Nat.mul_lt_mul_of_pos_left hΔ_lt (by decide)
          _ = (2 * c₁ * c₂ * P₁ * Q) * (45 * c₀) := by rw [hc_eq]; ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h6 : 4 * P₂ ^ 6 < 90 * n := by
      have hle : P₂ ^ 5 ≤ P₂ * P₁ ^ 2 * Q ^ 2 := by
        calc
          P₂ ^ 5 = P₂ * P₂ ^ 2 * P₂ ^ 2 := by ring
          _ ≤ P₂ * P₁ ^ 2 * Q ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 2))
                (Nat.pow_le_pow_left hP₂_le_Q 2)
      calc
        4 * P₂ ^ 6 = (4 * P₂) * P₂ ^ 5 := by ring
        _ ≤ (4 * P₂) * (P₂ * P₁ ^ 2 * Q ^ 2) := Nat.mul_le_mul_left _ hle
        _ < (45 * c₀) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_lt_mul_of_pos_right h4P₂
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hP₁_pos 2)) (pow_pos hQ_pos 2))
        _ ≤ (45 * c) * (P₂ * P₁ ^ 2 * Q ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 45 hc₀_le_c)
        _ = 45 * (c * P₂ * P₁ ^ 2 * Q ^ 2) := by ring
        _ < 45 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
        _ = 90 * n := by ring
    exact p2_pow_21_of_mul_pow_6_lt_sp21 hP₂_13 (by decide : 0 < 4) (by norm_num) h6
  -- Split by `r₁ < r₂` vs `r₂ < r₁` and `min < 5 * c₀` vs `5 * c₀ ≤ min`
  rcases lt_or_gt_of_ne hne with h12 | h21
  · by_cases h5 : r₁ < 5 * c₀
    · apply hsmall
      have hP₁_le : P₁ ≤ r₁ ^ 2 + r₁ + 1 := by
        rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
      have hquad : r₁ ^ 2 + r₁ + 1 < 25 * c₀ ^ 2 := by
        have h1 : r₁ + 1 ≤ 5 * c₀ := by omega
        have h2 : (r₁ + 1) ^ 2 ≤ (5 * c₀) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₁ + 1) ^ 2 = r₁ ^ 2 + 2 * r₁ + 1 := by ring
        have h4 : (5 * c₀) ^ 2 = 25 * c₀ ^ 2 := by ring
        omega
      omega
    · exact hlarge r₁ r₂ hr1_3 hr1_od hr2_od h12 (by omega) rfl rfl
  · by_cases h5 : r₂ < 5 * c₀
    · apply hsmall
      have hQ_le : Q ≤ r₂ ^ 2 + r₂ + 1 := by
        rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right Q hc₂_1
      have hquad : r₂ ^ 2 + r₂ + 1 < 25 * c₀ ^ 2 := by
        have h1 : r₂ + 1 ≤ 5 * c₀ := by omega
        have h2 : (r₂ + 1) ^ 2 ≤ (5 * c₀) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₂ + 1) ^ 2 = r₂ ^ 2 + 2 * r₂ + 1 := by ring
        have h4 : (5 * c₀) ^ 2 = 25 * c₀ ^ 2 := by ring
        omega
      omega
    · exact hlarge r₂ r₁ hr2_3 hr2_od hr1_od h21 (by omega) (mul_comm _ _) (add_comm _ _)

/-- Helper for Branch C2a of the unified engine (symmetry-reduced `R₂ < 2 * c₀ * r₁`). -/
private theorem engine_two_primes_ge2_a_step_sp21 {n P₂ A B c c₀ c₁ c₂ r₁ a₁ r₂ a₂ : ℕ}
    (hP₂_13 : 13 ≤ P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_pr : r₁.Prime) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_3 : 3 ≤ r₂) (_ha2_2 : 2 ≤ a₂)
    (hc₀_1 : 1 ≤ c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = c₁ * A)
    (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * B)
    (h2n_gt : c * P₂ * A ^ 2 * B ^ 2 < 2 * n)
    (hR2_lt : r₂ ^ (2 * a₂) < 2 * c₀ * r₁) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hP₂_pos : 0 < P₂ := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  set R₁ := r₁ ^ (2 * a₁)
  set R₂ := r₂ ^ (2 * a₂)
  have hR2_4 : R₂ ^ 4 < 16 * c₀ ^ 4 * c₁ * A := by
    have h4 : R₂ ^ 4 < 16 * c₀ ^ 4 * r₁ ^ 4 := by
      have h := Nat.pow_lt_pow_left hR2_lt (by decide : 4 ≠ 0)
      have hrhs : (2 * c₀ * r₁) ^ 4 = 16 * c₀ ^ 4 * r₁ ^ 4 := by ring
      rwa [hrhs] at h
    have hr1_4 : r₁ ^ 4 < c₁ * A := by
      rw [← hσ1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right hr1_pr.pos (by omega : 4 ≤ 2 * a₁))
        (prime_pow_lt_sigma_sp21 hr1_pr (by omega))
    calc
      R₂ ^ 4 < 16 * c₀ ^ 4 * r₁ ^ 4 := h4
      _ < 16 * c₀ ^ 4 * (c₁ * A) := Nat.mul_lt_mul_of_pos_left hr1_4 (by positivity)
      _ = 16 * c₀ ^ 4 * c₁ * A := by ring
  have h2B_lt : 2 * B < 3 * R₂ := by
    have hle : B ≤ σ 1 R₂ := by
      rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right B hc₂_1
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
      (two_mul_sigma_lt_three_mul_sp21 hr2_pr hr2_3 (2 * a₂))
  have hB4_lt : B ^ 4 < 81 * c₀ ^ 4 * c₁ * A := by
    have h4 : 16 * B ^ 4 < 81 * R₂ ^ 4 := by
      have h := Nat.pow_lt_pow_left h2B_lt (by decide : 4 ≠ 0)
      have hlhs : (2 * B) ^ 4 = 16 * B ^ 4 := by ring
      have hrhs : (3 * R₂) ^ 4 = 81 * R₂ ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have hmul : 16 * B ^ 4 < 16 * (81 * c₀ ^ 4 * c₁ * A) := by
      calc
        16 * B ^ 4 < 81 * R₂ ^ 4 := h4
        _ < 81 * (16 * c₀ ^ 4 * c₁ * A) := Nat.mul_lt_mul_of_pos_left hR2_4 (by decide)
        _ = 16 * (81 * c₀ ^ 4 * c₁ * A) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2n4 : c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
    have hc_le : c₀ ^ 4 * c₁ ≤ c ^ 4 := by
      rw [hc_eq]
      have h1 : 1 ≤ c₁ ^ 3 * c₂ ^ 4 := Nat.mul_pos (pow_pos hc₁_1 3) (pow_pos hc₂_1 4)
      calc
        c₀ ^ 4 * c₁ = (c₀ ^ 4 * c₁) * 1 := (mul_one _).symm
        _ ≤ (c₀ ^ 4 * c₁) * (c₁ ^ 3 * c₂ ^ 4) := Nat.mul_le_mul_left _ h1
        _ = (c₀ * c₁ * c₂) ^ 4 := by ring
    have h4 : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * A ^ 2 * B ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    calc
      c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8
        = (c₀ ^ 4 * c₁) * (P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ ≤ c ^ 4 * (P₂ ^ 4 * A ^ 8 * B ^ 8) := Nat.mul_le_mul_right _ hc_le
      _ = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      _ < 16 * n ^ 4 := h4
  have h23 : P₂ ^ 23 < 1296 * n ^ 4 := by
    have hle : P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 := by
      calc
        P₂ ^ 23 = P₂ ^ 4 * P₂ ^ 7 * P₂ ^ 12 := by ring
        _ ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 7))
              (Nat.pow_le_pow_left hP₂_le_B 12)
    calc
      P₂ ^ 23 ≤ P₂ ^ 4 * A ^ 7 * B ^ 12 := hle
      _ = B ^ 4 * (P₂ ^ 4 * A ^ 7 * B ^ 8) := by ring
      _ < (81 * c₀ ^ 4 * c₁ * A) * (P₂ ^ 4 * A ^ 7 * B ^ 8) :=
          Nat.mul_lt_mul_of_pos_right hB4_lt
            (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 7)) (pow_pos hB_pos 8))
      _ = 81 * (c₀ ^ 4 * c₁ * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ < 81 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
      _ = 1296 * n ^ 4 := by ring
  have hle21 : P₂ ^ 21 ≤ P₂ ^ 23 := Nat.pow_le_pow_right hP₂_pos (by decide)
  omega

/-- Subcase C2 of the unified engine: two distinct primes `r₁, r₂` with `2 ≤ a₁` and `2 ≤ a₂`,
`P₁ ∣ σ(r₁^(2*a₁))`, `Q ∣ σ(r₂^(2*a₂))`. -/
private theorem engine_two_primes_ge2_ge2_sp21 {n P₁ P₂ Q b₀ c c₀ c₁ c₂ r₁ a₁ r₂ a₂ : ℕ}
    (hP₂_13 : 13 ≤ P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hr1_pr : r₁.Prime) (hr1_od : Odd r₁) (hr1_3 : 3 ≤ r₁) (ha1_2 : 2 ≤ a₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (hc₀_1 : 1 ≤ c₀) (hc₀_od : Odd c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : σ 1 (r₁ ^ (2 * a₁)) = c₁ * P₁) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * Q)
    (hmaster_gt : c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂))
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) -
      c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hP₁_pos : 0 < P₁ := by omega
  have hQ_pos : 0 < Q := by omega
  have hP₂_pos : 0 < P₂ := by omega
  set R₁ := r₁ ^ (2 * a₁)
  set R₂ := r₂ ^ (2 * a₂)
  set sig₁ := σ 1 R₁
  set sig₂ := σ 1 R₂
  set Δ := 2 * b₀ ^ 2 * R₁ * R₂ - c₀ * sig₁ * sig₂
  have hΔ_eq : 2 * b₀ ^ 2 * R₁ * R₂ = c₀ * sig₁ * sig₂ + Δ := by dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom1 : 1 + (r₁ - 1) * sig₁ = r₁ * R₁ := by
    have h := sigma_one_prime_pow_geom_eq hr1_pr (2 * a₁); rwa [pow_succ'] at h
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
      c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) =
      c₀ * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by
    calc
      2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ +
          c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1)
        = (r₁ - 1) * (r₂ - 1) * (2 * b₀ ^ 2 * R₁ * R₂) +
            c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by ring
      _ = (r₁ - 1) * (r₂ - 1) * (c₀ * sig₁ * sig₂ + Δ) +
            c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by rw [hΔ_eq]
      _ = c₀ * ((1 + (r₁ - 1) * sig₁) * (1 + (r₂ - 1) * sig₂)) +
            (r₁ - 1) * (r₂ - 1) * Δ := by ring
      _ = c₀ * ((r₁ * R₁) * (r₂ * R₂)) + (r₁ - 1) * (r₂ - 1) * Δ := by rw [hgeom1, hgeom2]
      _ = c₀ * r₁ * r₂ * R₁ * R₂ + (r₁ - 1) * (r₂ - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) ≠ c₀ * r₁ * r₂ := by
    intro heq
    have hod : Odd (c₀ * r₁ * r₂) := (hc₀_od.mul hr1_od).mul hr2_od
    have hev : Even (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) := ⟨b₀ ^ 2 * (r₁ - 1) * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Branch C2a
    have hR1R2_lt : R₁ * R₂ < c₀ * (r₁ * R₁ + r₂ * R₂) := by
      have h1 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) ≤
          (c₀ * r₁ * r₂) * (R₁ * R₂) := Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) + 1) * (R₁ * R₂) =
          2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (c₀ * r₁ * r₂) * (R₁ * R₂) = c₀ * r₁ * r₂ * R₁ * R₂ := by ring
      have h4 : 0 < (r₁ - 1) * (r₂ - 1) * Δ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hΔ_pos
      have hstep : R₁ * R₂ < c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) := by omega
      have hsum_lt : (r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1 < r₁ * R₁ + r₂ * R₂ := by omega
      exact lt_trans hstep (Nat.mul_lt_mul_of_pos_left hsum_lt hc₀_1)
    rcases le_total (r₂ * R₂) (r₁ * R₁) with hle | hle
    · have hR2_lt : R₂ < 2 * c₀ * r₁ := by
        have hmul : R₁ * R₂ < R₁ * (2 * c₀ * r₁) := by
          calc
            R₁ * R₂ < c₀ * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ c₀ * (2 * (r₁ * R₁)) := Nat.mul_le_mul_left c₀ (by omega)
            _ = R₁ * (2 * c₀ * r₁) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      exact engine_two_primes_ge2_a_step_sp21 hP₂_13 (le_trans hP₂_le_Q hQ_le_P₁) hP₂_le_Q
        hr1_pr ha1_2 hr2_pr hr2_3 ha2_2 hc₀_1 hc₁_1 hc₂_1 hc_eq hσ1 hσ2 h2n_gt hR2_lt
    · have hR1_lt : R₁ < 2 * c₀ * r₂ := by
        have hmul : R₂ * R₁ < R₂ * (2 * c₀ * r₂) := by
          calc
            R₂ * R₁ = R₁ * R₂ := by ring
            _ < c₀ * (r₁ * R₁ + r₂ * R₂) := hR1R2_lt
            _ ≤ c₀ * (2 * (r₂ * R₂)) := Nat.mul_le_mul_left c₀ (by omega)
            _ = R₂ * (2 * c₀ * r₂) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hc_eq' : c = c₀ * c₂ * c₁ := by rw [hc_eq]; ring
      have h2n_gt' : c * P₂ * Q ^ 2 * P₁ ^ 2 < 2 * n := by convert h2n_gt using 1; ring
      exact engine_two_primes_ge2_a_step_sp21 hP₂_13 hP₂_le_Q (le_trans hP₂_le_Q hQ_le_P₁)
        hr2_pr ha2_2 hr1_pr hr1_3 ha1_2 hc₀_1 hc₂_1 hc₁_1 hc_eq' hσ2 hσ1 h2n_gt' hR1_lt
  · -- Branch C2b
    have hR1R2_lt : R₁ * R₂ < r₁ * r₂ * Δ := by
      have h1 : (c₀ * r₁ * r₂ + 1) * (R₁ * R₂) ≤
          (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) :=
        Nat.mul_le_mul_right (R₁ * R₂) (by omega)
      have h2 : (c₀ * r₁ * r₂ + 1) * (R₁ * R₂) = c₀ * r₁ * r₂ * R₁ * R₂ + R₁ * R₂ := by ring
      have h3 : (2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1)) * (R₁ * R₂) =
          2 * b₀ ^ 2 * (r₁ - 1) * (r₂ - 1) * R₁ * R₂ := by ring
      have hpos : 0 < c₀ * ((r₁ - 1) * sig₁ + (r₂ - 1) * sig₂ + 1) :=
        Nat.mul_pos hc₀_1 (by omega)
      have hstep : R₁ * R₂ < (r₁ - 1) * (r₂ - 1) * Δ := by omega
      exact lt_trans hstep
        (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)) hΔ_pos)
    have hP₂R_lt : P₂ * (R₁ * R₂) < 2 * r₁ * r₂ * c * P₁ * Q := by
      calc
        P₂ * (R₁ * R₂) < P₂ * (r₁ * r₂ * Δ) := Nat.mul_lt_mul_of_pos_left hR1R2_lt hP₂_pos
        _ = r₁ * r₂ * (P₂ * Δ) := by ring
        _ < r₁ * r₂ * (2 * c * P₁ * Q) :=
            Nat.mul_lt_mul_of_pos_left hΔ_lt (Nat.mul_pos hr1_pr.pos hr2_pr.pos)
        _ = 2 * r₁ * r₂ * c * P₁ * Q := by ring
    have hr1_4 : r₁ ^ 4 ≤ R₁ := Nat.pow_le_pow_right hr1_pr.pos (by omega)
    have hr2_4 : r₂ ^ 4 ≤ R₂ := Nat.pow_le_pow_right hr2_pr.pos (by omega)
    have hR3_lt : P₂ ^ 4 * (R₁ * R₂) ^ 3 < 16 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
      have h4 : P₂ ^ 4 * (R₁ * R₂) ^ 4 < 16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by
        have h := Nat.pow_lt_pow_left hP₂R_lt (by decide : 4 ≠ 0)
        have hlhs : (P₂ * (R₁ * R₂)) ^ 4 = P₂ ^ 4 * (R₁ * R₂) ^ 4 := by ring
        have hrhs : (2 * r₁ * r₂ * c * P₁ * Q) ^ 4 =
            16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (R₁ * R₂) * (P₂ ^ 4 * (R₁ * R₂) ^ 3) <
          (R₁ * R₂) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by
        calc
          (R₁ * R₂) * (P₂ ^ 4 * (R₁ * R₂) ^ 3) = P₂ ^ 4 * (R₁ * R₂) ^ 4 := by ring
          _ < 16 * r₁ ^ 4 * r₂ ^ 4 * c ^ 4 * P₁ ^ 4 * Q ^ 4 := h4
          _ = (r₁ ^ 4 * r₂ ^ 4) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := by ring
          _ ≤ (R₁ * R₂) * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul hr1_4 hr2_4)
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h4PQ : 4 * P₁ * Q < 9 * (R₁ * R₂) := by
      have h1 : 2 * P₁ < 3 * R₁ := by
        have hle : P₁ ≤ sig₁ := by rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right P₁ hc₁_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_sp21 hr1_pr hr1_3 (2 * a₁))
      have h2 : 2 * Q < 3 * R₂ := by
        have hle : Q ≤ sig₂ := by rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right Q hc₂_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_sp21 hr2_pr hr2_3 (2 * a₂))
      calc
        4 * P₁ * Q = (2 * P₁) * (2 * Q) := by ring
        _ < (3 * R₁) * (3 * R₂) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
        _ = 9 * (R₁ * R₂) := by ring
    have h4P₂4 : 4 * P₂ ^ 4 < 729 * c ^ 4 * P₁ * Q := by
      have h3 : 64 * P₁ ^ 3 * Q ^ 3 < 729 * (R₁ * R₂) ^ 3 := by
        have h := Nat.pow_lt_pow_left h4PQ (by decide : 3 ≠ 0)
        have hlhs : (4 * P₁ * Q) ^ 3 = 64 * P₁ ^ 3 * Q ^ 3 := by ring
        have hrhs : (9 * (R₁ * R₂)) ^ 3 = 729 * (R₁ * R₂) ^ 3 := by ring
        rwa [hlhs, hrhs] at h
      have hmul : (16 * P₁ ^ 3 * Q ^ 3) * (4 * P₂ ^ 4) <
          (16 * P₁ ^ 3 * Q ^ 3) * (729 * c ^ 4 * P₁ * Q) := by
        calc
          (16 * P₁ ^ 3 * Q ^ 3) * (4 * P₂ ^ 4) = (64 * P₁ ^ 3 * Q ^ 3) * P₂ ^ 4 := by ring
          _ < (729 * (R₁ * R₂) ^ 3) * P₂ ^ 4 := Nat.mul_lt_mul_of_pos_right h3 (pow_pos hP₂_pos 4)
          _ = 729 * (P₂ ^ 4 * (R₁ * R₂) ^ 3) := by ring
          _ < 729 * (16 * c ^ 4 * P₁ ^ 4 * Q ^ 4) := Nat.mul_lt_mul_of_pos_left hR3_lt (by decide)
          _ = (16 * P₁ ^ 3 * Q ^ 3) * (729 * c ^ 4 * P₁ * Q) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have h2n4 : c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * P₁ ^ 2 * Q ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h22 : 4 * P₂ ^ 22 < 11664 * n ^ 4 := by
      have hle : P₂ ^ 22 ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 := by
        calc
          P₂ ^ 22 = P₂ ^ 8 * P₂ ^ 7 * P₂ ^ 7 := by ring
          _ ≤ P₂ ^ 8 * P₁ ^ 7 * Q ^ 7 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hP₂_le_Q hQ_le_P₁) 7))
                (Nat.pow_le_pow_left hP₂_le_Q 7)
      calc
        4 * P₂ ^ 22 ≤ (4 * P₂ ^ 4) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) := by
            have := Nat.mul_le_mul_left 4 hle; linarith
        _ < (729 * c ^ 4 * P₁ * Q) * (P₂ ^ 4 * P₁ ^ 7 * Q ^ 7) :=
            Nat.mul_lt_mul_of_pos_right h4P₂4
              (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hP₁_pos 7)) (pow_pos hQ_pos 7))
        _ = 729 * (c ^ 4 * P₂ ^ 4 * P₁ ^ 8 * Q ^ 8) := by ring
        _ < 729 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
        _ = 11664 * n ^ 4 := by ring
    have h13_mul : 13 * P₂ ^ 21 ≤ P₂ ^ 22 := by
      rw [show (22 : ℕ) = 1 + 21 by rfl, pow_add, pow_one]
      exact Nat.mul_le_mul_right _ hP₂_13
    omega

/-- Subcase C3 / C4 (unified symmetric mixed exponent case): `a₁ = 1`, `2 ≤ a₂`,
`A ∣ r₁^2 + r₁ + 1`, `B ∣ σ(r₂^(2*a₂))` with `{A, B} = {P₁, Q}`. -/
private theorem engine_two_primes_mixed_sp21 {n P₂ A B b₀ c c₀ c₁ c₂ r₁ r₂ a₂ : ℕ}
    (hP₂_13 : 13 ≤ P₂) (hP₂_le_A : P₂ ≤ A) (hP₂_le_B : P₂ ≤ B)
    (hr1_3 : 3 ≤ r₁)
    (hr2_pr : r₂.Prime) (hr2_od : Odd r₂) (hr2_3 : 3 ≤ r₂) (ha2_2 : 2 ≤ a₂)
    (hc₀_1 : 1 ≤ c₀) (hc₀_od : Odd c₀) (hc₁_1 : 1 ≤ c₁) (hc₂_1 : 1 ≤ c₂)
    (hc_eq : c = c₀ * c₁ * c₂)
    (hσ1 : r₁ ^ 2 + r₁ + 1 = c₁ * A) (hσ2 : σ 1 (r₂ ^ (2 * a₂)) = c₂ * B)
    (hmaster_gt : c₀ * (r₁ ^ 2 + r₁ + 1) * σ 1 (r₂ ^ (2 * a₂)) <
      2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ (2 * a₂))
    (hΔ_lt : P₂ * (2 * b₀ ^ 2 * r₁ ^ 2 * r₂ ^ (2 * a₂) -
      c₀ * (r₁ ^ 2 + r₁ + 1) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * A * B)
    (h2n_gt : c * P₂ * A ^ 2 * B ^ 2 < 2 * n) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hP₂_pos : 0 < P₂ := by omega
  have hA_pos : 0 < A := by omega
  have hB_pos : 0 < B := by omega
  set R₂ := r₂ ^ (2 * a₂)
  set sig₂ := σ 1 R₂
  set Δ := 2 * b₀ ^ 2 * r₁ ^ 2 * R₂ - c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂
  have hΔ_eq : 2 * b₀ ^ 2 * r₁ ^ 2 * R₂ = c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂ + Δ := by
    dsimp only [Δ]; omega
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  have hgeom2 : 1 + (r₂ - 1) * sig₂ = r₂ * R₂ := by
    have h := sigma_one_prime_pow_geom_eq hr2_pr (2 * a₂); rwa [pow_succ'] at h
  have hid : 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1) =
      c₀ * r₂ * r₁ ^ 2 * R₂ + c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by
    calc
      2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1)
        = (r₂ - 1) * (2 * b₀ ^ 2 * r₁ ^ 2 * R₂) + c₀ * (r₁ ^ 2 + r₁ + 1) := by ring
      _ = (r₂ - 1) * (c₀ * (r₁ ^ 2 + r₁ + 1) * sig₂ + Δ) + c₀ * (r₁ ^ 2 + r₁ + 1) := by rw [hΔ_eq]
      _ = c₀ * (r₁ ^ 2 + r₁ + 1) * (1 + (r₂ - 1) * sig₂) + (r₂ - 1) * Δ := by ring
      _ = c₀ * (r₁ ^ 2 + r₁ + 1) * (r₂ * R₂) + (r₂ - 1) * Δ := by rw [hgeom2]
      _ = c₀ * r₂ * r₁ ^ 2 * R₂ + c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by ring
  have hne : 2 * b₀ ^ 2 * (r₂ - 1) ≠ c₀ * r₂ := by
    intro heq
    have hod : Odd (c₀ * r₂) := hc₀_od.mul hr2_od
    have hev : Even (2 * b₀ ^ 2 * (r₂ - 1)) := ⟨b₀ ^ 2 * (r₂ - 1), by ring⟩
    exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
  have h2n4 : c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
    have hc_le : c₀ ^ 4 * c₂ ≤ c ^ 4 := by
      rw [hc_eq]
      have h1 : 1 ≤ c₁ ^ 4 * c₂ ^ 3 := Nat.mul_pos (pow_pos hc₁_1 4) (pow_pos hc₂_1 3)
      calc
        c₀ ^ 4 * c₂ = (c₀ ^ 4 * c₂) * 1 := (mul_one _).symm
        _ ≤ (c₀ ^ 4 * c₂) * (c₁ ^ 4 * c₂ ^ 3) := Nat.mul_le_mul_left _ h1
        _ = (c₀ * c₁ * c₂) ^ 4 := by ring
    have h4 : c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left h2n_gt (by decide : 4 ≠ 0)
      have hlhs : (c * P₂ * A ^ 2 * B ^ 2) ^ 4 = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    calc
      c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8
        = (c₀ ^ 4 * c₂) * (P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
      _ ≤ c ^ 4 * (P₂ ^ 4 * A ^ 8 * B ^ 8) := Nat.mul_le_mul_right _ hc_le
      _ = c ^ 4 * P₂ ^ 4 * A ^ 8 * B ^ 8 := by ring
      _ < 16 * n ^ 4 := h4
  have hr2_4 : r₂ ^ 4 < c₂ * B := by
    rw [← hσ2]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right hr2_pr.pos (by omega : 4 ≤ 2 * a₂))
      (prime_pow_lt_sigma_sp21 hr2_pr (by omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- Branch a: R₂ < 2 * c₀ ⇒ B < 3 * c ⇒ P₂ ^ 6 < 6 * n
    have hR2_lt : R₂ < 2 * c₀ := by
      have h1 : (2 * b₀ ^ 2 * (r₂ - 1) + 1) * (r₁ ^ 2 * R₂) ≤ (c₀ * r₂) * (r₁ ^ 2 * R₂) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 : (2 * b₀ ^ 2 * (r₂ - 1) + 1) * (r₁ ^ 2 * R₂) =
          2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ := by ring
      have h3 : (c₀ * r₂) * (r₁ ^ 2 * R₂) = c₀ * r₂ * r₁ ^ 2 * R₂ := by ring
      have h4 : r₁ ^ 2 * R₂ < c₀ * (r₁ ^ 2 + r₁ + 1) := by
        rw [h2, h3] at h1
        have hpos : 0 < (r₂ - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
        have hlt1 : 2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ <
            2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ + c₀ * (r₁ ^ 2 + r₁ + 1) := by
          rw [hid]; omega
        exact Nat.lt_of_add_lt_add_left hlt1
      have h5 : r₁ ^ 2 + r₁ + 1 < 2 * r₁ ^ 2 := by
        have : 3 * r₁ ≤ r₁ * r₁ := Nat.mul_le_mul_right r₁ hr1_3
        rw [sq]; omega
      have hmul : r₁ ^ 2 * R₂ < r₁ ^ 2 * (2 * c₀) := by
        calc
          r₁ ^ 2 * R₂ < c₀ * (r₁ ^ 2 + r₁ + 1) := h4
          _ < c₀ * (2 * r₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h5 hc₀_1
          _ = r₁ ^ 2 * (2 * c₀) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hB_lt : B < 3 * c := by
      have h2B : 2 * B < 3 * R₂ := by
        have hle : B ≤ sig₂ := by rw [hσ2]; simpa only [one_mul] using Nat.mul_le_mul_right B hc₂_1
        exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
          (two_mul_sigma_lt_three_mul_sp21 hr2_pr hr2_3 (2 * a₂))
      have hc₀_le_c : c₀ ≤ c := by
        rw [hc_eq]
        have h1 : 1 ≤ c₁ * c₂ := Nat.mul_pos hc₁_1 hc₂_1
        have h2 := Nat.mul_le_mul_left c₀ h1
        linarith
      omega
    have h6 : P₂ ^ 6 < 6 * n := by
      have hle : P₂ ^ 6 ≤ B * (P₂ * A ^ 2 * B ^ 2) := by
        calc
          P₂ ^ 6 = P₂ * (P₂ * P₂ ^ 2 * P₂ ^ 2) := by ring
          _ ≤ B * (P₂ * A ^ 2 * B ^ 2) :=
              Nat.mul_le_mul hP₂_le_B
                (Nat.mul_le_mul (Nat.mul_le_mul_left P₂ (Nat.pow_le_pow_left hP₂_le_A 2))
                  (Nat.pow_le_pow_left hP₂_le_B 2))
      calc
        P₂ ^ 6 ≤ B * (P₂ * A ^ 2 * B ^ 2) := hle
        _ < (3 * c) * (P₂ * A ^ 2 * B ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hB_lt
              (Nat.mul_pos (Nat.mul_pos hP₂_pos (pow_pos hA_pos 2)) (pow_pos hB_pos 2))
        _ = 3 * (c * P₂ * A ^ 2 * B ^ 2) := by ring
        _ < 3 * (2 * n) := Nat.mul_lt_mul_of_pos_left h2n_gt (by decide)
        _ = 6 * n := by ring
    exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) h6
  · -- Branch b: split at `r₁ < 3 * c₀ * r₂` vs `3 * c₀ * r₂ ≤ r₁`
    by_cases hsm : r₁ < 3 * c₀ * r₂
    · have hA_lt : A < 9 * c₀ ^ 2 * r₂ ^ 2 := by
        have hA_le : A ≤ r₁ ^ 2 + r₁ + 1 := by
          rw [hσ1]; simpa only [one_mul] using Nat.mul_le_mul_right A hc₁_1
        have h1 : r₁ + 1 ≤ 3 * c₀ * r₂ := by omega
        have h2 : (r₁ + 1) ^ 2 ≤ (3 * c₀ * r₂) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (r₁ + 1) ^ 2 = r₁ ^ 2 + 2 * r₁ + 1 := by ring
        have h4 : (3 * c₀ * r₂) ^ 2 = 9 * c₀ ^ 2 * r₂ ^ 2 := by ring
        omega
      have hA2_lt : A ^ 2 < 81 * c₀ ^ 4 * c₂ * B := by
        have hsq : A ^ 2 < 81 * c₀ ^ 4 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left hA_lt (by decide : 2 ≠ 0)
          have hrhs : (9 * c₀ ^ 2 * r₂ ^ 2) ^ 2 = 81 * c₀ ^ 4 * r₂ ^ 4 := by ring
          rwa [hrhs] at h
        calc
          A ^ 2 < 81 * c₀ ^ 4 * r₂ ^ 4 := hsq
          _ < 81 * c₀ ^ 4 * (c₂ * B) := Nat.mul_lt_mul_of_pos_left hr2_4 (by positivity)
          _ = 81 * c₀ ^ 4 * c₂ * B := by ring
      have h21 : P₂ ^ 21 < 1296 * n ^ 4 := by
        have hle : P₂ ^ 21 ≤ P₂ ^ 4 * A ^ 10 * B ^ 7 := by
          calc
            P₂ ^ 21 = P₂ ^ 4 * P₂ ^ 10 * P₂ ^ 7 := by ring
            _ ≤ P₂ ^ 4 * A ^ 10 * B ^ 7 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 10))
                  (Nat.pow_le_pow_left hP₂_le_B 7)
        calc
          P₂ ^ 21 ≤ P₂ ^ 4 * A ^ 10 * B ^ 7 := hle
          _ = A ^ 2 * (P₂ ^ 4 * A ^ 8 * B ^ 7) := by ring
          _ < (81 * c₀ ^ 4 * c₂ * B) * (P₂ ^ 4 * A ^ 8 * B ^ 7) :=
              Nat.mul_lt_mul_of_pos_right hA2_lt
                (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 8)) (pow_pos hB_pos 7))
          _ = 81 * (c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
          _ < 81 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
          _ = 1296 * n ^ 4 := by ring
      omega
    · have h3le : 3 * c₀ * r₂ ≤ r₁ := by omega
      have h5r : 5 * r₁ ^ 2 * R₂ < 9 * r₂ * Δ := by
        have h1 : (c₀ * r₂ + 1) * (r₁ ^ 2 * R₂) ≤ (2 * b₀ ^ 2 * (r₂ - 1)) * (r₁ ^ 2 * R₂) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (c₀ * r₂ + 1) * (r₁ ^ 2 * R₂) = c₀ * r₂ * r₁ ^ 2 * R₂ + r₁ ^ 2 * R₂ := by ring
        have h3 : (2 * b₀ ^ 2 * (r₂ - 1)) * (r₁ ^ 2 * R₂) =
            2 * b₀ ^ 2 * (r₂ - 1) * r₁ ^ 2 * R₂ := by ring
        have h4 : r₁ ^ 2 * R₂ < c₀ * r₂ * (r₁ + 1) * R₂ + (r₂ - 1) * Δ := by
          have hc₀_pos : 0 < c₀ * (r₁ ^ 2 + r₁ + 1) := by positivity
          omega
        have hsub : 9 * (c₀ * r₂ * (r₁ + 1) * R₂) ≤ 4 * r₁ ^ 2 * R₂ := by
          have h3r1 : 3 * (r₁ + 1) ≤ 4 * r₁ := by omega
          calc
            9 * (c₀ * r₂ * (r₁ + 1) * R₂) = (3 * c₀ * r₂) * (3 * (r₁ + 1)) * R₂ := by ring
            _ ≤ r₁ * (4 * r₁) * R₂ :=
                Nat.mul_le_mul_right R₂ (Nat.mul_le_mul h3le h3r1)
            _ = 4 * r₁ ^ 2 * R₂ := by ring
        have hlt_r2 : (r₂ - 1) * Δ < r₂ * Δ :=
          Nat.mul_lt_mul_of_pos_right (by omega : r₂ - 1 < r₂) hΔ_pos
        have h4' : 9 * (r₁ ^ 2 * R₂) < 9 * (c₀ * r₂ * (r₁ + 1) * R₂) + 9 * ((r₂ - 1) * Δ) := by
          have := Nat.mul_lt_mul_of_pos_left h4 (by decide : 0 < 9)
          rwa [Nat.mul_add] at this
        have hsub' : 9 * (c₀ * r₂ * (r₁ + 1) * R₂) ≤ 4 * (r₁ ^ 2 * R₂) := by
          simpa only [mul_assoc] using hsub
        have hlt_r2' : 9 * ((r₂ - 1) * Δ) < 9 * (r₂ * Δ) :=
          Nat.mul_lt_mul_of_pos_left hlt_r2 (by decide)
        have h5' : 5 * (r₁ ^ 2 * R₂) < 9 * (r₂ * Δ) := by omega
        simpa only [mul_assoc] using h5'
      have h4AB : 4 * c₁ * c₂ * A * B < 9 * r₁ ^ 2 * R₂ := by
        have h1 : 2 * (c₁ * A) < 3 * r₁ ^ 2 := by rw [← hσ1]; exact two_mul_quad_lt_three_sq_sp21 hr1_3
        have h2 : 2 * (c₂ * B) < 3 * R₂ := by
          rw [← hσ2]; exact two_mul_sigma_lt_three_mul_sp21 hr2_pr hr2_3 (2 * a₂)
        calc
          4 * c₁ * c₂ * A * B = (2 * (c₁ * A)) * (2 * (c₂ * B)) := by ring
          _ < (3 * r₁ ^ 2) * (3 * R₂) := Nat.mul_lt_mul_of_lt_of_lt h1 h2
          _ = 9 * r₁ ^ 2 * R₂ := by ring
      have h10P₂ : 10 * P₂ < 81 * c₀ * r₂ := by
        have hmul : (2 * c₁ * c₂ * A * B) * (10 * P₂) < (2 * c₁ * c₂ * A * B) * (81 * c₀ * r₂) := by
          calc
            (2 * c₁ * c₂ * A * B) * (10 * P₂) = 5 * P₂ * (4 * c₁ * c₂ * A * B) := by ring
            _ < 5 * P₂ * (9 * r₁ ^ 2 * R₂) := Nat.mul_lt_mul_of_pos_left h4AB (by omega)
            _ = 9 * P₂ * (5 * r₁ ^ 2 * R₂) := by ring
            _ < 9 * P₂ * (9 * r₂ * Δ) := Nat.mul_lt_mul_of_pos_left h5r (by omega)
            _ = 81 * r₂ * (P₂ * Δ) := by ring
            _ < 81 * r₂ * (2 * c * A * B) :=
                Nat.mul_lt_mul_of_pos_left hΔ_lt (by positivity)
            _ = (2 * c₁ * c₂ * A * B) * (81 * c₀ * r₂) := by rw [hc_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have h10_4 : 10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * c₂ * B := by
        have h4 : 10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by
          have h := Nat.pow_lt_pow_left h10P₂ (by decide : 4 ≠ 0)
          have hlhs : (10 * P₂) ^ 4 = 10 ^ 4 * P₂ ^ 4 := by ring
          have hrhs : (81 * c₀ * r₂) ^ 4 = 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := by ring
          rwa [hlhs, hrhs] at h
        calc
          10 ^ 4 * P₂ ^ 4 < 81 ^ 4 * c₀ ^ 4 * r₂ ^ 4 := h4
          _ < 81 ^ 4 * c₀ ^ 4 * (c₂ * B) := Nat.mul_lt_mul_of_pos_left hr2_4 (by positivity)
          _ = 81 ^ 4 * c₀ ^ 4 * c₂ * B := by ring
      have h23 : 10 ^ 4 * P₂ ^ 23 < 81 ^ 4 * 16 * n ^ 4 := by
        have hle : P₂ ^ 23 ≤ P₂ ^ 8 * A ^ 8 * B ^ 7 := by
          calc
            P₂ ^ 23 = P₂ ^ 8 * P₂ ^ 8 * P₂ ^ 7 := by ring
            _ ≤ P₂ ^ 8 * A ^ 8 * B ^ 7 :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP₂_le_A 8))
                  (Nat.pow_le_pow_left hP₂_le_B 7)
        calc
          10 ^ 4 * P₂ ^ 23 ≤ (10 ^ 4 * P₂ ^ 4) * (P₂ ^ 4 * A ^ 8 * B ^ 7) := by
              have := Nat.mul_le_mul_left (10 ^ 4) hle; linarith
          _ < (81 ^ 4 * c₀ ^ 4 * c₂ * B) * (P₂ ^ 4 * A ^ 8 * B ^ 7) :=
              Nat.mul_lt_mul_of_pos_right h10_4
                (Nat.mul_pos (Nat.mul_pos (pow_pos hP₂_pos 4) (pow_pos hA_pos 8)) (pow_pos hB_pos 7))
          _ = 81 ^ 4 * (c₀ ^ 4 * c₂ * P₂ ^ 4 * A ^ 8 * B ^ 8) := by ring
          _ < 81 ^ 4 * (16 * n ^ 4) := Nat.mul_lt_mul_of_pos_left h2n4 (by decide)
          _ = 81 ^ 4 * 16 * n ^ 4 := by ring
      have h13_2 : 10 ^ 4 * 13 ^ 2 * P₂ ^ 21 ≤ 10 ^ 4 * P₂ ^ 23 := by
        have h13 : 13 ^ 2 ≤ P₂ ^ 2 := Nat.pow_le_pow_left hP₂_13 2
        calc
          10 ^ 4 * 13 ^ 2 * P₂ ^ 21 = 10 ^ 4 * (13 ^ 2 * P₂ ^ 21) := by ring
          _ ≤ 10 ^ 4 * (P₂ ^ 2 * P₂ ^ 21) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h13)
          _ = 10 ^ 4 * P₂ ^ 23 := by ring
      have hconst : 81 ^ 4 * 16 ≤ 2700 * (10 ^ 4 * 13 ^ 2) := by norm_num
      have hmul : (10 ^ 4 * 13 ^ 2) * P₂ ^ 21 < (10 ^ 4 * 13 ^ 2) * (2700 * n ^ 4) := by
        calc
          (10 ^ 4 * 13 ^ 2) * P₂ ^ 21 = 10 ^ 4 * 13 ^ 2 * P₂ ^ 21 := by ring
          _ ≤ 10 ^ 4 * P₂ ^ 23 := h13_2
          _ < 81 ^ 4 * 16 * n ^ 4 := h23
          _ ≤ (2700 * (10 ^ 4 * 13 ^ 2)) * n ^ 4 := Nat.mul_le_mul_right _ hconst
          _ = (10 ^ 4 * 13 ^ 2) * (2700 * n ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul

/-- **Unified Parity Elimination Engine** closing BOTH Regime II (`Q = P₁`) and
Regime III-2b (`Q = P₂`) simultaneously! -/
private theorem parity_engine_p2_pow_21_sp21 {n P₁ P₂ Q b c : ℕ}
    (hP₁_pr : P₁.Prime) (hQ_pr : Q.Prime)
    (hP₂_13 : 13 ≤ P₂) (hP₂_od : Odd P₂) (hP₂_le_Q : P₂ ≤ Q) (hQ_le_P₁ : Q ≤ P₁)
    (hb_pos : 0 < b) (hb_od : Odd b) (hb_lt : ∀ r ∈ b.primeFactors, r < P₂)
    (hσb_eq : σ 1 (b ^ 2) = c * P₁ * Q)
    (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * Q)
    (h2n_gt : c * P₂ * P₁ ^ 2 * Q ^ 2 < 2 * n) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hσb_od : Odd (σ 1 (b ^ 2)) := odd_sigma_one_sq_of_odd_sp21 hb_od
  have hdvd_prod : P₁ * Q ∣ ∏ r ∈ b.primeFactors, σ 1 (r ^ (2 * b.factorization r)) := by
    rw [← sigma_one_sq_prod_sp21 hb_pos, hσb_eq]
    exact ⟨c, by ring⟩
  rcases prime_mul_prime_dvd_finset_prod_sp21 b.primeFactors
      (fun r ↦ σ 1 (r ^ (2 * b.factorization r))) hP₁_pr hQ_pr hdvd_prod with
    ⟨r, hr_mem, hdvd_r⟩ | ⟨r₁, hr1_mem, r₂, hr2_mem, hne, hdvd_1, hdvd_2⟩
  · have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_od : Odd r := odd_of_dvd_odd_sp21 hb_od (Nat.dvd_of_mem_primeFactors hr_mem)
    have hr3 : 3 ≤ r := by have := hr_pr.two_le; have := Nat.odd_iff.mp hr_od; omega
    have ha1 : 1 ≤ b.factorization r :=
      (hr_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_mem)
    exact engine_single_prime_sp21 hP₂_13 hP₂_le_Q hQ_le_P₁ hr_pr hr_od hr3 (hb_lt r hr_mem)
      hP₂_od ha1 hb_pos rfl hσb_eq hσb_od hσb_lt hΔ_lt h2n_gt hdvd_r
  · have hr1_pr : r₁.Prime := Nat.prime_of_mem_primeFactors hr1_mem
    have hr2_pr : r₂.Prime := Nat.prime_of_mem_primeFactors hr2_mem
    have hr1_od : Odd r₁ := odd_of_dvd_odd_sp21 hb_od (Nat.dvd_of_mem_primeFactors hr1_mem)
    have hr2_od : Odd r₂ := odd_of_dvd_odd_sp21 hb_od (Nat.dvd_of_mem_primeFactors hr2_mem)
    have hr1_3 : 3 ≤ r₁ := by have := hr1_pr.two_le; have := Nat.odd_iff.mp hr1_od; omega
    have hr2_3 : 3 ≤ r₂ := by have := hr2_pr.two_le; have := Nat.odd_iff.mp hr2_od; omega
    set a₁ := b.factorization r₁
    set a₂ := b.factorization r₂
    have ha1_1 : 1 ≤ a₁ :=
      (hr1_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr1_mem)
    have ha2_1 : 1 ≤ a₂ :=
      (hr2_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr2_mem)
    have hcop12 : Nat.Coprime (r₁ ^ a₁) (r₂ ^ a₂) :=
      ((Nat.coprime_primes hr1_pr hr2_pr).mpr hne).pow a₁ a₂
    have h12_dvd : r₁ ^ a₁ * r₂ ^ a₂ ∣ b :=
      hcop12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd b r₁) (Nat.ordProj_dvd b r₂)
    set b₀ := b / (r₁ ^ a₁ * r₂ ^ a₂)
    have hb_eq : b = b₀ * (r₁ ^ a₁ * r₂ ^ a₂) := (Nat.div_mul_cancel h12_dvd).symm
    have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos h12_dvd)
      (Nat.mul_pos (pow_pos hr1_pr.pos a₁) (pow_pos hr2_pr.pos a₂))
    have hcop_b₀1 : Nat.Coprime b₀ r₁ := by
      rw [Nat.coprime_comm]
      refine hr1_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
      have h : r₁ ^ (a₁ + 1) ∣ b := by
        rw [hb_eq, pow_succ]
        obtain ⟨u, hu⟩ := hdiv
        exact ⟨u * r₂ ^ a₂, by rw [hu]; ring⟩
      have hle : a₁ + 1 ≤ b.factorization r₁ := (hr1_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
      omega
    have hcop_b₀2 : Nat.Coprime b₀ r₂ := by
      rw [Nat.coprime_comm]
      refine hr2_pr.coprime_iff_not_dvd.mpr fun hdiv ↦ ?_
      have h : r₂ ^ (a₂ + 1) ∣ b := by
        rw [hb_eq, pow_succ]
        obtain ⟨u, hu⟩ := hdiv
        exact ⟨u * r₁ ^ a₁, by rw [hu]; ring⟩
      have hle : a₂ + 1 ≤ b.factorization r₂ := (hr2_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
      omega
    have hb2_eq : b ^ 2 = b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      rw [hb_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm a₁ 2, mul_comm a₂ 2]; ring
    set c₀ := σ 1 (b₀ ^ 2)
    set c₁ := σ 1 (r₁ ^ (2 * a₁)) / P₁
    set c₂ := σ 1 (r₂ ^ (2 * a₂)) / Q
    have hσ1_eq : σ 1 (r₁ ^ (2 * a₁)) = c₁ * P₁ := (Nat.div_mul_cancel hdvd_1).symm
    have hσ2_eq : σ 1 (r₂ ^ (2 * a₂)) = c₂ * Q := (Nat.div_mul_cancel hdvd_2).symm
    have hσb_split : σ 1 (b ^ 2) = c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by
      have hcopA : Nat.Coprime (b₀ ^ 2) (r₁ ^ (2 * a₁)) := (hcop_b₀1.pow_left 2).pow_right (2 * a₁)
      have hcopB : Nat.Coprime (b₀ ^ 2 * r₁ ^ (2 * a₁)) (r₂ ^ (2 * a₂)) :=
        ((hcop_b₀2.pow_left 2).pow_right (2 * a₂)).mul_left
          (((Nat.coprime_primes hr1_pr hr2_pr).mpr hne).pow (2 * a₁) (2 * a₂))
      rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime hcopB,
        isMultiplicative_sigma.map_mul_of_coprime hcopA]
    have hc_eq : c = c₀ * c₁ * c₂ := by
      have hmul : (P₁ * Q) * c = (P₁ * Q) * (c₀ * c₁ * c₂) := by
        calc
          (P₁ * Q) * c = c * P₁ * Q := by ring
          _ = σ 1 (b ^ 2) := hσb_eq.symm
          _ = c₀ * (c₁ * P₁) * (c₂ * Q) := by rw [hσb_split, hσ1_eq, hσ2_eq]
          _ = (P₁ * Q) * (c₀ * c₁ * c₂) := by ring
      exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pr.pos hQ_pr.pos) hmul
    have hc₀_od : Odd c₀ :=
      odd_of_dvd_odd_sp21 hσb_od ⟨σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)), by rw [hσb_split]; ring⟩
    have hc₀_1 : 1 ≤ c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
    have hc₁_1 : 1 ≤ c₁ := by
      rcases Nat.eq_zero_or_pos c₁ with h0 | hp
      · rw [h0, zero_mul] at hσ1_eq
        have := prime_pow_lt_sigma_sp21 hr1_pr (by omega : 1 ≤ 2 * a₁); omega
      · exact hp
    have hc₂_1 : 1 ≤ c₂ := by
      rcases Nat.eq_zero_or_pos c₂ with h0 | hp
      · rw [h0, zero_mul] at hσ2_eq
        have := prime_pow_lt_sigma_sp21 hr2_pr (by omega : 1 ≤ 2 * a₂); omega
      · exact hp
    have hmaster_gt : c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) <
        2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by
      have h2b : 2 * b ^ 2 = 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by rw [hb2_eq]; ring
      rwa [← hσb_split, ← h2b]
    have hΔ_lt' : P₂ * (2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) -
        c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) < 2 * c * P₁ * Q := by
      have h2b : 2 * b ^ 2 = 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := by rw [hb2_eq]; ring
      rwa [← hσb_split, ← h2b]
    have hc₀_lt : c₀ < 2 * b₀ ^ 2 := by
      have h1 : r₁ ^ (2 * a₁) < σ 1 (r₁ ^ (2 * a₁)) := prime_pow_lt_sigma_sp21 hr1_pr (by omega)
      have h2 : r₂ ^ (2 * a₂) < σ 1 (r₂ ^ (2 * a₂)) := prime_pow_lt_sigma_sp21 hr2_pr (by omega)
      have hmul : (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * c₀ <
          (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * (2 * b₀ ^ 2) := by
        calc
          (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * c₀ = c₀ * (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) := by ring
          _ < c₀ * (σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂))) :=
              Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hc₀_1
          _ = c₀ * σ 1 (r₁ ^ (2 * a₁)) * σ 1 (r₂ ^ (2 * a₂)) := by ring
          _ < 2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂) := hmaster_gt
          _ = (r₁ ^ (2 * a₁) * r₂ ^ (2 * a₂)) * (2 * b₀ ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_cases ha1_ge2 : 2 ≤ a₁ <;> by_cases ha2_ge2 : 2 ≤ a₂
    · exact engine_two_primes_ge2_ge2_sp21 hP₂_13 hP₂_le_Q hQ_le_P₁ hr1_pr hr1_od hr1_3 ha1_ge2
        hr2_pr hr2_od hr2_3 ha2_ge2 hc₀_1 hc₀_od hc₁_1 hc₂_1 hc_eq hσ1_eq hσ2_eq hmaster_gt
        hΔ_lt' h2n_gt
    · have ha2_eq1 : a₂ = 1 := by omega
      have hσ2_sq : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_sp21 hr2_pr
      rw [hσ2_sq] at hσ2_eq hmaster_gt hΔ_lt'
      rw [ha2_eq1, mul_one] at hmaster_gt hΔ_lt'
      have hgt' : c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁)) <
          2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) := by linarith
      have hΔ' : P₂ * (2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) -
          c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁))) < 2 * c * Q * P₁ := by
        have hL : 2 * b₀ ^ 2 * r₂ ^ 2 * r₁ ^ (2 * a₁) =
            2 * b₀ ^ 2 * r₁ ^ (2 * a₁) * r₂ ^ 2 := by ring
        have hR : c₀ * (r₂ ^ 2 + r₂ + 1) * σ 1 (r₁ ^ (2 * a₁)) =
            c₀ * σ 1 (r₁ ^ (2 * a₁)) * (r₂ ^ 2 + r₂ + 1) := by ring
        have hRHS : 2 * c * Q * P₁ = 2 * c * P₁ * Q := by ring
        rw [hL, hR, hRHS]; exact hΔ_lt'
      exact engine_two_primes_mixed_sp21 hP₂_13 hP₂_le_Q (le_trans hP₂_le_Q hQ_le_P₁)
        hr2_3 hr1_pr hr1_od hr1_3 ha1_ge2 hc₀_1 hc₀_od hc₂_1 hc₁_1
        (by rw [hc_eq]; ring) hσ2_eq hσ1_eq hgt' hΔ' (by convert h2n_gt using 1; ring)
    · have ha1_eq1 : a₁ = 1 := by omega
      have hσ1_sq : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_sp21 hr1_pr
      rw [hσ1_sq] at hσ1_eq hmaster_gt hΔ_lt'
      rw [ha1_eq1, mul_one] at hmaster_gt hΔ_lt'
      exact engine_two_primes_mixed_sp21 hP₂_13 (le_trans hP₂_le_Q hQ_le_P₁) hP₂_le_Q
        hr1_3 hr2_pr hr2_od hr2_3 ha2_ge2 hc₀_1 hc₀_od hc₁_1 hc₂_1
        hc_eq hσ1_eq hσ2_eq hmaster_gt hΔ_lt' h2n_gt
    · have ha1_eq1 : a₁ = 1 := by omega
      have ha2_eq1 : a₂ = 1 := by omega
      have hσ1_sq : σ 1 (r₁ ^ (2 * a₁)) = r₁ ^ 2 + r₁ + 1 := by
        rw [ha1_eq1, mul_one]; exact sigma_prime_pow_two_eq_sp21 hr1_pr
      have hσ2_sq : σ 1 (r₂ ^ (2 * a₂)) = r₂ ^ 2 + r₂ + 1 := by
        rw [ha2_eq1, mul_one]; exact sigma_prime_pow_two_eq_sp21 hr2_pr
      rw [hσ1_sq] at hσ1_eq hΔ_lt'
      rw [hσ2_sq] at hσ2_eq hΔ_lt'
      rw [ha1_eq1, ha2_eq1, mul_one] at hΔ_lt'
      exact engine_two_primes_a1_a1_sp21 hP₂_13 hP₂_le_Q hQ_le_P₁ hr1_3 hr1_od hr2_3 hr2_od hne
        hc₀_1 hc₁_1 hc₂_1 hc_eq hc₀_lt hσ1_eq hσ2_eq hΔ_lt' h2n_gt

/-! ### Block 2 — Headline World Record: `P₂(n) ^ 21 < 2700 * n ^ 4` -/

/-- Mod-8 impossibility of Subcase Ib-3 (`P₁ ∣ P₂^2 + P₂ + 1` and `P₂^2 ∣ P₁^2 + P₁ + 1`
for odd primes `3 ≤ P₂ < P₁`). -/
private theorem regime_I_b3_impossible_sp21 {P₁ P₂ : ℕ}
    (hP₁_od : Odd P₁) (hP₂_od : Odd P₂) (hP₂_3 : 3 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (h1 : P₁ ∣ P₂ ^ 2 + P₂ + 1) (h2 : P₂ ^ 2 ∣ P₁ ^ 2 + P₁ + 1) : False := by
  obtain ⟨k, hk⟩ := h1
  have hP₂_sum_od : Odd (P₂ ^ 2 + P₂ + 1) := by
    obtain ⟨u, rfl⟩ := hP₂_od; exact ⟨2 * u ^ 2 + 3 * u + 1, by ring⟩
  have hk_od : Odd k := odd_of_dvd_odd_sp21 hP₂_sum_od ⟨P₁, by rw [hk, mul_comm]⟩
  have hP₂_2_le : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od hP₂_lt_P₁
  have hk_lt_P₂ : k < P₂ := by
    have hmul : P₁ * k < P₁ * P₂ := by
      calc
        P₁ * k = P₂ ^ 2 + P₂ + 1 := hk.symm
        _ < (P₂ + 2) * P₂ := by nlinarith
        _ ≤ P₁ * P₂ := Nat.mul_le_mul_right P₂ hP₂_2_le
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hk_le : k + 2 ≤ P₂ := odd_prime_ge_of_gt_sp21 hk_od hP₂_od hk_lt_P₂
  have hcong : P₂ ^ 2 ∣ k ^ 2 + k + 1 + (k + 2) * P₂ := by
    have hmul_dvd : P₂ ^ 2 ∣ k ^ 2 * (P₁ ^ 2 + P₁ + 1) := dvd_mul_of_dvd_right h2 (k ^ 2)
    have hid : k ^ 2 * (P₁ ^ 2 + P₁ + 1) =
        P₂ ^ 2 * (P₂ ^ 2 + 2 * P₂ + 3 + k) + (k ^ 2 + k + 1 + (k + 2) * P₂) := by
      calc
        k ^ 2 * (P₁ ^ 2 + P₁ + 1) = (P₁ * k) ^ 2 + k * (P₁ * k) + k ^ 2 := by ring
        _ = (P₂ ^ 2 + P₂ + 1) ^ 2 + k * (P₂ ^ 2 + P₂ + 1) + k ^ 2 := by rw [← hk]
        _ = P₂ ^ 2 * (P₂ ^ 2 + 2 * P₂ + 3 + k) + (k ^ 2 + k + 1 + (k + 2) * P₂) := by ring
    rw [hid] at hmul_dvd
    exact (Nat.dvd_add_right (dvd_mul_right (P₂ ^ 2) _)).mp hmul_dvd
  have hlt2 : k ^ 2 + k + 1 + (k + 2) * P₂ < 2 * P₂ ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := hcong
  have hm1 : m = 1 := by
    have hpos : 0 < P₂ ^ 2 * m := by rw [← hm]; positivity
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp only [mul_zero] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
      · exact hp
    have hm_lt2 : m < 2 := by
      by_contra hge
      have h2le : 2 * P₂ ^ 2 ≤ P₂ ^ 2 * m := by
        have := Nat.mul_le_mul_left (P₂ ^ 2) (by omega : 2 ≤ m); linarith
      omega
    omega
  rw [hm1, mul_one] at hm
  have hsq : (2 * P₂ - (k + 2)) ^ 2 = 5 * k ^ 2 + 8 * k + 8 := by
    zify [show k + 2 ≤ 2 * P₂ by omega]
    have hmZ : (P₂ : ℤ) ^ 2 = (k : ℤ) ^ 2 + (k : ℤ) + 1 + ((k : ℤ) + 2) * (P₂ : ℤ) := by
      exact_mod_cast hm.symm
    linear_combination 4 * hmZ
  have hmod_rhs : (5 * k ^ 2 + 8 * k + 8) % 8 = 5 := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk_od
    have hk8 : k % 8 < 8 := Nat.mod_lt k (by decide)
    have hsq_mod : k ^ 2 % 8 = 1 := by
      rw [sq, Nat.mul_mod]
      interval_cases h : k % 8 <;> omega
    have h1 : (5 * k ^ 2 + 8 * k + 8) % 8 = ((5 * k ^ 2) % 8 + (8 * k + 8) % 8) % 8 := by
      rw [add_assoc, Nat.add_mod]
    rw [h1, Nat.mul_mod, hsq_mod]
    omega
  have hmod_lhs : ((2 * P₂ - (k + 2)) ^ 2) % 8 ≠ 5 := by
    set x := 2 * P₂ - (k + 2)
    have hx8 : x % 8 < 8 := Nat.mod_lt x (by decide)
    rw [sq, Nat.mul_mod]
    interval_cases h : x % 8 <;> omega
  rw [hsq] at hmod_lhs
  exact hmod_lhs hmod_rhs

/-- **Regime I** (`n.factorization P₁ = 2`, `n.factorization P₂ = 2`). -/
private theorem regime_I_sp21 {n P₁ P₂ B : ℕ}
    (hP₁_pr : P₁.Prime) (hP₁_od : Odd P₁)
    (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂) (hP₂_13 : 13 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (hn_eq : n = P₁ ^ 2 * P₂ ^ 2 * B) (hσ_eq : (P₁ ^ 2 + P₁ + 1) * (P₂ ^ 2 + P₂ + 1) * σ 1 B =
      2 * P₁ ^ 2 * P₂ ^ 2 * B) (hσB_lt : σ 1 B < 2 * B) (hσB_pos : 0 < σ 1 B) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hcop1 : Nat.Coprime P₁ (P₁ ^ 2 + P₁ + 1) := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
    exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
  have hcop2 : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
    refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
    exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
  have hP₁2_dvd : P₁ ^ 2 ∣ (P₂ ^ 2 + P₂ + 1) * σ 1 B := by
    have h : P₁ ^ 2 ∣ (P₁ ^ 2 + P₁ + 1) * ((P₂ ^ 2 + P₂ + 1) * σ 1 B) :=
      ⟨2 * P₂ ^ 2 * B, by linarith⟩
    exact (hcop1.pow_left 2).dvd_of_dvd_mul_left h
  have hP₂2_dvd : P₂ ^ 2 ∣ (P₁ ^ 2 + P₁ + 1) * σ 1 B := by
    have h : P₂ ^ 2 ∣ (P₂ ^ 2 + P₂ + 1) * ((P₁ ^ 2 + P₁ + 1) * σ 1 B) :=
      ⟨2 * P₁ ^ 2 * B, by linarith⟩
    exact (hcop2.pow_left 2).dvd_of_dvd_mul_left h
  by_cases hP₁_dvd : P₁ ∣ P₂ ^ 2 + P₂ + 1
  · have hP₁2_ndvd : ¬ (P₁ ^ 2 ∣ P₂ ^ 2 + P₂ + 1) := by
      intro hd
      have h2le : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od hP₂_lt_P₁
      have hlt : P₂ ^ 2 + P₂ + 1 < P₁ ^ 2 := by nlinarith
      have hle := Nat.le_of_dvd (by positivity) hd
      omega
    have hP₁_dvd_σB : P₁ ∣ σ 1 B := by
      obtain ⟨k, hk⟩ := hP₁_dvd
      have hnd : ¬ (P₁ ∣ k) := fun h ↦ hP₁2_ndvd (by rw [hk, sq]; exact mul_dvd_mul_left P₁ h)
      have h1 : P₁ * P₁ ∣ P₁ * (k * σ 1 B) := by rw [← sq, ← mul_assoc, ← hk]; exact hP₁2_dvd
      have h2 : P₁ ∣ k * σ 1 B := (Nat.mul_dvd_mul_iff_left hP₁_pr.pos).mp h1
      exact (hP₁_pr.coprime_iff_not_dvd.mpr hnd).dvd_of_dvd_mul_left h2
    by_cases hP₂2_dvd_sum : P₂ ^ 2 ∣ P₁ ^ 2 + P₁ + 1
    · exact False.elim (regime_I_b3_impossible_sp21 hP₁_od hP₂_od (by omega) hP₂_lt_P₁
        hP₁_dvd hP₂2_dvd_sum)
    · have hP₂_dvd_σB : P₂ ∣ σ 1 B := by
        by_cases hP₂_dvd_sum : P₂ ∣ P₁ ^ 2 + P₁ + 1
        · obtain ⟨u, hu⟩ := hP₂_dvd_sum
          have hnd : ¬ (P₂ ∣ u) := fun h ↦ hP₂2_dvd_sum (by rw [hu, sq]; exact mul_dvd_mul_left P₂ h)
          have h1 : P₂ * P₂ ∣ P₂ * (u * σ 1 B) := by rw [← sq, ← mul_assoc, ← hu]; exact hP₂2_dvd
          have h2 : P₂ ∣ u * σ 1 B := (Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1
          exact (hP₂_pr.coprime_iff_not_dvd.mpr hnd).dvd_of_dvd_mul_left h2
        · have h := ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_dvd_sum).pow_left 2).dvd_of_dvd_mul_left hP₂2_dvd
          exact dvd_trans (dvd_pow_self P₂ (by decide)) h
      have hprod_dvd : P₁ * P₂ ∣ σ 1 B :=
        ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').mul_dvd_of_dvd_of_dvd
          hP₁_dvd_σB hP₂_dvd_σB
      have h2B_gt : P₁ * P₂ < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hprod_dvd) hσB_lt
      have h6 : P₂ ^ 6 < 2 * n := by
        calc
          P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * (P₂ * P₂) := by ring
          _ < P₁ ^ 2 * P₂ ^ 2 * (P₁ * P₂) :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                  (pow_pos hP₂_pr.pos 2))
                (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ hP₂_pr.pos)
          _ < P₁ ^ 2 * P₂ ^ 2 * (2 * B) :=
              Nat.mul_lt_mul_of_pos_left h2B_gt
                (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
          _ = 2 * (P₁ ^ 2 * P₂ ^ 2 * B) := by ring
          _ = 2 * n := by rw [hn_eq]
      exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) h6
  · have hP₁2_σB : P₁ ^ 2 ∣ σ 1 B :=
      ((hP₁_pr.coprime_iff_not_dvd.mpr hP₁_dvd).pow_left 2).dvd_of_dvd_mul_left hP₁2_dvd
    have h2B_gt : P₁ ^ 2 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₁2_σB) hσB_lt
    have h6 : P₂ ^ 6 < 2 * n := by
      calc
        P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * P₂ ^ 2 := by ring
        _ < P₁ ^ 2 * P₂ ^ 2 * P₁ ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                (pow_pos hP₂_pr.pos 2))
              (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
        _ < P₁ ^ 2 * P₂ ^ 2 * (2 * B) :=
            Nat.mul_lt_mul_of_pos_left h2B_gt
              (Nat.mul_pos (pow_pos hP₁_pr.pos 2) (pow_pos hP₂_pr.pos 2))
        _ = 2 * (P₁ ^ 2 * P₂ ^ 2 * B) := by ring
        _ = 2 * n := by rw [hn_eq]
    exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) h6

/-- **Regime II** (`P.p = P₂`, `P.α = 1`, `P.m.factorization P₁ = 1`). -/
private theorem regime_II_sp21 {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_pr : P₁.Prime) (hP₁_od : Odd P₁)
    (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂) (hP₂_13 : 13 ≤ P₂) (hP₂_lt_P₁ : P₂ < P₁)
    (hp2 : P.p = P₂) (hP₁_m : P₁ ∈ P.m.primeFactors) (he1 : P.m.factorization P₁ = 1)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  have hm_pos : 0 < P.m := m_pos_sp21 P
  set b := P.m / P₁
  have hm_eq : P.m = P₁ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₁_m)).symm
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₁_m)) hP₁_pr.pos
  have hb_od : Odd b := by
    have hb_dvd_n : b ∣ n := by
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right
        (dvd_pow ⟨P₁, by change P.m = b * P₁; rw [hm_eq, mul_comm]⟩ (by decide)) _
    exact odd_of_dvd_odd_sp21 hodd hb_dvd_n
  have hcop_P1_b : Nat.Coprime P₁ b := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h2 : P₁ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₁ hd
    have := (hP₁_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
    omega
  have hcop_P2_b : Nat.Coprime P₂ b := by
    rw [← hp2]
    exact P.hcop.coprime_dvd_right ⟨P₁, by change P.m = b * P₁; rw [hm_eq, mul_comm]⟩
  have hb_lt : ∀ r ∈ b.primeFactors, r < P₂ := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_b : r ∣ b := Nat.dvd_of_mem_primeFactors hr
    have hr_ne_P₁ : r ≠ P₁ := fun heq ↦
      (hP₁_pr.coprime_iff_not_dvd.mp hcop_P1_b) (heq ▸ hr_dvd_b)
    have hr_ne_P₂ : r ≠ P₂ := fun heq ↦
      (hP₂_pr.coprime_iff_not_dvd.mp hcop_P2_b) (heq ▸ hr_dvd_b)
    have hr_n : r ∈ n.primeFactors := by
      have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_b P₁
      refine Nat.mem_primeFactors.mpr ⟨hr_pr, ?_, hperf.2.ne'⟩
      conv_rhs => rw [P.hn_eq]
      exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide)) _
    have hle := hle_P₂ r hr_n hr_ne_P₁
    omega
  have hn_eq : n = P₂ * P₁ ^ 2 * b ^ 2 := by
    conv_lhs => rw [P.hn_eq]
    change P.p ^ P.α * P.m ^ 2 = P₂ * P₁ ^ 2 * b ^ 2
    rw [hα1, pow_one, hp2, hm_eq]; ring
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hcop_A_b2 : Nat.Coprime (P₂ * P₁ ^ 2) (b ^ 2) :=
    ((hcop_P2_b.mul_left (hcop_P1_b.pow_left 2)).pow_right 2)
  have hcop_P2_P12 : Nat.Coprime P₂ (P₁ ^ 2) :=
    ((Nat.coprime_primes hP₂_pr hP₁_pr).mpr hP₂_lt_P₁.ne).pow_right 2
  have hbal : (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2) = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by
    calc
      (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2)
        = σ 1 P₂ * σ 1 (P₁ ^ 2) * σ 1 (b ^ 2) := by
            rw [sigma_prime_pow_one_eq_sp21 hP₂_pr, sigma_prime_pow_two_eq_sp21 hP₁_pr]
      _ = σ 1 (P₂ * P₁ ^ 2) * σ 1 (b ^ 2) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop_P2_P12]
      _ = σ 1 (P₂ * P₁ ^ 2 * b ^ 2) :=
            (isMultiplicative_sigma.map_mul_of_coprime hcop_A_b2).symm
      _ = σ 1 n := by rw [← hn_eq]
      _ = 2 * n := hσ_n
      _ = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by rw [hn_eq]; ring
  have hcop_P1_P21 : Nat.Coprime P₁ (P₂ + 1) := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h2 := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od hP₂_lt_P₁
    have := Nat.le_of_dvd (Nat.succ_pos P₂) hd
    omega
  have hcop_P1_sum : Nat.Coprime P₁ (P₁ ^ 2 + P₁ + 1) := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h1 : P₁ ∣ P₁ ^ 2 + P₁ := by rw [sq]; exact dvd_add (dvd_mul_left P₁ P₁) dvd_rfl
    exact hP₁_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
  have hP₁2_dvd_σb : P₁ ^ 2 ∣ σ 1 (b ^ 2) := by
    have hcop := (hcop_P1_P21.mul_right hcop_P1_sum).pow_left 2
    exact hcop.dvd_of_dvd_mul_left ⟨2 * P₂ * b ^ 2, by linarith⟩
  set c := σ 1 (b ^ 2) / P₁ ^ 2
  have hσb_eq : σ 1 (b ^ 2) = c * P₁ * P₁ := by
    have h := (Nat.div_mul_cancel hP₁2_dvd_σb).symm
    change σ 1 (b ^ 2) = c * P₁ ^ 2 at h
    rw [h]; ring
  have h2P2b2 : 2 * P₂ * b ^ 2 = c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by
    have hmul : P₁ ^ 2 * (2 * P₂ * b ^ 2) = P₁ ^ 2 * (c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1)) := by
      calc
        P₁ ^ 2 * (2 * P₂ * b ^ 2) = 2 * P₂ * P₁ ^ 2 * b ^ 2 := by ring
        _ = (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * σ 1 (b ^ 2) := hbal.symm
        _ = (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) * (c * P₁ * P₁) := by rw [hσb_eq]
        _ = P₁ ^ 2 * (c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1)) := by ring
    exact Nat.mul_left_cancel (pow_pos hP₁_pr.pos 2) hmul
  have hc_pos : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | hp
    · rw [h0, zero_mul, zero_mul] at h2P2b2
      have hpos : 0 < 2 * P₂ * b ^ 2 := by positivity
      omega
    · exact hp
  have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
    have hmul : P₂ * σ 1 (b ^ 2) < P₂ * (2 * b ^ 2) := by
      calc
        P₂ * σ 1 (b ^ 2) = c * P₂ * P₁ ^ 2 := by rw [hσb_eq]; ring
        _ < c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by
            rw [mul_assoc, mul_assoc]
            exact Nat.mul_lt_mul_of_pos_left
              (Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self P₂) (by omega)) hc_pos
        _ = 2 * P₂ * b ^ 2 := h2P2b2.symm
        _ = P₂ * (2 * b ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * P₁ := by
    have hP₂2 : P₂ + 2 ≤ P₁ := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od hP₂_lt_P₁
    have hP₂Δ : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) = c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) := by
      have hsub : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) + P₂ * σ 1 (b ^ 2) = P₂ * (2 * b ^ 2) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hσb_lt)]
      have h1 : P₂ * (2 * b ^ 2) = c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) := by linarith
      have h2 : P₂ * σ 1 (b ^ 2) = c * P₂ * P₁ ^ 2 := by rw [hσb_eq]; ring
      have h3 : c * (P₂ + 1) * (P₁ ^ 2 + P₁ + 1) =
          c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) + c * P₂ * P₁ ^ 2 := by ring
      omega
    rw [hP₂Δ]
    have hlt_sq : (P₂ + 1) * (P₁ + 1) < P₁ ^ 2 := by
      have h1 : (P₂ + 1) * (P₁ + 1) ≤ (P₁ - 1) * (P₁ + 1) :=
        Nat.mul_le_mul_right (P₁ + 1) (by omega)
      have h2 : (P₁ - 1) * (P₁ + 1) + 1 = P₁ ^ 2 := by
        obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ P₁)
        have hsub : P₁ - 1 = x := by omega
        rw [hsub, hx]; ring
      omega
    have h1 : P₁ ^ 2 + (P₂ + 1) * (P₁ + 1) < 2 * P₁ ^ 2 := by omega
    calc
      c * (P₁ ^ 2 + (P₂ + 1) * (P₁ + 1)) < c * (2 * P₁ ^ 2) := Nat.mul_lt_mul_of_pos_left h1 hc_pos
      _ = 2 * c * P₁ * P₁ := by ring
  have h2n_gt : c * P₂ * P₁ ^ 2 * P₁ ^ 2 < 2 * n := by
    calc
      c * P₂ * P₁ ^ 2 * P₁ ^ 2 = P₂ * P₁ ^ 2 * σ 1 (b ^ 2) := by rw [hσb_eq]; ring
      _ < P₂ * P₁ ^ 2 * (2 * b ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos hP₂_pr.pos (pow_pos hP₁_pr.pos 2))
      _ = 2 * (P₂ * P₁ ^ 2 * b ^ 2) := by ring
      _ = 2 * n := by rw [hn_eq]
  exact parity_engine_p2_pow_21_sp21 hP₁_pr hP₁_pr hP₂_13 hP₂_od (le_of_lt hP₂_lt_P₁) le_rfl
    hb_pos hb_od hb_lt hσb_eq hσb_lt hΔ_lt h2n_gt

/-- **Regime III** (`P.p = P₁`, `P.α = 1`, `P.m.factorization P₂ = 1`). -/
private theorem regime_III_sp21 {n P₁ P₂ : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα1 : P.α = 1)
    (hP₁_pr : P₁.Prime) (hP₂_pr : P₂.Prime) (hP₂_od : Odd P₂) (hP₂_13 : 13 ≤ P₂)
    (hP₂_lt_P₁ : P₂ < P₁) (hp1 : P.p = P₁)
    (hP₂_m : P₂ ∈ P.m.primeFactors) (he2 : P.m.factorization P₂ = 1)
    (hle_P₂ : ∀ r ∈ n.primeFactors, r ≠ P₁ → r ≤ P₂) :
    P₂ ^ 21 < 2700 * n ^ 4 := by
  by_cases hp_dvd : P.p ∣ P₂ ^ 2 + P₂ + 1
  · -- Subcase III-1: `P₁ ∣ P₂^2 + P₂ + 1` → reuse `TopPrimesEngine.parity_elimination_q_lt_two_t_pow_four`!
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ht3, _, _, _, h2n⟩ :=
      alpha_one_e_eq_one_decomp hodd hperf P hα1 hP₂_m he2 hp_dvd
    set t := σ 1 ((P.m / P₂) ^ 2) / P₂ ^ 2
    have hq_lt : P₂ < 2 * t ^ 4 :=
      parity_elimination_q_lt_two_t_pow_four hodd hperf P hα1 hP₂_m he2 hp_dvd (by omega)
    have hP₂5t : P₂ ^ 5 * t < 2 * n := by
      rw [h2n]
      have h1 : P₂ ^ 2 < P₂ ^ 2 + P₂ + 1 := by omega
      have h2 : P₂ < P.p + 1 := by omega
      calc
        P₂ ^ 5 * t = (P₂ ^ 2 * t) * (P₂ ^ 2 * P₂) := by ring
        _ < (P₂ ^ 2 * t) * ((P₂ ^ 2 + P₂ + 1) * (P.p + 1)) :=
            Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h1 h2)
              (Nat.mul_pos (pow_pos hP₂_pr.pos 2) (by omega))
        _ = P₂ ^ 2 * (P₂ ^ 2 + P₂ + 1) * t * (P.p + 1) := by ring
    have h20 : P₂ ^ 20 * t ^ 4 < 16 * n ^ 4 := by
      have h := Nat.pow_lt_pow_left hP₂5t (by decide : 4 ≠ 0)
      have hlhs : (P₂ ^ 5 * t) ^ 4 = P₂ ^ 20 * t ^ 4 := by ring
      have hrhs : (2 * n) ^ 4 = 16 * n ^ 4 := by ring
      rwa [hlhs, hrhs] at h
    have h32 : P₂ ^ 21 < 32 * n ^ 4 := by
      have hmul : t ^ 4 * P₂ ^ 21 < t ^ 4 * (32 * n ^ 4) := by
        calc
          t ^ 4 * P₂ ^ 21 = (P₂ ^ 20 * t ^ 4) * P₂ := by ring
          _ < (16 * n ^ 4) * (2 * t ^ 4) := Nat.mul_lt_mul_of_lt_of_lt h20 hq_lt
          _ = t ^ 4 * (32 * n ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    omega
  · -- Subcase III-2: `¬ (P₁ ∣ P₂^2 + P₂ + 1)`
    have hm_pos : 0 < P.m := m_pos_sp21 P
    set b := P.m / P₂
    have hm_eq : P.m = P₂ * b := (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hP₂_m)).symm
    have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_primeFactors hP₂_m)) hP₂_pr.pos
    have hb_od : Odd b := by
      have hb_dvd_n : b ∣ n := by
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right
          (dvd_pow ⟨P₂, by change P.m = b * P₂; rw [hm_eq, mul_comm]⟩ (by decide)) _
      exact odd_of_dvd_odd_sp21 hodd hb_dvd_n
    have hcop_P2_b : Nat.Coprime P₂ b := by
      refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h2 : P₂ ^ 2 ∣ P.m := by rw [hm_eq, sq]; exact mul_dvd_mul_left P₂ hd
      have := (hP₂_pr.pow_dvd_iff_le_factorization hm_pos.ne').mp h2
      omega
    have hcop_P1_b : Nat.Coprime P₁ b := by
      rw [← hp1]
      exact P.hcop.coprime_dvd_right ⟨P₂, by change P.m = b * P₂; rw [hm_eq, mul_comm]⟩
    have hb_lt : ∀ r ∈ b.primeFactors, r < P₂ := by
      intro r hr
      have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
      have hr_dvd_b : r ∣ b := Nat.dvd_of_mem_primeFactors hr
      have hr_ne_P₁ : r ≠ P₁ := fun heq ↦
        (hP₁_pr.coprime_iff_not_dvd.mp hcop_P1_b) (heq ▸ hr_dvd_b)
      have hr_ne_P₂ : r ≠ P₂ := fun heq ↦
        (hP₂_pr.coprime_iff_not_dvd.mp hcop_P2_b) (heq ▸ hr_dvd_b)
      have hr_n : r ∈ n.primeFactors := by
        have hr_m : r ∣ P.m := by rw [hm_eq]; exact dvd_mul_of_dvd_right hr_dvd_b P₂
        refine Nat.mem_primeFactors.mpr ⟨hr_pr, ?_, hperf.2.ne'⟩
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_right (dvd_pow hr_m (by decide)) _
      have hle := hle_P₂ r hr_n hr_ne_P₁
      omega
    have hn_eq : n = P₁ * P₂ ^ 2 * b ^ 2 := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = P₁ * P₂ ^ 2 * b ^ 2
      rw [hα1, pow_one, hp1, hm_eq]; ring
    set h := (P₁ + 1) / 2
    have h2h : 2 * h = P₁ + 1 := by have := P.hp4; omega
    have hh_pos : 0 < h := by omega
    have hσ_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    have hcop_A_b2 : Nat.Coprime (P₁ * P₂ ^ 2) (b ^ 2) :=
      ((hcop_P1_b.mul_left (hcop_P2_b.pow_left 2)).pow_right 2)
    have hcop_P1_P22 : Nat.Coprime P₁ (P₂ ^ 2) :=
      ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow_right 2
    have hbal : h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P₁ * P₂ ^ 2 * b ^ 2 := by
      have h2bal : 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by
        calc
          2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
            = (2 * h) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
          _ = σ 1 P₁ * σ 1 (P₂ ^ 2) * σ 1 (b ^ 2) := by
              rw [h2h, sigma_prime_pow_one_eq_sp21 hP₁_pr, sigma_prime_pow_two_eq_sp21 hP₂_pr]
          _ = σ 1 (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) := by
              rw [isMultiplicative_sigma.map_mul_of_coprime hcop_P1_P22]
          _ = σ 1 (P₁ * P₂ ^ 2 * b ^ 2) :=
              (isMultiplicative_sigma.map_mul_of_coprime hcop_A_b2).symm
          _ = 2 * n := by rw [← hn_eq, hσ_n]
          _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by rw [hn_eq]
      exact Nat.mul_left_cancel (by decide : 0 < 2) h2bal
    have hσb_pos : 0 < σ 1 (b ^ 2) := by
      have := odd_sigma_one_sq_of_odd_sp21 hb_od; obtain ⟨u, hu⟩ := this; omega
    have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
      have hmul : (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) < (P₁ * P₂ ^ 2) * (2 * b ^ 2) := by
        have h1 : P₁ * P₂ ^ 2 < 2 * h * (P₂ ^ 2 + P₂ + 1) := by
          rw [h2h]; exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (by omega)
        calc
          (P₁ * P₂ ^ 2) * σ 1 (b ^ 2) < (2 * h * (P₂ ^ 2 + P₂ + 1)) * σ 1 (b ^ 2) :=
              Nat.mul_lt_mul_of_pos_right h1 hσb_pos
          _ = 2 * (h * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) := by ring
          _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by rw [hbal]
          _ = (P₁ * P₂ ^ 2) * (2 * b ^ 2) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hcop_P1_h : Nat.Coprime P₁ h := by
      refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have hle := Nat.le_of_dvd hh_pos hd
      omega
    have hcop_P1_sum : Nat.Coprime P₁ (P₂ ^ 2 + P₂ + 1) :=
      hP₁_pr.coprime_iff_not_dvd.mpr (hp1 ▸ hp_dvd)
    have hP₁_dvd_σb : P₁ ∣ σ 1 (b ^ 2) :=
      (hcop_P1_h.mul_right hcop_P1_sum).dvd_of_dvd_mul_left ⟨P₂ ^ 2 * b ^ 2, by linarith⟩
    have hcop_P2_sum : Nat.Coprime P₂ (P₂ ^ 2 + P₂ + 1) := by
      refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
      have h1 : P₂ ∣ P₂ ^ 2 + P₂ := by rw [sq]; exact dvd_add (dvd_mul_left P₂ P₂) dvd_rfl
      exact hP₂_pr.not_dvd_one ((Nat.dvd_add_right h1).mp hd)
    by_cases hP₂2_h : P₂ ^ 2 ∣ h
    · -- III-2a: `P₂^2 ∣ h` ⇒ `P₁ ≥ 2 * P₂^2 - 1 > P₂^2` and `2 * b^2 > P₁` ⇒ `P₂^6 < 2 * n`
      have hP₁_gt : P₂ ^ 2 < P₁ := by
        have hle := Nat.le_of_dvd hh_pos hP₂2_h
        have hsq_ge : 169 ≤ P₂ ^ 2 := le_trans (by decide : 169 ≤ 13 ^ 2) (Nat.pow_le_pow_left hP₂_13 2)
        omega
      have h2b2_gt : P₁ < 2 * b ^ 2 := lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hP₁_dvd_σb) hσb_lt
      have h6 : P₂ ^ 6 < 2 * n := by
        calc
          P₂ ^ 6 = P₂ ^ 2 * P₂ ^ 2 * P₂ ^ 2 := by ring
          _ < P₁ * P₂ ^ 2 * P₁ :=
              Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_pos_right hP₁_gt (pow_pos hP₂_pr.pos 2)) hP₁_gt
          _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
              Nat.mul_lt_mul_of_pos_left h2b2_gt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
          _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by ring
          _ = 2 * n := by rw [hn_eq]
      exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) h6
    · by_cases hP₂_h : P₂ ∣ h
      · -- III-2b: `P₂ ∥ h` → unified parity engine with `Q = P₂`!
        set w := h / P₂
        have hh_eq : h = P₂ * w := (Nat.mul_div_cancel' hP₂_h).symm
        have hw_pos : 1 ≤ w := Nat.div_pos (Nat.le_of_dvd hh_pos hP₂_h) hP₂_pr.pos
        have hP₂_ndvd_w : ¬ (P₂ ∣ w) := fun hd ↦
          hP₂2_h (by rw [hh_eq, sq]; exact mul_dvd_mul_left P₂ hd)
        have hbal' : w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) = P₁ * P₂ * b ^ 2 := by
          have hmul : P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2)) = P₂ * (P₁ * P₂ * b ^ 2) := by
            calc
              P₂ * (w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2))
                = (P₂ * w) * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := by ring
              _ = P₁ * P₂ ^ 2 * b ^ 2 := by rw [← hh_eq, hbal]
              _ = P₂ * (P₁ * P₂ * b ^ 2) := by ring
          exact Nat.mul_left_cancel hP₂_pr.pos hmul
        have hP₂_dvd_σb : P₂ ∣ σ 1 (b ^ 2) :=
          ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_ndvd_w).mul_right hcop_P2_sum).dvd_of_dvd_mul_left
            ⟨P₁ * b ^ 2, by linarith⟩
        have hP₁P₂_dvd : P₁ * P₂ ∣ σ 1 (b ^ 2) :=
          ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').mul_dvd_of_dvd_of_dvd
            hP₁_dvd_σb hP₂_dvd_σb
        set c := σ 1 (b ^ 2) / (P₁ * P₂)
        have hσb_eq : σ 1 (b ^ 2) = c * P₁ * P₂ := by
          have h := (Nat.div_mul_cancel hP₁P₂_dvd).symm
          change σ 1 (b ^ 2) = c * (P₁ * P₂) at h
          rw [h]; ring
        have hb2_eq : b ^ 2 = c * w * (P₂ ^ 2 + P₂ + 1) := by
          have hmul : (P₁ * P₂) * b ^ 2 = (P₁ * P₂) * (c * w * (P₂ ^ 2 + P₂ + 1)) := by
            calc
              (P₁ * P₂) * b ^ 2 = P₁ * P₂ * b ^ 2 := by ring
              _ = w * (P₂ ^ 2 + P₂ + 1) * σ 1 (b ^ 2) := hbal'.symm
              _ = w * (P₂ ^ 2 + P₂ + 1) * (c * P₁ * P₂) := by rw [hσb_eq]
              _ = (P₁ * P₂) * (c * w * (P₂ ^ 2 + P₂ + 1)) := by ring
          exact Nat.mul_left_cancel (Nat.mul_pos hP₁_pr.pos hP₂_pr.pos) hmul
        have hc_pos : 1 ≤ c := by
          rcases Nat.eq_zero_or_pos c with h0 | hp
          · rw [h0, zero_mul, zero_mul] at hb2_eq
            have := pow_pos hb_pos 2; omega
          · exact hp
        have h2wP2 : 2 * w * P₂ = P₁ + 1 := by rw [← h2h, hh_eq]; ring
        have hΔ_eq : 2 * b ^ 2 - σ 1 (b ^ 2) = c * (P₁ + P₂ + 1 + 2 * w) := by
          have h2b : 2 * b ^ 2 = c * P₁ * P₂ + c * (P₁ + P₂ + 1 + 2 * w) := by
            calc
              2 * b ^ 2 = c * ((2 * w * P₂) * P₂ + (2 * w * P₂) + 2 * w) := by rw [hb2_eq]; ring
              _ = c * ((P₁ + 1) * P₂ + (P₁ + 1) + 2 * w) := by rw [h2wP2]
              _ = c * P₁ * P₂ + c * (P₁ + P₂ + 1 + 2 * w) := by ring
          rw [hσb_eq]; omega
        have hΔ_lt_2cP1 : 2 * b ^ 2 - σ 1 (b ^ 2) < 2 * c * P₁ := by
          rw [hΔ_eq]
          have hlin : P₁ + P₂ + 1 + 2 * w < 2 * P₁ := by
            obtain ⟨w', hw'⟩ := Nat.exists_eq_add_of_le hw_pos
            obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le hP₂_13
            have hrel : 2 * (1 + w') * (13 + q') = P₁ + 1 := by rw [← hw', ← hq']; exact h2wP2
            have hid : 2 * (1 + w') * (13 + q') = 2 * w' * q' + 26 * w' + 2 * q' + 26 := by ring
            omega
          calc
            c * (P₁ + P₂ + 1 + 2 * w) < c * (2 * P₁) := Nat.mul_lt_mul_of_pos_left hlin hc_pos
            _ = 2 * c * P₁ := by ring
        have hΔ_lt : P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < 2 * c * P₁ * P₂ := by
          calc
            P₂ * (2 * b ^ 2 - σ 1 (b ^ 2)) < P₂ * (2 * c * P₁) :=
                Nat.mul_lt_mul_of_pos_left hΔ_lt_2cP1 hP₂_pr.pos
            _ = 2 * c * P₁ * P₂ := by ring
        have h2n_gt : c * P₂ * P₁ ^ 2 * P₂ ^ 2 < 2 * n := by
          calc
            c * P₂ * P₁ ^ 2 * P₂ ^ 2 = P₁ * P₂ ^ 2 * σ 1 (b ^ 2) := by rw [hσb_eq]; ring
            _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
                Nat.mul_lt_mul_of_pos_left hσb_lt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
            _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by ring
            _ = 2 * n := by rw [hn_eq]
        exact parity_engine_p2_pow_21_sp21 hP₁_pr hP₂_pr hP₂_13 hP₂_od le_rfl (le_of_lt hP₂_lt_P₁)
          hb_pos hb_od hb_lt hσb_eq hσb_lt hΔ_lt h2n_gt
      · -- III-2c: `¬ (P₂ ∣ h)` ⇒ `P₁ * P₂^2 ∣ σ(b^2) < 2 * b^2` ⇒ `P₂^6 < 2 * n`
        have hP₂2_dvd_σb : P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
          (((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_h).mul_right hcop_P2_sum).pow_left 2).dvd_of_dvd_mul_left
            ⟨P₁ * b ^ 2, by linarith⟩
        have hprod_dvd : P₁ * P₂ ^ 2 ∣ σ 1 (b ^ 2) :=
          hcop_P1_P22.mul_dvd_of_dvd_of_dvd hP₁_dvd_σb hP₂2_dvd_σb
        have h2b2_gt : P₁ * P₂ ^ 2 < 2 * b ^ 2 :=
          lt_of_le_of_lt (Nat.le_of_dvd hσb_pos hprod_dvd) hσb_lt
        have h6 : P₂ ^ 6 < 2 * n := by
          calc
            P₂ ^ 6 = P₂ * P₂ ^ 2 * (P₂ * P₂ ^ 2) := by ring
            _ < P₁ * P₂ ^ 2 * (P₁ * P₂ ^ 2) :=
                Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ (pow_pos hP₂_pr.pos 2))
                  (Nat.mul_lt_mul_of_pos_right hP₂_lt_P₁ (pow_pos hP₂_pr.pos 2))
            _ < P₁ * P₂ ^ 2 * (2 * b ^ 2) :=
                Nat.mul_lt_mul_of_pos_left h2b2_gt (Nat.mul_pos hP₁_pr.pos (pow_pos hP₂_pr.pos 2))
            _ = 2 * (P₁ * P₂ ^ 2 * b ^ 2) := by ring
            _ = 2 * n := by rw [hn_eq]
        exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) h6

/-- **[Headline World Record — Shattering Zelinsky (2019) `P₂(n) ^ 5 < n` (`4/21 < 1/5`)]**:
Every odd perfect number `n` unconditionally satisfies
`(nthLargestPrimeFactor n 2) ^ 21 < 2700 * n ^ 4`. -/
theorem odd_perfect_second_prime_pow_twentyone_lt
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 2) ^ 21 < 2700 * n ^ 4 := by
  obtain ⟨hω6, _, _, _, hP₂_17, _⟩ := top_primes_lower_bounds_sp21 n hodd hperf
  have hP₂_13 : 13 ≤ nthLargestPrimeFactor n 2 := by omega
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  obtain ⟨hP₁_mem, hP₁_pr, hP₁_od, _, _⟩ := hspec.2.1 1 (by decide) (by omega)
  obtain ⟨hP₂_mem, hP₂_pr, hP₂_od, _, _⟩ := hspec.2.1 2 (by decide) (by omega)
  have hP₂_lt_P₁ : P₂ < P₁ := hspec.2.2 1 2 (by decide) (by decide) (by omega)
  have hle_P₂ := (primeFactors_le_top_two_sp21 (by omega : 2 ≤ omega n)).2
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := m_pos_sp21 P
  set v₁ := n.factorization P₁
  set v₂ := n.factorization P₂
  have hv₁_1 : 1 ≤ v₁ :=
    (hP₁_pr.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hP₁_mem)
  have hv₂_1 : 1 ≤ v₂ :=
    (hP₂_pr.dvd_iff_one_le_factorization hperf.2.ne').mp (Nat.dvd_of_mem_primeFactors hP₂_mem)
  have hcop_12 : Nat.Coprime (P₁ ^ v₁) (P₂ ^ v₂) :=
    ((Nat.coprime_primes hP₁_pr hP₂_pr).mpr hP₂_lt_P₁.ne').pow v₁ v₂
  have hA_dvd : P₁ ^ v₁ * P₂ ^ v₂ ∣ n :=
    hcop_12.mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd n P₁) (Nat.ordProj_dvd n P₂)
  set B := n / (P₁ ^ v₁ * P₂ ^ v₂)
  have hn_eq : n = P₁ ^ v₁ * P₂ ^ v₂ * B := (Nat.mul_div_cancel' hA_dvd).symm
  have hB_pos : 0 < B :=
    Nat.div_pos (Nat.le_of_dvd hperf.2 hA_dvd)
      (Nat.mul_pos (pow_pos hP₁_pr.pos v₁) (pow_pos hP₂_pr.pos v₂))
  have hcop_P1_B : Nat.Coprime P₁ B := by
    refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : P₁ ^ (v₁ + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      obtain ⟨u, hu⟩ := hd
      exact ⟨u * P₂ ^ v₂, by rw [hu]; ring⟩
    have hle : v₁ + 1 ≤ n.factorization P₁ := (hP₁_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp h
    omega
  have hcop_P2_B : Nat.Coprime P₂ B := by
    refine hP₂_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : P₂ ^ (v₂ + 1) ∣ n := by
      rw [hn_eq, pow_succ]
      obtain ⟨u, hu⟩ := hd
      exact ⟨u * P₁ ^ v₁, by rw [hu]; ring⟩
    have hle : v₂ + 1 ≤ n.factorization P₂ := (hP₂_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp h
    omega
  have hcop_AB : Nat.Coprime (P₁ ^ v₁ * P₂ ^ v₂) B :=
    (hcop_P1_B.pow_left v₁).mul_left (hcop_P2_B.pow_left v₂)
  have hσ_eq : σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂) * σ 1 B = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := by
    have hσ_n : σ 1 n = 2 * n := by
      rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
    calc
      σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂) * σ 1 B
        = σ 1 (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B := by
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop_12]
      _ = σ 1 (P₁ ^ v₁ * P₂ ^ v₂ * B) :=
            (isMultiplicative_sigma.map_mul_of_coprime hcop_AB).symm
      _ = 2 * n := by rw [← hn_eq, hσ_n]
      _ = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := by rw [hn_eq]; ring
  have hσB_pos : 0 < σ 1 B := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun x hx ↦ Nat.pos_of_mem_divisors hx)
      ⟨1, Nat.one_mem_divisors.mpr hB_pos.ne'⟩
  have hσB_lt : σ 1 B < 2 * B := by
    have h1 : P₁ ^ v₁ < σ 1 (P₁ ^ v₁) := prime_pow_lt_sigma_sp21 hP₁_pr hv₁_1
    have h2 : P₂ ^ v₂ < σ 1 (P₂ ^ v₂) := prime_pow_lt_sigma_sp21 hP₂_pr hv₂_1
    have hmul : (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B < (P₁ ^ v₁ * P₂ ^ v₂) * (2 * B) := by
      calc
        (P₁ ^ v₁ * P₂ ^ v₂) * σ 1 B < (σ 1 (P₁ ^ v₁) * σ 1 (P₂ ^ v₂)) * σ 1 B :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_lt_of_lt h1 h2) hσB_pos
        _ = 2 * P₁ ^ v₁ * P₂ ^ v₂ * B := hσ_eq
        _ = (P₁ ^ v₁ * P₂ ^ v₂) * (2 * B) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  -- Valuation parity characterization from `OddPerfectParams`
  have hval_spec : ∀ r ∈ n.primeFactors,
      (r = P.p ∧ n.factorization r = P.α) ∨
      (r ≠ P.p ∧ r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧
        1 ≤ P.m.factorization r) := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    by_cases hrp : r = P.p
    · left
      refine ⟨hrp, ?_⟩
      have hm_r : P.m.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hd
        have h1 : P.p ∣ P.m := hrp ▸ hd
        exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) h1
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
        hrp, P.hp_prime.factorization_self, smul_eq_mul, mul_one,
        ← hrp, hm_r, smul_zero, add_zero]
    · right
      have hr_m : r ∈ P.m.primeFactors := by
        have hpf := (omega_and_radical_eq_of_params n P).1
        rw [hpf, Finset.mem_insert] at hr
        exact hr.resolve_left hrp
      have hp_r : P.p.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hd
        exact hrp ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hd)
      have hn_r : n.factorization r = 2 * P.m.factorization r := by
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
          hp_r, smul_zero, zero_add, smul_eq_mul]
      have he1 : 1 ≤ P.m.factorization r :=
        (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      exact ⟨hrp, hr_m, hn_r, he1⟩
  -- Case 0a: `6 ≤ v₁ + v₂`
  by_cases h6 : 6 ≤ v₁ + v₂
  · have hP₂6 : P₂ ^ 6 < 2 * n := by
      have hle : P₂ ^ 6 ≤ P₁ ^ v₁ * P₂ ^ v₂ := by
        calc
          P₂ ^ 6 ≤ P₂ ^ (v₁ + v₂) := Nat.pow_le_pow_right hP₂_pr.pos h6
          _ = P₂ ^ v₁ * P₂ ^ v₂ := pow_add P₂ v₁ v₂
          _ ≤ P₁ ^ v₁ * P₂ ^ v₂ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (le_of_lt hP₂_lt_P₁) v₁)
      have hn_ge : P₁ ^ v₁ * P₂ ^ v₂ ≤ n := Nat.le_of_dvd hperf.2 hA_dvd
      omega
    exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) hP₂6
  -- Now `v₁ + v₂ ≤ 5`
  have hα_cases : P.α = 1 ∨ 5 ≤ P.α := by have := P.hα4; omega
  rcases hval_spec P₁ hP₁_mem with ⟨hp1, hv1_eq⟩ | ⟨hP₁_nep, hP₁_m, hv1_eq, he1_1⟩
  · -- `P₁ = P.p`
    rcases hval_spec P₂ hP₂_mem with ⟨hp2, _⟩ | ⟨_, hP₂_m, hv2_eq, he2_1⟩
    · omega
    · rcases hα_cases with hα1 | hα5
      · have hv1_1 : v₁ = 1 := by dsimp only [v₁]; rw [hv1_eq, hα1]
        have he2_cases : P.m.factorization P₂ = 1 ∨ P.m.factorization P₂ = 2 := by
          dsimp only [v₂] at h6; omega
        rcases he2_cases with he2_eq1 | he2_eq2
        · -- Regime III: `(v₁, v₂) = (1, 2)`
          exact regime_III_sp21 hodd hperf P hα1 hP₁_pr hP₂_pr hP₂_od hP₂_13 hP₂_lt_P₁
            hp1.symm hP₂_m he2_eq1 hle_P₂
        · -- Case 0b: `(v₁, v₂) = (1, 4)`
          have hv2_4 : v₂ = 4 := by dsimp only [v₂]; rw [hv2_eq, he2_eq2]
          rw [hv1_1, hv2_4, pow_one] at hn_eq hσ_eq
          rw [sigma_prime_pow_one_eq_sp21 hP₁_pr] at hσ_eq
          have hP₂4_dvd : P₂ ^ 4 ∣ (P₁ + 1) * σ 1 B := by
            have hcop := (prime_coprime_sigma_one_prime_pow hP₂_pr 4).pow_left 4
            exact hcop.dvd_of_dvd_mul_left ⟨2 * P₁ * B, by linarith⟩
          by_cases hP₂2_σB : P₂ ^ 2 ∣ σ 1 B
          · have h2B : P₂ ^ 2 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₂2_σB) hσB_lt
            have hlt : P₂ ^ 6 < 2 * n := by
              calc
                P₂ ^ 6 = 1 * P₂ ^ 4 * P₂ ^ 2 := by ring
                _ < P₁ * P₂ ^ 4 * (2 * B) :=
                    Nat.mul_lt_mul_of_lt_of_lt
                      (Nat.mul_lt_mul_of_pos_right hP₁_pr.one_lt (pow_pos hP₂_pr.pos 4)) h2B
                _ = 2 * (P₁ * P₂ ^ 4 * B) := by ring
                _ = 2 * n := by rw [hn_eq]
            exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) hlt
          · have hP₂3_dvd : P₂ ^ 3 ∣ P₁ + 1 := by
              by_cases hP₂_σB : P₂ ∣ σ 1 B
              · obtain ⟨u, hu⟩ := hP₂_σB
                have hnd : ¬ (P₂ ∣ u) := fun h ↦ hP₂2_σB (by rw [hu, sq]; exact mul_dvd_mul_left P₂ h)
                have h1 : P₂ * P₂ ^ 3 ∣ P₂ * ((P₁ + 1) * u) := by
                  have hpow : P₂ * P₂ ^ 3 = P₂ ^ 4 := by ring
                  rw [hpow, show P₂ * ((P₁ + 1) * u) = (P₁ + 1) * (P₂ * u) by ring, ← hu]
                  exact hP₂4_dvd
                have h2 : P₂ ^ 3 ∣ (P₁ + 1) * u := (Nat.mul_dvd_mul_iff_left hP₂_pr.pos).mp h1
                exact ((hP₂_pr.coprime_iff_not_dvd.mpr hnd).pow_left 3).dvd_of_dvd_mul_right h2
              · have h4 := ((hP₂_pr.coprime_iff_not_dvd.mpr hP₂_σB).pow_left 4).dvd_of_dvd_mul_right hP₂4_dvd
                exact dvd_trans (Nat.pow_dvd_pow P₂ (by decide)) h4
            have h2_dvd : 2 ∣ P₁ + 1 := by
              obtain ⟨u, hu⟩ := hP₁_od
              exact ⟨u + 1, by dsimp only [P₁]; omega⟩
            have h2P₂3 : 2 * P₂ ^ 3 ∣ P₁ + 1 :=
              (hP₂_od.pow.coprime_two_left).mul_dvd_of_dvd_of_dvd h2_dvd hP₂3_dvd
            have hP₁_gt : P₂ ^ 3 < P₁ := by
              have hle := Nat.le_of_dvd (Nat.succ_pos P₁) h2P₂3
              have hge : 2 ≤ P₂ ^ 3 :=
                le_trans (by decide : 2 ≤ 13 ^ 3) (Nat.pow_le_pow_left hP₂_13 3)
              omega
            have hlt : P₂ ^ 6 < 2 * n := by
              have h7 : P₂ ^ 7 < n := by
                calc
                  P₂ ^ 7 = P₂ ^ 3 * P₂ ^ 4 * 1 := by ring
                  _ < P₁ * P₂ ^ 4 * B :=
                      Nat.mul_lt_mul_of_lt_of_le
                        (Nat.mul_lt_mul_of_pos_right hP₁_gt (pow_pos hP₂_pr.pos 4))
                        hB_pos hB_pos
                  _ = n := hn_eq.symm
              have h67 : P₂ ^ 6 ≤ P₂ ^ 7 := Nat.pow_le_pow_right hP₂_pr.pos (by decide)
              omega
            exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) hlt
      · exfalso; dsimp only [v₁, v₂] at h6; omega
  · -- `P₁ ≠ P.p`
    rcases hval_spec P₂ hP₂_mem with ⟨hp2, hv2_eq⟩ | ⟨_, _, hv2_eq, he2_1⟩
    · -- `P₂ = P.p`
      rcases hα_cases with hα1 | hα5
      · have hv2_1 : v₂ = 1 := by dsimp only [v₂]; rw [hv2_eq, hα1]
        have he1_cases : P.m.factorization P₁ = 1 ∨ P.m.factorization P₁ = 2 := by
          dsimp only [v₁] at h6; omega
        rcases he1_cases with he1_eq1 | he1_eq2
        · -- Regime II: `(v₁, v₂) = (2, 1)`
          exact regime_II_sp21 hodd hperf P hα1 hP₁_pr hP₁_od hP₂_pr hP₂_od hP₂_13 hP₂_lt_P₁
            hp2.symm hP₁_m he1_eq1 hle_P₂
        · -- Case 0c: `(v₁, v₂) = (4, 1)`
          have hv1_4 : v₁ = 4 := by dsimp only [v₁]; rw [hv1_eq, he1_eq2]
          rw [hv1_4, hv2_1, pow_one] at hn_eq hσ_eq
          rw [sigma_prime_pow_one_eq_sp21 hP₂_pr] at hσ_eq
          have hcop_P1_P21 : Nat.Coprime P₁ (P₂ + 1) := by
            refine hP₁_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
            have h2 := odd_prime_ge_of_gt_sp21 hP₂_od hP₁_od hP₂_lt_P₁
            have := Nat.le_of_dvd (Nat.succ_pos P₂) hd
            omega
          have hP₁4_σB : P₁ ^ 4 ∣ σ 1 B := by
            have hcop := ((prime_coprime_sigma_one_prime_pow hP₁_pr 4).mul_right hcop_P1_P21).pow_left 4
            exact hcop.dvd_of_dvd_mul_left ⟨2 * P₂ * B, by linarith⟩
          have h2B : P₁ ^ 4 < 2 * B := lt_of_le_of_lt (Nat.le_of_dvd hσB_pos hP₁4_σB) hσB_lt
          have hlt : P₂ ^ 6 < 2 * n := by
            calc
              P₂ ^ 6 = P₂ ^ 4 * 1 * P₂ ^ 2 := by ring
              _ < P₁ ^ 4 * P₂ * (2 * B) :=
                  Nat.mul_lt_mul_of_lt_of_lt
                    (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide))
                      hP₂_pr.one_lt)
                    (lt_trans (Nat.pow_lt_pow_left hP₂_lt_P₁ (by decide) |>.trans_le
                      (Nat.pow_le_pow_right hP₁_pr.pos (by decide : 2 ≤ 4))) h2B)
              _ = 2 * (P₁ ^ 4 * P₂ * B) := by ring
              _ = 2 * n := by rw [hn_eq]
          exact p2_pow_21_of_pow_6_lt_sp21 hP₂_13 (by norm_num) hlt
      · exfalso; dsimp only [v₁, v₂] at h6; omega
    · -- Neither `P₁` nor `P₂` is `P.p`: Regime I `(v₁, v₂) = (2, 2)`
      have hv1_2 : v₁ = 2 := by dsimp only [v₁, v₂] at h6 ⊢; omega
      have hv2_2 : v₂ = 2 := by dsimp only [v₁, v₂] at h6 ⊢; omega
      rw [hv1_2, hv2_2] at hn_eq hσ_eq
      rw [sigma_prime_pow_two_eq_sp21 hP₁_pr, sigma_prime_pow_two_eq_sp21 hP₂_pr] at hσ_eq
      exact regime_I_sp21 hP₁_pr hP₁_od hP₂_pr hP₂_od hP₂_13 hP₂_lt_P₁ hn_eq hσ_eq hσB_lt hσB_pos

/-! ### Block 3 — Universal Pure-`ℕ` Bounds on `P₃(n)` and `P_k(n)` (`k ≥ 3`) -/

/-- Pure-`ℕ` Bernoulli inequality: `(P - k) * P ^ (k - 1) ≤ (P - 1) ^ k` for `1 ≤ k ≤ P`. -/
private theorem bernoulli_nat_sp21 (k P : ℕ) (hk1 : 1 ≤ k) (hkP : k ≤ P) :
    (P - k) * P ^ (k - 1) ≤ (P - 1) ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  clear hk1
  induction m with
  | zero => simp only [zero_add, Nat.sub_self, pow_zero, mul_one, pow_one, le_rfl]
  | succ m ih =>
    have hmP : m + 1 ≤ P := by omega
    have hih := ih hmP
    have hstep : (P - (m + 1 + 1)) * P ≤ (P - (m + 1)) * (P - 1) := by
      obtain ⟨x, hx⟩ := Nat.exists_eq_add_of_le hkP
      have h1 : P - (m + 1 + 1) = x := by omega
      have h2 : P - (m + 1) = x + 1 := by omega
      have h3 : P - 1 = x + m + 1 := by omega
      rw [h1, h2, h3, hx]
      have hid : (x + 1) * (x + m + 1) = x * (m + 1 + 1 + x) + (m + 1) := by ring
      omega
    calc
      (P - (m + 1 + 1)) * P ^ (m + 1 + 1 - 1)
        = ((P - (m + 1 + 1)) * P) * P ^ m := by
            rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ]; ring
      _ ≤ ((P - (m + 1)) * (P - 1)) * P ^ m := Nat.mul_le_mul_right _ hstep
      _ = (P - 1) * ((P - (m + 1)) * P ^ (m + 1 - 1)) := by
            rw [show m + 1 - 1 = m by omega]; ring
      _ ≤ (P - 1) * (P - 1) ^ (m + 1) := Nat.mul_le_mul_left _ hih
      _ = (P - 1) ^ (m + 1 + 1) := (pow_succ' (P - 1) (m + 1)).symm

/-- Multiplicativity of `σ 1` on a product of distinct prime squares. -/
private theorem sigma_one_prod_prime_sq_sp21 (U : Finset ℕ) (hpr : ∀ s ∈ U, s.Prime) :
    σ 1 (∏ s ∈ U, s ^ 2) = ∏ s ∈ U, (s ^ 2 + s + 1) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, sigma_one_apply, Nat.divisors_one, Finset.sum_singleton]
  | insert a s ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hs_pr : ∀ r ∈ s, r.Prime := fun r hr ↦ hpr r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime (a ^ 2) (∏ r ∈ s, r ^ 2) := by
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      exact ((Nat.coprime_primes ha_pr (hs_pr r hr)).mpr (fun heq ↦ ha (heq ▸ hr))).pow 2 2
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_prime_pow_two_eq_sp21 ha_pr, ih hs_pr]

/-- Pure-`ℕ` upper bound `(Pk - k) * σ 1 A < Pk * A` for `A = p * ∏ s ∈ U, s^2` with `k = U.card + 1`
distinct primes all `≥ Pk > k`. -/
private theorem sigma_A_lt_bernoulli_sp21 {T : Finset ℕ} {p Pk : ℕ}
    (hp_mem : p ∈ T) (hpr : ∀ s ∈ T, s.Prime ∧ Pk ≤ s)
    (hk1 : 1 ≤ T.card) (hk_lt : T.card < Pk) :
    let U := T.erase p
    let A := p * ∏ s ∈ U, s ^ 2
    (Pk - T.card) * σ 1 A < Pk * A := by
  intro U A
  have hp_pr : p.Prime := (hpr p hp_mem).1
  have hPk_le_p : Pk ≤ p := (hpr p hp_mem).2
  have hPk_ge2 : 2 ≤ Pk := by omega
  have hU_pr : ∀ s ∈ U, s.Prime := fun s hs ↦ (hpr s (Finset.mem_of_mem_erase hs)).1
  have hU_card : U.card + 1 = T.card := by
    dsimp only [U]; rw [Finset.card_erase_of_mem hp_mem]; omega
  have hcop_pU : Nat.Coprime p (∏ s ∈ U, s ^ 2) := by
    refine Nat.Coprime.prod_right fun s hs ↦ ?_
    have hne : p ≠ s := (Finset.mem_erase.mp hs).1.symm
    exact ((Nat.coprime_primes hp_pr (hU_pr s hs)).mpr hne).pow_right 2
  have hσA : σ 1 A = (p + 1) * ∏ s ∈ U, (s ^ 2 + s + 1) := by
    dsimp only [A]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pU,
      sigma_prime_pow_one_eq_sp21 hp_pr, sigma_one_prod_prime_sq_sp21 U hU_pr]
  have hp_ineq : (p + 1) * (Pk - 1) < p * Pk := by
    have hid : (p + 1) * (Pk - 1) + (p - Pk + 1) = p * Pk := by
      zify [show 1 ≤ Pk by omega, hPk_le_p]; ring
    omega
  have hU_ineq : (∏ s ∈ U, (s ^ 2 + s + 1)) * (Pk - 1) ^ U.card ≤
      (∏ s ∈ U, s ^ 2) * Pk ^ U.card := by
    have h1 : (∏ s ∈ U, (s ^ 2 + s + 1)) * (Pk - 1) ^ U.card =
        ∏ s ∈ U, ((s ^ 2 + s + 1) * (Pk - 1)) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    have h2 : (∏ s ∈ U, s ^ 2) * Pk ^ U.card = ∏ s ∈ U, (s ^ 2 * Pk) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [h1, h2]
    refine Finset.prod_le_prod fun s hs ↦ ?_
    have hPk_le_s : Pk ≤ s := (hpr s (Finset.mem_of_mem_erase hs)).2
    have hle1 : (s + 1) * (Pk - 1) ≤ (s + 1) * (s - 1) :=
      Nat.mul_le_mul_left (s + 1) (by omega)
    have hid : (s ^ 2 + s + 1) * (Pk - 1) + (s ^ 2 - (s + 1) * (Pk - 1)) = s ^ 2 * Pk := by
      have hsq : (s + 1) * (s - 1) + 1 = s ^ 2 := by
        zify [show 1 ≤ s by omega]; ring
      zify [show 1 ≤ Pk by omega, show (s + 1) * (Pk - 1) ≤ s ^ 2 by omega]; ring
    omega
  have hU_pos : 0 < (∏ s ∈ U, s ^ 2) * Pk ^ U.card :=
    Nat.mul_pos (Finset.prod_pos fun s hs ↦ pow_pos (hU_pr s hs).pos 2) (pow_pos (by omega) _)
  have hprod_lt : σ 1 A * (Pk - 1) ^ T.card < A * Pk ^ T.card := by
    have hmul : ((p + 1) * (Pk - 1)) * ((∏ s ∈ U, (s ^ 2 + s + 1)) * (Pk - 1) ^ U.card) <
        (p * Pk) * ((∏ s ∈ U, s ^ 2) * Pk ^ U.card) :=
      Nat.mul_lt_mul_of_lt_of_le hp_ineq hU_ineq hU_pos
    have hL : ((p + 1) * (Pk - 1)) * ((∏ s ∈ U, (s ^ 2 + s + 1)) * (Pk - 1) ^ U.card) =
        σ 1 A * (Pk - 1) ^ T.card := by
      rw [hσA, ← hU_card, pow_succ]; ring
    have hR : (p * Pk) * ((∏ s ∈ U, s ^ 2) * Pk ^ U.card) = A * Pk ^ T.card := by
      dsimp only [A]; rw [← hU_card, pow_succ]; ring
    rwa [hL, hR] at hmul
  have hbern := bernoulli_nat_sp21 T.card Pk hk1 (le_of_lt hk_lt)
  have hbern_mul : (Pk - T.card) * Pk ^ T.card ≤ Pk * (Pk - 1) ^ T.card := by
    calc
      (Pk - T.card) * Pk ^ T.card = ((Pk - T.card) * Pk ^ (T.card - 1)) * Pk := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk1]
      _ ≤ (Pk - 1) ^ T.card * Pk := Nat.mul_le_mul_right Pk hbern
      _ = Pk * (Pk - 1) ^ T.card := by ring
  have hmul : (Pk - 1) ^ T.card * ((Pk - T.card) * σ 1 A) <
      (Pk - 1) ^ T.card * (Pk * A) := by
    calc
      (Pk - 1) ^ T.card * ((Pk - T.card) * σ 1 A)
        = (Pk - T.card) * (σ 1 A * (Pk - 1) ^ T.card) := by ring
      _ < (Pk - T.card) * (A * Pk ^ T.card) := Nat.mul_lt_mul_of_pos_left hprod_lt (by omega)
      _ = A * ((Pk - T.card) * Pk ^ T.card) := by ring
      _ ≤ A * (Pk * (Pk - 1) ^ T.card) := Nat.mul_le_mul_left A hbern_mul
      _ = (Pk - 1) ^ T.card * (Pk * A) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

/-- Lower bound `1 + m ^ 2 ≤ σ 1 (m ^ 2)` for `2 ≤ m`. -/
private theorem one_add_sq_le_sigma_sq_sp21 {m : ℕ} (hm2 : 2 ≤ m) :
    1 + m ^ 2 ≤ σ 1 (m ^ 2) := by
  have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have h1_lt : 1 < m ^ 2 := by nlinarith
  have hsub : ({1, m ^ 2} : Finset ℕ) ⊆ (m ^ 2).divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    refine Nat.mem_divisors.mpr ⟨?_, hm2_ne⟩
    rcases hd with rfl | rfl
    · exact one_dvd _
    · exact dvd_rfl
  have hle : ∑ d ∈ ({1, m ^ 2} : Finset ℕ), d ≤ σ 1 (m ^ 2) := by
    rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair h1_lt.ne] at hle
  exact hle

/-- Case 2 core engine for `P_k ^ 3 < C * b ^ 4` when `∃ r ∈ T, r ∣ σ 1 (b ^ 2)`,
covering `k = 3` (`C = 28`), `k = 4` (`C = 512`), and `5 ≤ k` (`C = 8 * k ^ 3`). -/
private theorem kth_prime_case2_single_div_sp21 {k A b r Pk C : ℕ}
    (hk3 : 3 ≤ k) (h2k_le_Pk : 2 * k ≤ Pk)
    (_hA_pos : 0 < A) (hb_pos : 0 < b) (hb_od : Odd b)
    (hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2) (hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2)
    (hbern : (Pk - k) * σ 1 A < Pk * A)
    (hr_pr : r.Prime) (hPk_le_r : Pk ≤ r) (hr_dvd : r ∣ σ 1 (b ^ 2))
    (hC_spec : (k = 3 ∧ 13 ≤ Pk ∧ 3 ≤ omega b ∧ C = 28) ∨
      (k = 4 ∧ 11 ≤ Pk ∧ 2 ≤ omega b ∧ C = 8 * k ^ 3) ∨
      (5 ≤ k ∧ C = 8 * k ^ 3)) :
    Pk ^ 3 < C * b ^ 4 := by
  have hC_ge28 : 28 ≤ C := by
    rcases hC_spec with ⟨_, _, _, rfl⟩ | ⟨hk4, _, _, rfl⟩ | ⟨hk5, rfl⟩
    · decide
    · rw [hk4]; decide
    · have : 5 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk5 3; omega
  have hC_ge_8k2 : 8 * k ^ 2 ≤ 3 * C := by
    rcases hC_spec with ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨hk5, rfl⟩
    · decide
    · decide
    · have : 8 * k ^ 2 ≤ 3 * (8 * k ^ 3) := by
        calc 8 * k ^ 2 = 8 * k ^ 2 * 1 := (mul_one _).symm
          _ ≤ 8 * k ^ 2 * (3 * k) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (8 * k ^ 3) := by ring
      exact this
  have hPk_pos : 0 < Pk := by omega
  have hσb_od : Odd (σ 1 (b ^ 2)) := odd_sigma_one_sq_of_odd_sp21 hb_od
  have hΔ_bound : (Pk - k) * (2 * b ^ 2 - σ 1 (b ^ 2)) < k * σ 1 (b ^ 2) := by
    have hmul : A * ((Pk - k) * (2 * b ^ 2)) < A * (Pk * σ 1 (b ^ 2)) := by
      calc
        A * ((Pk - k) * (2 * b ^ 2)) = (Pk - k) * (2 * A * b ^ 2) := by ring
        _ = (Pk - k) * (σ 1 A * σ 1 (b ^ 2)) := by rw [← hσ_eq]
        _ = ((Pk - k) * σ 1 A) * σ 1 (b ^ 2) := by ring
        _ < (Pk * A) * σ 1 (b ^ 2) :=
            Nat.mul_lt_mul_of_pos_right hbern (by obtain ⟨u, hu⟩ := hσb_od; omega)
        _ = A * (Pk * σ 1 (b ^ 2)) := by ring
    have h1 : (Pk - k) * (2 * b ^ 2) < Pk * σ 1 (b ^ 2) := Nat.lt_of_mul_lt_mul_left hmul
    have hsub : (Pk - k) * (2 * b ^ 2 - σ 1 (b ^ 2)) + (Pk - k) * σ 1 (b ^ 2) =
        (Pk - k) * (2 * b ^ 2) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hσb_lt)]
    have hPk_split : Pk * σ 1 (b ^ 2) = (Pk - k) * σ 1 (b ^ 2) + k * σ 1 (b ^ 2) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : k ≤ Pk)]
    omega
  have hr_prod : r ∣ ∏ q ∈ b.primeFactors, σ 1 (q ^ (2 * b.factorization q)) := by
    rwa [← sigma_one_sq_prod_sp21 hb_pos]
  obtain ⟨q, hq_mem, hr_dvd_q⟩ := prime_dvd_finset_prod_sp21 b.primeFactors _ hr_pr hr_prod
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_od : Odd q := odd_of_dvd_odd_sp21 hb_od (Nat.dvd_of_mem_primeFactors hq_mem)
  have hq3 : 3 ≤ q := by have := hq_pr.two_le; have := Nat.odd_iff.mp hq_od; omega
  set a := b.factorization q
  have ha1 : 1 ≤ a :=
    (hq_pr.dvd_iff_one_le_factorization hb_pos.ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  have hqa_dvd : q ^ a ∣ b := Nat.ordProj_dvd b q
  set b₀ := b / q ^ a
  have hb_eq : b = b₀ * q ^ a := (Nat.div_mul_cancel hqa_dvd).symm
  have hb₀_pos : 0 < b₀ := Nat.div_pos (Nat.le_of_dvd hb_pos hqa_dvd) (pow_pos hq_pr.pos a)
  have hb₀_od : Odd b₀ := odd_of_dvd_odd_sp21 hb_od ⟨q ^ a, hb_eq⟩
  have hcop_b₀q : Nat.Coprime b₀ q := by
    rw [Nat.coprime_comm]
    refine hq_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_
    have h : q ^ (a + 1) ∣ b := by
      rw [hb_eq, pow_succ]
      obtain ⟨u, hu⟩ := hd
      exact ⟨u, by rw [hu]; ring⟩
    have hle : a + 1 ≤ b.factorization q := (hq_pr.pow_dvd_iff_le_factorization hb_pos.ne').mp h
    omega
  set R := q ^ (2 * a)
  set sig := σ 1 R
  set c₀ := σ 1 (b₀ ^ 2)
  set c₁ := sig / r
  set t := σ 1 (b ^ 2) / r
  have hb2_eq : b ^ 2 = b₀ ^ 2 * R := by
    dsimp only [R]; rw [hb_eq, mul_pow, ← pow_mul, mul_comm a 2]
  have hσb_split : σ 1 (b ^ 2) = c₀ * sig := by
    rw [hb2_eq, isMultiplicative_sigma.map_mul_of_coprime ((hcop_b₀q.pow_left 2).pow_right (2 * a))]
  have hsig_eq : sig = c₁ * r := (Nat.div_mul_cancel hr_dvd_q).symm
  have hσb_rt : σ 1 (b ^ 2) = t * r := (Nat.div_mul_cancel hr_dvd).symm
  have ht_eq : t = c₀ * c₁ := by
    have hmul : r * t = r * (c₀ * c₁) := by
      calc
        r * t = t * r := by ring
        _ = σ 1 (b ^ 2) := hσb_rt.symm
        _ = c₀ * (c₁ * r) := by rw [hσb_split, hsig_eq]
        _ = r * (c₀ * c₁) := by ring
    exact Nat.mul_left_cancel hr_pr.pos hmul
  have hc₀_od : Odd c₀ := odd_of_dvd_odd_sp21 hσb_od ⟨sig, hσb_split⟩
  have hc₀_1 : 1 ≤ c₀ := by obtain ⟨u, hu⟩ := hc₀_od; omega
  have hc₁_1 : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | hp
    · rw [h0, zero_mul] at hsig_eq
      have := prime_pow_lt_sigma_sp21 hq_pr (by omega : 1 ≤ 2 * a)
      dsimp only [sig, R] at hsig_eq; omega
    · exact hp
  have hc₀_le_t : c₀ ≤ t := by
    rw [ht_eq]; simpa only [mul_one] using Nat.mul_le_mul_left c₀ hc₁_1
  have hc₀_lt : c₀ < 2 * b₀ ^ 2 := by
    have hR_lt : R < sig := prime_pow_lt_sigma_sp21 hq_pr (by omega)
    have hmul : R * c₀ < R * (2 * b₀ ^ 2) := by
      calc
        R * c₀ = c₀ * R := by ring
        _ < c₀ * sig := Nat.mul_lt_mul_of_pos_left hR_lt hc₀_1
        _ = σ 1 (b ^ 2) := hσb_split.symm
        _ < 2 * b ^ 2 := hσb_lt
        _ = R * (2 * b₀ ^ 2) := by rw [hb2_eq]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hPkt_sq : Pk ^ 2 * t ^ 2 < 4 * b ^ 4 := by
    have h1 : Pk * t < 2 * b ^ 2 := by
      calc
        Pk * t ≤ r * t := Nat.mul_le_mul_right t hPk_le_r
        _ = σ 1 (b ^ 2) := by rw [hσb_rt]; ring
        _ < 2 * b ^ 2 := hσb_lt
    have h := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
    have hlhs : (Pk * t) ^ 2 = Pk ^ 2 * t ^ 2 := by ring
    have hrhs : (2 * b ^ 2) ^ 2 = 4 * b ^ 4 := by ring
    rwa [hlhs, hrhs] at h
  set Δ := 2 * b ^ 2 - σ 1 (b ^ 2)
  have hΔ_pos : 1 ≤ Δ := by dsimp only [Δ]; omega
  by_cases ha2 : 2 ≤ a
  · -- Subcase `2 ≤ a`: 1-prime parity on `q`
    have hΔ_eq : 2 * b₀ ^ 2 * R = c₀ * sig + Δ := by
      dsimp only [Δ]; rw [mul_assoc, ← hb2_eq, ← hσb_split]; omega
    have hgeom : 1 + (q - 1) * sig = q * R := by
      have h := sigma_one_prime_pow_geom_eq hq_pr (2 * a); rwa [pow_succ'] at h
    have hid : 2 * b₀ ^ 2 * (q - 1) * R + c₀ = c₀ * q * R + (q - 1) * Δ := by
      calc
        2 * b₀ ^ 2 * (q - 1) * R + c₀ = (q - 1) * (2 * b₀ ^ 2 * R) + c₀ := by ring
        _ = (q - 1) * (c₀ * sig + Δ) + c₀ := by rw [hΔ_eq]
        _ = c₀ * (1 + (q - 1) * sig) + (q - 1) * Δ := by ring
        _ = c₀ * (q * R) + (q - 1) * Δ := by rw [hgeom]
        _ = c₀ * q * R + (q - 1) * Δ := by ring
    have hne : 2 * b₀ ^ 2 * (q - 1) ≠ c₀ * q := by
      intro heq
      have hod : Odd (c₀ * q) := hc₀_od.mul hq_od
      have hev : Even (2 * b₀ ^ 2 * (q - 1)) := ⟨b₀ ^ 2 * (q - 1), by ring⟩
      exact (Nat.not_even_iff_odd.mpr hod) (heq ▸ hev)
    have h2Pk_lt : 2 * Pk < 3 * R := by
      have hle : Pk ≤ sig := by
        calc Pk ≤ r := hPk_le_r
          _ ≤ c₁ * r := by simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1
          _ = sig := hsig_eq.symm
      exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 hle)
        (two_mul_sigma_lt_three_mul_sp21 hq_pr hq3 (2 * a))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Branch `R < c₀`: `Pk ^ 3 < 3 * b ^ 4`
      have hR_lt_c₀ : R < c₀ := by
        have h1 : (2 * b₀ ^ 2 * (q - 1) + 1) * R ≤ c₀ * q * R :=
          Nat.mul_le_mul_right R (by omega)
        have h2 : (2 * b₀ ^ 2 * (q - 1) + 1) * R = 2 * b₀ ^ 2 * (q - 1) * R + R := by ring
        have h3 : 0 < (q - 1) * Δ := Nat.mul_pos (by omega) hΔ_pos
        omega
      have h2Pk_3t : 2 * Pk < 3 * t := by omega
      have h4 : 4 * Pk ^ 4 < 36 * b ^ 4 := by
        have hsq : 4 * Pk ^ 2 < 9 * t ^ 2 := by
          have h := Nat.pow_lt_pow_left h2Pk_3t (by decide : 2 ≠ 0)
          have hlhs : (2 * Pk) ^ 2 = 4 * Pk ^ 2 := by ring
          have hrhs : (3 * t) ^ 2 = 9 * t ^ 2 := by ring
          rwa [hlhs, hrhs] at h
        calc
          4 * Pk ^ 4 = Pk ^ 2 * (4 * Pk ^ 2) := by ring
          _ < Pk ^ 2 * (9 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hPk_pos 2)
          _ = 9 * (Pk ^ 2 * t ^ 2) := by ring
          _ < 9 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hPkt_sq (by decide)
          _ = 36 * b ^ 4 := by ring
      have h3_le : 3 * Pk ^ 3 ≤ Pk ^ 4 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
        exact Nat.mul_le_mul_right _ (by omega : 3 ≤ Pk)
      have h3b4 : Pk ^ 3 < 3 * b ^ 4 := by omega
      exact lt_of_lt_of_le h3b4 (Nat.mul_le_mul_right _ (by omega))
    · -- Branch `R < q * Δ`: `3 * Pk ^ 3 < 8 * k ^ 2 * b ^ 4 ≤ 3 * C * b ^ 4`
      have hR_lt : R < q * Δ := by
        have h1 : (c₀ * q + 1) * R ≤ 2 * b₀ ^ 2 * (q - 1) * R :=
          Nat.mul_le_mul_right R (by omega)
        have h2 : (c₀ * q + 1) * R = c₀ * q * R + R := by ring
        have hR1 : R < (q - 1) * Δ := by omega
        exact lt_trans hR1 (Nat.mul_lt_mul_of_pos_right (by omega : q - 1 < q) hΔ_pos)
      have hPk_sub : Pk - k < 2 * k * q * b₀ ^ 2 := by
        have hmul : R * (Pk - k) < R * (2 * k * q * b₀ ^ 2) := by
          calc
            R * (Pk - k) = (Pk - k) * R := by ring
            _ < (Pk - k) * (q * Δ) := Nat.mul_lt_mul_of_pos_left hR_lt (by omega)
            _ = q * ((Pk - k) * Δ) := by ring
            _ < q * (k * σ 1 (b ^ 2)) := Nat.mul_lt_mul_of_pos_left hΔ_bound hq_pr.pos
            _ < q * (k * (2 * b ^ 2)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hσb_lt (by omega)) hq_pr.pos
            _ = R * (2 * k * q * b₀ ^ 2) := by rw [hb2_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hsq : (Pk - k) ^ 2 < 4 * k ^ 2 * q ^ 2 * b₀ ^ 4 := by
        have h := Nat.pow_lt_pow_left hPk_sub (by decide : 2 ≠ 0)
        have hrhs : (2 * k * q * b₀ ^ 2) ^ 2 = 4 * k ^ 2 * q ^ 2 * b₀ ^ 4 := by ring
        rwa [hrhs] at h
      have h9q2 : 9 * q ^ 2 ≤ R := by
        have h1 : 9 * q ^ 2 ≤ q ^ 4 := by
          have : 9 ≤ q ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hq3 2)
          calc 9 * q ^ 2 ≤ q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ this
            _ = q ^ 4 := by ring
        exact le_trans h1 (Nat.pow_le_pow_right hq_pr.pos (by omega : 4 ≤ 2 * a))
      have h3Pk : 3 * Pk * (Pk - k) ^ 2 < 2 * k ^ 2 * b ^ 4 := by
        have hmul : 6 * (3 * Pk * (Pk - k) ^ 2) < 6 * (2 * k ^ 2 * b ^ 4) := by
          calc
            6 * (3 * Pk * (Pk - k) ^ 2) = 9 * ((2 * Pk) * (Pk - k) ^ 2) := by ring
            _ < 9 * ((3 * R) * (4 * k ^ 2 * q ^ 2 * b₀ ^ 4)) :=
                Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_lt_of_lt h2Pk_lt hsq) (by decide)
            _ = 12 * k ^ 2 * (9 * q ^ 2) * R * b₀ ^ 4 := by ring
            _ ≤ 12 * k ^ 2 * R * R * b₀ ^ 4 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9q2))
            _ = 6 * (2 * k ^ 2 * (b₀ ^ 2 * R) ^ 2) := by ring
            _ = 6 * (2 * k ^ 2 * b ^ 4) := by rw [← hb2_eq]; ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      have hPk_le2 : Pk ^ 2 ≤ 4 * (Pk - k) ^ 2 := by
        have h := Nat.pow_le_pow_left (by omega : Pk ≤ 2 * (Pk - k)) 2
        have hrhs : (2 * (Pk - k)) ^ 2 = 4 * (Pk - k) ^ 2 := by ring
        rwa [hrhs] at h
      have h3Pk3 : 3 * Pk ^ 3 < 8 * k ^ 2 * b ^ 4 := by
        calc
          3 * Pk ^ 3 = 3 * Pk * Pk ^ 2 := by ring
          _ ≤ 3 * Pk * (4 * (Pk - k) ^ 2) := Nat.mul_le_mul_left _ hPk_le2
          _ = 4 * (3 * Pk * (Pk - k) ^ 2) := by ring
          _ < 4 * (2 * k ^ 2 * b ^ 4) := Nat.mul_lt_mul_of_pos_left h3Pk (by decide)
          _ = 8 * k ^ 2 * b ^ 4 := by ring
      have hmul : 3 * Pk ^ 3 < 3 * (C * b ^ 4) := by
        calc
          3 * Pk ^ 3 < 8 * k ^ 2 * b ^ 4 := h3Pk3
          _ ≤ (3 * C) * b ^ 4 := Nat.mul_le_mul_right _ hC_ge_8k2
          _ = 3 * (C * b ^ 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
  · -- Subcase `a = 1`
    have ha_eq1 : a = 1 := by omega
    have hR_eq : R = q ^ 2 := by dsimp only [R]; rw [ha_eq1, mul_one]
    have hsig_sq : sig = q ^ 2 + q + 1 := by
      dsimp only [sig]; rw [hR_eq]; exact sigma_prime_pow_two_eq_sp21 hq_pr
    by_cases hsm : q < 2 * c₀
    · -- Small: `Pk < 4 * t ^ 2` ⇒ `Pk ^ 3 < 16 * b ^ 4`
      have hPk_lt : Pk < 4 * t ^ 2 := by
        have hle1 : Pk ≤ q ^ 2 + q + 1 := by
          calc Pk ≤ r := hPk_le_r
            _ ≤ c₁ * r := by simpa only [one_mul] using Nat.mul_le_mul_right r hc₁_1
            _ = q ^ 2 + q + 1 := by rw [← hsig_eq, hsig_sq]
        have h1 : q + 1 ≤ 2 * c₀ := by omega
        have h2 : (q + 1) ^ 2 ≤ (2 * c₀) ^ 2 := Nat.pow_le_pow_left h1 2
        have h3 : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
        have h4 : (2 * c₀) ^ 2 = 4 * c₀ ^ 2 := by ring
        have h5 : c₀ ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hc₀_le_t 2
        omega
      have h16 : Pk ^ 3 < 16 * b ^ 4 := by
        calc
          Pk ^ 3 = Pk ^ 2 * Pk := by ring
          _ < Pk ^ 2 * (4 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hPk_lt (pow_pos hPk_pos 2)
          _ = 4 * (Pk ^ 2 * t ^ 2) := by ring
          _ < 4 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hPkt_sq (by decide)
          _ = 16 * b ^ 4 := by ring
      exact lt_of_lt_of_le h16 (Nat.mul_le_mul_right _ (by omega))
    · -- Large: `2 * c₀ ≤ q`
      have h2c₀_le : 2 * c₀ ≤ q := by omega
      have h2Δ_ge : q ^ 2 - q ≤ 2 * Δ := by
        have hstep : c₀ * q ^ 2 + q ^ 2 ≤ 2 * b ^ 2 := by
          have h := Nat.mul_le_mul_right (q ^ 2) (by omega : c₀ + 1 ≤ 2 * b₀ ^ 2)
          have hL : (c₀ + 1) * q ^ 2 = c₀ * q ^ 2 + q ^ 2 := by ring
          have hR : 2 * b₀ ^ 2 * q ^ 2 = 2 * b ^ 2 := by rw [hb2_eq, hR_eq]; ring
          rw [hL, hR] at h; exact h
        have hσ_exp : σ 1 (b ^ 2) = c₀ * q ^ 2 + c₀ * (q + 1) := by
          rw [hσb_split, hsig_sq]; ring
        have h2c : 2 * (c₀ * (q + 1)) ≤ q ^ 2 + q := by
          have h := Nat.mul_le_mul_right (q + 1) h2c₀_le
          have hL : 2 * c₀ * (q + 1) = 2 * (c₀ * (q + 1)) := by ring
          have hR : q * (q + 1) = q ^ 2 + q := by ring
          rw [hL, hR] at h; exact h
        have hΔ_add : Δ + σ 1 (b ^ 2) = 2 * b ^ 2 := Nat.sub_add_cancel (le_of_lt hσb_lt)
        rw [hσ_exp] at hΔ_add
        omega
      have hΔ_sig : (Pk - k) * Δ < k * c₀ * (q ^ 2 + q + 1) := by
        have h : k * σ 1 (b ^ 2) = k * c₀ * (q ^ 2 + q + 1) := by
          rw [hσb_split, hsig_sq]; ring
        rwa [h] at hΔ_bound
      have hb_pf_card : omega b = omega b₀ + 1 := by
        have hq_not_b₀ : q ∉ b₀.primeFactors := fun hm ↦
          (hq_pr.coprime_iff_not_dvd.mp hcop_b₀q.symm) (Nat.dvd_of_mem_primeFactors hm)
        have hpf : b.primeFactors = b₀.primeFactors ∪ {q} := by
          conv_lhs => rw [hb_eq]
          rw [Nat.primeFactors_mul hb₀_pos.ne' (pow_ne_zero a hq_pr.ne_zero),
            Nat.primeFactors_prime_pow (by omega : a ≠ 0) hq_pr]
        unfold omega
        rw [hpf, Finset.union_singleton, Finset.card_insert_of_notMem hq_not_b₀]
      rcases hC_spec with ⟨rfl, hP3_13, hωb3, rfl⟩ | ⟨rfl, hP4_11, hωb2, rfl⟩ | ⟨hk5, rfl⟩
      · -- `k = 3`, `13 ≤ Pk`, `3 ≤ omega b` ⇒ `2 ≤ omega b₀` ⇒ `b₀ ≥ 15` ⇒ `c₀ ≥ 226` ⇒ `q ≥ 452`
        have hωb₀ : 2 ≤ b₀.primeFactors.card := by change 2 ≤ omega b₀; omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < b₀.primeFactors.card)
        have hu_pr : u.Prime := Nat.prime_of_mem_primeFactors hu
        have hv_pr : v.Prime := Nat.prime_of_mem_primeFactors hv
        have hu_od : Odd u := odd_of_dvd_odd_sp21 hb₀_od (Nat.dvd_of_mem_primeFactors hu)
        have hv_od : Odd v := odd_of_dvd_odd_sp21 hb₀_od (Nat.dvd_of_mem_primeFactors hv)
        have hu3 : 3 ≤ u := by have := hu_pr.two_le; have := Nat.odd_iff.mp hu_od; omega
        have hv3 : 3 ≤ v := by have := hv_pr.two_le; have := Nat.odd_iff.mp hv_od; omega
        have huv15 : 15 ≤ u * v := by
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · have hv5 : 5 ≤ v := by have := odd_prime_ge_of_gt_sp21 hu_od hv_od hlt; omega
            exact Nat.mul_le_mul hu3 hv5
          · have hu5 : 5 ≤ u := by have := odd_prime_ge_of_gt_sp21 hv_od hu_od hgt; omega
            exact Nat.mul_le_mul hu5 hv3
        have hb₀_15 : 15 ≤ b₀ :=
          le_trans huv15 (Nat.le_of_dvd hb₀_pos
            (((Nat.coprime_primes hu_pr hv_pr).mpr huv).mul_dvd_of_dvd_of_dvd
              (Nat.dvd_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hv)))
        have hc₀_226 : 226 ≤ c₀ := by
          have h1 := one_add_sq_le_sigma_sq_sp21 (by omega : 2 ≤ b₀)
          have h2 : 225 ≤ b₀ ^ 2 :=
            le_trans (by decide : 225 ≤ 15 ^ 2) (Nat.pow_le_pow_left hb₀_15 2)
          dsimp only [c₀]; omega
        have hq452 : 452 ≤ q := by omega
        have h20Δ : 9 * q ^ 2 ≤ 20 * Δ := by
          have h1 : 10 * (q ^ 2 - q) ≤ 20 * Δ := by omega
          have hq10 : 10 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
          have h2 : 9 * q ^ 2 ≤ 10 * (q ^ 2 - q) := by rw [Nat.mul_sub]; omega
          omega
        have h100q : 100 * (q ^ 2 + q + 1) < 101 * q ^ 2 := by
          have hq2 : 100 * q + 100 < q ^ 2 := by
            have : 452 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq452
            omega
          omega
        have h15Pk : 15 * (Pk - 3) < 101 * c₀ := by
          have hmul : (60 * q ^ 2) * (15 * (Pk - 3)) < (60 * q ^ 2) * (101 * c₀) := by
            calc
              (60 * q ^ 2) * (15 * (Pk - 3)) = 100 * (Pk - 3) * (9 * q ^ 2) := by ring
              _ ≤ 100 * (Pk - 3) * (20 * Δ) := Nat.mul_le_mul_left _ h20Δ
              _ = 2000 * ((Pk - 3) * Δ) := by ring
              _ < 2000 * (3 * c₀ * (q ^ 2 + q + 1)) := Nat.mul_lt_mul_of_pos_left hΔ_sig (by decide)
              _ = 60 * c₀ * (100 * (q ^ 2 + q + 1)) := by ring
              _ < 60 * c₀ * (101 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h100q (by positivity)
              _ = (60 * q ^ 2) * (101 * c₀) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h150Pk : 150 * Pk < 1313 * t := by
          have h1 : 10 * Pk ≤ 13 * (Pk - 3) := by omega
          omega
        have h150_sq : 150 ^ 2 * Pk ^ 4 < 4 * 1313 ^ 2 * b ^ 4 := by
          have hsq : 150 ^ 2 * Pk ^ 2 < 1313 ^ 2 * t ^ 2 := by
            have h := Nat.pow_lt_pow_left h150Pk (by decide : 2 ≠ 0)
            have hlhs : (150 * Pk) ^ 2 = 150 ^ 2 * Pk ^ 2 := by ring
            have hrhs : (1313 * t) ^ 2 = 1313 ^ 2 * t ^ 2 := by ring
            rwa [hlhs, hrhs] at h
          calc
            150 ^ 2 * Pk ^ 4 = Pk ^ 2 * (150 ^ 2 * Pk ^ 2) := by ring
            _ < Pk ^ 2 * (1313 ^ 2 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hPk_pos 2)
            _ = 1313 ^ 2 * (Pk ^ 2 * t ^ 2) := by ring
            _ < 1313 ^ 2 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hPkt_sq (by decide)
            _ = 4 * 1313 ^ 2 * b ^ 4 := by ring
        have hmul : (13 * 150 ^ 2) * Pk ^ 3 < (13 * 150 ^ 2) * (28 * b ^ 4) := by
          have h13_le : 13 * Pk ^ 3 ≤ Pk ^ 4 := by
            rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
            exact Nat.mul_le_mul_right _ hP3_13
          have hconst : 4 * 1313 ^ 2 ≤ 28 * (13 * 150 ^ 2) := by norm_num
          calc
            (13 * 150 ^ 2) * Pk ^ 3 = 150 ^ 2 * (13 * Pk ^ 3) := by ring
            _ ≤ 150 ^ 2 * Pk ^ 4 := Nat.mul_le_mul_left _ h13_le
            _ < 4 * 1313 ^ 2 * b ^ 4 := h150_sq
            _ ≤ (28 * (13 * 150 ^ 2)) * b ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = (13 * 150 ^ 2) * (28 * b ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · -- `k = 4`, `11 ≤ Pk`, `2 ≤ omega b` ⇒ `1 ≤ omega b₀` ⇒ `b₀ ≥ 3` ⇒ `c₀ ≥ 10` ⇒ `q ≥ 20`
        have hωb₀ : 1 ≤ b₀.primeFactors.card := by change 1 ≤ omega b₀; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hωb₀
        have hu_pr : u.Prime := Nat.prime_of_mem_primeFactors hu
        have hu_od : Odd u := odd_of_dvd_odd_sp21 hb₀_od (Nat.dvd_of_mem_primeFactors hu)
        have hb₀_3 : 3 ≤ b₀ :=
          le_trans (by have := hu_pr.two_le; have := Nat.odd_iff.mp hu_od; omega)
            (Nat.le_of_dvd hb₀_pos (Nat.dvd_of_mem_primeFactors hu))
        have hc₀_10 : 10 ≤ c₀ := by
          have h1 := one_add_sq_le_sigma_sq_sp21 (by omega : 2 ≤ b₀)
          have h2 : 9 ≤ b₀ ^ 2 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_left hb₀_3 2)
          dsimp only [c₀]; omega
        have hq20 : 20 ≤ q := by omega
        have h5Δ : 2 * q ^ 2 ≤ 5 * Δ := by
          have h1 : 5 * (q ^ 2 - q) ≤ 10 * Δ := by omega
          have hq5 : 5 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q (by omega)
          have h2 : 4 * q ^ 2 ≤ 5 * (q ^ 2 - q) := by rw [Nat.mul_sub]; omega
          omega
        have h10q : 10 * (q ^ 2 + q + 1) < 11 * q ^ 2 := by
          have hq2 : 10 * q + 10 < q ^ 2 := by
            have : 20 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq20
            omega
          omega
        have hPk4 : Pk - 4 < 11 * c₀ := by
          have hmul : (4 * q ^ 2) * (Pk - 4) < (4 * q ^ 2) * (11 * c₀) := by
            calc
              (4 * q ^ 2) * (Pk - 4) = 2 * (Pk - 4) * (2 * q ^ 2) := by ring
              _ ≤ 2 * (Pk - 4) * (5 * Δ) := Nat.mul_le_mul_left _ h5Δ
              _ = 10 * ((Pk - 4) * Δ) := by ring
              _ < 10 * (4 * c₀ * (q ^ 2 + q + 1)) := Nat.mul_lt_mul_of_pos_left hΔ_sig (by decide)
              _ = 4 * c₀ * (10 * (q ^ 2 + q + 1)) := by ring
              _ < 4 * c₀ * (11 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h10q (by positivity)
              _ = (4 * q ^ 2) * (11 * c₀) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have h7Pk : 7 * Pk < 121 * t := by
          have h1 : 7 * Pk ≤ 11 * (Pk - 4) := by omega
          omega
        have h49 : 49 * Pk ^ 4 < 4 * 121 ^ 2 * b ^ 4 := by
          have hsq : 49 * Pk ^ 2 < 121 ^ 2 * t ^ 2 := by
            have h := Nat.pow_lt_pow_left h7Pk (by decide : 2 ≠ 0)
            have hlhs : (7 * Pk) ^ 2 = 49 * Pk ^ 2 := by ring
            have hrhs : (121 * t) ^ 2 = 121 ^ 2 * t ^ 2 := by ring
            rwa [hlhs, hrhs] at h
          calc
            49 * Pk ^ 4 = Pk ^ 2 * (49 * Pk ^ 2) := by ring
            _ < Pk ^ 2 * (121 ^ 2 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hPk_pos 2)
            _ = 121 ^ 2 * (Pk ^ 2 * t ^ 2) := by ring
            _ < 121 ^ 2 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hPkt_sq (by decide)
            _ = 4 * 121 ^ 2 * b ^ 4 := by ring
        have hmul : (11 * 49) * Pk ^ 3 < (11 * 49) * (8 * 4 ^ 3 * b ^ 4) := by
          have h11_le : 11 * Pk ^ 3 ≤ Pk ^ 4 := by
            rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
            exact Nat.mul_le_mul_right _ hP4_11
          have hconst : 4 * 121 ^ 2 ≤ 8 * 4 ^ 3 * (11 * 49) := by norm_num
          calc
            (11 * 49) * Pk ^ 3 = 49 * (11 * Pk ^ 3) := by ring
            _ ≤ 49 * Pk ^ 4 := Nat.mul_le_mul_left _ h11_le
            _ < 4 * 121 ^ 2 * b ^ 4 := h49
            _ ≤ (8 * 4 ^ 3 * (11 * 49)) * b ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = (11 * 49) * (8 * 4 ^ 3 * b ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      · -- `5 ≤ k`: `3 * Δ ≥ q ^ 2`, `Pk < 9 * k * t` ⇒ `Pk ^ 4 < 324 * k ^ 2 * b ^ 4`
        have h3Δ : q ^ 2 ≤ 3 * Δ := by
          have h1 : 3 * (q ^ 2 - q) ≤ 6 * Δ := by omega
          have hq3' : 3 * q ≤ q ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right q hq3
          have h2 : 2 * q ^ 2 ≤ 3 * (q ^ 2 - q) := by rw [Nat.mul_sub]; omega
          omega
        have h2q : 2 * (q ^ 2 + q + 1) < 3 * q ^ 2 := two_mul_quad_lt_three_sq_sp21 hq3
        have h2Pk : 2 * (Pk - k) < 9 * k * c₀ := by
          have hmul : Δ * (2 * (Pk - k)) < Δ * (9 * k * c₀) := by
            calc
              Δ * (2 * (Pk - k)) = 2 * ((Pk - k) * Δ) := by ring
              _ < 2 * (k * c₀ * (q ^ 2 + q + 1)) := Nat.mul_lt_mul_of_pos_left hΔ_sig (by decide)
              _ = k * c₀ * (2 * (q ^ 2 + q + 1)) := by ring
              _ < k * c₀ * (3 * q ^ 2) := Nat.mul_lt_mul_of_pos_left h2q (by positivity)
              _ = 3 * k * c₀ * q ^ 2 := by ring
              _ ≤ 3 * k * c₀ * (3 * Δ) := Nat.mul_le_mul_left _ h3Δ
              _ = Δ * (9 * k * c₀) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hPk9 : Pk < 9 * k * t := by
          have hle : 9 * k * c₀ ≤ 9 * k * t := Nat.mul_le_mul_left (9 * k) hc₀_le_t
          omega
        have h4 : Pk ^ 4 < 324 * k ^ 2 * b ^ 4 := by
          have hsq : Pk ^ 2 < 81 * k ^ 2 * t ^ 2 := by
            have h := Nat.pow_lt_pow_left hPk9 (by decide : 2 ≠ 0)
            have hrhs : (9 * k * t) ^ 2 = 81 * k ^ 2 * t ^ 2 := by ring
            rwa [hrhs] at h
          calc
            Pk ^ 4 = Pk ^ 2 * Pk ^ 2 := by ring
            _ < Pk ^ 2 * (81 * k ^ 2 * t ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (pow_pos hPk_pos 2)
            _ = 81 * k ^ 2 * (Pk ^ 2 * t ^ 2) := by ring
            _ < 81 * k ^ 2 * (4 * b ^ 4) := Nat.mul_lt_mul_of_pos_left hPkt_sq (by positivity)
            _ = 324 * k ^ 2 * b ^ 4 := by ring
        have hconst : 324 * k ^ 2 ≤ (2 * k) * (8 * k ^ 3) := by
          have hk2 : 25 ≤ k ^ 2 := le_trans (by decide : 25 ≤ 5 ^ 2) (Nat.pow_le_pow_left hk5 2)
          calc
            324 * k ^ 2 ≤ (16 * 25) * k ^ 2 := Nat.mul_le_mul_right _ (by decide)
            _ ≤ (16 * k ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hk2)
            _ = (2 * k) * (8 * k ^ 3) := by ring
        have hmul : (2 * k) * Pk ^ 3 < (2 * k) * (8 * k ^ 3 * b ^ 4) := by
          have hle : (2 * k) * Pk ^ 3 ≤ Pk ^ 4 := by
            rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one]
            exact Nat.mul_le_mul_right _ h2k_le_Pk
          calc
            (2 * k) * Pk ^ 3 ≤ Pk ^ 4 := hle
            _ < 324 * k ^ 2 * b ^ 4 := h4
            _ ≤ ((2 * k) * (8 * k ^ 3)) * b ^ 4 := Nat.mul_le_mul_right _ hconst
            _ = (2 * k) * (8 * k ^ 3 * b ^ 4) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul

/-- Unified pure-`ℕ` driver for `P_k ^ (4 * k + 1) < C * n ^ 2` (`k ≥ 3`, `k ≤ omega n`). -/
private theorem kth_prime_pow_bound_core_sp21 (n k C : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hk3 : 3 ≤ k) (hkω : k ≤ omega n)
    (hC_spec : (k = 3 ∧ C = 28) ∨ (k = 4 ∧ C = 8 * k ^ 3) ∨ (5 ≤ k ∧ C = 8 * k ^ 3)) :
    (nthLargestPrimeFactor n k) ^ (4 * k + 1) < C * n ^ 2 := by
  have hC_ge28 : 28 ≤ C := by
    rcases hC_spec with ⟨_, rfl⟩ | ⟨hk4, rfl⟩ | ⟨hk5, rfl⟩
    · decide
    · rw [hk4]; decide
    · have : 5 ^ 3 ≤ k ^ 3 := Nat.pow_le_pow_left hk5 3; omega
  obtain ⟨hω6, _, hP4_11, hP3_13, _, _⟩ := top_primes_lower_bounds_sp21 n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  set Pk := nthLargestPrimeFactor n k
  obtain ⟨hPk_mem, hPk_pr, hPk_od, hPk_3, _⟩ := hspec.2.1 k (by omega) hkω
  -- Build the top-`k` prime set `T = {P₁, ..., P_k}`
  set T : Finset ℕ := (Finset.Icc 1 k).image (fun i ↦ nthLargestPrimeFactor n i)
  have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n i) (Finset.Icc 1 k : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (hspec.2.2 i j hi'.1 hij (le_trans hj'.2 hkω)).ne'
    · rfl
    · exact absurd heq (hspec.2.2 j i hj'.1 hji (le_trans hi'.2 hkω)).ne
  have hT_card : T.card = k := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  have hT_sub : T ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' := Finset.mem_Icc.mp hi
    exact (hspec.2.1 i hi'.1 (le_trans hi'.2 hkω)).1
  have hT_spec : ∀ r ∈ T, r.Prime ∧ Odd r ∧ Pk ≤ r := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' := Finset.mem_Icc.mp hi
    obtain ⟨_, hr_pr, hr_od, _, _⟩ := hspec.2.1 i hi'.1 (le_trans hi'.2 hkω)
    have hle : Pk ≤ nthLargestPrimeFactor n i := by
      by_cases hik : i = k
      · rw [hik]
      · exact le_of_lt (hspec.2.2 i k hi'.1 (by omega) hkω)
    exact ⟨hr_pr, hr_od, hle⟩
  have hT_dvd : (∏ r ∈ T, r ^ n.factorization r) ∣ n := by
    have hself := Nat.prod_factorization_pow_eq_self hperf.2.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hself
    exact ⟨∏ r ∈ n.primeFactors \ T, r ^ n.factorization r, by
      rw [mul_comm, Finset.prod_sdiff hT_sub, hself]⟩
  -- Case 0: `2 * k + 1 ≤ ∑ r ∈ T, n.factorization r` ⇒ `Pk ^ (2 * k + 1) ≤ n` ⇒ done!
  by_cases hsum_hi : 2 * k + 1 ≤ ∑ r ∈ T, n.factorization r
  · have hle_n : Pk ^ (2 * k + 1) ≤ n := by
      calc
        Pk ^ (2 * k + 1) ≤ Pk ^ (∑ r ∈ T, n.factorization r) :=
            Nat.pow_le_pow_right hPk_pr.pos hsum_hi
        _ = ∏ r ∈ T, Pk ^ n.factorization r := (Finset.prod_pow_eq_pow_sum T _ Pk).symm
        _ ≤ ∏ r ∈ T, r ^ n.factorization r :=
            Finset.prod_le_prod fun r hr ↦
              Nat.pow_le_pow_left (hT_spec r hr).2.2 _
        _ ≤ n := Nat.le_of_dvd hperf.2 hT_dvd
    have hsq : Pk ^ (4 * k + 2) ≤ n ^ 2 := by
      have h := Nat.pow_le_pow_left hle_n 2
      have hlhs : (Pk ^ (2 * k + 1)) ^ 2 = Pk ^ (4 * k + 2) := by rw [← pow_mul]; ring_nf
      rwa [hlhs] at h
    have hlt : Pk ^ (4 * k + 1) < Pk ^ (4 * k + 2) :=
      Nat.pow_lt_pow_right hPk_pr.one_lt (by omega)
    have hn2 : n ^ 2 ≤ C * n ^ 2 := by
      simpa only [one_mul] using Nat.mul_le_mul_right (n ^ 2) (by omega : 1 ≤ C)
    omega
  -- Now `∑ r ∈ T, n.factorization r ≤ 2 * k`
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hm_pos : 0 < P.m := m_pos_sp21 P
  have hval_spec : ∀ r ∈ n.primeFactors,
      (r = P.p ∧ n.factorization r = P.α) ∨
      (r ≠ P.p ∧ r ∈ P.m.primeFactors ∧ n.factorization r = 2 * P.m.factorization r ∧
        1 ≤ P.m.factorization r) := by
    intro r hr
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    by_cases hrp : r = P.p
    · left
      refine ⟨hrp, ?_⟩
      have hm_r : P.m.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hd
        exact (P.hp_prime.coprime_iff_not_dvd.mp P.hcop) (hrp ▸ hd)
      conv_lhs => rw [P.hn_eq]
      rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
        add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
        hrp, P.hp_prime.factorization_self, smul_eq_mul, mul_one, ← hrp, hm_r, smul_zero, add_zero]
    · right
      have hr_m : r ∈ P.m.primeFactors := by
        have hpf := (omega_and_radical_eq_of_params n P).1
        rw [hpf, Finset.mem_insert] at hr
        exact hr.resolve_left hrp
      have hp_r : P.p.factorization r = 0 := by
        rw [Nat.factorization_eq_zero_iff]
        right; left
        intro hd
        exact hrp ((Nat.prime_dvd_prime_iff_eq hr_pr P.hp_prime).mp hd)
      have hn_r : n.factorization r = 2 * P.m.factorization r := by
        conv_lhs => rw [P.hn_eq]
        rw [Nat.factorization_mul (pow_ne_zero P.α P.hp_prime.ne_zero) (pow_ne_zero 2 hm_pos.ne'),
          add_apply, Nat.factorization_pow, Nat.factorization_pow, smul_apply, smul_apply,
          hp_r, smul_zero, zero_add, smul_eq_mul]
      have he1 : 1 ≤ P.m.factorization r :=
        (hr_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hr_m)
      exact ⟨hrp, hr_m, hn_r, he1⟩
  have hσ_n : σ 1 n = 2 * n := by
    rw [sigma_one_apply]; exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  by_cases hp_in : P.p ∈ T
  · -- **Case 2**: `P.p ∈ T` ⇒ `P.α = 1` and `∀ s ∈ T.erase P.p, P.m.factorization s = 1`
    set U := T.erase P.p
    have hU_card : U.card = k - 1 := by
      dsimp only [U]; rw [Finset.card_erase_of_mem hp_in, hT_card]
    have hsum_split : ∑ r ∈ T, n.factorization r =
        P.α + ∑ s ∈ U, n.factorization s := by
      have hp_val : n.factorization P.p = P.α := by
        rcases hval_spec P.p (hT_sub hp_in) with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd rfl h
      rw [← Finset.add_sum_erase T _ hp_in, hp_val]
    have hU_ge2 : ∀ s ∈ U, 2 ≤ n.factorization s := by
      intro s hs
      have hne : s ≠ P.p := (Finset.mem_erase.mp hs).1
      rcases hval_spec s (hT_sub (Finset.mem_of_mem_erase hs)) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
      · exact absurd h hne
      · omega
    have hsum_U_ge : 2 * (k - 1) ≤ ∑ s ∈ U, n.factorization s := by
      calc
        2 * (k - 1) = ∑ _s ∈ U, (2 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, hU_card, mul_comm]
        _ ≤ ∑ s ∈ U, n.factorization s := Finset.sum_le_sum hU_ge2
    have hα1 : P.α = 1 := by have := P.hα4; omega
    have hU_eq2 : ∀ s ∈ U, s ∈ P.m.primeFactors ∧ P.m.factorization s = 1 := by
      intro s hs
      have hne : s ≠ P.p := (Finset.mem_erase.mp hs).1
      rcases hval_spec s (hT_sub (Finset.mem_of_mem_erase hs)) with ⟨h, _⟩ | ⟨_, hs_m, h2, he1⟩
      · exact absurd h hne
      · refine ⟨hs_m, ?_⟩
        by_contra hne1
        have hge4 : 4 ≤ n.factorization s := by omega
        have hsum_er : 2 * (k - 2) ≤ ∑ r ∈ U.erase s, n.factorization r := by
          have hcard : (U.erase s).card = k - 2 := by rw [Finset.card_erase_of_mem hs, hU_card]; omega
          calc
            2 * (k - 2) = ∑ _r ∈ U.erase s, (2 : ℕ) := by
                rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
            _ ≤ ∑ r ∈ U.erase s, n.factorization r :=
                Finset.sum_le_sum fun r hr ↦ hU_ge2 r (Finset.mem_of_mem_erase hr)
        have hU_sum : ∑ r ∈ U, n.factorization r =
            n.factorization s + ∑ r ∈ U.erase s, n.factorization r :=
          (Finset.add_sum_erase U _ hs).symm
        omega
    -- Factor `P.m = (∏ s ∈ U, s) * b` with `b = ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s`
    have hU_sub_m : U ⊆ P.m.primeFactors := fun s hs ↦ (hU_eq2 s hs).1
    set A := P.p * ∏ s ∈ U, s ^ 2
    set b := ∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s
    have hb_pos : 0 < b :=
      Finset.prod_pos fun s hs ↦
        pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hs).1).pos _
    have hm_eq : P.m = (∏ s ∈ U, s) * b := by
      have hself := Nat.prod_factorization_pow_eq_self hm_pos.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hself
      have hU_prod : ∏ s ∈ U, s ^ P.m.factorization s = ∏ s ∈ U, s := by
        refine Finset.prod_congr rfl fun s hs ↦ ?_
        rw [(hU_eq2 s hs).2, pow_one]
      calc
        P.m = ∏ s ∈ P.m.primeFactors, s ^ P.m.factorization s := hself.symm
        _ = (∏ s ∈ P.m.primeFactors \ U, s ^ P.m.factorization s) *
            ∏ s ∈ U, s ^ P.m.factorization s := (Finset.prod_sdiff hU_sub_m).symm
        _ = (∏ s ∈ U, s) * b := by rw [hU_prod, mul_comm]
    have hn_eq : n = A * b ^ 2 := by
      conv_lhs => rw [P.hn_eq]
      change P.p ^ P.α * P.m ^ 2 = A * b ^ 2
      dsimp only [A]
      rw [hα1, pow_one, hm_eq, mul_pow, Finset.prod_pow]; ring
    have hb_od : Odd b := by
      have hb_dvd_n : b ∣ n := by
        rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide)) A
      exact odd_of_dvd_odd_sp21 hodd hb_dvd_n
    have hcop_Ab : Nat.Coprime A (b ^ 2) := by
      have hcop_pb : Nat.Coprime P.p b :=
        P.hcop.coprime_dvd_right ⟨∏ s ∈ U, s, by change P.m = b * ∏ s ∈ U, s; rw [hm_eq, mul_comm]⟩
      have hcop_Ub : Nat.Coprime (∏ s ∈ U, s ^ 2) b := by
        refine Nat.Coprime.prod_left fun s hs ↦ Nat.Coprime.prod_right fun t ht ↦ ?_
        have hs_pr : s.Prime := (hT_spec s (Finset.mem_of_mem_erase hs)).1
        have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1
        have hne : s ≠ t := fun heq ↦ (Finset.mem_sdiff.mp ht).2 (heq ▸ hs)
        exact ((Nat.coprime_primes hs_pr ht_pr).mpr hne).pow 2 _
      exact (hcop_pb.mul_left hcop_Ub).pow_right 2
    have hσ_eq : σ 1 A * σ 1 (b ^ 2) = 2 * A * b ^ 2 := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_Ab, ← hn_eq, hσ_n, hn_eq]; ring
    have hA_pos : 0 < A :=
      Nat.mul_pos P.hp_prime.pos
        (Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s (Finset.mem_of_mem_erase hs)).1.pos 2)
    have hA_ge : Pk ^ (2 * k - 1) ≤ A := by
      have hU_ge : Pk ^ (2 * (k - 1)) ≤ ∏ s ∈ U, s ^ 2 := by
        calc
          Pk ^ (2 * (k - 1)) = (Pk ^ 2) ^ U.card := by rw [hU_card, ← pow_mul]
          _ = ∏ _s ∈ U, Pk ^ 2 := (Finset.prod_const _).symm
          _ ≤ ∏ s ∈ U, s ^ 2 :=
              Finset.prod_le_prod fun s hs ↦
                Nat.pow_le_pow_left (hT_spec s (Finset.mem_of_mem_erase hs)).2.2 2
      have hPk_le_p : Pk ≤ P.p := (hT_spec P.p hp_in).2.2
      calc
        Pk ^ (2 * k - 1) = Pk * Pk ^ (2 * (k - 1)) := by
            rw [show 2 * k - 1 = 1 + 2 * (k - 1) by omega, pow_add, pow_one]
        _ ≤ P.p * ∏ s ∈ U, s ^ 2 := Nat.mul_le_mul hPk_le_p hU_ge
        _ = A := rfl
    -- Handle `Pk < 2 * k` directly!
    by_cases hPk_small : Pk < 2 * k
    · rcases hC_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk5, rfl⟩
      · exfalso; dsimp only [Pk] at hPk_small; omega
      · exfalso; dsimp only [Pk] at hPk_small; omega
      · have hPk3 : Pk ^ 3 < 8 * k ^ 3 := by
          have h := Nat.pow_lt_pow_left hPk_small (by decide : 3 ≠ 0)
          have hrhs : (2 * k) ^ 3 = 8 * k ^ 3 := by ring
          rwa [hrhs] at h
        have hA2_le : (Pk ^ (2 * k - 1)) ^ 2 ≤ n ^ 2 := by
          have hAn : A ≤ n := by rw [hn_eq]; exact Nat.le_mul_of_pos_right A (pow_pos hb_pos 2)
          exact Nat.pow_le_pow_left (le_trans hA_ge hAn) 2
        calc
          Pk ^ (4 * k + 1) = Pk ^ 3 * (Pk ^ (2 * k - 1)) ^ 2 := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
          _ < (8 * k ^ 3) * n ^ 2 :=
              Nat.mul_lt_mul_of_lt_of_le hPk3 hA2_le (pow_pos hperf.2 2)
    · -- Now `2 * k ≤ Pk`
      have h2k_le_Pk : 2 * k ≤ Pk := by omega
      have hbern : (Pk - k) * σ 1 A < Pk * A := by
        have h := sigma_A_lt_bernoulli_sp21 hp_in (fun s hs ↦ ⟨(hT_spec s hs).1, (hT_spec s hs).2.2⟩)
          (by omega) (by omega)
        rwa [hT_card] at h
      have hA_lt_σA : A < σ 1 A := by
        have h1 : P.p < σ 1 P.p := by rw [sigma_prime_pow_one_eq_sp21 P.hp_prime]; omega
        have hU_le : ∏ s ∈ U, s ^ 2 ≤ ∏ s ∈ U, (s ^ 2 + s + 1) :=
          Finset.prod_le_prod fun s _ ↦ by omega
        have hcop_pU : Nat.Coprime P.p (∏ s ∈ U, s ^ 2) := by
          refine Nat.Coprime.prod_right fun s hs ↦ ?_
          exact ((Nat.coprime_primes P.hp_prime (hT_spec s (Finset.mem_of_mem_erase hs)).1).mpr
            (Finset.mem_erase.mp hs).1.symm).pow_right 2
        have hσA : σ 1 A = σ 1 P.p * ∏ s ∈ U, (s ^ 2 + s + 1) := by
          dsimp only [A]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pU,
            sigma_one_prod_prime_sq_sp21 U (fun s hs ↦ (hT_spec s (Finset.mem_of_mem_erase hs)).1)]
        rw [hσA]
        exact Nat.mul_lt_mul_of_lt_of_le h1 hU_le
          (Finset.prod_pos fun s _ ↦ by positivity)
      have hσb_lt : σ 1 (b ^ 2) < 2 * b ^ 2 := by
        have hσb_pos : 0 < σ 1 (b ^ 2) := by
          have := odd_sigma_one_sq_of_odd_sp21 hb_od; obtain ⟨u, hu⟩ := this; omega
        have hmul : A * σ 1 (b ^ 2) < A * (2 * b ^ 2) := by
          calc
            A * σ 1 (b ^ 2) < σ 1 A * σ 1 (b ^ 2) := Nat.mul_lt_mul_of_pos_right hA_lt_σA hσb_pos
            _ = 2 * A * b ^ 2 := hσ_eq
            _ = A * (2 * b ^ 2) := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      -- Must exist `r ∈ T` dividing `σ 1 (b ^ 2)` (else `2 * A ≤ σ 1 A`, contradicting `hbern`)
      have hex_r : ∃ r ∈ T, r ∣ σ 1 (b ^ 2) := by
        by_contra hno
        push Not at hno
        have hcop_A_σb : Nat.Coprime A (σ 1 (b ^ 2)) := by
          have hcop_p : Nat.Coprime P.p (σ 1 (b ^ 2)) :=
            P.hp_prime.coprime_iff_not_dvd.mpr (hno P.p hp_in)
          have hcop_U : Nat.Coprime (∏ s ∈ U, s ^ 2) (σ 1 (b ^ 2)) := by
            refine Nat.Coprime.prod_left fun s hs ↦ ?_
            have hs_in := Finset.mem_of_mem_erase hs
            exact ((hT_spec s hs_in).1.coprime_iff_not_dvd.mpr (hno s hs_in)).pow_left 2
          exact hcop_p.mul_left hcop_U
        have h2_dvd_σA : 2 ∣ σ 1 A := by
          have hcop_pU : Nat.Coprime P.p (∏ s ∈ U, s ^ 2) := by
            refine Nat.Coprime.prod_right fun s hs ↦ ?_
            exact ((Nat.coprime_primes P.hp_prime (hT_spec s (Finset.mem_of_mem_erase hs)).1).mpr
              (Finset.mem_erase.mp hs).1.symm).pow_right 2
          dsimp only [A]
          rw [isMultiplicative_sigma.map_mul_of_coprime hcop_pU, sigma_prime_pow_one_eq_sp21 P.hp_prime]
          have h2p : 2 ∣ P.p + 1 := by have := P.hp4; omega
          exact dvd_mul_of_dvd_left h2p _
        obtain ⟨σh, hσh⟩ := h2_dvd_σA
        have hA_dvd_σh : A ∣ σh := by
          have hbal' : σh * σ 1 (b ^ 2) = A * b ^ 2 := by
            have h1 : 2 * (σh * σ 1 (b ^ 2)) = 2 * (A * b ^ 2) := by
              calc 2 * (σh * σ 1 (b ^ 2)) = (2 * σh) * σ 1 (b ^ 2) := by ring
                _ = σ 1 A * σ 1 (b ^ 2) := by rw [← hσh]
                _ = 2 * A * b ^ 2 := hσ_eq
                _ = 2 * (A * b ^ 2) := by ring
            exact Nat.mul_left_cancel (by decide : 0 < 2) h1
          exact hcop_A_σb.dvd_of_dvd_mul_right ⟨b ^ 2, hbal'⟩
        have h2A_le : 2 * A ≤ σ 1 A := by
          have hσh_pos : 0 < σh := by
            rcases Nat.eq_zero_or_pos σh with rfl | hp
            · rw [mul_zero] at hσh; omega
            · exact hp
          have hle := Nat.le_of_dvd hσh_pos hA_dvd_σh
          omega
        have hbad : (Pk - k) * (2 * A) < Pk * A :=
          lt_of_le_of_lt (Nat.mul_le_mul_left _ h2A_le) hbern
        have hmul : A * (2 * (Pk - k)) < A * Pk := by linarith
        have := Nat.lt_of_mul_lt_mul_left hmul
        omega
      obtain ⟨r, hr_T, hr_dvd⟩ := hex_r
      have hωb_eq : omega b = omega n - k := by
        have hωn : omega n = omega P.m + 1 := (omega_and_radical_eq_of_params n P).2.2.1
        have hb_pf : b.primeFactors = P.m.primeFactors \ U := by
          dsimp only [b]
          ext s
          rw [Finset.mem_sdiff, Nat.mem_primeFactors]
          constructor
          · rintro ⟨hs_pr, hs_dvd, _⟩
            obtain ⟨t, ht, hst⟩ := prime_dvd_finset_prod_sp21 (P.m.primeFactors \ U) _ hs_pr hs_dvd
            have ht_pr : t.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp ht).1
            have heq : s = t := (Nat.prime_dvd_prime_iff_eq hs_pr ht_pr).mp (hs_pr.dvd_of_dvd_pow hst)
            rw [heq]; exact Finset.mem_sdiff.mp ht
          · rintro ⟨hs_m, hs_notU⟩
            have hs_pr : s.Prime := Nat.prime_of_mem_primeFactors hs_m
            have hfa : 1 ≤ P.m.factorization s :=
              (hs_pr.dvd_iff_one_le_factorization hm_pos.ne').mp (Nat.dvd_of_mem_primeFactors hs_m)
            refine ⟨hs_pr, dvd_trans (dvd_pow_self s (by omega))
              (Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hs_m, hs_notU⟩)), hb_pos.ne'⟩
        unfold omega at hωn ⊢
        rw [hb_pf, Finset.card_sdiff, Finset.inter_eq_left.mpr hU_sub_m]
        omega
      have hC_spec' : (k = 3 ∧ 13 ≤ Pk ∧ 3 ≤ omega b ∧ C = 28) ∨
          (k = 4 ∧ 11 ≤ Pk ∧ 2 ≤ omega b ∧ C = 8 * k ^ 3) ∨
          (5 ≤ k ∧ C = 8 * k ^ 3) := by
        rcases hC_spec with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hk5, rfl⟩
        · exact Or.inl ⟨rfl, hP3_13, by omega, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, hP4_11, by omega, rfl⟩)
        · exact Or.inr (Or.inr ⟨hk5, rfl⟩)
      have hPk3 : Pk ^ 3 < C * b ^ 4 :=
        kth_prime_case2_single_div_sp21 hk3 h2k_le_Pk hA_pos hb_pos hb_od hσ_eq hσb_lt hbern
          (hT_spec r hr_T).1 (hT_spec r hr_T).2.2 hr_dvd hC_spec'
      calc
        Pk ^ (4 * k + 1) = Pk ^ 3 * (Pk ^ (2 * k - 1)) ^ 2 := by
            rw [← pow_mul, ← pow_add]; congr 1; omega
        _ < (C * b ^ 4) * A ^ 2 :=
            Nat.mul_lt_mul_of_lt_of_le hPk3 (Nat.pow_le_pow_left hA_ge 2) (pow_pos hA_pos 2)
        _ = C * (A * b ^ 2) ^ 2 := by ring
        _ = C * n ^ 2 := by rw [← hn_eq]
  · -- **Case 1**: `P.p ∉ T` ⇒ `∀ s ∈ T, n.factorization s = 2` ⇒ `∃ q ∈ T, q ∣ σ 1 B` ⇒ `Pk^(4k+1) < 2 * n^2`
    have hT_ge2 : ∀ s ∈ T, 2 ≤ n.factorization s := by
      intro s hs
      have hne : s ≠ P.p := fun heq ↦ hp_in (heq ▸ hs)
      rcases hval_spec s (hT_sub hs) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
      · exact absurd h hne
      · omega
    have hT_eq2 : ∀ s ∈ T, n.factorization s = 2 := by
      intro s hs
      by_contra hne2
      have hge4 : 4 ≤ n.factorization s := by
        have hne : s ≠ P.p := fun heq ↦ hp_in (heq ▸ hs)
        rcases hval_spec s (hT_sub hs) with ⟨h, _⟩ | ⟨_, _, h2, he1⟩
        · exact absurd h hne
        · omega
      have hsum_er : 2 * (k - 1) ≤ ∑ r ∈ T.erase s, n.factorization r := by
        have hcard : (T.erase s).card = k - 1 := by rw [Finset.card_erase_of_mem hs, hT_card]
        calc
          2 * (k - 1) = ∑ _r ∈ T.erase s, (2 : ℕ) := by
              rw [Finset.sum_const, smul_eq_mul, hcard, mul_comm]
          _ ≤ ∑ r ∈ T.erase s, n.factorization r :=
              Finset.sum_le_sum fun r hr ↦ hT_ge2 r (Finset.mem_of_mem_erase hr)
      have hT_sum : ∑ r ∈ T, n.factorization r =
          n.factorization s + ∑ r ∈ T.erase s, n.factorization r :=
        (Finset.add_sum_erase T _ hs).symm
      omega
    set A := ∏ s ∈ T, s ^ 2
    have hA_eq : ∏ s ∈ T, s ^ n.factorization s = A :=
      Finset.prod_congr rfl fun s hs ↦ by rw [hT_eq2 s hs]
    have hA_dvd : A ∣ n := hA_eq ▸ hT_dvd
    set B := n / A
    have hn_eq : n = A * B := (Nat.mul_div_cancel' hA_dvd).symm
    have hA_pos : 0 < A := Finset.prod_pos fun s hs ↦ pow_pos (hT_spec s hs).1.pos 2
    have hB_pos : 0 < B := Nat.div_pos (Nat.le_of_dvd hperf.2 hA_dvd) hA_pos
    have hcop_AB : Nat.Coprime A B := by
      refine Nat.Coprime.prod_left fun s hs ↦ ?_
      have hs_pr : s.Prime := (hT_spec s hs).1
      refine (hs_pr.coprime_iff_not_dvd.mpr fun hd ↦ ?_).pow_left 2
      have hs3 : s ^ 3 ∣ n := by
        have hA_s : s ^ 2 ∣ A := Finset.dvd_prod_of_mem (fun x ↦ x ^ 2) hs
        rw [hn_eq, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
        exact mul_dvd_mul hA_s hd
      have hle : 3 ≤ n.factorization s := (hs_pr.pow_dvd_iff_le_factorization hperf.2.ne').mp hs3
      have := hT_eq2 s hs
      omega
    have hσ_eq : σ 1 A * σ 1 B = 2 * A * B := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hcop_AB, ← hn_eq, hσ_n, hn_eq]; ring
    have hp_dvd_B : P.p ∣ B := by
      have hp_dvd_n : P.p ∣ A * B := by
        rw [← hn_eq]
        conv_rhs => rw [P.hn_eq]
        exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by have := P.hα4; omega)) _
      have hcop_pA : Nat.Coprime P.p A := by
        refine Nat.Coprime.prod_right fun s hs ↦ ?_
        have hne : P.p ≠ s := fun heq ↦ hp_in (heq ▸ hs)
        exact ((Nat.coprime_primes P.hp_prime (hT_spec s hs).1).mpr hne).pow_right 2
      exact hcop_pA.dvd_of_dvd_mul_left hp_dvd_n
    have hB_gt1 : 1 < B := lt_of_lt_of_le P.hp_prime.one_lt (Nat.le_of_dvd hB_pos hp_dvd_B)
    have hB_lt_σB : B < σ 1 B := by
      have hsub : ({1, B} : Finset ℕ) ⊆ B.divisors := by
        intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        refine Nat.mem_divisors.mpr ⟨?_, hB_pos.ne'⟩
        rcases hd with rfl | rfl
        · exact one_dvd B
        · exact dvd_rfl
      have hle : ∑ d ∈ ({1, B} : Finset ℕ), d ≤ σ 1 B := by
        rw [sigma_one_apply]; exact Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_pair hB_gt1.ne] at hle
      omega
    have hσA_lt : σ 1 A < 2 * A := by
      have hσA_pos : 0 < σ 1 A := by
        rw [sigma_one_prod_prime_sq_sp21 T (fun s hs ↦ (hT_spec s hs).1)]
        exact Finset.prod_pos fun _ _ ↦ by positivity
      have hmul : B * σ 1 A < B * (2 * A) := by
        calc
          B * σ 1 A = σ 1 A * B := by ring
          _ < σ 1 A * σ 1 B := Nat.mul_lt_mul_of_pos_left hB_lt_σB hσA_pos
          _ = 2 * A * B := hσ_eq
          _ = B * (2 * A) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hA_lt_σA : A < σ 1 A := by
      rw [sigma_one_prod_prime_sq_sp21 T (fun s hs ↦ (hT_spec s hs).1)]
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨s₀, hs₀⟩ := hne
      dsimp only [A]
      rw [← Finset.mul_prod_erase T (fun s ↦ s ^ 2) hs₀,
        ← Finset.mul_prod_erase T (fun s ↦ s ^ 2 + s + 1) hs₀]
      exact Nat.mul_lt_mul_of_lt_of_le (by omega)
        (Finset.prod_le_prod fun s _ ↦ by omega)
        (Finset.prod_pos fun _ _ ↦ by positivity)
    have hσB_lt : σ 1 B < 2 * B := by
      have hmul : A * σ 1 B < A * (2 * B) := by
        calc
          A * σ 1 B < σ 1 A * σ 1 B := Nat.mul_lt_mul_of_pos_right hA_lt_σA (by omega)
          _ = 2 * A * B := hσ_eq
          _ = A * (2 * B) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hex_q : ∃ q ∈ T, q ∣ σ 1 B := by
      by_contra hno
      push Not at hno
      have hcop : Nat.Coprime A (σ 1 B) :=
        Nat.Coprime.prod_left fun s hs ↦ ((hT_spec s hs).1.coprime_iff_not_dvd.mpr (hno s hs)).pow_left 2
      have hA_dvd_σA : A ∣ σ 1 A := hcop.dvd_of_dvd_mul_right ⟨2 * B, by linarith⟩
      obtain ⟨u, hu⟩ := hA_dvd_σA
      have hu_ge2 : 2 ≤ u := by
        rcases u with _ | _ | u
        · rw [mul_zero] at hu; omega
        · simp only [zero_add, mul_one] at hu; omega
        · omega
      have h2A_le : 2 * A ≤ σ 1 A := by
        rw [hu]; have := Nat.mul_le_mul_left A hu_ge2; linarith
      omega
    obtain ⟨q, hq_T, hq_dvd_σB⟩ := hex_q
    have hPk_lt_2B : Pk < 2 * B :=
      lt_of_le_of_lt (le_trans (hT_spec q hq_T).2.2 (Nat.le_of_dvd (by omega) hq_dvd_σB)) hσB_lt
    have hA_ge : Pk ^ (2 * k) ≤ A := by
      calc
        Pk ^ (2 * k) = (Pk ^ 2) ^ T.card := by rw [hT_card, ← pow_mul]
        _ = ∏ _s ∈ T, Pk ^ 2 := (Finset.prod_const _).symm
        _ ≤ ∏ s ∈ T, s ^ 2 :=
            Finset.prod_le_prod fun s hs ↦
              Nat.pow_le_pow_left (hT_spec s hs).2.2 2
    have h2k1 : Pk ^ (2 * k + 1) < 2 * n := by
      calc
        Pk ^ (2 * k + 1) = Pk ^ (2 * k) * Pk := by rw [pow_succ]
        _ < A * (2 * B) := Nat.mul_lt_mul_of_le_of_lt hA_ge hPk_lt_2B hA_pos
        _ = 2 * (A * B) := by ring
        _ = 2 * n := by rw [hn_eq]
    have h4k2 : Pk ^ (4 * k + 2) < 4 * n ^ 2 := by
      have h := Nat.pow_lt_pow_left h2k1 (by decide : 2 ≠ 0)
      have hlhs : (Pk ^ (2 * k + 1)) ^ 2 = Pk ^ (4 * k + 2) := by rw [← pow_mul]; ring_nf
      have hrhs : (2 * n) ^ 2 = 4 * n ^ 2 := by ring
      rwa [hlhs, hrhs] at h
    have h3le : 3 * Pk ^ (4 * k + 1) ≤ Pk ^ (4 * k + 2) := by
      conv_rhs => rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, pow_succ']
      exact Nat.mul_le_mul_right _ hPk_3
    have h2n2 : Pk ^ (4 * k + 1) < 2 * n ^ 2 := by omega
    exact lt_of_lt_of_le h2n2 (Nat.mul_le_mul_right _ (by omega))

/-- **[Universal Third Prime Bound (`2/13 < 1/6`, pure `ℕ`)]**:
Every odd perfect number `n` unconditionally satisfies
`(nthLargestPrimeFactor n 3) ^ 13 < 28 * n ^ 2`. -/
theorem odd_perfect_third_prime_pow_thirteen_lt (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (nthLargestPrimeFactor n 3) ^ 13 < 28 * n ^ 2 := by
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  exact kth_prime_pow_bound_core_sp21 n 3 28 hodd hperf le_rfl (by omega) (Or.inl ⟨rfl, rfl⟩)

/-- **[Universal `k`-th Prime Factor Bound (`2/(4k+1) < 1/(2k)`, pure `ℕ`)]**:
For every odd perfect number `n` and every `3 ≤ k ≤ omega n`,
`(nthLargestPrimeFactor n k) ^ (4 * k + 1) < 8 * k ^ 3 * n ^ 2`. -/
theorem odd_perfect_kth_prime_pow_bound (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n)
    (hk3 : 3 ≤ k) (hkω : k ≤ omega n) :
    (nthLargestPrimeFactor n k) ^ (4 * k + 1) < 8 * k ^ 3 * n ^ 2 := by
  by_cases hk_eq3 : k = 3
  · subst hk_eq3
    have h := odd_perfect_third_prime_pow_thirteen_lt n hodd hperf
    exact lt_of_lt_of_le h (Nat.mul_le_mul_right _ (by decide : 28 ≤ 8 * 3 ^ 3))
  · by_cases hk_eq4 : k = 4
    · exact kth_prime_pow_bound_core_sp21 n k (8 * k ^ 3) hodd hperf hk3 hkω
        (Or.inr (Or.inl ⟨hk_eq4, rfl⟩))
    · exact kth_prime_pow_bound_core_sp21 n k (8 * k ^ 3) hodd hperf hk3 hkω
        (Or.inr (Or.inr ⟨by omega, rfl⟩))

/-! ### Block 4 — Universal Top-`k` Prime Products (`49/82`), Tight Top-4, & Anti-Spoof Filter -/

/-- For `1 ≤ m ≤ omega n`, `∏ i ∈ Finset.Icc 1 m, nthLargestPrimeFactor n i ≤ radical n`. -/
private theorem prod_top_m_le_radical_sp21 {n m : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (hm_le : m ≤ omega n) :
    (∏ i ∈ Finset.Icc 1 m, nthLargestPrimeFactor n i) ≤ radical n := by
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  have hinj : Set.InjOn (fun i ↦ nthLargestPrimeFactor n i) (Finset.Icc 1 m : Set ℕ) := by
    intro i hi j hj heq
    have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_Icc.mp (Finset.mem_coe.mp hj)
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd heq (hspec.2.2 i j hi'.1 hij (le_trans hj'.2 hm_le)).ne'
    · rfl
    · exact absurd heq (hspec.2.2 j i hj'.1 hji (le_trans hi'.2 hm_le)).ne
  set T := (Finset.Icc 1 m).image (fun i ↦ nthLargestPrimeFactor n i)
  have hT_sub : T ⊆ n.primeFactors := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    have hi' := Finset.mem_Icc.mp hi
    exact (hspec.2.1 i hi'.1 (le_trans hi'.2 hm_le)).1
  have hprod_eq : ∏ i ∈ Finset.Icc 1 m, nthLargestPrimeFactor n i = ∏ r ∈ T, r := by
    dsimp only [T]
    rw [Finset.prod_image hinj]
  rw [hprod_eq]
  unfold radical
  have hsplit : (∏ r ∈ n.primeFactors \ T, r) * (∏ r ∈ T, r) = ∏ r ∈ n.primeFactors, r :=
    Finset.prod_sdiff hT_sub
  have hrest_pos : 1 ≤ ∏ r ∈ n.primeFactors \ T, r :=
    Finset.one_le_prod fun r hr ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hr).1).one_le
  calc
    ∏ r ∈ T, r = 1 * ∏ r ∈ T, r := (one_mul _).symm
    _ ≤ (∏ r ∈ n.primeFactors \ T, r) * ∏ r ∈ T, r := Nat.mul_le_mul_right _ hrest_pos
    _ = ∏ r ∈ n.primeFactors, r := hsplit

/-- **[Universal Top-`k` Prime Product Bound (`49/82` for ALL `k : ℕ`)]**:
Every odd perfect number `n` and every `k : ℕ` unconditionally satisfies
`(∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 82 < n ^ 49`. -/
theorem odd_perfect_top_k_primes_prod_pow_82_lt (n k : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    (∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i) ^ 82 < n ^ 49 := by
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  have hω6 : 6 ≤ omega n := kuhnel_omega_ge_six n hodd hperf
  by_cases hk_le : k ≤ omega n
  · have hle := prod_top_m_le_radical_sp21 hodd hperf hk_le
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 82)
      (odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf)
  · have hk_gt : omega n < k := by omega
    have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hzero : nthLargestPrimeFactor n k = 0 := hspec.1 k (Or.inr hk_gt)
    have hprod0 : ∏ i ∈ Finset.Icc 1 k, nthLargestPrimeFactor n i = 0 :=
      Finset.prod_eq_zero hk_mem hzero
    rw [hprod0, zero_pow (by decide : 82 ≠ 0)]
    exact pow_pos hperf.2 49

/-- **[Tight Top-4 Prime Product Upgrades (`15 ^ 82` Unconditional, `692835 ^ 82` under Nielsen `ω ≥ 10`)]**:
Every odd perfect number `n` satisfies:
1. Unconditionally: `15 ^ 82 * (P₁ P₂ P₃ P₄) ^ 82 < n ^ 49` (from `ω(n) ≥ 6`);
2. Assuming `NielsenOmegaGeTenStmt` (`ω(n) ≥ 10`):
   `692835 ^ 82 * (P₁ P₂ P₃ P₄) ^ 82 < n ^ 49` (using `105 ∤ n` ⇒ `P₅ P₆ P₇ P₈ P₉ P₁₀ ≥ 19·17·13·11·5·3 = 692835`). -/
theorem odd_perfect_top_four_primes_prod_tight (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    15 ^ 82 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
      nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 82 < n ^ 49 ∧
    (NielsenOmegaGeTenStmt →
      692835 ^ 82 * (nthLargestPrimeFactor n 1 * nthLargestPrimeFactor n 2 *
        nthLargestPrimeFactor n 3 * nthLargestPrimeFactor n 4) ^ 82 < n ^ 49) := by
  have hrad := odd_perfect_radical_pow_eightytwo_lt_pow_fortynine n hodd hperf
  have hspec := nthLargestPrimeFactor_spec n hodd hperf
  obtain ⟨hω6, h105, _, _, _, _⟩ := top_primes_lower_bounds_sp21 n hodd hperf
  set P₁ := nthLargestPrimeFactor n 1
  set P₂ := nthLargestPrimeFactor n 2
  set P₃ := nthLargestPrimeFactor n 3
  set P₄ := nthLargestPrimeFactor n 4
  constructor
  · -- Unconditional `15 ^ 82`: `P₅ ≥ 5, P₆ ≥ 3`
    have h6_le := prod_top_m_le_radical_sp21 (m := 6) hodd hperf hω6
    have hIcc6 : ∏ i ∈ Finset.Icc 1 6, nthLargestPrimeFactor n i =
        (P₁ * P₂ * P₃ * P₄) * (nthLargestPrimeFactor n 5 * nthLargestPrimeFactor n 6) := by
      have hset : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
      rw [hset]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      ring
    obtain ⟨_, _, hP₅_od, _, _⟩ := hspec.2.1 5 (by decide) (by omega)
    obtain ⟨_, _, hP₆_od, hP₆_3, _⟩ := hspec.2.1 6 (by decide) (by omega)
    have h56 : nthLargestPrimeFactor n 6 < nthLargestPrimeFactor n 5 :=
      hspec.2.2 5 6 (by decide) (by decide) (by omega)
    have hP₅_5 : 5 ≤ nthLargestPrimeFactor n 5 := by
      have := odd_prime_ge_of_gt_sp21 hP₆_od hP₅_od h56; omega
    have h15_le : 15 * (P₁ * P₂ * P₃ * P₄) ≤ radical n := by
      calc
        15 * (P₁ * P₂ * P₃ * P₄) = (P₁ * P₂ * P₃ * P₄) * (5 * 3) := by ring
        _ ≤ (P₁ * P₂ * P₃ * P₄) * (nthLargestPrimeFactor n 5 * nthLargestPrimeFactor n 6) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hP₅_5 hP₆_3)
        _ = ∏ i ∈ Finset.Icc 1 6, nthLargestPrimeFactor n i := hIcc6.symm
        _ ≤ radical n := h6_le
    calc
      15 ^ 82 * (P₁ * P₂ * P₃ * P₄) ^ 82 = (15 * (P₁ * P₂ * P₃ * P₄)) ^ 82 := (mul_pow _ _ 82).symm
      _ ≤ (radical n) ^ 82 := Nat.pow_le_pow_left h15_le 82
      _ < n ^ 49 := hrad
  · -- Conditional `692835 ^ 82` under `NielsenOmegaGeTenStmt`
    intro hN
    have hω10 : 10 ≤ omega n := hN n hodd hperf
    have h10_le := prod_top_m_le_radical_sp21 (m := 10) hodd hperf hω10
    set P₅ := nthLargestPrimeFactor n 5
    set P₆ := nthLargestPrimeFactor n 6
    set P₇ := nthLargestPrimeFactor n 7
    set P₈ := nthLargestPrimeFactor n 8
    set P₉ := nthLargestPrimeFactor n 9
    set P₁₀ := nthLargestPrimeFactor n 10
    have hIcc10 : ∏ i ∈ Finset.Icc 1 10, nthLargestPrimeFactor n i =
        (P₁ * P₂ * P₃ * P₄) * (P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀) := by
      have hset : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
      rw [hset]
      simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      ring
    obtain ⟨_, hP₅_pr, hP₅_od, _, _⟩ := hspec.2.1 5 (by decide) (by omega)
    obtain ⟨_, hP₆_pr, hP₆_od, _, _⟩ := hspec.2.1 6 (by decide) (by omega)
    obtain ⟨_, hP₇_pr, hP₇_od, _, _⟩ := hspec.2.1 7 (by decide) (by omega)
    obtain ⟨_, hP₈_pr, hP₈_od, _, hP₈_dvd⟩ := hspec.2.1 8 (by decide) (by omega)
    obtain ⟨_, _, hP₉_od, _, hP₉_dvd⟩ := hspec.2.1 9 (by decide) (by omega)
    obtain ⟨_, _, hP₁₀_od, hP₁₀_3, hP₁₀_dvd⟩ := hspec.2.1 10 (by decide) (by omega)
    have h56 : P₆ < P₅ := hspec.2.2 5 6 (by decide) (by decide) (by omega)
    have h67 : P₇ < P₆ := hspec.2.2 6 7 (by decide) (by decide) (by omega)
    have h78 : P₈ < P₇ := hspec.2.2 7 8 (by decide) (by decide) (by omega)
    have h89 : P₉ < P₈ := hspec.2.2 8 9 (by decide) (by decide) (by omega)
    have h910 : P₁₀ < P₉ := hspec.2.2 9 10 (by decide) (by decide) (by omega)
    have hP₉_5 : 5 ≤ P₉ := by have := odd_prime_ge_of_gt_sp21 hP₁₀_od hP₉_od h910; omega
    have hP₈_7 : 7 ≤ P₈ := by have := odd_prime_ge_of_gt_sp21 hP₉_od hP₈_od h89; omega
    have hP₈_ne7 : P₈ ≠ 7 := by
      intro h7
      have hP₁₀_eq3 : P₁₀ = 3 := by
        have := Nat.odd_iff.mp hP₁₀_od; have := Nat.odd_iff.mp hP₉_od; omega
      have hP₉_eq5 : P₉ = 5 := by have := Nat.odd_iff.mp hP₉_od; omega
      change P₁₀ ∣ n at hP₁₀_dvd; rw [hP₁₀_eq3] at hP₁₀_dvd
      change P₉ ∣ n at hP₉_dvd; rw [hP₉_eq5] at hP₉_dvd
      change P₈ ∣ n at hP₈_dvd; rw [h7] at hP₈_dvd
      have h15 : 3 * 5 ∣ n := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hP₁₀_dvd hP₉_dvd
      exact h105 ((by decide : Nat.Coprime (3 * 5) 7).mul_dvd_of_dvd_of_dvd h15 hP₈_dvd)
    have hP₈_ne9 : P₈ ≠ 9 := fun h9 ↦ (by decide : ¬ Nat.Prime 9) (h9 ▸ hP₈_pr)
    have hP₈_11 : 11 ≤ P₈ := by have := Nat.odd_iff.mp hP₈_od; omega
    have hP₇_13 : 13 ≤ P₇ := by have := odd_prime_ge_of_gt_sp21 hP₈_od hP₇_od h78; omega
    have hP₆_ne15 : P₆ ≠ 15 := fun h15 ↦ (by decide : ¬ Nat.Prime 15) (h15 ▸ hP₆_pr)
    have hP₆_17 : 17 ≤ P₆ := by
      have := odd_prime_ge_of_gt_sp21 hP₇_od hP₆_od h67
      have := Nat.odd_iff.mp hP₆_od; omega
    have hP₅_19 : 19 ≤ P₅ := by have := odd_prime_ge_of_gt_sp21 hP₆_od hP₅_od h56; omega
    have h692_le : 692835 ≤ P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀ := by
      have h1 : 19 * 17 * 13 * 11 * 5 * 3 = 692835 := by decide
      rw [← h1]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul hP₅_19 hP₆_17) hP₇_13) hP₈_11) hP₉_5) hP₁₀_3
    have hprod_le : 692835 * (P₁ * P₂ * P₃ * P₄) ≤ radical n := by
      calc
        692835 * (P₁ * P₂ * P₃ * P₄) = (P₁ * P₂ * P₃ * P₄) * 692835 := by ring
        _ ≤ (P₁ * P₂ * P₃ * P₄) * (P₅ * P₆ * P₇ * P₈ * P₉ * P₁₀) :=
            Nat.mul_le_mul_left _ h692_le
        _ = ∏ i ∈ Finset.Icc 1 10, nthLargestPrimeFactor n i := hIcc10.symm
        _ ≤ radical n := h10_le
    calc
      692835 ^ 82 * (P₁ * P₂ * P₃ * P₄) ^ 82
        = (692835 * (P₁ * P₂ * P₃ * P₄)) ^ 82 := (mul_pow _ _ 82).symm
      _ ≤ (radical n) ^ 82 := Nat.pow_le_pow_left hprod_le 82
      _ < n ^ 49 := hrad

/-- **[Anti-Spoof Filter on Descartes' Spoof (`198585576189 = 3²·7²·11²·13²·19²·61`)]**:
Verifies all new bounds on Descartes' odd spoof `N = (spoofValue descartesSpoof).natAbs`:
1. True descending prime factors: `P₁(N) = 61, P₂(N) = 19, P₃(N) = 13, P₄(N) = 11` (`ω(N) = 6`),
   satisfying `P₂(N) ^ 21 < 2700 * N ^ 4`, `P₃(N) ^ 13 < 28 * N ^ 2`, and
   `15 ^ 82 * (P₁(N) P₂(N) P₃(N) P₄(N)) ^ 82 < N ^ 49`;
2. Formal spoof top-4 base product `22021 * 13 * 11 * 7 = 22043021` **violates** the `49/82`
   top-4 bound by more than `10 ^ 48` (and the `15 ^ 82` tight bound by `> 10 ^ 144`),
   confirming our proof crucially uses primality of the Euler prime `22021 = 19² · 61`. -/
theorem descartesSpoof_second_prime_and_top_k_filter :
    let N := (spoofValue descartesSpoof).natAbs
    N = 198585576189 ∧
    nthLargestPrimeFactor N 1 = 61 ∧
    nthLargestPrimeFactor N 2 = 19 ∧
    nthLargestPrimeFactor N 3 = 13 ∧
    nthLargestPrimeFactor N 4 = 11 ∧
    (nthLargestPrimeFactor N 2) ^ 21 < 2700 * N ^ 4 ∧
    (nthLargestPrimeFactor N 3) ^ 13 < 28 * N ^ 2 ∧
    15 ^ 82 * (nthLargestPrimeFactor N 1 * nthLargestPrimeFactor N 2 *
      nthLargestPrimeFactor N 3 * nthLargestPrimeFactor N 4) ^ 82 < N ^ 49 ∧
    10 ^ 48 * N ^ 49 < (22021 * 13 * 11 * 7) ^ 82 ∧
    10 ^ 144 * N ^ 49 < 15 ^ 82 * (22021 * 13 * 11 * 7) ^ 82 := by
  intro N
  have hN : N = 198585576189 := by dsimp only [N]; decide
  have hfac : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hpf : N.primeFactors = {3, 7, 11, 13, 19, 61} := by
    rw [hN, hfac,
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp3,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp7,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp11,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp13,
      Nat.primeFactors_prime_pow (by decide : 2 ≠ 0) hp19,
      hp61.primeFactors]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]
    tauto
  have hsort : N.primeFactors.sort (· ≥ ·) = [61, 19, 13, 11, 7, 3] := by
    set L := N.primeFactors.sort (· ≥ ·)
    have hlen : L.length = 6 := by
      dsimp only [L]; rw [Finset.length_sort, hpf]; decide
    have hge : L.Pairwise (· ≥ ·) := Finset.pairwise_sort N.primeFactors (· ≥ ·)
    have hnd : L.Nodup := Finset.sort_nodup N.primeFactors (· ≥ ·)
    have hmem : ∀ x, x ∈ L ↔ x ∈ ({3, 7, 11, 13, 19, 61} : Finset ℕ) := by
      intro x; dsimp only [L]; rw [Finset.mem_sort, hpf]
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | _⟩⟩⟩⟩⟩⟩
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    · unfold List.Nodup at hnd
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hge hnd
      have hgt : b < a ∧ c < b ∧ d < c ∧ e < d ∧ f < e := by omega
      have hmem_elem : ∀ x, x ∈ [a, b, c, d, e, f] →
          x = 3 ∨ x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 19 ∨ x = 61 := by
        intro x hx
        have := (hmem x).mp hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      have h61 : 61 ∈ [a, b, c, d, e, f] := (hmem 61).mpr (by decide)
      have h19 : 19 ∈ [a, b, c, d, e, f] := (hmem 19).mpr (by decide)
      have h13 : 13 ∈ [a, b, c, d, e, f] := (hmem 13).mpr (by decide)
      have h11 : 11 ∈ [a, b, c, d, e, f] := (hmem 11).mpr (by decide)
      have h7 : 7 ∈ [a, b, c, d, e, f] := (hmem 7).mpr (by decide)
      have h3 : 3 ∈ [a, b, c, d, e, f] := (hmem 3).mpr (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h61 h19 h13 h11 h7 h3
      have ha_le : a ≤ 61 := by
        rcases hmem_elem a (List.Mem.head _) with h | h | h | h | h | h <;> omega
      have ha : a = 61 := by rcases h61 with h | h | h | h | h | h <;> omega
      have hb_le : b ≤ 19 := by
        rcases hmem_elem b (List.Mem.tail _ (List.Mem.head _)) with h | h | h | h | h | h <;> omega
      have hb : b = 19 := by rcases h19 with h | h | h | h | h | h <;> omega
      have hc_le : c ≤ 13 := by
        rcases hmem_elem c (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) with
          h | h | h | h | h | h <;> omega
      have hc : c = 13 := by rcases h13 with h | h | h | h | h | h <;> omega
      have hd_le : d ≤ 11 := by
        rcases hmem_elem d (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) with
          h | h | h | h | h | h <;> omega
      have hd : d = 11 := by rcases h11 with h | h | h | h | h | h <;> omega
      have he_le : e ≤ 7 := by
        rcases hmem_elem e
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) with
          h | h | h | h | h | h <;> omega
      have he : e = 7 := by rcases h7 with h | h | h | h | h | h <;> omega
      have hf_le : f ≤ 3 := by
        rcases hmem_elem f
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) with
          h | h | h | h | h | h <;> omega
      have hf : f = 3 := by rcases h3 with h | h | h | h | h | h <;> omega
      rw [ha, hb, hc, hd, he, hf]
    · simp only [List.length_cons] at hlen; omega
  have hP1 : nthLargestPrimeFactor N 1 = 61 := by unfold nthLargestPrimeFactor; rw [hsort]; decide
  have hP2 : nthLargestPrimeFactor N 2 = 19 := by unfold nthLargestPrimeFactor; rw [hsort]; decide
  have hP3 : nthLargestPrimeFactor N 3 = 13 := by unfold nthLargestPrimeFactor; rw [hsort]; decide
  have hP4 : nthLargestPrimeFactor N 4 = 11 := by unfold nthLargestPrimeFactor; rw [hsort]; decide
  refine ⟨hN, hP1, hP2, hP3, hP4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hP2, hN]; norm_num
  · rw [hP3, hN]; norm_num
  · rw [hP1, hP2, hP3, hP4, hN]; norm_num
  · rw [hN]; norm_num
  · rw [hN]; norm_num

end Strategy.Proofs
