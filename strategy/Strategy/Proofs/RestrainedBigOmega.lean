module

public import Assumptions.Helpers
public import Assumptions.Proofs.Euler
public import Strategy.CanonicalForm
public import Strategy.Proofs.BigOmegaLinearBounds
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.Phi3LinkingMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parametric Linear Lower Bounds on `Ω(n)` in Terms of `ω(n)`, `n₄(n)`, and `k_big(n)`

Pure `ℕ`/`ℤ` elementary formalization (zero real numbers, zero new global instances,
zero `sorry`) of four exact primal=dual LP inequalities for odd perfect numbers,
together with explicit anti-spoof verifications on Descartes' spoof `198585576189`:

1. **`odd_perfect_bigOmega_ge_11_4_minus_n4`**:
   Universal sharp `11/4` bound `11 * ω(n) ≤ 4 * Ω(n) + n₄(n) + 21` (and corollary
   `odd_perfect_bigOmega_ge_11_4_minus_kbig` with `k_big(n)`).
2. **`odd_perfect_three_dvd_refined_kbig`**:
   For `3 ∣ n`, `9 * ω(n) ≤ 12 * v₃(n) + 5 * E_big(n) + 5 * α(n) + 7 * k_big(n) + 22`.
3. **`odd_perfect_not_three_dvd_bigOmega_ge_178_57`**:
   For `¬ (3 ∣ n)`, `178 * ω(n) ≤ 57 * Ω(n) + 74 * n₄(n) + 185` (crosses `3.00` to `178/57`).
4. **`odd_perfect_not_three_dvd_bigOmega_ge_5_kbig`**:
   For `¬ (3 ∣ n)`, `5 * ω(n) ≤ Ω(n) + 7 * k_big(n) + 7` (crosses `5.00` for `k`-restrained OPNs).
5. **Anti-spoof checks**: `descartesSpoofNat = 198585576189` strictly violates both
   `odd_perfect_bigOmega_ge_11_4_minus_n4` (`66 > 65`) and
   `odd_perfect_three_dvd_refined_kbig` (`54 > 51`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset Strategy
open scoped sigma

/-! ### Part 1 — Elementary `bigOmega`, Factorization, and `σ`-Flux Helpers -/

private theorem bigOmega_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [hperm.length_eq, List.length_append]

private theorem bigOmega_prime_pow {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prime {q : ℕ} (hq : q.Prime) : bigOmega q = 1 := by
  simpa only [pow_one] using bigOmega_prime_pow hq 1

private theorem bigOmega_prod_pow {S : Finset ℕ} (f : ℕ → ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    bigOmega (∏ q ∈ S, q ^ f q) = ∑ q ∈ S, f q := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold bigOmega
    simp only [Nat.primeFactorsList_one, List.length_nil]
  | insert a S ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ S, q ^ f q) ≠ 0 :=
      (Finset.prod_pos fun q hq ↦ pow_pos (hS_pr q hq).pos _).ne'
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      bigOmega_mul (pow_pos ha_pr.pos _).ne' hprod_ne,
      bigOmega_prime_pow ha_pr, ih hS_pr]

private theorem bigOmega_eq_sum_factorization {n : ℕ} (hn : n ≠ 0) :
    bigOmega n = ∑ q ∈ n.primeFactors, n.factorization q := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  exact bigOmega_prod_pow n.factorization fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem sum_factorization_eq_bigOmega_of_subset {m : ℕ} {B : Finset ℕ}
    (hm : m ≠ 0) (hsub : m.primeFactors ⊆ B) :
    ∑ r ∈ B, m.factorization r = bigOmega m := by
  rw [bigOmega_eq_sum_factorization hm]
  symm
  refine Finset.sum_subset hsub fun r _ hr ↦ ?_
  by_contra hne
  exact hr ((Nat.mem_primeFactors_of_ne_zero hm).mpr
    ⟨Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne),
      Nat.dvd_of_factorization_pos hne⟩)

private theorem sum_factorization_mul (B : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ r ∈ B, (a * b).factorization r =
      (∑ r ∈ B, a.factorization r) + (∑ r ∈ B, b.factorization r) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Nat.factorization_mul ha hb, add_apply]

private theorem one_le_sum_factorization_of_dvd {B : Finset ℕ} {m r : ℕ}
    (hm : m ≠ 0) (hr : r.Prime) (hrm : r ∈ B) (hdvd : r ∣ m) :
    1 ≤ ∑ x ∈ B, m.factorization x := by
  calc 1 ≤ m.factorization r := (hr.dvd_iff_one_le_factorization hm).mp hdvd
    _ ≤ ∑ x ∈ B, m.factorization x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hrm

private theorem prime_of_bigOmega_eq_one {m : ℕ} (hm : m ≠ 0) (h1 : bigOmega m = 1) :
    m.Prime := by
  unfold bigOmega at h1
  rcases hlist : m.primeFactorsList with _ | ⟨p, _ | ⟨q, rest⟩⟩
  · simp [hlist] at h1
  · have hprod : m = p := by
      have hp := Nat.prod_primeFactorsList hm
      rw [hlist, List.prod_singleton] at hp
      exact hp.symm
    rw [hprod]
    exact Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
  · simp [hlist] at h1

private theorem exists_mul_of_bigOmega_eq_two {m : ℕ} (hm : m ≠ 0) (h2 : bigOmega m = 2) :
    ∃ d c : ℕ, d.Prime ∧ c.Prime ∧ d ≤ c ∧ m = c * d := by
  unfold bigOmega at h2
  rcases hlist : m.primeFactorsList with _ | ⟨d, _ | ⟨c, _ | ⟨e, rest⟩⟩⟩
  · simp [hlist] at h2
  · simp [hlist] at h2
  · have hd : d.Prime := Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
    have hc : c.Prime := Nat.prime_of_mem_primeFactorsList
      (hlist ▸ List.mem_cons_of_mem d List.mem_cons_self)
    have hsort := Nat.primeFactorsList_sorted m
    rw [hlist] at hsort
    have hle : d ≤ c := by
      have hs : d ≤ c ∧ List.SortedLE ([] : List ℕ) := by simpa using hsort
      exact hs.1
    have hprod : m = c * d := by
      have hp := Nat.prod_primeFactorsList hm
      rw [hlist] at hp
      simp only [List.prod_cons, List.prod_nil, mul_one] at hp
      linarith
    exact ⟨d, c, hd, hc, hle, hprod⟩
  · simp [hlist] at h2

private theorem exists_mul_three_of_bigOmega_eq_three {m : ℕ} (hm : m ≠ 0) (h3 : bigOmega m = 3) :
    ∃ r₁ r₂ r₃ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₃.Prime ∧ m = r₁ * r₂ * r₃ := by
  unfold bigOmega at h3
  rcases hlist : m.primeFactorsList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩
  · simp [hlist] at h3
  · simp [hlist] at h3
  · simp [hlist] at h3
  · have ha : a.Prime := Nat.prime_of_mem_primeFactorsList (hlist ▸ List.mem_cons_self)
    have hb : b.Prime := Nat.prime_of_mem_primeFactorsList
      (hlist ▸ List.mem_cons_of_mem a List.mem_cons_self)
    have hc : c.Prime := Nat.prime_of_mem_primeFactorsList
      (hlist ▸ List.mem_cons_of_mem a (List.mem_cons_of_mem b List.mem_cons_self))
    have hprod : m = a * b * c := by
      have hp := Nat.prod_primeFactorsList hm
      rw [hlist] at hp
      simp only [List.prod_cons, List.prod_nil, mul_one] at hp
      linarith
    exact ⟨a, b, c, ha, hb, hc, hprod⟩
  · simp [hlist] at h3

private theorem exists_three_mul_prime_of_bigOmega_eq_two {m : ℕ} (hm : m ≠ 0)
    (h3 : 3 ∣ m) (h2 : bigOmega m = 2) : ∃ r : ℕ, r.Prime ∧ m = 3 * r := by
  rcases h3 with ⟨r, rfl⟩
  have hr_ne : r ≠ 0 := right_ne_zero_of_mul hm
  have hbo : bigOmega (3 * r) = bigOmega 3 + bigOmega r :=
    bigOmega_mul (by decide) hr_ne
  have h31 : bigOmega 3 = 1 := bigOmega_prime Nat.prime_three
  have hr1 : bigOmega r = 1 := by omega
  exact ⟨r, prime_of_bigOmega_eq_one hr_ne hr1, rfl⟩

private theorem exists_three_mul_two_of_bigOmega_eq_three {m : ℕ} (hm : m ≠ 0)
    (h3 : 3 ∣ m) (h3o : bigOmega m = 3) : ∃ r u : ℕ, r.Prime ∧ u.Prime ∧ r ≤ u ∧ m = 3 * u * r := by
  rcases h3 with ⟨k, rfl⟩
  have hk_ne : k ≠ 0 := right_ne_zero_of_mul hm
  have hbo : bigOmega (3 * k) = bigOmega 3 + bigOmega k :=
    bigOmega_mul (by decide) hk_ne
  have h31 : bigOmega 3 = 1 := bigOmega_prime Nat.prime_three
  have hk2 : bigOmega k = 2 := by omega
  obtain ⟨r, u, hr, hu, hru, hk_eq⟩ := exists_mul_of_bigOmega_eq_two hk_ne hk2
  exact ⟨r, u, hr, hu, hru, by rw [hk_eq]; ring⟩

private theorem minFac_mul_of_le {d c : ℕ} (hd : d.Prime) (hc : c.Prime) (hle : d ≤ c) :
    (c * d).minFac = d ∧ (c * d) / (c * d).minFac = c := by
  have hne1 : c * d ≠ 1 := by nlinarith [hd.two_le, hc.two_le]
  have hmp : (c * d).minFac.Prime := Nat.minFac_prime hne1
  have hmd : (c * d).minFac ∣ c * d := Nat.minFac_dvd (c * d)
  have hle_d : (c * d).minFac ≤ d := Nat.minFac_le_of_dvd hd.two_le ⟨c, mul_comm c d⟩
  have hmf : (c * d).minFac = d := by
    rcases hmp.dvd_mul.mp hmd with h1 | h2
    · have := (hc.eq_one_or_self_of_dvd _ h1).resolve_left hmp.ne_one
      omega
    · exact (hd.eq_one_or_self_of_dvd _ h2).resolve_left hmp.ne_one
  exact ⟨hmf, by rw [hmf, Nat.mul_div_cancel c hd.pos]⟩

private theorem bigOmega_ge_one_of_gt_one {m : ℕ} (hm : 1 < m) : 1 ≤ bigOmega m := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  rcases Nat.minFac_dvd m with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
  rw [hk, bigOmega_mul hp.ne_zero hk_ne, bigOmega_prime hp]
  omega

private theorem card_and_sum_filter_add_not (A : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → ℕ) :
    (A.filter P).card + (A.filter (fun x ↦ ¬ P x)).card = A.card ∧
    (∑ x ∈ A.filter P, g x) + (∑ x ∈ A.filter (fun x ↦ ¬ P x), g x) = ∑ x ∈ A, g x := by
  have hdisj : Disjoint (A.filter P) (A.filter (fun x ↦ ¬ P x)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : A.filter P ∪ A.filter (fun x ↦ ¬ P x) = A := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hx
      by_cases hp : P x
      · exact Or.inl ⟨hx, hp⟩
      · exact Or.inr ⟨hx, hp⟩
  exact ⟨by rw [← Finset.card_union_of_disjoint hdisj, hunion],
    by rw [← Finset.sum_union hdisj, hunion]⟩

/-- Splitting any subset `A` of even-exponent `≥ 4` primes into `v = 4` vs `v ≥ 6`. -/
private theorem split_ge4_four_ge6 (A : Finset ℕ) (f : ℕ → ℕ)
    (heven : ∀ x ∈ A, Even (f x) ∧ 4 ≤ f x) :
    A.card = (A.filter (fun x ↦ f x = 4)).card + (A.filter (fun x ↦ 6 ≤ f x)).card ∧
    4 * (A.filter (fun x ↦ f x = 4)).card + 6 * (A.filter (fun x ↦ 6 ≤ f x)).card ≤
      ∑ x ∈ A, f x := by
  set A4 := A.filter (fun x ↦ f x = 4)
  set A6 := A.filter (fun x ↦ 6 ≤ f x)
  have hdisj : Disjoint A4 A6 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : A = A4 ∪ A6 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, A4, A6]
    constructor
    · intro hx
      obtain ⟨⟨k, hk⟩, h4⟩ := heven x hx
      have hcases : f x = 4 ∨ 6 ≤ f x := by omega
      rcases hcases with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (h | h) <;> exact h.1
  constructor
  · rw [hunion, Finset.card_union_of_disjoint hdisj]
  · rw [hunion, Finset.sum_union hdisj]
    have h4 : 4 * A4.card ≤ ∑ x ∈ A4, f x := by
      calc 4 * A4.card = ∑ _x ∈ A4, 4 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A4, f x := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h6 : 6 * A6.card ≤ ∑ x ∈ A6, f x := by
      calc 6 * A6.card = ∑ _x ∈ A6, 6 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A6, f x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
    omega

private theorem filter_partition_four (A : Finset ℕ) (f : ℕ → ℕ) (hge : ∀ x ∈ A, 1 ≤ f x) :
    A.card = (A.filter (fun x ↦ f x = 1)).card + (A.filter (fun x ↦ f x = 2)).card +
      (A.filter (fun x ↦ f x = 3)).card + (A.filter (fun x ↦ 4 ≤ f x)).card ∧
    (A.filter (fun x ↦ f x = 1)).card + 2 * (A.filter (fun x ↦ f x = 2)).card +
      3 * (A.filter (fun x ↦ f x = 3)).card + 4 * (A.filter (fun x ↦ 4 ≤ f x)).card ≤
      ∑ x ∈ A, f x := by
  set A1 := A.filter (fun x ↦ f x = 1)
  set A2 := A.filter (fun x ↦ f x = 2)
  set A3 := A.filter (fun x ↦ f x = 3)
  set A4 := A.filter (fun x ↦ 4 ≤ f x)
  have hd12 : Disjoint A1 A2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd13 : Disjoint A1 A3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd14 : Disjoint A1 A4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd23 : Disjoint A2 A3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd24 : Disjoint A2 A4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd34 : Disjoint A3 A4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hpart : A = A1 ∪ A2 ∪ A3 ∪ A4 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, A1, A2, A3, A4]
    constructor
    · intro hx
      have h1 := hge x hx
      have hcases : f x = 1 ∨ f x = 2 ∨ f x = 3 ∨ 4 ≤ f x := by omega
      rcases hcases with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl ⟨hx, h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hx, h⟩))
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro (((h | h) | h) | h) <;> exact h.1
  have hdisj1 : Disjoint (A1 ∪ A2) A3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  have hdisj2 : Disjoint (A1 ∪ A2 ∪ A3) A4 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd14, hd24⟩, hd34⟩
  constructor
  · rw [hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_union_of_disjoint hd12]
  · rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_union hd12]
    have h1 : A1.card ≤ ∑ x ∈ A1, f x := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    have h2 : 2 * A2.card ≤ ∑ x ∈ A2, f x := by
      calc 2 * A2.card = ∑ _x ∈ A2, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A2, f x := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h3 : 3 * A3.card ≤ ∑ x ∈ A3, f x := by
      calc 3 * A3.card = ∑ _x ∈ A3, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A3, f x := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h4 : 4 * A4.card ≤ ∑ x ∈ A4, f x := by
      calc 4 * A4.card = ∑ _x ∈ A4, 4 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A4, f x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
    omega

private theorem filter_partition_three (A : Finset ℕ) (f : ℕ → ℕ) (hge : ∀ x ∈ A, 2 ≤ f x) :
    A.card = (A.filter (fun x ↦ f x = 2)).card + (A.filter (fun x ↦ f x = 3)).card +
      (A.filter (fun x ↦ 4 ≤ f x)).card ∧
    (A.filter (fun x ↦ f x = 2)).card + 2 * (A.filter (fun x ↦ f x = 3)).card +
      3 * (A.filter (fun x ↦ 4 ≤ f x)).card ≤
      ∑ x ∈ A, (f x - 1) := by
  set A2 := A.filter (fun x ↦ f x = 2)
  set A3 := A.filter (fun x ↦ f x = 3)
  set A4 := A.filter (fun x ↦ 4 ≤ f x)
  have hd23 : Disjoint A2 A3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd24 : Disjoint A2 A4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hd34 : Disjoint A3 A4 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hpart : A = A2 ∪ A3 ∪ A4 := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, A2, A3, A4]
    constructor
    · intro hx
      have h2 := hge x hx
      have hcases : f x = 2 ∨ f x = 3 ∨ 4 ≤ f x := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((h | h) | h) <;> exact h.1
  have hdisj : Disjoint (A2 ∪ A3) A4 := Finset.disjoint_union_left.mpr ⟨hd24, hd34⟩
  constructor
  · rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hd23]
  · rw [hpart, Finset.sum_union hdisj, Finset.sum_union hd23]
    have h2 : A2.card ≤ ∑ x ∈ A2, (f x - 1) := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    have h3 : 2 * A3.card ≤ ∑ x ∈ A3, (f x - 1) := by
      calc 2 * A3.card = ∑ _x ∈ A3, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A3, (f x - 1) := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h4 : 3 * A4.card ≤ ∑ x ∈ A4, (f x - 1) := by
      calc 3 * A4.card = ∑ _x ∈ A4, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A4, (f x - 1) := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    omega

private theorem sigma_one_sq {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_pow_pos {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_valuation_flux {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    {A B : Finset ℕ} (hA : A ⊆ n.primeFactors) (hB : B ⊆ n.primeFactors) :
    ∑ q ∈ A, ∑ r ∈ B, (σ 1 (q ^ n.factorization q)).factorization r ≤
      ∑ r ∈ B, n.factorization r := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_prod := sigma_one_eq_prod_primeFactors hn_ne
  have hσ_ne : ∀ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) ≠ 0 := fun q hq ↦
    (sigma_one_prime_pow_pos (Nat.prime_of_mem_primeFactors hq) _).ne'
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r hr ↦ ?_
  have hr_mem : r ∈ n.primeFactors := hB hr
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have h2n : 2 ∣ n := h2 ▸ Nat.dvd_of_mem_primeFactors hr_mem
    rcases hodd with ⟨k, hk⟩
    rcases h2n with ⟨m, hm⟩
    omega
  calc ∑ q ∈ A, (σ 1 (q ^ n.factorization q)).factorization r
      ≤ ∑ q ∈ n.primeFactors, (σ 1 (q ^ n.factorization q)).factorization r :=
        Finset.sum_le_sum_of_subset hA
    _ = (∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q)).factorization r :=
        (Nat.factorization_prod_apply hσ_ne).symm
    _ = (2 * n).factorization r := by rw [← hσ_prod, hσn]
    _ = n.factorization r := by
        rw [Nat.factorization_mul (by decide) hn_ne, add_apply,
          Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_of_ne hr_ne2, zero_add]

private theorem odd_perfect_basic_props {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    P.p ∈ n.primeFactors ∧
    n.factorization P.p = P.α ∧
    1 ≤ P.α ∧
    (∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q) ∧
    (∀ q ∈ n.primeFactors.erase P.p, Even (n.factorization q) ∧ 2 ≤ n.factorization q) ∧
    (∀ q ∈ n.primeFactors, n.factorization q = 2 →
      ∀ r : ℕ, r.Prime → r ∣ q ^ 2 + q + 1 → r ∈ n.primeFactors) := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hα_pos : 1 ≤ P.α := by have := P.hα4; omega
  have hp_dvd : P.p ∣ n := by
    conv_rhs => rw [P.hn_eq]
    exact dvd_mul_of_dvd_left (dvd_pow_self P.p (by omega)) _
  have hp_mem : P.p ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨P.hp_prime, hp_dvd⟩
  have hm_ne : P.m ≠ 0 := (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne'
  have hm2_ne : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_ne
  have hpα_ne : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hp_ndvd_m : ¬ (P.p ∣ P.m) := fun hd ↦
    P.hp_prime.not_dvd_one ((P.hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl P.p) hd))
  have hp_fact : n.factorization P.p = P.α := by
    rw [show n.factorization P.p = (P.p ^ P.α * P.m ^ 2).factorization P.p from
      congrArg (fun x ↦ x.factorization P.p) P.hn_eq]
    rw [Nat.factorization_mul hpα_ne hm2_ne, add_apply,
      P.hp_prime.factorization_pow, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m, mul_zero, add_zero]
  have hprime_props : ∀ q ∈ n.primeFactors, q.Prime ∧ Odd q ∧ 3 ≤ q := by
    intro q hq
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      rcases hodd with ⟨k, hk⟩
      rcases hq_dvd with ⟨m, hm⟩
      omega
    have hq_odd : Odd q := hq_pr.odd_of_ne_two hq_ne2
    have hq_2 := hq_pr.two_le
    exact ⟨hq_pr, hq_odd, by omega⟩
  have heven_props : ∀ q ∈ n.primeFactors.erase P.p,
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq
    have hq_ne : q ≠ P.p := (Finset.mem_erase.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq).2
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_pos : 1 ≤ n.factorization q :=
      (hq_pr.dvd_iff_one_le_factorization hn_ne).mp (Nat.dvd_of_mem_primeFactors hq_mem)
    have hfact_q : n.factorization q = 2 * P.m.factorization q := by
      rw [show n.factorization q = (P.p ^ P.α * P.m ^ 2).factorization q from
        congrArg (fun x ↦ x.factorization q) P.hn_eq]
      rw [Nat.factorization_mul hpα_ne hm2_ne, add_apply,
        P.hp_prime.factorization_pow, Finsupp.single_eq_of_ne hq_ne, zero_add,
        Nat.factorization_pow, smul_apply, smul_eq_mul]
    exact ⟨⟨P.m.factorization q, by omega⟩, by omega⟩
  have hphi_mem : ∀ q ∈ n.primeFactors, n.factorization q = 2 →
      ∀ r : ℕ, r.Prime → r ∣ q ^ 2 + q + 1 → r ∈ n.primeFactors := by
    intro q hq hfq r hr hr_dvd
    have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hσ_dvd : σ 1 (q ^ 2) ∣ 2 * n := by
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
      rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne, ← hfq]
      exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hq
    rw [sigma_one_sq hq_pr] at hσ_dvd
    have hr_2n : r ∣ 2 * n := dvd_trans hr_dvd hσ_dvd
    have hr_ne2 : r ≠ 2 := by
      intro h2
      rw [h2] at hr_dvd
      rcases phi3_odd q with ⟨k, hk⟩
      rcases hr_dvd with ⟨m, hm⟩
      omega
    have hr_n : r ∣ n := (hr.dvd_mul.mp hr_2n).resolve_left fun h ↦
      hr_ne2 ((Nat.prime_two.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
    exact (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨hr, hr_n⟩
  exact ⟨hp_mem, hp_fact, hα_pos, hprime_props, heven_props, hphi_mem⟩

private theorem card_le_two_of_triple {s : Finset ℕ}
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x = y ∨ x = z ∨ y = z) : s.card ≤ 2 := by
  by_contra hgt
  have hpos : 0 < s.card := by omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hpos1 : 0 < (s.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos1
  have hy_s : y ∈ s := (Finset.mem_erase.mp hy).2
  have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
  have hpos2 : 0 < ((s.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos2
  have hz_y : z ≠ y := (Finset.mem_erase.mp hz).1
  have hz_x : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
  have hz_s : z ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
  rcases h x hx y hy_s z hz_s with h1 | h2 | h3
  · exact hyx h1.symm
  · exact hz_x h2.symm
  · exact hz_y h3.symm

/-! ### Part 2 — Exact Integer LP Closure Lemmas (Primal = Dual Certificates) -/

private theorem lp_not_three_dvd_178_57
    (tA4 tA6 tB4 tB6 t24 t26 s1 s2 s3 s4 EA EB ET2 α d1 om Om n4 : ℕ)
    (hd1 : d1 = 0 ∨ d1 = 1)
    (hα : 1 ≤ α)
    (hom : om = 1 + (tA4 + tA6) + (tB4 + tB6) + (t24 + t26) + s1 + s2 + s3 + s4)
    (hOm : Om = α + EA + EB + ET2 + 2 * (s1 + s2 + s3 + s4))
    (hn4 : n4 = tA4 + tB4 + t24)
    (hs1 : s1 = (tA4 + tA6) + d1)
    (hs2 : s2 + d1 ≤ (tB4 + tB6) + 1)
    (hEA : 4 * tA4 + 6 * tA6 ≤ EA)
    (hEB : 4 * tB4 + 6 * tB6 ≤ EB)
    (hET2 : 4 * t24 + 6 * t26 ≤ ET2)
    (hQ0 : s2 + s3 ≤ EB + (1 - d1) * α)
    (hQT : s1 + 2 * s2 + 3 * s3 + 4 * s4 ≤ EA + EB + α) :
    178 * om ≤ 57 * Om + 74 * n4 + 185 := by
  have hcomb : 37 * (4 * tA4 + 6 * tA6) + 33 * (4 * tB4 + 6 * tB6) +
      57 * (4 * t24 + 6 * t26) + 20 * (s1 + 2 * s2 + 3 * s3 + 4 * s4) ≤
      37 * EA + 33 * EB + 57 * ET2 + 20 * (EA + EB + α) := by
    linarith only [hEA, hEB, hET2, hQT]
  rcases hd1 with rfl | rfl
  · simp only [Nat.sub_zero, one_mul] at hQ0
    linarith only [hcomb, hs1, hs2, hQ0, hα, hom, hOm, hn4]
  · simp only [Nat.sub_self, zero_mul, add_zero] at hQ0
    linarith only [hcomb, hs1, hs2, hQ0, hα, hom, hOm, hn4]

private theorem lp_not_three_dvd_5_kbig
    (tA tB t2 s1 s2 s3 s4 EA EB ET2 α d1 om Om kBig : ℕ)
    (hd1 : d1 = 0 ∨ d1 = 1)
    (hom : om = 1 + tA + tB + t2 + s1 + s2 + s3 + s4)
    (hOm : Om = α + EA + EB + ET2 + 2 * (s1 + s2 + s3 + s4))
    (hk : kBig = tA + tB + t2)
    (hs1 : s1 = tA + d1)
    (hs2 : s2 + d1 ≤ tB + 1)
    (hQT : s1 + 2 * s2 + 3 * s3 + 4 * s4 ≤ EA + EB + α) :
    5 * om ≤ Om + 7 * kBig + 7 := by
  rcases hd1 with rfl | rfl <;>
    linarith only [hom, hOm, hk, hs1, hs2, hQT]

private theorem lp_three_dvd_11_4_n4
    (s12 s22 s32 s42 s21 s31 s41 aS bS cS aT4 aT6 bT4 bT6 cT4 cT6 t24 t26
      E1T E2T E0T ET2 e3 α d1 d2 d0 om Om n4 : ℕ)
    (hd : (d1 = 0 ∧ d2 = 0 ∧ d0 = 0) ∨ (d1 = 1 ∧ d2 = 0 ∧ d0 = 0) ∨
          (d1 = 0 ∧ d2 = 1 ∧ d0 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d0 = 1))
    (hα : 1 ≤ α)
    (hom : om = 2 + (s12 + s22 + s32 + s42 + s21 + s31 + s41) +
      ((aT4 + aT6) + (bT4 + bT6) + (cT4 + cT6) + (t24 + t26)))
    (hOm : Om = α + e3 + 2 * (s12 + s22 + s32 + s42 + s21 + s31 + s41) +
      E1T + E2T + E0T + ET2)
    (hn4 : n4 = aT4 + bT4 + cT4 + t24)
    (hQ1 : s12 = aS + (aT4 + aT6) + d1)
    (hQ2 : s21 = bS + (bT4 + bT6) + d2)
    (hQS : aS + bS + cS = s21 + s31 + s41)
    (hE1 : 4 * aT4 + 6 * aT6 ≤ E1T)
    (hE2 : 4 * bT4 + 6 * bT6 ≤ E2T)
    (hE0 : 4 * cT4 + 6 * cT6 ≤ E0T)
    (hET2 : 4 * t24 + 6 * t26 ≤ ET2)
    (hF3 : s21 + s31 + s41 ≤ e3)
    (hL2 : s22 + s31 ≤ 2 * (cS + (cT4 + cT6) + d0))
    (hMT : s12 + 2 * s22 + 3 * s32 + 4 * s42 + s21 + 2 * s31 + 3 * s41 ≤
      2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) :
    11 * om ≤ 4 * Om + n4 + 21 := by
  have h22 : 22 * om ≤ 8 * Om + 2 * n4 + 42 := by
    have hcomb1 : 6 * (4 * aT4 + 6 * aT6) + 6 * (4 * bT4 + 6 * bT6) +
        6 * (4 * cT4 + 6 * cT6) + 5 * (4 * t24 + 6 * t26) + 8 * (s21 + s31 + s41) ≤
        6 * E1T + 6 * E2T + 6 * E0T + 5 * ET2 + 8 * e3 := by
      linarith only [hE1, hE2, hE0, hET2, hF3]
    have hcomb2 : 2 * (s22 + s31) +
        2 * (s12 + 2 * s22 + 3 * s32 + 4 * s42 + s21 + 2 * s31 + 3 * s41) ≤
        2 * (2 * (cS + (cT4 + cT6) + d0)) +
        2 * (2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) := by
      linarith only [hL2, hMT]
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linarith only [hcomb1, hcomb2, hQ1, hQ2, hQS, hom, hOm, hn4, hα]
  omega

private theorem lp_three_dvd_9_kbig
    (s12 s22 s32 s42 s21 s31 s41 aS bS cS aT bT cT t2
      E1T E2T E0T ET2 e3 α d1 d2 d0 om EBig kBig : ℕ)
    (hd : (d1 = 0 ∧ d2 = 0 ∧ d0 = 0) ∨ (d1 = 1 ∧ d2 = 0 ∧ d0 = 0) ∨
          (d1 = 0 ∧ d2 = 1 ∧ d0 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d0 = 1))
    (hα : 1 ≤ α)
    (hom : om = 2 + (s12 + s22 + s32 + s42 + s21 + s31 + s41) + (aT + bT + cT + t2))
    (hEBig : EBig = E1T + E2T + E0T + ET2)
    (hk : kBig = aT + bT + cT + t2)
    (hQ1 : s12 = aS + aT + d1)
    (hQ2 : s21 = bS + bT + d2)
    (hQS : aS + bS + cS = s21 + s31 + s41)
    (hE1 : 4 * aT ≤ E1T)
    (hE2 : 4 * bT ≤ E2T)
    (hE0 : 4 * cT ≤ E0T)
    (hET2 : 4 * t2 ≤ ET2)
    (hF3 : s21 + s31 + s41 ≤ e3)
    (hL2 : s22 + s31 ≤ 2 * (cS + cT + d0))
    (hMT : s12 + 2 * s22 + 3 * s32 + 4 * s42 + s21 + 2 * s31 + 3 * s41 ≤
      2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) :
    9 * om ≤ 12 * e3 + 5 * EBig + 5 * α + 7 * kBig + 22 := by
  have h18 : 18 * om ≤ 24 * e3 + 10 * EBig + 10 * α + 14 * kBig + 44 := by
    have hcomb1 : 4 * (4 * aT) + 4 * (4 * bT) + 4 * (4 * cT) + 4 * t2 +
        24 * (s21 + s31 + s41) ≤
        4 * E1T + 4 * E2T + 4 * E0T + ET2 + 24 * e3 := by
      linarith only [hE1, hE2, hE0, hET2, hF3]
    have hcomb2 : 6 * (s22 + s31) +
        6 * (s12 + 2 * s22 + 3 * s32 + 4 * s42 + s21 + 2 * s31 + 3 * s41) ≤
        6 * (2 * (cS + cT + d0)) +
        6 * (2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) := by
      linarith only [hL2, hMT]
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linarith only [hcomb1, hcomb2, hQ1, hQ2, hQS, hom, hEBig, hk, hα]
  omega

/-! ### Part 3 — Case `¬ (3 ∣ n)`: `178/57` (`n₄`) and `5.00` (`k_big`) Bounds -/

private structure NotThreeDvdLPData (n : ℕ) where
  tA4 : ℕ
  tA6 : ℕ
  tB4 : ℕ
  tB6 : ℕ
  t24 : ℕ
  t26 : ℕ
  s1 : ℕ
  s2 : ℕ
  s3 : ℕ
  s4 : ℕ
  EA : ℕ
  EB : ℕ
  ET2 : ℕ
  α : ℕ
  d1 : ℕ
  hd1 : d1 = 0 ∨ d1 = 1
  hα : 1 ≤ α
  hom : n.primeFactors.card =
    1 + (tA4 + tA6) + (tB4 + tB6) + (t24 + t26) + s1 + s2 + s3 + s4
  hOm : (∑ q ∈ n.primeFactors, n.factorization q) =
    α + EA + EB + ET2 + 2 * (s1 + s2 + s3 + s4)
  hn4 : (n.primeFactors.filter fun q ↦ n.factorization q = 4).card = tA4 + tB4 + t24
  hkBig : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card =
    (tA4 + tA6) + (tB4 + tB6) + (t24 + t26)
  hs1 : s1 = (tA4 + tA6) + d1
  hs2 : s2 + d1 ≤ (tB4 + tB6) + 1
  hEA : 4 * tA4 + 6 * tA6 ≤ EA
  hEB : 4 * tB4 + 6 * tB6 ≤ EB
  hET2 : 4 * t24 + 6 * t26 ≤ ET2
  hQ0 : s2 + s3 ≤ EB + (1 - d1) * α
  hQT : s1 + 2 * s2 + 3 * s3 + 4 * s4 ≤ EA + EB + α

private theorem build_not_three_dvd_lp_data
    (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n) (h3 : ¬ 3 ∣ n) :
    Nonempty (NotThreeDvdLPData n) := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hn
  have hn_pos : 0 < n := hn.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp_mem, hp_fact, hα_pos, hpr, heven, hphi_mem⟩ :=
    odd_perfect_basic_props hodd hn P
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hmod_ne0 : ∀ q ∈ n.primeFactors, q % 3 = 1 ∨ q % 3 = 2 := by
    intro q hq
    have hq_pr := (hpr q hq).1
    have hq_ne3 : q ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have hq_ndvd3 : ¬ (3 ∣ q) := fun h ↦
      hq_ne3 ((hq_pr.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    omega
  have hp_mod3 : P.p % 3 = 1 := by
    rcases hmod_ne0 P.p hp_mem with h1 | h2
    · exact h1
    · exfalso
      have hdiv : 3 ∣ σ 1 (P.p ^ P.α) :=
        dvd_trans (by omega : 3 ∣ P.p + 1)
          (one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd)
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hn
      have hσ_dvd : σ 1 (P.p ^ P.α) ∣ 2 * n := by
        rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne, ← hp_fact]
        exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hp_mem
      exact h3 ((Nat.prime_three.dvd_mul.mp (dvd_trans hdiv hσ_dvd)).resolve_left (by decide))
  set F := n.primeFactors.erase P.p
  set Q := n.primeFactors.filter (fun q ↦ q % 3 = 1)
  set S := F.filter (fun q ↦ n.factorization q = 2)
  set S1 := S.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 1)
  set S2 := S.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 2)
  set S3 := S.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 3)
  set S4 := S.filter (fun q ↦ 4 ≤ bigOmega (q ^ 2 + q + 1))
  have hS_mod : ∀ q ∈ S, q % 3 = 2 ∧ 5 ≤ q := by
    intro q hq
    have hq_F : q ∈ F := (Finset.mem_filter.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_F).2
    have hfq : n.factorization q = 2 := (Finset.mem_filter.mp hq).2
    have hq_3 := (hpr q hq_mem).2.2
    rcases hmod_ne0 q hq_mem with h1 | h2
    · exfalso
      have h3dvd : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr h1
      exact h3 (Nat.dvd_of_mem_primeFactors (hphi_mem q hq_mem hfq 3 Nat.prime_three h3dvd))
    · exact ⟨h2, by omega⟩
  have hS_phi_sub : ∀ q ∈ S, (q ^ 2 + q + 1).primeFactors ⊆ Q := by
    intro q hq r hr
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    have hfq : n.factorization q = 2 := (Finset.mem_filter.mp hq).2
    have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd : r ∣ q ^ 2 + q + 1 := Nat.dvd_of_mem_primeFactors hr
    have hr_mem : r ∈ n.primeFactors := hphi_mem q hq_mem hfq r hr_pr hr_dvd
    have hr_ne3 : r ≠ 3 := fun h ↦ h3 (h ▸ Nat.dvd_of_mem_primeFactors hr_mem)
    exact Finset.mem_filter.mpr ⟨hr_mem, (phi3_prime_factor_mod_three hr_pr hr_dvd).resolve_left hr_ne3⟩
  set Q1 := S1.image (fun q ↦ q ^ 2 + q + 1)
  have hQ1_sub : Q1 ⊆ Q := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hpr_phi : (q ^ 2 + q + 1).Prime :=
      prime_of_bigOmega_eq_one (by positivity) (Finset.mem_filter.mp hq).2
    exact hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr ⟨hpr_phi, dvd_refl _⟩)
  have hQ1_isQ1 : ∀ r ∈ Q1, IsQ1Prime r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    have hpr_phi : (q ^ 2 + q + 1).Prime :=
      prime_of_bigOmega_eq_one (by positivity) (Finset.mem_filter.mp hq).2
    exact ⟨hpr_phi, q, (hpr q hq_mem).1, (hS_mod q hq_S).2, (hS_mod q hq_S).1, rfl⟩
  have hQ1_card : Q1.card = S1.card :=
    Finset.card_image_of_injective S1 (fun _ _ h ↦ phi3_inj h)
  set Q0 := Q \ Q1
  set TA := Q1.erase P.p
  set TB := Q0.erase P.p
  set T2 := F.filter (fun q ↦ q % 3 = 2 ∧ n.factorization q ≠ 2)
  set d1 : ℕ := if P.p ∈ Q1 then 1 else 0
  have hd1 : d1 = 0 ∨ d1 = 1 := by dsimp only [d1]; split_ifs <;> omega
  have hp_in_Q : P.p ∈ Q := Finset.mem_filter.mpr ⟨hp_mem, hp_mod3⟩
  have hQ1_eq_d1 : S1.card = TA.card + d1 := by
    rw [← hQ1_card]
    dsimp only [TA, d1]
    split_ifs with h
    · have := Finset.card_erase_add_one h; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  have hQ0_card : Q0.card = TB.card + (1 - d1) := by
    dsimp only [TB, Q0, d1]
    split_ifs with h
    · have hnot : P.p ∉ Q \ Q1 := fun hm ↦ (Finset.mem_sdiff.mp hm).2 h
      rw [Finset.erase_eq_of_notMem hnot]; omega
    · have hmem : P.p ∈ Q \ Q1 := Finset.mem_sdiff.mpr ⟨hp_in_Q, h⟩
      have := Finset.card_erase_add_one hmem; omega
  let f2 : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1) / (q ^ 2 + q + 1).minFac
  have hf2_props : ∀ q ∈ S2, ∃ d : ℕ, d.Prime ∧ (f2 q).Prime ∧ d < f2 q ∧
      q ^ 2 + q + 1 = f2 q * d ∧ f2 q ∈ Q0 := by
    intro q hq
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    obtain ⟨d, c, hd, hc, hle, hcd⟩ :=
      exists_mul_of_bigOmega_eq_two (by positivity) (Finset.mem_filter.mp hq).2
    have hlt : d < c := by
      rcases lt_or_eq_of_le hle with h | rfl
      · exact h
      · exact absurd (by rw [hcd, sq]) (phi3_not_sq (by have := (hpr q hq_mem).2.2; omega))
    have hmf := minFac_mul_of_le hd hc hle
    have hf2_eq : f2 q = c := by dsimp only [f2]; rw [hcd]; exact hmf.2
    rw [hf2_eq]
    have hc_in_Q : c ∈ Q :=
      hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr ⟨hc, ⟨d, hcd⟩⟩)
    have hc_not_Q1 : c ∉ Q1 := fun hc1 ↦
      lemma_3_4 (hpr q hq_mem).1 (hpr q hq_mem).2.1 (hS_mod q hq_S).1 hc hd hlt hcd (hQ1_isQ1 c hc1)
    exact ⟨d, hd, hc, hlt, hcd, Finset.mem_sdiff.mpr ⟨hc_in_Q, hc_not_Q1⟩⟩
  have hS2_le_Q0 : S2.card ≤ Q0.card := by
    refine Finset.card_le_card_of_injOn f2 (fun q hq ↦ (hf2_props q hq).choose_spec.2.2.2.2) ?_
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨d₁, hd₁, hc₁, hlt₁, hcd₁, _⟩ := hf2_props q₁ hq₁
    obtain ⟨d₂, hd₂, _, hlt₂, hcd₂, _⟩ := hf2_props q₂ hq₂
    rw [← heq] at hlt₂ hcd₂
    have hq₁_S : q₁ ∈ S := (Finset.mem_filter.mp hq₁).1
    have hq₂_S : q₂ ∈ S := (Finset.mem_filter.mp hq₂).1
    have hq₁_m : q₁ ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₁_S).1).2
    have hq₂_m : q₂ ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq₂_S).1).2
    exact lemma_3_5 (hpr q₁ hq₁_m).1 (hpr q₂ hq₂_m).1 (hpr q₁ hq₁_m).2.1 (hpr q₂ hq₂_m).2.1
      (hS_mod q₁ hq₁_S).1 (hS_mod q₂ hq₂_S).1 hc₁ hd₁ hd₂ hlt₁ hlt₂ hcd₁ hcd₂
  have hs2_ineq : S2.card + d1 ≤ TB.card + 1 := by omega
  have hS2_Q0_flux : ∀ q ∈ S2, 1 ≤ ∑ r ∈ Q0, (σ 1 (q ^ n.factorization q)).factorization r := by
    intro q hq
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_m : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    rw [(Finset.mem_filter.mp hq_S).2, sigma_one_sq (hpr q hq_m).1]
    obtain ⟨d, _, hc, _, hcd, hcQ0⟩ := hf2_props q hq
    exact one_le_sum_factorization_of_dvd (by positivity) hc hcQ0 ⟨d, hcd⟩
  have hS3_Q0_flux : ∀ q ∈ S3, 1 ≤ ∑ r ∈ Q0, (σ 1 (q ^ n.factorization q)).factorization r := by
    intro q hq
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_m : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    rw [(Finset.mem_filter.mp hq_S).2, sigma_one_sq (hpr q hq_m).1]
    obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hprod⟩ :=
      exists_mul_three_of_bigOmega_eq_three (by positivity) (Finset.mem_filter.mp hq).2
    have h1Q : r₁ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₁, ⟨r₂ * r₃, by linarith⟩⟩)
    have h2Q : r₂ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₂, ⟨r₁ * r₃, by linarith⟩⟩)
    have h3Q : r₃ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₃, ⟨r₁ * r₂, by linarith⟩⟩)
    by_cases h1 : r₁ ∈ Q0
    · exact one_le_sum_factorization_of_dvd (by positivity) hr₁ h1 ⟨r₂ * r₃, by linarith⟩
    · by_cases h2 : r₂ ∈ Q0
      · exact one_le_sum_factorization_of_dvd (by positivity) hr₂ h2 ⟨r₁ * r₃, by linarith⟩
      · by_cases h3' : r₃ ∈ Q0
        · exact one_le_sum_factorization_of_dvd (by positivity) hr₃ h3' ⟨r₁ * r₂, by linarith⟩
        · exfalso
          have hr1_Q1 : r₁ ∈ Q1 := by by_contra hnt; exact h1 (Finset.mem_sdiff.mpr ⟨h1Q, hnt⟩)
          have hr2_Q1 : r₂ ∈ Q1 := by by_contra hnt; exact h2 (Finset.mem_sdiff.mpr ⟨h2Q, hnt⟩)
          have hr3_Q1 : r₃ ∈ Q1 := by by_contra hnt; exact h3' (Finset.mem_sdiff.mpr ⟨h3Q, hnt⟩)
          exact no_phi3_eq_prod_three_Q111_Q112_Q222
            (Or.inl ⟨hQ1_isQ1 r₁ hr1_Q1, hQ1_isQ1 r₂ hr2_Q1, hQ1_isQ1 r₃ hr3_Q1⟩) hprod
  have hS_part4 := filter_partition_four S (fun q ↦ bigOmega (q ^ 2 + q + 1))
    fun q hq ↦ bigOmega_ge_one_of_gt_one (by have := (hS_mod q hq).2; nlinarith)
  have hS_card : S.card = S1.card + S2.card + S3.card + S4.card := hS_part4.1
  have hQ0_sum_exp : ∑ r ∈ Q0, n.factorization r = (∑ r ∈ TB, n.factorization r) + (1 - d1) * P.α := by
    dsimp only [TB, Q0, d1]
    split_ifs with h
    · have hnot : P.p ∉ Q \ Q1 := fun hm ↦ (Finset.mem_sdiff.mp hm).2 h
      rw [Finset.erase_eq_of_notMem hnot]; simp
    · have hmem : P.p ∈ Q \ Q1 := Finset.mem_sdiff.mpr ⟨hp_in_Q, h⟩
      rw [← Finset.add_sum_erase _ _ hmem, hp_fact]; omega
  have hQ1_sum_exp : ∑ r ∈ Q1, n.factorization r = (∑ r ∈ TA, n.factorization r) + d1 * P.α := by
    dsimp only [TA, d1]
    split_ifs with h
    · rw [← Finset.add_sum_erase _ _ h, hp_fact]; omega
    · rw [Finset.erase_eq_of_notMem h]; simp
  have hQ_sum_exp : ∑ r ∈ Q, n.factorization r =
      (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) + P.α := by
    have hdisj : Disjoint Q1 Q0 := Finset.disjoint_sdiff
    have hunion : Q1 ∪ Q0 = Q := Finset.union_sdiff_of_subset hQ1_sub
    rw [← hunion, Finset.sum_union hdisj, hQ1_sum_exp, hQ0_sum_exp]
    rcases hd1 with h | h <;> rw [h] <;> omega
  have hS_disj23 : Disjoint S2 S3 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hflux_Q0 : S2.card + S3.card ≤ (∑ r ∈ TB, n.factorization r) + (1 - d1) * P.α := by
    rw [← hQ0_sum_exp]
    have hsubA : S2 ∪ S3 ⊆ n.primeFactors := fun q hq ↦ by
      rcases Finset.mem_union.mp hq with h | h
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
      · exact (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2
    have hsubB : Q0 ⊆ n.primeFactors := fun r hr ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
    calc S2.card + S3.card = (S2 ∪ S3).card := (Finset.card_union_of_disjoint hS_disj23).symm
      _ = ∑ _q ∈ S2 ∪ S3, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ S2 ∪ S3, ∑ r ∈ Q0, (σ 1 (q ^ n.factorization q)).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rcases Finset.mem_union.mp hq with h | h
        · exact hS2_Q0_flux q h
        · exact hS3_Q0_flux q h
      _ ≤ ∑ r ∈ Q0, n.factorization r := sigma_valuation_flux hodd hn hsubA hsubB
  have hflux_QT : S1.card + 2 * S2.card + 3 * S3.card + 4 * S4.card ≤
      (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) + P.α := by
    rw [← hQ_sum_exp]
    have hS_sub : S ⊆ n.primeFactors := fun q hq ↦
      (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2
    have hQ_sub : Q ⊆ n.primeFactors := Finset.filter_subset _ _
    have hsum_eq : ∀ q ∈ S,
        ∑ r ∈ Q, (σ 1 (q ^ n.factorization q)).factorization r = bigOmega (q ^ 2 + q + 1) := by
      intro q hq
      have hq_m : q ∈ n.primeFactors := hS_sub hq
      rw [(Finset.mem_filter.mp hq).2, sigma_one_sq (hpr q hq_m).1]
      exact sum_factorization_eq_bigOmega_of_subset (by positivity) (hS_phi_sub q hq)
    calc S1.card + 2 * S2.card + 3 * S3.card + 4 * S4.card
        ≤ ∑ q ∈ S, bigOmega (q ^ 2 + q + 1) := hS_part4.2
      _ = ∑ q ∈ S, ∑ r ∈ Q, (σ 1 (q ^ n.factorization q)).factorization r :=
          Finset.sum_congr rfl fun q hq ↦ (hsum_eq q hq).symm
      _ ≤ ∑ r ∈ Q, n.factorization r := sigma_valuation_flux hodd hn hS_sub hQ_sub
  have hTA_sub_F : TA ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).1⟩
  have hTB_sub_F : TB ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).1⟩
  have hTA_ev4 : ∀ r ∈ TA, Even (n.factorization r) ∧ 4 ≤ n.factorization r := by
    intro r hr
    have hr_F := hTA_sub_F hr
    have hr_mod := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).2
    have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
      have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
    obtain ⟨⟨k, hk⟩, hge2⟩ := heven r hr_F
    exact ⟨⟨k, hk⟩, by omega⟩
  have hTB_ev4 : ∀ r ∈ TB, Even (n.factorization r) ∧ 4 ≤ n.factorization r := by
    intro r hr
    have hr_F := hTB_sub_F hr
    have hr_mod := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).2
    have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
      have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
    obtain ⟨⟨k, hk⟩, hge2⟩ := heven r hr_F
    exact ⟨⟨k, hk⟩, by omega⟩
  have hT2_ev4 : ∀ r ∈ T2, Even (n.factorization r) ∧ 4 ≤ n.factorization r := by
    intro r hr
    have hr_F := (Finset.mem_filter.mp hr).1
    have hne2 := (Finset.mem_filter.mp hr).2.2
    obtain ⟨⟨k, hk⟩, hge2⟩ := heven r hr_F
    exact ⟨⟨k, hk⟩, by omega⟩
  have hTA_sp := split_ge4_four_ge6 TA n.factorization hTA_ev4
  have hTB_sp := split_ge4_four_ge6 TB n.factorization hTB_ev4
  have hT2_sp := split_ge4_four_ge6 T2 n.factorization hT2_ev4
  have hd_AB : Disjoint TA TB := Finset.disjoint_left.mpr fun r h1 h2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_erase.mp h2).2).2 (Finset.mem_erase.mp h1).2
  have hd_A2 : Disjoint TA T2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp h1).2)).2
    have m2 := (Finset.mem_filter.mp h2).2.1; omega
  have hd_B2 : Disjoint TB T2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1).2).1).2
    have m2 := (Finset.mem_filter.mp h2).2.1; omega
  have hd_AS : Disjoint TA S := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp h1).2)).2
    have m2 := (hS_mod r h2).1; omega
  have hd_BS : Disjoint TB S := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp h1).2).1).2
    have m2 := (hS_mod r h2).1; omega
  have hd_2S : Disjoint T2 S := Finset.disjoint_left.mpr fun r h1 h2 ↦
    (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2
  have hF_part : F = TA ∪ TB ∪ T2 ∪ S := by
    ext r
    simp only [Finset.mem_union]
    constructor
    · intro hr
      have hr_ne := (Finset.mem_erase.mp hr).1
      have hr_m := (Finset.mem_erase.mp hr).2
      rcases hmod_ne0 r hr_m with h1 | h2
      · have hrQ : r ∈ Q := Finset.mem_filter.mpr ⟨hr_m, h1⟩
        by_cases hq1 : r ∈ Q1
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_erase.mpr ⟨hr_ne, hq1⟩)))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_sdiff.mpr ⟨hrQ, hq1⟩⟩)))
      · by_cases hfe : n.factorization r = 2
        · exact Or.inr (Finset.mem_filter.mpr ⟨hr, hfe⟩)
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hr, h2, hfe⟩))
    · rintro (((h | h) | h) | h)
      · exact hTA_sub_F h
      · exact hTB_sub_F h
      · exact (Finset.mem_filter.mp h).1
      · exact (Finset.mem_filter.mp h).1
  have hT_eq_kBig : TA ∪ TB ∪ T2 =
      n.primeFactors.filter (fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((h | h) | h)
      · exact ⟨(Finset.mem_erase.mp (hTA_sub_F h)).2, hTA_ev4 r h⟩
      · exact ⟨(Finset.mem_erase.mp (hTB_sub_F h)).2, hTB_ev4 r h⟩
      · exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2, hT2_ev4 r h⟩
    · rintro ⟨hr_m, hrev, hr4⟩
      have hr_ne : r ≠ P.p := by
        intro heq
        rw [heq, hp_fact] at hrev
        exact (Nat.not_even_iff_odd.mpr hα_odd) hrev
      have hr_F : r ∈ F := Finset.mem_erase.mpr ⟨hr_ne, hr_m⟩
      rw [hF_part] at hr_F
      rcases Finset.mem_union.mp hr_F with hT | hS
      · exact Finset.mem_union.mp hT |>.imp (Finset.mem_union.mp) id
      · have := (Finset.mem_filter.mp hS).2; omega
  have hkBig_eq : (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card =
      TA.card + TB.card + T2.card := by
    rw [← hT_eq_kBig, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_A2, hd_B2⟩),
      Finset.card_union_of_disjoint hd_AB]
  have hn4_set : n.primeFactors.filter (fun q ↦ n.factorization q = 4) =
      (TA.filter fun q ↦ n.factorization q = 4) ∪
      (TB.filter fun q ↦ n.factorization q = 4) ∪
      (T2.filter fun q ↦ n.factorization q = 4) := by
    have hsub : n.primeFactors.filter (fun q ↦ n.factorization q = 4) =
        (TA ∪ TB ∪ T2).filter (fun q ↦ n.factorization q = 4) := by
      rw [hT_eq_kBig]
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqm, hq4⟩
        exact ⟨⟨hqm, ⟨2, by omega⟩, by omega⟩, hq4⟩
      · rintro ⟨⟨hqm, _⟩, hq4⟩
        exact ⟨hqm, hq4⟩
    rw [hsub, Finset.filter_union, Finset.filter_union]
  have hn4_eq : (n.primeFactors.filter fun q ↦ n.factorization q = 4).card =
      (TA.filter fun q ↦ n.factorization q = 4).card +
      (TB.filter fun q ↦ n.factorization q = 4).card +
      (T2.filter fun q ↦ n.factorization q = 4).card := by
    rw [hn4_set, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd_AB
    · exact Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd_A2,
         Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd_B2⟩
  have hF_card : F.card = TA.card + TB.card + T2.card + S.card := by
    rw [hF_part, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint hd_AB]
    · exact Finset.disjoint_union_left.mpr ⟨hd_A2, hd_B2⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_AS, hd_BS⟩, hd_2S⟩
  have hS_sum : ∑ r ∈ S, n.factorization r = 2 * S.card := by
    calc ∑ r ∈ S, n.factorization r = ∑ _r ∈ S, 2 :=
          Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp hr).2
      _ = 2 * S.card := by simp [mul_comm]
  have hF_sum : ∑ r ∈ F, n.factorization r =
      (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) +
      (∑ r ∈ T2, n.factorization r) + 2 * S.card := by
    rw [hF_part, Finset.sum_union, Finset.sum_union, Finset.sum_union hd_AB, hS_sum]
    · exact Finset.disjoint_union_left.mpr ⟨hd_A2, hd_B2⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_AS, hd_BS⟩, hd_2S⟩
  have hom : n.primeFactors.card =
      1 + ((TA.filter fun q ↦ n.factorization q = 4).card + (TA.filter fun q ↦ 6 ≤ n.factorization q).card) +
      ((TB.filter fun q ↦ n.factorization q = 4).card + (TB.filter fun q ↦ 6 ≤ n.factorization q).card) +
      ((T2.filter fun q ↦ n.factorization q = 4).card + (T2.filter fun q ↦ 6 ≤ n.factorization q).card) +
      S1.card + S2.card + S3.card + S4.card := by
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp only [F] at hF_card
    omega
  have hOm : (∑ q ∈ n.primeFactors, n.factorization q) =
      P.α + (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) +
      (∑ r ∈ T2, n.factorization r) + 2 * (S1.card + S2.card + S3.card + S4.card) := by
    rw [← Finset.add_sum_erase _ _ hp_mem, hp_fact]
    dsimp only [F] at hF_sum
    omega
  exact ⟨{
    tA4 := (TA.filter fun q ↦ n.factorization q = 4).card
    tA6 := (TA.filter fun q ↦ 6 ≤ n.factorization q).card
    tB4 := (TB.filter fun q ↦ n.factorization q = 4).card
    tB6 := (TB.filter fun q ↦ 6 ≤ n.factorization q).card
    t24 := (T2.filter fun q ↦ n.factorization q = 4).card
    t26 := (T2.filter fun q ↦ 6 ≤ n.factorization q).card
    s1 := S1.card
    s2 := S2.card
    s3 := S3.card
    s4 := S4.card
    EA := ∑ r ∈ TA, n.factorization r
    EB := ∑ r ∈ TB, n.factorization r
    ET2 := ∑ r ∈ T2, n.factorization r
    α := P.α
    d1 := d1
    hd1 := hd1
    hα := hα_pos
    hom := hom
    hOm := hOm
    hn4 := hn4_eq
    hkBig := by omega
    hs1 := by omega
    hs2 := by omega
    hEA := hTA_sp.2
    hEB := hTB_sp.2
    hET2 := hT2_sp.2
    hQ0 := hflux_Q0
    hQT := hflux_QT
  }⟩

/-- `3 ∤ n`: crosses `3.00` to exact `178/57 = 3.122807` when `n₄ = 0`. -/
theorem odd_perfect_not_three_dvd_bigOmega_ge_178_57 (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) :
    178 * n.primeFactors.card ≤
      57 * (∑ q ∈ n.primeFactors, n.factorization q) +
        74 * (n.primeFactors.filter fun q ↦ n.factorization q = 4).card + 185 := by
  obtain ⟨D⟩ := build_not_three_dvd_lp_data n hn hodd h3
  exact lp_not_three_dvd_178_57 D.tA4 D.tA6 D.tB4 D.tB6 D.t24 D.t26
    D.s1 D.s2 D.s3 D.s4 D.EA D.EB D.ET2 D.α D.d1
    n.primeFactors.card (∑ q ∈ n.primeFactors, n.factorization q)
    (n.primeFactors.filter fun q ↦ n.factorization q = 4).card
    D.hd1 D.hα D.hom D.hOm D.hn4 D.hs1 D.hs2 D.hEA D.hEB D.hET2 D.hQ0 D.hQT

/-- `3 ∤ n`: crosses `5.00` for `k`-restrained OPNs. -/
theorem odd_perfect_not_three_dvd_bigOmega_ge_5_kbig (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (h3 : ¬ 3 ∣ n) :
    5 * n.primeFactors.card ≤
      (∑ q ∈ n.primeFactors, n.factorization q) +
        7 * (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card + 7 := by
  obtain ⟨D⟩ := build_not_three_dvd_lp_data n hn hodd h3
  exact lp_not_three_dvd_5_kbig (D.tA4 + D.tA6) (D.tB4 + D.tB6) (D.t24 + D.t26)
    D.s1 D.s2 D.s3 D.s4 D.EA D.EB D.ET2 D.α D.d1
    n.primeFactors.card (∑ q ∈ n.primeFactors, n.factorization q)
    (n.primeFactors.filter fun q ↦ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card
    D.hd1 D.hom D.hOm D.hkBig D.hs1 D.hs2 D.hQT

/-! ### Part 4 — Case `3 ∣ n`: Linking Bound `(L2)`, `9 * ω`, and Universal `11/4` -/

/-- Linking map `ℓ : S_{2,2} ∪ S_{3,1} → Q₀`. -/
private def linkMap (Q2 : Finset ℕ) (p : ℕ) : ℕ :=
  let m := p ^ 2 + p + 1
  if p % 3 = 2 then
    let d := m.minFac
    let c := m / d
    if c ∈ Q2 then d else c
  else
    let m' := m / 3
    m' / m'.minFac

/-- Linking bound `(L2)`: `S22.card + S31.card ≤ 2 * Q0.card` via fiber cardinality `≤ 2`. -/
private theorem s22_s31_card_le_two_Q0 {Q Q1 Q2 Q0 S22 S31 : Finset ℕ}
    (hQ0 : Q0 = Q \ (Q1 ∪ Q2))
    (hQ_pr : ∀ r ∈ Q, r.Prime)
    (hQ1_is : ∀ r ∈ Q1, IsQ1Prime r) (hQ2_is : ∀ r ∈ Q2, IsQ2Prime r)
    (hS22_pr : ∀ v ∈ S22, v.Prime ∧ Odd v ∧ 5 ≤ v ∧ v % 3 = 2 ∧ bigOmega (v ^ 2 + v + 1) = 2 ∧
      ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ v ^ 2 + v + 1 → r ∈ Q)
    (hS31_pr : ∀ a ∈ S31, a.Prime ∧ Odd a ∧ 5 ≤ a ∧ a % 3 = 1 ∧ bigOmega (a ^ 2 + a + 1) = 3 ∧
      ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ a ^ 2 + a + 1 → r ∈ Q) :
    S22.card + S31.card ≤ 2 * Q0.card := by
  set ℓ := linkMap Q2
  set L := S22 ∪ S31
  have hdisj : Disjoint S22 S31 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have m1 := (hS22_pr p h1).2.2.2.1
    have m2 := (hS31_pr p h2).2.2.2.1
    omega
  have hQ0_of : ∀ {r : ℕ}, r ∈ Q → ¬ IsQ1Prime r → ¬ IsQ2Prime r → r ∈ Q0 := by
    intro r hrQ h1 h2
    rw [hQ0]
    exact Finset.mem_sdiff.mpr ⟨hrQ, fun hm ↦ by
      rcases Finset.mem_union.mp hm with ha | hb
      · exact h1 (hQ1_is r ha)
      · exact h2 (hQ2_is r hb)⟩
  have hS22_up : ∀ v ∈ S22,
      let d := (v ^ 2 + v + 1).minFac
      let c := (v ^ 2 + v + 1) / d
      d.Prime ∧ c.Prime ∧ d < c ∧ v ^ 2 + v + 1 = c * d ∧ c ∈ Q ∧ d ∈ Q ∧
      (c ∈ Q2 → ℓ v = d ∧ d ∈ Q0) ∧ (c ∉ Q2 → ℓ v = c ∧ c ∈ Q0) := by
    intro v hv
    obtain ⟨hv_p, hv_o, hv5, hv3, hbo2, hphiQ⟩ := hS22_pr v hv
    obtain ⟨d, c, hd, hc, hle, hcd⟩ := exists_mul_of_bigOmega_eq_two (by positivity) hbo2
    have hlt : d < c := by
      rcases lt_or_eq_of_le hle with h | rfl
      · exact h
      · exact absurd (by rw [hcd, sq]) (phi3_not_sq (by omega))
    have hmf := minFac_mul_of_le hd hc hle
    have hd_eq : (v ^ 2 + v + 1).minFac = d := by rw [hcd]; exact hmf.1
    have hc_eq : (v ^ 2 + v + 1) / d = c := by rw [← hd_eq, hcd]; exact hmf.2
    dsimp only []
    rw [hd_eq, hc_eq]
    have hndvd3 : ¬ (3 ∣ v ^ 2 + v + 1) := fun h ↦ by have := (three_dvd_phi3_iff v).mp h; omega
    have hcQ : c ∈ Q := hphiQ c hc (fun h ↦ hndvd3 ⟨d, by rw [hcd, h]⟩) ⟨d, hcd⟩
    have hdQ : d ∈ Q := hphiQ d hd (fun h ↦ hndvd3 ⟨c, by rw [hcd, h, mul_comm]⟩) ⟨c, by linarith⟩
    refine ⟨hd, hc, hlt, hcd, hcQ, hdQ, ?_, ?_⟩
    · intro hcQ2
      have hℓv : ℓ v = d := by
        dsimp only [ℓ, linkMap]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv3 h), hd_eq, hc_eq,
          ite_eq_left_iff.mpr (fun h ↦ absurd hcQ2 h)]
      have hnot := (swap_exact_and_isolation hv_p hv_o hv3 hc hd hlt hcd (hQ2_is c hcQ2)).1
      exact ⟨hℓv, hQ0_of hdQ hnot.1 hnot.2⟩
    · intro hc_nQ2
      have hℓv : ℓ v = c := by
        dsimp only [ℓ, linkMap]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hv3 h), hd_eq, hc_eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hc_nQ2)]
      have hc_nQ1 := lemma_3_4 hv_p hv_o hv3 hc hd hlt hcd
      have hcQ0 : c ∈ Q0 := by
        rw [hQ0]
        exact Finset.mem_sdiff.mpr ⟨hcQ, fun hm ↦ by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact hc_nQ1 (hQ1_is c h1)
          · exact hc_nQ2 h2⟩
      exact ⟨hℓv, hcQ0⟩
  have hS31_up : ∀ a ∈ S31,
      let r := ((a ^ 2 + a + 1) / 3).minFac
      let u := ((a ^ 2 + a + 1) / 3) / r
      r.Prime ∧ u.Prime ∧ r ≤ u ∧ a ^ 2 + a + 1 = 3 * u * r ∧
      u ∈ Q0 ∧ r ∈ Q ∧ ℓ a = u := by
    intro a ha
    obtain ⟨ha_p, ha_o, _, ha3, hbo3, hphiQ⟩ := hS31_pr a ha
    have h3d : 3 ∣ a ^ 2 + a + 1 := (three_dvd_phi3_iff a).mpr ha3
    obtain ⟨r, u, hr, hu, hru, heq⟩ :=
      exists_three_mul_two_of_bigOmega_eq_three (by positivity) h3d hbo3
    have hdiv3 : (a ^ 2 + a + 1) / 3 = u * r := by
      have : a ^ 2 + a + 1 = 3 * (u * r) := by linarith
      rw [this, Nat.mul_div_cancel_left (u * r) (by decide)]
    have hmf := minFac_mul_of_le hr hu hru
    have hr_eq : ((a ^ 2 + a + 1) / 3).minFac = r := by rw [hdiv3]; exact hmf.1
    have hu_eq : (a ^ 2 + a + 1) / 3 / r = u := by rw [← hr_eq, hdiv3]; exact hmf.2
    dsimp only []
    rw [hr_eq, hu_eq]
    have hnot9 := not_nine_dvd_phi3 a
    have huQ : u ∈ Q := hphiQ u hu (fun h ↦ hnot9 ⟨r, by rw [heq, h]⟩) ⟨3 * r, by linarith⟩
    have hrQ : r ∈ Q := hphiQ r hr (fun h ↦ hnot9 ⟨u, by rw [heq, h]; ring⟩) ⟨3 * u, by linarith⟩
    have hnot := s31_max_prime_not_Q12 ha_p ha_o ha3 hu hr hru heq
    have hℓa : ℓ a = u := by
      dsimp only [ℓ, linkMap]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), hr_eq, hu_eq]
    exact ⟨hr, hu, hru, heq, hQ0_of huQ hnot.1 hnot.2, hrQ, hℓa⟩
  have hℓ_maps : ∀ p ∈ L, ℓ p ∈ Q0 := by
    intro p hp
    rcases Finset.mem_union.mp hp with hv | ha
    · have hu := hS22_up p hv
      by_cases hc : (p ^ 2 + p + 1) / (p ^ 2 + p + 1).minFac ∈ Q2
      · rw [(hu.2.2.2.2.2.2.1 hc).1]; exact (hu.2.2.2.2.2.2.1 hc).2
      · rw [(hu.2.2.2.2.2.2.2 hc).1]; exact (hu.2.2.2.2.2.2.2 hc).2
    · have hu := hS31_up p ha
      rw [hu.2.2.2.2.2.2]; exact hu.2.2.2.2.1
  have hlink_of : ∀ {u p q : ℕ}, p ∈ L → q ∈ L → p ≠ q → ℓ p = u → ℓ q = u → LinksNonSwap p u := by
    intro u p q hp hq hpq hlp hlq
    rcases Finset.mem_union.mp hp with hv | ha
    · have hc : (p ^ 2 + p + 1) / (p ^ 2 + p + 1).minFac ∉ Q2 := by
        intro hcQ2
        have uv := hS22_up p hv
        have pv := hS22_pr p hv
        have hu_eq : (p ^ 2 + p + 1).minFac = u := by rw [← (uv.2.2.2.2.2.2.1 hcQ2).1, hlp]
        have hiso := swap_exact_and_isolation pv.1 pv.2.1 pv.2.2.2.1
          uv.2.1 uv.1 uv.2.2.1 uv.2.2.2.1 (hQ2_is _ hcQ2)
        rcases Finset.mem_union.mp hq with hq22 | hq31
        · have uw := hS22_up q hq22
          have pw := hS22_pr q hq22
          by_cases hwc : (q ^ 2 + q + 1) / (q ^ 2 + q + 1).minFac ∈ Q2
          · have hew : (q ^ 2 + q + 1).minFac = (p ^ 2 + p + 1).minFac := by
              rw [← (uw.2.2.2.2.2.2.1 hwc).1, hlq, ← hu_eq]
            exact hpq (hiso.2.1 pw.1 pw.2.1 pw.2.2.2.1 uw.2.1
              (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1) (hQ2_is _ hwc)).symm
          · have hew : (q ^ 2 + q + 1) / (q ^ 2 + q + 1).minFac = (p ^ 2 + p + 1).minFac := by
              rw [← (uw.2.2.2.2.2.2.2 hwc).1, hlq, ← hu_eq]
            exact hiso.2.2.1 pw.1 pw.2.1 pw.2.2.2.1 uw.1 (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1)
        · have uw := hS31_up q hq31
          have pw := hS31_pr q hq31
          have hew : ((q ^ 2 + q + 1) / 3) / ((q ^ 2 + q + 1) / 3).minFac = (p ^ 2 + p + 1).minFac := by
            rw [← uw.2.2.2.2.2.2, hlq, ← hu_eq]
          exact hiso.2.2.2 pw.1 pw.2.1 pw.2.2.2.1 uw.1 (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1)
      have uv := hS22_up p hv
      have pv := hS22_pr p hv
      have heu : (p ^ 2 + p + 1) / (p ^ 2 + p + 1).minFac = u := by
        rw [← (uv.2.2.2.2.2.2.2 hc).1, hlp]
      exact Or.inl ⟨pv.1, pv.2.1, pv.2.2.2.1, (p ^ 2 + p + 1).minFac, uv.1,
        heu ▸ uv.2.2.1, heu ▸ uv.2.2.2.1⟩
    · have ua := hS31_up p ha
      have pa := hS31_pr p ha
      have heu : ((p ^ 2 + p + 1) / 3) / ((p ^ 2 + p + 1) / 3).minFac = u := by
        rw [← ua.2.2.2.2.2.2, hlp]
      exact Or.inr ⟨pa.1, pa.2.1, pa.2.2.2.1, ((p ^ 2 + p + 1) / 3).minFac, ua.1,
        heu ▸ ua.2.2.1, heu ▸ ua.2.2.2.1⟩
  have hfiber : ∀ u ∈ Q0, (L.filter (fun p ↦ ℓ p = u)).card ≤ 2 := by
    intro u huQ0
    have hu_pr : u.Prime := hQ_pr u (Finset.mem_sdiff.mp (hQ0 ▸ huQ0)).1
    refine card_le_two_of_triple fun x hx y hy z hz ↦ ?_
    by_contra hne
    have hxy : x ≠ y := fun h ↦ hne (Or.inl h)
    have hxz : x ≠ z := fun h ↦ hne (Or.inr (Or.inl h))
    have hyz : y ≠ z := fun h ↦ hne (Or.inr (Or.inr h))
    have h1 := hlink_of (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have h2 := hlink_of (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hyz
      (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    have h3 := hlink_of (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hx).1 hxz.symm
      (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hx).2
    exact hne (fiber_card_le_two hu_pr h1 h2 h3)
  rw [← Finset.card_union_of_disjoint hdisj]
  calc L.card = ∑ u ∈ Q0, (L.filter (fun p ↦ ℓ p = u)).card :=
        Finset.card_eq_sum_card_fiberwise hℓ_maps
    _ ≤ ∑ _u ∈ Q0, 2 := Finset.sum_le_sum hfiber
    _ = 2 * Q0.card := by simp [mul_comm]

private theorem phi3_mod2_sum_Q {Q : Finset ℕ} {q : ℕ} (hq3 : q % 3 = 2)
    (hphiQ : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ q ^ 2 + q + 1 → r ∈ Q) :
    ∑ r ∈ Q, (q ^ 2 + q + 1).factorization r = bigOmega (q ^ 2 + q + 1) := by
  refine sum_factorization_eq_bigOmega_of_subset (by positivity) fun r hr ↦ ?_
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have hr_dvd := Nat.dvd_of_mem_primeFactors hr
  have hr_ne3 : r ≠ 3 := fun h ↦ by have := (three_dvd_phi3_iff q).mp (h ▸ hr_dvd); omega
  exact hphiQ r hr_pr hr_ne3 hr_dvd

private theorem phi3_mod1_sum_Q {Q : Finset ℕ} {q : ℕ} (hq3 : q % 3 = 1)
    (hQ_ne3 : ∀ r ∈ Q, r ≠ 3)
    (hphiQ : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ q ^ 2 + q + 1 → r ∈ Q) :
    ∑ r ∈ Q, (q ^ 2 + q + 1).factorization r = bigOmega (q ^ 2 + q + 1) - 1 := by
  have h3d : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr hq3
  set k := (q ^ 2 + q + 1) / 3
  have hk_eq : q ^ 2 + q + 1 = 3 * k := (Nat.mul_div_cancel' h3d).symm
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk_eq; omega
  have h3_ndvd_k : ¬ (3 ∣ k) := fun ⟨m, hm⟩ ↦ not_nine_dvd_phi3 q ⟨m, by rw [hk_eq, hm]; ring⟩
  have hbo : bigOmega (q ^ 2 + q + 1) = 1 + bigOmega k := by
    rw [hk_eq, bigOmega_mul (by decide) hk_ne, bigOmega_prime Nat.prime_three]
  have hsum_k : ∑ r ∈ Q, (q ^ 2 + q + 1).factorization r = ∑ r ∈ Q, k.factorization r := by
    rw [hk_eq, sum_factorization_mul Q (by decide) hk_ne]
    have h3_zero : ∑ r ∈ Q, (3 : ℕ).factorization r = 0 :=
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne (hQ_ne3 r hr)]
    omega
  have hk_sub : k.primeFactors ⊆ Q := fun r hr ↦ by
    have hr_pr := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hr_ne3 : r ≠ 3 := fun h ↦ h3_ndvd_k (h ▸ hr_dvd)
    exact hphiQ r hr_pr hr_ne3 (dvd_trans hr_dvd ⟨3, hk_eq.trans (mul_comm 3 k)⟩)
  rw [hsum_k, sum_factorization_eq_bigOmega_of_subset hk_ne hk_sub, hbo]
  omega

private structure ThreeDvdLPData (n : ℕ) where
  s12 : ℕ
  s22 : ℕ
  s32 : ℕ
  s42 : ℕ
  s21 : ℕ
  s31 : ℕ
  s41 : ℕ
  aS : ℕ
  bS : ℕ
  cS : ℕ
  aT4 : ℕ
  aT6 : ℕ
  bT4 : ℕ
  bT6 : ℕ
  cT4 : ℕ
  cT6 : ℕ
  t24 : ℕ
  t26 : ℕ
  E1T : ℕ
  E2T : ℕ
  E0T : ℕ
  ET2 : ℕ
  α : ℕ
  d1 : ℕ
  d2 : ℕ
  d0 : ℕ
  hd : (d1 = 0 ∧ d2 = 0 ∧ d0 = 0) ∨ (d1 = 1 ∧ d2 = 0 ∧ d0 = 0) ∨
       (d1 = 0 ∧ d2 = 1 ∧ d0 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d0 = 1)
  hα : 1 ≤ α
  hα_sum : (∑ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), n.factorization p) = α
  hom : n.primeFactors.card = 2 + (s12 + s22 + s32 + s42 + s21 + s31 + s41) +
    ((aT4 + aT6) + (bT4 + bT6) + (cT4 + cT6) + (t24 + t26))
  hOm : (∑ q ∈ n.primeFactors, n.factorization q) =
    α + n.factorization 3 + 2 * (s12 + s22 + s32 + s42 + s21 + s31 + s41) +
    E1T + E2T + E0T + ET2
  hn4 : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card =
    aT4 + bT4 + cT4 + t24
  hkBig : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card =
    (aT4 + aT6) + (bT4 + bT6) + (cT4 + cT6) + (t24 + t26)
  hEBig : (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q),
    n.factorization q) = E1T + E2T + E0T + ET2
  hQ1 : s12 = aS + (aT4 + aT6) + d1
  hQ2 : s21 = bS + (bT4 + bT6) + d2
  hQS : aS + bS + cS = s21 + s31 + s41
  hE1 : 4 * aT4 + 6 * aT6 ≤ E1T
  hE2 : 4 * bT4 + 6 * bT6 ≤ E2T
  hE0 : 4 * cT4 + 6 * cT6 ≤ E0T
  hET2 : 4 * t24 + 6 * t26 ≤ ET2
  hF3 : s21 + s31 + s41 ≤ n.factorization 3
  hL2 : s22 + s31 ≤ 2 * (cS + (cT4 + cT6) + d0)
  hMT : s12 + 2 * s22 + 3 * s32 + 4 * s42 + s21 + 2 * s31 + 3 * s41 ≤
    2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α

private theorem build_three_dvd_lp_data
    (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n) (h3 : 3 ∣ n) :
    Nonempty (ThreeDvdLPData n) := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hn
  have hn_pos : 0 < n := hn.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp_mem, hp_fact, hα_pos, hpr, heven, hphi_mem⟩ :=
    odd_perfect_basic_props hodd hn P
  have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨Nat.prime_three, h3⟩
  have h3_in_erase : 3 ∈ n.primeFactors.erase P.p :=
    Finset.mem_erase.mpr ⟨hp_ne3.symm, h3_mem⟩
  have hα_filter : n.primeFactors.filter (fun p ↦ Odd (n.factorization p)) = {P.p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hqm, hqo⟩
      by_contra hne
      exact (Nat.not_odd_iff_even.mpr (heven q (Finset.mem_erase.mpr ⟨hne, hqm⟩)).1) hqo
    · rintro rfl
      exact ⟨hp_mem, hp_fact ▸ hα_odd⟩
  have hα_sum : (∑ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), n.factorization p) =
      P.α := by
    rw [hα_filter, Finset.sum_singleton, hp_fact]
  set F := (n.primeFactors.erase P.p).erase 3
  have hF_props : ∀ q ∈ F, q.Prime ∧ Odd q ∧ 5 ≤ q ∧ (q % 3 = 1 ∨ q % 3 = 2) ∧
      Even (n.factorization q) ∧ 2 ≤ n.factorization q := by
    intro q hq
    have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hq_ep : q ∈ n.primeFactors.erase P.p := (Finset.mem_erase.mp hq).2
    have hq_m : q ∈ n.primeFactors := (Finset.mem_erase.mp hq_ep).2
    have hq_pr := (hpr q hq_m).1
    have hq_3 := (hpr q hq_m).2.2
    have hq_ndvd3 : ¬ (3 ∣ q) := fun h ↦
      hq_ne3 ((hq_pr.eq_one_or_self_of_dvd 3 h).resolve_left (by decide)).symm
    have hq_ne4 : q ≠ 4 := fun h ↦ by rw [h] at hq_pr; exact absurd hq_pr (by decide)
    exact ⟨hq_pr, (hpr q hq_m).2.1, by omega, by omega, (heven q hq_ep).1, (heven q hq_ep).2⟩
  set S := F.filter (fun q ↦ n.factorization q = 2)
  set T := F.filter (fun q ↦ n.factorization q ≠ 2)
  set Q := n.primeFactors.filter (fun q ↦ q % 3 = 1)
  have hS_sub_n : S ⊆ n.primeFactors := fun q hq ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hq).1).2).2
  have hT_ev4 : ∀ q ∈ T, Even (n.factorization q) ∧ 4 ≤ n.factorization q := by
    intro q hq
    have hq_F := (Finset.mem_filter.mp hq).1
    have hne2 := (Finset.mem_filter.mp hq).2
    obtain ⟨⟨k, hk⟩, hge2⟩ := (hF_props q hq_F).2.2.2.2
    exact ⟨⟨k, hk⟩, by omega⟩
  have hT_eq_kBig : T = n.primeFactors.filter
      (fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_erase, T, F]
    constructor
    · rintro ⟨⟨hq3, hqp, hqm⟩, hne2⟩
      have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq3, Finset.mem_erase.mpr ⟨hqp, hqm⟩⟩, hne2⟩
      exact ⟨hqm, hq3, hT_ev4 q hqT⟩
    · rintro ⟨hqm, hq3, hqev, hq4⟩
      have hqp : q ≠ P.p := by
        intro heq
        rw [heq, hp_fact] at hqev
        exact (Nat.not_even_iff_odd.mpr hα_odd) hqev
      exact ⟨⟨hq3, hqp, hqm⟩, by omega⟩
  set S_mod2 := S.filter (fun q ↦ q % 3 = 2)
  set S_mod1 := S.filter (fun q ↦ q % 3 = 1)
  set S12 := S_mod2.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 1)
  set S22 := S_mod2.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 2)
  set S32 := S_mod2.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 3)
  set S42 := S_mod2.filter (fun q ↦ 4 ≤ bigOmega (q ^ 2 + q + 1))
  set S21 := S_mod1.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 2)
  set S31 := S_mod1.filter (fun q ↦ bigOmega (q ^ 2 + q + 1) = 3)
  set S41 := S_mod1.filter (fun q ↦ 4 ≤ bigOmega (q ^ 2 + q + 1))
  have hS_phi_in_Q : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ q ^ 2 + q + 1 → r ∈ Q := by
    intro q hq r hr hr3 hdvd
    exact Finset.mem_filter.mpr ⟨hphi_mem q (hS_sub_n hq) (Finset.mem_filter.mp hq).2 r hr hdvd,
      (phi3_prime_factor_mod_three hr hdvd).resolve_left hr3⟩
  set Q1 := S12.image (fun q ↦ q ^ 2 + q + 1)
  set Q2 := S21.image (fun q ↦ (q ^ 2 + q + 1) / 3)
  have hQ1_isQ1 : ∀ r ∈ Q1, IsQ1Prime r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hqm2 := (Finset.mem_filter.mp hq).1
    have hq_S := (Finset.mem_filter.mp hqm2).1
    have hq_F := (Finset.mem_filter.mp hq_S).1
    have hpr_phi := prime_of_bigOmega_eq_one (by positivity) (Finset.mem_filter.mp hq).2
    exact ⟨hpr_phi, q, (hF_props q hq_F).1, (hF_props q hq_F).2.2.1, (Finset.mem_filter.mp hqm2).2, rfl⟩
  have hQ1_sub : Q1 ⊆ Q := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hq_S := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    have hq5 := (hF_props q (Finset.mem_filter.mp hq_S).1).2.2.1
    exact hS_phi_in_Q q hq_S _ (hQ1_isQ1 _ hr).1 (by nlinarith) (dvd_refl _)
  have hQ1_card : Q1.card = S12.card :=
    Finset.card_image_of_injective S12 (fun _ _ h ↦ phi3_inj h)
  have hQ2_isQ2 : ∀ r ∈ Q2, IsQ2Prime r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hqm1 := (Finset.mem_filter.mp hq).1
    have hq_S := (Finset.mem_filter.mp hqm1).1
    have hq_F := (Finset.mem_filter.mp hq_S).1
    have hq3 := (Finset.mem_filter.mp hqm1).2
    have h3dvd : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr hq3
    obtain ⟨p, hp, hpeq⟩ :=
      exists_three_mul_prime_of_bigOmega_eq_two (by positivity) h3dvd (Finset.mem_filter.mp hq).2
    have hdiv : (q ^ 2 + q + 1) / 3 = p := by rw [hpeq, Nat.mul_div_cancel_left p (by decide)]
    rw [hdiv]
    exact ⟨hp, q, (hF_props q hq_F).1, hq3, hpeq⟩
  have hQ2_sub : Q2 ⊆ Q := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hqm1 := (Finset.mem_filter.mp hq).1
    have hq_S := (Finset.mem_filter.mp hqm1).1
    have h3dvd : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp hqm1).2
    have hmul : 3 * ((q ^ 2 + q + 1) / 3) = q ^ 2 + q + 1 := Nat.mul_div_cancel' h3dvd
    exact hS_phi_in_Q q hq_S _ (hQ2_isQ2 _ hr).1
      (fun h ↦ not_nine_dvd_phi3 q ⟨1, by omega⟩) ⟨3, hmul.symm.trans (mul_comm 3 _)⟩
  have hQ2_card : Q2.card = S21.card := by
    refine Finset.card_image_of_injOn fun q₁ hq₁ q₂ hq₂ heq ↦ ?_
    have h1 := Nat.mul_div_cancel' ((three_dvd_phi3_iff q₁).mpr
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2)
    have h2 := Nat.mul_div_cancel' ((three_dvd_phi3_iff q₂).mpr
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2)
    exact phi3_inj (by rw [← h1, ← h2, heq])
  have hQ12_disj : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun r h1 h2 ↦
    disjoint_Q1_Q2 (hQ1_isQ1 r h1) (hQ2_isQ2 r h2)
  set Q0 := Q \ (Q1 ∪ Q2)
  have hQ_part : Q1 ∪ Q2 ∪ Q0 = Q :=
    Finset.union_sdiff_of_subset (Finset.union_subset hQ1_sub hQ2_sub)
  have hQ0_disj1 : Disjoint Q1 Q0 :=
    Finset.disjoint_left.mpr fun r h1 h0 ↦ (Finset.mem_sdiff.mp h0).2 (Finset.mem_union_left Q2 h1)
  have hQ0_disj2 : Disjoint Q2 Q0 :=
    Finset.disjoint_left.mpr fun r h2 h0 ↦ (Finset.mem_sdiff.mp h0).2 (Finset.mem_union_right Q1 h2)
  set QS1 := Q1 ∩ S; set QT1 := Q1 ∩ T; set d1 : ℕ := if P.p ∈ Q1 then 1 else 0
  set QS2 := Q2 ∩ S; set QT2 := Q2 ∩ T; set d2 : ℕ := if P.p ∈ Q2 then 1 else 0
  set QS0 := Q0 ∩ S; set QT0 := Q0 ∩ T; set d0 : ℕ := if P.p ∈ Q0 then 1 else 0
  set T2 := T.filter (fun q ↦ q % 3 = 2)
  have hX_split : ∀ (X : Finset ℕ), X ⊆ Q →
      X.card = (X ∩ S).card + (X ∩ T).card + (if P.p ∈ X then 1 else 0) ∧
      ∑ r ∈ X, n.factorization r =
        2 * (X ∩ S).card + (∑ r ∈ X ∩ T, n.factorization r) + (if P.p ∈ X then 1 else 0) * P.α := by
    intro X hXQ
    have hST_disj : Disjoint (X ∩ S) (X ∩ T) := Finset.disjoint_left.mpr fun r h1 h2 ↦
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2
        (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
    have hXe_eq : X.erase P.p = (X ∩ S) ∪ (X ∩ T) := by
      ext r
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro ⟨hne, hrX⟩
        have hrQ := hXQ hrX
        have hr3 : r ≠ 3 := by have := (Finset.mem_filter.mp hrQ).2; omega
        have hrF : r ∈ F := Finset.mem_erase.mpr ⟨hr3, Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hrQ).1⟩⟩
        by_cases h2 : n.factorization r = 2
        · exact Or.inl ⟨hrX, Finset.mem_filter.mpr ⟨hrF, h2⟩⟩
        · exact Or.inr ⟨hrX, Finset.mem_filter.mpr ⟨hrF, h2⟩⟩
      · rintro (⟨hrX, hrS⟩ | ⟨hrX, hrT⟩)
        · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hrS).1).2).1, hrX⟩
        · exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hrT).1).2).1, hrX⟩
    have hS_sum : ∑ r ∈ X ∩ S, n.factorization r = 2 * (X ∩ S).card := by
      calc ∑ r ∈ X ∩ S, n.factorization r = ∑ _r ∈ X ∩ S, 2 :=
            Finset.sum_congr rfl fun r hr ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hr).2).2
        _ = 2 * (X ∩ S).card := by simp [mul_comm]
    have hcard_e : (X.erase P.p).card = (X ∩ S).card + (X ∩ T).card := by
      rw [hXe_eq, Finset.card_union_of_disjoint hST_disj]
    have hsum_e : ∑ r ∈ X.erase P.p, n.factorization r =
        2 * (X ∩ S).card + ∑ r ∈ X ∩ T, n.factorization r := by
      rw [hXe_eq, Finset.sum_union hST_disj, hS_sum]
    split_ifs with hpX
    · have hc := Finset.card_erase_add_one hpX
      have hs := Finset.add_sum_erase X (fun r ↦ n.factorization r) hpX
      rw [hp_fact] at hs
      exact ⟨by omega, by omega⟩
    · rw [Finset.erase_eq_of_notMem hpX] at hcard_e hsum_e
      exact ⟨by omega, by omega⟩
  have hQ1_sp := hX_split Q1 hQ1_sub
  have hQ2_sp := hX_split Q2 hQ2_sub
  have hQ0_sp := hX_split Q0 Finset.sdiff_subset
  have hQ1_eq : S12.card = QS1.card + QT1.card + d1 := by rw [← hQ1_card]; exact hQ1_sp.1
  have hQ2_eq : S21.card = QS2.card + QT2.card + d2 := by rw [← hQ2_card]; exact hQ2_sp.1
  have hQ0_card : Q0.card = QS0.card + QT0.card + d0 := hQ0_sp.1
  have hd_cases : (d1 = 0 ∧ d2 = 0 ∧ d0 = 0) ∨ (d1 = 1 ∧ d2 = 0 ∧ d0 = 0) ∨
      (d1 = 0 ∧ d2 = 1 ∧ d0 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d0 = 1) := by
    dsimp only [d1, d2, d0]
    by_cases h1 : P.p ∈ Q1
    · have h2 : P.p ∉ Q2 := fun h ↦ Finset.disjoint_left.mp hQ12_disj h1 h
      have h0 : P.p ∉ Q0 := fun h ↦ Finset.disjoint_left.mp hQ0_disj1 h1 h
      split_ifs; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · by_cases h2 : P.p ∈ Q2
      · have h0 : P.p ∉ Q0 := fun h ↦ Finset.disjoint_left.mp hQ0_disj2 h2 h
        split_ifs; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · by_cases h0 : P.p ∈ Q0
        · split_ifs; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
        · split_ifs; exact Or.inl ⟨rfl, rfl, rfl⟩
  have hSm2_p4 := filter_partition_four S_mod2 (fun q ↦ bigOmega (q ^ 2 + q + 1)) fun q hq ↦
    bigOmega_ge_one_of_gt_one (by
      have := (hF_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.1; nlinarith)
  have hSm1_p3 := filter_partition_three S_mod1 (fun q ↦ bigOmega (q ^ 2 + q + 1)) fun q hq ↦ by
    have hq5 := (hF_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.1
    rcases (three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp hq).2 with ⟨k, hk⟩
    have hk1 : 1 < k := by nlinarith
    have hkg := bigOmega_ge_one_of_gt_one hk1
    rw [hk, bigOmega_mul (by decide) (by omega), bigOmega_prime Nat.prime_three]
    omega
  have hS_disj_12 : Disjoint S_mod2 S_mod1 :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hS_split : S = S_mod2 ∪ S_mod1 := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, S_mod2, S_mod1]
    constructor
    · intro hq
      rcases (hF_props q (Finset.mem_filter.mp hq).1).2.2.2.1 with h1 | h2
      · exact Or.inr ⟨hq, h1⟩
      · exact Or.inl ⟨hq, h2⟩
    · rintro (h | h) <;> exact h.1
  have hSm2_card : S_mod2.card = S12.card + S22.card + S32.card + S42.card := hSm2_p4.1
  have hSm2_lb : S12.card + 2 * S22.card + 3 * S32.card + 4 * S42.card ≤
      ∑ q ∈ S_mod2, bigOmega (q ^ 2 + q + 1) := hSm2_p4.2
  have hSm1_card : S_mod1.card = S21.card + S31.card + S41.card := hSm1_p3.1
  have hSm1_lb : S21.card + 2 * S31.card + 3 * S41.card ≤
      ∑ q ∈ S_mod1, (bigOmega (q ^ 2 + q + 1) - 1) := hSm1_p3.2
  have hS_card : S.card = S12.card + S22.card + S32.card + S42.card +
      S21.card + S31.card + S41.card := by
    rw [hS_split, Finset.card_union_of_disjoint hS_disj_12, hSm2_card, hSm1_card]
    omega
  have hQS_eq : QS1.card + QS2.card + QS0.card = S21.card + S31.card + S41.card := by
    rw [← hSm1_card]
    have hQS_union : QS1 ∪ QS2 ∪ QS0 = S_mod1 := by
      ext q
      simp only [Finset.mem_union, Finset.mem_inter, QS1, QS2, QS0]
      constructor
      · rintro ((⟨h1, hS⟩ | ⟨h2, hS⟩) | ⟨h0, hS⟩)
        · exact Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp (hQ1_sub h1)).2⟩
        · exact Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp (hQ2_sub h2)).2⟩
        · exact Finset.mem_filter.mpr ⟨hS, (Finset.mem_filter.mp (Finset.mem_sdiff.mp h0).1).2⟩
      · intro hqm1
        have hS := (Finset.mem_filter.mp hqm1).1
        have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hS_sub_n hS, (Finset.mem_filter.mp hqm1).2⟩
        rw [← hQ_part] at hqQ
        rcases Finset.mem_union.mp hqQ with h12 | h0
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · exact Or.inl (Or.inl ⟨h1, hS⟩)
          · exact Or.inl (Or.inr ⟨h2, hS⟩)
        · exact Or.inr ⟨h0, hS⟩
    rw [← hQS_union, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · exact Finset.disjoint_left.mpr fun r h1 h2 ↦
        Finset.disjoint_left.mp hQ12_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_left.mpr fun r h1 h0 ↦
          Finset.disjoint_left.mp hQ0_disj1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h0).1,
         Finset.disjoint_left.mpr fun r h2 h0 ↦
          Finset.disjoint_left.mp hQ0_disj2 (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h0).1⟩
  have hT_part : T = QT1 ∪ QT2 ∪ QT0 ∪ T2 := by
    ext q
    simp only [Finset.mem_union, Finset.mem_inter, QT1, QT2, QT0]
    constructor
    · intro hqT
      have hqF := (Finset.mem_filter.mp hqT).1
      rcases (hF_props q hqF).2.2.2.1 with h1 | h2
      · have hqm : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hqF).2).2
        have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨hqm, h1⟩
        rw [← hQ_part] at hqQ
        rcases Finset.mem_union.mp hqQ with h12 | h0
        · rcases Finset.mem_union.mp h12 with ha | hb
          · exact Or.inl (Or.inl (Or.inl ⟨ha, hqT⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hb, hqT⟩))
        · exact Or.inl (Or.inr ⟨h0, hqT⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hqT, h2⟩)
    · rintro (((h | h) | h) | h)
      · exact h.2
      · exact h.2
      · exact h.2
      · exact (Finset.mem_filter.mp h).1
  have hQT_d12 : Disjoint QT1 QT2 := Finset.disjoint_left.mpr fun r h1 h2 ↦
    Finset.disjoint_left.mp hQ12_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
  have hQT_d10 : Disjoint QT1 QT0 := Finset.disjoint_left.mpr fun r h1 h0 ↦
    Finset.disjoint_left.mp hQ0_disj1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h0).1
  have hQT_d20 : Disjoint QT2 QT0 := Finset.disjoint_left.mpr fun r h2 h0 ↦
    Finset.disjoint_left.mp hQ0_disj2 (Finset.mem_inter.mp h2).1 (Finset.mem_inter.mp h0).1
  have hQT_d1_2 : Disjoint QT1 T2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_inter.mp h1).1)).2
    have m2 := (Finset.mem_filter.mp h2).2; omega
  have hQT_d2_2 : Disjoint QT2 T2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (hQ2_sub (Finset.mem_inter.mp h1).1)).2
    have m2 := (Finset.mem_filter.mp h2).2; omega
  have hQT_d0_2 : Disjoint QT0 T2 := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
    have m1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1).2
    have m2 := (Finset.mem_filter.mp h2).2; omega
  have hT_card : T.card = QT1.card + QT2.card + QT0.card + T2.card := by
    rw [hT_part, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint hQT_d12]
    · exact Finset.disjoint_union_left.mpr ⟨hQT_d10, hQT_d20⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hQT_d1_2, hQT_d2_2⟩, hQT_d0_2⟩
  have hT_sum : ∑ r ∈ T, n.factorization r =
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (∑ r ∈ T2, n.factorization r) := by
    rw [hT_part, Finset.sum_union, Finset.sum_union, Finset.sum_union hQT_d12]
    · exact Finset.disjoint_union_left.mpr ⟨hQT_d10, hQT_d20⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hQT_d1_2, hQT_d2_2⟩, hQT_d0_2⟩
  have hQT1_sp := split_ge4_four_ge6 QT1 n.factorization
    fun r hr ↦ hT_ev4 r (Finset.mem_inter.mp hr).2
  have hQT2_sp := split_ge4_four_ge6 QT2 n.factorization
    fun r hr ↦ hT_ev4 r (Finset.mem_inter.mp hr).2
  have hQT0_sp := split_ge4_four_ge6 QT0 n.factorization
    fun r hr ↦ hT_ev4 r (Finset.mem_inter.mp hr).2
  have hT2_sp := split_ge4_four_ge6 T2 n.factorization
    fun r hr ↦ hT_ev4 r (Finset.mem_filter.mp hr).1
  have hn4_set : n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ n.factorization q = 4) =
      (QT1.filter fun q ↦ n.factorization q = 4) ∪
      (QT2.filter fun q ↦ n.factorization q = 4) ∪
      (QT0.filter fun q ↦ n.factorization q = 4) ∪
      (T2.filter fun q ↦ n.factorization q = 4) := by
    have hsub : n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ n.factorization q = 4) =
        T.filter (fun q ↦ n.factorization q = 4) := by
      rw [hT_eq_kBig]
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqm, hq3, hq4⟩
        exact ⟨⟨hqm, hq3, ⟨2, by omega⟩, by omega⟩, hq4⟩
      · rintro ⟨⟨hqm, hq3, _⟩, hq4⟩
        exact ⟨hqm, hq3, hq4⟩
    rw [hsub, hT_part, Finset.filter_union, Finset.filter_union, Finset.filter_union]
  have hn4_eq : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card =
      (QT1.filter fun q ↦ n.factorization q = 4).card +
      (QT2.filter fun q ↦ n.factorization q = 4).card +
      (QT0.filter fun q ↦ n.factorization q = 4).card +
      (T2.filter fun q ↦ n.factorization q = 4).card := by
    rw [hn4_set, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d12
    · exact Finset.disjoint_union_left.mpr
        ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d10,
         Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d20⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d1_2,
           Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d2_2⟩,
         Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hQT_d0_2⟩
  have hF3 : S21.card + S31.card + S41.card ≤ n.factorization 3 := by
    rw [← hSm1_card]
    have hsubA : S_mod1 ⊆ n.primeFactors := fun q hq ↦ hS_sub_n (Finset.mem_filter.mp hq).1
    have hsubB : ({3} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr h3_mem
    calc S_mod1.card = ∑ _q ∈ S_mod1, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ S_mod1, ∑ r ∈ ({3} : Finset ℕ), (σ 1 (q ^ n.factorization q)).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqS := (Finset.mem_filter.mp hq).1
        rw [Finset.sum_singleton, (Finset.mem_filter.mp hqS).2, sigma_one_sq (hpr q (hS_sub_n hqS)).1]
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
          ((three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ r ∈ ({3} : Finset ℕ), n.factorization r := sigma_valuation_flux hodd hn hsubA hsubB
      _ = n.factorization 3 := Finset.sum_singleton _ _
  have hL2_raw : S22.card + S31.card ≤ 2 * Q0.card :=
    s22_s31_card_le_two_Q0 (Q := Q) (Q1 := Q1) (Q2 := Q2) (Q0 := Q0) (S22 := S22) (S31 := S31) rfl
      (fun r hr ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1) hQ1_isQ1 hQ2_isQ2
      (fun v hv ↦ by
        have hm2 := (Finset.mem_filter.mp hv).1
        have hS := (Finset.mem_filter.mp hm2).1
        have hF := (Finset.mem_filter.mp hS).1
        exact ⟨(hF_props v hF).1, (hF_props v hF).2.1, (hF_props v hF).2.2.1,
          (Finset.mem_filter.mp hm2).2, (Finset.mem_filter.mp hv).2, hS_phi_in_Q v hS⟩)
      (fun a ha ↦ by
        have hm1 := (Finset.mem_filter.mp ha).1
        have hS := (Finset.mem_filter.mp hm1).1
        have hF := (Finset.mem_filter.mp hS).1
        exact ⟨(hF_props a hF).1, (hF_props a hF).2.1, (hF_props a hF).2.2.1,
          (Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp ha).2, hS_phi_in_Q a hS⟩)
  have hQ_sum_total : ∑ r ∈ Q, n.factorization r =
      2 * (QS1.card + QS2.card + QS0.card) +
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (d1 + d2 + d0) * P.α := by
    rw [← hQ_part, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ0_disj1, hQ0_disj2⟩),
      Finset.sum_union hQ12_disj, hQ1_sp.2, hQ2_sp.2, hQ0_sp.2]
    ring
  have hMT : S12.card + 2 * S22.card + 3 * S32.card + 4 * S42.card +
      S21.card + 2 * S31.card + 3 * S41.card ≤
      2 * (QS1.card + QS2.card + QS0.card) +
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (d1 + d2 + d0) * P.α := by
    rw [← hQ_sum_total]
    have hQ_sub_n : Q ⊆ n.primeFactors := Finset.filter_subset _ _
    have hmod2_Qsum : ∀ q ∈ S_mod2,
        ∑ r ∈ Q, (σ 1 (q ^ n.factorization q)).factorization r = bigOmega (q ^ 2 + q + 1) := by
      intro q hq
      have hqS := (Finset.mem_filter.mp hq).1
      rw [(Finset.mem_filter.mp hqS).2, sigma_one_sq (hpr q (hS_sub_n hqS)).1]
      exact phi3_mod2_sum_Q (Finset.mem_filter.mp hq).2 (hS_phi_in_Q q hqS)
    have hmod1_Qsum : ∀ q ∈ S_mod1,
        ∑ r ∈ Q, (σ 1 (q ^ n.factorization q)).factorization r = bigOmega (q ^ 2 + q + 1) - 1 := by
      intro q hq
      have hqS := (Finset.mem_filter.mp hq).1
      rw [(Finset.mem_filter.mp hqS).2, sigma_one_sq (hpr q (hS_sub_n hqS)).1]
      exact phi3_mod1_sum_Q (Finset.mem_filter.mp hq).2
        (fun r hr ↦ by have := (Finset.mem_filter.mp hr).2; omega) (hS_phi_in_Q q hqS)
    have hflux_all := sigma_valuation_flux hodd hn hS_sub_n hQ_sub_n
    rw [hS_split, Finset.sum_union hS_disj_12,
      Finset.sum_congr rfl hmod2_Qsum, Finset.sum_congr rfl hmod1_Qsum] at hflux_all
    linarith only [hflux_all, hSm2_lb, hSm1_lb]
  have hF_ST := card_and_sum_filter_add_not F (fun q ↦ n.factorization q = 2) (fun q ↦ n.factorization q)
  have hF_card_ST : S.card + T.card = F.card := hF_ST.1
  have hF_sum_ST : (∑ q ∈ S, n.factorization q) + (∑ q ∈ T, n.factorization q) =
      ∑ q ∈ F, n.factorization q := hF_ST.2
  have hS_sum : ∑ q ∈ S, n.factorization q = 2 * S.card := by
    calc ∑ q ∈ S, n.factorization q = ∑ _q ∈ S, 2 :=
          Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2
      _ = 2 * S.card := by simp [mul_comm]
  have hom : n.primeFactors.card = 2 + (S12.card + S22.card + S32.card + S42.card +
      S21.card + S31.card + S41.card) +
      (((QT1.filter fun q ↦ n.factorization q = 4).card + (QT1.filter fun q ↦ 6 ≤ n.factorization q).card) +
       ((QT2.filter fun q ↦ n.factorization q = 4).card + (QT2.filter fun q ↦ 6 ≤ n.factorization q).card) +
       ((QT0.filter fun q ↦ n.factorization q = 4).card + (QT0.filter fun q ↦ 6 ≤ n.factorization q).card) +
       ((T2.filter fun q ↦ n.factorization q = 4).card + (T2.filter fun q ↦ 6 ≤ n.factorization q).card)) := by
    have h1 := Finset.card_erase_add_one hp_mem
    have h2 : F.card + 1 = (n.primeFactors.erase P.p).card := Finset.card_erase_add_one h3_in_erase
    linarith only [h1, h2, hF_card_ST, hS_card, hT_card, hQT1_sp.1, hQT2_sp.1, hQT0_sp.1, hT2_sp.1]
  have hOm : (∑ q ∈ n.primeFactors, n.factorization q) = P.α + n.factorization 3 +
      2 * (S12.card + S22.card + S32.card + S42.card + S21.card + S31.card + S41.card) +
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (∑ r ∈ T2, n.factorization r) := by
    have hb2 := Finset.add_sum_erase n.primeFactors (fun q ↦ n.factorization q) hp_mem
    have hb3 : n.factorization 3 + ∑ q ∈ F, n.factorization q =
        ∑ q ∈ n.primeFactors.erase P.p, n.factorization q :=
      Finset.add_sum_erase (n.primeFactors.erase P.p) (fun q ↦ n.factorization q) h3_in_erase
    linarith only [hb2, hb3, hp_fact, hF_sum_ST, hS_sum, hS_card, hT_sum]
  exact ⟨{
    s12 := S12.card
    s22 := S22.card
    s32 := S32.card
    s42 := S42.card
    s21 := S21.card
    s31 := S31.card
    s41 := S41.card
    aS := QS1.card
    bS := QS2.card
    cS := QS0.card
    aT4 := (QT1.filter fun q ↦ n.factorization q = 4).card
    aT6 := (QT1.filter fun q ↦ 6 ≤ n.factorization q).card
    bT4 := (QT2.filter fun q ↦ n.factorization q = 4).card
    bT6 := (QT2.filter fun q ↦ 6 ≤ n.factorization q).card
    cT4 := (QT0.filter fun q ↦ n.factorization q = 4).card
    cT6 := (QT0.filter fun q ↦ 6 ≤ n.factorization q).card
    t24 := (T2.filter fun q ↦ n.factorization q = 4).card
    t26 := (T2.filter fun q ↦ 6 ≤ n.factorization q).card
    E1T := ∑ r ∈ QT1, n.factorization r
    E2T := ∑ r ∈ QT2, n.factorization r
    E0T := ∑ r ∈ QT0, n.factorization r
    ET2 := ∑ r ∈ T2, n.factorization r
    α := P.α
    d1 := d1
    d2 := d2
    d0 := d0
    hd := hd_cases
    hα := hα_pos
    hα_sum := hα_sum
    hom := hom
    hOm := hOm
    hn4 := hn4_eq
    hkBig := by rw [← hT_eq_kBig]; linarith only [hT_card, hQT1_sp.1, hQT2_sp.1, hQT0_sp.1, hT2_sp.1]
    hEBig := by rw [← hT_eq_kBig]; exact hT_sum
    hQ1 := by linarith only [hQ1_eq, hQT1_sp.1]
    hQ2 := by linarith only [hQ2_eq, hQT2_sp.1]
    hQS := hQS_eq
    hE1 := hQT1_sp.2
    hE2 := hQT2_sp.2
    hE0 := hQT0_sp.2
    hET2 := hT2_sp.2
    hF3 := hF3
    hL2 := by linarith only [hL2_raw, hQ0_card, hQT0_sp.1]
    hMT := hMT
  }⟩

/-- Refined componentwise `3 ∣ n` linear bound (`k_big` coefficient tightened from `15` to `7`). -/
theorem odd_perfect_three_dvd_refined_kbig (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n)
    (h3 : 3 ∣ n) :
    9 * n.primeFactors.card ≤
      12 * n.factorization 3 +
        5 * (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q),
              n.factorization q) +
        5 * (∑ p ∈ n.primeFactors.filter (fun p ↦ Odd (n.factorization p)), n.factorization p) +
        7 * (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card + 22 := by
  obtain ⟨D⟩ := build_three_dvd_lp_data n hn hodd h3
  rw [D.hα_sum]
  exact lp_three_dvd_9_kbig
    D.s12 D.s22 D.s32 D.s42 D.s21 D.s31 D.s41 D.aS D.bS D.cS
    (D.aT4 + D.aT6) (D.bT4 + D.bT6) (D.cT4 + D.cT6) (D.t24 + D.t26)
    D.E1T D.E2T D.E0T D.ET2 (n.factorization 3) D.α D.d1 D.d2 D.d0
    n.primeFactors.card
    (∑ q ∈ n.primeFactors.filter (fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q),
      n.factorization q)
    (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card
    D.hd D.hα D.hom D.hEBig D.hkBig D.hQ1 D.hQ2 D.hQS
    (by linarith only [D.hE1]) (by linarith only [D.hE2])
    (by linarith only [D.hE0]) (by linarith only [D.hET2])
    D.hF3 D.hL2 D.hMT

/-- Universal sharp `11/4` bound in terms of `n₄(n)`:
`11 * ω(n) ≤ 4 * Ω(n) + n₄(n) + 21` for every odd perfect number `n`. -/
theorem odd_perfect_bigOmega_ge_11_4_minus_n4 (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n) :
    11 * n.primeFactors.card ≤
      4 * (∑ q ∈ n.primeFactors, n.factorization q) +
        (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card + 21 := by
  by_cases h3 : 3 ∣ n
  · obtain ⟨D⟩ := build_three_dvd_lp_data n hn hodd h3
    exact lp_three_dvd_11_4_n4
      D.s12 D.s22 D.s32 D.s42 D.s21 D.s31 D.s41 D.aS D.bS D.cS
      D.aT4 D.aT6 D.bT4 D.bT6 D.cT4 D.cT6 D.t24 D.t26
      D.E1T D.E2T D.E0T D.ET2 (n.factorization 3) D.α D.d1 D.d2 D.d0
      n.primeFactors.card (∑ q ∈ n.primeFactors, n.factorization q)
      (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4).card
      D.hd D.hα D.hom D.hOm D.hn4 D.hQ1 D.hQ2 D.hQS D.hE1 D.hE2 D.hE0 D.hET2 D.hF3 D.hL2 D.hMT
  · have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hn h3
    have h178 := odd_perfect_not_three_dvd_bigOmega_ge_178_57 n hn hodd h3
    have hbo : bigOmega n = ∑ q ∈ n.primeFactors, n.factorization q :=
      bigOmega_eq_sum_factorization hn.2.ne'
    have hfilt : (n.primeFactors.filter fun q ↦ n.factorization q = 4) =
        (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4) := by
      ext q
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hqm, hq4⟩
        exact ⟨hqm, fun hq3 ↦ h3 (hq3 ▸ Nat.dvd_of_mem_primeFactors hqm), hq4⟩
      · rintro ⟨hqm, _, hq4⟩
        exact ⟨hqm, hq4⟩
    unfold omega at h78
    rw [hbo] at h78
    rw [hfilt] at h178
    omega

/-- Corollary of `odd_perfect_bigOmega_ge_11_4_minus_n4` in terms of `k_big(n)`. -/
theorem odd_perfect_bigOmega_ge_11_4_minus_kbig (n : ℕ) (hn : Nat.Perfect n) (hodd : Odd n) :
    11 * n.primeFactors.card ≤
      4 * (∑ q ∈ n.primeFactors, n.factorization q) +
        (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q).card + 21 := by
  have h11 := odd_perfect_bigOmega_ge_11_4_minus_n4 n hn hodd
  have hsub : (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ n.factorization q = 4) ⊆
      (n.primeFactors.filter fun q ↦ q ≠ 3 ∧ Even (n.factorization q) ∧ 4 ≤ n.factorization q) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqm, hq3, hq4⟩
    exact Finset.mem_filter.mpr ⟨hqm, hq3, ⟨2, by omega⟩, by omega⟩
  have hle := Finset.card_le_card hsub
  omega

/-! ### Part 5 — Anti-Spoof Verification on Descartes' Spoof `198585576189` -/

/-- Descartes' famous spoof odd perfect number `3² · 7² · 11² · 13² · 19² · 61 = 198585576189`. -/
@[expose] def descartesSpoofNat : ℕ :=
  3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61

theorem descartesSpoofNat_eq : descartesSpoofNat = 198585576189 := by
  unfold descartesSpoofNat
  norm_num

private theorem descartesSpoofNat_factorization_eq :
    descartesSpoofNat.factorization =
      Finsupp.single 3 2 + Finsupp.single 7 2 + Finsupp.single 11 2 +
      Finsupp.single 13 2 + Finsupp.single 19 2 + Finsupp.single 61 1 := by
  unfold descartesSpoofNat
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  rw [Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.factorization_mul (by norm_num) (by norm_num),
      hp3.factorization_pow, hp7.factorization_pow, hp11.factorization_pow,
      hp13.factorization_pow, hp19.factorization_pow, hp61.factorization]

theorem descartesSpoofNat_primeFactors :
    descartesSpoofNat.primeFactors = {3, 7, 11, 13, 19, 61} := by
  unfold descartesSpoofNat
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by decide) hp3,
      Nat.primeFactors_prime_pow (by decide) hp7,
      Nat.primeFactors_prime_pow (by decide) hp11,
      Nat.primeFactors_prime_pow (by decide) hp13,
      Nat.primeFactors_prime_pow (by decide) hp19,
      hp61.primeFactors]
  decide

private theorem descartesSpoofNat_factorization_vals :
    descartesSpoofNat.factorization 3 = 2 ∧
    descartesSpoofNat.factorization 7 = 2 ∧
    descartesSpoofNat.factorization 11 = 2 ∧
    descartesSpoofNat.factorization 13 = 2 ∧
    descartesSpoofNat.factorization 19 = 2 ∧
    descartesSpoofNat.factorization 61 = 1 := by
  rw [descartesSpoofNat_factorization_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [add_apply, Finsupp.single_apply]; decide)

/-- Exact arithmetic invariants of Descartes' spoof: `ω = 6`, `Ω = 11`, `v₃ = 2`,
`n₄ = k_big = E_big = 0`, and `∑_{v_p odd} v_p = 1`. -/
theorem descartesSpoofNat_invariants :
    descartesSpoofNat.primeFactors.card = 6 ∧
    (∑ q ∈ descartesSpoofNat.primeFactors, descartesSpoofNat.factorization q) = 11 ∧
    descartesSpoofNat.factorization 3 = 2 ∧
    (descartesSpoofNat.primeFactors.filter fun q ↦ q ≠ 3 ∧ descartesSpoofNat.factorization q = 4).card = 0 ∧
    (descartesSpoofNat.primeFactors.filter fun q ↦
      q ≠ 3 ∧ Even (descartesSpoofNat.factorization q) ∧ 4 ≤ descartesSpoofNat.factorization q).card = 0 ∧
    (∑ q ∈ descartesSpoofNat.primeFactors.filter
      (fun q ↦ q ≠ 3 ∧ Even (descartesSpoofNat.factorization q) ∧ 4 ≤ descartesSpoofNat.factorization q),
      descartesSpoofNat.factorization q) = 0 ∧
    (∑ p ∈ descartesSpoofNat.primeFactors.filter (fun p ↦ Odd (descartesSpoofNat.factorization p)),
      descartesSpoofNat.factorization p) = 1 := by
  obtain ⟨h3, h7, h11, h13, h19, h61⟩ := descartesSpoofNat_factorization_vals
  have hpf := descartesSpoofNat_primeFactors
  have hcard : descartesSpoofNat.primeFactors.card = 6 := by rw [hpf]; decide
  have hsum : (∑ q ∈ descartesSpoofNat.primeFactors, descartesSpoofNat.factorization q) = 11 := by
    rw [hpf]
    simp [h3, h7, h11, h13, h19, h61]
  have hn4_empty : (descartesSpoofNat.primeFactors.filter
      fun q ↦ q ≠ 3 ∧ descartesSpoofNat.factorization q = 4) = ∅ := by
    rw [Finset.filter_eq_empty_iff, hpf]
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hk_empty : (descartesSpoofNat.primeFactors.filter fun q ↦
      q ≠ 3 ∧ Even (descartesSpoofNat.factorization q) ∧ 4 ≤ descartesSpoofNat.factorization q) = ∅ := by
    rw [Finset.filter_eq_empty_iff, hpf]
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hodd_set : (descartesSpoofNat.primeFactors.filter
      fun p ↦ Odd (descartesSpoofNat.factorization p)) = {61} := by
    rw [hpf]
    ext p
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, ho⟩
      · rw [h3] at ho; exact absurd ho (by decide)
      · rw [h7] at ho; exact absurd ho (by decide)
      · rw [h11] at ho; exact absurd ho (by decide)
      · rw [h13] at ho; exact absurd ho (by decide)
      · rw [h19] at ho; exact absurd ho (by decide)
      · rfl
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h61 ▸ (by decide : Odd 1)⟩
  refine ⟨hcard, hsum, h3, by rw [hn4_empty]; rfl, by rw [hk_empty]; rfl,
    by rw [hk_empty]; rfl, by rw [hodd_set, Finset.sum_singleton, h61]⟩

/-- Anti-spoof verification: Descartes' spoof (`ω = 6, Ω = 11, n₄ = 0`) strictly violates
`odd_perfect_bigOmega_ge_11_4_minus_n4` (`11 * 6 = 66 > 65 = 4 * 11 + 0 + 21`). -/
theorem descartesSpoof_violates_11_4 :
    ¬ (11 * descartesSpoofNat.primeFactors.card ≤
      4 * (∑ q ∈ descartesSpoofNat.primeFactors, descartesSpoofNat.factorization q) +
        (descartesSpoofNat.primeFactors.filter fun q ↦ q ≠ 3 ∧ descartesSpoofNat.factorization q = 4).card + 21) := by
  obtain ⟨hω, hΩ, _, hn4, _, _, _⟩ := descartesSpoofNat_invariants
  omega

/-- Anti-spoof verification: Descartes' spoof (`ω = 6, v₃ = 2, α = 1, k_big = E_big = 0`)
strictly violates `odd_perfect_three_dvd_refined_kbig` (`9 * 6 = 54 > 51 = 12 * 2 + 5 * 1 + 22`). -/
theorem descartesSpoof_violates_three_dvd_refined_kbig :
    ¬ (9 * descartesSpoofNat.primeFactors.card ≤
      12 * descartesSpoofNat.factorization 3 +
        5 * (∑ q ∈ descartesSpoofNat.primeFactors.filter
              (fun q ↦ q ≠ 3 ∧ Even (descartesSpoofNat.factorization q) ∧ 4 ≤ descartesSpoofNat.factorization q),
              descartesSpoofNat.factorization q) +
        5 * (∑ p ∈ descartesSpoofNat.primeFactors.filter (fun p ↦ Odd (descartesSpoofNat.factorization p)),
              descartesSpoofNat.factorization p) +
        7 * (descartesSpoofNat.primeFactors.filter
              fun q ↦ q ≠ 3 ∧ Even (descartesSpoofNat.factorization q) ∧ 4 ≤ descartesSpoofNat.factorization q).card + 22) := by
  obtain ⟨hω, _, hv3, _, hk, hE, hα⟩ := descartesSpoofNat_invariants
  omega

end Strategy.Proofs
