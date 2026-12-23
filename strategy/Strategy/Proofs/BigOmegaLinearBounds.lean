module

public import Assumptions.Helpers
public import Strategy.Proofs.CanonicalForm
public import Strategy.Proofs.Phi3LinkingMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Unconditional Linear Lower Bounds on `Ω(n)` in Terms of `ω(n)` for Odd Perfect Numbers

Pure `ℕ`/`ℤ` formalization (zero `ℝ`, zero `sorry`, zero `axiom`, zero `native_decide`,
zero global `instance` [`IMP-06`]) of three unconditional theorems:

1. **`odd_perfect_not_three_dvd_bigOmega_ge_78_29`**:
   If `n` is an odd perfect number with `¬ (3 ∣ n)`, then `78 * omega n ≤ 29 * bigOmega n + 69`
   (i.e. `Ω(n) ≥ (78/29) ω(n) - 69/29`, beating Clayton–Hansen 2023 `51/19`).
2. **`odd_perfect_bigOmega_ge_51_19`**:
   For every odd perfect number `n`, `51 * omega n ≤ 19 * bigOmega n + 96`
   (i.e. `Ω(n) ≥ (51/19) ω(n) - 96/19`, beating Clayton–Hansen 2023 `99/37`).
3. **`descartesSpoof_violates_51_19`**:
   Descartes' spoof `198585576189 = 3² · 7² · 11² · 13² · 19² · 61` (`ω = 6`, `Ω = 11`)
   strictly violates the `51/19` bound (`19 * 11 + 96 = 305 < 306 = 51 * 6`), confirming
   the theorem is genuinely anti-spoof.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Part 1 — Elementary `bigOmega`, Factorization, and `σ`-Valuation Flux Helpers -/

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

private theorem one_le_sum_factorization_of_prime_mem {B : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hmem : p ∈ B) : 1 ≤ ∑ r ∈ B, p.factorization r := by
  calc 1 = p.factorization p := hp.factorization_self.symm
    _ ≤ ∑ r ∈ B, p.factorization r :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem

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

private theorem phi3_gt_one {q : ℕ} (hq : 5 ≤ q) : 1 < q ^ 2 + q + 1 := by nlinarith

private theorem phi3_ne_three {q : ℕ} (hq : 5 ≤ q) : q ^ 2 + q + 1 ≠ 3 := by nlinarith

private theorem phi3_div3_gt_one {q k : ℕ} (hq : 5 ≤ q) (hk : q ^ 2 + q + 1 = 3 * k) :
    1 < k := by nlinarith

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
        _ ≤ ∑ x ∈ A2, f x := Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    have h3 : 3 * A3.card ≤ ∑ x ∈ A3, f x := by
      calc 3 * A3.card = ∑ _x ∈ A3, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A3, f x := Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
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
        _ ≤ ∑ x ∈ A3, (f x - 1) :=
            Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    have h4 : 3 * A4.card ≤ ∑ x ∈ A4, (f x - 1) := by
      calc 3 * A4.card = ∑ _x ∈ A4, 3 := by simp [mul_comm]
        _ ≤ ∑ x ∈ A4, (f x - 1) :=
            Finset.sum_le_sum fun x hx ↦ by have := (Finset.mem_filter.mp hx).2; omega
    omega

private theorem sigma_one_prod_pow {S : Finset ℕ} (f : ℕ → ℕ) (hpr : ∀ q ∈ S, q.Prime) :
    σ 1 (∏ q ∈ S, q ^ f q) = ∏ q ∈ S, σ 1 (q ^ f q) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, isMultiplicative_sigma.map_one]
  | insert a S ha ih =>
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a S)
    have hS_pr : ∀ q ∈ S, q.Prime := fun q hq ↦ hpr q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (a ^ f a) (∏ q ∈ S, q ^ f q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : a ≠ q := fun h ↦ ha (h ▸ hq)
      exact ((Nat.coprime_primes ha_pr (hS_pr q hq)).mpr hne).pow _ _
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hS_pr]

private theorem sigma_one_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  exact sigma_one_prod_pow n.factorization fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem sigma_one_sq {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_pow_pos {q : ℕ} (hq : q.Prime) (e : ℕ) : 0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem add_one_dvd_sigma_one_odd_pow {p : ℕ} (hp : p.Prime) {α : ℕ} (hα : Odd α) :
    p + 1 ∣ σ 1 (p ^ α) := by
  rcases hα with ⟨k, rfl⟩
  rw [sigma_one_prime_pow hp]
  have hsum : ∀ m : ℕ, ∑ i ∈ range (2 * m + 2), p ^ i =
      (p + 1) * ∑ i ∈ range (m + 1), p ^ (2 * i) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero,
        pow_zero, pow_one, mul_one]
      ring
    | succ m ih =>
      have h1 : 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      have hpow : p ^ (2 * m + 2 + 1) = p * p ^ (2 * (m + 1)) := by
        have : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
        rw [this, pow_succ']
      have hpow2 : p ^ (2 * m + 2) = p ^ (2 * (m + 1)) := by congr 1
      rw [hpow, hpow2]
      ring
  have h2k : 2 * k + 1 + 1 = 2 * k + 2 := by omega
  rw [h2k]
  exact ⟨∑ i ∈ range (k + 1), p ^ (2 * i), hsum k⟩

/-- Fundamental `σ`-valuation flux inequality for an odd perfect number `n`. -/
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

/-- Basic factorization properties extracted from `OddPerfectParams n`. -/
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
  have hm_ne : P.m ≠ 0 := by
    have := P.hs_pos; have := P.hu_pos; have := P.hv_pos
    dsimp only [OddPerfectParams.m]; positivity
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

/-! ### Part 2 — Pure Linear Programming Closure Lemmas (`IMP-03` Clean) -/

private theorem lp_not_three_dvd
    (tA tB t2 s1 s2 s3 s4 EA EB ET2 α d1 om Om : ℕ)
    (hd1 : d1 = 0 ∨ d1 = 1)
    (hα : 1 ≤ α)
    (hom : om = 1 + tA + tB + t2 + s1 + s2 + s3 + s4)
    (hOm : Om = α + EA + EB + ET2 + 2 * (s1 + s2 + s3 + s4))
    (hs1 : s1 = tA + d1)
    (hs2 : s2 + d1 ≤ tB + 1)
    (hEA : 4 * tA ≤ EA)
    (hEB : 4 * tB ≤ EB)
    (hET2 : 4 * t2 ≤ ET2)
    (hQ0 : s2 + s3 ≤ EB + (1 - d1) * α)
    (hQT : s1 + 2 * s2 + 3 * s3 + 4 * s4 ≤ EA + EB + α) :
    78 * om ≤ 29 * Om + 69 := by
  rcases hd1 with rfl | rfl
  · simp only [Nat.sub_zero, one_mul] at hQ0
    linarith
  · simp only [Nat.sub_self, zero_mul, add_zero] at hQ0
    linarith

private theorem lp_three_dvd
    (s12 s22 s32_0 s32_122 s42 s21 s31 s41 aS bS cS aT bT cT t2 E1T E2T E0T ET2 e3 α
      d1 d2 d0 om Om : ℕ)
    (hd : (d1 = 0 ∧ d2 = 0 ∧ d0 = 0) ∨ (d1 = 1 ∧ d2 = 0 ∧ d0 = 0) ∨
          (d1 = 0 ∧ d2 = 1 ∧ d0 = 0) ∨ (d1 = 0 ∧ d2 = 0 ∧ d0 = 1))
    (hα : 1 ≤ α)
    (hom : om = 2 + (s12 + s22 + s32_0 + s32_122 + s42 + s21 + s31 + s41) + (aT + bT + cT + t2))
    (hOm : Om = α + e3 + 2 * (s12 + s22 + s32_0 + s32_122 + s42 + s21 + s31 + s41) +
      E1T + E2T + E0T + ET2)
    (hQ1 : s12 = aS + aT + d1)
    (hQ2 : s21 = bS + bT + d2)
    (hQS : aS + bS + cS = s21 + s31 + s41)
    (hE1 : 4 * aT ≤ E1T)
    (hE2 : 4 * bT ≤ E2T)
    (hE0 : 4 * cT ≤ E0T)
    (hET2 : 4 * t2 ≤ ET2)
    (hF3 : s21 + s31 + s41 ≤ e3)
    (hL1 : s22 ≤ cS + cT + d0)
    (hL2 : s22 + s31 ≤ 2 * (cS + cT + d0))
    (hM0 : 2 * s22 + 2 * s31 + s32_0 ≤ 3 * cS + cT + E0T + d0 * (α + 1))
    (hM2 : s21 + 2 * s32_122 ≤ 2 * bS + E2T + d2 * α)
    (hMT : s12 + 2 * s22 + 3 * s32_0 + 3 * s32_122 + 4 * s42 + s21 + 2 * s31 + 3 * s41 ≤
      2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) :
    51 * om ≤ 19 * Om + 96 := by
  have h102 : 102 * om ≤ 38 * Om + 192 := by
    have hcomb1 : 30 * (4 * aT) + 29 * (4 * bT) + 28 * (4 * cT) + 38 * (4 * t2) +
        38 * (s21 + s31 + s41) ≤
        30 * E1T + 29 * E2T + 28 * E0T + 38 * ET2 + 38 * e3 := by
      linarith only [hE1, hE2, hE0, hET2, hF3]
    have hcomb2 : 4 * s22 + 2 * (s22 + s31) + 2 * (2 * s22 + 2 * s31 + s32_0) +
        (s21 + 2 * s32_122) +
        8 * (s12 + 2 * s22 + 3 * s32_0 + 3 * s32_122 + 4 * s42 + s21 + 2 * s31 + 3 * s41) ≤
        4 * (cS + cT + d0) + 2 * (2 * (cS + cT + d0)) +
        2 * (3 * cS + cT + E0T + d0 * (α + 1)) + (2 * bS + E2T + d2 * α) +
        8 * (2 * (aS + bS + cS) + E1T + E2T + E0T + (d1 + d2 + d0) * α) := by
      linarith only [hL1, hL2, hM0, hM2, hMT]
    rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      linarith only [hcomb1, hcomb2, hQ1, hQ2, hQS, hom, hOm, hα]
  omega

/-! ### Part 3 — Theorem 1: Case `¬ (3 ∣ n)` (`78/29` Record Bound) -/

/-- **Record Theorem 1 (`3 ∤ n`)**: Every odd perfect number `n` not divisible by `3`
satisfies `78 * omega n ≤ 29 * bigOmega n + 69` (`Ω(n) ≥ (78/29) ω(n) - 69/29`),
strictly beating Clayton–Hansen (2023) `51/19`. -/
theorem odd_perfect_not_three_dvd_bigOmega_ge_78_29
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ (3 ∣ n)) :
    78 * omega n ≤ 29 * bigOmega n + 69 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp_mem, hp_fact, hα_pos, hpr, heven, hphi_mem⟩ :=
    odd_perfect_basic_props hodd hperf P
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
      have hα_odd : Odd P.α := Nat.odd_iff.mpr (by have := P.hα4; omega)
      have hdiv : 3 ∣ σ 1 (P.p ^ P.α) :=
        dvd_trans (by omega : 3 ∣ P.p + 1) (add_one_dvd_sigma_one_odd_pow P.hp_prime hα_odd)
      have hσn : σ 1 n = 2 * n := by
        rw [sigma_one_apply]
        exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
      have hσ_dvd : σ 1 (P.p ^ P.α) ∣ 2 * n := by
        rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne, ← hp_fact]
        exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hp_mem
      have h3_2n : 3 ∣ 2 * n := dvd_trans hdiv hσ_dvd
      exact h3 ((Nat.prime_three.dvd_mul.mp h3_2n).resolve_left (by decide))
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
      have h3mem : 3 ∈ n.primeFactors := hphi_mem q hq_mem hfq 3 Nat.prime_three h3dvd
      exact h3 (Nat.dvd_of_mem_primeFactors h3mem)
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
      · exfalso
        have h1 : 1 ≤ q := by have := (hpr q hq_mem).2.2; omega
        exact phi3_not_sq h1 (by rw [hcd, sq])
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
          have hr1_Q1 : r₁ ∈ Q1 := by by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨h1Q, hn⟩)
          have hr2_Q1 : r₂ ∈ Q1 := by by_contra hn; exact h2 (Finset.mem_sdiff.mpr ⟨h2Q, hn⟩)
          have hr3_Q1 : r₃ ∈ Q1 := by by_contra hn; exact h3' (Finset.mem_sdiff.mpr ⟨h3Q, hn⟩)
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
      _ ≤ ∑ r ∈ Q0, n.factorization r := sigma_valuation_flux hodd hperf hsubA hsubB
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
      _ ≤ ∑ r ∈ Q, n.factorization r := sigma_valuation_flux hodd hperf hS_sub hQ_sub
  have hTA_sub_F : TA ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).1⟩
  have hTB_sub_F : TB ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).1⟩
  have hEA : 4 * TA.card ≤ ∑ r ∈ TA, n.factorization r := by
    calc 4 * TA.card = ∑ _r ∈ TA, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ TA, n.factorization r := Finset.sum_le_sum fun r hr ↦ by
          have hr_F := hTA_sub_F hr
          have hr_mod := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).2
          have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
            have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
          rcases (heven r hr_F).1 with ⟨k, hk⟩
          have hge2 := (heven r hr_F).2; omega
  have hEB : 4 * TB.card ≤ ∑ r ∈ TB, n.factorization r := by
    calc 4 * TB.card = ∑ _r ∈ TB, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ TB, n.factorization r := Finset.sum_le_sum fun r hr ↦ by
          have hr_F := hTB_sub_F hr
          have hr_mod := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).2
          have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
            have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
          rcases (heven r hr_F).1 with ⟨k, hk⟩
          have hge2 := (heven r hr_F).2; omega
  have hET2 : 4 * T2.card ≤ ∑ r ∈ T2, n.factorization r := by
    calc 4 * T2.card = ∑ _r ∈ T2, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ T2, n.factorization r := Finset.sum_le_sum fun r hr ↦ by
          have hr_F := (Finset.mem_filter.mp hr).1
          have hne2 := (Finset.mem_filter.mp hr).2.2
          rcases (heven r hr_F).1 with ⟨k, hk⟩
          have hge2 := (heven r hr_F).2; omega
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
  have hom : omega n = 1 + TA.card + TB.card + T2.card +
      S1.card + S2.card + S3.card + S4.card := by
    unfold omega
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp only [F] at hF_card
    omega
  have hOm : bigOmega n = P.α + (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) +
      (∑ r ∈ T2, n.factorization r) + 2 * (S1.card + S2.card + S3.card + S4.card) := by
    rw [bigOmega_eq_sum_factorization hn_ne, ← Finset.add_sum_erase _ _ hp_mem, hp_fact]
    dsimp only [F] at hF_sum
    omega
  exact lp_not_three_dvd TA.card TB.card T2.card S1.card S2.card S3.card S4.card
    (∑ r ∈ TA, n.factorization r) (∑ r ∈ TB, n.factorization r) (∑ r ∈ T2, n.factorization r)
    P.α d1 (omega n) (bigOmega n)
    hd1 hα_pos hom hOm hQ1_eq_d1 hs2_ineq hEA hEB hET2 hflux_Q0 hflux_QT

/-! ### Part 4 — Modular Linking & Co-Linking Sub-Lemmas for Case `3 ∣ n` -/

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

/-- Every element `w ∈ S_{3,2}^{(122)}` has at least 2 prime factors (with multiplicity) in `Q₂`. -/
private theorem s32_122_q2_ge_two {Q Q1 Q2 Q0 : Finset ℕ}
    (hQ0 : Q0 = Q \ (Q1 ∪ Q2))
    (hQ1_is : ∀ r ∈ Q1, IsQ1Prime r) (hQ2_is : ∀ r ∈ Q2, IsQ2Prime r)
    {w : ℕ} (hw3 : w % 3 = 2) (hbo3 : bigOmega (w ^ 2 + w + 1) = 3)
    (hphiQ : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ w ^ 2 + w + 1 → r ∈ Q)
    (hnoQ0 : ∀ r ∈ Q0, ¬ (r ∣ w ^ 2 + w + 1)) :
    2 ≤ ∑ r ∈ Q2, (w ^ 2 + w + 1).factorization r := by
  obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hprod⟩ :=
    exists_mul_three_of_bigOmega_eq_three (by positivity) hbo3
  have hndvd3 : ¬ (3 ∣ w ^ 2 + w + 1) := fun h ↦ by have := (three_dvd_phi3_iff w).mp h; omega
  have hQ12 : ∀ {r : ℕ}, r.Prime → r ∣ w ^ 2 + w + 1 → r ∈ Q1 ∨ r ∈ Q2 := by
    intro r hr hdvd
    have hrQ : r ∈ Q := hphiQ r hr (fun h ↦ hndvd3 (h ▸ hdvd)) hdvd
    by_contra hnot
    have hnot12 : r ∉ Q1 ∪ Q2 := fun hm ↦ hnot (Finset.mem_union.mp hm)
    exact hnoQ0 r (hQ0 ▸ Finset.mem_sdiff.mpr ⟨hrQ, hnot12⟩) hdvd
  have h1 := hQ12 hr₁ ⟨r₂ * r₃, by linarith⟩
  have h2 := hQ12 hr₂ ⟨r₁ * r₃, by linarith⟩
  have h3 := hQ12 hr₃ ⟨r₁ * r₂, by linarith⟩
  rw [hprod, sum_factorization_mul Q2 (mul_ne_zero hr₁.ne_zero hr₂.ne_zero) hr₃.ne_zero,
    sum_factorization_mul Q2 hr₁.ne_zero hr₂.ne_zero]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  · exact absurd hprod (no_phi3_eq_prod_three_Q111_Q112_Q222
      (Or.inl ⟨hQ1_is r₁ h1, hQ1_is r₂ h2, hQ1_is r₃ h3⟩))
  · exact absurd hprod (no_phi3_eq_prod_three_Q111_Q112_Q222
      (Or.inr (Or.inl ⟨hQ1_is r₁ h1, hQ1_is r₂ h2, hQ2_is r₃ h3⟩)))
  · exact absurd (by linarith : w ^ 2 + w + 1 = r₁ * r₃ * r₂)
      (no_phi3_eq_prod_three_Q111_Q112_Q222
        (Or.inr (Or.inl ⟨hQ1_is r₁ h1, hQ1_is r₃ h3, hQ2_is r₂ h2⟩)))
  · have a := one_le_sum_factorization_of_prime_mem hr₂ h2
    have b := one_le_sum_factorization_of_prime_mem hr₃ h3
    omega
  · exact absurd (by linarith : w ^ 2 + w + 1 = r₂ * r₃ * r₁)
      (no_phi3_eq_prod_three_Q111_Q112_Q222
        (Or.inr (Or.inl ⟨hQ1_is r₂ h2, hQ1_is r₃ h3, hQ2_is r₁ h1⟩)))
  · have a := one_le_sum_factorization_of_prime_mem hr₁ h1
    have b := one_le_sum_factorization_of_prime_mem hr₃ h3
    omega
  · have a := one_le_sum_factorization_of_prime_mem hr₁ h1
    have b := one_le_sum_factorization_of_prime_mem hr₂ h2
    omega
  · exact absurd hprod (no_phi3_eq_prod_three_Q111_Q112_Q222
      (Or.inr (Or.inr ⟨hQ2_is r₁ h1, hQ2_is r₂ h2, hQ2_is r₃ h3⟩)))

/-- Standalone linking & co-linking theorem establishing `(L1)`, `(L2)`, and the fiberwise
`Q₀`-surplus inequality for `S_{2,2} ∪ S_{3,1} → Q₀`. -/
private theorem s22_s31_linking_bounds {Q Q1 Q2 Q0 S22 S31 : Finset ℕ}
    (hQ0 : Q0 = Q \ (Q1 ∪ Q2))
    (hQ_pr : ∀ r ∈ Q, r.Prime)
    (hQ1_is : ∀ r ∈ Q1, IsQ1Prime r) (hQ2_is : ∀ r ∈ Q2, IsQ2Prime r)
    (hS22_pr : ∀ v ∈ S22, v.Prime ∧ Odd v ∧ 5 ≤ v ∧ v % 3 = 2 ∧ bigOmega (v ^ 2 + v + 1) = 2 ∧
      ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ v ^ 2 + v + 1 → r ∈ Q)
    (hS31_pr : ∀ a ∈ S31, a.Prime ∧ Odd a ∧ 5 ≤ a ∧ a % 3 = 1 ∧ bigOmega (a ^ 2 + a + 1) = 3 ∧
      ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ a ^ 2 + a + 1 → r ∈ Q) :
    S22.card ≤ Q0.card ∧
    S22.card + S31.card ≤ 2 * Q0.card ∧
    2 * (S22.card + S31.card) ≤
      (∑ p ∈ S22 ∪ S31, ∑ r ∈ Q0, (p ^ 2 + p + 1).factorization r) + Q0.card := by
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
  -- `(L1)`: `ℓ` injective on `S22`
  have hL1 : S22.card ≤ Q0.card := by
    refine Finset.card_le_card_of_injOn ℓ (fun v hv ↦ hℓ_maps v (Finset.mem_union_left S31 hv)) ?_
    intro v₁ hv₁ v₂ hv₂ heq
    have u1 := hS22_up v₁ hv₁
    have u2 := hS22_up v₂ hv₂
    have p1 := hS22_pr v₁ hv₁
    have p2 := hS22_pr v₂ hv₂
    by_cases h1 : (v₁ ^ 2 + v₁ + 1) / (v₁ ^ 2 + v₁ + 1).minFac ∈ Q2 <;>
    by_cases h2 : (v₂ ^ 2 + v₂ + 1) / (v₂ ^ 2 + v₂ + 1).minFac ∈ Q2
    · rw [(u1.2.2.2.2.2.2.1 h1).1, (u2.2.2.2.2.2.2.1 h2).1] at heq
      have hiso := swap_exact_and_isolation p1.1 p1.2.1 p1.2.2.2.1
        u1.2.1 u1.1 u1.2.2.1 u1.2.2.2.1 (hQ2_is _ h1)
      exact (hiso.2.1 p2.1 p2.2.1 p2.2.2.2.1 u2.2.1 (heq ▸ u2.2.2.1) (heq ▸ u2.2.2.2.1) (hQ2_is _ h2)).symm
    · exfalso
      rw [(u1.2.2.2.2.2.2.1 h1).1, (u2.2.2.2.2.2.2.2 h2).1] at heq
      have hiso := swap_exact_and_isolation p1.1 p1.2.1 p1.2.2.2.1
        u1.2.1 u1.1 u1.2.2.1 u1.2.2.2.1 (hQ2_is _ h1)
      exact hiso.2.2.1 p2.1 p2.2.1 p2.2.2.2.1 u2.1 (heq ▸ u2.2.2.1) (heq ▸ u2.2.2.2.1)
    · exfalso
      rw [(u1.2.2.2.2.2.2.2 h1).1, (u2.2.2.2.2.2.2.1 h2).1] at heq
      have hiso := swap_exact_and_isolation p2.1 p2.2.1 p2.2.2.2.1
        u2.2.1 u2.1 u2.2.2.1 u2.2.2.2.1 (hQ2_is _ h2)
      exact hiso.2.2.1 p1.1 p1.2.1 p1.2.2.2.1 u1.1 (heq.symm ▸ u1.2.2.1) (heq.symm ▸ u1.2.2.2.1)
    · rw [(u1.2.2.2.2.2.2.2 h1).1, (u2.2.2.2.2.2.2.2 h2).1] at heq
      exact lemma_3_5 p1.1 p2.1 p1.2.1 p2.2.1 p1.2.2.2.1 p2.2.2.2.1
        u1.2.1 u1.1 u2.1 u1.2.2.1 (heq ▸ u2.2.2.1) u1.2.2.2.1 (heq ▸ u2.2.2.2.1)
  have hge1_u : ∀ {u x : ℕ}, u ∈ Q0 → x ∈ L → ℓ x = u →
      1 ≤ ∑ r ∈ Q0, (x ^ 2 + x + 1).factorization r := by
    intro u x huQ0 hx hlx
    have hu_pr : u.Prime := hQ_pr u (Finset.mem_sdiff.mp (hQ0 ▸ huQ0)).1
    rcases Finset.mem_union.mp hx with hv | ha
    · have uv := hS22_up x hv
      have hmul := uv.2.2.2.1
      by_cases hc : (x ^ 2 + x + 1) / (x ^ 2 + x + 1).minFac ∈ Q2
      · have heu : (x ^ 2 + x + 1).minFac = u := by rw [← (uv.2.2.2.2.2.2.1 hc).1, hlx]
        exact one_le_sum_factorization_of_dvd (by positivity) hu_pr huQ0
          ⟨(x ^ 2 + x + 1) / (x ^ 2 + x + 1).minFac, by rw [← heu, mul_comm]; exact hmul⟩
      · have heu : (x ^ 2 + x + 1) / (x ^ 2 + x + 1).minFac = u := by
          rw [← (uv.2.2.2.2.2.2.2 hc).1, hlx]
        exact one_le_sum_factorization_of_dvd (by positivity) hu_pr huQ0
          ⟨(x ^ 2 + x + 1).minFac, by rw [← heu]; exact hmul⟩
    · have ua := hS31_up x ha
      have hmul := ua.2.2.2.1
      have heu : ((x ^ 2 + x + 1) / 3) / ((x ^ 2 + x + 1) / 3).minFac = u := by
        rw [← ua.2.2.2.2.2.2, hlx]
      have hdiv : x ^ 2 + x + 1 = u * (3 * ((x ^ 2 + x + 1) / 3).minFac) := by
        rw [← heu, mul_left_comm, ← mul_assoc]
        exact hmul
      exact one_le_sum_factorization_of_dvd (by positivity) hu_pr huQ0
        ⟨3 * ((x ^ 2 + x + 1) / 3).minFac, hdiv⟩
  have hpair : ∀ {u p₁ p₂ : ℕ}, p₁ ∈ L → p₂ ∈ L → p₁ ≠ p₂ → ℓ p₁ = u → ℓ p₂ = u →
      LinksNonSwap p₁ u ∧ LinksNonSwap p₂ u ∧
      3 ≤ (∑ r ∈ Q0, (p₁ ^ 2 + p₁ + 1).factorization r) +
          (∑ r ∈ Q0, (p₂ ^ 2 + p₂ + 1).factorization r) := by
    intro u p₁ p₂ hp₁ hp₂ hne he1 he2
    have hnot_swap : ∀ {v w : ℕ}, v ∈ S22 → w ∈ L → v ≠ w → ℓ v = u → ℓ w = u →
        (v ^ 2 + v + 1) / (v ^ 2 + v + 1).minFac ∉ Q2 := by
      intro v w hv hw hvw hlv hlw hcQ2
      have uv := hS22_up v hv
      have pv := hS22_pr v hv
      have hu_eq : (v ^ 2 + v + 1).minFac = u := by rw [← (uv.2.2.2.2.2.2.1 hcQ2).1, hlv]
      have hiso := swap_exact_and_isolation pv.1 pv.2.1 pv.2.2.2.1
        uv.2.1 uv.1 uv.2.2.1 uv.2.2.2.1 (hQ2_is _ hcQ2)
      rcases Finset.mem_union.mp hw with hw22 | hw31
      · have uw := hS22_up w hw22
        have pw := hS22_pr w hw22
        by_cases hwc : (w ^ 2 + w + 1) / (w ^ 2 + w + 1).minFac ∈ Q2
        · have hew : (w ^ 2 + w + 1).minFac = (v ^ 2 + v + 1).minFac := by
            rw [← (uw.2.2.2.2.2.2.1 hwc).1, hlw, ← hu_eq]
          exact hvw (hiso.2.1 pw.1 pw.2.1 pw.2.2.2.1 uw.2.1
            (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1) (hQ2_is _ hwc)).symm
        · have hew : (w ^ 2 + w + 1) / (w ^ 2 + w + 1).minFac = (v ^ 2 + v + 1).minFac := by
            rw [← (uw.2.2.2.2.2.2.2 hwc).1, hlw, ← hu_eq]
          exact hiso.2.2.1 pw.1 pw.2.1 pw.2.2.2.1 uw.1 (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1)
      · have uw := hS31_up w hw31
        have pw := hS31_pr w hw31
        have hew : ((w ^ 2 + w + 1) / 3) / ((w ^ 2 + w + 1) / 3).minFac = (v ^ 2 + v + 1).minFac := by
          rw [← uw.2.2.2.2.2.2, hlw, ← hu_eq]
        exact hiso.2.2.2 pw.1 pw.2.1 pw.2.2.2.1 uw.1 (hew ▸ uw.2.2.1) (hew ▸ uw.2.2.2.1)
    have hlink_of : ∀ {p q : ℕ}, p ∈ L → q ∈ L → p ≠ q → ℓ p = u → ℓ q = u → LinksNonSwap p u := by
      intro p q hp hq hpq hlp hlq
      rcases Finset.mem_union.mp hp with hv | ha
      · have hc := hnot_swap hv hq hpq hlp hlq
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
    have hl1 := hlink_of hp₁ hp₂ hne he1 he2
    have hl2 := hlink_of hp₂ hp₁ hne.symm he2 he1
    have huQ0 : u ∈ Q0 := he1 ▸ hℓ_maps p₁ hp₁
    have hu_pr : u.Prime := hQ_pr u (Finset.mem_sdiff.mp (hQ0 ▸ huQ0)).1
    have h1_ge := hge1_u huQ0 hp₁ he1
    have h2_ge := hge1_u huQ0 hp₂ he2
    have hsum3 : 3 ≤ (∑ r ∈ Q0, (p₁ ^ 2 + p₁ + 1).factorization r) +
        (∑ r ∈ Q0, (p₂ ^ 2 + p₂ + 1).factorization r) := by
      have hmixed : ∀ {a v : ℕ}, a ∈ S31 → v ∈ S22 → a ≠ v → ℓ a = u → ℓ v = u →
          3 ≤ (∑ r ∈ Q0, (a ^ 2 + a + 1).factorization r) +
              (∑ r ∈ Q0, (v ^ 2 + v + 1).factorization r) := by
        intro a v ha hv hav hla hlv
        have hcv := hnot_swap hv (Finset.mem_union_right S22 ha) hav.symm hlv hla
        have uv := hS22_up v hv; have pv := hS22_pr v hv
        have ua := hS31_up a ha; have pa := hS31_pr a ha
        have heu_v : (v ^ 2 + v + 1) / (v ^ 2 + v + 1).minFac = u := by
          rw [← (uv.2.2.2.2.2.2.2 hcv).1, hlv]
        have heu_a : ((a ^ 2 + a + 1) / 3) / ((a ^ 2 + a + 1) / 3).minFac = u := by
          rw [← ua.2.2.2.2.2.2, hla]
        have ha_ge := hge1_u huQ0 (Finset.mem_union_right S22 ha) hla
        have hv_ge := hge1_u huQ0 (Finset.mem_union_left S31 hv) hlv
        have hcol := (lemma_4_1_and_colink pa.1 pa.2.1 pa.2.2.2.1 pv.1 pv.2.1 pv.2.2.2.1
          hu_pr ua.1 uv.1 (heu_a ▸ ua.2.2.1) (heu_v ▸ uv.2.2.1)
          (heu_a ▸ ua.2.2.2.1) (heu_v ▸ uv.2.2.2.1)).2
        rcases hcol with ⟨hr1, hr2⟩ | ⟨hr'1, hr'2⟩
        · have hrQ0 := hQ0_of ua.2.2.2.2.2.1 hr1 hr2
          have h2a : 2 ≤ ∑ x ∈ Q0, (a ^ 2 + a + 1).factorization x := by
            rw [ua.2.2.2.1, heu_a,
              sum_factorization_mul Q0 (mul_ne_zero (by decide) hu_pr.ne_zero) ua.1.ne_zero,
              sum_factorization_mul Q0 (by decide) hu_pr.ne_zero]
            have := one_le_sum_factorization_of_prime_mem hu_pr huQ0
            have := one_le_sum_factorization_of_prime_mem ua.1 hrQ0
            omega
          omega
        · have hr'Q0 := hQ0_of uv.2.2.2.2.2.1 hr'1 hr'2
          have h2v : 2 ≤ ∑ x ∈ Q0, (v ^ 2 + v + 1).factorization x := by
            rw [uv.2.2.2.1, heu_v, sum_factorization_mul Q0 hu_pr.ne_zero uv.1.ne_zero]
            have := one_le_sum_factorization_of_prime_mem hu_pr huQ0
            have := one_le_sum_factorization_of_prime_mem uv.1 hr'Q0
            omega
          omega
      rcases Finset.mem_union.mp hp₁ with hv₁ | ha₁ <;>
      rcases Finset.mem_union.mp hp₂ with hv₂ | ha₂
      · exfalso
        rcases hl1 with ⟨hp1, ho1, hm1, r₁, hr₁, hlt1, h1⟩ | ⟨_, _, hm1, _⟩
        · rcases hl2 with ⟨hp2, ho2, hm2, r₂, hr₂, hlt2, h2⟩ | ⟨_, _, hm2, _⟩
          · exact hne (lemma_3_5 hp1 hp2 ho1 ho2 hm1 hm2 hu_pr hr₁ hr₂ hlt1 hlt2 h1 h2)
          · have := (hS22_pr p₂ hv₂).2.2.2.1; omega
        · have := (hS22_pr p₁ hv₁).2.2.2.1; omega
      · have h := hmixed ha₂ hv₁ hne.symm he2 he1; omega
      · exact hmixed ha₁ hv₂ hne he1 he2
      · have ua1 := hS31_up p₁ ha₁; have pa1 := hS31_pr p₁ ha₁
        have ua2 := hS31_up p₂ ha₂; have pa2 := hS31_pr p₂ ha₂
        have heu1 : ((p₁ ^ 2 + p₁ + 1) / 3) / ((p₁ ^ 2 + p₁ + 1) / 3).minFac = u := by
          rw [← ua1.2.2.2.2.2.2, he1]
        have heu2 : ((p₂ ^ 2 + p₂ + 1) / 3) / ((p₂ ^ 2 + p₂ + 1) / 3).minFac = u := by
          rw [← ua2.2.2.2.2.2.2, he2]
        have hcol := (lemma_4_2_and_colink pa1.1 pa2.1 pa1.2.1 pa2.2.1 pa1.2.2.2.1 pa2.2.2.2.1 hne
          hu_pr ua1.1 ua2.1 (heu1 ▸ ua1.2.2.1) (heu2 ▸ ua2.2.2.1)
          (heu1 ▸ ua1.2.2.2.1) (heu2 ▸ ua2.2.2.2.1)).2
        rcases hcol with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · have hrQ0 := hQ0_of ua1.2.2.2.2.2.1 hr1 hr2
          have h2a : 2 ≤ ∑ x ∈ Q0, (p₁ ^ 2 + p₁ + 1).factorization x := by
            rw [ua1.2.2.2.1, heu1,
              sum_factorization_mul Q0 (mul_ne_zero (by decide) hu_pr.ne_zero) ua1.1.ne_zero,
              sum_factorization_mul Q0 (by decide) hu_pr.ne_zero]
            have := one_le_sum_factorization_of_prime_mem hu_pr huQ0
            have := one_le_sum_factorization_of_prime_mem ua1.1 hrQ0
            omega
          omega
        · have hrQ0 := hQ0_of ua2.2.2.2.2.2.1 hr1 hr2
          have h2b : 2 ≤ ∑ x ∈ Q0, (p₂ ^ 2 + p₂ + 1).factorization x := by
            rw [ua2.2.2.2.1, heu2,
              sum_factorization_mul Q0 (mul_ne_zero (by decide) hu_pr.ne_zero) ua2.1.ne_zero,
              sum_factorization_mul Q0 (by decide) hu_pr.ne_zero]
            have := one_le_sum_factorization_of_prime_mem hu_pr huQ0
            have := one_le_sum_factorization_of_prime_mem ua2.1 hrQ0
            omega
          omega
    exact ⟨hl1, hl2, hsum3⟩
  have hfiber : ∀ u ∈ Q0,
      (L.filter (fun p ↦ ℓ p = u)).card ≤ 2 ∧
      2 * (L.filter (fun p ↦ ℓ p = u)).card ≤
        (∑ p ∈ L.filter (fun p ↦ ℓ p = u), ∑ r ∈ Q0, (p ^ 2 + p + 1).factorization r) + 1 := by
    intro u huQ0
    set Fu := L.filter (fun p ↦ ℓ p = u)
    have hu_pr : u.Prime := hQ_pr u (Finset.mem_sdiff.mp (hQ0 ▸ huQ0)).1
    have hcard_le : Fu.card ≤ 2 := by
      refine card_le_two_of_triple fun x hx y hy z hz ↦ ?_
      by_contra hne
      have hxy : x ≠ y := fun h ↦ hne (Or.inl h)
      have hxz : x ≠ z := fun h ↦ hne (Or.inr (Or.inl h))
      have hyz : y ≠ z := fun h ↦ hne (Or.inr (Or.inr h))
      have h1 := (hpair (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).1
      have h2 := (hpair (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1 hyz
        (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2).1
      have h3 := (hpair (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hx).1 hxz.symm
        (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp hx).2).1
      exact hne (fiber_card_le_two hu_pr h1 h2 h3)
    refine ⟨hcard_le, ?_⟩
    have hc_cases : Fu.card = 0 ∨ Fu.card = 1 ∨ Fu.card = 2 := by omega
    rcases hc_cases with h0 | h1 | h2
    · omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_Fu : p ∈ Fu := hp_eq ▸ Finset.mem_singleton_self p
      have hge1 := hge1_u huQ0 (Finset.mem_filter.mp hp_Fu).1 (Finset.mem_filter.mp hp_Fu).2
      rw [h1, hp_eq, Finset.sum_singleton]
      omega
    · obtain ⟨p₁, p₂, hne, hp_eq⟩ := Finset.card_eq_two.mp h2
      have hp1_Fu : p₁ ∈ Fu := hp_eq ▸ Finset.mem_insert_self p₁ {p₂}
      have hp2_Fu : p₂ ∈ Fu := hp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂)
      have h3 := (hpair (Finset.mem_filter.mp hp1_Fu).1 (Finset.mem_filter.mp hp2_Fu).1
        hne (Finset.mem_filter.mp hp1_Fu).2 (Finset.mem_filter.mp hp2_Fu).2).2.2
      rw [h2, hp_eq, Finset.sum_pair hne]
      omega
  have hL2 : S22.card + S31.card ≤ 2 * Q0.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    calc L.card = ∑ u ∈ Q0, (L.filter (fun p ↦ ℓ p = u)).card :=
          Finset.card_eq_sum_card_fiberwise hℓ_maps
      _ ≤ ∑ _u ∈ Q0, 2 := Finset.sum_le_sum fun u hu ↦ (hfiber u hu).1
      _ = 2 * Q0.card := by simp [mul_comm]
  have hM0_core : 2 * (S22.card + S31.card) ≤
      (∑ p ∈ L, ∑ r ∈ Q0, (p ^ 2 + p + 1).factorization r) + Q0.card := by
    rw [← Finset.card_union_of_disjoint hdisj, Finset.card_eq_sum_card_fiberwise hℓ_maps,
      Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hℓ_maps, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun u hu ↦ (hfiber u hu).2
  exact ⟨hL1, hL2, hM0_core⟩

/-- Pointwise `Q`-multiplicity sum of `q² + q + 1` when `q % 3 = 2`. -/
private theorem phi3_mod2_sum_Q {Q : Finset ℕ} {q : ℕ} (hq3 : q % 3 = 2)
    (hphiQ : ∀ r : ℕ, r.Prime → r ≠ 3 → r ∣ q ^ 2 + q + 1 → r ∈ Q) :
    ∑ r ∈ Q, (q ^ 2 + q + 1).factorization r = bigOmega (q ^ 2 + q + 1) := by
  refine sum_factorization_eq_bigOmega_of_subset (by positivity) fun r hr ↦ ?_
  have hr_pr := Nat.prime_of_mem_primeFactors hr
  have hr_dvd := Nat.dvd_of_mem_primeFactors hr
  have hr_ne3 : r ≠ 3 := fun h ↦ by have := (three_dvd_phi3_iff q).mp (h ▸ hr_dvd); omega
  exact hphiQ r hr_pr hr_ne3 hr_dvd

/-- Pointwise `Q`-multiplicity sum of `q² + q + 1` when `q % 3 = 1` and `3 ∉ Q`. -/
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

/-! ### Part 5 — Theorem 2: General Unconditional `51/19` Record Bound -/

/-- Case `3 ∣ n` of the `51/19` bound. -/
private theorem odd_perfect_three_dvd_bigOmega_ge_51_19
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : 3 ∣ n) :
    51 * omega n ≤ 19 * bigOmega n + 96 := by
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp_mem, hp_fact, hα_pos, hpr, heven, hphi_mem⟩ :=
    odd_perfect_basic_props hodd hperf P
  have hp_ne3 : P.p ≠ 3 := by have := P.hp4; omega
  have h3_mem : 3 ∈ n.primeFactors :=
    (Nat.mem_primeFactors_of_ne_zero hn_ne).mpr ⟨Nat.prime_three, h3⟩
  have h3_in_erase : 3 ∈ n.primeFactors.erase P.p :=
    Finset.mem_erase.mpr ⟨hp_ne3.symm, h3_mem⟩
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
  have hT_ge4 : ∀ q ∈ T, 4 ≤ n.factorization q := by
    intro q hq
    have hq_F := (Finset.mem_filter.mp hq).1
    have hne2 := (Finset.mem_filter.mp hq).2
    rcases (hF_props q hq_F).2.2.2.2.1 with ⟨k, hk⟩
    have hge2 := (hF_props q hq_F).2.2.2.2.2
    omega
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
    exact hS_phi_in_Q q hq_S _ (hQ1_isQ1 _ hr).1 (phi3_ne_three hq5) (dvd_refl _)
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
  set S32_0 := S32.filter (fun w ↦ ∃ r ∈ Q0, r ∣ w ^ 2 + w + 1)
  set S32_122 := S32.filter (fun w ↦ ¬ ∃ r ∈ Q0, r ∣ w ^ 2 + w + 1)
  have hS32_card : S32.card = S32_0.card + S32_122.card :=
    (card_and_sum_filter_add_not S32 (fun w ↦ ∃ r ∈ Q0, r ∣ w ^ 2 + w + 1) (fun _ ↦ 0)).1.symm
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
  -- Partitions of `S_mod2` and `S_mod1`
  have hSm2_p4 := filter_partition_four S_mod2 (fun q ↦ bigOmega (q ^ 2 + q + 1)) fun q hq ↦
    bigOmega_ge_one_of_gt_one (phi3_gt_one (hF_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.1)
  have hSm1_p3 := filter_partition_three S_mod1 (fun q ↦ bigOmega (q ^ 2 + q + 1)) fun q hq ↦ by
    have hq5 := (hF_props q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.1
    rcases (three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp hq).2 with ⟨k, hk⟩
    have hk1 : 1 < k := phi3_div3_gt_one hq5 hk
    have hkg := bigOmega_ge_one_of_gt_one hk1
    rw [hk, bigOmega_mul (by decide) (by omega), bigOmega_prime Nat.prime_three]
    omega
  have hSm2_card : S_mod2.card = S12.card + S22.card + S32.card + S42.card := hSm2_p4.1
  have hSm2_lb : S12.card + 2 * S22.card + 3 * S32.card + 4 * S42.card ≤
      ∑ q ∈ S_mod2, bigOmega (q ^ 2 + q + 1) := hSm2_p4.2
  have hSm1_card : S_mod1.card = S21.card + S31.card + S41.card := hSm1_p3.1
  have hSm1_lb : S21.card + 2 * S31.card + 3 * S41.card ≤
      ∑ q ∈ S_mod1, (bigOmega (q ^ 2 + q + 1) - 1) := hSm1_p3.2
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
  have hS_card : S.card = S12.card + S22.card + S32_0.card + S32_122.card + S42.card +
      S21.card + S31.card + S41.card := by
    rw [hS_split, Finset.card_union_of_disjoint hS_disj_12, hSm2_card, hSm1_card, hS32_card]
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
  have hE1 : 4 * QT1.card ≤ ∑ r ∈ QT1, n.factorization r := by
    calc 4 * QT1.card = ∑ _r ∈ QT1, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ QT1, n.factorization r :=
        Finset.sum_le_sum fun r hr ↦ hT_ge4 r (Finset.mem_inter.mp hr).2
  have hE2 : 4 * QT2.card ≤ ∑ r ∈ QT2, n.factorization r := by
    calc 4 * QT2.card = ∑ _r ∈ QT2, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ QT2, n.factorization r :=
        Finset.sum_le_sum fun r hr ↦ hT_ge4 r (Finset.mem_inter.mp hr).2
  have hE0 : 4 * QT0.card ≤ ∑ r ∈ QT0, n.factorization r := by
    calc 4 * QT0.card = ∑ _r ∈ QT0, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ QT0, n.factorization r :=
        Finset.sum_le_sum fun r hr ↦ hT_ge4 r (Finset.mem_inter.mp hr).2
  have hET2 : 4 * T2.card ≤ ∑ r ∈ T2, n.factorization r := by
    calc 4 * T2.card = ∑ _r ∈ T2, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ T2, n.factorization r :=
        Finset.sum_le_sum fun r hr ↦ hT_ge4 r (Finset.mem_filter.mp hr).1
  have hF3 : S21.card + S31.card + S41.card ≤ n.factorization 3 := by
    rw [← hSm1_p3.1]
    have hsubA : S_mod1 ⊆ n.primeFactors := fun q hq ↦ hS_sub_n (Finset.mem_filter.mp hq).1
    have hsubB : ({3} : Finset ℕ) ⊆ n.primeFactors := Finset.singleton_subset_iff.mpr h3_mem
    calc S_mod1.card = ∑ _q ∈ S_mod1, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ q ∈ S_mod1, ∑ r ∈ ({3} : Finset ℕ), (σ 1 (q ^ n.factorization q)).factorization r := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqS := (Finset.mem_filter.mp hq).1
        rw [Finset.sum_singleton, (Finset.mem_filter.mp hqS).2, sigma_one_sq (hpr q (hS_sub_n hqS)).1]
        exact (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).mp
          ((three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp hq).2)
      _ ≤ ∑ r ∈ ({3} : Finset ℕ), n.factorization r := sigma_valuation_flux hodd hperf hsubA hsubB
      _ = n.factorization 3 := Finset.sum_singleton _ _
  -- Apply modular linking & co-linking theorem for `(L1)`, `(L2)`, `(M0+)`
  obtain ⟨hL1_raw, hL2_raw, hM0_core⟩ := s22_s31_linking_bounds (Q := Q) (Q1 := Q1) (Q2 := Q2)
    (Q0 := Q0) (S22 := S22) (S31 := S31) rfl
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
  have hL1 : S22.card ≤ QS0.card + QT0.card + d0 := by omega
  have hL2 : S22.card + S31.card ≤ 2 * (QS0.card + QT0.card + d0) := by omega
  have hM0 : 2 * S22.card + 2 * S31.card + S32_0.card ≤
      3 * QS0.card + QT0.card + (∑ r ∈ QT0, n.factorization r) + d0 * (P.α + 1) := by
    have hL_S32_disj : Disjoint (S22 ∪ S31) S32_0 := Finset.disjoint_left.mpr fun p hL h32 ↦ by
      have h32m := (Finset.mem_filter.mp h32).1
      have h32_3 := (Finset.mem_filter.mp (Finset.mem_filter.mp h32m).1).2
      have h32_bo := (Finset.mem_filter.mp h32m).2
      rcases Finset.mem_union.mp hL with h22 | h31
      · have := (Finset.mem_filter.mp h22).2; omega
      · have := (Finset.mem_filter.mp (Finset.mem_filter.mp h31).1).2; omega
    have hS32_bound : S32_0.card ≤ ∑ w ∈ S32_0, ∑ r ∈ Q0, (w ^ 2 + w + 1).factorization r := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      rcases (Finset.mem_filter.mp hw).2 with ⟨r, hrQ0, hdvd⟩
      have hr_pr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hrQ0).1).1
      exact one_le_sum_factorization_of_dvd (by positivity) hr_pr hrQ0 hdvd
    have hA_sub : (S22 ∪ S31) ∪ S32_0 ⊆ S := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hL | h32
      · rcases Finset.mem_union.mp hL with h22 | h31
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h22).1).1
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h31).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h32).1).1).1
    have hQ0_sub_n : Q0 ⊆ n.primeFactors := fun r hr ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
    have hflux : ∑ p ∈ (S22 ∪ S31) ∪ S32_0, ∑ r ∈ Q0, (p ^ 2 + p + 1).factorization r ≤
        ∑ r ∈ Q0, n.factorization r := by
      have heq : ∑ p ∈ (S22 ∪ S31) ∪ S32_0, ∑ r ∈ Q0, (p ^ 2 + p + 1).factorization r =
          ∑ p ∈ (S22 ∪ S31) ∪ S32_0, ∑ r ∈ Q0, (σ 1 (p ^ n.factorization p)).factorization r := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpS := hA_sub hp
        rw [(Finset.mem_filter.mp hpS).2, sigma_one_sq (hpr p (hS_sub_n hpS)).1]
      rw [heq]
      exact sigma_valuation_flux hodd hperf (Finset.Subset.trans hA_sub hS_sub_n) hQ0_sub_n
    rw [Finset.sum_union hL_S32_disj] at hflux
    have hQ0_sum : ∑ r ∈ Q0, n.factorization r =
        2 * QS0.card + (∑ r ∈ QT0, n.factorization r) + d0 * P.α := hQ0_sp.2
    linarith only [hM0_core, hS32_bound, hflux, hQ0_card, hQ0_sum]
  -- `(M2)`: `S21 + 2 * S32_122 ≤ 2 * bS + E2T + d2 * α`
  have hM2 : S21.card + 2 * S32_122.card ≤
      2 * QS2.card + (∑ r ∈ QT2, n.factorization r) + d2 * P.α := by
    rw [← hQ2_sp.2]
    have hdisj : Disjoint S21 S32_122 := Finset.disjoint_left.mpr fun q h1 h2 ↦ by
      have m1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
      have m2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1).2
      omega
    have hA_sub : S21 ∪ S32_122 ⊆ S := fun q hq ↦ by
      rcases Finset.mem_union.mp hq with h | h
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
    have hQ2_sub_n : Q2 ⊆ n.primeFactors := fun r hr ↦ (Finset.mem_filter.mp (hQ2_sub hr)).1
    have h1 : S21.card ≤ ∑ q ∈ S21, ∑ r ∈ Q2, (q ^ 2 + q + 1).factorization r := by
      rw [Finset.card_eq_sum_ones]
      refine Finset.sum_le_sum fun q hq ↦ ?_
      set r := (q ^ 2 + q + 1) / 3
      have hrQ2 : r ∈ Q2 := Finset.mem_image.mpr ⟨q, hq, rfl⟩
      have h3d := (three_dvd_phi3_iff q).mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
      exact one_le_sum_factorization_of_dvd (by positivity) (hQ2_isQ2 r hrQ2).1 hrQ2
        ⟨3, (Nat.mul_div_cancel' h3d).symm.trans (mul_comm 3 r)⟩
    have h2 : 2 * S32_122.card ≤ ∑ w ∈ S32_122, ∑ r ∈ Q2, (w ^ 2 + w + 1).factorization r := by
      have hc2 : 2 * S32_122.card = ∑ _w ∈ S32_122, 2 := by simp [mul_comm]
      rw [hc2]
      refine Finset.sum_le_sum fun w hw ↦ ?_
      have hw32 := (Finset.mem_filter.mp hw).1
      have hwm2 := (Finset.mem_filter.mp hw32).1
      have hnoQ0 : ∀ r ∈ Q0, ¬ (r ∣ w ^ 2 + w + 1) := by
        have h := (Finset.mem_filter.mp hw).2
        push Not at h; exact h
      exact s32_122_q2_ge_two rfl hQ1_isQ1 hQ2_isQ2 (Finset.mem_filter.mp hwm2).2
        (Finset.mem_filter.mp hw32).2 (hS_phi_in_Q w (Finset.mem_filter.mp hwm2).1) hnoQ0
    have hflux := sigma_valuation_flux hodd hperf (Finset.Subset.trans hA_sub hS_sub_n) hQ2_sub_n
    have heq : ∑ q ∈ S21 ∪ S32_122, ∑ r ∈ Q2, (q ^ 2 + q + 1).factorization r =
        ∑ q ∈ S21 ∪ S32_122, ∑ r ∈ Q2, (σ 1 (q ^ n.factorization q)).factorization r := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqS := hA_sub hq
      rw [(Finset.mem_filter.mp hqS).2, sigma_one_sq (hpr q (hS_sub_n hqS)).1]
    rw [← heq, Finset.sum_union hdisj] at hflux
    omega
  -- `(MT)`: total `Q`-flux from all of `S`
  have hQ_sum_total : ∑ r ∈ Q, n.factorization r =
      2 * (QS1.card + QS2.card + QS0.card) +
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (d1 + d2 + d0) * P.α := by
    rw [← hQ_part, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hQ0_disj1, hQ0_disj2⟩),
      Finset.sum_union hQ12_disj, hQ1_sp.2, hQ2_sp.2, hQ0_sp.2]
    ring
  have hMT : S12.card + 2 * S22.card + 3 * S32_0.card + 3 * S32_122.card + 4 * S42.card +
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
    have hflux_all := sigma_valuation_flux hodd hperf hS_sub_n hQ_sub_n
    rw [hS_split, Finset.sum_union hS_disj_12,
      Finset.sum_congr rfl hmod2_Qsum, Finset.sum_congr rfl hmod1_Qsum] at hflux_all
    linarith only [hflux_all, hSm2_lb, hSm1_lb, hS32_card]
  have hF_ST := card_and_sum_filter_add_not F (fun q ↦ n.factorization q = 2) (fun q ↦ n.factorization q)
  have hF_card_ST : S.card + T.card = F.card := hF_ST.1
  have hF_sum_ST : (∑ q ∈ S, n.factorization q) + (∑ q ∈ T, n.factorization q) =
      ∑ q ∈ F, n.factorization q := hF_ST.2
  have hS_sum : ∑ q ∈ S, n.factorization q = 2 * S.card := by
    calc ∑ q ∈ S, n.factorization q = ∑ _q ∈ S, 2 :=
          Finset.sum_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2
      _ = 2 * S.card := by simp [mul_comm]
  have hom : omega n = 2 + (S12.card + S22.card + S32_0.card + S32_122.card + S42.card +
      S21.card + S31.card + S41.card) + (QT1.card + QT2.card + QT0.card + T2.card) := by
    unfold omega
    have h1 := Finset.card_erase_add_one hp_mem
    have h2 : F.card + 1 = (n.primeFactors.erase P.p).card := Finset.card_erase_add_one h3_in_erase
    linarith only [h1, h2, hF_card_ST, hS_card, hT_card]
  have hOm : bigOmega n = P.α + n.factorization 3 +
      2 * (S12.card + S22.card + S32_0.card + S32_122.card + S42.card +
        S21.card + S31.card + S41.card) +
      (∑ r ∈ QT1, n.factorization r) + (∑ r ∈ QT2, n.factorization r) +
      (∑ r ∈ QT0, n.factorization r) + (∑ r ∈ T2, n.factorization r) := by
    have hb1 := bigOmega_eq_sum_factorization hn_ne
    have hb2 := Finset.add_sum_erase n.primeFactors (fun q ↦ n.factorization q) hp_mem
    have hb3 : n.factorization 3 + ∑ q ∈ F, n.factorization q =
        ∑ q ∈ n.primeFactors.erase P.p, n.factorization q :=
      Finset.add_sum_erase (n.primeFactors.erase P.p) (fun q ↦ n.factorization q) h3_in_erase
    linarith only [hb1, hb2, hb3, hp_fact, hF_sum_ST, hS_sum, hS_card, hT_sum]
  exact lp_three_dvd
    S12.card S22.card S32_0.card S32_122.card S42.card S21.card S31.card S41.card
    QS1.card QS2.card QS0.card QT1.card QT2.card QT0.card T2.card
    (∑ r ∈ QT1, n.factorization r) (∑ r ∈ QT2, n.factorization r)
    (∑ r ∈ QT0, n.factorization r) (∑ r ∈ T2, n.factorization r)
    (n.factorization 3) P.α d1 d2 d0 (omega n) (bigOmega n)
    hd_cases hα_pos hom hOm hQ1_eq hQ2_eq hQS_eq hE1 hE2 hE0 hET2 hF3 hL1 hL2 hM0 hM2 hMT

/-- **Record Theorem 2 (Unconditional)**: Every odd perfect number `n` satisfies
`51 * omega n ≤ 19 * bigOmega n + 96` (`Ω(n) ≥ (51/19) ω(n) - 96/19`),
strictly beating Clayton–Hansen (2023) `99/37`. -/
theorem odd_perfect_bigOmega_ge_51_19
    (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) :
    51 * omega n ≤ 19 * bigOmega n + 96 := by
  by_cases h3 : 3 ∣ n
  · exact odd_perfect_three_dvd_bigOmega_ge_51_19 n hodd hperf h3
  · have h78 := odd_perfect_not_three_dvd_bigOmega_ge_78_29 n hodd hperf h3
    omega

/-! ### Part 6 — Theorem 3: Anti-Spoof Filter on Descartes' Spoof -/

private theorem primeFactors_prime_pow_eq {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeFactors = {p} := by
  ext q
  simp only [Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    exact (hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hdvd)).resolve_left hq.ne_one
  · rintro rfl
    exact ⟨hp, dvd_pow_self q hk, pow_ne_zero k hp.ne_zero⟩

/-- **Anti-Spoof Filter**: Descartes' spoof `198585576189 = 3² · 7² · 11² · 13² · 19² · 61`
(`ω = 6`, `Ω = 11`) strictly violates the `51/19` bound (`19 * 11 + 96 = 305 < 306 = 51 * 6`). -/
theorem descartesSpoof_violates_51_19 :
    19 * bigOmega 198585576189 + 96 < 51 * omega 198585576189 := by
  have hfact : (198585576189 : ℕ) = 3 ^ 2 * 7 ^ 2 * 11 ^ 2 * 13 ^ 2 * 19 ^ 2 * 61 ^ 1 := by
    norm_num
  have hp3 : Nat.Prime 3 := by decide
  have hp7 : Nat.Prime 7 := by decide
  have hp11 : Nat.Prime 11 := by decide
  have hp13 : Nat.Prime 13 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp61 : Nat.Prime 61 := by decide
  have hOm : bigOmega 198585576189 = 11 := by
    rw [hfact,
      bigOmega_mul (by positivity) (by positivity),
      bigOmega_mul (by positivity) (by positivity),
      bigOmega_mul (by positivity) (by positivity),
      bigOmega_mul (by positivity) (by positivity),
      bigOmega_mul (by positivity) (by positivity),
      bigOmega_prime_pow hp3 2, bigOmega_prime_pow hp7 2,
      bigOmega_prime_pow hp11 2, bigOmega_prime_pow hp13 2,
      bigOmega_prime_pow hp19 2, bigOmega_prime_pow hp61 1]
  have hom : omega 198585576189 = 6 := by
    unfold omega
    rw [hfact,
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (by positivity) (by positivity),
      primeFactors_prime_pow_eq hp3 (by decide),
      primeFactors_prime_pow_eq hp7 (by decide),
      primeFactors_prime_pow_eq hp11 (by decide),
      primeFactors_prime_pow_eq hp13 (by decide),
      primeFactors_prime_pow_eq hp19 (by decide),
      primeFactors_prime_pow_eq hp61 (by decide)]
    decide
  rw [hOm, hom]
  decide

end Strategy.Proofs
