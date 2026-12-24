module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Assumptions.Helpers
public import Strategy.Proofs.CanonicalForm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Strategy.Proofs.Phi3LinkingMap

/-!
# Cyclotomic Residue Density & Mod-3 Sandwich Engine

Pure arithmetic and Chinese Remainder Theorem engine in 100% pure Mathlib `v4.37.0`
(zero analytic/PNT dependencies, zero `TauCeti`, zero `sorry`, zero `axiom`):

1. `odd_perfect_not_three_dvd_omega1_sandwich`: exact mod-3 residue sandwich
   `2 * ω₁ + 2 * ω ≤ Ω + 3` and `20 * ω ≤ 5 * Ω + 19 * ω₁ + 6` for every OPN with `3 ∤ n`.
2. `phi_prime_dvd_sigma_even_pow`: cyclotomic divisibility `(∑_{i < r} q^i) ∣ σ₁(q^{2j})`
   whenever `r ∣ 2 * j + 1`.
3. `card_roots_phi_prime_zmod` & `natCard_roots_phi_prime_zmod`: exact root count `r - 1` for
   `∑_{i < r} a^i = 0` in `(ZMod ℓ)ˣ` when `r, ℓ` are primes with `ℓ ≡ 1 [MOD r]`.
4. `oddPrimesUpTo`, `primorialOdd`, `allowedClasses`, `card_allowedClasses_div_totient_le`,
   `opn_bad_class_high_exp`, and `opn_bad_class_high_exp_val`: CRT upper bound on allowed
   residue classes and forced high-exponent consequence for odd perfect numbers with `L < n.minFac`.
5. `primesMod3OneUpTo`, `primorialMod3One`, `primorialMod3One_43` (`255828027`),
   `allowedClassesK1Filtered`, `filteredK1Density`, `card_allowedClassesK1Filtered`,
   `filteredK1Density_43` (`1360 / 6561`), `card_allowedClassesK1Filtered_div_totient`,
   and `opn_k1_filtered_mem_allowedClasses`: exact filtered mod-3 primorial CRT engine for `K = 1`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Part 1 — Mod-3 Residue Sandwich (`3 ∤ n`) -/

private theorem bigOmega_mul_crd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmega (a * b) = bigOmega a + bigOmega b := by
  unfold bigOmega
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [hperm.length_eq, List.length_append]

private theorem bigOmega_prime_pow_crd {q : ℕ} (hq : q.Prime) (k : ℕ) :
    bigOmega (q ^ k) = k := by
  unfold bigOmega
  rw [hq.primeFactorsList_pow, List.length_replicate]

private theorem bigOmega_prime_crd {q : ℕ} (hq : q.Prime) : bigOmega q = 1 := by
  simpa only [pow_one] using bigOmega_prime_pow_crd hq 1

private theorem bigOmega_prod_pow_crd {S : Finset ℕ} (f : ℕ → ℕ) (hpr : ∀ q ∈ S, q.Prime) :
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
      bigOmega_mul_crd (pow_pos ha_pr.pos _).ne' hprod_ne,
      bigOmega_prime_pow_crd ha_pr, ih hS_pr]

private theorem bigOmega_eq_sum_factorization_crd {n : ℕ} (hn : n ≠ 0) :
    bigOmega n = ∑ q ∈ n.primeFactors, n.factorization q := by
  have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
    simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn
  conv_lhs => rw [← hprod]
  exact bigOmega_prod_pow_crd n.factorization fun q hq ↦ Nat.prime_of_mem_primeFactors hq

private theorem sum_factorization_eq_bigOmega_of_subset_crd {m : ℕ} {B : Finset ℕ}
    (hm : m ≠ 0) (hsub : m.primeFactors ⊆ B) :
    ∑ r ∈ B, m.factorization r = bigOmega m := by
  rw [bigOmega_eq_sum_factorization_crd hm]
  symm
  refine Finset.sum_subset hsub fun r _ hr ↦ ?_
  by_contra hne
  exact hr ((Nat.mem_primeFactors_of_ne_zero hm).mpr
    ⟨Nat.prime_of_mem_primeFactors (Nat.support_factorization m ▸ Finsupp.mem_support_iff.mpr hne),
      Nat.dvd_of_factorization_pos hne⟩)

private theorem one_le_sum_factorization_of_dvd_crd {B : Finset ℕ} {m r : ℕ}
    (hm : m ≠ 0) (hr : r.Prime) (hrm : r ∈ B) (hdvd : r ∣ m) :
    1 ≤ ∑ x ∈ B, m.factorization x := by
  calc 1 ≤ m.factorization r := (hr.dvd_iff_one_le_factorization hm).mp hdvd
    _ ≤ ∑ x ∈ B, m.factorization x :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hrm

private theorem prime_of_bigOmega_eq_one_crd {m : ℕ} (hm : m ≠ 0) (h1 : bigOmega m = 1) :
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

private theorem exists_mul_of_bigOmega_eq_two_crd {m : ℕ} (hm : m ≠ 0) (h2 : bigOmega m = 2) :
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

private theorem exists_mul_three_of_bigOmega_eq_three_crd {m : ℕ} (hm : m ≠ 0)
    (h3 : bigOmega m = 3) :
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

private theorem minFac_mul_of_le_crd {d c : ℕ} (hd : d.Prime) (hc : c.Prime) (hle : d ≤ c) :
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

private theorem bigOmega_ge_one_of_gt_one_crd {m : ℕ} (hm : 1 < m) : 1 ≤ bigOmega m := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  rcases Nat.minFac_dvd m with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; omega
  rw [hk, bigOmega_mul_crd hp.ne_zero hk_ne, bigOmega_prime_crd hp]
  omega

private theorem filter_partition_four_crd (A : Finset ℕ) (f : ℕ → ℕ)
    (hge : ∀ x ∈ A, 1 ≤ f x) :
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
      calc 2 * A2.card = ∑ _x ∈ A2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A2, f x := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h3 : 3 * A3.card ≤ ∑ x ∈ A3, f x := by
      calc 3 * A3.card = ∑ _x ∈ A3, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A3, f x := Finset.sum_le_sum fun x hx ↦ by
            have := (Finset.mem_filter.mp hx).2; omega
    have h4 : 4 * A4.card ≤ ∑ x ∈ A4, f x := by
      calc 4 * A4.card = ∑ _x ∈ A4, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ A4, f x := Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
    omega

private theorem sigma_one_sq_crd {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
  ring

private theorem sigma_one_prime_pow_pos_crd {q : ℕ} (hq : q.Prime) (e : ℕ) :
    0 < σ 1 (q ^ e) := by
  rw [sigma_one_prime_pow hq]
  exact Finset.sum_pos (fun i _ ↦ pow_pos hq.pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩

private theorem sigma_valuation_flux_crd {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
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
    (sigma_one_prime_pow_pos_crd (Nat.prime_of_mem_primeFactors hq) _).ne'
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

private theorem odd_perfect_basic_props_crd {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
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
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hm_ne : P.m ≠ 0 := hm_pos.ne'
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
    rw [sigma_one_sq_crd hq_pr] at hσ_dvd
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

private theorem lp_not_three_dvd_sandwich_crd
    (tA tB t2 s1 s2 s3 s4 EA EB ET2 α d1 om Om om1 : ℕ)
    (hd1 : d1 = 0 ∨ d1 = 1)
    (hα : 1 ≤ α)
    (hom : om = 1 + tA + tB + t2 + s1 + s2 + s3 + s4)
    (hOm : Om = α + EA + EB + ET2 + 2 * (s1 + s2 + s3 + s4))
    (hom1 : om1 = 1 + tA + tB)
    (hs1 : s1 = tA + d1)
    (hs2 : s2 + d1 ≤ tB + 1)
    (hEA : 4 * tA ≤ EA)
    (hEB : 4 * tB ≤ EB)
    (hET2 : 4 * t2 ≤ ET2)
    (hQ0 : s2 + s3 ≤ EB + (1 - d1) * α)
    (hQT : s1 + 2 * s2 + 3 * s3 + 4 * s4 ≤ EA + EB + α) :
    2 * om1 + 2 * om ≤ Om + 3 ∧ 20 * om ≤ 5 * Om + 19 * om1 + 6 := by
  rcases hd1 with rfl | rfl
  · simp only [Nat.sub_zero, one_mul] at hQ0
    constructor <;> linarith
  · simp only [Nat.sub_self, zero_mul, add_zero] at hQ0
    constructor <;> linarith

/-- **Mod-3 residue sandwich (`3 ∤ n`)**: every odd perfect number `n` not divisible by `3`
satisfies `2 * ω₁ + 2 * ω ≤ Ω + 3` and `20 * ω ≤ 5 * Ω + 19 * ω₁ + 6`, where
`ω₁ = #{q ∈ n.primeFactors | q ≡ 1 (mod 3)}`. -/
theorem odd_perfect_not_three_dvd_omega1_sandwich (n : ℕ)
    (hodd : Odd n) (hperf : Nat.Perfect n) (h3 : ¬ 3 ∣ n) :
    let ω := n.primeFactors.card
    let Ω := n.primeFactorsList.length
    let ω₁ := (n.primeFactors.filter (fun q ↦ q % 3 = 1)).card
    2 * ω₁ + 2 * ω ≤ Ω + 3 ∧ 20 * ω ≤ 5 * Ω + 19 * ω₁ + 6 := by
  dsimp only
  obtain ⟨P⟩ := canonical_decomposition n hodd hperf
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  obtain ⟨hp_mem, hp_fact, hα_pos, hpr, heven, hphi_mem⟩ :=
    odd_perfect_basic_props_crd hodd hperf P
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
        dvd_trans (by omega : 3 ∣ P.p + 1)
          (one_add_dvd_sigma_one_prime_pow_of_odd P.hp_prime hα_odd)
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
      prime_of_bigOmega_eq_one_crd (by positivity) (Finset.mem_filter.mp hq).2
    exact hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hpr_phi, dvd_refl _⟩)
  have hQ1_isQ1 : ∀ r ∈ Q1, IsQ1Prime r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨q, hq, rfl⟩
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    have hpr_phi : (q ^ 2 + q + 1).Prime :=
      prime_of_bigOmega_eq_one_crd (by positivity) (Finset.mem_filter.mp hq).2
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
  have hQ_card : Q.card = 1 + TA.card + TB.card := by
    have hdisj : Disjoint Q1 Q0 := Finset.disjoint_sdiff
    have hunion : Q1 ∪ Q0 = Q := Finset.union_sdiff_of_subset hQ1_sub
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hQ1_card, hQ1_eq_d1, hQ0_card]
    rcases hd1 with h | h <;> rw [h] <;> omega
  let f2 : ℕ → ℕ := fun q ↦ (q ^ 2 + q + 1) / (q ^ 2 + q + 1).minFac
  have hf2_props : ∀ q ∈ S2, ∃ d : ℕ, d.Prime ∧ (f2 q).Prime ∧ d < f2 q ∧
      q ^ 2 + q + 1 = f2 q * d ∧ f2 q ∈ Q0 := by
    intro q hq
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_mem : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    obtain ⟨d, c, hd, hc, hle, hcd⟩ :=
      exists_mul_of_bigOmega_eq_two_crd (by positivity) (Finset.mem_filter.mp hq).2
    have hlt : d < c := by
      rcases lt_or_eq_of_le hle with h | rfl
      · exact h
      · exfalso
        have h1 : 1 ≤ q := by have := (hpr q hq_mem).2.2; omega
        exact phi3_not_sq h1 (by rw [hcd, sq])
    have hmf := minFac_mul_of_le_crd hd hc hle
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
    rw [(Finset.mem_filter.mp hq_S).2, sigma_one_sq_crd (hpr q hq_m).1]
    obtain ⟨d, _, hc, _, hcd, hcQ0⟩ := hf2_props q hq
    exact one_le_sum_factorization_of_dvd_crd (by positivity) hc hcQ0 ⟨d, hcd⟩
  have hS3_Q0_flux : ∀ q ∈ S3, 1 ≤ ∑ r ∈ Q0, (σ 1 (q ^ n.factorization q)).factorization r := by
    intro q hq
    have hq_S : q ∈ S := (Finset.mem_filter.mp hq).1
    have hq_m : q ∈ n.primeFactors := (Finset.mem_erase.mp (Finset.mem_filter.mp hq_S).1).2
    rw [(Finset.mem_filter.mp hq_S).2, sigma_one_sq_crd (hpr q hq_m).1]
    obtain ⟨r₁, r₂, r₃, hr₁, hr₂, hr₃, hprod⟩ :=
      exists_mul_three_of_bigOmega_eq_three_crd (by positivity) (Finset.mem_filter.mp hq).2
    have h1Q : r₁ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₁, ⟨r₂ * r₃, by linarith⟩⟩)
    have h2Q : r₂ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₂, ⟨r₁ * r₃, by linarith⟩⟩)
    have h3Q : r₃ ∈ Q := hS_phi_sub q hq_S ((Nat.mem_primeFactors_of_ne_zero (by positivity)).mpr
      ⟨hr₃, ⟨r₁ * r₂, by linarith⟩⟩)
    by_cases h1 : r₁ ∈ Q0
    · exact one_le_sum_factorization_of_dvd_crd (by positivity) hr₁ h1 ⟨r₂ * r₃, by linarith⟩
    · by_cases h2 : r₂ ∈ Q0
      · exact one_le_sum_factorization_of_dvd_crd (by positivity) hr₂ h2 ⟨r₁ * r₃, by linarith⟩
      · by_cases h3' : r₃ ∈ Q0
        · exact one_le_sum_factorization_of_dvd_crd (by positivity) hr₃ h3' ⟨r₁ * r₂, by linarith⟩
        · exfalso
          have hr1_Q1 : r₁ ∈ Q1 := by by_contra hn; exact h1 (Finset.mem_sdiff.mpr ⟨h1Q, hn⟩)
          have hr2_Q1 : r₂ ∈ Q1 := by by_contra hn; exact h2 (Finset.mem_sdiff.mpr ⟨h2Q, hn⟩)
          have hr3_Q1 : r₃ ∈ Q1 := by by_contra hn; exact h3' (Finset.mem_sdiff.mpr ⟨h3Q, hn⟩)
          exact no_phi3_eq_prod_three_Q111_Q112_Q222
            (Or.inl ⟨hQ1_isQ1 r₁ hr1_Q1, hQ1_isQ1 r₂ hr2_Q1, hQ1_isQ1 r₃ hr3_Q1⟩) hprod
  have hS_part4 := filter_partition_four_crd S (fun q ↦ bigOmega (q ^ 2 + q + 1))
    fun q hq ↦ bigOmega_ge_one_of_gt_one_crd (by have := (hS_mod q hq).2; nlinarith)
  have hS_card : S.card = S1.card + S2.card + S3.card + S4.card := hS_part4.1
  have hQ0_sum_exp : ∑ r ∈ Q0, n.factorization r = (∑ r ∈ TB, n.factorization r) + (1 - d1) * P.α := by
    dsimp only [TB, Q0, d1]
    split_ifs with h
    · have hnot : P.p ∉ Q \ Q1 := fun hm ↦ (Finset.mem_sdiff.mp hm).2 h
      rw [Finset.erase_eq_of_notMem hnot, Nat.sub_self, zero_mul, add_zero]
    · have hmem : P.p ∈ Q \ Q1 := Finset.mem_sdiff.mpr ⟨hp_in_Q, h⟩
      rw [← Finset.add_sum_erase _ _ hmem, hp_fact]; omega
  have hQ1_sum_exp : ∑ r ∈ Q1, n.factorization r = (∑ r ∈ TA, n.factorization r) + d1 * P.α := by
    dsimp only [TA, d1]
    split_ifs with h
    · rw [← Finset.add_sum_erase _ _ h, hp_fact]; omega
    · rw [Finset.erase_eq_of_notMem h, zero_mul, add_zero]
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
      _ ≤ ∑ r ∈ Q0, n.factorization r := sigma_valuation_flux_crd hodd hperf hsubA hsubB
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
      rw [(Finset.mem_filter.mp hq).2, sigma_one_sq_crd (hpr q hq_m).1]
      exact sum_factorization_eq_bigOmega_of_subset_crd (by positivity) (hS_phi_sub q hq)
    calc S1.card + 2 * S2.card + 3 * S3.card + 4 * S4.card
        ≤ ∑ q ∈ S, bigOmega (q ^ 2 + q + 1) := hS_part4.2
      _ = ∑ q ∈ S, ∑ r ∈ Q, (σ 1 (q ^ n.factorization q)).factorization r :=
          Finset.sum_congr rfl fun q hq ↦ (hsum_eq q hq).symm
      _ ≤ ∑ r ∈ Q, n.factorization r := sigma_valuation_flux_crd hodd hperf hS_sub hQ_sub
  have hTA_sub_F : TA ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).1⟩
  have hTB_sub_F : TB ⊆ F := fun r hr ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).1⟩
  have hEA : 4 * TA.card ≤ ∑ r ∈ TA, n.factorization r := by
    calc 4 * TA.card = ∑ _r ∈ TA, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ TA, n.factorization r := Finset.sum_le_sum fun r hr ↦ by
          have hr_F := hTA_sub_F hr
          have hr_mod := (Finset.mem_filter.mp (hQ1_sub (Finset.mem_erase.mp hr).2)).2
          have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
            have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
          rcases (heven r hr_F).1 with ⟨k, hk⟩
          have hge2 := (heven r hr_F).2; omega
  have hEB : 4 * TB.card ≤ ∑ r ∈ TB, n.factorization r := by
    calc 4 * TB.card = ∑ _r ∈ TB, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ r ∈ TB, n.factorization r := Finset.sum_le_sum fun r hr ↦ by
          have hr_F := hTB_sub_F hr
          have hr_mod := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_erase.mp hr).2).1).2
          have hne2 : n.factorization r ≠ 2 := fun h2 ↦ by
            have := (hS_mod r (Finset.mem_filter.mpr ⟨hr_F, h2⟩)).1; omega
          rcases (heven r hr_F).1 with ⟨k, hk⟩
          have hge2 := (heven r hr_F).2; omega
  have hET2 : 4 * T2.card ≤ ∑ r ∈ T2, n.factorization r := by
    calc 4 * T2.card = ∑ _r ∈ T2, 4 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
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
        · exact Or.inl (Or.inl (Or.inr
            (Finset.mem_erase.mpr ⟨hr_ne, Finset.mem_sdiff.mpr ⟨hrQ, hq1⟩⟩)))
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
      _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hF_sum : ∑ r ∈ F, n.factorization r =
      (∑ r ∈ TA, n.factorization r) + (∑ r ∈ TB, n.factorization r) +
      (∑ r ∈ T2, n.factorization r) + 2 * S.card := by
    rw [hF_part, Finset.sum_union, Finset.sum_union, Finset.sum_union hd_AB, hS_sum]
    · exact Finset.disjoint_union_left.mpr ⟨hd_A2, hd_B2⟩
    · exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd_AS, hd_BS⟩, hd_2S⟩
  have hom : n.primeFactors.card = 1 + TA.card + TB.card + T2.card +
      S1.card + S2.card + S3.card + S4.card := by
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp only [F] at hF_card
    omega
  have hOm : n.primeFactorsList.length = P.α + (∑ r ∈ TA, n.factorization r) +
      (∑ r ∈ TB, n.factorization r) + (∑ r ∈ T2, n.factorization r) +
      2 * (S1.card + S2.card + S3.card + S4.card) := by
    change bigOmega n = _
    rw [bigOmega_eq_sum_factorization_crd hn_ne, ← Finset.add_sum_erase _ _ hp_mem, hp_fact]
    dsimp only [F] at hF_sum
    omega
  exact lp_not_three_dvd_sandwich_crd TA.card TB.card T2.card S1.card S2.card S3.card S4.card
    (∑ r ∈ TA, n.factorization r) (∑ r ∈ TB, n.factorization r) (∑ r ∈ T2, n.factorization r)
    P.α d1 n.primeFactors.card n.primeFactorsList.length Q.card
    hd1 hα_pos hom hOm hQ_card hQ1_eq_d1 hs2_ineq hEA hEB hET2 hflux_Q0 hflux_QT

/-! ### Part 2 — Cyclotomic Divisibility & Root Counting in `(ZMod ℓ)ˣ` -/

private theorem geom_sum_mul_eq_crd {R : Type*} [CommSemiring R] (x : R) (r m : ℕ) :
    (∑ i ∈ Finset.range r, x ^ i) * (∑ t ∈ Finset.range m, x ^ (r * t)) =
      ∑ i ∈ Finset.range (r * m), x ^ i := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_add, add_comm]

/-- For every prime `q` and every `r ∣ 2 * j + 1`, the geometric sum `∑_{i < r} q^i` divides
`σ 1 (q ^ (2 * j))` in `ℕ`. -/
theorem phi_prime_dvd_sigma_even_pow {q r j : ℕ} (hq : q.Prime) (hr : r ∣ 2 * j + 1) :
    (∑ i ∈ Finset.range r, q ^ i) ∣ ArithmeticFunction.sigma 1 (q ^ (2 * j)) := by
  rcases hr with ⟨m, hm⟩
  rw [sigma_one_prime_pow hq, hm]
  exact ⟨∑ t ∈ Finset.range m, q ^ (r * t), (geom_sum_mul_eq_crd q r m).symm⟩

/-- For primes `r, ℓ` with `ℓ ≡ 1 [MOD r]`, the polynomial `∑_{i < r} a^i = 0` has exactly
`r - 1` roots in `(ZMod ℓ)ˣ`. -/
theorem card_roots_phi_prime_zmod {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hmod : ℓ ≡ 1 [MOD r]) [NeZero ℓ] :
    (Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦
      (∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i) = 0)).card = r - 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hr_ge2 : 2 ≤ r := hr.two_le
  have hℓ_mod : ℓ % r = 1 := by
    have h1 : 1 % r = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.ModEq, h1] at hmod
    exact hmod
  have hℓ_gt_r : r < ℓ := by
    have hℓ_ge2 : 2 ≤ ℓ := hℓ.two_le
    have hdiv : ℓ = r * (ℓ / r) + 1 := by
      have := Nat.div_add_mod ℓ r
      omega
    rcases Nat.eq_zero_or_pos (ℓ / r) with h0 | hpos
    · rw [h0, mul_zero, zero_add] at hdiv; omega
    · nlinarith
  have hr_dvd_sub : r ∣ ℓ - 1 := by
    refine ⟨ℓ / r, ?_⟩
    have hℓ_pos : 1 ≤ ℓ := hℓ.one_le
    have := Nat.div_add_mod ℓ r
    omega
  have hr_zmod_ne : (r : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ r := (ZMod.natCast_eq_zero_iff r ℓ).mp h0
    have hle : ℓ ≤ r := Nat.le_of_dvd hr.pos hdvd
    omega
  have hroot_iff : ∀ a : (ZMod ℓ)ˣ,
      (∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i) = 0 ↔ a ^ r = 1 ∧ a ≠ 1 := by
    intro a
    constructor
    · intro hsum
      have hgeom := geom_sum_mul (a : ZMod ℓ) r
      rw [hsum, zero_mul] at hgeom
      have hpow_coe : (a : ZMod ℓ) ^ r = 1 := sub_eq_zero.mp hgeom.symm
      have hpow : a ^ r = 1 := by
        apply Units.ext
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hpow_coe
      have hne1 : a ≠ 1 := by
        intro ha1
        rw [ha1, Units.val_one] at hsum
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
        exact hr_zmod_ne hsum
      exact ⟨hpow, hne1⟩
    · rintro ⟨hpow, hne1⟩
      have hgeom := geom_sum_mul (a : ZMod ℓ) r
      have hpow_coe : (a : ZMod ℓ) ^ r = 1 := by
        simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hpow
      rw [hpow_coe, sub_self] at hgeom
      have hsub_ne : (a : ZMod ℓ) - 1 ≠ 0 := by
        intro h0
        apply hne1
        apply Units.ext
        simpa only [Units.val_one] using sub_eq_zero.mp h0
      exact (mul_eq_zero.mp hgeom).resolve_right hsub_ne
  have hcyc : IsCyclic (ZMod ℓ)ˣ := ZMod.isCyclic_units_prime hℓ
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hord_g : orderOf g = ℓ - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  rcases hr_dvd_sub with ⟨k, hk⟩
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  set ζ : (ZMod ℓ)ˣ := g ^ k
  have hord_ζ : orderOf ζ = r := by
    dsimp only [ζ]
    rw [orderOf_pow, hord_g, hk, Nat.gcd_eq_right (dvd_mul_left k r), Nat.mul_div_cancel r hk_pos]
  have hζ_pow : ζ ^ r = 1 := by
    rw [← hord_ζ]
    exact pow_orderOf_eq_one ζ
  have hpow_set : Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦ a ^ r = 1) =
      (Finset.range r).image (fun i ↦ ζ ^ i) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ha
      have ha_pow : a ∈ Submonoid.powers g :=
        (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg a)
      rcases ha_pow with ⟨t, rfl⟩
      have h1 : g ^ (t * r) = 1 := by rw [pow_mul, ha]
      have hdvd_tr : r * k ∣ t * r := by
        rw [← hk, ← hord_g]
        exact orderOf_dvd_iff_pow_eq_one.mpr h1
      have hk_dvd_t : k ∣ t := by
        have hdvd' : k * r ∣ t * r := by rwa [mul_comm] at hdvd_tr
        exact (Nat.mul_dvd_mul_iff_right hr.pos).mp hdvd'
      rcases hk_dvd_t with ⟨m, rfl⟩
      refine ⟨m % r, Nat.mod_lt m hr.pos, ?_⟩
      change ζ ^ (m % r) = g ^ (k * m)
      rw [pow_mul]
      exact pow_eq_pow_iff_modEq.mpr (by rw [hord_ζ]; exact (Nat.mod_modEq m r))
    · rintro ⟨i, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ_pow, one_pow]
  have hpow_card : (Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦ a ^ r = 1)).card = r := by
    rw [hpow_set, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hmeq : i ≡ j [MOD r] := by
      rw [← hord_ζ]
      exact pow_eq_pow_iff_modEq.mp hij
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmeq
    exact hmeq
  have hfilter_eq : Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦
        (∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i) = 0) =
      (Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦ a ^ r = 1)).erase 1 := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hroot_iff]
    tauto
  have h1_mem : (1 : (ZMod ℓ)ˣ) ∈ Finset.univ.filter (fun a : (ZMod ℓ)ˣ ↦ a ^ r = 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_pow]
  rw [hfilter_eq, Finset.card_erase_of_mem h1_mem, hpow_card]

/-- `Nat.card` version of `card_roots_phi_prime_zmod` without a `NeZero` typeclass argument. -/
theorem natCard_roots_phi_prime_zmod {r ℓ : ℕ} (hr : r.Prime) (hℓ : ℓ.Prime)
    (hmod : ℓ ≡ 1 [MOD r]) :
    Nat.card { a : (ZMod ℓ)ˣ // (∑ i ∈ Finset.range r, (a : ZMod ℓ) ^ i) = 0 } = r - 1 := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_roots_phi_prime_zmod hr hℓ hmod

/-! ### Part 3 — Odd Primorial `primorialOdd L` & CRT Cardinality Engine -/

/-- All odd primes `ℓ` with `3 ≤ ℓ ≤ L`. -/
@[expose] def oddPrimesUpTo (L : ℕ) : Finset ℕ :=
  (Finset.Icc 3 L).filter Nat.Prime

/-- Product `M_L = ∏_{3 ≤ ℓ ≤ L, prime} ℓ` of all odd primes up to `L`. -/
@[expose] def primorialOdd (L : ℕ) : ℕ :=
  ∏ ℓ ∈ oddPrimesUpTo L, ℓ

theorem primorialOdd_pos (L : ℕ) : 0 < primorialOdd L :=
  Finset.prod_pos fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.pos

private theorem odd_prod_finset_crd {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ x ∈ S, Odd (f x)) : Odd (∏ x ∈ S, f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact odd_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a S)).mul
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

theorem primorialOdd_odd (L : ℕ) : Odd (primorialOdd L) := by
  unfold primorialOdd
  refine odd_prod_finset_crd (oddPrimesUpTo L) id fun ℓ hℓ ↦ ?_
  have hℓ_mem := Finset.mem_filter.mp hℓ
  have hℓ_ge3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem.1).1
  exact hℓ_mem.2.odd_of_ne_two (by omega)

theorem dvd_primorialOdd_of_mem {L ℓ : ℕ} (hℓ : ℓ ∈ oddPrimesUpTo L) :
    ℓ ∣ primorialOdd L :=
  Finset.dvd_prod_of_mem (fun x ↦ x) hℓ

private theorem totient_prod_primes_crd (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, ℓ).totient = ∏ ℓ ∈ S, (ℓ - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Nat.totient_one]
  | insert p S hp ih =>
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    have hcop : Nat.Coprime p (∏ ℓ ∈ S, ℓ) := by
      refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
      have hne : p ≠ ℓ := fun h ↦ hp (h ▸ hℓ)
      exact (Nat.coprime_primes hp_pr (hS_pr ℓ hℓ)).mpr hne
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.totient_mul hcop,
      Nat.totient_prime hp_pr, ih hS_pr]

theorem primorialOdd_totient (L : ℕ) :
    (primorialOdd L).totient = ∏ ℓ ∈ oddPrimesUpTo L, (ℓ - 1) :=
  totient_prod_primes_crd (oddPrimesUpTo L) fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2

theorem primorialOdd_totient_pos (L : ℕ) : 0 < (primorialOdd L).totient :=
  Nat.totient_pos.mpr (primorialOdd_pos L)

theorem coprime_primorialOdd_of_lt {q L : ℕ} (hq : q.Prime) (hLq : L < q) :
    Nat.Coprime q (primorialOdd L) := by
  unfold primorialOdd
  refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
  have hℓ_mem := Finset.mem_filter.mp hℓ
  have hℓ_le : ℓ ≤ L := (Finset.mem_Icc.mp hℓ_mem.1).2
  exact (Nat.coprime_primes hq hℓ_mem.2).mpr (by omega)

private theorem natCard_units_mul_crd {m n : ℕ} (hcop : m.Coprime n)
    (Pm : (ZMod m)ˣ → Prop) (Pn : (ZMod n)ˣ → Prop) :
    Nat.card { a : (ZMod (m * n))ˣ //
      Pm (ZMod.unitsMap (dvd_mul_right m n) a) ∧
      Pn (ZMod.unitsMap (dvd_mul_left n m) a) } =
    Nat.card { b : (ZMod m)ˣ // Pm b } * Nat.card { c : (ZMod n)ˣ // Pn c } := by
  let e : (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
    (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans MulEquiv.prodUnits
  have he1 : ∀ a : (ZMod (m * n))ˣ, (e a).1 = ZMod.unitsMap (dvd_mul_right m n) a := by
    intro a
    apply Units.ext
    change (ZMod.chineseRemainder hcop (a : ZMod (m * n))).1 =
      ((ZMod.unitsMap (dvd_mul_right m n) a : (ZMod m)ˣ) : ZMod m)
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
    change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
      (ZMod m × ZMod n) (a : ZMod (m * n))).1 = ZMod.cast (a : ZMod (m * n))
    rw [ZMod.castHom_apply, Prod.fst_zmod_cast]
  have he2 : ∀ a : (ZMod (m * n))ˣ, (e a).2 = ZMod.unitsMap (dvd_mul_left n m) a := by
    intro a
    apply Units.ext
    change (ZMod.chineseRemainder hcop (a : ZMod (m * n))).2 =
      ((ZMod.unitsMap (dvd_mul_left n m) a : (ZMod n)ˣ) : ZMod n)
    rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply]
    change (ZMod.castHom (show m.lcm n ∣ m * n by simp [Nat.lcm_dvd_iff])
      (ZMod m × ZMod n) (a : ZMod (m * n))).2 = ZMod.cast (a : ZMod (m * n))
    rw [ZMod.castHom_apply, Prod.snd_zmod_cast]
  let eSub : { a : (ZMod (m * n))ˣ //
      Pm (ZMod.unitsMap (dvd_mul_right m n) a) ∧
      Pn (ZMod.unitsMap (dvd_mul_left n m) a) } ≃
      { b : (ZMod m)ˣ // Pm b } × { c : (ZMod n)ˣ // Pn c } :=
    { toFun := fun ⟨a, ha1, ha2⟩ ↦ (⟨(e a).1, he1 a ▸ ha1⟩, ⟨(e a).2, he2 a ▸ ha2⟩)
      invFun := fun ⟨⟨b, hb⟩, ⟨c, hc⟩⟩ ↦
        ⟨e.symm (b, c),
          by rw [← he1, e.apply_symm_apply]; exact hb,
          by rw [← he2, e.apply_symm_apply]; exact hc⟩
      left_inv := fun ⟨a, _, _⟩ ↦ Subtype.ext (e.symm_apply_apply a)
      right_inv := fun ⟨⟨b, _⟩, ⟨c, _⟩⟩ ↦ by
        apply Prod.ext <;> apply Subtype.ext <;> simp only [e.apply_symm_apply] }
  rw [Nat.card_congr eSub, Nat.card_prod]

private theorem natCard_units_prod_primes_crd (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime)
    (P : ∀ ℓ, (ZMod ℓ)ˣ → Prop) (M : ℕ) (hM : M = ∏ ℓ ∈ S, ℓ)
    (hdvd : ∀ ℓ ∈ S, ℓ ∣ M) :
    Nat.card { a : (ZMod M)ˣ //
      ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a) } =
    ∏ ℓ ∈ S, Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } := by
  classical
  induction S using Finset.induction_on generalizing M with
  | empty =>
    simp only [Finset.prod_empty] at hM ⊢
    subst hM
    let e1 : { a : (ZMod 1)ˣ //
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ (∅ : Finset ℕ)), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a) } ≃ (ZMod 1)ˣ :=
      { toFun := Subtype.val
        invFun := fun a ↦ ⟨a, fun _ hℓ ↦ absurd hℓ (Finset.notMem_empty _)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_one]
  | insert p S hp ih =>
    rw [Finset.prod_insert hp] at hM
    subst hM
    have hp_pr : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_pr : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ ↦ hS ℓ (Finset.mem_insert_of_mem hℓ)
    set N := ∏ ℓ ∈ S, ℓ
    have hcop : Nat.Coprime p N := by
      refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
      have hne : p ≠ ℓ := fun h ↦ hp (h ▸ hℓ)
      exact (Nat.coprime_primes hp_pr (hS_pr ℓ hℓ)).mpr hne
    have hdvd_S : ∀ ℓ ∈ S, ℓ ∣ N := fun ℓ hℓ ↦ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ
    have hiff : ∀ a : (ZMod (p * N))ˣ,
        (∀ (ℓ : ℕ) (hℓ : ℓ ∈ insert p S), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a)) ↔
        (P p (ZMod.unitsMap (dvd_mul_right p N) a) ∧
          ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S),
            P ℓ (ZMod.unitsMap (hdvd_S ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N p) a))) := by
      intro a
      constructor
      · intro h
        refine ⟨h p (Finset.mem_insert_self p S), fun ℓ hℓ ↦ ?_⟩
        have hcomp :
            ZMod.unitsMap (hdvd_S ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N p) a) =
            ZMod.unitsMap (hdvd ℓ (Finset.mem_insert_of_mem hℓ)) a :=
          DFunLike.congr_fun (ZMod.unitsMap_comp (hdvd_S ℓ hℓ) (dvd_mul_left N p)) a
        rw [hcomp]
        exact h ℓ (Finset.mem_insert_of_mem hℓ)
      · rintro ⟨hpP, hSP⟩ ℓ hℓ
        rcases Finset.mem_insert.mp hℓ with rfl | hℓS
        · exact hpP
        · have hcomp :
              ZMod.unitsMap (hdvd ℓ hℓ) a =
              ZMod.unitsMap (hdvd_S ℓ hℓS) (ZMod.unitsMap (dvd_mul_left N p) a) :=
            (DFunLike.congr_fun (ZMod.unitsMap_comp (hdvd_S ℓ hℓS) (dvd_mul_left N p)) a).symm
          rw [hcomp]
          exact hSP ℓ hℓS
    have hcard_eq :
        Nat.card { a : (ZMod (p * N))ˣ //
          ∀ (ℓ : ℕ) (hℓ : ℓ ∈ insert p S), P ℓ (ZMod.unitsMap (hdvd ℓ hℓ) a) } =
        Nat.card { a : (ZMod (p * N))ˣ //
          P p (ZMod.unitsMap (dvd_mul_right p N) a) ∧
          ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S),
            P ℓ (ZMod.unitsMap (hdvd_S ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N p) a)) } :=
      Nat.card_congr (Equiv.subtypeEquivRight hiff)
    have hsplit := natCard_units_mul_crd hcop (P p)
      (fun c : (ZMod N)ˣ ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ S), P ℓ (ZMod.unitsMap (hdvd_S ℓ hℓ) c))
    rw [hcard_eq, hsplit, ih hS_pr N rfl hdvd_S, Finset.prod_insert hp]

/-! ### Part 4 — Allowed Residue Classes `allowedClasses K L`, Density Bound & OPN Implication -/

/-- The set of reduced residue classes `a ∈ (ZMod (primorialOdd L))ˣ` that allow at least one
even exponent `2 * j` (`1 ≤ j ≤ K`) with `ℓ ∤ ∑_{i ≤ 2j} a^i` for all odd primes `ℓ ≤ L`. -/
@[expose] def allowedClasses (K L : ℕ) : Finset (ZMod (primorialOdd L))ˣ :=
  letI : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  @Finset.filter (ZMod (primorialOdd L))ˣ _
    (fun a ↦ (inferInstance : Decidable (∃ j ∈ Finset.Icc 1 K, ∀ ℓ ∈ oddPrimesUpTo L,
      (∑ i ∈ Finset.range (2 * j + 1), (a : ZMod (primorialOdd L)).val ^ i) % ℓ ≠ 0)))
    Finset.univ

theorem mem_allowedClasses {K L : ℕ} {a : (ZMod (primorialOdd L))ˣ} :
    a ∈ allowedClasses K L ↔
      ∃ j ∈ Finset.Icc 1 K, ∀ ℓ ∈ oddPrimesUpTo L,
        (∑ i ∈ Finset.range (2 * j + 1), (a : ZMod (primorialOdd L)).val ^ i) % ℓ ≠ 0 := by
  unfold allowedClasses
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_allowedClasses_iff_castHom {K L : ℕ} {a : (ZMod (primorialOdd L))ˣ} :
    a ∈ allowedClasses K L ↔
      ∃ j ∈ Finset.Icc 1 K, ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
        (∑ i ∈ Finset.range (2 * j + 1),
          (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
            (a : ZMod (primorialOdd L))) ^ i) ≠ 0 := by
  have : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  rw [mem_allowedClasses]
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ forall₂_congr fun ℓ hℓ ↦ ?_
  have hcast :
      ((∑ i ∈ Finset.range (2 * j + 1), (a : ZMod (primorialOdd L)).val ^ i : ℕ) : ZMod ℓ) =
        ∑ i ∈ Finset.range (2 * j + 1),
          (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
            (a : ZMod (primorialOdd L))) ^ i := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [← map_natCast (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)),
      ZMod.natCast_zmod_val]
  rw [← hcast, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem sum_neg_one_pow_two_mul_add_one_crd {R : Type*} [Ring R] (j : ℕ) :
    ∑ i ∈ Finset.range (2 * j + 1), (-1 : R) ^ i = 1 := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, pow_zero]
  | succ j ih =>
    have hsplit : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : (-1 : R) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    have heven : (-1 : R) ^ (2 * j + 1 + 1) = 1 :=
      Even.neg_one_pow ⟨j + 1, by omega⟩
    rw [hodd, heven, add_neg_cancel, zero_add]

theorem neg_one_mem_allowedClasses (K L : ℕ) (hK : 1 ≤ K) :
    (-1 : (ZMod (primorialOdd L))ˣ) ∈ allowedClasses K L := by
  rw [mem_allowedClasses_iff_castHom]
  refine ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hK⟩, fun ℓ hℓ ↦ ?_⟩
  have hℓ_pr : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
  have : Fact ℓ.Prime := ⟨hℓ_pr⟩
  have hcast : ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
      (((-1 : (ZMod (primorialOdd L))ˣ) : ZMod (primorialOdd L))) = (-1 : ZMod ℓ) := by
    rw [Units.val_neg, Units.val_one, map_neg, map_one]
  simp_rw [hcast, sum_neg_one_pow_two_mul_add_one_crd]
  exact one_ne_zero

theorem card_allowedClasses_pos (K L : ℕ) (hK : 1 ≤ K) :
    0 < (allowedClasses K L).card :=
  Finset.card_pos.mpr ⟨-1, neg_one_mem_allowedClasses K L hK⟩

theorem card_allowedClasses_le_totient (K L : ℕ) :
    (allowedClasses K L).card ≤ (primorialOdd L).totient := by
  have : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  calc (allowedClasses K L).card
      ≤ (Finset.univ : Finset (ZMod (primorialOdd L))ˣ).card := Finset.card_le_univ _
    _ = (primorialOdd L).totient := by
        rw [Finset.card_univ, ZMod.card_units_eq_totient]

/-- **Exact CRT upper bound** on the density `|allowedClasses K L| / φ(M_L)`:
bounded by the union over `j ∈ [1, K]` of the prime-splitting CRT products at `r_j = minFac(2j+1)`. -/
theorem card_allowedClasses_div_totient_le (K L : ℕ) :
    ((allowedClasses K L).card : ℝ) / ((primorialOdd L).totient : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 K,
        ∏ ℓ ∈ (oddPrimesUpTo L).filter (fun ℓ ↦ ℓ % (2 * j + 1).minFac = 1),
          (1 - (((2 * j + 1).minFac : ℝ) - 1) / ((ℓ : ℝ) - 1)) := by
  classical
  have : NeZero (primorialOdd L) := ⟨(primorialOdd_pos L).ne'⟩
  have hφ_pos : (0 : ℝ) < ((primorialOdd L).totient : ℝ) :=
    Nat.cast_pos.mpr (primorialOdd_totient_pos L)
  let S : ℕ → Finset (ZMod (primorialOdd L))ˣ := fun j ↦
    Finset.univ.filter fun a ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
      (∑ i ∈ Finset.range (2 * j + 1),
        (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
          (a : ZMod (primorialOdd L))) ^ i) ≠ 0
  have hsub : allowedClasses K L ⊆ (Finset.Icc 1 K).biUnion S := by
    intro a ha
    rw [mem_allowedClasses_iff_castHom] at ha
    rcases ha with ⟨j, hj, hcond⟩
    exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hcond⟩⟩
  have hcard_union : (allowedClasses K L).card ≤ ∑ j ∈ Finset.Icc 1 K, (S j).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hdiv_union :
      ((allowedClasses K L).card : ℝ) / ((primorialOdd L).totient : ℝ) ≤
        ∑ j ∈ Finset.Icc 1 K, ((S j).card : ℝ) / ((primorialOdd L).totient : ℝ) := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_union) hφ_pos.le
  refine hdiv_union.trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  set r := (2 * j + 1).minFac
  have hr_pr : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ 2 * j + 1 := Nat.minFac_dvd (2 * j + 1)
  let P : ∀ ℓ, (ZMod ℓ)ˣ → Prop := fun ℓ b ↦
    ℓ % r = 1 → (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) ≠ 0
  let Rj : Finset (ZMod (primorialOdd L))ˣ :=
    Finset.univ.filter fun a ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
      P ℓ (ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a)
  have hS_sub_R : S j ⊆ Rj := by
    intro a ha
    have ha_cond := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, fun ℓ hℓ _ hsum0 ↦ ?_⟩
    have hval_eq :
        ((ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a : (ZMod ℓ)ˣ) : ZMod ℓ) =
          ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ) (a : ZMod (primorialOdd L)) := by
      rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass]
    rw [hval_eq] at hsum0
    rcases hr_dvd with ⟨m, hm⟩
    have hmul := geom_sum_mul_eq_crd
      (ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ) (a : ZMod (primorialOdd L))) r m
    rw [hsum0, zero_mul, ← hm] at hmul
    exact ha_cond ℓ hℓ hmul.symm
  have hRj_card :
      Rj.card = ∏ ℓ ∈ oddPrimesUpTo L, Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } := by
    have h1 : Rj.card = Nat.card { a : (ZMod (primorialOdd L))ˣ //
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ oddPrimesUpTo L),
          P ℓ (ZMod.unitsMap (dvd_primorialOdd_of_mem hℓ) a) } := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h1]
    exact natCard_units_prod_primes_crd (oddPrimesUpTo L)
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2) P (primorialOdd L) rfl
      (fun _ hℓ ↦ dvd_primorialOdd_of_mem hℓ)
  have hcard_le : ((S j).card : ℝ) / ((primorialOdd L).totient : ℝ) ≤
      (Rj.card : ℝ) / ((primorialOdd L).totient : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hS_sub_R)) hφ_pos.le
  refine hcard_le.trans (le_of_eq ?_)
  rw [hRj_card, primorialOdd_totient]
  push_cast
  rw [← Finset.prod_div_distrib]
  have hfactor : ∀ ℓ ∈ oddPrimesUpTo L,
      (Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } : ℝ) / ((ℓ - 1 : ℕ) : ℝ) =
        if ℓ % r = 1 then 1 - ((r : ℝ) - 1) / ((ℓ : ℝ) - 1) else 1 := by
    intro ℓ hℓ
    have hℓ_pr : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
    have : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hℓ_ge2 : 2 ≤ ℓ := hℓ_pr.two_le
    have hℓ_sub_pos : (0 : ℝ) < (ℓ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge2
      linarith
    have hcast_ℓ : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.cast_sub hℓ_pr.one_le, Nat.cast_one]
    rw [hcast_ℓ]
    split_ifs with hmod
    · have hmodEq : ℓ ≡ 1 [MOD r] := by
        rw [Nat.ModEq, hmod, Nat.mod_eq_of_lt hr_pr.one_lt]
      have hroots : (Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦
          (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) = 0)).card = r - 1 :=
        card_roots_phi_prime_zmod hr_pr hℓ_pr hmodEq
      have hcard_P : Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } = (ℓ - 1) - (r - 1) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦ P ℓ b) =
            Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦
              ¬ (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) = 0) := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hmod, true_imp_iff, ne_eq]
        rw [hEq]
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod ℓ)ˣ))
          (fun b : (ZMod ℓ)ˣ ↦ (∑ i ∈ Finset.range r, (b : ZMod ℓ) ^ i) = 0)
        rw [Finset.card_univ, ZMod.card_units, hroots] at hsum
        omega
      have hr_le_ℓ : r ≤ ℓ := by
        have hdiv : ℓ = r * (ℓ / r) + 1 := by
          have := Nat.div_add_mod ℓ r
          omega
        rcases Nat.eq_zero_or_pos (ℓ / r) with h0 | hpos
        · rw [h0, mul_zero, zero_add] at hdiv; omega
        · nlinarith
      rw [hcard_P, Nat.cast_sub (by omega), Nat.cast_sub hℓ_pr.one_le,
        Nat.cast_sub hr_pr.one_le, Nat.cast_one]
      have hne : (ℓ : ℝ) - 1 ≠ 0 := hℓ_sub_pos.ne'
      field_simp [hne]
    · have hcard_P : Nat.card { b : (ZMod ℓ)ˣ // P ℓ b } = ℓ - 1 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        have hEq : Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦ P ℓ b) = Finset.univ := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, hmod, false_implies]
        rw [hEq, Finset.card_univ, ZMod.card_units]
      rw [hcard_P, Nat.cast_sub hℓ_pr.one_le, Nat.cast_one]
      exact div_self hℓ_sub_pos.ne'
  rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- **OPN bad-class high-exponent implication**: if `n` is an odd perfect number with
`L < n.minFac` and `q ∣ n` is a prime with even exponent whose unit residue class modulo
`primorialOdd L` does NOT lie in `allowedClasses K L`, then `2 * K + 2 ≤ n.factorization q`
(hence `2 * K < n.factorization q`). -/
theorem opn_bad_class_high_exp {n K L q : ℕ}
    (_hodd : Odd n) (hperf : Nat.Perfect n) (hmin : L < n.minFac)
    (hq : q ∈ n.primeFactors) (heven : Even (n.factorization q))
    (hcop : Nat.Coprime q (primorialOdd L))
    (hbad : ZMod.unitOfCoprime q hcop ∉ allowedClasses K L) :
    2 * K + 2 ≤ n.factorization q := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hv_pos : 1 ≤ n.factorization q := (hq_pr.dvd_iff_one_le_factorization hn_ne).mp hq_dvd
  rcases heven with ⟨j, hj⟩
  by_contra hlt
  have hj_mem : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [mem_allowedClasses_iff_castHom] at hbad
  push Not at hbad
  obtain ⟨ℓ, hℓ, hsum0⟩ := hbad j hj_mem
  have hℓ_mem := Finset.mem_filter.mp hℓ
  have hℓ_pr : ℓ.Prime := hℓ_mem.2
  have hℓ_ge3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem.1).1
  have hℓ_leL : ℓ ≤ L := (Finset.mem_Icc.mp hℓ_mem.1).2
  have hcast :
      ZMod.castHom (dvd_primorialOdd_of_mem hℓ) (ZMod ℓ)
        ((ZMod.unitOfCoprime q hcop : (ZMod (primorialOdd L))ˣ) : ZMod (primorialOdd L)) =
      (q : ZMod ℓ) := by
    rw [ZMod.coe_unitOfCoprime, map_natCast]
  simp_rw [hcast] at hsum0
  have hsum_cast : ((∑ i ∈ Finset.range (2 * j + 1), q ^ i : ℕ) : ZMod ℓ) = 0 := by
    push_cast
    exact hsum0
  have hℓ_dvd_sum : ℓ ∣ ∑ i ∈ Finset.range (2 * j + 1), q ^ i :=
    (ZMod.natCast_eq_zero_iff _ ℓ).mp hsum_cast
  have hσ_eq : ∑ i ∈ Finset.range (2 * j + 1), q ^ i = σ 1 (q ^ n.factorization q) := by
    rw [sigma_one_prime_pow hq_pr, show n.factorization q = 2 * j by omega]
  rw [hσ_eq] at hℓ_dvd_sum
  have hσn : σ 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
  have hσ_dvd_2n : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
    rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne]
    exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hq
  have hℓ_dvd_2n : ℓ ∣ 2 * n := dvd_trans hℓ_dvd_sum hσ_dvd_2n
  have hℓ_dvd_n : ℓ ∣ n := (hℓ_pr.dvd_mul.mp hℓ_dvd_2n).resolve_left fun h2 ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 2) h2
    omega
  have hmin_le : n.minFac ≤ ℓ := Nat.minFac_le_of_dvd hℓ_pr.two_le hℓ_dvd_n
  omega

/-- Value-level wrapper of `opn_bad_class_high_exp` that constructs `Nat.Coprime q (primorialOdd L)`
automatically from `L < n.minFac`. -/
theorem opn_bad_class_high_exp_val {n K L q : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hmin : L < n.minFac)
    (hq : q ∈ n.primeFactors) (heven : Even (n.factorization q))
    (hbad : ∀ a ∈ allowedClasses K L, (a : ZMod (primorialOdd L)) ≠ (q : ZMod (primorialOdd L))) :
    2 * K + 2 ≤ n.factorization q := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hmin_le_q : n.minFac ≤ q :=
    Nat.minFac_le_of_dvd hq_pr.two_le (Nat.dvd_of_mem_primeFactors hq)
  have hcop : Nat.Coprime q (primorialOdd L) := coprime_primorialOdd_of_lt hq_pr (by omega)
  refine opn_bad_class_high_exp hodd hperf hmin hq heven hcop fun hmem ↦ ?_
  exact hbad (ZMod.unitOfCoprime q hcop) hmem (ZMod.coe_unitOfCoprime q hcop)

/-! ### Part 5 — Filtered Mod-3 Primorial `K = 1` CRT Engine -/

/-- All primes `ℓ ∈ [7, L]` satisfying `ℓ ≡ 1 (mod 3)`: the exact odd primes `> 3` that can
divide `q² + q + 1`. -/
@[expose] def primesMod3OneUpTo (L : ℕ) : Finset ℕ :=
  (Finset.Icc 7 L).filter (fun ℓ ↦ ℓ.Prime ∧ ℓ % 3 = 1)

/-- The filtered `K = 1` CRT modulus `M_L^* = 3 * ∏_{ℓ ≤ L, ℓ ≡ 1 (3)} ℓ`, omitting all primes
`ℓ ≡ 2 (mod 3)` that cannot divide `q² + q + 1`. For `L = 43`, `M_43^* = 255,828,027`. -/
@[expose] def primorialMod3One (L : ℕ) : ℕ :=
  3 * ∏ ℓ ∈ primesMod3OneUpTo L, ℓ

theorem primorialMod3One_43 : primorialMod3One 43 = 255828027 := by decide

theorem primorialMod3One_pos (L : ℕ) : 0 < primorialMod3One L := by
  unfold primorialMod3One
  have hprod : 0 < ∏ ℓ ∈ primesMod3OneUpTo L, ℓ :=
    Finset.prod_pos fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1.pos
  omega

theorem three_dvd_primorialMod3One (L : ℕ) : 3 ∣ primorialMod3One L :=
  dvd_mul_right 3 _

theorem dvd_primorialMod3One_of_mem {L ℓ : ℕ} (hℓ : ℓ ∈ primesMod3OneUpTo L) :
    ℓ ∣ primorialMod3One L :=
  dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x ↦ x) hℓ) 3

theorem primorialMod3One_totient (L : ℕ) :
    (primorialMod3One L).totient = 2 * ∏ ℓ ∈ primesMod3OneUpTo L, (ℓ - 1) := by
  unfold primorialMod3One
  have hcop : Nat.Coprime 3 (∏ ℓ ∈ primesMod3OneUpTo L, ℓ) := by
    refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
    have hℓ_m := Finset.mem_filter.mp hℓ
    have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp hℓ_m.1).1
    exact (Nat.coprime_primes Nat.prime_three hℓ_m.2.1).mpr (by omega)
  rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_three,
    totient_prod_primes_crd _ fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1]

/-- The exact allowed unit classes modulo `primorialMod3One L` for `K = 1` (`v_q(n) = 2`):
`a ≡ 2 (mod 3)` and `ℓ ∤ (a² + a + 1)` for every prime `ℓ ∈ [7, L]` with `ℓ ≡ 1 (mod 3)`. -/
@[expose] def allowedClassesK1Filtered (L : ℕ) : Finset (ZMod (primorialMod3One L))ˣ :=
  letI : NeZero (primorialMod3One L) := ⟨(primorialMod3One_pos L).ne'⟩
  @Finset.filter (ZMod (primorialMod3One L))ˣ _
    (fun a ↦ (inferInstance : Decidable
      ((a : ZMod (primorialMod3One L)).val % 3 = 2 ∧
        ∀ ℓ ∈ primesMod3OneUpTo L,
          ((a : ZMod (primorialMod3One L)).val ^ 2 +
            (a : ZMod (primorialMod3One L)).val + 1) % ℓ ≠ 0)))
    Finset.univ

/-- The exact surviving density of `allowedClassesK1Filtered L` modulo `primorialMod3One L`:
`(1 / 2) * ∏_{ℓ ≤ L, ℓ ≡ 1 (3)} (1 - 2 / (ℓ - 1))`. -/
@[expose] noncomputable def filteredK1Density (L : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∏ ℓ ∈ primesMod3OneUpTo L, (1 - 2 / ((ℓ : ℝ) - 1))

/-- Exact cardinality of `allowedClassesK1Filtered L`: `∏_{ℓ ∈ [7, L], ℓ ≡ 1 (3)} (ℓ - 3)`. -/
theorem card_allowedClassesK1Filtered (L : ℕ) :
    (allowedClassesK1Filtered L).card = ∏ ℓ ∈ primesMod3OneUpTo L, (ℓ - 3) := by
  classical
  have : NeZero (primorialMod3One L) := ⟨(primorialMod3One_pos L).ne'⟩
  set N := ∏ ℓ ∈ primesMod3OneUpTo L, ℓ
  have hcop3 : Nat.Coprime 3 N := by
    refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
    have hℓ_m := Finset.mem_filter.mp hℓ
    have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp hℓ_m.1).1
    exact (Nat.coprime_primes Nat.prime_three hℓ_m.2.1).mpr (by omega)
  have hdvd_N : ∀ ℓ ∈ primesMod3OneUpTo L, ℓ ∣ N :=
    fun ℓ hℓ ↦ Finset.dvd_prod_of_mem (fun x ↦ x) hℓ
  have hdvd3M : 3 ∣ primorialMod3One L := dvd_mul_right 3 N
  have hdvdNM : N ∣ primorialMod3One L := dvd_mul_left N 3
  let P3 : (ZMod 3)ˣ → Prop := fun b ↦ (b : ZMod 3) = (2 : ZMod 3)
  let Pℓ : ∀ ℓ, (ZMod ℓ)ˣ → Prop := fun ℓ b ↦ (b : ZMod ℓ) ^ 2 + (b : ZMod ℓ) + 1 ≠ 0
  have hiff : ∀ a : (ZMod (primorialMod3One L))ˣ,
      ((a : ZMod (primorialMod3One L)).val % 3 = 2 ∧
        ∀ ℓ ∈ primesMod3OneUpTo L,
          ((a : ZMod (primorialMod3One L)).val ^ 2 +
            (a : ZMod (primorialMod3One L)).val + 1) % ℓ ≠ 0) ↔
      (P3 (ZMod.unitsMap hdvd3M a) ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ primesMod3OneUpTo L),
          Pℓ ℓ (ZMod.unitsMap (hdvd_N ℓ hℓ) (ZMod.unitsMap hdvdNM a))) := by
    intro a
    have hcast3 :
        ((ZMod.unitsMap hdvd3M a : (ZMod 3)ˣ) : ZMod 3) =
          (((a : ZMod (primorialMod3One L)).val : ℕ) : ZMod 3) := by
      rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
        ← map_natCast (ZMod.castHom hdvd3M (ZMod 3)), ZMod.natCast_zmod_val]
    have h3_iff : (a : ZMod (primorialMod3One L)).val % 3 = 2 ↔
        P3 (ZMod.unitsMap hdvd3M a) := by
      dsimp only [P3]
      rw [hcast3, show (2 : ZMod 3) = ((2 : ℕ) : ZMod 3) by norm_num, ZMod.natCast_eq_natCast_iff]
      simp only [Nat.ModEq]
    refine and_congr h3_iff (forall₂_congr fun ℓ hℓ ↦ ?_)
    have hcomp :
        ZMod.unitsMap (hdvd_N ℓ hℓ) (ZMod.unitsMap hdvdNM a) =
        ZMod.unitsMap (dvd_primorialMod3One_of_mem hℓ) a :=
      DFunLike.congr_fun (ZMod.unitsMap_comp (hdvd_N ℓ hℓ) hdvdNM) a
    rw [hcomp]
    have hcastℓ :
        ((ZMod.unitsMap (dvd_primorialMod3One_of_mem hℓ) a : (ZMod ℓ)ˣ) : ZMod ℓ) =
          (((a : ZMod (primorialMod3One L)).val : ℕ) : ZMod ℓ) := by
      rw [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass,
        ← map_natCast (ZMod.castHom (dvd_primorialMod3One_of_mem hℓ) (ZMod ℓ)),
        ZMod.natCast_zmod_val]
    dsimp only [Pℓ]
    rw [hcastℓ]
    have hpoly :
        (((a : ZMod (primorialMod3One L)).val ^ 2 +
            (a : ZMod (primorialMod3One L)).val + 1 : ℕ) : ZMod ℓ) =
          ((a : ZMod (primorialMod3One L)).val : ZMod ℓ) ^ 2 +
            ((a : ZMod (primorialMod3One L)).val : ZMod ℓ) + 1 := by
      push_cast; rfl
    rw [← hpoly, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have hcard1 : (allowedClassesK1Filtered L).card =
      Nat.card { a : (ZMod (primorialMod3One L))ˣ //
        P3 (ZMod.unitsMap hdvd3M a) ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ primesMod3OneUpTo L),
          Pℓ ℓ (ZMod.unitsMap (hdvd_N ℓ hℓ) (ZMod.unitsMap hdvdNM a)) } := by
    unfold allowedClassesK1Filtered
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hEq :
        @Finset.filter (ZMod (primorialMod3One L))ˣ _
          (fun a ↦ (inferInstance : Decidable
            ((a : ZMod (primorialMod3One L)).val % 3 = 2 ∧
              ∀ ℓ ∈ primesMod3OneUpTo L,
                ((a : ZMod (primorialMod3One L)).val ^ 2 +
                  (a : ZMod (primorialMod3One L)).val + 1) % ℓ ≠ 0)))
          Finset.univ =
        Finset.univ.filter (fun a : (ZMod (primorialMod3One L))ˣ ↦
          P3 (ZMod.unitsMap hdvd3M a) ∧
          ∀ (ℓ : ℕ) (hℓ : ℓ ∈ primesMod3OneUpTo L),
            Pℓ ℓ (ZMod.unitsMap (hdvd_N ℓ hℓ) (ZMod.unitsMap hdvdNM a))) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hiff a
    exact congrArg Finset.card hEq
  have hcard1' : (allowedClassesK1Filtered L).card =
      Nat.card { a : (ZMod (3 * N))ˣ //
        P3 (ZMod.unitsMap (dvd_mul_right 3 N) a) ∧
        ∀ (ℓ : ℕ) (hℓ : ℓ ∈ primesMod3OneUpTo L),
          Pℓ ℓ (ZMod.unitsMap (hdvd_N ℓ hℓ) (ZMod.unitsMap (dvd_mul_left N 3) a)) } := hcard1
  have hcardP3 : Nat.card { b : (ZMod 3)ˣ // P3 b } = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide
  have hcardPℓ : ∀ ℓ ∈ primesMod3OneUpTo L, Nat.card { b : (ZMod ℓ)ˣ // Pℓ ℓ b } = ℓ - 3 := by
    intro ℓ hℓ
    have hℓ_m := Finset.mem_filter.mp hℓ
    have hℓ_pr : ℓ.Prime := hℓ_m.2.1
    have hℓ_mod : ℓ % 3 = 1 := hℓ_m.2.2
    have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp hℓ_m.1).1
    have : Fact ℓ.Prime := ⟨hℓ_pr⟩
    have hmodEq : ℓ ≡ 1 [MOD 3] := by rw [Nat.ModEq, hℓ_mod]
    have hroots := card_roots_phi_prime_zmod Nat.prime_three hℓ_pr hmodEq
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hEq : Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦ Pℓ ℓ b) =
        Finset.univ.filter (fun b : (ZMod ℓ)ˣ ↦
          ¬ (∑ i ∈ Finset.range 3, (b : ZMod ℓ) ^ i) = 0) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pℓ,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, ne_eq]
      have hcomm : (1 : ZMod ℓ) + (b : ZMod ℓ) + (b : ZMod ℓ) ^ 2 =
          (b : ZMod ℓ) ^ 2 + (b : ZMod ℓ) + 1 := by ring
      rw [hcomm]
    rw [hEq]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod ℓ)ˣ))
      (fun b : (ZMod ℓ)ˣ ↦ (∑ i ∈ Finset.range 3, (b : ZMod ℓ) ^ i) = 0)
    rw [Finset.card_univ, ZMod.card_units, hroots] at hsum
    omega
  rw [hcard1', natCard_units_mul_crd hcop3 P3
      (fun c : (ZMod N)ˣ ↦ ∀ (ℓ : ℕ) (hℓ : ℓ ∈ primesMod3OneUpTo L),
        Pℓ ℓ (ZMod.unitsMap (hdvd_N ℓ hℓ) c)),
    hcardP3, one_mul,
    natCard_units_prod_primes_crd (primesMod3OneUpTo L)
      (fun _ hℓ ↦ (Finset.mem_filter.mp hℓ).2.1) Pℓ N rfl hdvd_N]
  exact Finset.prod_congr rfl hcardPℓ

/-- Exact rational density at `L = 43`: `d_43 = 1360 / 6561 ≈ 0.2072855`. -/
theorem filteredK1Density_43 : filteredK1Density 43 = 1360 / 6561 := by
  have hS : primesMod3OneUpTo 43 = {7, 13, 19, 31, 37, 43} := by decide
  unfold filteredK1Density
  rw [hS]
  norm_num [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton]

/-- Exact density of `allowedClassesK1Filtered L` equals `filteredK1Density L`. -/
theorem card_allowedClassesK1Filtered_div_totient (L : ℕ) :
    ((allowedClassesK1Filtered L).card : ℝ) / ((primorialMod3One L).totient : ℝ) =
      filteredK1Density L := by
  rw [card_allowedClassesK1Filtered, primorialMod3One_totient, filteredK1Density]
  push_cast
  rw [show (∏ ℓ ∈ primesMod3OneUpTo L, ((ℓ - 3 : ℕ) : ℝ)) /
        (2 * ∏ ℓ ∈ primesMod3OneUpTo L, ((ℓ - 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * ((∏ ℓ ∈ primesMod3OneUpTo L, ((ℓ - 3 : ℕ) : ℝ)) /
        (∏ ℓ ∈ primesMod3OneUpTo L, ((ℓ - 1 : ℕ) : ℝ))) by ring,
    ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
  have hℓ_sub_ne : (ℓ : ℝ) - 1 ≠ 0 := by
    have : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ7
    linarith
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_ofNat, Nat.cast_one]
  field_simp [hℓ_sub_ne]
  ring

theorem filteredK1Density_pos (L : ℕ) : 0 < filteredK1Density L := by
  unfold filteredK1Density
  refine mul_pos (by norm_num) (Finset.prod_pos fun ℓ hℓ ↦ ?_)
  have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).1
  have hℓ_r : (7 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ7
  have h1 : 2 / ((ℓ : ℝ) - 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

theorem opn_k1_filtered_mem_allowedClasses {n L q : ℕ}
    (hperf : Nat.Perfect n) (hmin : max 3 L < n.minFac)
    (hq : q ∈ n.primeFactors) (heven : Even (n.factorization q)) (hle2 : n.factorization q ≤ 2) :
    ∃ hcop : Nat.Coprime q (primorialMod3One L),
      ZMod.unitOfCoprime q hcop ∈ allowedClassesK1Filtered L := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  have hq_ge : n.minFac ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le hq_dvd
  have hfq_pos : 1 ≤ n.factorization q := (hq_pr.dvd_iff_one_le_factorization hn_ne).mp hq_dvd
  have hfq2 : n.factorization q = 2 := by rcases heven with ⟨k, hk⟩; omega
  have hcop : Nat.Coprime q (primorialMod3One L) := by
    unfold primorialMod3One
    refine Nat.Coprime.mul_right ((Nat.coprime_primes hq_pr Nat.prime_three).mpr (by omega)) ?_
    refine Nat.Coprime.prod_right fun ℓ hℓ ↦ ?_
    have hℓ_m := Finset.mem_filter.mp hℓ
    have hℓ_leL : ℓ ≤ L := (Finset.mem_Icc.mp hℓ_m.1).2
    exact (Nat.coprime_primes hq_pr hℓ_m.2.1).mpr (by omega)
  refine ⟨hcop, ?_⟩
  have hσ_dvd_2n : q ^ 2 + q + 1 ∣ 2 * n := by
    have hσn : σ 1 n = 2 * n := by
      rw [sigma_one_apply]
      exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).mp hperf
    have hdvd : σ 1 (q ^ n.factorization q) ∣ 2 * n := by
      rw [← hσn, sigma_one_eq_prod_primeFactors hn_ne]
      exact Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x)) hq
    rwa [hfq2, sigma_one_sq_crd hq_pr] at hdvd
  have : NeZero (primorialMod3One L) := ⟨(primorialMod3One_pos L).ne'⟩
  have hmodM : (ZMod.unitOfCoprime q hcop : ZMod (primorialMod3One L)).val ≡
      q [MOD primorialMod3One L] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
  unfold allowedClassesK1Filtered
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · have hmod3 : (ZMod.unitOfCoprime q hcop : ZMod (primorialMod3One L)).val % 3 = q % 3 :=
      hmodM.of_dvd (three_dvd_primorialMod3One L)
    rw [hmod3]
    have hq_ndvd3 : ¬ 3 ∣ q := fun h ↦ by
      have := (hq_pr.eq_one_or_self_of_dvd 3 h).resolve_left (by decide); omega
    have hq_ne1 : q % 3 ≠ 1 := by
      intro h1
      have h3_dvd : 3 ∣ q ^ 2 + q + 1 := (three_dvd_phi3_iff q).mpr h1
      have h3_n : 3 ∣ n :=
        (Nat.prime_three.dvd_mul.mp (dvd_trans h3_dvd hσ_dvd_2n)).resolve_left (by decide)
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h3_n
      omega
    omega
  · intro ℓ hℓ
    have hℓ_m := Finset.mem_filter.mp hℓ
    have hℓ_pr : ℓ.Prime := hℓ_m.2.1
    have hℓ7 : 7 ≤ ℓ := (Finset.mem_Icc.mp hℓ_m.1).1
    have hℓ_leL : ℓ ≤ L := (Finset.mem_Icc.mp hℓ_m.1).2
    have hmodℓ : (ZMod.unitOfCoprime q hcop : ZMod (primorialMod3One L)).val ≡ q [MOD ℓ] :=
      hmodM.of_dvd (dvd_primorialMod3One_of_mem hℓ)
    intro h0
    have hcong :
        ((ZMod.unitOfCoprime q hcop : ZMod (primorialMod3One L)).val ^ 2 +
          (ZMod.unitOfCoprime q hcop : ZMod (primorialMod3One L)).val + 1) ≡
        (q ^ 2 + q + 1) [MOD ℓ] := ((hmodℓ.pow 2).add hmodℓ).add_right 1
    have hℓ_dvd : ℓ ∣ q ^ 2 + q + 1 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      rw [Nat.ModEq] at hcong; omega
    have hℓ_n : ℓ ∣ n :=
      (hℓ_pr.dvd_mul.mp (dvd_trans hℓ_dvd hσ_dvd_2n)).resolve_left fun h2 ↦ by
        have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    have := Nat.minFac_le_of_dvd hℓ_pr.two_le hℓ_n
    omega

end Strategy.Proofs
