module

public import Assumptions.Proofs.Euler
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.CanonicalForm
public import Strategy.Proofs.ImagQuadClassGroupDescent
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum.Prime
import Strategy.Proofs.CyclotomicValuations
import Strategy.Proofs.ImagQuadMinkowskiBounds
import Strategy.Proofs.ImagQuadUniversalDescentAndGenus
import Strategy.Proofs.PrimePowerCyclotomicConservation
import Strategy.Proofs.SelfContainedSigmaGraphObstructions
import Strategy.Proofs.UniformAndBoundedExpFiniteness

/-!
# Acyclic Multi-Prime Finiteness & Class-Number Coupling

Pure-Mathlib `v4.37.0` formalization (zero `sorry`, zero `axiom`, zero `native_decide`, zero
new global `instance`) establishing:
1. **Block 1**: acyclic multi-prime finiteness for lists `L` of primes `ℓ ≡ 3 (mod 4)`,
   composite `v_q(n) + 1`, `k₀` exceptions, and unbounded `P.α`.
2. **Block 2**: acyclic multi-prime finiteness for lists `L` of all odd primes (prime
   `2 * v_q(m) + 1` included) under `P.α ≤ A`.
3. **Block 3**: bridge from `ImagQuadUniversalDescentAndGenus` / `ImagQuadMinkowskiBounds`
   turning `h(-d) ≤ H` or `d ≤ D` into explicit bounds on `P.α` and `n.factorization q`.
4. **Block 4**: coupled master finiteness theorems eliminating all a priori bounds on `E`, `p`,
   `α`, and `ω(n)`.
5. **Block 5**: `descartesSpoof` anti-spoof filter and `{3, 7}` bipartite sharpness witnesses.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Private Structural & Fiberwise Counting Helpers -/

private theorem params_structure_ma {n : ℕ} (P : OddPerfectParams n) :
    0 < P.m ∧ n.primeFactors = insert P.p P.m.primeFactors ∧ P.p ∉ P.m.primeFactors ∧
    omega n = P.m.primeFactors.card + 1 ∧ n.factorization P.p = P.α ∧
    (∀ q : ℕ, q ≠ P.p → n.factorization q = 2 * P.m.factorization q) := by
  have hm_pos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hpα0 : P.p ^ P.α ≠ 0 := pow_ne_zero P.α P.hp_prime.ne_zero
  have hm20 : P.m ^ 2 ≠ 0 := pow_ne_zero 2 hm_pos.ne'
  have hpf : n.primeFactors = insert P.p P.m.primeFactors := by
    conv_lhs => rw [P.hn_eq]
    rw [Nat.primeFactors_mul hpα0 hm20, Nat.primeFactors_prime_pow (by have := P.hα4; omega) P.hp_prime,
      Nat.primeFactors_pow P.m (by decide), Finset.singleton_union]
  have hp_not_m : P.p ∉ P.m.primeFactors := fun h ↦ P.hp_prime.not_dvd_one
    (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mem_primeFactors h))
  have hpm0 : P.m.factorization P.p = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd ↦
    P.hp_prime.not_dvd_one (by rw [← P.hcop.gcd_eq_one]; exact Nat.dvd_gcd dvd_rfl hd)
  refine ⟨hm_pos, hpf, hp_not_m, by unfold omega; rw [hpf, Finset.card_insert_of_notMem hp_not_m], ?_, ?_⟩
  · rw [congrArg (fun x ↦ x.factorization P.p) P.hn_eq, Nat.factorization_mul hpα0 hm20, add_apply,
      P.hp_prime.factorization_pow, Nat.factorization_pow, Finsupp.single_eq_same, smul_apply,
      smul_eq_mul, hpm0, mul_zero, add_zero]
  · intro q hqp
    rw [congrArg (fun x ↦ x.factorization q) P.hn_eq, Nat.factorization_mul hpα0 hm20, add_apply,
      P.hp_prime.factorization_pow, Nat.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add,
      smul_apply, smul_eq_mul]

private theorem odd_of_dvd_odd_ma {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a :=
  (Nat.even_or_odd a).resolve_left fun h ↦
    (Nat.not_even_iff_odd.mpr hb) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp h) hab))

private theorem sigma_prime_pow_dvd_of_succ_dvd_ma {q d a : ℕ} (hq : q.Prime) (hd : 1 ≤ d)
    (hdvd : d ∣ a + 1) : σ 1 (q ^ (d - 1)) ∣ σ 1 (q ^ a) := by
  rcases hdvd with ⟨k, hk⟩
  rw [sigma_one_prime_pow hq, sigma_one_prime_pow hq, Nat.sub_add_cancel hd, hk,
    geom_sum_range_mul_nat]
  exact dvd_mul_right _ _

private theorem card_le_factorization_of_prime_dvd_sigma_ma {n r : ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n) (hr : r.Prime) (hr_odd : Odd r)
    {S : Finset ℕ} (hS_sub : S ⊆ P.m.primeFactors)
    (hr_dvd : ∀ q ∈ S, r ∣ σ 1 (q ^ n.factorization q)) :
    S.card ≤ n.factorization r := by
  obtain ⟨_, hpf, _, _, _, _⟩ := params_structure_ma P
  have hn0 : n ≠ 0 := hperf.2.ne'
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hpow_dvd_2n : r ^ S.card ∣ 2 * n := by
    rw [← hσ_eq, ← Finset.prod_const]
    exact dvd_trans (Finset.prod_dvd_prod_of_dvd _ _ hr_dvd)
      (Finset.prod_dvd_prod_of_subset _ _ _ fun q hq ↦ by
        rw [hpf]; exact Finset.mem_insert_of_mem (hS_sub hq))
  have hcop2 : Nat.Coprime (r ^ S.card) 2 :=
    ((Nat.coprime_primes hr Nat.prime_two).mpr (by have := Nat.odd_iff.mp hr_odd; omega)).pow_left _
  exact (hr.pow_dvd_iff_le_factorization hn0).mp (hcop2.dvd_of_dvd_mul_left hpow_dvd_2n)

private theorem card_le_of_non_euler_sigma_prime_ma {n ℓ E : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E)
    {S : Finset ℕ} (hS_sub : S ⊆ P.m.primeFactors)
    (hS_wit : ∀ q ∈ S, ∃ r : ℕ, r.Prime ∧ Odd r ∧ r ≠ P.p ∧ r % ℓ = 1 ∧
      r ∣ σ 1 (q ^ n.factorization q)) :
    S.card ≤ E * (P.m.primeFactors.filter (fun r ↦ r % ℓ = 1)).card := by
  classical
  obtain ⟨_, hpf, _, _, _, _⟩ := params_structure_ma P
  have hn0 : n ≠ 0 := hperf.2.ne'
  set M := P.m.primeFactors.filter (fun r ↦ r % ℓ = 1)
  let f : ℕ → ℕ := fun q ↦ if h : q ∈ S then Classical.choose (hS_wit q h) else 1
  have hf_spec : ∀ q ∈ S, (f q).Prime ∧ Odd (f q) ∧ f q ≠ P.p ∧ f q % ℓ = 1 ∧
      f q ∣ σ 1 (q ^ n.factorization q) := fun q hq ↦ by
    have : f q = Classical.choose (hS_wit q hq) := dite_eq_left hq
    rw [this]; exact Classical.choose_spec (hS_wit q hq)
  have hσ_eq : ∏ q ∈ n.primeFactors, σ 1 (q ^ n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_primeFactors hn0, sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hperf.2).mp hperf
  have hf_mem : ∀ q ∈ S, f q ∈ M := fun q hq ↦ by
    have hfq := hf_spec q hq
    have hfq_2n : f q ∣ 2 * n := hσ_eq ▸ dvd_trans hfq.2.2.2.2
      (Finset.dvd_prod_of_mem (fun x ↦ σ 1 (x ^ n.factorization x))
        (by rw [hpf]; exact Finset.mem_insert_of_mem (hS_sub hq)))
    have hfq_n : f q ∣ n := (hfq.1.dvd_mul.mp hfq_2n).resolve_left fun h2 ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hfq.1 Nat.prime_two).mp h2
      have := Nat.odd_iff.mp hfq.2.1; omega
    have hmem_n : f q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hfq.1, hfq_n, hn0⟩
    rw [hpf, Finset.mem_insert] at hmem_n
    exact Finset.mem_filter.mpr ⟨hmem_n.resolve_left hfq.2.2.1, hfq.2.2.2.1⟩
  calc S.card = ∑ r ∈ M, (S.filter (fun q ↦ f q = r)).card :=
        Finset.card_eq_sum_card_fiberwise hf_mem
    _ ≤ ∑ _r ∈ M, E := Finset.sum_le_sum fun r hr ↦ by
        have hrm := (Finset.mem_filter.mp hr).1
        have hr_pr := Nat.prime_of_mem_primeFactors hrm
        have hr_odd := odd_of_dvd_odd_ma hodd
          (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hrm))
        refine le_trans (card_le_factorization_of_prime_dvd_sigma_ma hperf P hr_pr hr_odd
          (fun q hq ↦ hS_sub (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_) (hE r hrm)
        rw [← (Finset.mem_filter.mp hq).2]; exact (hf_spec q (Finset.mem_filter.mp hq).1).2.2.2.2
    _ = E * M.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private theorem recurrence_bound_ma (E C : ℕ) (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hstep : ∀ k, f (k + 1) ≤ f k + E * (f k + C)) : ∀ k, f k ≤ ((E + 1) ^ k - 1) * C := fun k ↦ by
  induction k with
  | zero => rw [hf0]; exact Nat.zero_le _
  | succ k ih =>
    have hmul_id : (E + 1) * ((E + 1) ^ k - 1) + E = (E + 1) ^ (k + 1) - 1 := by
      have hx : (E + 1) ^ (k + 1) = (E + 1) * ((E + 1) ^ k - 1) + E + 1 := calc
        (E + 1) ^ (k + 1) = (E + 1) * (E + 1) ^ k := by rw [pow_succ, mul_comm]
        _ = (E + 1) * (((E + 1) ^ k - 1) + 1) := by
          rw [Nat.sub_add_cancel (Nat.one_le_pow k (E + 1) (Nat.succ_pos E))]
        _ = (E + 1) * ((E + 1) ^ k - 1) + E + 1 := by ring
      rw [hx, Nat.add_sub_cancel]
    calc f (k + 1) ≤ (E + 1) * f k + E * C := by have := hstep k; linarith
      _ ≤ (E + 1) * (((E + 1) ^ k - 1) * C) + E * C :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (E + 1) ih) (E * C)
      _ = ((E + 1) * ((E + 1) ^ k - 1) + E) * C := by ring
      _ = ((E + 1) ^ (k + 1) - 1) * C := by rw [hmul_id]

private theorem omega_le_of_acyclic_core_ma {n E k₀ M_cap B_add : ℕ} {L : List ℕ} {U : Finset ℕ}
    (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ Odd ℓ) (hU_card : U.card ≤ k₀)
    (hacyc : ∀ q ∈ P.m.primeFactors \ U,
      ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)
    (hM_cap : ∀ i : Fin L.length, n.factorization L[i] ≤ M_cap)
    (hS_bound : ∀ i : Fin L.length,
      ((P.m.primeFactors \ U).filter
        (fun q ↦ L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)).card ≤
        E * ((P.m.primeFactors.filter (fun r ↦ r % L[i] = 1)).card + B_add)) :
    omega n ≤ 1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + M_cap + B_add) := by
  classical
  obtain ⟨_, hpf, _, homega, _, _⟩ := params_structure_ma P
  set S : Fin L.length → Finset ℕ := fun i ↦ (P.m.primeFactors \ U).filter
    (fun q ↦ L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)
  set A : ℕ → Finset ℕ := fun k ↦ (Finset.univ.filter (fun j : Fin L.length ↦ j.1 < k)).biUnion S
  have hA0 : (A 0).card = 0 := by
    simp only [A, Nat.not_lt_zero, Finset.filter_false, Finset.biUnion_empty, Finset.card_empty]
  have hstep : ∀ k, (A (k + 1)).card ≤ (A k).card + E * ((A k).card + (k₀ + M_cap + B_add)) := fun k ↦ by
    by_cases hk : k < L.length
    · let i : Fin L.length := ⟨k, hk⟩
      have hℓ_info := hL L[i] (List.getElem_mem i.isLt)
      set B_i := (n.primeFactors.filter (fun r ↦ L[i] ^ 1 ∣ n.factorization r + 1)).filter
        (fun r ↦ r % L[i] = 1)
      have hB_le : B_i.card ≤ M_cap := by
        have hcap := (odd_perfect_ell_valuation_cap_multi_level hperf hℓ_info.1 hℓ_info.2 le_rfl).2
        rw [one_mul] at hcap; exact le_trans hcap (hM_cap i)
      have hM_sub : P.m.primeFactors.filter (fun r ↦ r % L[i] = 1) ⊆ U ∪ (B_i ∪ A k) := fun r hr ↦ by
        have hrm := (Finset.mem_filter.mp hr).1; have hrmod := (Finset.mem_filter.mp hr).2
        by_cases hrU : r ∈ U
        · exact Finset.mem_union_left _ hrU
        · refine Finset.mem_union_right _ ?_
          by_cases hr_dvd : L[i] ∣ n.factorization r + 1
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨by rw [hpf]; exact Finset.mem_insert_of_mem hrm, by rwa [pow_one]⟩, hrmod⟩)
          · obtain ⟨j, hj_dvd, hj_acyc⟩ := hacyc r (Finset.mem_sdiff.mpr ⟨hrm, hrU⟩)
            have hj_lt : j.1 < k := by
              by_contra hge
              rcases lt_or_eq_of_le (show k ≤ j.1 by omega) with hlt | heq
              · exact hj_acyc i hlt hrmod
              · have hji : j = i := Fin.ext heq.symm; exact hr_dvd (hji ▸ hj_dvd)
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hrm, hrU⟩, hj_dvd, hj_acyc⟩⟩)
      have hM_le : (P.m.primeFactors.filter (fun r ↦ r % L[i] = 1)).card ≤ (A k).card + (k₀ + M_cap) := by
        have := Finset.card_le_card hM_sub; have := Finset.card_union_le U (B_i ∪ A k)
        have := Finset.card_union_le B_i (A k); omega
      have hA_sub : A (k + 1) ⊆ A k ∪ S i := fun q hq ↦ by
        obtain ⟨j, hj_f, hj_S⟩ := Finset.mem_biUnion.mp hq
        have hj_lt := (Finset.mem_filter.mp hj_f).2
        by_cases hjk : j.1 < k
        · exact Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩, hj_S⟩)
        · exact Finset.mem_union_right _ ((Fin.ext (show j.1 = k by omega) : j = i) ▸ hj_S)
      have hA_card := le_trans (Finset.card_le_card hA_sub) (Finset.card_union_le (A k) (S i))
      have hSi_le : (S i).card ≤ E * ((A k).card + (k₀ + M_cap + B_add)) :=
        le_trans (hS_bound i) (Nat.mul_le_mul_left E (by omega))
      omega
    · have hA_eq : A (k + 1) = A k := by
        ext q; simp only [A, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> rintro ⟨j, _, hS⟩ <;> exact ⟨j, by have := j.isLt; omega, hS⟩
      rw [hA_eq]; exact Nat.le_add_right _ _
  have hAt := recurrence_bound_ma E (k₀ + M_cap + B_add) (fun k ↦ (A k).card) hA0 hstep L.length
  have hm_sub : P.m.primeFactors ⊆ U ∪ A L.length := fun q hq ↦ by
    by_cases hqU : q ∈ U
    · exact Finset.mem_union_left _ hqU
    · obtain ⟨i, hi_dvd, hi_acyc⟩ := hacyc q (Finset.mem_sdiff.mpr ⟨hq, hqU⟩)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, i.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq, hqU⟩, hi_dvd, hi_acyc⟩⟩)
  have hm_card := le_trans (Finset.card_le_card hm_sub) (Finset.card_union_le U (A L.length))
  omega

/-! ### Block 1 — Acyclic Multi-Prime Engine (Unbounded `P.α`, Composite Exponents) -/

/-- **Acyclic Multi-Prime `ω(n)` Bound (Unbounded `P.α`, Composite Exponents)**:
for any list `L` of primes `ℓ ≡ 3 (mod 4)` (forcing `P.p ∉ L`), `omega n ≤ 1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + E)`. -/
theorem omega_le_of_acyclic_multi_prime_composite {n E k₀ : ℕ} {L : List ℕ} {U : Finset ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ % 4 = 3)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) (hU : U.card ≤ k₀)
    (hcomp : ∀ q ∈ P.m.primeFactors \ U, ¬ (n.factorization q + 1).Prime)
    (hacyc : ∀ q ∈ P.m.primeFactors \ U,
      ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1) :
    omega n ≤ 1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + E) := by
  obtain ⟨hm_pos, hpf, hp_not_m, _, _, hfact_ne⟩ := params_structure_ma P
  have hL_odd : ∀ ℓ ∈ L, ℓ.Prime ∧ Odd ℓ := fun ℓ hℓ ↦
    ⟨(hL ℓ hℓ).1, Nat.odd_iff.mpr (by have := (hL ℓ hℓ).2; omega)⟩
  have hM_cap : ∀ i : Fin L.length, n.factorization L[i] ≤ E := fun i ↦ by
    by_cases hmem : L[i] ∈ P.m.primeFactors
    · exact hE L[i] hmem
    · have hne_p : L[i] ≠ P.p := by have := (hL L[i] (List.getElem_mem i.isLt)).2; have := P.hp4; omega
      have h0 : n.factorization L[i] = 0 := by
        by_contra hne
        have : L[i] ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
        rw [hpf, Finset.mem_insert] at this; exact this.elim hne_p hmem
      omega
  simpa only [add_zero] using omega_le_of_acyclic_core_ma (M_cap := E) (B_add := 0)
    hperf P hL_odd hU hacyc hM_cap fun i ↦ by
      rw [add_zero]
      have hℓ_info := hL L[i] (List.getElem_mem i.isLt)
      have hℓ3 : 3 ≤ L[i] := by have := hℓ_info.1.two_le; have := hℓ_info.2; omega
      refine card_le_of_non_euler_sigma_prime_ma hodd hperf P hE
        (fun q hq ↦ (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1) fun q hq ↦ ?_
      have hq_sdiff := (Finset.mem_filter.mp hq).1; have hqm := (Finset.mem_sdiff.mp hq_sdiff).1
      have hq_dvd := (Finset.mem_filter.mp hq).2.1; have hq_pr := Nat.prime_of_mem_primeFactors hqm
      have hq_odd := odd_of_dvd_odd_ma hodd
        (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hqm))
      have hq_fq := hfact_ne q (fun h ↦ hp_not_m (h ▸ hqm))
      have hq_e1 := hq_pr.factorization_pos_of_dvd hm_pos.ne' (Nat.dvd_of_mem_primeFactors hqm)
      obtain ⟨r₁, hr₁_pr, hr₁_odd, hr₁_dvd, hr₁_mod, hord₁⟩ :=
        zsigmondy_orderOf_primitive hq_pr hq_odd hℓ3
      obtain ⟨r₂, hr₂_pr, hr₂_odd, hr₂_dvd, hr₂_mod, hord₂⟩ :=
        zsigmondy_orderOf_primitive hq_pr hq_odd (by omega : 3 ≤ n.factorization q + 1)
      have hr₁_ne_r₂ : r₁ ≠ r₂ := fun heq ↦
        hcomp q hq_sdiff ((hord₁.symm.trans (heq ▸ hord₂)) ▸ hℓ_info.1)
      have hr₁_σ := dvd_trans hr₁_dvd (sigma_prime_pow_dvd_of_succ_dvd_ma hq_pr (by omega) hq_dvd)
      have hr₂_σ : r₂ ∣ σ 1 (q ^ n.factorization q) := by rwa [Nat.add_sub_cancel] at hr₂_dvd
      have hr₂_mod_ℓ : r₂ % L[i] = 1 := by
        rcases hq_dvd with ⟨c, hc⟩; set q₂ := r₂ / (n.factorization q + 1)
        have hdiv : (n.factorization q + 1) * q₂ + 1 = r₂ := by
          simpa only [hr₂_mod] using Nat.div_add_mod r₂ (n.factorization q + 1)
        rw [show r₂ = L[i] * (c * q₂) + 1 by rw [← hdiv, hc]; ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hℓ_info.1.one_lt]
      by_cases hr₁_p : r₁ ≠ P.p
      · exact ⟨r₁, hr₁_pr, hr₁_odd, hr₁_p, hr₁_mod, hr₁_σ⟩
      · push Not at hr₁_p
        exact ⟨r₂, hr₂_pr, hr₂_odd, fun h ↦ hr₁_ne_r₂ (hr₁_p.trans h.symm), hr₂_mod_ℓ, hr₂_σ⟩

/-- **Unconditional Acyclic Multi-Prime Composite Finiteness (`P.α` unbounded)**. -/
theorem finite_opn_of_acyclic_multi_prime_mod3_composite {L : List ℕ} {E k₀ : ℕ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ % 4 = 3) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ),
      (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) ∧ U.card ≤ k₀ ∧
      (∀ q ∈ P.m.primeFactors \ U, ¬ (n.factorization q + 1).Prime ∧
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite :=
  (dickson_odd_perfect_omega_le_finite (1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + E))).subset
    fun _ ⟨hodd, hperf, P, _, hE, hU, hall⟩ ↦ ⟨hodd, hperf,
      omega_le_of_acyclic_multi_prime_composite hodd hperf P hL hE hU
        (fun q hq ↦ (hall q hq).1) (fun q hq ↦ (hall q hq).2)⟩

/-! ### Block 2 — Acyclic Multi-Prime Engine at Bounded `P.α ≤ A` (ALL Exponents, Prime Included) -/

/-- **Acyclic Multi-Prime `ω(n)` Bound at Bounded `P.α ≤ A` (ALL Odd Primes & Prime Exponents)**:
`omega n ≤ 1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + max E A + A)`. -/
theorem omega_le_of_acyclic_multi_prime_bounded_alpha {n E A k₀ : ℕ} {L : List ℕ} {U : Finset ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ Odd ℓ) (hα : P.α ≤ A)
    (hE : ∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) (hU : U.card ≤ k₀)
    (hacyc : ∀ q ∈ P.m.primeFactors \ U,
      ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1) :
    omega n ≤ 1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + max E A + A) := by
  obtain ⟨hm_pos, hpf, hp_not_m, homega, hfact_p, hfact_ne⟩ := params_structure_ma P
  by_cases hE0 : E = 0
  · have hm_empty : P.m.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
      have := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm_pos.ne'
        (Nat.dvd_of_mem_primeFactors hq)
      have := hfact_ne q (fun h ↦ hp_not_m (h ▸ hq)); have := hE q hq; omega
    rw [hm_empty, Finset.card_empty] at homega; omega
  · have hE1 : 1 ≤ E := Nat.pos_of_ne_zero hE0
    have hM_cap : ∀ i : Fin L.length, n.factorization L[i] ≤ max E A := fun i ↦ by
      by_cases hp : L[i] = P.p
      · rw [hp, hfact_p]; exact le_trans hα (le_max_right E A)
      · by_cases hmem : L[i] ∈ P.m.primeFactors
        · exact le_trans (hE L[i] hmem) (le_max_left E A)
        · have h0 : n.factorization L[i] = 0 := by
            by_contra hne
            have : L[i] ∈ n.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
            rw [hpf, Finset.mem_insert] at this; exact this.elim hp hmem
          omega
    exact omega_le_of_acyclic_core_ma (M_cap := max E A) (B_add := A)
      hperf P hL hU hacyc hM_cap fun i ↦ by
        set Si := (P.m.primeFactors \ U).filter
          (fun q ↦ L[i] ∣ n.factorization q + 1 ∧ ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)
        have hSi_sub : Si ⊆ P.m.primeFactors := fun q hq ↦
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).1
        have hℓ_info := hL L[i] (List.getElem_mem i.isLt)
        have hℓ3 : 3 ≤ L[i] := by have := hℓ_info.1.two_le; have := Nat.odd_iff.mp hℓ_info.2; omega
        have hp_odd : Odd P.p := Nat.odd_iff.mpr (by have := P.hp4; omega)
        have hp_card : (Si.filter (fun q ↦ P.p ∣ σ 1 (q ^ n.factorization q))).card ≤ E * A :=
          le_trans (le_trans (hfact_p ▸ card_le_factorization_of_prime_dvd_sigma_ma hperf P P.hp_prime
            hp_odd (fun q hq ↦ hSi_sub (Finset.mem_filter.mp hq).1)
            (fun q hq ↦ (Finset.mem_filter.mp hq).2)) hα) (Nat.le_mul_of_pos_left A hE1)
        have hnp_card : (Si.filter (fun q ↦ ¬ P.p ∣ σ 1 (q ^ n.factorization q))).card ≤
            E * (P.m.primeFactors.filter (fun r ↦ r % L[i] = 1)).card := by
          refine card_le_of_non_euler_sigma_prime_ma hodd hperf P hE
            (fun q hq ↦ hSi_sub (Finset.mem_filter.mp hq).1) fun q hq ↦ ?_
          have hqSi := (Finset.mem_filter.mp hq).1; have hndvd_p := (Finset.mem_filter.mp hq).2
          have hqm := hSi_sub hqSi; have hq_pr := Nat.prime_of_mem_primeFactors hqm
          have hq_odd := odd_of_dvd_odd_ma hodd
            (Nat.dvd_of_mem_primeFactors (by rw [hpf]; exact Finset.mem_insert_of_mem hqm))
          obtain ⟨r, hr_pr, hr_odd, hr_dvd, hr_mod, _⟩ :=
            zsigmondy_orderOf_primitive hq_pr hq_odd hℓ3
          have hr_σ := dvd_trans hr_dvd
            (sigma_prime_pow_dvd_of_succ_dvd_ma hq_pr (by omega) (Finset.mem_filter.mp hqSi).2.1)
          exact ⟨r, hr_pr, hr_odd, fun h ↦ hndvd_p (h ▸ hr_σ), hr_mod, hr_σ⟩
        have hsplit := Finset.card_filter_add_card_filter_not (s := Si)
          (p := fun q ↦ P.p ∣ σ 1 (q ^ n.factorization q))
        rw [mul_add]; omega

/-- **Unconditional Acyclic Multi-Prime Finiteness at Bounded `P.α ≤ A` (ALL Exponents)**. -/
theorem finite_opn_of_acyclic_multi_prime_bounded_alpha {L : List ℕ} {E A k₀ : ℕ}
    (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ Odd ℓ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ),
      P.α ≤ A ∧ (∀ q ∈ P.m.primeFactors, n.factorization q ≤ E) ∧ U.card ≤ k₀ ∧
      (∀ q ∈ P.m.primeFactors \ U,
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite :=
  (dickson_odd_perfect_omega_le_finite
    (1 + k₀ + ((E + 1) ^ L.length - 1) * (k₀ + max E A + A))).subset
    fun _ ⟨hodd, hperf, P, _, hα, hE, hU, hacyc⟩ ↦
      ⟨hodd, hperf, omega_le_of_acyclic_multi_prime_bounded_alpha hodd hperf P hL hα hE hU hacyc⟩

/-! ### Block 3 — Bridge from `ImagQuadUniversalDescentAndGenus` to `P.α` & `v_q(n)` Bounds -/

/-- **Automatic Euler Exponent Bound**: `h(-d_A) ≤ H → P.α ≤ max (2 * H) 1` and
`d_A ≤ D → P.α ≤ max (2 * (69 * D ^ 3)) 1` (with `P.α = 1` automatic). -/
theorem euler_alpha_le_of_classNumber_or_dA {n H D : ℕ} (P : OddPerfectParams n) :
    ((5 ≤ P.α → ∃ d_A w_A : ℕ, ∃ hd_A : 0 < d_A,
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ imagQuadClassNumber d_A hd_A ≤ H) →
      P.α ≤ max (2 * H) 1) ∧
    ((5 ≤ P.α → ∃ d_A w_A : ℕ, 0 < d_A ∧
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ d_A ≤ D) →
      P.α ≤ max (2 * (69 * D ^ 3)) 1) := by
  have hα4 := P.hα4
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases h5 : 5 ≤ P.α
    · obtain ⟨_, _, hd_A, heq, hh⟩ := h h5
      have := (opn_alpha_ge_five_k_dvd_classNumber_dA P h5 hd_A heq).2.1; omega
    · omega
  · by_cases h5 : 5 ≤ P.α
    · obtain ⟨d_A, _, hd_A, heq, hd⟩ := h h5
      have hk4 := (opn_alpha_ge_five_dA_growth_lower_bound P h5 hd_A heq).2.2.2.2.1
      have hk_pow := Nat.le_self_pow (by decide : 4 ≠ 0) ((P.α + 1) / 2)
      have hd3 := Nat.mul_le_mul_left 69 (Nat.pow_le_pow_left hd 3); omega
    · omega

/-- **Automatic Non-Euler Exponent Bound**: `h(-d_q) ≤ H → n.factorization q ≤ max H 4` and
`d_q ≤ D → n.factorization q ≤ max (69 * D ^ 3) 4` (`(q = 3, e = 2)` gives `v_3 = 4 ≤ max _ 4`). -/
theorem non_euler_exp_le_of_classNumber_or_dq {n q d_q w_q H D : ℕ}
    (P : OddPerfectParams n) (hq : q ∈ P.m.primeFactors)
    (hd_q : 0 < d_q) (heq : q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2) :
    (imagQuadClassNumber d_q hd_q ≤ H → n.factorization q ≤ max H 4) ∧
    (d_q ≤ D → n.factorization q ≤ max (69 * D ^ 3) 4) := by
  obtain ⟨_, _, hp_not_m, _, _, hfact_ne⟩ := params_structure_ma P
  have hfq : n.factorization q = 2 * P.m.factorization q := hfact_ne q (fun h ↦ hp_not_m (h ▸ hq))
  by_cases h32 : q = 3 ∧ P.m.factorization q = 2
  · rw [hfq, h32.2]; exact ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _⟩
  · obtain ⟨hdvd, _, hk4, _⟩ := opn_non_euler_all_dvd_classNumber_and_bounds P hq hd_q h32 heq
    refine ⟨fun hh ↦ ?_, fun hd ↦ ?_⟩
    · have := (Nat.le_of_dvd (imagQuadClassNumber_pos hd_q) hdvd).trans hh; omega
    · have hk_pow := Nat.le_self_pow (by decide : 4 ≠ 0) (2 * P.m.factorization q + 1)
      have hd3 := Nat.mul_le_mul_left 69 (Nat.pow_le_pow_left hd 3); omega

/-! ### Block 4 — Coupled Master Finiteness Theorems (Zero A Priori Bounds on `E`, `p`, `α`, `ω(n)`) -/

/-- **Coupled Master I — Uniform OPNs for ALL `e ≥ 1` (Prime `2e + 1` Included)** under
`h(-d_A) ≤ H` or `d_A ≤ D` (`P.p`, `P.α`, `ω(n)` unbounded a priori). -/
theorem finite_uniform_opn_all_e_of_bounded_euler_classNumber_or_dA {e H D : ℕ} (he : 1 ≤ e) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, P.m.factorization q = e) ∧
      (5 ≤ P.α → ∃ d_A w_A : ℕ, ∃ hd_A : 0 < d_A,
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ imagQuadClassNumber d_A hd_A ≤ H)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, P.m.factorization q = e) ∧
      (5 ≤ P.α → ∃ d_A w_A : ℕ, 0 < d_A ∧
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ d_A ≤ D)}.Finite :=
  ⟨(uniform_opn_finiteness_bounded_alpha (e := e) (A := max (2 * H) 1) he).subset
      fun _ ⟨hodd, hperf, P, hunif, hH⟩ ↦
        ⟨hodd, hperf, P, (euler_alpha_le_of_classNumber_or_dA (H := H) (D := 0) P).1 hH, hunif⟩,
   (uniform_opn_finiteness_bounded_alpha (e := e) (A := max (2 * (69 * D ^ 3)) 1) he).subset
      fun _ ⟨hodd, hperf, P, hunif, hD⟩ ↦
        ⟨hodd, hperf, P, (euler_alpha_le_of_classNumber_or_dA (H := 0) (D := D) P).2 hD, hunif⟩⟩

/-- **Coupled Master II — Acyclic Multi-Prime Composite Finiteness (ZERO Bounds on `E`, `p`, `α`, `ω(n)`)**. -/
theorem finite_acyclic_multi_prime_composite_of_bounded_non_euler_classNumber_or_dq
    {L : List ℕ} {k₀ H D : ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ ℓ % 4 = 3) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ), U.card ≤ k₀ ∧
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, ∃ hd_q : 0 < d_q,
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ imagQuadClassNumber d_q hd_q ≤ H) ∧
      (∀ q ∈ P.m.primeFactors \ U, ¬ (n.factorization q + 1).Prime ∧
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ), U.card ≤ k₀ ∧
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, 0 < d_q ∧
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ d_q ≤ D) ∧
      (∀ q ∈ P.m.primeFactors \ U, ¬ (n.factorization q + 1).Prime ∧
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite :=
  ⟨(finite_opn_of_acyclic_multi_prime_mod3_composite (E := max H 4) (k₀ := k₀) hL).subset
      fun _ ⟨hodd, hperf, P, U, hU, hH, hall⟩ ↦ ⟨hodd, hperf, P, U, fun q hq ↦
        let ⟨_, _, hd_q, heq, hh⟩ := hH q hq
        (non_euler_exp_le_of_classNumber_or_dq (H := H) (D := 0) P hq hd_q heq).1 hh, hU, hall⟩,
   (finite_opn_of_acyclic_multi_prime_mod3_composite (E := max (69 * D ^ 3) 4) (k₀ := k₀) hL).subset
      fun _ ⟨hodd, hperf, P, U, hU, hD, hall⟩ ↦ ⟨hodd, hperf, P, U, fun q hq ↦
        let ⟨_, _, hd_q, heq, hd⟩ := hD q hq
        (non_euler_exp_le_of_classNumber_or_dq (H := 0) (D := D) P hq hd_q heq).2 hd, hU, hall⟩⟩

/-- **Coupled Master III — Acyclic Multi-Prime All-Exponent Finiteness (Prime Exponents Included)**. -/
theorem finite_acyclic_multi_prime_all_exp_of_bounded_classNumbers_or_discs
    {L : List ℕ} {k₀ H_A H_q D_A D_q : ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime ∧ Odd ℓ) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ), U.card ≤ k₀ ∧
      (5 ≤ P.α → ∃ d_A w_A : ℕ, ∃ hd_A : 0 < d_A,
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ imagQuadClassNumber d_A hd_A ≤ H_A) ∧
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, ∃ hd_q : 0 < d_q,
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ imagQuadClassNumber d_q hd_q ≤ H_q) ∧
      (∀ q ∈ P.m.primeFactors \ U,
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n) (U : Finset ℕ), U.card ≤ k₀ ∧
      (5 ≤ P.α → ∃ d_A w_A : ℕ, 0 < d_A ∧
        P.p ^ ((P.α + 1) / 2) - 1 = d_A * w_A ^ 2 ∧ d_A ≤ D_A) ∧
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, 0 < d_q ∧
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ d_q ≤ D_q) ∧
      (∀ q ∈ P.m.primeFactors \ U,
        ∃ i : Fin L.length, L[i] ∣ n.factorization q + 1 ∧
          ∀ j : Fin L.length, j < i → q % L[j] ≠ 1)}.Finite :=
  ⟨(finite_opn_of_acyclic_multi_prime_bounded_alpha
      (E := max H_q 4) (A := max (2 * H_A) 1) (k₀ := k₀) hL).subset
      fun _ ⟨hodd, hperf, P, U, hU, hHA, hHq, hacyc⟩ ↦ ⟨hodd, hperf, P, U,
        (euler_alpha_le_of_classNumber_or_dA (H := H_A) (D := 0) P).1 hHA, fun q hq ↦
        let ⟨_, _, hd_q, heq, hh⟩ := hHq q hq
        (non_euler_exp_le_of_classNumber_or_dq (H := H_q) (D := 0) P hq hd_q heq).1 hh, hU, hacyc⟩,
   (finite_opn_of_acyclic_multi_prime_bounded_alpha
      (E := max (69 * D_q ^ 3) 4) (A := max (2 * (69 * D_A ^ 3)) 1) (k₀ := k₀) hL).subset
      fun _ ⟨hodd, hperf, P, U, hU, hDA, hDq, hacyc⟩ ↦ ⟨hodd, hperf, P, U,
        (euler_alpha_le_of_classNumber_or_dA (H := 0) (D := D_A) P).2 hDA, fun q hq ↦
        let ⟨_, _, hd_q, heq, hd⟩ := hDq q hq
        (non_euler_exp_le_of_classNumber_or_dq (H := 0) (D := D_q) P hq hd_q heq).2 hd, hU, hacyc⟩⟩

/-- **Coupled Master IV — Conjunctive Two-Prime Finiteness (ZERO Bounds on `E` and `P.α`)**. -/
theorem finite_two_prime_conjunctive_of_bounded_non_euler_classNumber_or_dq
    {ℓ₁ ℓ₂ k₀ H D : ℕ}
    (hℓ₁ : ℓ₁.Prime) (hℓ₁_odd : Odd ℓ₁)
    (hℓ₂ : ℓ₂.Prime) (hℓ₂_odd : Odd ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, ∃ hd_q : 0 < d_q,
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ imagQuadClassNumber d_q hd_q ≤ H) ∧
      (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))).card ≤ k₀}.Finite ∧
    {n : ℕ | Odd n ∧ Nat.Perfect n ∧ ∃ (P : OddPerfectParams n),
      (∀ q ∈ P.m.primeFactors, ∃ d_q w_q : ℕ, 0 < d_q ∧
        q ^ (2 * P.m.factorization q + 1) - 1 = d_q * w_q ^ 2 ∧ d_q ≤ D) ∧
      (P.m.primeFactors.filter (fun q ↦ ¬ (ℓ₁ * ℓ₂ ∣ n.factorization q + 1))).card ≤ k₀}.Finite :=
  ⟨(finite_odd_perfect_of_bounded_exp_mul_two_primes (E := max H 4) (k₀ := k₀)
      hℓ₁ hℓ₁_odd hℓ₂ hℓ₂_odd hne).subset fun _ ⟨hodd, hperf, P, hH, hk₀⟩ ↦ ⟨hodd, hperf, P,
        fun q hq ↦ let ⟨_, _, hd_q, heq, hh⟩ := hH q hq
          (non_euler_exp_le_of_classNumber_or_dq (H := H) (D := 0) P hq hd_q heq).1 hh, hk₀⟩,
   (finite_odd_perfect_of_bounded_exp_mul_two_primes (E := max (69 * D ^ 3) 4) (k₀ := k₀)
      hℓ₁ hℓ₁_odd hℓ₂ hℓ₂_odd hne).subset fun _ ⟨hodd, hperf, P, hD, hk₀⟩ ↦ ⟨hodd, hperf, P,
        fun q hq ↦ let ⟨_, _, hd_q, heq, hd⟩ := hD q hq
          (non_euler_exp_le_of_classNumber_or_dq (H := 0) (D := D) P hq hd_q heq).2 hd, hk₀⟩⟩

/-! ### Block 5 — Anti-Spoof Certification & `{3, 7}` Bipartite Acyclicity Sharpness -/

/-- **Descartes Anti-Spoof & `{3, 7}` Bipartite Sharpness Filter**:
certifies `descartesSpoof` (`v₃(D) = 2 < 3 = #{7, 13, 19}`, `¬ Nat.Perfect D`) and the prime
pair `(29, 13)` (`29 % 3 = 2, 29 % 7 = 1, 13 ∣ σ 1 (29 ^ 2) = 871` and `13 % 3 = 1, 13 % 7 = 6`)
demonstrating the exact necessity of acyclicity. -/
theorem descartesSpoof_and_bipartite_sharpness_filter :
    let D := (spoofValue descartesSpoof).natAbs
    D.factorization 3 = 2 ∧ D.factorization 3 < ({7, 13, 19} : Finset ℕ).card ∧
    (∀ q ∈ ({7, 13, 19} : Finset ℕ), q ∈ D.primeFactors ∧ q % 3 = 1 ∧ 3 ∣ D.factorization q + 1) ∧
    ¬ Nat.Perfect D ∧ Nat.Prime 3 ∧ 3 % 4 = 3 ∧ Nat.Prime 7 ∧ 7 % 4 = 3 ∧
    Nat.Prime 29 ∧ 29 % 3 = 2 ∧ 29 % 7 = 1 ∧ 13 ∣ σ 1 (29 ^ 2) ∧
    Nat.Prime 13 ∧ 13 % 3 = 1 ∧ 13 % 7 = 6 := by
  dsimp only
  have hD := descartesSpoof_uniform_bounded_exp_filter
  have h29 : Nat.Prime 29 := by norm_num
  have hσ29 : σ 1 (29 ^ 2) = 871 := by
    rw [sigma_one_prime_pow h29]; norm_num [Finset.sum_range_succ]
  refine ⟨hD.2.2.2.2.2.2.1, by rw [hD.2.2.2.2.2.2.1, show ({7, 13, 19} : Finset ℕ).card = 3 by decide]; decide,
    hD.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2, Nat.prime_three, by decide, by norm_num, by decide,
    h29, by decide, by decide, by rw [hσ29]; norm_num, by norm_num, by decide, by decide⟩

end Strategy.Proofs
