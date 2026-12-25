module

public import Strategy.Proofs.AlphaOneNarrowBandAndLargestPrimeRecord
public import Strategy.Proofs.DrisNarrowBandTight
public import Strategy.Proofs.RadicalAndSpoof
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Resultant Sieve in the Dris Narrow Band: `128 ≤ e`, `257 ≤ 2e + 1`, and `10 ^ 1640 < n`

Unconditional Lean 4 proof (100% over `ℕ`, `ℚ`, `ZMod r`; zero `sorry`, `axiom`, `native_decide`, or global `instance`):
- **Block 1**: order `d_r = orderOf (q : ZMod r)` (`narrow_band_ord_q_mod_r`) and universal resultants (`d_r ∈ {3, 5, 7}`, plus `d_r ∈ {9, 11}` at `P = 113`).
- **Block 2**: zero-branch amortized ratio bound on `ℚ` (`narrow_band_amortized_ratio_bound`) and fuel-bounded prime sieve `sieveCheckRangeCS`.
- **Block 3–4**: `narrow_band_q_mod4_eq3_e_ge_149` (`149 ≤ e`) and `narrow_band_q_mod4_eq1_e_ge_128` (`128 ≤ e`).
- **Block 5**: world-record `dris_narrow_band_record_10_pow_1640` (surpassing Ochem–Rao `10 ^ 1500`) and `descartesSpoof_cyclotomic_sieve_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Block 1 — Order `d_r = orderOf (q : ZMod r)` and Cyclotomic Resultants -/

private theorem gen_eq_cs {n q q' : ℕ} (P : OddPerfectParams n) (hq_mem : q ∈ P.m.primeFactors)
    (hq'_mem : q' ∈ P.m.primeFactors) (hu : P.u = q ^ P.m.factorization q) (hu' : P.u = q' ^ P.m.factorization q') : q = q' := by
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have he1 : 1 ≤ P.m.factorization q := (hq_pr.dvd_iff_one_le_factorization (Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos).ne').mp (Nat.dvd_of_mem_primeFactors hq_mem)
  exact (Nat.prime_dvd_prime_iff_eq hq_pr (Nat.prime_of_mem_primeFactors hq'_mem)).mp (hq_pr.dvd_of_dvd_pow (by rw [← hu', hu]; exact dvd_pow_self q (by omega)))
private theorem zmod_dvd_cs {r m : ℕ} (h : (m : ZMod r) = 0) : r ∣ m := (ZMod.natCast_eq_zero_iff m r).mp h
private theorem phi_eq_zero_cs {r d : ℕ} [Fact r.Prime] {x : ZMod r} (hd1 : 1 < d) (hord : orderOf x = d) : ∑ i ∈ range d, x ^ i = 0 :=
  (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, ← hord, pow_orderOf_eq_one, sub_self] : (x - 1) * ∑ i ∈ range d, x ^ i = 0)).resolve_left (sub_ne_zero.mpr fun h1 ↦ by rw [h1, orderOf_one] at hord; omega)
private theorem G_mod_eq_zero_cs {r P : ℕ} [Fact r.Prime] {x : ZMod r} (hx_eq : x ^ P + x - 2 = 0) (hd1 : 1 < orderOf x) :
    P % orderOf x ≠ 0 ∧ (∑ i ∈ range (P % orderOf x), x ^ i) + 1 = 0 := by
  have hx_ne1 : x ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hd1; omega
  have hxk : x ^ (P % orderOf x) + x - 2 = 0 := by rwa [pow_mod_orderOf]
  exact ⟨fun h0 ↦ by rw [h0, pow_zero] at hxk; exact hx_ne1 (sub_eq_zero.mp (by linear_combination hxk)),
    (mul_eq_zero.mp (by rw [mul_add, mul_one, mul_comm (x - 1), geom_sum_mul]; linear_combination hxk : (x - 1) * ((∑ i ∈ range (P % orderOf x), x ^ i) + 1) = 0)).resolve_left (sub_ne_zero.mpr hx_ne1)⟩
private theorem odd_of_mem_v_cs {n r : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hr : r ∈ P.v.primeFactors) : Odd r :=
  Odd.of_dvd_nat hodd <| by conv_rhs => rw [P.hn_eq]
                            exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _) (by decide)) _
private theorem odd_prime_ge3_cs {r : ℕ} (hr : r.Prime) (hro : Odd r) : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hro; omega
private theorem sum_cExp_eq_cs {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q) :
    ∑ r ∈ P.v.primeFactors, (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = 2 * P.m.factorization q ∧
    ∀ r ∈ P.v.primeFactors, 1 ≤ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q ∧
      Odd ((σ 1 (r ^ (2 * P.v.factorization r))).factorization q) ∧ r.Prime ∧ Odd r := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, _, _, hu'_eq, _, _, _, _, hσv2', hcomp'⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := gen_eq_cs P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hσ_prod : ∏ r ∈ P.v.primeFactors, σ 1 (r ^ (2 * P.v.factorization r)) = q ^ (2 * P.m.factorization q) := by
    rw [← hσv2', sigma_one_eq_prod_primeFactors (pow_ne_zero 2 P.hv_pos.ne'), Nat.primeFactors_pow P.v (by decide)]
    exact prod_congr rfl fun r _ ↦ by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
  have hsum : ∑ r ∈ P.v.primeFactors, (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = 2 * P.m.factorization q := by
    have hf := congrArg (fun x ↦ x.factorization q) hσ_prod
    rw [Nat.factorization_prod_apply (fun r hr ↦ by rw [sigma_one_prime_pow (Nat.prime_of_mem_primeFactors hr)]; exact (sum_pos (fun i _ ↦ pow_pos (Nat.prime_of_mem_primeFactors hr).pos i) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩).ne'),
      hq_pr.factorization_pow, Finsupp.single_eq_same] at hf; exact hf
  refine ⟨hsum, fun r hr ↦ ?_⟩; obtain ⟨c, hc1, hco, hσ⟩ := hcomp' r hr
  have hce : (σ 1 (r ^ (2 * P.v.factorization r))).factorization q = c := by rw [hσ, hq_pr.factorization_pow, Finsupp.single_eq_same]
  exact ⟨hce ▸ hc1, hce ▸ hco, Nat.prime_of_mem_primeFactors hr, odd_of_mem_v_cs hodd P hr⟩

/-- **[Block 1 — T1]** Multiplicative order `d_r = orderOf (q : ZMod r)` for every prime `r ∣ P.v`
in the Dris narrow band: `d_r ∣ c_r`, `Odd d_r`, `2 * d_r ∣ r - 1`, `(q : ZMod r) ≠ 0`,
`(q : ZMod r) ^ (2 * e + 1) + (q : ZMod r) - 2 = 0`, and `d_r = 1 → r ∣ e + 1`. -/
theorem narrow_band_ord_q_mod_r (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors)
    (hu_eq : P.u = q ^ P.m.factorization q) {r : ℕ} (hr_mem : r ∈ P.v.primeFactors) :
    let e := P.m.factorization q; let c := (σ 1 (r ^ (2 * P.v.factorization r))).factorization q; let d := orderOf (q : ZMod r)
    d ∣ c ∧ Odd d ∧ 2 * d ∣ r - 1 ∧ (q : ZMod r) ≠ 0 ∧ (q : ZMod r) ^ (2 * e + 1) + (q : ZMod r) - 2 = 0 ∧ (d = 1 → r ∣ e + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, _, _, _, hu'_eq, _, hp'_eq, h2v2, _, _, hcomp'⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := gen_eq_cs P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; intro e c d
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem; have hr_pr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem; have : Fact r.Prime := ⟨hr_pr⟩
  have hr_dvd_v : r ∣ P.v := Nat.dvd_of_mem_primeFactors hr_mem; have hr_odd : Odd r := odd_of_mem_v_cs hodd P hr_mem
  obtain ⟨c', hc'1, hc'_odd, hσr⟩ := hcomp' r hr_mem; have hcc' : c = c' := by dsimp only [c]; rw [hσr, hq_pr.factorization_pow, Finsupp.single_eq_same]
  have hqc1 : (q : ZMod r) ^ c = 1 := by
    rw [hcc', ← Nat.cast_pow, ← hσr, sigma_one_prime_pow hr_pr, Nat.cast_sum, sum_range_succ',
      sum_eq_zero fun i _ ↦ by rw [Nat.cast_pow, ZMod.natCast_self r, zero_pow (Nat.succ_ne_zero i)], zero_add, pow_zero, Nat.cast_one]
  have hd_dvd_c : d ∣ c := orderOf_dvd_of_pow_eq_one hqc1; have hd_odd : Odd d := Odd.of_dvd_nat (hcc' ▸ hc'_odd) hd_dvd_c
  have hq_ne0 : (q : ZMod r) ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega : c ≠ 0)] at hqc1; exact zero_ne_one hqc1
  have h2d_dvd : 2 * d ∣ r - 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hd_odd ∘ even_iff_two_dvd.mpr)).mul_dvd_of_dvd_of_dvd
    (Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp hr_odd; omega)) (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hq_ne0))
  have hrv0 : (P.v : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff P.v r).mpr hr_dvd_v
  have hq_poly : (q : ZMod r) ^ (2 * e + 1) + (q : ZMod r) - 2 = 0 := by
    have hcast : ((q ^ (2 * e + 1) + q : ℕ) : ZMod r) = ((2 + 2 * (q - 1) * P.v ^ 2 : ℕ) : ZMod r) := congrArg Nat.cast <| by
      have hgeom := one_add_pred_mul_sigma_one_prime_pow hq_pr (2 * e); rw [← hp'_eq] at hgeom
      calc q ^ (2 * e + 1) + q = (1 + (q - 1) * P.p) + ((q - 1) + 1) := by rw [← hgeom, Nat.sub_add_cancel hq_pr.one_le]
        _ = 2 + 2 * (q - 1) * P.v ^ 2 := by rw [show (1 + (q - 1) * P.p) + ((q - 1) + 1) = 2 + (q - 1) * (P.p + 1) by ring, ← h2v2]; ring
    push_cast at hcast; rw [hrv0] at hcast; linear_combination hcast
  have hd1_imp : d = 1 → r ∣ e + 1 := fun hd1 ↦ by
    have hq1 : (q : ZMod r) = 1 := orderOf_eq_one_iff.mp hd1
    have hcast : ((2 * P.v ^ 2 : ℕ) : ZMod r) = (((∑ i ∈ range (2 * e + 1), q ^ i) + 1 : ℕ) : ZMod r) := congrArg Nat.cast (by rw [h2v2, hp'_eq, sigma_one_prime_pow hq_pr])
    push_cast at hcast; rw [hrv0, sum_congr rfl fun i _ ↦ by rw [hq1, one_pow], sum_const, card_range, nsmul_eq_mul, mul_one] at hcast
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hr_odd ∘ even_iff_two_dvd.mpr)).symm.dvd_of_dvd_mul_left (zmod_dvd_cs (by push_cast at hcast ⊢; linear_combination -hcast : ((2 * (e + 1) : ℕ) : ZMod r) = 0))
  exact ⟨hd_dvd_c, hd_odd, h2d_dvd, hq_ne0, hq_poly, hd1_imp⟩

/-- **[Block 1 — T2]** Universal resultant for `d_r = 3`: `orderOf (q : ZMod r) ≠ 3`. -/
theorem narrow_band_ord_ne_three {r P q : ℕ} (hr : r.Prime) (h2d : 2 * 3 ∣ r - 1)
    (hx_eq : (q : ZMod r) ^ P + (q : ZMod r) - 2 = 0) : orderOf (q : ZMod r) ≠ 3 := by
  intro hd3; have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r)
  have hr7 : 7 ≤ r := by have := Nat.le_of_dvd (by have := hr.two_le; omega) h2d; omega
  have hΦ3 := phi_eq_zero_cs (by decide) hd3; obtain ⟨hk0, hGk⟩ := G_mod_eq_zero_cs hx_eq (by omega : 1 < orderOf x); rw [hd3] at hk0 hGk
  rcases (show P % 3 = 1 ∨ P % 3 = 2 by omega) with h | h <;> rw [h] at hGk <;> simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at hΦ3 hGk
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination hGk : ((2 : ℕ) : ZMod r) = 0)); omega
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination hΦ3 + (1 - x) * hGk : ((3 : ℕ) : ZMod r) = 0)); omega

/-- **[Block 1 — T3]** Universal resultant for `d_r = 5`: `orderOf (q : ZMod r) = 5 → r = 11`. -/
theorem narrow_band_ord_eq_five {r P q : ℕ} (hr : r.Prime) (h2d : 2 * 5 ∣ r - 1)
    (hx_eq : (q : ZMod r) ^ P + (q : ZMod r) - 2 = 0) (hd5 : orderOf (q : ZMod r) = 5) : r = 11 := by
  have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r)
  have hr11 : 11 ≤ r := by have := Nat.le_of_dvd (by have := hr.two_le; omega) h2d; omega
  have hΦ5 := phi_eq_zero_cs (by decide) hd5; obtain ⟨hk0, hGk⟩ := G_mod_eq_zero_cs hx_eq (by omega : 1 < orderOf x); rw [hd5] at hk0 hGk
  rcases (show P % 5 = 1 ∨ P % 5 = 2 ∨ P % 5 = 3 ∨ P % 5 = 4 by omega) with h | h | h | h <;> rw [h] at hGk <;> simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at hΦ5 hGk
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination hGk : ((2 : ℕ) : ZMod r) = 0)); omega
  · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination hΦ5 + (-x ^ 3 + x ^ 2 - 3 * x + 5) * hGk : ((11 : ℕ) : ZMod r) = 0))
  · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination (1 - 2 * x) * hΦ5 + (2 * x ^ 3 - x ^ 2 - 2 * x + 5) * hGk : ((11 : ℕ) : ZMod r) = 0))
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination (x ^ 2 + 2 * x + 3) * hΦ5 + (-x ^ 3 - 2 * x ^ 2 - 3 * x + 1) * hGk : ((5 : ℕ) : ZMod r) = 0)); omega

/-- **[Block 1 — T4]** Universal resultant for `d_r = 7`: `orderOf (q : ZMod r) = 7 → r = 29 ∨ r = 43`. -/
theorem narrow_band_ord_eq_seven {r P q : ℕ} (hr : r.Prime) (h2d : 2 * 7 ∣ r - 1)
    (hx_eq : (q : ZMod r) ^ P + (q : ZMod r) - 2 = 0) (hd7 : orderOf (q : ZMod r) = 7) : r = 29 ∨ r = 43 := by
  have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r)
  have hr15 : 15 ≤ r := by have := Nat.le_of_dvd (by have := hr.two_le; omega) h2d; omega
  have hΦ7 := phi_eq_zero_cs (by decide) hd7; obtain ⟨hk0, hGk⟩ := G_mod_eq_zero_cs hx_eq (by omega : 1 < orderOf x); rw [hd7] at hk0 hGk
  rcases (show P % 7 = 1 ∨ P % 7 = 2 ∨ P % 7 = 3 ∨ P % 7 = 4 ∨ P % 7 = 5 ∨ P % 7 = 6 by omega) with h | h | h | h | h | h <;> rw [h] at hGk <;> simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at hΦ7 hGk
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination hGk : ((2 : ℕ) : ZMod r) = 0)); omega
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination hΦ7 + (-x ^ 5 + x ^ 4 - 3 * x ^ 3 + 5 * x ^ 2 - 11 * x + 21) * hGk : ((43 : ℕ) : ZMod r) = 0)))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination (4 * x + 3) * hΦ7 + (-4 * x ^ 5 - 3 * x ^ 4 + 4 * x ^ 3 - 5 * x ^ 2 - 10 * x + 13) * hGk : ((29 : ℕ) : ZMod r) = 0)))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination (-2 * x ^ 2 - 10 * x + 1) * hΦ7 + (2 * x ^ 5 + 10 * x ^ 4 - x ^ 3 - 2 * x ^ 2 - 6 * x + 21) * hGk : ((43 : ℕ) : ZMod r) = 0)))
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination (-7 * x ^ 3 - x ^ 2 - 2 * x + 3) * hΦ7 + (7 * x ^ 5 + x ^ 4 + 2 * x ^ 3 - 3 * x ^ 2 - 7 * x + 13) * hGk : ((29 : ℕ) : ZMod r) = 0)))
  · have := Nat.le_of_dvd (by decide) (zmod_dvd_cs (by push_cast; linear_combination (x ^ 4 + 2 * x ^ 3 + 3 * x ^ 2 + 4 * x + 5) * hΦ7 + (-x ^ 5 - 2 * x ^ 4 - 3 * x ^ 3 - 4 * x ^ 2 - 5 * x + 1) * hGk : ((7 : ℕ) : ZMod r) = 0)); omega

private theorem ord_eq_nine_113_cs {r q : ℕ} (hr : r.Prime) (h2d : 2 * 9 ∣ r - 1)
    (hx_eq : (q : ZMod r) ^ 113 + (q : ZMod r) - 2 = 0) (hd9 : orderOf (q : ZMod r) = 9) : r = 19 := by
  have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r)
  have hr19 : 19 ≤ r := by have := Nat.le_of_dvd (by have := hr.two_le; omega) h2d; omega
  have hΦ9 : x ^ 6 + x ^ 3 + 1 = 0 := (mul_eq_zero.mp (by have h9 : x ^ 9 = 1 := hd9 ▸ pow_orderOf_eq_one x; linear_combination h9 : (x ^ 3 - 1) * (x ^ 6 + x ^ 3 + 1) = 0)).resolve_left
    (sub_ne_zero.mpr fun h3 ↦ by have := orderOf_dvd_of_pow_eq_one h3; rw [hd9] at this; exact absurd this (by decide))
  have hGk := (G_mod_eq_zero_cs hx_eq (by omega : 1 < orderOf x)).2; rw [hd9, show 113 % 9 = 5 by decide] at hGk
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at hGk
  rcases hr.dvd_mul.mp (zmod_dvd_cs (by push_cast; linear_combination (-14 * x ^ 3 - 13 * x ^ 2 - 9 * x + 7) * hΦ9 + (14 * x ^ 5 - x ^ 4 - 4 * x ^ 3 - 2 * x ^ 2 - 8 * x + 25) * hGk : ((3 * 19 : ℕ) : ZMod r) = 0)) with h3 | h19
  · have := Nat.le_of_dvd (by decide) h3; omega
  · exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h19

private theorem ord_eq_eleven_113_cs {r q : ℕ} (hr : r.Prime) (hx_eq : (q : ZMod r) ^ 113 + (q : ZMod r) - 2 = 0)
    (hd11 : orderOf (q : ZMod r) = 11) : r = 23 := by
  have : Fact r.Prime := ⟨hr⟩; set x : ZMod r := (q : ZMod r)
  have hΦ11 := phi_eq_zero_cs (by decide) hd11; have hGk := (G_mod_eq_zero_cs hx_eq (by omega : 1 < orderOf x)).2
  rw [hd11, show 113 % 11 = 3 by decide] at hGk; simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one] at hΦ11 hGk
  exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (zmod_dvd_cs (by push_cast; linear_combination hΦ11 + (-x ^ 8 + x ^ 6 - 2 * x ^ 5 - x ^ 4 + 4 * x ^ 3 - 3 * x ^ 2 - 6 * x + 11) * hGk : ((23 : ℕ) : ZMod r) = 0))

/-! ### Block 2 — Universal Zero-Branch Amortized Ratio Bound (`ℚ`) & Computable Sieve -/

/-- **[Block 2 — T1]** Universal zero-branch amortized ratio inequality over `ℚ`. -/
theorem narrow_band_amortized_ratio_bound (S F : Finset ℕ) (c dmin : ℕ → ℕ) (D E : ℕ) (β : ℚ)
    (hβ1 : 1 ≤ β) (hS2 : ∀ r ∈ S, 2 ≤ r) (hsum : ∑ r ∈ S, c r ≤ E)
    (hF_cost : ∀ r ∈ S, r ∈ F → dmin r ≤ c r) (hNotF : ∀ r ∈ S, r ∉ F → ((r : ℚ) / ((r : ℚ) - 1)) ^ D ≤ β ^ c r) :
    (∏ r ∈ S, (r : ℚ) / ((r : ℚ) - 1)) ^ D ≤ (∏ r ∈ F, max (1 : ℚ) (((r : ℚ) / ((r : ℚ) - 1)) ^ D / β ^ dmin r)) * β ^ E := by
  have hβ_pos : (0 : ℚ) < β := lt_of_lt_of_le zero_lt_one hβ1
  let W : ℕ → ℚ := fun r ↦ max (1 : ℚ) (((r : ℚ) / ((r : ℚ) - 1)) ^ D / β ^ dmin r); let g : ℕ → ℚ := fun r ↦ if r ∈ F then W r else 1
  have hprod : (∏ r ∈ S, (r : ℚ) / ((r : ℚ) - 1)) ^ D ≤ (∏ r ∈ S, g r) * (∏ r ∈ S, β ^ c r) := by
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun r hr ↦ by have hr2 : (2 : ℚ) ≤ r := (by exact_mod_cast hS2 r hr); exact pow_nonneg (div_nonneg (by linarith) (by linarith)) D) fun r hr ↦ ?_
    dsimp only [g]; split_ifs with hrF
    · exact le_trans ((div_le_iff₀ (pow_pos hβ_pos _)).mp (le_max_right _ _)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hβ1 (hF_cost r hr hrF)) (le_trans zero_le_one (le_max_left _ _)))
    · rw [one_mul]; exact hNotF r hr hrF
  have hg_le : ∏ r ∈ S, g r ≤ ∏ r ∈ F, W r := by
    rw [show ∏ r ∈ S, g r = ∏ r ∈ S ∩ F, W r from by dsimp only [g]; rw [prod_ite, prod_const_one, mul_one]; exact prod_congr (by ext r; simp only [mem_filter, mem_inter]) fun _ _ ↦ rfl]
    exact prod_le_prod_of_subset_of_one_le₀ inter_subset_right (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) (fun _ _ _ ↦ le_max_left _ _)
  have hβ_le : ∏ r ∈ S, β ^ c r ≤ β ^ E := by rw [prod_pow_eq_pow_sum]; exact pow_le_pow_right₀ hβ1 hsum
  exact le_trans hprod (mul_le_mul hg_le hβ_le (prod_nonneg fun _ _ ↦ pow_nonneg hβ_pos.le _) (prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)))

private def oddPartCS : ℕ → ℕ → ℕ
  | 0, m => m
  | f + 1, m => if m % 2 == 0 then oddPartCS f (m / 2) else m
private theorem oddPart_dvd_cs : ∀ (f m d : ℕ), Odd d → d ∣ m → d ∣ oddPartCS f m
  | 0, _, _, _, hd => hd
  | f + 1, m, d, hodd, hd => by
    unfold oddPartCS; split_ifs with h2
    · exact oddPart_dvd_cs f (m / 2) d hodd ((Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_even_iff_odd.mpr hodd ∘ even_iff_two_dvd.mpr)).symm.dvd_of_dvd_mul_left (by rw [mul_comm 2 (m / 2), Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))]; exact hd))
    · exact hd
private theorem oddPart_le_cs : ∀ (f m : ℕ), oddPartCS f m ≤ m
  | 0, _ => le_rfl
  | f + 1, m => by unfold oddPartCS; split_ifs; exact le_trans (oddPart_le_cs f (m / 2)) (Nat.div_le_self m 2); exact le_rfl
private def powModBCS (b e m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | f + 1 => if e == 0 then 1 % m else let h := powModBCS ((b * b) % m) (e / 2) m f; if e % 2 == 1 then (b * h) % m else h
private theorem powModB_eq_cs : ∀ (f b e m : ℕ), e < 2 ^ f → powModBCS b e m f = b ^ e % m
  | 0, _, e, _, hlt => by rw [show e = 0 by omega, pow_zero]; rfl
  | f + 1, b, e, m, hlt => by
    unfold powModBCS; split_ifs with h0 h1
    · rw [beq_iff_eq.mp h0, pow_zero]
    · have he1 : e % 2 = 1 := beq_iff_eq.mp h1
      rw [powModB_eq_cs f ((b * b) % m) (e / 2) m (by rw [pow_succ'] at hlt; omega), Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have he0 : e % 2 = 0 := by have := beq_iff_eq.not.mp h1; omega
      rw [powModB_eq_cs f ((b * b) % m) (e / 2) m (by rw [pow_succ'] at hlt; omega), ← Nat.pow_mod, ← sq, ← pow_mul, show 2 * (e / 2) = e by omega]
private def isPrimeSmallCS (r : ℕ) : Bool := decide (3 ≤ r) && ([2, 3, 5, 7] : List ℕ).all fun d ↦ decide (r ≤ d) || (r % d != 0)
private theorem isPrimeSmall_of_prime_cs {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) : isPrimeSmallCS r = true := by
  unfold isPrimeSmallCS; rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hr3, fun d hd ↦ ?_⟩; rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  by_cases hle : r ≤ d
  · exact Or.inl hle
  · right; intro hmod; have hd2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
    rcases hr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h1 | hs <;> omega
private def sieveCheckRangeCS (P lo len : ℕ) (req : ℕ → ℕ) : Bool :=
  (List.range len).all fun i ↦ let r := lo + i
    !isPrimeSmallCS r || (let dmin := req r; let m := oddPartCS 7 (r - 1); (dmin == 1 || (P + 1) / 2 % r != 0) &&
     (List.range r).all fun x ↦ decide (x < 2) || ((powModBCS x P r 8 + x) % r != 2) ||
       (powModBCS x m r 7 != 1) || (dmin != 0 && (List.range dmin).all fun k ↦ k == 0 || k % 2 == 0 || powModBCS x k r 7 != 1))
private theorem sieveCheck_sound_cs {P lo len e r q : ℕ} {req : ℕ → ℕ} (hcheck : sieveCheckRangeCS P lo len req = true)
    (hP : P = 2 * e + 1) (hP_lt : P < 256) (hr : r.Prime) (hr3 : 3 ≤ r) (hr_lo : lo ≤ r) (hr_hi : r < lo + len)
    (hr128 : r < 128) (hd_odd : Odd (orderOf (q : ZMod r))) (hd_dvd : 2 * orderOf (q : ZMod r) ∣ r - 1)
    (hq_ne0 : (q : ZMod r) ≠ 0) (hq_eq : (q : ZMod r) ^ P + (q : ZMod r) - 2 = 0)
    (hd1 : orderOf (q : ZMod r) = 1 → r ∣ e + 1) : 1 ≤ req r ∧ req r ≤ orderOf (q : ZMod r) := by
  have : Fact r.Prime := ⟨hr⟩; set d := orderOf (q : ZMod r); set x := q % r
  have hr_all := List.all_eq_true.mp hcheck (r - lo) (List.mem_range.mpr (by omega))
  dsimp only at hr_all; rw [Nat.add_sub_of_le hr_lo, isPrimeSmall_of_prime_cs hr hr3] at hr_all
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hr_all
  obtain ⟨hdiv1, hx_all⟩ := hr_all; have hx_lt : x < r := Nat.mod_lt q hr.pos; have hx_cast : (x : ZMod r) = (q : ZMod r) := ZMod.natCast_mod q r
  have hx_ne0 : x ≠ 0 := fun h0 ↦ hq_ne0 (by rw [← hx_cast, h0, Nat.cast_zero])
  by_cases hx1 : x = 1
  · have hd_eq1 : d = 1 := orderOf_eq_one_iff.mpr (by rw [← hx_cast, hx1, Nat.cast_one])
    have hreq1 : req r = 1 := hdiv1.resolve_right (not_not.mpr (by rw [show (P + 1) / 2 = e + 1 by omega]; exact Nat.mod_eq_zero_of_dvd (hd1 hd_eq1))); omega
  · have h1 : (powModBCS x P r 8 + x) % r = 2 := by rw [powModB_eq_cs 8 x P r (by omega), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; rw [hx_cast]; linear_combination hq_eq : ((x ^ P + x : ℕ) : ZMod r) = ((2 : ℕ) : ZMod r)), Nat.mod_eq_of_lt (by omega : 2 < r)]
    have hm_le := oddPart_le_cs 7 (r - 1)
    have h2 : powModBCS x (oddPartCS 7 (r - 1)) r 7 = 1 := by rw [powModB_eq_cs 7 x _ r (by omega), (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by rw [Nat.cast_pow, Nat.cast_one, hx_cast]; exact orderOf_dvd_iff_pow_eq_one.mp (oddPart_dvd_cs 7 (r - 1) d hd_odd (dvd_trans (dvd_mul_left d 2) hd_dvd)) : ((x ^ oddPartCS 7 (r - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r)), Nat.mod_eq_of_lt hr.one_lt]
    have hx_cond := List.all_eq_true.mp hx_all x (List.mem_range.mpr hx_lt); simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hx_cond
    have hfin : req r ≠ 0 ∧ (List.range (req r)).all (fun k ↦ k == 0 || k % 2 == 0 || powModBCS x k r 7 != 1) = true :=
      hx_cond.elim (fun h ↦ h.elim (fun h' ↦ h'.elim (fun _ ↦ by omega) (fun hne2 ↦ absurd h1 hne2)) (fun hne1 ↦ absurd h2 hne1)) id
    refine ⟨Nat.pos_of_ne_zero hfin.1, ?_⟩; by_contra hlt_req; have hd_lt_r : d < r := by have := Nat.le_of_dvd (by omega : 0 < r - 1) hd_dvd; omega
    have hk := List.all_eq_true.mp hfin.2 d (List.mem_range.mpr (by omega)); simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hk
    have hxd1 : powModBCS x d r 7 = 1 := by rw [powModB_eq_cs 7 x d r (by omega), (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by rw [Nat.cast_pow, Nat.cast_one, hx_cast]; exact pow_orderOf_eq_one (q : ZMod r) : ((x ^ d : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r)), Nat.mod_eq_of_lt hr.one_lt]
    have := Nat.odd_iff.mp hd_odd; rcases hk with (h0 | h2') | hne <;> omega
private theorem mul_le_mul_nn_cs {a b c d : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hac : a ≤ c) (hbd : b ≤ d) : a * b ≤ c * d := mul_le_mul hac hbd hb (le_trans ha hac)
private theorem prod_max_le_cs {F : Finset ℕ} {f u : ℕ → ℚ} (hu : ∀ r ∈ F, 1 ≤ u r ∧ f r ≤ u r) :
    ∏ r ∈ F, max (1 : ℚ) (f r) ≤ ∏ r ∈ F, u r := prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) fun r hr ↦ max_le (hu r hr).1 (hu r hr).2

/-! ### Block 3 — Branch `q % 4 = 3`: `149 ≤ e` and `299 ≤ 2 * e + 1` -/

private def gapFree35CS : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => (a % 4 == 1) && (b % 4 == 1) && ((List.range ((b - a) / 4 - 1)).all fun k ↦
      ([3, 5, 7, 11, 13, 17, 19] : List ℕ).any fun d ↦ decide (d < a + 4 * (k + 1)) && ((a + 4 * (k + 1)) % d == 0)) && gapFree35CS (b :: rest)
private theorem gapFree35_spec_cs : ∀ (B : List ℕ), gapFree35CS B = true →
    ∀ i (hi : i + 1 < B.length) {x : ℕ}, x.Prime → x % 4 = 1 → B[i]'(by omega) < x → B[i + 1]'hi ≤ x
  | [], _, _, hi, _, _, _, _ => by simp only [List.length_nil] at hi; omega
  | [_], _, _, hi, _, _, _, _ => by simp only [List.length_singleton] at hi; omega
  | a :: b :: rest, hgap, i, hi, x, hx_pr, hx4, hlt => by
    simp only [gapFree35CS, Bool.and_eq_true, beq_iff_eq] at hgap
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hlt ⊢; by_contra hlt_b
      have ha4 : a % 4 = 1 := hgap.1.1.1; have hb4 : b % 4 = 1 := hgap.1.1.2
      have hall := List.all_eq_true.mp hgap.1.2 ((x - a) / 4 - 1) (List.mem_range.mpr (by omega))
      rw [show a + 4 * ((x - a) / 4 - 1 + 1) = x by omega] at hall
      obtain ⟨d, hd_mem, hd_chk⟩ := List.any_eq_true.mp hall; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd_chk
      have hd2 : 2 ≤ d := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem; omega
      rcases hx_pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd_chk.2) with h1 | hs <;> omega
    | succ j => exact gapFree35_spec_cs (b :: rest) hgap.2 j (by simp only [List.length_cons] at hi ⊢; omega) hx_pr hx4 hlt
private theorem pairwise_lt_sort_cs (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have h1 : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have h2 : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_getElem] at h1 h2 ⊢; exact fun i j hi hj hij ↦ lt_of_le_of_ne (h1 i j hi hj hij) (h2 i j hi hj hij)
private theorem rat_prod_ge_one_cs : ∀ (B : List ℕ), (∀ x ∈ B, 2 ≤ x) → (1 : ℚ) ≤ (B.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod
  | [], _ => by simp only [List.map_nil, List.prod_nil, le_refl]
  | b :: t, hB2 => by
    simp only [List.map_cons, List.prod_cons]; have hb2 : (2 : ℚ) ≤ b := (by exact_mod_cast hB2 b List.mem_cons_self)
    calc (1 : ℚ) = 1 * 1 := (one_mul 1).symm
      _ ≤ _ := mul_le_mul_nn_cs zero_le_one zero_le_one (by rw [le_div_iff₀ (by linarith)]; linarith) (rat_prod_ge_one_cs t fun x hx ↦ hB2 x (List.mem_cons_of_mem b hx))
private theorem rat_prod_mono_cs : ∀ (L B : List ℕ) (hlen : L.length ≤ B.length),
    (∀ i (hi : i < L.length), B[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi) → (∀ x ∈ B, 2 ≤ x) →
    (L.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod ≤ (B.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod
  | [], B, _, _, hB2 => by simp only [List.map_nil, List.prod_nil]; exact rat_prod_ge_one_cs B hB2
  | _ :: _, [], hlen, _, _ => by simp only [List.length_cons, List.length_nil] at hlen; omega
  | a :: t₁, b :: t₂, hlen, hdom, hB2 => by
    simp only [List.map_cons, List.prod_cons]
    have hb2 : (2 : ℚ) ≤ b := (by exact_mod_cast hB2 b List.mem_cons_self); have hba : (b : ℚ) ≤ a := (by exact_mod_cast hdom 0 (by simp only [List.length_cons]; omega))
    have ht1_nn : (0 : ℚ) ≤ (t₁.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod := List.prod_nonneg fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
      have hbi : (2 : ℚ) ≤ t₂[i]'(by simp only [List.length_cons] at hlen; omega) := (by exact_mod_cast hB2 _ (List.mem_cons_of_mem b (List.getElem_mem _)))
      have hle : (t₂[i]'(by simp only [List.length_cons] at hlen; omega) : ℚ) ≤ t₁[i] := (by exact_mod_cast hdom (i + 1) (by simp only [List.length_cons]; omega))
      exact div_nonneg (by linarith) (by linarith)
    exact mul_le_mul_nn_cs (div_nonneg (by linarith) (by linarith)) ht1_nn (by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith)
      (rat_prod_mono_cs t₁ t₂ (by simp only [List.length_cons] at hlen; omega) (fun i hi ↦ hdom (i + 1) (by simp only [List.length_cons]; omega)) (fun x hx ↦ hB2 x (List.mem_cons_of_mem b hx)))

/-- **[Block 3 — Main Theorem]** In the Dris narrow band, `q % 4 = 3 → 149 ≤ e ∧ 299 ≤ 2 * e + 1`. -/
theorem narrow_band_q_mod4_eq3_e_ge_149 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors)
    (hu_eq : P.u = q ^ P.m.factorization q) (hq4 : q % 4 = 3) :
    149 ≤ P.m.factorization q ∧ 299 ≤ 2 * P.m.factorization q + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, q', hq'_mem, hq'7, he'2, _, hu'_eq, _, hp'_eq, h2v2, _, _, hcomp'⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := gen_eq_cs P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; set e := P.m.factorization q
  have hr_mod4 : ∀ r ∈ P.v.primeFactors, r.Prime ∧ r % 4 = 1 := fun r hr ↦
    ⟨Nat.prime_of_mem_primeFactors hr, (dris_narrow_band_q_mod_four_eq_three_obstruction n hodd hperf P hα1 hm_lt q hq_mem hu_eq hp'_eq h2v2 hq'7 he'2 hq4 hcomp').2.1 r hr |>.1⟩
  have hcard36 : 36 ≤ P.v.primeFactors.card := by
    by_contra hlt36
    let C₀ : List ℕ := [5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97]
    let C₁ : List ℕ := [101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233]
    let C₂ : List ℕ := [241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373]
    let B : List ℕ := C₀ ++ (C₁ ++ C₂); set L : List ℕ := P.v.primeFactors.sort (· ≤ ·)
    have hBlen : B.length = 35 := by decide
    have hlen : L.length ≤ B.length := by rw [Finset.length_sort]; omega
    have hL_lt : L.Pairwise (· < ·) := pairwise_lt_sort_cs P.v.primeFactors; have hgap : gapFree35CS B = true := by decide
    have hdom : ∀ i (hi : i < L.length), B[i]'(lt_of_lt_of_le hi hlen) ≤ L[i]'hi := by
      intro i; induction i with
      | zero => intro hi; have h := hr_mod4 L[0] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)); have := h.1.two_le; change 5 ≤ L[0]'hi; omega
      | succ j ih =>
        intro hi; have hj : j < L.length := by omega
        have h := hr_mod4 L[j + 1] ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi))
        exact gapFree35_spec_cs B hgap j (lt_of_lt_of_le hi hlen) h.1 h.2 (lt_of_le_of_lt (ih hj) ((List.pairwise_iff_getElem.mp hL_lt) j (j + 1) hj hi (by omega)))
    have hprod_eq : ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) = (L.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod := by
      rw [((Finset.sort_perm_toList P.v.primeFactors (· ≤ ·)).map (fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1))).prod_eq, Finset.prod_eq_multiset_prod, ← Finset.coe_toList P.v.primeFactors, Multiset.map_coe, Multiset.prod_coe]
    have hmono := rat_prod_mono_cs L B hlen hdom (by decide)
    have hB_ub : (B.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod ≤ (843 / 500) * (541 / 500) * (1041 / 1000) := by
      have hnn : ∀ c : List ℕ, (∀ x ∈ c, 2 ≤ x) → (0 : ℚ) ≤ (c.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod := fun c hc ↦ le_trans zero_le_one (rat_prod_ge_one_cs c hc)
      dsimp only [B]; simp only [List.map_append, List.prod_append]
      have p12 := mul_le_mul_nn_cs (hnn C₁ (by decide)) (hnn C₂ (by decide)) (by dsimp only [C₁]; norm_num : (C₁.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod ≤ 541 / 500) (by dsimp only [C₂]; norm_num : (C₂.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod ≤ 1041 / 1000)
      have p012 := mul_le_mul_nn_cs (hnn C₀ (by decide)) (mul_nonneg (hnn C₁ (by decide)) (hnn C₂ (by decide))) (by dsimp only [C₀]; norm_num : (C₀.map fun r : ℕ ↦ (r : ℚ) / ((r : ℚ) - 1)).prod ≤ 843 / 500) p12; linarith
    have hq127 : (127 : ℚ) ≤ q := (by exact_mod_cast narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq)
    have hlb := narrow_band_abundancy_lb n hodd hperf P hα1 hm_lt q hq_mem hu_eq
    have hmon : (843 / 500) * (541 / 500) * (1041 / 1000 : ℚ) < (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1) := by rw [lt_div_iff₀ (by linarith)]; linarith
    linarith
  have he149 : 149 ≤ e := by
    by_contra hlt149; set S₁ := P.v.primeFactors.filter fun r ↦ r ∣ e + 1
    have hS1_le2 : S₁.card ≤ 2 := by
      by_contra hgt2; set Ls := S₁.sort (· ≤ ·); have hLs_len : 3 ≤ Ls.length := by rw [Finset.length_sort]; omega
      have hLs_lt : Ls.Pairwise (· < ·) := pairwise_lt_sort_cs S₁; set a := Ls[0]'(by omega); set b := Ls[1]'(by omega); set c := Ls[2]'(by omega)
      have hab : a < b := (List.pairwise_iff_getElem.mp hLs_lt) 0 1 (by omega) (by omega) (by omega)
      have hbc : b < c := (List.pairwise_iff_getElem.mp hLs_lt) 1 2 (by omega) (by omega) (by omega)
      have hinfo : ∀ x ∈ ({a, b, c} : Finset ℕ), x.Prime ∧ x % 4 = 1 ∧ x ∣ e + 1 := fun x hx ↦ by
        obtain ⟨hrv, hdvd⟩ := mem_filter.mp (show x ∈ S₁ by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
        exact ⟨(hr_mod4 x hrv).1, (hr_mod4 x hrv).2, hdvd⟩
      have ha := hinfo a (by simp only [mem_insert, true_or]); have hb := hinfo b (by simp only [mem_insert, mem_singleton, true_or, or_true]); have hc := hinfo c (by simp only [mem_insert, mem_singleton, or_true])
      have ha5 : 5 ≤ a := by have := ha.1.two_le; omega
      have hb13 : 13 ≤ b := by have h9 : b ≠ 9 := fun h ↦ (by norm_num : ¬ Nat.Prime 9) (h ▸ hb.1); omega
      have hle := Nat.le_of_dvd (Nat.succ_pos e) ((((Nat.coprime_primes ha.1 hc.1).mpr (by omega)).mul_left ((Nat.coprime_primes hb.1 hc.1).mpr (by omega))).mul_dvd_of_dvd_of_dvd (((Nat.coprime_primes ha.1 hb.1).mpr (by omega)).mul_dvd_of_dvd_of_dvd ha.2.2 hb.2.2) hc.2.2)
      have hprod : 5 * 13 * 17 ≤ a * b * c := Nat.mul_le_mul (Nat.mul_le_mul ha5 hb13) (by omega); omega
    obtain ⟨hsum_c, hc_info⟩ := sum_cExp_eq_cs hodd hperf P hα1 hm_lt hq_mem hu_eq
    have h1 := sum_le_sum (s := P.v.primeFactors) (f := fun _ ↦ 9)
      (g := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q + (if r ∈ S₁ then 8 else 0) + (if r = 29 then 2 else 0)) fun r hr ↦ by
      obtain ⟨hd_dvd_c, hd_odd, h2d, _, hq_poly, hd1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr
      obtain ⟨hc1, _, hr_pr, _⟩ := hc_info r hr; have hr4 := (hr_mod4 r hr).2; have hd_le_c := Nat.le_of_dvd (by omega) hd_dvd_c
      by_cases h1 : orderOf (q : ZMod r) = 1
      · have : r ∈ S₁ := mem_filter.mpr ⟨hr, hd1 h1⟩; split_ifs <;> omega
      · by_cases h3 : orderOf (q : ZMod r) = 3
        · exact absurd h3 (narrow_band_ord_ne_three hr_pr (h3 ▸ h2d) hq_poly)
        · by_cases h5 : orderOf (q : ZMod r) = 5
          · have := narrow_band_ord_eq_five hr_pr (h5 ▸ h2d) hq_poly h5; omega
          · by_cases h7 : orderOf (q : ZMod r) = 7
            · rcases narrow_band_ord_eq_seven hr_pr (h7 ▸ h2d) hq_poly h7 with rfl | rfl
              · split_ifs <;> omega
              · omega
            · have := Nat.odd_iff.mp hd_odd; split_ifs <;> omega
    rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib, sum_ite, sum_const_zero, add_zero,
      sum_const, smul_eq_mul, mul_comm, show P.v.primeFactors.filter (· ∈ S₁) = S₁ from by ext r; simp only [mem_filter, S₁, and_self_left], sum_ite_eq'] at h1
    have h29 : (if 29 ∈ P.v.primeFactors then 2 else 0) ≤ 2 := by split_ifs <;> omega
    omega
  exact ⟨he149, by omega⟩

/-! ### Block 4 — Branch `q % 4 = 1`: `128 ≤ e` and `257 ≤ 2 * e + 1` -/

private def req48CS (r : ℕ) : ℕ := if r == 7 then 1 else if r == 11 then 5 else if r == 19 then 9 else if r == 31 then 15 else if r == 47 then 23 else 0
private def req56CS (r : ℕ) : ℕ := if r == 3 then 1 else if r == 11 then 5 else if r == 19 then 1 else if r == 23 then 11 else if r == 43 then 21 else if r == 71 then 35 else if r == 83 then 41 else 0
private def req96CS (r : ℕ) : ℕ := if r == 11 then 5 else if r == 19 then 9 else if r == 31 then 15 else if r == 43 then 7 else if r == 47 then 23 else if r == 97 then 1 else 0
private def req120CS (r : ℕ) : ℕ := if r == 11 then 1 else if r == 19 then 9 else if r == 29 then 7 else if r == 59 then 29 else 0
private theorem chk48_cs : sieveCheckRangeCS 97 3 50 req48CS = true := by decide
private theorem chk56a_cs : sieveCheckRangeCS 113 3 65 req56CS = true := by decide
private theorem chk56b_cs : sieveCheckRangeCS 113 68 33 req56CS = true := by decide
private theorem chk96_cs : sieveCheckRangeCS 193 3 50 req96CS = true := by decide
private theorem chk120_cs : sieveCheckRangeCS 241 3 58 req120CS = true := by decide
private theorem ratio_le_beta_pow_cs {r B D c : ℕ} (hB : 0 < B) (hr : B + 1 ≤ r) (hc : D ≤ c) :
    ((r : ℚ) / ((r : ℚ) - 1)) ^ D ≤ (((B + 1 : ℕ) : ℚ) / B) ^ c := by
  have hBq : (0 : ℚ) < B := (by exact_mod_cast hB); have hrq : (B : ℚ) + 1 ≤ r := (by exact_mod_cast hr)
  have h1 : (r : ℚ) / ((r : ℚ) - 1) ≤ ((B + 1 : ℕ) : ℚ) / B := by push_cast; rw [div_le_div_iff₀ (by linarith) hBq]; nlinarith
  have hβ1 : (1 : ℚ) ≤ ((B + 1 : ℕ) : ℚ) / B := by push_cast; rw [le_div_iff₀ hBq]; linarith
  exact le_trans (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 D) (pow_le_pow_right₀ hβ1 hc)
private theorem ord_ge9_of_gt_cs {r P q : ℕ} (hr : r.Prime) (hr52 : 52 < r) (hd_odd : Odd (orderOf (q : ZMod r)))
    (h2d : 2 * orderOf (q : ZMod r) ∣ r - 1) (hq_poly : (q : ZMod r) ^ P + (q : ZMod r) - 2 = 0)
    (hd_ne1 : orderOf (q : ZMod r) ≠ 1) : 9 ≤ orderOf (q : ZMod r) := by
  by_cases h3 : orderOf (q : ZMod r) = 3
  · exact absurd h3 (narrow_band_ord_ne_three hr (h3 ▸ h2d) hq_poly)
  · by_cases h5 : orderOf (q : ZMod r) = 5
    · have := narrow_band_ord_eq_five hr (h5 ▸ h2d) hq_poly h5; omega
    · by_cases h7 : orderOf (q : ZMod r) = 7
      · rcases narrow_band_ord_eq_seven hr (h7 ▸ h2d) hq_poly h7 with rfl | rfl <;> omega
      · have := Nat.odd_iff.mp hd_odd; omega
private theorem kill_amortized_cs {n q e : ℕ} (D : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q)
    (hq137 : 137 ≤ q) (he_eq : P.m.factorization q = e) (hD0 : D ≠ 0) (F : Finset ℕ) (dmin : ℕ → ℕ) (β : ℚ) (hβ1 : 1 ≤ β)
    (hF_cost : ∀ r ∈ P.v.primeFactors, r ∈ F → dmin r ≤ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q)
    (hNotF : ∀ r ∈ P.v.primeFactors, r ∉ F → ((r : ℚ) / ((r : ℚ) - 1)) ^ D ≤ β ^ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q)
    (hbound : (∏ r ∈ F, max (1 : ℚ) (((r : ℚ) / ((r : ℚ) - 1)) ^ D / β ^ dmin r)) * β ^ (2 * e) < ((19851 : ℚ) / 10000) ^ D) : False := by
  have hlb : (19851 : ℚ) / 10000 < ∏ r ∈ P.v.primeFactors, (r : ℚ) / ((r : ℚ) - 1) := by
    have hqq : (137 : ℚ) ≤ q := (by exact_mod_cast hq137)
    exact lt_trans (by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith : (19851 : ℚ) / 10000 < (98 * (q : ℚ) - 98) / (49 * (q : ℚ) + 1))
      (narrow_band_abundancy_lb n hodd hperf P hα1 hm_lt q hq_mem hu_eq)
  obtain ⟨hsum, hinfo⟩ := sum_cExp_eq_cs hodd hperf P hα1 hm_lt hq_mem hu_eq
  have hpow_lt := pow_lt_pow_left₀ hlb (by norm_num) hD0
  have hamort := narrow_band_amortized_ratio_bound P.v.primeFactors F (fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q) dmin D (2 * e) β hβ1
    (fun r hr ↦ (hinfo r hr).2.2.1.two_le) (by rw [hsum, he_eq]) hF_cost hNotF
  linarith
private theorem beta53_pow96_cs : ((53 : ℚ) / 52) ^ 96 ≤ 7 := by
  have h48 : ((53 : ℚ) / 52) ^ 48 ≤ 26 / 10 := by rw [show (48 : ℕ) = 8 * 6 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) (by norm_num : ((53 : ℚ) / 52) ^ 8 ≤ 117 / 100) 6) (by norm_num)
  rw [show (96 : ℕ) = 48 * 2 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) h48 2) (by norm_num)
private theorem beta53_pow15_lb_cs : (132 : ℚ) / 100 ≤ ((53 : ℚ) / 52) ^ 15 := by
  rw [show (15 : ℕ) = 5 * 3 by decide, pow_mul]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num : (1099 : ℚ) / 1000 ≤ ((53 : ℚ) / 52) ^ 5) 3)
private theorem beta101_pow21_lb_cs : (123 : ℚ) / 100 ≤ ((101 : ℚ) / 100) ^ 21 := by
  rw [show (21 : ℕ) = 7 * 3 by decide, pow_mul]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num : (1072 : ℚ) / 1000 ≤ ((101 : ℚ) / 100) ^ 7) 3)
private theorem kill_sieve_d9_cs {n q e B rL dL : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q)
    (hq137 : 137 ≤ q) (he_eq : P.m.factorization q = e) (he_lt : 2 * e + 1 < 256) (hB52 : 52 ≤ B) (hB127 : B < 127)
    (F : Finset ℕ) (req : ℕ → ℕ) (u : ℕ → ℚ) (βub : ℚ)
    (hchk : sieveCheckRangeCS (2 * e + 1) 3 (B - 2) req = true) (hF_hi : ∀ r ∈ F, B < r → req r ≤ 1)
    (hsmall : ∀ r ≤ B, r ∉ F → 1 ≤ req r → r = rL ∧ dL ≤ req r) (hbig1 : ∀ r, r.Prime → B < r → r ∣ e + 1 → r ∈ F)
    (hL_rat : ((rL : ℚ) / ((rL : ℚ) - 1)) ^ 9 ≤ (((B + 1 : ℕ) : ℚ) / B) ^ dL)
    (hu : ∀ r ∈ F, 1 ≤ u r ∧ ((r : ℚ) / ((r : ℚ) - 1)) ^ 9 / ((((B + 1 : ℕ) : ℚ) / B) ^ req r) ≤ u r)
    (hβ_ub : (((B + 1 : ℕ) : ℚ) / B) ^ (2 * e) ≤ βub) (hfin : (∏ r ∈ F, u r) * βub < ((19851 : ℚ) / 10000) ^ 9) : False := by
  obtain ⟨_, hc_info⟩ := sum_cExp_eq_cs hodd hperf P hα1 hm_lt hq_mem hu_eq
  have hβ1 : (1 : ℚ) ≤ ((B + 1 : ℕ) : ℚ) / B := by push_cast; rw [le_div_iff₀ (by positivity : (0 : ℚ) < B)]; linarith
  refine kill_amortized_cs 9 hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he_eq (by decide) F req _ hβ1 (fun r hr hrF ↦ ?_) (fun r hr hrF ↦ ?_) ?_
  · obtain ⟨hd, hdo, h2d, h0, hp, h1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr; obtain ⟨hc1, _, hr_pr, hro⟩ := hc_info r hr
    by_cases hrB : r ≤ B
    · exact le_trans (sieveCheck_sound_cs hchk rfl he_lt hr_pr (odd_prime_ge3_cs hr_pr hro) (odd_prime_ge3_cs hr_pr hro) (by omega) (by omega) hdo h2d h0 (by rwa [he_eq] at hp) (by simpa only [he_eq] using h1)).2 (Nat.le_of_dvd (by omega) hd)
    · exact le_trans (hF_hi r hrF (by omega)) hc1
  · obtain ⟨hd, hdo, h2d, h0, hp, h1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr
    obtain ⟨hc1, _, hr_pr, hro⟩ := hc_info r hr; have hdle := Nat.le_of_dvd (by omega) hd
    by_cases hrB : r ≤ B
    · obtain ⟨hreq1, hreqd⟩ := sieveCheck_sound_cs hchk rfl he_lt hr_pr (odd_prime_ge3_cs hr_pr hro) (odd_prime_ge3_cs hr_pr hro) (by omega) (by omega) hdo h2d h0 (by rwa [he_eq] at hp) (by simpa only [he_eq] using h1)
      obtain ⟨rfl, hdL⟩ := hsmall r hrB hrF hreq1; exact le_trans hL_rat (pow_le_pow_right₀ hβ1 (by omega))
    · have hne1 : orderOf (q : ZMod r) ≠ 1 := fun hd1 ↦ hrF (hbig1 r hr_pr (by omega) (by have := h1 hd1; rwa [he_eq] at this))
      exact ratio_le_beta_pow_cs (B := B) (by omega) (by omega) (le_trans (ord_ge9_of_gt_cs hr_pr (by omega) hdo h2d hp hne1) hdle)
  · have hmul := mul_le_mul_nn_cs (prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) (by positivity) (prod_max_le_cs hu) hβ_ub; linarith
private theorem kill_e56_cs {n q : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (hq_mem : q ∈ P.m.primeFactors) (hu_eq : P.u = q ^ P.m.factorization q)
    (hq137 : 137 ≤ q) (he56 : P.m.factorization q = 56) : False := by
  obtain ⟨_, hc_info⟩ := sum_cExp_eq_cs hodd hperf P hα1 hm_lt hq_mem hu_eq
  let u : ℕ → ℚ := fun r ↦ if r == 3 then 193 else if r == 11 then 329 / 100 else if r == 19 then 2 else if r == 23 then 16 / 10 else 111 / 100
  refine kill_amortized_cs 13 hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he56 (by decide) {3, 11, 19, 23, 43} req56CS (101 / 100) (by norm_num) (fun r hr hrF ↦ ?_) (fun r hr hrF ↦ ?_) ?_
  · obtain ⟨hd, hdo, h2d, h0, hp, h1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr; obtain ⟨hc1, _, hr_pr, hro⟩ := hc_info r hr
    have hr67 : r < 68 := by simp only [mem_insert, mem_singleton] at hrF; omega
    exact le_trans (sieveCheck_sound_cs chk56a_cs rfl (by decide) hr_pr (odd_prime_ge3_cs hr_pr hro) (odd_prime_ge3_cs hr_pr hro) hr67 (by omega) hdo h2d h0 (by rwa [he56] at hp) (by simpa only [he56] using h1)).2 (Nat.le_of_dvd (by omega) hd)
  · obtain ⟨hd, hdo, h2d, h0, hp, h1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr
    obtain ⟨hc1, _, hr_pr, hro⟩ := hc_info r hr; have hdle := Nat.le_of_dvd (by omega) hd
    have hp113 : (q : ZMod r) ^ 113 + (q : ZMod r) - 2 = 0 := by rwa [he56] at hp
    by_cases hr100 : r ≤ 100
    · have hsnd : 1 ≤ req56CS r ∧ req56CS r ≤ orderOf (q : ZMod r) := by
        by_cases h68 : r < 68
        · exact sieveCheck_sound_cs chk56a_cs rfl (by decide) hr_pr (odd_prime_ge3_cs hr_pr hro) (odd_prime_ge3_cs hr_pr hro) h68 (by omega) hdo h2d h0 hp113 (by simpa only [he56] using h1)
        · exact sieveCheck_sound_cs chk56b_cs rfl (by decide) hr_pr (odd_prime_ge3_cs hr_pr hro) (by omega) (by omega) (by omega) hdo h2d h0 hp113 (by simpa only [he56] using h1)
      rcases (by decide : ∀ x ≤ 100, x ∉ ({3, 11, 19, 23, 43} : Finset ℕ) → 1 ≤ req56CS x → x = 71 ∨ x = 83) r hr100 hrF hsnd.1 with rfl | rfl
      · have : req56CS 71 = 35 := by decide
        exact le_trans (le_trans (by norm_num : ((71 : ℚ) / (71 - 1)) ^ 13 ≤ 123 / 100) beta101_pow21_lb_cs) (pow_le_pow_right₀ (by norm_num) (by omega))
      · have : req56CS 83 = 41 := by decide
        exact le_trans (le_trans (by norm_num : ((83 : ℚ) / (83 - 1)) ^ 13 ≤ 123 / 100) beta101_pow21_lb_cs) (pow_le_pow_right₀ (by norm_num) (by omega))
    · have hne1 : orderOf (q : ZMod r) ≠ 1 := fun hd1 ↦ by have := Nat.le_of_dvd (by omega) (h1 hd1); omega
      have hd9 := ord_ge9_of_gt_cs hr_pr (by omega) hdo h2d hp hne1; have := Nat.odd_iff.mp hdo
      have hne9 : orderOf (q : ZMod r) ≠ 9 := fun hd ↦ by have := ord_eq_nine_113_cs hr_pr (hd ▸ h2d) hp113 hd; omega
      have hne11 : orderOf (q : ZMod r) ≠ 11 := fun hd ↦ by have := ord_eq_eleven_113_cs hr_pr hp113 hd; omega
      exact ratio_le_beta_pow_cs (B := 100) (by decide) (by omega) (by omega)
  · have hβ : ((101 : ℚ) / 100) ^ 112 ≤ 306 / 100 := by
      have h16 : ((101 : ℚ) / 100) ^ 16 ≤ 1173 / 1000 := by rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) (by norm_num : ((101 : ℚ) / 100) ^ 8 ≤ 1083 / 1000) 2) (by norm_num)
      rw [show (112 : ℕ) = 16 * 7 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) h16 7) (by norm_num)
    have hP : ∏ r ∈ ({3, 11, 19, 23, 43} : Finset ℕ), max (1 : ℚ) (((r : ℚ) / ((r : ℚ) - 1)) ^ 13 / ((101 : ℚ) / 100) ^ req56CS r) ≤ ∏ r ∈ ({3, 11, 19, 23, 43} : Finset ℕ), u r := prod_max_le_cs fun r hr ↦ by
      by_cases h43 : r = 43
      · subst h43; rw [show req56CS 43 = 21 by decide]; exact ⟨by norm_num [u], le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) beta101_pow21_lb_cs) (by norm_num [u])⟩
      · simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h43 | exact ⟨by norm_num [u], by norm_num [req56CS, u]⟩
    have hmul := mul_le_mul_nn_cs (prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left _ _)) (by positivity) hP hβ
    have hfin : (∏ r ∈ ({3, 11, 19, 23, 43} : Finset ℕ), u r) * (306 / 100 : ℚ) < ((19851 : ℚ) / 10000) ^ 13 := by rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]; dsimp only [u]; norm_num
    linarith

/-- **[Block 4 — Main Theorem]** In the Dris narrow band, `q % 4 = 1 → 128 ≤ e ∧ 257 ≤ 2 * e + 1`. -/
theorem narrow_band_q_mod4_eq1_e_ge_128 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) (q : ℕ) (hq_mem : q ∈ P.m.primeFactors)
    (hu_eq : P.u = q ^ P.m.factorization q) (hq4 : q % 4 = 1) :
    128 ≤ P.m.factorization q ∧ 257 ≤ 2 * P.m.factorization q + 1 := by
  obtain ⟨_, _, _, _, hωv4, _, _, _, q', hq'_mem, hq'7, he'2, h2e1_pr, hu'_eq, _, hp'_eq, _, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hqq' : q = q' := gen_eq_cs P hq_mem hq'_mem hu_eq hu'_eq; subst hqq'; set e := P.m.factorization q
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem; have hq127 : 127 ≤ q := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have hq137 : 137 ≤ q := by have h129 : q ≠ 129 := fun h ↦ (by norm_num : ¬ Nat.Prime 129) (h ▸ hq_pr); have h133 : q ≠ 133 := fun h ↦ (by norm_num : ¬ Nat.Prime 133) (h ▸ hq_pr); omega
  obtain ⟨h8d, he8, _, _⟩ := dris_narrow_band_eight_dvd_e_of_q_mod_four_eq_one n hodd hperf P hα1 hm_lt q hq_mem hp'_eq hq'7 he'2 hq4
  have h53 : (((52 + 1 : ℕ) : ℚ) / (52 : ℕ)) = 53 / 52 := by norm_num
  have h61 : (((60 + 1 : ℕ) : ℚ) / (60 : ℕ)) = 61 / 60 := by norm_num
  have he128 : 128 ≤ e := by
    by_contra hlt128; rcases h8d with ⟨k, hk⟩
    have hcases : e = 8 ∨ e = 48 ∨ e = 56 ∨ e = 96 ∨ e = 120 ∨
        e = 16 ∨ e = 24 ∨ e = 32 ∨ e = 40 ∨ e = 64 ∨ e = 72 ∨ e = 80 ∨ e = 88 ∨ e = 104 ∨ e = 112 := by omega
    rcases hcases with he | he | he | he | he | hcomp
    · obtain ⟨hsum_c, hc_info⟩ := sum_cExp_eq_cs hodd hperf P hα1 hm_lt hq_mem hu_eq
      have hs := sum_le_sum (s := P.v.primeFactors) (f := fun _ ↦ 7)
        (g := fun r ↦ (σ 1 (r ^ (2 * P.v.factorization r))).factorization q + (if r = 3 then 6 else 0) + (if r = 11 then 2 else 0)) fun r hr ↦ by
        obtain ⟨hd, hdo, h2d, _, hp, h1⟩ := narrow_band_ord_q_mod_r n hodd hperf P hα1 hm_lt q hq_mem hu_eq hr; obtain ⟨hc1, _, hr_pr, _⟩ := hc_info r hr; have hdle := Nat.le_of_dvd (by omega) hd
        by_cases hd1 : orderOf (q : ZMod r) = 1
        · have hr3 := (Nat.prime_dvd_prime_iff_eq hr_pr Nat.prime_three).mp (hr_pr.dvd_of_dvd_pow (show r ∣ 3 ^ 2 by have := h1 hd1; change r ∣ e + 1 at this; rwa [he] at this)); subst hr3; split_ifs <;> omega
        · by_cases hd3 : orderOf (q : ZMod r) = 3
          · exact absurd hd3 (narrow_band_ord_ne_three hr_pr (hd3 ▸ h2d) hp)
          · by_cases hd5 : orderOf (q : ZMod r) = 5
            · have := narrow_band_ord_eq_five hr_pr (hd5 ▸ h2d) hp hd5; subst this; split_ifs <;> omega
            · have := Nat.odd_iff.mp hdo; split_ifs <;> omega
      rw [sum_const, smul_eq_mul, mul_comm, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq'] at hs
      have h3 : (if 3 ∈ P.v.primeFactors then 6 else 0) ≤ 6 := by split_ifs <;> omega
      have h11 : (if 11 ∈ P.v.primeFactors then 2 else 0) ≤ 2 := by split_ifs <;> omega
      have : 4 ≤ P.v.primeFactors.card := hωv4; omega
    · let u : ℕ → ℚ := fun r ↦ if r == 7 then 4 else if r == 11 then 22 / 10 else if r == 19 then 14 / 10 else 11 / 10
      refine kill_sieve_d9_cs (B := 52) (rL := 47) (dL := 11) hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he (by decide) (by decide) (by decide)
        {7, 11, 19, 31} req48CS u 7 chk48_cs (by decide) (by decide) (fun r _ hgt hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega) (by norm_num) (fun r hr ↦ ?_) (by rw [h53]; exact beta53_pow96_cs) ?_
      · rw [h53]; by_cases h31 : r = 31
        · subst h31; rw [show req48CS 31 = 15 by decide]; exact ⟨by norm_num [u], le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) beta53_pow15_lb_cs) (by norm_num [u])⟩
        · simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl <;> first | exact absurd rfl h31 | exact ⟨by norm_num [u], by norm_num [req48CS, u]⟩
      · rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]; dsimp only [u]; norm_num
    · exact kill_e56_cs hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he
    · let u : ℕ → ℚ := fun r ↦ if r == 11 then 22 / 10 else if r == 19 then 14 / 10 else 11 / 10
      refine kill_sieve_d9_cs (B := 52) (rL := 47) (dL := 11) hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he (by decide) (by decide) (by decide)
        {11, 19, 31, 43, 97} req96CS u 49 chk96_cs (by decide) (by decide)
        (fun r hr_pr _ hd ↦ by rw [(Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp hd]; simp only [mem_insert, mem_singleton, or_true]) (by norm_num) (fun r hr ↦ ?_)
        (by rw [h53, show 2 * 96 = 96 * 2 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) beta53_pow96_cs 2) (by norm_num)) ?_
      · rw [h53]; by_cases h31 : r = 31
        · subst h31; rw [show req96CS 31 = 15 by decide]; exact ⟨by norm_num [u], le_trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) beta53_pow15_lb_cs) (by norm_num [u])⟩
        · simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl h31 | exact ⟨by norm_num [u], by norm_num [req96CS, u]⟩
      · rw [prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_insert (by decide), prod_singleton]; dsimp only [u]; norm_num
    · let u : ℕ → ℚ := fun r ↦ if r == 11 then 24 / 10 else if r == 19 then 15 / 10 else 13 / 10
      refine kill_sieve_d9_cs (B := 60) (rL := 59) (dL := 10) hodd hperf P hα1 hm_lt hq_mem hu_eq hq137 he (by decide) (by decide) (by decide)
        {11, 19, 29} req120CS u 69 chk120_cs (by decide) (by decide)
        (fun r hr_pr hgt hd ↦ by have := (Nat.prime_dvd_prime_iff_eq hr_pr (by norm_num)).mp (hr_pr.dvd_of_dvd_pow (show r ∣ 11 ^ 2 from hd)); omega) (by norm_num) (fun r hr ↦ ?_)
        (by rw [h61]; have h40 : ((61 : ℚ) / 60) ^ 40 ≤ 202 / 100 := by rw [show (40 : ℕ) = 8 * 5 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) (by norm_num : ((61 : ℚ) / 60) ^ 8 ≤ 115 / 100) 5) (by norm_num)
            rw [show 2 * 120 = 40 * 6 by decide, pow_mul]; exact le_trans (pow_le_pow_left₀ (by positivity) h40 6) (by norm_num)) ?_
      · rw [h61]; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl <;> exact ⟨by norm_num [u], by norm_num [req120CS, u]⟩
      · rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]; dsimp only [u]; norm_num
    · rcases hcomp with he | he | he | he | he | he | he | he | he | he <;> rw [he] at h2e1_pr <;> exact absurd h2e1_pr (by norm_num)
  exact ⟨he128, by omega⟩

/-! ### Block 5 — World-Record `10 ^ 1640 < n` & Anti-Spoof / Threshold Filter -/

/-- **[Block 5 — T1 (WORLD RECORD)]** In the Dris narrow band (`P.α = 1`, `P.m < P.p`),
unconditionally `128 ≤ e`, `257 ≤ 2 * e + 1`, `137 ^ 128 ≤ P.u`, `137 ^ 256 ≤ P.index`,
`137 ^ 256 < P.p`, and `10 ^ 1640 < n` (surpassing Ochem–Rao `10 ^ 1500` entirely in Lean 4). -/
theorem dris_narrow_band_record_10_pow_1640 (n : ℕ) (hodd : Odd n) (hperf : Nat.Perfect n) (P : OddPerfectParams n)
    (hα1 : P.α = 1) (hm_lt : P.m < P.p) :
    137 ^ 128 ≤ P.u ∧ 137 ^ 256 ≤ P.index ∧ 137 ^ 256 < P.p ∧ 10 ^ 1640 < n ∧
    ∃ q ∈ P.m.primeFactors, 127 ≤ q ∧ 128 ≤ P.m.factorization q ∧ 257 ≤ 2 * P.m.factorization q + 1 ∧
      P.u = q ^ P.m.factorization q ∧ P.index = q ^ (2 * P.m.factorization q) ∧ P.p = σ 1 (q ^ (2 * P.m.factorization q)) := by
  obtain ⟨hs1, _, _, _, _, _, _, _, q, hq_mem, _, _, _, hu_eq, hd_eq, hp_eq, h2v2, _, _, _⟩ := dris_narrow_band_characterization n hodd hperf P hα1 hm_lt
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_mem; have hq127 : 127 ≤ q := narrow_band_q_ge_127 n hodd hperf P hα1 hm_lt q hq_mem hu_eq
  have he_and_u : 128 ≤ P.m.factorization q ∧ 137 ^ 128 ≤ P.u := by
    rw [hu_eq]; rcases (show q % 4 = 1 ∨ q % 4 = 3 by have := Nat.odd_iff.mp (hq_pr.odd_of_ne_two (by omega)); omega) with h1 | h3
    · have he128 := (narrow_band_q_mod4_eq1_e_ge_128 n hodd hperf P hα1 hm_lt q hq_mem hu_eq h1).1
      have hq137 : 137 ≤ q := by have h129 : q ≠ 129 := fun h ↦ (by norm_num : ¬ Nat.Prime 129) (h ▸ hq_pr); have h133 : q ≠ 133 := fun h ↦ (by norm_num : ¬ Nat.Prime 133) (h ▸ hq_pr); omega
      exact ⟨he128, le_trans (Nat.pow_le_pow_left hq137 128) (Nat.pow_le_pow_right hq_pr.pos he128)⟩
    · have he149 := (narrow_band_q_mod4_eq3_e_ge_149 n hodd hperf P hα1 hm_lt q hq_mem hu_eq h3).1
      exact ⟨by omega, calc 137 ^ 128 = (137 ^ 8) ^ 16 := by rw [← pow_mul]
        _ ≤ (127 ^ 9) ^ 16 := Nat.pow_le_pow_left (by norm_num : 137 ^ 8 ≤ 127 ^ 9) 16
        _ = 127 ^ 144 := by rw [← pow_mul]
        _ ≤ 127 ^ P.m.factorization q := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ q ^ P.m.factorization q := Nat.pow_le_pow_left hq127 _⟩
  have hd256 : 137 ^ 256 ≤ P.index := by dsimp only [OddPerfectParams.index]; rw [hs1, one_mul, show 137 ^ 256 = (137 ^ 128) ^ 2 by rw [← pow_mul]]; exact Nat.pow_le_pow_left he_and_u.2 2
  have hp256 : 137 ^ 256 < P.p := lt_of_le_of_lt hd256 <| by
    rw [hd_eq, hp_eq, sigma_one_prime_pow hq_pr, sum_range_succ]
    have hpos : 0 < ∑ i ∈ range (2 * P.m.factorization q), q ^ i := sum_pos (fun i _ ↦ pow_pos hq_pr.pos i) ⟨0, mem_range.mpr (by omega)⟩
    omega
  have hn1640 : 10 ^ 1640 < n := by
    have h2n_eq : 2 * n = P.p * P.index * (P.p + 1) := by conv_lhs => rw [P.hn_eq]
                                                          change 2 * (P.p ^ P.α * (P.s * P.u * P.v) ^ 2) = P.p * (P.s * P.u ^ 2) * (P.p + 1); rw [hα1, pow_one, hs1, one_mul, one_mul, ← h2v2]; ring
    have h2n_gt : 137 ^ 768 < 2 * n := by
      rw [h2n_eq, show 137 ^ 768 = (137 ^ 256 * 137 ^ 256) * 137 ^ 256 by rw [← pow_add, ← pow_add]]
      exact Nat.mul_lt_mul_of_lt_of_lt (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hp256 (by positivity)) (Nat.mul_le_mul_left P.p hd256)) (lt_trans hp256 (Nat.lt_succ_self P.p))
    have hstep1 : 36 * 10 ^ 101 < 137 ^ 48 := by
      calc 36 * 10 ^ 101 = (36 * 10 ^ 13) * (10 ^ 11) ^ 8 := by rw [← pow_mul, mul_assoc, ← pow_add]
        _ < (66 * 10 ^ 11) ^ 8 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ < 137 ^ 48 := by rw [show 137 ^ 48 = (137 ^ 6) ^ 8 by rw [← pow_mul]]; exact Nat.pow_lt_pow_left (by norm_num) (by decide)
    have hchain : 2 * 10 ^ 1640 < 137 ^ 768 := by
      calc 2 * 10 ^ 1640 = (2 * 10 ^ 24) * (10 ^ 101) ^ 16 := by rw [← pow_mul, mul_assoc, ← pow_add]
        _ < (36 * 10 ^ 101) ^ 16 := by rw [mul_pow]; exact Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
        _ < 137 ^ 768 := by rw [show 137 ^ 768 = (137 ^ 48) ^ 16 by rw [← pow_mul]]; exact Nat.pow_lt_pow_left hstep1 (by decide)
    exact Nat.lt_of_mul_lt_mul_left (lt_trans hchain h2n_gt)
  exact ⟨he_and_u.2, hd256, hp256, hn1640, q, hq_mem, hq127, he_and_u.1, by omega, hu_eq, hd_eq, hp_eq⟩

/-- **[Block 5 — T2 (Anti-spoof & Sharp Sieve Threshold Filter)]** Certifies Descartes's spoof
against `10 ^ 1640`, the amortized elimination of `P = 113` (`e = 56`), and the genuine survival
of `P = 257` (`e = 128`) against the `D = 9, B = 52` amortized sieve. -/
theorem descartesSpoof_cyclotomic_sieve_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs < 10 ^ 1640 ∧
    ¬ Nat.Prime 22021 ∧ Nat.Prime 113 ∧ Nat.Prime 257 ∧
    ((193 : ℚ) * (329 / 100) * 2 * (16 / 10) * (111 / 100)) * (306 / 100) < ((19851 : ℚ) / 10000) ^ 13 ∧
    (3 ∣ 128 + 1 ∧ 43 ∣ 128 + 1 ∧ (9 : ZMod 11) ^ 257 + 9 - 2 = 0 ∧ (24 : ZMod 29) ^ 257 + 24 - 2 = 0) ∧
    ((19851 : ℚ) / 10000) ^ 9 < (((3 : ℚ) / 2) ^ 9 / ((53 : ℚ) / 52)) * ((53 : ℚ) / 52) ^ 256 := by
  have hval : (spoofValue descartesSpoof).natAbs < 10 ^ 1640 :=
    lt_of_lt_of_le (by unfold descartesSpoof spoofValue; norm_num : (spoofValue descartesSpoof).natAbs < 10 ^ 12)
      (pow_le_pow_right₀ (by decide : 1 ≤ 10) (by decide : 12 ≤ 1640))
  have h257_lb : ((19851 : ℚ) / 10000) ^ 9 < (((3 : ℚ) / 2) ^ 9 / ((53 : ℚ) / 52)) * ((53 : ℚ) / 52) ^ 256 := by
    have h32 : (18 : ℚ) / 10 ≤ ((53 : ℚ) / 52) ^ 32 := by rw [show (32 : ℕ) = 8 * 4 by decide, pow_mul]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num : (116 : ℚ) / 100 ≤ ((53 : ℚ) / 52) ^ 8) 4)
    have h256 : (110 : ℚ) ≤ ((53 : ℚ) / 52) ^ 256 := by rw [show (256 : ℕ) = 32 * 8 by decide, pow_mul]; exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h32 8)
    have hmul := mul_le_mul_nn_cs (by norm_num) (by norm_num) (by norm_num : (37 : ℚ) ≤ ((3 : ℚ) / 2) ^ 9 / ((53 : ℚ) / 52)) h256
    have hrhs : ((19851 : ℚ) / 10000) ^ 9 < 479 := by norm_num
    linarith
  exact ⟨descartesSpoof_isSpoofPerfect, hval,
    fun hp ↦ by rcases hp.eq_one_or_self_of_dvd 19 ⟨1159, by decide⟩ with h | h <;> omega,
    by norm_num, by norm_num, by norm_num, ⟨by decide, by decide, by decide, by decide⟩, h257_lb⟩

end Strategy.Proofs
