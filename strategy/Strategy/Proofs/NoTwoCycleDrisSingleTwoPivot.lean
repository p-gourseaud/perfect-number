module

public import Strategy.CanonicalForm
public import Strategy.Proofs.NoTwoCycleDris
public import Strategy.Proofs.NoTwoCycleDrisD1
public import Strategy.Proofs.NoTwoCycleDrisResultant
public import Strategy.Proofs.NoTwoCycleDrisSharp
public import Assumptions.Helpers
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Zify

/-!
# Single-Pivot Full Dris & Sharp Single- and Two-Pivot Records (`NoTwoCycleDrisSingleTwoPivot`)

Unconditional proofs (`0 sorry`, `0 axiom`, `0 instance`, `0 native_decide`):
`sigma_prime_pow_even_ne_three_pow` (`M1`), `notwo_B2_dvd_half_pred_dris` (`M2`),
`notwo_B2_alpha_five_three_or_F0_dris` (`M3`), `notwo_B2_alpha_five_sharp` (`M4`),
`notwo_C2_two_pivots_alpha_five` (`M5`), and `descartesSpoof_dris_single_two_pivot_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy Assumptions
open scoped sigma

/-! ### Block 1 — `M1`: `σ(q^(2e)) ≠ 3^r` and shared arithmetic helpers -/

/-- **M1**: For every prime `q` and every `1 ≤ e`, `σ 1 (q ^ (2 * e))` is never a power of `3`. -/
theorem sigma_prime_pow_even_ne_three_pow {q e r : ℕ} (hq : q.Prime) (he : 1 ≤ e) :
    σ 1 (q ^ (2 * e)) ≠ 3 ^ r := by
  intro hEq
  have hgt3 : 3 < σ 1 (q ^ (2 * e)) := by
    have hq2 := Nat.pow_le_pow_right hq.pos (show 2 ≤ 2 * e by omega)
    have h1 := notwo_sigma_pow_succ hq (2 * e - 1); rw [show 2 * e - 1 + 1 = 2 * e by omega] at h1
    have := notwo_sigma_pos hq (2 * e - 1); nlinarith [hq.two_le]
  have hr1 : 1 ≤ r := by by_contra h0; have hr0 : r = 0 := by omega
                         rw [hr0, pow_zero] at hEq; omega
  have h3dvd : 3 ∣ σ 1 (q ^ (2 * e)) := hEq ▸ dvd_pow_self 3 (by omega)
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 2 ∨ q % 3 = 1) with h0 | h2 | h1
  · have hq3 : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    subst hq3; exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 (notwo_coprime_sigma Nat.prime_three (2 * e))) h3dvd
  · have hmod : ∀ m : ℕ, σ 1 (q ^ (2 * m)) % 3 = 1 := fun m => by
      induction m with
      | zero => rw [mul_zero, pow_zero]; decide
      | succ m ih =>
        have h3add : 3 ∣ q ^ (2 * m + 1) + q ^ (2 * m + 1 + 1) := by rw [show q ^ (2 * m + 1) + q ^ (2 * m + 1 + 1) = q ^ (2 * m + 1) * (1 + q) by ring]; exact dvd_mul_of_dvd_right (by omega) _
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, notwo_sigma_pow_succ hq, notwo_sigma_pow_succ hq, add_assoc, Nat.add_mod, ih, Nat.mod_eq_zero_of_dvd h3add]
    have := Nat.mod_eq_zero_of_dvd h3dvd; rw [hmod e] at this; omega
  · have hq7 : 7 ≤ q := by have := hq.two_le; rcases (by omega : q = 4 ∨ 7 ≤ q) with rfl | h7
                           · norm_num at hq
                           · exact h7
    have hmod : ∀ m : ℕ, σ 1 (q ^ (2 * m)) % 3 = (2 * m + 1) % 3 := fun m => by
      induction m with
      | zero => rw [mul_zero, pow_zero]; decide
      | succ m ih =>
        have hqp1 : ∀ j : ℕ, q ^ j % 3 = 1 := fun j => by rw [Nat.pow_mod, h1, one_pow]; rfl
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, notwo_sigma_pow_succ hq, notwo_sigma_pow_succ hq, Nat.add_mod, Nat.add_mod (σ 1 (q ^ (2 * m))), ih, hqp1, hqp1]; omega
    obtain ⟨t, ht⟩ : 3 ∣ 2 * e + 1 := by have := Nat.mod_eq_zero_of_dvd h3dvd; rw [hmod e] at this; omega
    have hphi3_dvd : q ^ 2 + q + 1 ∣ 3 ^ r := by
      rw [← hEq]; have hsub := sub_dvd_pow_sub_pow ((q : ℤ) ^ 3) 1 t
      rw [one_pow, ← pow_mul, ← ht, ← notwo_sigma_mul_pred_int hq (2 * e), show (q : ℤ) ^ 3 - 1 = ((q : ℤ) ^ 2 + q + 1) * ((q : ℤ) - 1) by ring] at hsub
      exact Int.natCast_dvd_natCast.1 (by push_cast; exact (mul_dvd_mul_iff_right (by omega : (q : ℤ) - 1 ≠ 0)).1 hsub)
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 hphi3_dvd
    have hs2 : 2 ≤ s := by by_contra hlt; rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> (norm_num at hs; nlinarith [hq7])
    have h9 : 9 ∣ q ^ 2 + q + 1 := hs ▸ dvd_trans (by decide : 9 ∣ 3 ^ 2) (pow_dvd_pow 3 hs2)
    obtain ⟨u, hu⟩ : ∃ u, q = 3 * u + 1 := ⟨q / 3, by omega⟩; have : q ^ 2 + q + 1 = 9 * (u ^ 2 + u) + 3 := by rw [hu]; ring
    omega

private theorem lt_of_pow_lt_pow_nat {a b k : ℕ} (h : a ^ k < b ^ k) : a < b :=
  by_contra fun hle => not_lt_of_ge (Nat.pow_le_pow_left (not_lt.1 hle) k) h

private theorem kq_pos {p q e : ℕ} (hq : q.Prime) : 1 ≤ σ 1 (q ^ (2 * e)) / p ^ (σ 1 (q ^ (2 * e))).factorization p := by
  have hσ := notwo_sigma_pos hq (2 * e); have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (σ 1 (q ^ (2 * e))) p)
  by_contra h; rw [Nat.lt_one_iff.1 (not_le.1 h), mul_zero] at hmul; omega

private theorem h_eq_F0_mul_R {n : ℕ} (P : OddPerfectParams n) :
    P.s * P.v ^ 2 = ((P.p + 1) / 2) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j := by
  have h2t : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
  have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (calc 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]; ring
    _ = (1 + P.p) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j := by rw [sigma_one_apply_prime_pow P.hp_prime]; conv_lhs => rw [← h2t]; exact notwo_geom_two P.p _
    _ = 2 * (((P.p + 1) / 2) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j) := by rw [show 1 + P.p = 2 * ((P.p + 1) / 2) by omega]; ring)

private theorem h_eq_F0_F1_F2 {n : ℕ} (P : OddPerfectParams n) (hα5 : P.α = 5) :
    P.s * P.v ^ 2 = ((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) := by
  have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have hple : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  have h1 : 2 * (P.s * P.v ^ 2) = 1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 + P.p ^ 5 :=
    calc 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ 5) := by rw [← hα5, P.hsigma_p]; ring
      _ = ∑ i ∈ Finset.range 6, P.p ^ i := sigma_one_apply_prime_pow P.hp_prime
      _ = 1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 + P.p ^ 5 := by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  rw [h1, show 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1)) = (2 * ((P.p + 1) / 2)) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) by ring, h2F0]; zify [hple]; ring

private theorem sigma_prime_pow_dvd_sigma_sq {b r : ℕ} (hb : b ≠ 0) (hr : r.Prime) : σ 1 (r ^ (2 * b.factorization r)) ∣ σ 1 (b ^ 2) := by
  set f := b.factorization r
  have hmul : b ^ 2 = r ^ (2 * f) * (b / r ^ f) ^ 2 := calc b ^ 2 = (r ^ f * (b / r ^ f)) ^ 2 := by rw [Nat.mul_div_cancel' (Nat.ordProj_dvd b r)]
    _ = r ^ (2 * f) * (b / r ^ f) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm f 2]
  rw [hmul, isMultiplicative_sigma.map_mul_of_coprime (((Nat.coprime_ordCompl hr hb).pow_left (2 * f)).pow_right 2)]; exact dvd_mul_right _ _

private theorem single_pivot_data {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hS : pivotSet P = {q}) :
    let e := P.m.factorization q; let c := (P.s * P.v ^ 2).factorization q; let K := σ 1 (q ^ (2 * e)) / P.p ^ P.α
    ∃ b T : ℕ, q.Prime ∧ Odd q ∧ q ≠ P.p ∧ 1 ≤ e ∧ (σ 1 (q ^ (2 * e))).factorization P.p = P.α ∧
      σ 1 (q ^ (2 * e)) = P.p ^ P.α * K ∧ Odd K ∧ 1 ≤ K ∧ 0 < b ∧ Nat.Coprime (q ^ e) b ∧
      b ^ 2 = (P.s * P.v ^ 2 / q ^ c) * T ∧ q ^ c * (K * σ 1 (b ^ 2)) = q ^ (2 * e) * T ∧
      Odd T ∧ K ≤ T ∧ K * T * (P.p ^ P.α) ^ 2 < 4 * q ^ c * P.m ^ 2 ∧
      (q - 1) * (K * T) * (P.p ^ P.α) ^ 2 < 2 * q * q ^ c * P.m ^ 2 ∧ ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * K + P.p := by
  classical
  have hpa0 : 0 < P.p ^ P.α := pow_pos P.hp_prime.pos _; have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hh0 : P.s * P.v ^ 2 ≠ 0 := (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
  obtain ⟨hqp, hqne, k, hk, hB1⟩ := notwo_B1 P hS; have hqm : q ∈ P.m.primeFactors := (Finset.mem_filter.1 (hS ▸ Finset.mem_singleton_self q)).1
  have hqodd : Odd q := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans ((Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)))
  set e := P.m.factorization q; set c := (P.s * P.v ^ 2).factorization q; set K := σ 1 (q ^ (2 * e)) / P.p ^ P.α
  have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm)
  rw [show padicValNat q (P.s * P.v ^ 2) = c by rw [Nat.padicValNat_def]; exact (Nat.factorization_def _ hqp).symm] at hB1
  have hHw : P.s * P.v ^ 2 = q ^ c * (P.s * P.v ^ 2 / q ^ c) := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hwS : ∀ r ∈ ({q} : Finset ℕ), ¬ r ∣ P.s * P.v ^ 2 / q ^ c := fun r hr => by rw [Finset.mem_singleton] at hr; subst hr; exact (Nat.Prime.coprime_iff_not_dvd hqp).1 (Nat.coprime_ordCompl hqp hh0)
  have hHS : ∀ r : ℕ, r.Prime → r ∣ q ^ c → r ∈ ({q} : Finset ℕ) := fun r hr hrd => Finset.mem_singleton.2 ((Nat.prime_dvd_prime_iff_eq hr hqp).1 (hr.dvd_of_dvd_pow hrd))
  have hnS : ∀ r ∈ P.m.primeFactors, r ∉ ({q} : Finset ℕ) → ¬ P.p ∣ σ 1 (r ^ (2 * P.m.factorization r)) := fun r hr hrq hd => hrq (hS ▸ Finset.mem_filter.2 ⟨hr, hd⟩)
  obtain ⟨_, _, _, hsum_a, _, _⟩ := notwo_pivot_factorization hodd P (q ^ c) (P.s * P.v ^ 2 / q ^ c) hHw (hS ▸ hwS) (hS ▸ hHS)
  have ha_eq : (σ 1 (q ^ (2 * e))).factorization P.p = P.α := by rwa [hS, Finset.sum_singleton] at hsum_a
  obtain ⟨Q, b, K', T, _, hb0, hmQb, hQdef, hK', hT, _, hKQ, hKTodd, _, haT, hA2⟩ := notwo_general hodd P {q} (Finset.singleton_subset_iff.2 hqm) hnS (q ^ c) (P.s * P.v ^ 2 / q ^ c) hHw hwS hHS
  rw [Finset.prod_singleton] at hQdef; have hQ2 : Q ^ 2 = q ^ (2 * e) := by rw [hQdef, ← pow_mul, mul_comm]
  have hK'k : K' = k := (Nat.eq_of_mul_eq_mul_left hpa0 (by rw [← hK', hQ2, hk])).symm
  have hK'K : K' = K := by dsimp only [K]; rw [← hQ2, hK', Nat.mul_div_cancel_left _ hpa0]
  rw [hK'K] at hK' hKQ hKTodd hA2 hK'k; rw [← hK'k] at hk hB1
  have hKodd : Odd K := (Nat.odd_mul.1 hKTodd).1; have hTodd : Odd T := (Nat.odd_mul.1 hKTodd).2
  have hK1 : 1 ≤ K := by obtain ⟨r, _⟩ := hKodd; omega
  have hT0 : 0 < T := by obtain ⟨r, _⟩ := hTodd; omega
  have hKQ' : q ^ c * (K * σ 1 (b ^ 2)) = q ^ (2 * e) * T := by rwa [hQ2] at hKQ
  have hcopQb : Nat.Coprime (q ^ e) b := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun hqb => by have := (hqp.pow_dvd_iff_le_factorization hmpos.ne').1 (show q ^ (e + 1) ∣ P.m by rw [pow_succ, hmQb, hQdef]; exact mul_dvd_mul_left _ hqb); omega)
  have hKT : K ∣ T := ((notwo_coprime_sigma hqp (2 * e)).coprime_dvd_right ⟨P.p ^ P.α, by rw [hk]; ring⟩).symm.pow_right (2 * e) |>.dvd_of_dvd_mul_left (by rw [← hKQ']; exact ⟨q ^ c * σ 1 (b ^ 2), by ring⟩)
  have hAK : P.p ^ P.α * K * (q - 1) < q * q ^ (2 * e) := by
    have hid := notwo_sigma_mul_pred_int hqp (2 * e); rw [hk] at hid; push_cast at hid
    exact_mod_cast (show ((P.p ^ P.α * K * (q - 1) : ℕ) : ℤ) < ((q * q ^ (2 * e) : ℕ) : ℤ) by push_cast [Nat.cast_sub hqp.one_le]; rw [show (q : ℤ) * (q : ℤ) ^ (2 * e) = (q : ℤ) ^ (2 * e + 1) by ring]; linarith)
  have hI : (q - 1) * (K * T) * (P.p ^ P.α) ^ 2 < 2 * q * q ^ c * P.m ^ 2 := calc (q - 1) * (K * T) * (P.p ^ P.α) ^ 2 = (P.p ^ P.α * K * (q - 1)) * (P.p ^ P.α * T) := by ring
    _ < (q * q ^ (2 * e)) * (2 * q ^ c * b ^ 2) := Nat.mul_lt_mul'' hAK haT
    _ = 2 * q * q ^ c * P.m ^ 2 := by rw [hmQb, mul_pow, hQ2]; ring
  exact ⟨b, T, hqp, hqodd, hqne, he1, ha_eq, hk, hKodd, hK1, hb0, hcopQb, hT, hKQ', hTodd, Nat.le_of_dvd hT0 hKT, hA2, hI, hB1⟩

/-! ### Block 2 — `M2` & `M3`: Full Dris `P.p ^ P.α < P.m` for single pivot -/

/-- **M2 (Full Dris for ALL `α ≥ 1`)**: `pivotSet P = {q} → q ∣ (P.p + 1) / 2 → ¬ q ∣ (P.α + 1) / 2 → P.p ^ P.α < P.m`. -/
theorem notwo_B2_dvd_half_pred_dris {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) {q : ℕ} (hS : pivotSet P = {q}) (hqF0 : q ∣ (P.p + 1) / 2) (hqα : ¬ q ∣ (P.α + 1) / 2) : P.p ^ P.α < P.m := by
  classical
  have _ := hperf; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set F₀ := (P.p + 1) / 2; set t := (P.α + 1) / 2; set R := ∑ j ∈ Finset.range t, (P.p ^ 2) ^ j
  have hF0pos : 0 < F₀ := by dsimp only [F₀]; omega
  have hRpos : 0 < R := Finset.sum_pos (fun j _ => pow_pos (pow_pos P.hp_prime.pos 2) j) ⟨0, Finset.mem_range.2 (by dsimp only [t]; have := P.hα4; omega)⟩
  have hqR : ¬ q ∣ R := fun hd => by
    have hqZ : (q : ℤ) ∣ (P.p : ℤ) ^ 2 - 1 := by
      have h2 := Int.natCast_dvd_natCast.2 (show q ∣ P.p + 1 by rw [show P.p + 1 = 2 * F₀ by dsimp only [F₀]; have := P.hp4; omega]; exact hqF0.mul_left 2); push_cast at h2; exact h2.trans ⟨(P.p : ℤ) - 1, by ring⟩
    have hdiff : ∀ u : ℕ, (q : ℤ) ∣ (∑ j ∈ Finset.range u, ((P.p : ℤ) ^ 2) ^ j) - (u : ℤ) := fun u => by
      induction u with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_self, dvd_zero]
      | succ u ih => rw [Finset.sum_range_succ, Nat.cast_succ, show (∑ j ∈ Finset.range u, ((P.p : ℤ) ^ 2) ^ j) + ((P.p : ℤ) ^ 2) ^ u - ((u : ℤ) + 1) = ((∑ j ∈ Finset.range u, ((P.p : ℤ) ^ 2) ^ j) - u) + (((P.p : ℤ) ^ 2) ^ u - 1) by ring]; exact dvd_add ih (hqZ.trans (by simpa only [one_pow] using sub_dvd_pow_sub_pow ((P.p : ℤ) ^ 2) 1 u))
    have hRZ : (q : ℤ) ∣ ∑ j ∈ Finset.range t, ((P.p : ℤ) ^ 2) ^ j := by have := Int.natCast_dvd_natCast.2 hd; dsimp only [R] at this; push_cast at this; exact this
    exact hqα (Int.natCast_dvd_natCast.1 (by simpa only [sub_sub_cancel] using dvd_sub hRZ (hdiff t)))
  have hc_eq : (P.s * P.v ^ 2).factorization q = F₀.factorization q := by rw [h_eq_F0_mul_R P, Nat.factorization_mul hF0pos.ne' hRpos.ne', add_apply, Nat.factorization_eq_zero_of_not_dvd hqR, add_zero]
  obtain ⟨_, T, _, _, _, _, ha_eq, _, _, _, _, _, _, _, _, hKTle, hA2, _, _⟩ := single_pivot_data hodd P hS
  set K := σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ P.α; set c := (P.s * P.v ^ 2).factorization q
  have hS0 : (pivotSet P).filter (fun r => r ∣ F₀) = {q} := by ext r; simp only [hS, Finset.mem_filter, Finset.mem_singleton]; exact ⟨(·.1), fun hr => ⟨hr, hr ▸ hqF0⟩⟩
  have h5 : 5 * q ^ c < K ^ 2 := by have hne := (notwo_H0_sharp_bounds hodd P).2.2.2.2.2.2.1; rw [hS0, Finset.prod_singleton, Finset.prod_singleton, ha_eq, ← hc_eq] at hne; exact hne (Finset.singleton_nonempty q)
  exact lt_of_pow_lt_pow_nat (Nat.lt_of_mul_lt_mul_left (a := K ^ 2) (calc K ^ 2 * (P.p ^ P.α) ^ 2 ≤ K * T * (P.p ^ P.α) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hKTle)
    _ < 4 * q ^ c * P.m ^ 2 := hA2
    _ < K ^ 2 * P.m ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hmpos 2)))

/-- **M3 (Full Dris at `α = 5` for `q = 3` or `q ∣ (P.p + 1) / 2`)**:
`P.α = 5 → pivotSet P = {q} → (q = 3 ∨ q ∣ (P.p + 1) / 2) → P.p ^ 5 < P.m`. -/
theorem notwo_B2_alpha_five_three_or_F0_dris {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) {q : ℕ} (hS : pivotSet P = {q}) (hq : q = 3 ∨ q ∣ (P.p + 1) / 2) : P.p ^ 5 < P.m := by
  rcases hq with rfl | hqF0
  · have h3S : 3 ∈ pivotSet P := hS ▸ Finset.mem_singleton_self 3; have h3mod := notwo_three_mem_pivotSet_mod_twelve P h3S
    have hnd0 := notwo_three_not_dvd_F0_of_mem_pivotSet P h3S; have hnd1 := notwo_three_not_dvd_F1_of_mem_pivotSet P h3S
    set F₀ := (P.p + 1) / 2; set F₁ := P.p ^ 2 - P.p + 1; set F₂ := P.p ^ 2 + P.p + 1
    have hF0pos : 0 < F₀ := by dsimp only [F₀]; have := h3mod.2.2.1; omega
    have hc1 : (P.s * P.v ^ 2).factorization 3 = 1 := by
      rw [show P.s * P.v ^ 2 = F₀ * F₁ * F₂ from h_eq_F0_F1_F2 P hα5, Nat.factorization_mul (mul_ne_zero hF0pos.ne' (Nat.succ_pos _).ne') (Nat.succ_pos _).ne',
        Nat.factorization_mul hF0pos.ne' (Nat.succ_pos _).ne', add_apply, add_apply, Nat.factorization_eq_zero_of_not_dvd hnd0, Nat.factorization_eq_zero_of_not_dvd hnd1, h3mod.2.2.2]
    obtain ⟨b, T, _, _, _, he1, _, _, hKodd, _, hb0, hcop3b, hT, hKQ, hTodd, hKTle, _, hI, _⟩ := single_pivot_data hodd P hS
    set e := P.m.factorization 3; set K := σ 1 (3 ^ (2 * e)) / P.p ^ P.α
    rw [hc1, pow_one] at hT hKQ hI; rw [hα5] at hI
    have hKT9 : K * T * (P.p ^ 5) ^ 2 < 9 * P.m ^ 2 := Nat.lt_of_mul_lt_mul_left (a := 2) (by simpa only [show 3 - 1 = 2 by decide, show 2 * 3 * 3 = 2 * 9 by decide, mul_assoc] using hI)
    by_cases h9 : 9 ≤ K * T
    · exact lt_of_pow_lt_pow_nat (Nat.lt_of_mul_lt_mul_left (a := 9) (lt_of_le_of_lt (Nat.mul_le_mul_right _ h9) hKT9))
    · exfalso
      have hK_eq1 : K = 1 := by by_contra hne; have hK3 : 3 ≤ K := by obtain ⟨r, _⟩ := hKodd; omega
                                have := Nat.mul_le_mul hK3 (le_trans hK3 hKTle); omega
      have hT9 : T < 9 := by rw [hK_eq1, one_mul] at h9; omega
      have h3ndT : ¬ 3 ∣ T := fun hd => Nat.prime_three.one_lt.ne' (Nat.dvd_one.1 (hcop3b.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow_self 3 (by omega)) (Nat.prime_three.dvd_of_dvd_pow (hT ▸ hd.mul_left _))))
      have hσb : σ 1 (b ^ 2) = 3 ^ (2 * e - 1) * T := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (by rw [hK_eq1, one_mul] at hKQ; rw [hKQ, show 3 * (3 ^ (2 * e - 1) * T) = 3 ^ (2 * e - 1 + 1) * T by rw [pow_succ']; ring, show 2 * e - 1 + 1 = 2 * e by omega])
      have hb_gt1 : 1 < b := by
        have hpa : P.p ^ 5 < 2 * (P.s * P.v ^ 2) := hα5 ▸ notwo_pa_lt P; have hp13 := Nat.pow_le_pow_left h3mod.2.2.1 5
        have hmul := Nat.mul_div_cancel' (show 3 ∣ P.s * P.v ^ 2 by rw [← pow_one 3, ← hc1]; exact Nat.ordProj_dvd _ _)
        have hb2 : 1 < b ^ 2 := by rw [hT]; obtain ⟨r, _⟩ := hTodd; nlinarith [show 1 < P.s * P.v ^ 2 / 3 by omega]
        by_contra hle; have hb1 : b = 1 := by omega
        rw [hb1] at hb2; omega
      have hkill : ∀ r : ℕ, r.Prime → T = r → False := fun r hrp hTr => by
        rw [hTr] at hT hσb; have hrb : r ∣ b := hrp.dvd_of_dvd_pow (hT ▸ dvd_mul_left r _)
        obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 (((notwo_coprime_sigma hrp (2 * b.factorization r)).symm).dvd_of_dvd_mul_right ((sigma_prime_pow_dvd_sigma_sq hb0.ne' hrp).trans (dvd_of_eq hσb)))
        exact sigma_prime_pow_even_ne_three_pow hrp (Nat.Prime.factorization_pos_of_dvd hrp hb0.ne' hrb) hs
      rcases (by obtain ⟨r, _⟩ := hTodd; omega : T = 1 ∨ T = 5 ∨ T = 7) with rfl | h5 | h7
      · obtain ⟨r, hrp, hrb⟩ := Nat.exists_prime_and_dvd (by omega : b ≠ 1)
        obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).1 ((sigma_prime_pow_dvd_sigma_sq hb0.ne' hrp).trans (dvd_of_eq (by simpa only [mul_one] using hσb)))
        exact sigma_prime_pow_even_ne_three_pow hrp (Nat.Prime.factorization_pos_of_dvd hrp hb0.ne' hrb) hs
      · exact hkill 5 (by norm_num) h5
      · exact hkill 7 (by norm_num) h7
  · have hqS : q ∈ pivotSet P := hS ▸ Finset.mem_singleton_self q; have hqp := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hqS)
    have hqne3 : q ≠ 3 := fun h3 => notwo_three_not_dvd_F0_of_mem_pivotSet P (h3 ▸ hqS) (h3 ▸ hqF0)
    have hnd3 : ¬ q ∣ (P.α + 1) / 2 := fun hd => by rw [hα5, show (5 + 1) / 2 = 3 by decide] at hd; exact hqne3 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).1 hd)
    simpa only [hα5] using notwo_B2_dvd_half_pred_dris hodd hperf P hS hqF0 hnd3

/-! ### Block 3 — Unified `α = 5` sector classification, `M4` (`|S_p| = 1`), and `M5` (`|S_p| = 2`) -/

private theorem alpha_five_sector_data {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hα5 : P.α = 5) (hqS : q ∈ pivotSet P) (hc1 : 1 ≤ (P.s * P.v ^ 2).factorization q) :
    let e := P.m.factorization q; let a := (σ 1 (q ^ (2 * e))).factorization P.p
    let k := σ 1 (q ^ (2 * e)) / P.p ^ a; let c := (P.s * P.v ^ 2).factorization q
    q.Prime ∧ 1 ≤ e ∧ σ 1 (q ^ (2 * e)) = P.p ^ a * k ∧ Odd k ∧ 1 ≤ k ∧
    ((q ∣ (P.p + 1) / 2 ∧ 5 * q ^ c ≤ 3 * P.p ∧ (q ^ c) ^ 2 < k ^ 3 ∧ 5 * q ^ c < k ^ 2) ∨
     (7 ≤ q ∧ q ^ c < P.p ^ 2 ∧ ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 ∧ ((q : ℤ) ^ c) ∣ (P.p : ℤ) ^ 2 - P.p + 1) ∨
     (25 * q ^ c ≤ 31 * P.p ^ 2 ∧ ((q = 3 ∧ c = 1 ∧ 13 ≤ P.p) ∨
        (7 ≤ q ∧ ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 ∧ ((q : ℤ) ^ c) ∣ (P.p : ℤ) ^ 2 + P.p + 1)))) := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hple : P.p ≤ P.p ^ 2 := by nlinarith
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hqm := (Finset.mem_filter.1 hqS).1; have hqp := Nat.prime_of_mem_primeFactors hqm
  have hqodd := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans ((Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)))
  set e := P.m.factorization q; set a := (σ 1 (q ^ (2 * e))).factorization P.p; set k := σ 1 (q ^ (2 * e)) / P.p ^ a; set c := (P.s * P.v ^ 2).factorization q
  have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm)
  have hσq : σ 1 (q ^ (2 * e)) = P.p ^ a * k := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have hk_odd : Odd k := (Nat.odd_mul.1 (hσq ▸ notwo_sigma_pow_even_odd hqp e)).2; have hk1 : 1 ≤ k := kq_pos hqp
  have hc2e : c ≤ 2 * e := (by rw [Nat.factorization_pow, smul_apply, smul_eq_mul] : (P.m ^ 2).factorization q = 2 * e) ▸ (hqp.pow_dvd_iff_le_factorization (pow_pos hmpos 2).ne').1 ((show P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) by show (P.s * P.u * P.v) ^ 2 = _; ring) ▸ (Nat.ordProj_dvd _ _).mul_right _)
  have hM : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 := by
    have hid := notwo_sigma_mul_pred_int hqp (2 * e); rw [hσq] at hid; push_cast at hid
    have hpow : ((q : ℤ) ^ c) ∣ (q : ℤ) ^ (2 * e + 1) := pow_dvd_pow _ (by omega)
    rwa [show (q : ℤ) ^ (2 * e + 1) = (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 by linear_combination -hid] at hpow
  set F₀ := (P.p + 1) / 2; set F₁ := P.p ^ 2 - P.p + 1; set F₂ := P.p ^ 2 + P.p + 1
  have hF0pos : 0 < F₀ := by dsimp only [F₀]; omega
  have hsv : P.s * P.v ^ 2 = F₀ * F₁ * F₂ := h_eq_F0_F1_F2 P hα5
  have hfac_eq : c = F₀.factorization q + F₁.factorization q + F₂.factorization q := by
    dsimp only [c]; rw [hsv, Nat.factorization_mul (mul_ne_zero hF0pos.ne' (Nat.succ_pos _).ne') (Nat.succ_pos _).ne', Nat.factorization_mul hF0pos.ne' (Nat.succ_pos _).ne', add_apply, add_apply]
  have hd0 : q ∣ F₀ → (q : ℤ) ∣ (P.p : ℤ) + 1 := fun hd => by have := Int.natCast_dvd_natCast.2 (show q ∣ P.p + 1 by rw [show P.p + 1 = 2 * F₀ by dsimp only [F₀]; have := P.hp4; omega]; exact hd.mul_left 2); push_cast at this; exact this
  have hd1 : q ∣ F₁ → (q : ℤ) ∣ (P.p : ℤ) ^ 2 - P.p + 1 := fun hd => by have := Int.natCast_dvd_natCast.2 hd; dsimp only [F₁] at this; push_cast [Nat.cast_sub hple] at this; exact this
  have hd2 : q ∣ F₂ → (q : ℤ) ∣ (P.p : ℤ) ^ 2 + P.p + 1 := fun hd => by have := Int.natCast_dvd_natCast.2 hd; dsimp only [F₂] at this; push_cast at this; exact this
  have h01 : q ∣ F₀ → ¬ q ∣ F₁ := fun h0 h1 => by have hq7 := notwo_seven_le_of_dvd_F1 hodd P hqS h1; have h := dvd_sub (hd1 h1) (dvd_mul_of_dvd_left (hd0 h0) ((P.p : ℤ) - 2)); rw [show ((P.p : ℤ) ^ 2 - P.p + 1) - ((P.p : ℤ) + 1) * ((P.p : ℤ) - 2) = 3 by ring] at h; have := Int.le_of_dvd (by decide) h; omega
  have h02 : q ∣ F₀ → ¬ q ∣ F₂ := fun h0 h2 => by have h := dvd_sub (hd2 h2) (dvd_mul_of_dvd_left (hd0 h0) (P.p : ℤ)); rw [show ((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) + 1) * P.p = 1 by ring] at h; have := Int.le_of_dvd (by decide) h; have := hqp.two_le; omega
  have h12 : q ∣ F₁ → ¬ q ∣ F₂ := fun h1 h2 => by have hq7 := notwo_seven_le_of_dvd_F1 hodd P hqS h1; have h := dvd_sub (dvd_mul_of_dvd_right (hd2 h2) 2) (dvd_mul_of_dvd_right (dvd_sub (hd2 h2) (hd1 h1)) ((P.p : ℤ) + 1)); rw [show 2 * ((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) + 1) * (((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) ^ 2 - P.p + 1)) = 2 by ring] at h; have := Int.le_of_dvd (by decide) h; omega
  refine ⟨hqp, he1, hσq, hk_odd, hk1, ?_⟩
  rcases hqp.dvd_mul.1 (hsv ▸ (dvd_pow_self q (by omega : c ≠ 0)).trans (Nat.ordProj_dvd _ _) : q ∣ F₀ * F₁ * F₂) with h01' | hq2
  · rcases hqp.dvd_mul.1 h01' with hq0 | hq1
    · left
      have hcF0 : c = F₀.factorization q := by rw [hfac_eq, Nat.factorization_eq_zero_of_not_dvd (h01 hq0), Nat.factorization_eq_zero_of_not_dvd (h02 hq0)]; omega
      have hqne3 : q ≠ 3 := fun h3 => notwo_three_not_dvd_F0_of_mem_pivotSet P (h3 ▸ hqS) (h3 ▸ hq0)
      have hq5 : 5 ≤ q := by obtain ⟨r, _⟩ := hqodd; have := hqp.two_le; omega
      have hcongr := notwo_congr hqp hc2e hσq (by have h2 := Int.natCast_dvd_natCast.2 (show q ^ c ∣ P.p + 1 by rw [show P.p + 1 = 2 * F₀ by dsimp only [F₀]; have := P.hp4; omega, hcF0]; exact (Nat.ordProj_dvd F₀ q).mul_left 2); push_cast at h2; exact h2)
      have hLj : Even a → k = 1 → 5 ≤ q → False := by rintro ⟨r, hr⟩ hk_1 h5; exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp h5 (odd_two_mul_add_one e) (by omega) (by rw [Nat.add_sub_cancel, hσq, hk_1, mul_one, hr, ← two_mul, mul_comm 2 r, pow_mul])
      have hcase : (notwoJ q c a k ∧ q ^ c = (q - 1) * k + 1) ∨ (¬ notwoJ q c a k ∧ 3 * q ^ c ≤ 4 * k) := (notwo_prime_bound hqp (by omega) hc1 hk1 hcongr.1 hcongr.2 hLj).elim (fun h => Or.inl ⟨h.1, h.1.2.2.symm⟩) (fun h => h.2.elim (fun h3 => (hqne3 h3.1).elim) (fun h5 => Or.inr ⟨h.1, h5.2⟩))
      have hb := notwo_F0_prime_sharp_bounds hqp hq5 hc1 hk1 hk_odd hcase ((Nat.even_or_odd a).elim (Or.inl ∘ hcongr.2) (Or.inr ∘ hcongr.1))
      have hle : q ^ c ≤ F₀ := hcF0 ▸ Nat.le_of_dvd hF0pos (Nat.ordProj_dvd F₀ q); exact ⟨hq0, by dsimp only [F₀] at hle; omega, hb.1, hb.2⟩
    · right; left
      have hcF1 : c = F₁.factorization q := by rw [hfac_eq, Nat.factorization_eq_zero_of_not_dvd fun h0 => h01 h0 hq1, Nat.factorization_eq_zero_of_not_dvd (h12 hq1)]; omega
      have hΦ6 : ((q : ℤ) ^ c) ∣ (P.p : ℤ) ^ 2 - P.p + 1 := by have h := Int.natCast_dvd_natCast.2 (hcF1 ▸ Nat.ordProj_dvd F₁ q); dsimp only [F₁] at h; push_cast [Nat.cast_sub hple] at h; exact h
      have hle : q ^ c ≤ F₁ := hcF1 ▸ Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd F₁ q); exact ⟨notwo_seven_le_of_dvd_F1 hodd P hqS hq1, lt_of_le_of_lt hle (by dsimp only [F₁]; omega), hM, hΦ6⟩
  · right; right
    have hcF2 : c = F₂.factorization q := by rw [hfac_eq, Nat.factorization_eq_zero_of_not_dvd fun h0 => h02 h0 hq2, Nat.factorization_eq_zero_of_not_dvd fun h1 => h12 h1 hq2]; omega
    have hle : q ^ c ≤ F₂ := hcF2 ▸ Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd F₂ q)
    refine ⟨le_trans (Nat.mul_le_mul_left 25 hle) (by dsimp only [F₂]; nlinarith), ?_⟩
    by_cases hq3 : q = 3
    · left; subst hq3; have h3m := notwo_three_mem_pivotSet_mod_twelve P hqS; exact ⟨rfl, hcF2 ▸ h3m.2.2.2, h3m.2.2.1⟩
    · right
      have hne5 : q ≠ 5 := by rintro rfl; set r := P.p % 5; obtain ⟨t, ht⟩ : ∃ t, P.p = 5 * t + r := ⟨P.p / 5, by omega⟩; have hF2m : F₂ = 5 * (5 * t ^ 2 + 2 * t * r + t) + (r ^ 2 + r + 1) := by dsimp only [F₂]; rw [ht]; ring
                              have h5d : 5 ∣ F₂ := hq2; rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) with h | h | h | h | h <;> (rw [h] at hF2m; omega)
      have hΦ3 : ((q : ℤ) ^ c) ∣ (P.p : ℤ) ^ 2 + P.p + 1 := by have h := Int.natCast_dvd_natCast.2 (hcF2 ▸ Nat.ordProj_dvd F₂ q); dsimp only [F₂] at h; push_cast at h; exact h
      exact ⟨by obtain ⟨r, _⟩ := hqodd; have := hqp.two_le; omega, hM, hΦ3⟩

private theorem p10_four_imp_M4 {p m c : ℕ} (hp13 : 13 ≤ p) (h10 : p ^ 10 < 4 * m ^ 2) :
    p ^ 29 < 40 * m ^ 6 ∧ p ^ 19 < 5 * m ^ 4 ∧ (c = 1 → p ^ 10 < 4 * m ^ 2) :=
  ⟨Nat.lt_of_mul_lt_mul_left (a := 13) (calc 13 * p ^ 29 ≤ p * p ^ 29 := Nat.mul_le_mul_right _ hp13
      _ = (p ^ 10) ^ 3 := by ring
      _ < (4 * m ^ 2) ^ 3 := Nat.pow_lt_pow_left h10 (by decide)
      _ ≤ 13 * (40 * m ^ 6) := by rw [show (4 * m ^ 2) ^ 3 = 64 * m ^ 6 by ring, show 13 * (40 * m ^ 6) = 520 * m ^ 6 by ring]; omega),
   Nat.lt_of_mul_lt_mul_left (a := 13) (calc 13 * p ^ 19 ≤ p * p ^ 19 := Nat.mul_le_mul_right _ hp13
      _ = (p ^ 10) ^ 2 := by ring
      _ < (4 * m ^ 2) ^ 2 := Nat.pow_lt_pow_left h10 (by decide)
      _ ≤ 13 * (5 * m ^ 4) := by rw [show (4 * m ^ 2) ^ 2 = 16 * m ^ 4 by ring, show 13 * (5 * m ^ 4) = 65 * m ^ 4 by ring]; omega), fun _ => h10⟩

/-- **M4 (Sharp single-pivot record at `α = 5`)**:
`P.p ^ 29 < 40 * P.m ^ 6 ∧ P.p ^ 19 < 5 * P.m ^ 4 ∧ ((P.s * P.v ^ 2).factorization q = 1 → P.p ^ 10 < 4 * P.m ^ 2)`. -/
theorem notwo_B2_alpha_five_sharp {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) {q : ℕ} (hS : pivotSet P = {q}) :
    P.p ^ 29 < 40 * P.m ^ 6 ∧ P.p ^ 19 < 5 * P.m ^ 4 ∧ ((P.s * P.v ^ 2).factorization q = 1 → P.p ^ 10 < 4 * P.m ^ 2) := by
  have hp := P.hp_prime; set c := (P.s * P.v ^ 2).factorization q
  have hDris : P.p ^ 5 < P.m → P.p ^ 29 < 40 * P.m ^ 6 ∧ P.p ^ 19 < 5 * P.m ^ 4 ∧ (c = 1 → P.p ^ 10 < 4 * P.m ^ 2) := fun h => by
    have h2 : P.p ^ 10 < P.m ^ 2 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    have h4 : P.p ^ 20 < P.m ^ 4 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)
    have h6 : P.p ^ 30 < P.m ^ 6 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left h (by decide : 6 ≠ 0)
    have := Nat.pow_le_pow_right hp.pos (by decide : 29 ≤ 30); have := Nat.pow_le_pow_right hp.pos (by decide : 19 ≤ 20); exact ⟨by omega, by omega, fun _ => by omega⟩
  by_cases h3F0 : q = 3 ∨ q ∣ (P.p + 1) / 2
  · exact hDris (notwo_B2_alpha_five_three_or_F0_dris hodd hperf P hα5 hS h3F0)
  · by_cases hbig : P.p + 2 ≤ q
    · exact hDris (by simpa only [hα5] using notwo_B2_large_q_dris hodd hperf P (by omega) hS hbig)
    · by_cases hc0 : c = 0
      · have hqp := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ (hS ▸ Finset.mem_singleton_self q))
        have hH1 : pivotH P = 1 := by rw [pivotH, hS, Finset.prod_singleton, Nat.padicValNat_def, ← Nat.factorization_def _ hqp]; change q ^ c = 1; rw [hc0, pow_zero]
        exact hDris (by simpa only [hα5] using notwo_A3 hodd hperf P (by omega) hH1)
      · obtain ⟨_, T, hqp, hqodd, hqne, _, ha_eq, hσq, hKodd, hK1, _, _, _, _, _, hKTle, _, hI, hB1⟩ := single_pivot_data hodd P hS
        set e := P.m.factorization q; set K := σ 1 (q ^ (2 * e)) / P.p ^ P.α; have hc1 : 1 ≤ c := by omega
        obtain ⟨_, _, _, _, _, hsec⟩ := alpha_five_sector_data hodd P hα5 (hS ▸ Finset.mem_singleton_self q) hc1
        have hbase : (q - 1) * K ^ 2 * P.p ^ 10 < 2 * q * q ^ c * P.m ^ 2 := by rw [hα5] at hI; calc (q - 1) * K ^ 2 * P.p ^ 10 = (q - 1) * (K * K) * (P.p ^ 5) ^ 2 := by ring
          _ ≤ (q - 1) * (K * T) * (P.p ^ 5) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K hKTle))
          _ < 2 * q * q ^ c * P.m ^ 2 := hI
        have hres : 7 ≤ q ∧ q ^ c < K ^ 3 ∧ (c = 2 → q < K) ∧ (c = 1 → q ≤ K ^ 2 + K + 1) := by
          rcases hsec with ⟨hq0, _⟩ | ⟨hq7, _, hM, hΦ6⟩ | ⟨_, ⟨rfl, _⟩ | ⟨hq7, hM, hΦ3⟩⟩
          · exact (h3F0 (Or.inr hq0)).elim
          · have hM' : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * K) * (P.p : ℤ) ^ P.α + 1 := by dsimp only [K]; rwa [← ha_eq]
            have hd := ((notwo_cyclotomic_resultant hM').1 hΦ6).2.2.1 (by rw [hα5]; right; decide)
            have h7k : ∀ h7 : q = 7, K ≠ 3 ∧ K ≠ 5 := fun h7 => notwo_seven_k_ne_three_and_five hp P.hp4 (h7 ▸ hσq)
            refine ⟨hq7, notwo_quad_plus_cube_bound hqp (by omega) hc1 hK1 hKodd hd (fun ⟨h7, h3⟩ => (h7k h7).1 h3) (fun ⟨h7, h5, _⟩ => (h7k h7).2 h5), fun hc2 => ?_, fun hc1' => ?_⟩
            · rw [hc2] at hd; rcases (notwo_quad_sq_dvd_lt (by omega) hqodd hK1 hKodd).2 hd with hlt | ⟨h7, h3 | h5⟩
              · exact hlt
              · exact ((h7k h7).1 h3).elim
              · exact ((h7k h7).2 h5).elim
            · rw [hc1', pow_one] at hd; have hqd : (q : ℤ) ∣ (K : ℤ) ^ 2 - K + 1 := by rw [show (K : ℤ) ^ 2 - K + 1 = ((((q : ℤ) - 1) * K) ^ 2 + ((q : ℤ) - 1) * K + 1) - (q : ℤ) * ((q - 2) * K ^ 2 + K) by ring]; exact dvd_sub hd (dvd_mul_right _ _)
              have hle := Int.le_of_dvd (by nlinarith : (0 : ℤ) < (K : ℤ) ^ 2 - K + 1) hqd; exact_mod_cast (by linarith : (q : ℤ) ≤ (K : ℤ) ^ 2 + K + 1)
          · exact (h3F0 (Or.inl rfl)).elim
          · have hM' : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * K) * (P.p : ℤ) ^ P.α + 1 := by dsimp only [K]; rwa [← ha_eq]
            have hd := ((notwo_cyclotomic_resultant hM').2 hΦ3).2 (by rw [hα5]; right; decide)
            refine ⟨hq7, notwo_quad_minus_cube_bound hqp (by omega) hc1 hK1 hKodd hd, fun hc2 => (notwo_quad_sq_dvd_lt (by omega) hqodd hK1 hKodd).1 (hc2 ▸ hd), fun hc1' => ?_⟩
            rw [hc1', pow_one] at hd; have hqd : (q : ℤ) ∣ (K : ℤ) ^ 2 + K + 1 := by rw [show (K : ℤ) ^ 2 + K + 1 = ((((q : ℤ) - 1) * K) ^ 2 - ((q : ℤ) - 1) * K + 1) - (q : ℤ) * ((q - 2) * K ^ 2 - K) by ring]; exact dvd_sub hd (dvd_mul_right _ _)
            exact_mod_cast Int.le_of_dvd (by positivity) hqd
        obtain ⟨hq7, hqck3, hc2lt, hc1le⟩ := hres
        have hp13 : 13 ≤ P.p := by have hqlt : q < P.p := by obtain ⟨r, _⟩ := hqodd; have := P.hp4; omega
                                   rcases (by have := P.hp4; omega : P.p = 9 ∨ 13 ≤ P.p) with h9 | h13
                                   · exfalso; rw [h9] at hp; norm_num at hp
                                   · exact h13
        by_cases hc1' : c = 1
        · have hqle := hc1le hc1'
          have h2q2 : 2 * q ^ 2 ≤ 4 * (q - 1) * K ^ 2 := by
            rcases (by obtain ⟨r, _⟩ := hKodd; omega : K = 1 ∨ K = 3 ∨ 5 ≤ K) with hKeq1 | hK3 | hK5
            · rw [hKeq1] at hqle; omega
            · rw [hK3] at hqle ⊢; have : q ^ 2 ≤ 13 * q := by nlinarith
              omega
            · exact Nat.le_of_mul_le_mul_left (calc 75 * (2 * q ^ 2) = (6 * q) * (25 * q) := by ring
                _ ≤ (7 * (q - 1)) * (31 * K ^ 2) := Nat.mul_le_mul (by omega) (by nlinarith)
                _ = 217 * ((q - 1) * K ^ 2) := by ring
                _ ≤ 75 * (4 * (q - 1) * K ^ 2) := by rw [show 75 * (4 * (q - 1) * K ^ 2) = 300 * ((q - 1) * K ^ 2) by ring]; exact Nat.mul_le_mul_right _ (by decide)) (by decide : 0 < 75)
          exact p10_four_imp_M4 hp13 (Nat.lt_of_mul_lt_mul_left (a := (q - 1) * K ^ 2) (by rw [hc1', pow_one] at hbase; calc (q - 1) * K ^ 2 * P.p ^ 10 < (2 * q ^ 2) * P.m ^ 2 := by simpa only [show 2 * q * q = 2 * q ^ 2 by ring] using hbase
            _ ≤ (4 * (q - 1) * K ^ 2) * P.m ^ 2 := Nat.mul_le_mul_right _ h2q2
            _ = (q - 1) * K ^ 2 * (4 * P.m ^ 2) := by ring))
        · by_cases hgt : 2 * P.p < q ^ c
          · have hqltK : q < K := (by omega : c = 2 ∨ 3 ≤ c).elim hc2lt (fun hc3 => lt_of_pow_lt_pow_nat (k := 3) (lt_of_le_of_lt (Nat.pow_le_pow_right hqp.pos hc3) hqck3))
            have hqcle : q ^ c ≤ (q - 1) * K + P.p := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.1 (by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; exact hB1))
            exact p10_four_imp_M4 hp13 (Nat.lt_of_mul_lt_mul_left (a := (q - 1) * K * q) (calc (q - 1) * K * q * P.p ^ 10 ≤ (q - 1) * K ^ 2 * P.p ^ 10 := by rw [show (q - 1) * K * q = (q - 1) * (K * q) by ring, show (q - 1) * K ^ 2 = (q - 1) * (K * K) by ring]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left K hqltK.le))
              _ < 2 * q * q ^ c * P.m ^ 2 := hbase
              _ ≤ 2 * q * (2 * ((q - 1) * K)) * P.m ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
              _ = (q - 1) * K * q * (4 * P.m ^ 2) := by ring))
          · have hqcle : q ^ c ≤ 2 * P.p := by omega
            have hqc2_lt : (q ^ c) ^ 2 < K ^ 6 := by simpa only [← pow_mul] using Nat.pow_lt_pow_left hqck3 (by decide : 2 ≠ 0)
            have h216 : 216 * q ^ 3 ≤ 343 * (q - 1) ^ 3 := by simpa only [mul_pow, show (6 : ℕ) ^ 3 = 216 by norm_num, show (7 : ℕ) ^ 3 = 343 by norm_num] using Nat.pow_le_pow_left (show 6 * q ≤ 7 * (q - 1) by omega) 3
            have hp29 : P.p ^ 29 < 40 * P.m ^ 6 := Nat.lt_of_mul_lt_mul_left (a := 216 * (q - 1) ^ 3 * (q ^ c) ^ 2 * P.p) (calc
              (216 * (q - 1) ^ 3 * (q ^ c) ^ 2 * P.p) * P.p ^ 29 = (216 * (q - 1) ^ 3 * P.p ^ 30) * (q ^ c) ^ 2 := by ring
              _ ≤ (216 * (q - 1) ^ 3 * P.p ^ 30) * K ^ 6 := Nat.mul_le_mul_left _ hqc2_lt.le
              _ = 216 * ((q - 1) * K ^ 2 * P.p ^ 10) ^ 3 := by ring
              _ < 216 * (2 * q * q ^ c * P.m ^ 2) ^ 3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbase (by decide : 3 ≠ 0)) (by decide)
              _ = (8 * (216 * q ^ 3)) * ((q ^ c) ^ 2 * q ^ c * P.m ^ 6) := by ring
              _ ≤ (8 * (343 * (q - 1) ^ 3)) * ((q ^ c) ^ 2 * (2 * P.p) * P.m ^ 6) := Nat.mul_le_mul (Nat.mul_le_mul_left 8 h216) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hqcle))
              _ = (16 * 343) * ((q - 1) ^ 3 * (q ^ c) ^ 2 * P.p * P.m ^ 6) := by ring
              _ ≤ (216 * 40) * ((q - 1) ^ 3 * (q ^ c) ^ 2 * P.p * P.m ^ 6) := Nat.mul_le_mul_right _ (by norm_num)
              _ = (216 * (q - 1) ^ 3 * (q ^ c) ^ 2 * P.p) * (40 * P.m ^ 6) := by ring)
            have hp19 : P.p ^ 19 < 5 * P.m ^ 4 := lt_of_pow_lt_pow_nat (k := 3) (Nat.lt_of_mul_lt_mul_left (a := 13) (calc
              13 * (P.p ^ 19) ^ 3 ≤ P.p * (P.p ^ 19) ^ 3 := Nat.mul_le_mul_right _ hp13
              _ = (P.p ^ 29) ^ 2 := by ring
              _ < (40 * P.m ^ 6) ^ 2 := Nat.pow_lt_pow_left hp29 (by decide)
              _ = 1600 * P.m ^ 12 := by ring
              _ ≤ 1625 * P.m ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
              _ = 13 * (5 * P.m ^ 4) ^ 3 := by ring))
            exact ⟨hp29, hp19, fun h => (hc1' h).elim⟩

private theorem linear_dvd_five_lt_sq {q c k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k) (hk_odd : Odd k)
    (hdvd : ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k - 1 ∨ (2 ≤ k ∧ ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k + 1)) : 5 * q ^ c < k ^ 2 := by
  rcases hdvd with hm | ⟨hk2, hp⟩
  · rcases notwo_prime_bound (a := 1) hq (by omega) hc hk (fun _ => hm) (fun he => absurd he (by decide)) (fun he => absurd he (by decide)) with ⟨hJ, _⟩ | ⟨hnJ, ⟨_, _⟩ | ⟨_, hle⟩⟩
    · exact absurd hJ.1 (by decide)
    · omega
    · exact (notwo_F0_prime_sharp_bounds hq hq5 hc hk hk_odd (Or.inr ⟨hnJ, hle⟩) (Or.inr hm)).2
  · have hcase : (notwoJ q c 2 k ∧ q ^ c = (q - 1) * k + 1) ∨ (¬ notwoJ q c 2 k ∧ 3 * q ^ c ≤ 4 * k) := (notwo_prime_bound (a := 2) hq (by omega) hc hk (fun ho => absurd ho (by decide)) (fun _ => hp) (fun _ hk1 _ => by omega)).elim (fun h => Or.inl ⟨h.1, h.1.2.2.symm⟩) (fun h => h.2.elim (fun _ => by omega) (fun h5 => Or.inr ⟨h.1, h5.2⟩))
    exact (notwo_F0_prime_sharp_bounds hq hq5 hc hk hk_odd hcase (Or.inl hp)).2

private theorem pivot_slot_lemma_A {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5) (hqS : q ∈ pivotSet P)
    (ha : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 1 ∨ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 3) :
    25 * (q ^ (P.s * P.v ^ 2).factorization q) ^ 2 ≤ 31 * P.p ^ 2 * (σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ^ 2 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hqm := (Finset.mem_filter.1 hqS).1; have hqp := Nat.prime_of_mem_primeFactors hqm
  set e := P.m.factorization q; set a := (σ 1 (q ^ (2 * e))).factorization P.p; set k := σ 1 (q ^ (2 * e)) / P.p ^ a; set c := (P.s * P.v ^ 2).factorization q; set h := q ^ c
  have hk1 : 1 ≤ k := kq_pos hqp; change 25 * h ^ 2 ≤ 31 * P.p ^ 2 * k ^ 2
  rcases ha with ha1 | ha3
  · have he1 : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm)
    have hc2e : c ≤ 2 * e := (by rw [Nat.factorization_pow, smul_apply, smul_eq_mul] : (P.m ^ 2).factorization q = 2 * e) ▸ (hqp.pow_dvd_iff_le_factorization (pow_pos hmpos 2).ne').1 ((show P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) by show (P.s * P.u * P.v) ^ 2 = _; ring) ▸ (Nat.ordProj_dvd _ _).mul_right _)
    have hσq : σ 1 (q ^ (2 * e)) = P.p * k := by have := (Nat.mul_div_cancel' (Nat.ordProj_dvd (σ 1 (q ^ (2 * e))) P.p)).symm; change σ 1 (q ^ (2 * e)) = P.p ^ a * k at this; rwa [ha1, pow_one] at this
    have hhlt : h < P.p * k := by have h1 := notwo_sigma_pow_succ hqp (2 * e - 1); rw [show 2 * e - 1 + 1 = 2 * e by omega, hσq] at h1; have := Nat.pow_le_pow_right hqp.pos hc2e; have := notwo_sigma_pos hqp (2 * e - 1); omega
    have hsq := Nat.pow_le_pow_left hhlt.le 2; rw [mul_pow] at hsq; nlinarith
  · by_cases hc0 : c = 0
    · have : h = 1 := by dsimp only [h]; rw [hc0, pow_zero]
      rw [this]; nlinarith [Nat.one_le_pow 2 k hk1]
    · obtain ⟨_, he1, hσq, hk_odd, _, hsec⟩ := alpha_five_sector_data hodd P hα5 hqS (by omega); change σ 1 (q ^ (2 * e)) = P.p ^ a * k at hσq; change Odd k at hk_odd
      rcases hsec with ⟨_, h5h, _, h5k2⟩ | ⟨hq7, hhlt, hM, hΦ6⟩ | ⟨h25h, ⟨rfl, hc1, hp13⟩ | ⟨hq7, hM, hΦ3⟩⟩
      · change 5 * h ≤ 3 * P.p at h5h; change 5 * h < k ^ 2 at h5k2
        calc 25 * h ^ 2 = (5 * h) * (5 * h) := by ring
          _ ≤ (3 * P.p) * k ^ 2 := Nat.mul_le_mul h5h h5k2.le
          _ ≤ (31 * P.p ^ 2) * k ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      · change h < P.p ^ 2 at hhlt; change ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 at hM
        have h5k2 := linear_dvd_five_lt_sq hqp (by omega) (by omega) hk1 hk_odd (Or.inl (((notwo_cyclotomic_resultant hM).1 hΦ6).2.1 (by rw [ha3])))
        have : h ^ 2 < P.p ^ 2 * k ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' hhlt (by omega)
        nlinarith
      · have : h = 3 := by dsimp only [h, c]; rw [hc1, pow_one]
        rw [this]; nlinarith [Nat.one_le_pow 2 k hk1]
      · change 25 * h ≤ 31 * P.p ^ 2 at h25h; change ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 at hM
        have hpd := ((notwo_cyclotomic_resultant hM).2 hΦ3).1 (by rw [ha3])
        by_cases hk_1 : k = 1
        · have hc1 : c = 1 := by have hle := Int.le_of_dvd (by omega : (0 : ℤ) < q) (by simpa only [hk_1, Nat.cast_one, mul_one, sub_add_cancel] using hpd : ((q : ℤ) ^ c) ∣ q); by_contra hne; have : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ c := pow_le_pow_right₀ (by omega) (by omega); nlinarith
          have hσ3 : σ 1 (q ^ (2 * e)) = P.p ^ 3 := by rwa [ha3, hk_1, mul_one] at hσq
          have he2 : 2 ≤ e := by by_contra hlt; have heq : e = 1 := by omega
                                 rw [heq, mul_one, sigma_one_apply_prime_pow hqp, show ∑ i ∈ Finset.range 3, q ^ i = q ^ 2 + q + 1 by simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring] at hσ3; exact notwo_phi3_prime_ne_cube hqp hp5 hσ3
          have hq4 : q ^ 4 < P.p ^ 3 := by have h1 := notwo_sigma_pow_succ hqp (2 * e - 1); rw [show 2 * e - 1 + 1 = 2 * e by omega, hσ3] at h1; have := Nat.pow_le_pow_right hqp.pos (by omega : 4 ≤ 2 * e); have := notwo_sigma_pos hqp (2 * e - 1); omega
          have hhlt : h < P.p := lt_of_pow_lt_pow_nat (k := 4) (by dsimp only [h]; rw [hc1, pow_one]; exact lt_of_lt_of_le hq4 (Nat.pow_le_pow_right (by omega) (by decide)))
          have hsq := Nat.pow_le_pow_left hhlt.le 2; rw [hk_1]; nlinarith
        · have h5k2 := linear_dvd_five_lt_sq hqp (by omega) (by omega) hk1 hk_odd (Or.inr ⟨by omega, hpd⟩)
          calc 25 * h ^ 2 = (25 * h) * h := by ring
            _ ≤ (31 * P.p ^ 2) * k ^ 2 := Nat.mul_le_mul h25h (by omega)

private theorem pivot_slot_lemma_B {n q : ℕ} (hodd : Odd n) (P : OddPerfectParams n) (hα5 : P.α = 5) (hqS : q ∈ pivotSet P)
    (ha : (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 2 ∨ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = 4) :
    625 * (q ^ (P.s * P.v ^ 2).factorization q) ^ 3 ≤ 961 * P.p ^ 4 * (σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ^ 3 := by
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hqp := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hqS)
  set e := P.m.factorization q; set a := (σ 1 (q ^ (2 * e))).factorization P.p; set k := σ 1 (q ^ (2 * e)) / P.p ^ a; set c := (P.s * P.v ^ 2).factorization q; set h := q ^ c
  have hk1 : 1 ≤ k := kq_pos hqp; change 625 * h ^ 3 ≤ 961 * P.p ^ 4 * k ^ 3
  by_cases hc0 : c = 0
  · have : h = 1 := by dsimp only [h]; rw [hc0, pow_zero]
    rw [this]; have := le_trans (by norm_num : 625 ≤ 5 ^ 4) (Nat.pow_le_pow_left hp5 4); have := Nat.one_le_pow 3 k hk1; nlinarith
  · obtain ⟨_, _, _, hk_odd, _, hsec⟩ := alpha_five_sector_data hodd P hα5 hqS (by omega); change Odd k at hk_odd
    rcases hsec with ⟨_, h5h, hh2k3, _⟩ | ⟨hq7, hhlt, hM, hΦ6⟩ | ⟨h25h, ⟨rfl, hc1, _⟩ | ⟨hq7, hM, hΦ3⟩⟩
    · change 5 * h ≤ 3 * P.p at h5h; change h ^ 2 < k ^ 3 at hh2k3
      have h5c : 5 * h ^ 3 ≤ 3 * P.p * k ^ 3 := by rw [show 5 * h ^ 3 = (5 * h) * h ^ 2 by ring]; exact Nat.mul_le_mul h5h hh2k3.le
      have hp3 : 125 ≤ P.p ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hp5 3)
      calc 625 * h ^ 3 = 125 * (5 * h ^ 3) := by ring
        _ ≤ (375 * P.p) * k ^ 3 := by simpa only [show (375 * P.p) * k ^ 3 = 125 * (3 * P.p * k ^ 3) by ring] using Nat.mul_le_mul_left 125 h5c
        _ ≤ (961 * P.p ^ 4) * k ^ 3 := Nat.mul_le_mul_right _ (by rw [show 961 * P.p ^ 4 = (961 * P.p ^ 3) * P.p by ring]; nlinarith)
    · change h < P.p ^ 2 at hhlt; change ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 at hM
      have hk3 := notwo_quad_minus_cube_bound hqp (by omega) (by omega) hk1 hk_odd (((notwo_cyclotomic_resultant hM).1 hΦ6).2.2.2 (by rcases ha with h2 | h4 <;> [left; right] <;> omega))
      have hcube : h ^ 3 ≤ P.p ^ 4 * k ^ 3 := by rw [show h ^ 3 = h ^ 2 * h by ring, show P.p ^ 4 = (P.p ^ 2) ^ 2 by ring]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hhlt.le 2) hk3.le
      calc 625 * h ^ 3 ≤ 625 * (P.p ^ 4 * k ^ 3) := Nat.mul_le_mul_left 625 hcube
        _ ≤ 961 * P.p ^ 4 * k ^ 3 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    · have : h = 3 := by dsimp only [h, c]; rw [hc1, pow_one]
      rw [this]; have := le_trans (by norm_num : 625 ≤ 5 ^ 4) (Nat.pow_le_pow_left hp5 4); have := Nat.one_le_pow 3 k hk1; nlinarith
    · change 25 * h ≤ 31 * P.p ^ 2 at h25h; change ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 at hM
      have hk3 := notwo_quad_minus_cube_bound hqp (by omega) (by omega) hk1 hk_odd (((notwo_cyclotomic_resultant hM).2 hΦ3).2 (by rcases ha with h2 | h4 <;> [right; left] <;> omega))
      calc 625 * h ^ 3 = (25 * h) ^ 2 * h := by ring
        _ ≤ (31 * P.p ^ 2) ^ 2 * k ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left h25h 2) hk3.le
        _ = 961 * P.p ^ 4 * k ^ 3 := by ring

/-- **M5 (Two-pivot record at `α = 5`, without `K ∣ T`)**:
`P.α = 5 → (pivotSet P).card = 2 → P.p ^ 23 < 136 * P.m ^ 6 ∧ P.p ^ 15 < 16 * P.m ^ 4`. -/
theorem notwo_C2_two_pivots_alpha_five {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) (hcard : (pivotSet P).card = 2) :
    P.p ^ 23 < 136 * P.m ^ 6 ∧ P.p ^ 15 < 16 * P.m ^ 4 := by
  classical
  have _ := hperf; have hp := P.hp_prime; have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hSpr : ∀ q ∈ pivotSet P, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)
  set a := fun q => (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p; set k := fun q => σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ a q
  set h := fun q => q ^ (P.s * P.v ^ 2).factorization q; set H := ∏ q ∈ pivotSet P, h q
  obtain ⟨w, _, hHw, hwS⟩ := notwo_split_part (pivotSet P) hSpr (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
  obtain ⟨K, T, hKTodd, hsum_a, hKprod, hA2⟩ := notwo_pivot_factorization hodd P H w hHw hwS fun r hr hrd => by
    obtain ⟨q, hqS, hrq⟩ := hr.prime.exists_mem_finset_dvd hrd; exact ((Nat.prime_dvd_prime_iff_eq hr (hSpr q hqS)).1 (hr.dvd_of_dvd_pow hrq)) ▸ hqS
  have hT1 : 1 ≤ T := by obtain ⟨t', _⟩ := (Nat.odd_mul.1 hKTodd).2; omega
  have hA2' : K * P.p ^ 10 < 4 * H * P.m ^ 2 := by rw [hα5] at hA2; calc K * P.p ^ 10 = K * 1 * (P.p ^ 5) ^ 2 := by ring
    _ ≤ K * T * (P.p ^ 5) ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K hT1)
    _ < 4 * H * P.m ^ 2 := hA2
  obtain ⟨x, y, hxy, hSp_eq⟩ := Finset.card_eq_two.1 hcard
  have hxS : x ∈ pivotSet P := hSp_eq ▸ Finset.mem_insert_self x {y}; have hyS : y ∈ pivotSet P := hSp_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  have hax1 : 1 ≤ a x := Nat.Prime.factorization_pos_of_dvd hp (notwo_sigma_pos (hSpr x hxS) _).ne' (Finset.mem_filter.1 hxS).2
  have hay1 : 1 ≤ a y := Nat.Prime.factorization_pos_of_dvd hp (notwo_sigma_pos (hSpr y hyS) _).ne' (Finset.mem_filter.1 hyS).2
  have hsum_xy : a x + a y = 5 := by change ∑ q ∈ pivotSet P, a q = P.α at hsum_a; rwa [hSp_eq, Finset.sum_pair hxy, hα5] at hsum_a
  obtain ⟨q₁, q₂, hqne, hSp_pair, ha1, ha2⟩ : ∃ q₁ q₂ : ℕ, q₁ ≠ q₂ ∧ pivotSet P = {q₁, q₂} ∧ (a q₁ = 1 ∨ a q₁ = 3) ∧ (a q₂ = 2 ∨ a q₂ = 4) := by
    rcases (by omega : ((a x = 1 ∨ a x = 3) ∧ (a y = 2 ∨ a y = 4)) ∨ ((a y = 1 ∨ a y = 3) ∧ (a x = 2 ∨ a x = 4))) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, hxy, hSp_eq, h1, h2⟩
    · exact ⟨y, x, hxy.symm, by rw [hSp_eq, Finset.pair_comm], h1, h2⟩
  have hA : 25 * (h q₁) ^ 2 ≤ 31 * P.p ^ 2 * (k q₁) ^ 2 := pivot_slot_lemma_A hodd P hα5 (hSp_pair ▸ Finset.mem_insert_self q₁ {q₂}) ha1
  have hB : 625 * (h q₂) ^ 3 ≤ 961 * P.p ^ 4 * (k q₂) ^ 3 := pivot_slot_lemma_B hodd P hα5 (hSp_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q₂)) ha2
  rw [show H = h q₁ * h q₂ by dsimp only [H]; rw [hSp_pair, Finset.prod_pair hqne], show K = k q₁ * k q₂ by rw [hKprod]; change ∏ q ∈ pivotSet P, k q = _; rw [hSp_pair, Finset.prod_pair hqne]] at hA2'
  have hA3 : 25 ^ 3 * (h q₁) ^ 6 ≤ 31 ^ 3 * P.p ^ 6 * (k q₁) ^ 6 := calc 25 ^ 3 * (h q₁) ^ 6 = (25 * (h q₁) ^ 2) ^ 3 := by ring
    _ ≤ (31 * P.p ^ 2 * (k q₁) ^ 2) ^ 3 := Nat.pow_le_pow_left hA 3
    _ = 31 ^ 3 * P.p ^ 6 * (k q₁) ^ 6 := by ring
  have hB2 : 25 ^ 4 * (h q₂) ^ 6 ≤ 31 ^ 4 * P.p ^ 8 * (k q₂) ^ 6 := calc 25 ^ 4 * (h q₂) ^ 6 = (625 * (h q₂) ^ 3) ^ 2 := by ring
    _ ≤ (961 * P.p ^ 4 * (k q₂) ^ 3) ^ 2 := Nat.pow_le_pow_left hB 2
    _ = 31 ^ 4 * P.p ^ 8 * (k q₂) ^ 6 := by ring
  have hp23 : P.p ^ 23 < 136 * P.m ^ 6 := lt_of_pow_lt_pow_nat (k := 2) (Nat.lt_of_mul_lt_mul_left (a := 25 ^ 7 * (k q₁) ^ 6 * (k q₂) ^ 6 * P.p ^ 14) (calc
    (25 ^ 7 * (k q₁) ^ 6 * (k q₂) ^ 6 * P.p ^ 14) * (P.p ^ 23) ^ 2 = 25 ^ 7 * (k q₁ * k q₂ * P.p ^ 10) ^ 6 := by ring
    _ < 4096 * P.m ^ 12 * ((25 ^ 3 * (h q₁) ^ 6) * (25 ^ 4 * (h q₂) ^ 6)) := by simpa only [show 4096 * P.m ^ 12 * ((25 ^ 3 * (h q₁) ^ 6) * (25 ^ 4 * (h q₂) ^ 6)) = 25 ^ 7 * (4 * (h q₁ * h q₂) * P.m ^ 2) ^ 6 by ring] using Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hA2' (by decide : 6 ≠ 0)) (by norm_num : 0 < 25 ^ 7)
    _ ≤ 4096 * P.m ^ 12 * ((31 ^ 3 * P.p ^ 6 * (k q₁) ^ 6) * (31 ^ 4 * P.p ^ 8 * (k q₂) ^ 6)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hA3 hB2)
    _ = (4096 * 31 ^ 7) * ((k q₁) ^ 6 * (k q₂) ^ 6 * P.p ^ 14 * P.m ^ 12) := by ring
    _ ≤ (25 ^ 7 * 136 ^ 2) * ((k q₁) ^ 6 * (k q₂) ^ 6 * P.p ^ 14 * P.m ^ 12) := Nat.mul_le_mul_right _ (by norm_num)
    _ = (25 ^ 7 * (k q₁) ^ 6 * (k q₂) ^ 6 * P.p ^ 14) * (136 * P.m ^ 6) ^ 2 := by ring))
  exact ⟨hp23, lt_of_pow_lt_pow_nat (k := 3) (Nat.lt_of_mul_lt_mul_left (a := 5) (calc
    5 * (P.p ^ 15) ^ 3 ≤ P.p * (P.p ^ 15) ^ 3 := Nat.mul_le_mul_right _ hp5
    _ = (P.p ^ 23) ^ 2 := by ring
    _ < (136 * P.m ^ 6) ^ 2 := Nat.pow_lt_pow_left hp23 (by decide)
    _ = 136 ^ 2 * P.m ^ 12 := by ring
    _ ≤ (5 * 16 ^ 3) * P.m ^ 12 := Nat.mul_le_mul_right _ (by norm_num)
    _ = 5 * (16 * P.m ^ 4) ^ 3 := by ring))⟩

/-! ### Block 4 — Anti-spoof filter (`descartesSpoof`) -/

/-- **Anti-spoof filter (`descartesSpoof`)**: certifies that Descartes' spoof `22021 · 3003²`
violates Dris (`3003 < 22021`) and both `M4`/`M5` bounds while escaping via `¬ Prime 22021`. -/
theorem descartesSpoof_dris_single_two_pivot_filter :
    IsSpoofPerfect descartesSpoof ∧ (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
    7 ∣ (22021 + 1) / 2 ∧ 7 ∣ 3003 ∧ 3003 < 22021 ∧ 40 * 3003 ^ 6 < 22021 ^ 29 ∧ 5 * 3003 ^ 4 < 22021 ^ 19 ∧
    136 * 3003 ^ 6 < 22021 ^ 23 ∧ 16 * 3003 ^ 4 < 22021 ^ 15 ∧ 22021 = 19 ^ 2 * 61 ∧ ¬ Nat.Prime 22021 := by
  have hval : (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 := by unfold descartesSpoof spoofValue; norm_num
  have hlt : 3003 < 22021 := by decide
  have h6 : 136 * 3003 ^ 6 < 22021 ^ 7 := calc 136 * 3003 ^ 6 < 22021 * 3003 ^ 6 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ < 22021 * 22021 ^ 6 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) (by decide)
    _ = 22021 ^ 7 := by ring
  have h4 : 16 * 3003 ^ 4 < 22021 ^ 5 := calc 16 * 3003 ^ 4 < 22021 * 3003 ^ 4 := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ < 22021 * 22021 ^ 4 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hlt (by decide)) (by decide)
    _ = 22021 ^ 5 := by ring
  exact ⟨descartesSpoof_isSpoofPerfect, hval, by decide, by decide, hlt,
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 40 ≤ 136)) h6) (Nat.pow_le_pow_right (by decide) (by decide)),
    lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by decide : 5 ≤ 16)) h4) (Nat.pow_le_pow_right (by decide) (by decide)),
    lt_of_lt_of_le h6 (Nat.pow_le_pow_right (by decide) (by decide)), lt_of_lt_of_le h4 (Nat.pow_le_pow_right (by decide) (by decide)), by norm_num, by norm_num⟩

end Strategy.Proofs
