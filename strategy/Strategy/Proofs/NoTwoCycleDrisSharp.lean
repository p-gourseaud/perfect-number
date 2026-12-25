module

public import Strategy.CanonicalForm
public import Strategy.Proofs.NoTwoCycleDris
public import Strategy.Proofs.NoTwoCycleDrisD1
public import Strategy.Proofs.NoTwoCycleDrisResultant
public import Assumptions.Helpers
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Zify

/-!
# Sharp Cyclotomic Cube Bounds (`F₁`, `F₂`), `α ≡ 5 [MOD 12]` Record, and `α = 5` World Record
Unconditional proofs (`0 sorry`, `0 axiom`, `0 native_decide`): `L7` (`notwo_H1_cube_bound`),
`L8` (`notwo_D1_alpha_mod_twelve_eq_five`), `L9a`/`L9` (`notwo_phi3_prime_ne_cube`,
`notwo_no_cube_q_dvd_F2`, `notwo_H2_cube_bound`), `L10` (`notwo_D2_alpha_five_world_record`),
and anti-spoof filter `descartesSpoof_dris_sharp_filter`.
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy Assumptions
open scoped sigma

/-! ### Block 1 — Shared arithmetic, cyclotomic identities, and `L7` (`F₁`) -/

private theorem kq_pos {p q e : ℕ} (hq : q.Prime) :
    1 ≤ σ 1 (q ^ (2 * e)) / p ^ (σ 1 (q ^ (2 * e))).factorization p := by
  have hσ := notwo_sigma_pos hq (2 * e)
  have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (σ 1 (q ^ (2 * e))) p)
  by_contra h; rw [Nat.lt_one_iff.1 (not_le.1 h), mul_zero] at hmul; omega

private theorem lt_of_pow_lt_pow_nat {a b k : ℕ} (h : a ^ k < b ^ k) : a < b := by
  by_contra hle; exact not_lt_of_ge (Nat.pow_le_pow_left (not_lt.1 hle) k) h

private theorem notwo_lin_cube_bound {q c k : ℕ} {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hq : 3 ≤ q) (hc : 1 ≤ c) (hk : 1 ≤ k) (hneq : ¬(ε = 1 ∧ k = 1))
    (hdvd : ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k + ε) : q ^ c < k ^ 3 := by
  have hqz : (3 : ℤ) ≤ q := by exact_mod_cast hq
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk1 : k = 1 := by omega
    rcases hε with rfl | rfl
    · exact hneq ⟨rfl, hk1⟩
    · subst hk1; have hle := Int.le_of_dvd (by omega : (0 : ℤ) < ((q : ℤ) - 1) * (1 : ℕ) + (-1)) hdvd
      have := pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ q) hc; rw [pow_one] at this; omega
  have hkz : (2 : ℤ) ≤ k := by exact_mod_cast hk2
  by_cases hc1 : c = 1
  · subst hc1; rw [pow_one] at hdvd ⊢
    have hqd : (q : ℤ) ∣ (k : ℤ) - ε := by
      simpa only [show (q : ℤ) * k - (((q : ℤ) - 1) * k + ε) = (k : ℤ) - ε by ring] using dvd_sub (dvd_mul_right (q : ℤ) (k : ℤ)) hdvd
    have hle := Int.le_of_dvd (by rcases hε with rfl | rfl <;> omega) hqd
    have hsq : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
    exact_mod_cast (by rcases hε with rfl | rfl <;> nlinarith : (q : ℤ) < (k : ℤ) ^ 3)
  · have hleZ := Int.le_of_dvd (by rcases hε with rfl | rfl <;> nlinarith : (0 : ℤ) < ((q : ℤ) - 1) * k + ε) hdvd
    have hlt_qk : q ^ c < q * k := by exact_mod_cast (show ((q ^ c : ℕ) : ℤ) < ((q * k : ℕ) : ℤ) by push_cast; rcases hε with rfl | rfl <;> nlinarith)
    have hpow_lt : q ^ (c - 1) < k := Nat.lt_of_mul_lt_mul_left (a := q) (by rwa [← pow_succ', Nat.sub_add_cancel hc])
    calc q ^ c ≤ q ^ (3 * (c - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = (q ^ (c - 1)) ^ 3 := by rw [← pow_mul, mul_comm]
      _ < k ^ 3 := Nat.pow_lt_pow_left hpow_lt (by decide)

private theorem notwo_geom_six (p u : ℕ) :
    ∑ i ∈ Finset.range (6 * u), p ^ i = (1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5) * ∑ j ∈ Finset.range u, (p ^ 6) ^ j := by
  induction u with
  | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
  | succ u ih => rw [show 6 * (u + 1) = 6 * u + 1 + 1 + 1 + 1 + 1 + 1 by omega]; simp only [Finset.sum_range_succ, ih]; ring

private theorem notwo_h_eq_F0_F1_F2_Q6 {n : ℕ} (P : OddPerfectParams n) (hα6 : P.α % 6 = 5) :
    P.s * P.v ^ 2 = ((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) *
      ∑ j ∈ Finset.range ((P.α + 1) / 6), (P.p ^ 6) ^ j := by
  have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have hple : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
  have h2F : 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1)) =
      1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 + P.p ^ 5 := by
    rw [show 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1)) =
      (2 * ((P.p + 1) / 2)) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) by ring, h2F0]; zify [hple]; ring
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  calc 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]; ring
    _ = ∑ i ∈ Finset.range (6 * ((P.α + 1) / 6)), P.p ^ i := by
        rw [sigma_one_apply_prime_pow P.hp_prime, show 6 * ((P.α + 1) / 6) = P.α + 1 by omega]
    _ = (1 + P.p + P.p ^ 2 + P.p ^ 3 + P.p ^ 4 + P.p ^ 5) * ∑ j ∈ Finset.range ((P.α + 1) / 6), (P.p ^ 6) ^ j := notwo_geom_six P.p _
    _ = 2 * (((P.p + 1) / 2) * (P.p ^ 2 - P.p + 1) * (P.p ^ 2 + P.p + 1) * ∑ j ∈ Finset.range ((P.α + 1) / 6), (P.p ^ 6) ^ j) := by
        rw [← h2F]; ring

private theorem notwo_S0_S1_S2_disjoint {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    Disjoint ((pivotSet P).filter (fun q => q ∣ (P.p + 1) / 2)) ((pivotSet P).filter (fun q => q ∣ P.p ^ 2 - P.p + 1)) ∧
    Disjoint ((pivotSet P).filter (fun q => q ∣ (P.p + 1) / 2)) ((pivotSet P).filter (fun q => q ∣ P.p ^ 2 + P.p + 1)) ∧
    Disjoint ((pivotSet P).filter (fun q => q ∣ P.p ^ 2 - P.p + 1)) ((pivotSet P).filter (fun q => q ∣ P.p ^ 2 + P.p + 1)) := by
  have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  have hple : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
  have hd0 : ∀ {q : ℕ}, q ∣ (P.p + 1) / 2 → (q : ℤ) ∣ (P.p : ℤ) + 1 := fun {q} hd => by
    have := Int.natCast_dvd_natCast.2 (show q ∣ P.p + 1 by rw [← h2F0]; exact hd.mul_left 2); push_cast at this; exact this
  have hd1 : ∀ {q : ℕ}, q ∣ P.p ^ 2 - P.p + 1 → (q : ℤ) ∣ (P.p : ℤ) ^ 2 - P.p + 1 := fun {q} hd => by
    have := Int.natCast_dvd_natCast.2 hd; push_cast [Nat.cast_sub hple] at this; exact this
  have hd2 : ∀ {q : ℕ}, q ∣ P.p ^ 2 + P.p + 1 → (q : ℤ) ∣ (P.p : ℤ) ^ 2 + P.p + 1 := fun {q} hd => by
    have := Int.natCast_dvd_natCast.2 hd; push_cast at this; exact this
  refine ⟨Finset.disjoint_left.2 fun q h0 h1 => ?_, Finset.disjoint_left.2 fun q h0 h2 => ?_, Finset.disjoint_left.2 fun q h1 h2 => ?_⟩
  · have hq7 := notwo_seven_le_of_dvd_F1 hodd P (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2
    have h := dvd_sub (hd1 (Finset.mem_filter.1 h1).2) (dvd_mul_of_dvd_left (hd0 (Finset.mem_filter.1 h0).2) ((P.p : ℤ) - 2))
    rw [show ((P.p : ℤ) ^ 2 - P.p + 1) - ((P.p : ℤ) + 1) * ((P.p : ℤ) - 2) = 3 by ring] at h
    have := Int.le_of_dvd (by decide) h; omega
  · have hqp := Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ (Finset.mem_filter.1 h0).1)
    have h := dvd_sub (hd2 (Finset.mem_filter.1 h2).2) (dvd_mul_of_dvd_left (hd0 (Finset.mem_filter.1 h0).2) (P.p : ℤ))
    rw [show ((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) + 1) * P.p = 1 by ring] at h
    have := Int.le_of_dvd (by decide) h; have := hqp.two_le; omega
  · have hq7 := notwo_seven_le_of_dvd_F1 hodd P (Finset.mem_filter.1 h1).1 (Finset.mem_filter.1 h1).2
    have h := dvd_sub (dvd_mul_of_dvd_right (hd2 (Finset.mem_filter.1 h2).2) 2)
      (dvd_mul_of_dvd_right (dvd_sub (hd2 (Finset.mem_filter.1 h2).2) (hd1 (Finset.mem_filter.1 h1).2)) ((P.p : ℤ) + 1))
    rw [show 2 * ((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) + 1) * (((P.p : ℤ) ^ 2 + P.p + 1) - ((P.p : ℤ) ^ 2 - P.p + 1)) = 2 by ring] at h
    have := Int.le_of_dvd (by decide) h; omega

private theorem notwo_prod_filter_fac (S : Finset ℕ) (F : ℕ) :
    ∏ q ∈ S.filter (fun q => q ∣ F), q ^ F.factorization q = ∏ q ∈ S, q ^ F.factorization q := by
  refine Finset.prod_subset (Finset.filter_subset _ _) fun q hqS hqn => ?_
  rw [Nat.factorization_eq_zero_of_not_dvd fun hd => hqn (Finset.mem_filter.2 ⟨hqS, hd⟩), pow_zero]

private theorem notwo_prod_fac_mul (S : Finset ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∏ q ∈ S, q ^ (a * b).factorization q = (∏ q ∈ S, q ^ a.factorization q) * ∏ q ∈ S, q ^ b.factorization q := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by rw [Nat.factorization_mul ha hb, add_apply, pow_add]

private theorem notwo_prod_sub_le {A B : Finset ℕ} {f : ℕ → ℕ} (hAB : A ⊆ B) (hf : ∀ q ∈ B, 1 ≤ f q) :
    ∏ q ∈ A, f q ≤ ∏ q ∈ B, f q := by
  rw [← Finset.prod_sdiff hAB]
  exact le_trans (one_mul _).symm.le (Nat.mul_le_mul_right _ (Finset.one_le_prod fun q hq => hf q (Finset.mem_sdiff.1 hq).1))

private theorem notwo_pivot_linear_dvd {n F q : ℕ} (P : OddPerfectParams n)
    (hqS : q ∈ pivotSet P) (hF_dvd : F ∣ P.s * P.v ^ 2) (hFpos : 0 < F) (hqF : q ∣ F) :
    let e := P.m.factorization q; let a := (σ 1 (q ^ (2 * e))).factorization P.p
    let k := σ 1 (q ^ (2 * e)) / P.p ^ a; let c := F.factorization q
    1 ≤ c ∧ 1 ≤ e ∧ σ 1 (q ^ (2 * e)) = P.p ^ a * k ∧ Odd k ∧
    ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 := by
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hqm := (Finset.mem_filter.1 hqS).1; have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
  set e := P.m.factorization q; set a := (σ 1 (q ^ (2 * e))).factorization P.p
  set k := σ 1 (q ^ (2 * e)) / P.p ^ a; set c := F.factorization q
  have hc2e : c ≤ 2 * e := by
    have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by show (P.s * P.u * P.v) ^ 2 = _; ring
    have hfac2 : (P.m ^ 2).factorization q = 2 * e := by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
    exact hfac2 ▸ (hqp.pow_dvd_iff_le_factorization (pow_pos hmpos 2).ne').1 (hm2 ▸ ((Nat.ordProj_dvd F q).trans hF_dvd).mul_right _)
  have hσq : σ 1 (q ^ (2 * e)) = P.p ^ a * k := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  refine ⟨Nat.Prime.factorization_pos_of_dvd hqp hFpos.ne' hqF,
    Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm),
    hσq, (Nat.odd_mul.1 (hσq ▸ notwo_sigma_pow_even_odd hqp e)).2, ?_⟩
  have hid := notwo_sigma_mul_pred_int hqp (2 * e); rw [hσq] at hid; push_cast at hid
  have hpow : ((q : ℤ) ^ c) ∣ (q : ℤ) ^ (2 * e + 1) := pow_dvd_pow _ (by omega)
  rwa [show (q : ℤ) ^ (2 * e + 1) = (((q : ℤ) - 1) * k) * (P.p : ℤ) ^ a + 1 by linear_combination -hid] at hpow

private theorem notwo_pivot_factorization_Sp {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    let Sp := pivotSet P; let H := ∏ q ∈ Sp, q ^ (P.s * P.v ^ 2).factorization q
    let K := ∏ q ∈ Sp, (σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
    (∑ q ∈ Sp, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p = P.α) ∧ K * (P.p ^ P.α) ^ 2 < 4 * H * P.m ^ 2 := by
  set Sp := pivotSet P; have hSpr : ∀ q ∈ Sp, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)
  set H := ∏ q ∈ Sp, q ^ (P.s * P.v ^ 2).factorization q
  obtain ⟨w, _, hHw, hwS⟩ := notwo_split_part Sp hSpr (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
  obtain ⟨K', T, hKTodd, hsum_a, hKprod, hA2⟩ := notwo_pivot_factorization hodd P H w hHw hwS fun r hr hrd => by
    obtain ⟨q, hqS, hrq⟩ := hr.prime.exists_mem_finset_dvd hrd
    exact ((Nat.prime_dvd_prime_iff_eq hr (hSpr q hqS)).1 (hr.dvd_of_dvd_pow hrq)) ▸ hqS
  have hT1 : 1 ≤ T := by obtain ⟨t', _⟩ := (Nat.odd_mul.1 hKTodd).2; omega
  exact ⟨hsum_a, lt_of_le_of_lt (Nat.mul_le_mul_right _ (hKprod ▸ Nat.le_mul_of_pos_right K' hT1)) hA2⟩

/-- **L7 (Cubic bound on `F₁ = P.p² - P.p + 1`)**:
Whenever `F₁ ∣ P.s * P.v²`, `H₁ ≤ K₁³` (strict if `S₁.Nonempty`) and `H₁³ < P.p⁴ * K₁³`. -/
theorem notwo_H1_cube_bound {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hF1_dvd : P.p ^ 2 - P.p + 1 ∣ P.s * P.v ^ 2) :
    let F₁ := P.p ^ 2 - P.p + 1
    let S₁ := (pivotSet P).filter (fun q => q ∣ F₁)
    let H₁ := ∏ q ∈ S₁, q ^ F₁.factorization q
    let K₁ := ∏ q ∈ S₁, (σ 1 (q ^ (2 * P.m.factorization q)) /
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
    0 < H₁ ∧ 0 < K₁ ∧ H₁ ≤ F₁ ∧ H₁ < P.p ^ 2 ∧ H₁ ≤ K₁ ^ 3 ∧ H₁ ^ 3 < P.p ^ 4 * K₁ ^ 3 ∧
      (S₁.Nonempty → H₁ < K₁ ^ 3) := by
  classical
  have hp := P.hp_prime; have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hple : P.p ≤ P.p ^ 2 := by nlinarith
  set F₁ := P.p ^ 2 - P.p + 1; have hF1pos : 0 < F₁ := Nat.succ_pos _
  set S₁ := (pivotSet P).filter (fun q => q ∣ F₁)
  have hS1pr : ∀ q ∈ S₁, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ (Finset.filter_subset _ _ hq))
  set e := fun q => P.m.factorization q; set a := fun q => (σ 1 (q ^ (2 * e q))).factorization P.p
  set k := fun q => σ 1 (q ^ (2 * e q)) / P.p ^ a q; set c₁ := fun q => F₁.factorization q
  set H₁ := ∏ q ∈ S₁, q ^ c₁ q; set K₁ := ∏ q ∈ S₁, k q
  have hH1leF1 : H₁ ≤ F₁ := by obtain ⟨w1, _, hw1, _⟩ := notwo_split_part S₁ hS1pr hF1pos.ne'; exact Nat.le_of_dvd hF1pos ⟨w1, hw1⟩
  have hH1lt : H₁ < P.p ^ 2 := lt_of_le_of_lt hH1leF1 (by dsimp only [F₁]; omega)
  have hper : ∀ q ∈ S₁, q ^ c₁ q < (k q) ^ 3 := by
    intro q hq1
    have hqS := (Finset.mem_filter.1 hq1).1; have hqp := hS1pr q hq1; have hqF1 := (Finset.mem_filter.1 hq1).2
    have hq7 := notwo_seven_le_of_dvd_F1 hodd P hqS hqF1
    have hlin : 1 ≤ c₁ q ∧ 1 ≤ e q ∧ σ 1 (q ^ (2 * e q)) = P.p ^ a q * k q ∧ Odd (k q) ∧
        ((q : ℤ) ^ c₁ q) ∣ (((q : ℤ) - 1) * k q) * (P.p : ℤ) ^ a q + 1 :=
      notwo_pivot_linear_dvd P hqS hF1_dvd hF1pos hqF1
    obtain ⟨hc1, he1, hσq, hk_odd, hM⟩ := hlin
    have hΦ6 : ((q : ℤ) ^ c₁ q) ∣ (P.p : ℤ) ^ 2 - P.p + 1 := by
      have h := Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd F₁ q); dsimp only [F₁] at h; push_cast [Nat.cast_sub hple] at h; exact h
    have hres := (notwo_cyclotomic_resultant hM).1 hΦ6
    rcases (by omega : a q % 6 = 0 ∨ a q % 6 = 3 ∨ (a q % 6 = 1 ∨ a q % 6 = 5) ∨ (a q % 6 = 2 ∨ a q % 6 = 4)) with h0 | h3 | h15 | h24
    · refine notwo_lin_cube_bound (Or.inl rfl) (by omega) hc1 (kq_pos hqp) ?_ (hres.1 h0)
      rintro ⟨_, hkeq⟩
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp (by omega) (odd_two_mul_add_one (e q)) (by omega)
        (by rw [Nat.add_sub_cancel, hσq, hkeq, mul_one, show a q = (a q / 2) * 2 by omega, pow_mul])
    · exact notwo_lin_cube_bound (Or.inr rfl) (by omega) hc1 (kq_pos hqp) (by omega) (by simpa only [sub_eq_add_neg] using hres.2.1 h3)
    · refine notwo_quad_plus_cube_bound hqp (by omega) hc1 (kq_pos hqp) hk_odd (hres.2.2.1 h15) ?_ ?_
      · rintro ⟨rfl, hk3⟩; exact (notwo_seven_k_ne_three_and_five hp P.hp4 hσq).1 hk3
      · rintro ⟨rfl, hk5, _⟩; exact (notwo_seven_k_ne_three_and_five hp P.hp4 hσq).2 hk5
    · exact notwo_quad_minus_cube_bound hqp (by omega) hc1 (kq_pos hqp) hk_odd (hres.2.2.2 h24)
  have hH1leK1 : H₁ ≤ K₁ ^ 3 := (Finset.prod_le_prod fun q hq => (hper q hq).le).trans_eq (Finset.prod_pow _ _ _)
  have hK1pos : 0 < K₁ := Finset.prod_pos fun q hq => kq_pos (hS1pr q hq)
  refine ⟨Finset.prod_pos fun q hq => pow_pos (hS1pr q hq).pos _, hK1pos, hH1leF1, hH1lt, hH1leK1, ?_, ?_⟩
  · calc H₁ ^ 3 = H₁ ^ 2 * H₁ := by ring
      _ ≤ H₁ ^ 2 * K₁ ^ 3 := Nat.mul_le_mul_left _ hH1leK1
      _ < (P.p ^ 2) ^ 2 * K₁ ^ 3 := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hH1lt (by decide)) (pow_pos hK1pos 3)
      _ = P.p ^ 4 * K₁ ^ 3 := by ring
  · rintro ⟨q₀, hq₀⟩
    calc H₁ = q₀ ^ c₁ q₀ * ∏ q ∈ S₁.erase q₀, q ^ c₁ q := (Finset.mul_prod_erase S₁ (fun q => q ^ c₁ q) hq₀).symm
      _ < (k q₀) ^ 3 * ∏ q ∈ S₁.erase q₀, q ^ c₁ q := Nat.mul_lt_mul_of_pos_right (hper q₀ hq₀)
          (Finset.prod_pos fun q hq => pow_pos (hS1pr q (Finset.mem_of_mem_erase hq)).pos _)
      _ ≤ (k q₀) ^ 3 * ∏ q ∈ S₁.erase q₀, (k q) ^ 3 := Nat.mul_le_mul_left _ (Finset.prod_le_prod fun q hq => (hper q (Finset.mem_of_mem_erase hq)).le)
      _ = K₁ ^ 3 := by dsimp only [K₁]; rw [Finset.mul_prod_erase S₁ (fun q => (k q) ^ 3) hq₀, Finset.prod_pow]

/-! ### Block 2 — Record for all `P.α % 12 = 5` (`L8`) -/

private theorem notwo_Q6_bound {p u : ℕ} (hp5 : 5 ≤ p) (hu : 1 ≤ u) :
    15624 * ∑ j ∈ Finset.range u, (p ^ 6) ^ j < 15625 * p ^ (6 * u - 6) := by
  have hp6 : 15625 ≤ p ^ 6 := le_trans (by norm_num) (Nat.pow_le_pow_left hp5 6)
  obtain ⟨d, hd⟩ : ∃ d, p ^ 6 = d + 1 := ⟨p ^ 6 - 1, by omega⟩; rw [hd]
  have hg := notwo_geom_d d u
  rw [show (d + 1) ^ u = (d + 1) * p ^ (6 * u - 6) by rw [← hd, ← pow_mul, ← pow_add]; congr 1; omega] at hg
  set Q := ∑ j ∈ Finset.range u, (d + 1) ^ j
  refine Nat.lt_of_mul_lt_mul_left (a := d) ?_
  calc d * (15624 * Q) = 15624 * (Q * d) := by ring
    _ < 15624 * ((d + 1) * p ^ (6 * u - 6)) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
    _ ≤ (15625 * d) * p ^ (6 * u - 6) := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    _ = d * (15625 * p ^ (6 * u - 6)) := by ring

/-- **L8 (Record for all `P.α % 12 = 5`, arbitrary `|S_p|`)**:
`P.p ^ (3 * P.α + 4) < 75 * P.m ^ 6 ∧ P.p ^ (P.α + 1) < 3 * P.m ^ 2`. -/
theorem notwo_D1_alpha_mod_twelve_eq_five {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα12 : P.α % 12 = 5) :
    P.p ^ (3 * P.α + 4) < 75 * P.m ^ 6 ∧ P.p ^ (P.α + 1) < 3 * P.m ^ 2 := by
  classical
  have _ := hperf; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set F₀ := (P.p + 1) / 2; set F₁ := P.p ^ 2 - P.p + 1; set F₂ := P.p ^ 2 + P.p + 1
  set u := (P.α + 1) / 6; set Q₆ := ∑ j ∈ Finset.range u, (P.p ^ 6) ^ j
  have hF0pos : 0 < F₀ := by dsimp only [F₀]; omega
  have hF1pos : 0 < F₁ := Nat.succ_pos _; have hF2pos : 0 < F₂ := Nat.succ_pos _
  have hQ6pos : 0 < Q₆ := Finset.sum_pos (fun j _ => pow_pos (pow_pos P.hp_prime.pos 6) j) ⟨0, Finset.mem_range.2 (by omega)⟩
  have hsv := notwo_h_eq_F0_F1_F2_Q6 P (by omega)
  set Sp := pivotSet P; set H := ∏ q ∈ Sp, q ^ (P.s * P.v ^ 2).factorization q
  have hSpr : ∀ q ∈ Sp, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)
  set k := fun q => σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
  set K := ∏ q ∈ Sp, k q
  obtain ⟨_, hA2⟩ := notwo_pivot_factorization_Sp hodd P; change K * (P.p ^ P.α) ^ 2 < 4 * H * P.m ^ 2 at hA2
  set S₀ := Sp.filter (fun q => q ∣ F₀); set S₁ := Sp.filter (fun q => q ∣ F₁)
  set H₀' := ∏ q ∈ S₀, q ^ F₀.factorization q; set H₁ := ∏ q ∈ S₁, q ^ F₁.factorization q
  set H₂ := ∏ q ∈ Sp, q ^ F₂.factorization q; set HQ := ∏ q ∈ Sp, q ^ Q₆.factorization q
  set K₀ := ∏ q ∈ S₀, k q; set K₁ := ∏ q ∈ S₁, k q
  obtain ⟨hH0pos, _, _, _, _, h5H0cube, _, _⟩ := notwo_H0_sharp_bounds hodd P
  obtain ⟨hH1pos, _, _, _, _, hH1cube, _⟩ := notwo_H1_cube_bound hodd P ⟨F₀ * F₂ * Q₆, by rw [hsv]; ring⟩
  change 0 < H₀' at hH0pos; change 5 * H₀' ^ 3 ≤ 3 * P.p * K₀ ^ 3 at h5H0cube; change 0 < H₁ at hH1pos; change H₁ ^ 3 < P.p ^ 4 * K₁ ^ 3 at hH1cube
  have hHsplit : H = H₀' * H₁ * H₂ * HQ := by
    dsimp only [H, H₀', H₁, H₂, HQ, S₀, S₁]
    rw [hsv, notwo_prod_fac_mul _ (mul_ne_zero (mul_ne_zero hF0pos.ne' hF1pos.ne') hF2pos.ne') hQ6pos.ne',
      notwo_prod_fac_mul _ (mul_ne_zero hF0pos.ne' hF1pos.ne') hF2pos.ne',
      notwo_prod_fac_mul _ hF0pos.ne' hF1pos.ne', notwo_prod_filter_fac, notwo_prod_filter_fac]
  have hK01leK : K₀ * K₁ ≤ K := by
    dsimp only [K, K₀, K₁]; rw [← Finset.prod_union (notwo_S0_S1_S2_disjoint hodd P).1]
    exact notwo_prod_sub_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) fun q hq => kq_pos (hSpr q hq)
  have h25H2 : 25 * H₂ ≤ 31 * P.p ^ 2 := by
    obtain ⟨w2, _, hw2, _⟩ := notwo_split_part Sp hSpr hF2pos.ne'
    exact le_trans (Nat.mul_le_mul_left 25 (Nat.le_of_dvd hF2pos ⟨w2, hw2⟩)) (by dsimp only [F₂]; nlinarith)
  have hHQbound : 15624 * HQ < 15625 * P.p ^ (P.α - 5) := by
    obtain ⟨wQ, _, hwQ, _⟩ := notwo_split_part Sp hSpr hQ6pos.ne'
    have hlt := notwo_Q6_bound hp5 (by omega : 1 ≤ u); rw [show 6 * u - 6 = P.α - 5 by omega] at hlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 15624 (Nat.le_of_dvd hQ6pos ⟨wQ, hwQ⟩)) hlt
  have hH2pos : 0 < H₂ := Finset.prod_pos fun q hq => pow_pos (hSpr q hq).pos _
  have hstep : K₀ * K₁ * P.p ^ (P.α + 3) < 5 * H₀' * H₁ * P.m ^ 2 := by
    have hmain : K₀ * K₁ * P.p ^ (2 * P.α) < 4 * H₀' * H₁ * H₂ * HQ * P.m ^ 2 :=
      calc K₀ * K₁ * P.p ^ (2 * P.α) = (K₀ * K₁) * (P.p ^ P.α) ^ 2 := by rw [← pow_mul, mul_comm P.α 2]
        _ ≤ K * (P.p ^ P.α) ^ 2 := Nat.mul_le_mul_right _ hK01leK
        _ < 4 * H₀' * H₁ * H₂ * HQ * P.m ^ 2 := by simpa only [hHsplit, mul_assoc] using hA2
    refine Nat.lt_of_mul_lt_mul_left (a := 390600 * P.p ^ (P.α - 3)) ?_
    calc (390600 * P.p ^ (P.α - 3)) * (K₀ * K₁ * P.p ^ (P.α + 3))
        = 390600 * (K₀ * K₁ * P.p ^ (2 * P.α)) := by rw [show P.p ^ (2 * P.α) = P.p ^ (P.α - 3) * P.p ^ (P.α + 3) by rw [← pow_add]; congr 1; omega]; ring
      _ < 4 * H₀' * H₁ * P.m ^ 2 * (25 * H₂) * (15624 * HQ) := by
          simpa only [show 4 * H₀' * H₁ * P.m ^ 2 * (25 * H₂) * (15624 * HQ) = 390600 * (4 * H₀' * H₁ * H₂ * HQ * P.m ^ 2) by ring]
            using Nat.mul_lt_mul_of_pos_left hmain (by decide : 0 < 390600)
      _ < 4 * H₀' * H₁ * P.m ^ 2 * (25 * H₂) * (15625 * P.p ^ (P.α - 5)) := Nat.mul_lt_mul_of_pos_left hHQbound (by positivity)
      _ ≤ 4 * H₀' * H₁ * P.m ^ 2 * (31 * P.p ^ 2) * (15625 * P.p ^ (P.α - 5)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h25H2)
      _ = 1937500 * (H₀' * H₁ * P.m ^ 2 * P.p ^ (P.α - 3)) := by rw [show P.p ^ (P.α - 3) = P.p ^ 2 * P.p ^ (P.α - 5) by rw [← pow_add]; congr 1; omega]; ring
      _ ≤ (390600 * P.p ^ (P.α - 3)) * (5 * H₀' * H₁ * P.m ^ 2) := by
          rw [show (390600 * P.p ^ (P.α - 3)) * (5 * H₀' * H₁ * P.m ^ 2) = 1953000 * (H₀' * H₁ * P.m ^ 2 * P.p ^ (P.α - 3)) by ring]
          exact Nat.mul_le_mul_right _ (by decide)
  have h1 : P.p ^ (3 * P.α + 4) < 75 * P.m ^ 6 := Nat.lt_of_mul_lt_mul_left (a := 5 * K₀ ^ 3 * K₁ ^ 3 * P.p ^ 5) (by
    calc (5 * K₀ ^ 3 * K₁ ^ 3 * P.p ^ 5) * P.p ^ (3 * P.α + 4) = 5 * (K₀ * K₁ * P.p ^ (P.α + 3)) ^ 3 := by
          rw [mul_pow, mul_pow, show (P.p ^ (P.α + 3)) ^ 3 = P.p ^ 5 * P.p ^ (3 * P.α + 4) by rw [← pow_mul, ← pow_add]; congr 1; omega]; ring
      _ < 125 * P.m ^ 6 * ((5 * H₀' ^ 3) * H₁ ^ 3) := by
          simpa only [show 125 * P.m ^ 6 * ((5 * H₀' ^ 3) * H₁ ^ 3) = 5 * (5 * H₀' * H₁ * P.m ^ 2) ^ 3 by ring]
            using Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hstep (by decide : 3 ≠ 0)) (by decide : 0 < 5)
      _ ≤ 125 * P.m ^ 6 * ((3 * P.p * K₀ ^ 3) * (P.p ^ 4 * K₁ ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h5H0cube hH1cube.le)
      _ = (5 * K₀ ^ 3 * K₁ ^ 3 * P.p ^ 5) * (75 * P.m ^ 6) := by ring)
  refine ⟨h1, lt_of_pow_lt_pow_nat (k := 3) (Nat.lt_of_mul_lt_mul_left (a := 5) ?_)⟩
  calc 5 * (P.p ^ (P.α + 1)) ^ 3 ≤ P.p * (P.p ^ (P.α + 1)) ^ 3 := Nat.mul_le_mul_right _ hp5
    _ = P.p ^ (3 * P.α + 4) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    _ < 75 * P.m ^ 6 := h1
    _ ≤ 5 * (3 * P.m ^ 2) ^ 3 := by rw [show 5 * (3 * P.m ^ 2) ^ 3 = 135 * P.m ^ 6 by ring]; omega

/-! ### Block 3 — Elementary `Φ₃` cube obstruction (`L9a`) and `F₂` cubic bound (`L9`) -/

/-- **L9a (Elementary `Φ₃` prime-cube obstruction)**: `q² + q + 1 ≠ p³` for prime `q` and `p ≥ 5`. -/
theorem notwo_phi3_prime_ne_cube {q p : ℕ} (hq : q.Prime) (hp5 : 5 ≤ p) :
    q ^ 2 + q + 1 ≠ p ^ 3 := by
  intro hEq
  have hmul : q * (q + 1) = (p - 1) * (p ^ 2 + p + 1) := by
    zify [show 1 ≤ p by omega]; linear_combination (by exact_mod_cast hEq : (q : ℤ) ^ 2 + q + 1 = (p : ℤ) ^ 3)
  rcases hq.dvd_mul.1 ⟨q + 1, hmul.symm⟩ with hd1 | ⟨t, ht⟩
  · have hle : q ≤ p - 1 := Nat.le_of_dvd (by omega) hd1
    have : (p - 1) ^ 2 + (p - 1) + 1 < p ^ 3 := by
      zify [show 1 ≤ p by omega]
      have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
      nlinarith [show (25 : ℤ) ≤ (p : ℤ) ^ 2 by nlinarith]
    nlinarith
  · have htpos : 0 < t := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at ht; omega
    have hq1 : q + 1 = (p - 1) * t := Nat.eq_of_mul_eq_mul_left hq.pos (by rw [hmul, ht]; ring)
    zify [show 1 ≤ p by omega] at hq1
    have htz : (1 : ℤ) ≤ t := by exact_mod_cast htpos
    have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have hquad : ((p : ℤ) - 1) * (t : ℤ) ^ 2 - t = (p : ℤ) ^ 2 + p + 1 := by
      linear_combination -(t : ℤ) * hq1 - (by exact_mod_cast ht : (p : ℤ) ^ 2 + p + 1 = (q : ℤ) * t)
    obtain ⟨s, hs⟩ : ((p : ℤ) - 1) ∣ (t : ℤ) + 3 := ⟨(t : ℤ) ^ 2 - p - 2, by linarith⟩
    have hs1 : 1 ≤ s := by nlinarith
    rcases (by omega : s = 1 ∨ 2 ≤ s) with rfl | hs2
    · have hpoly : (p : ℤ) ^ 3 - 10 * (p : ℤ) ^ 2 + 22 * p - 13 = 0 := by rw [show (t : ℤ) = (p : ℤ) - 4 by linarith] at hquad; linarith
      rcases (by omega : (p = 5 ∨ p = 6 ∨ p = 7) ∨ 8 ≤ p) with h567 | hp8
      · rcases h567 with rfl | rfl | rfl <;> norm_num at hpoly
      · have hp8z : (8 : ℤ) ≤ p := by exact_mod_cast hp8
        rw [show (p : ℤ) ^ 3 - 10 * (p : ℤ) ^ 2 + 22 * p - 13 = ((p : ℤ) - 8) * (((p : ℤ) - 1) ^ 2 + 5) + 35 by ring] at hpoly
        nlinarith [sq_nonneg ((p : ℤ) - 1)]
    · have ht_ge : 2 * (p : ℤ) - 5 ≤ t := by nlinarith
      have h1 : 0 ≤ ((t : ℤ) - (2 * p - 5)) * (((p : ℤ) - 1) * ((t : ℤ) + (2 * p - 5)) - 1) := mul_nonneg (by omega) (by nlinarith)
      have h2 : 0 < 4 * ((p : ℤ) - 5) ^ 3 + 35 * ((p : ℤ) - 5) ^ 2 + 92 * ((p : ℤ) - 5) + 64 := by
        have : (0 : ℤ) ≤ (p : ℤ) - 5 := by omega
        positivity
      linarith [show ((p : ℤ) - 1) * (t : ℤ) ^ 2 - t - ((p : ℤ) ^ 2 + p + 1) =
        ((t : ℤ) - (2 * p - 5)) * (((p : ℤ) - 1) * ((t : ℤ) + (2 * p - 5)) - 1) +
        (4 * ((p : ℤ) - 5) ^ 3 + 35 * ((p : ℤ) - 5) ^ 2 + 92 * ((p : ℤ) - 5) + 64) by ring]

/-- **L9a (Per-prime `F₂` cube classification)**:
Either `q^c < k³` or `(k = 1 ∧ c = 1 ∧ 3 ∣ a)` for prime `q ≥ 5`. -/
theorem notwo_no_cube_q_dvd_F2 {q p c a k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hk_odd : Odd k)
    (hM : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) * (p : ℤ) ^ a + 1)
    (hF2 : ((q : ℤ) ^ c) ∣ (p : ℤ) ^ 2 + p + 1) :
    q ^ c < k ^ 3 ∨ (k = 1 ∧ c = 1 ∧ 3 ∣ a) := by
  have hres := (notwo_cyclotomic_resultant hM).2 hF2
  rcases (by omega : a % 3 = 0 ∨ (a % 3 = 1 ∨ a % 3 = 2)) with h0 | h12
  · by_cases hk1 : k = 1
    · right; subst hk1
      have hle := Int.le_of_dvd (by omega : (0 : ℤ) < q) (by simpa only [Nat.cast_one, mul_one, sub_add_cancel] using hres.1 h0 : ((q : ℤ) ^ c) ∣ q)
      refine ⟨rfl, by_contra fun hne => ?_, Nat.dvd_of_mod_eq_zero h0⟩
      have : (q : ℤ) ^ 2 ≤ (q : ℤ) ^ c := pow_le_pow_right₀ (by omega) (by omega); nlinarith
    · exact Or.inl (notwo_lin_cube_bound (Or.inl rfl) (by omega) hc hk (by omega) (hres.1 h0))
  · exact Or.inl (notwo_quad_minus_cube_bound hq hq5 hc hk hk_odd (hres.2 h12))

/-- **L9 (Cubic bound on `F₂ = P.p² + P.p + 1`)**:
Splits `S₂` into the exceptional `k_q = 1` locus `E₂` and `S₂ \ E₂` (`H₂' ≤ 3 * K₂³`). -/
theorem notwo_H2_cube_bound {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    (hF2_dvd : P.p ^ 2 + P.p + 1 ∣ P.s * P.v ^ 2) :
    let F₂ := P.p ^ 2 + P.p + 1
    let S₂ := (pivotSet P).filter (fun q => q ∣ F₂)
    let k := fun q => σ 1 (q ^ (2 * P.m.factorization q)) /
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p
    let E₂ := S₂.filter (fun q => q ≠ 3 ∧ k q = 1)
    let H₂ := ∏ q ∈ S₂, q ^ F₂.factorization q
    let H₂' := ∏ q ∈ S₂ \ E₂, q ^ F₂.factorization q
    let K₂ := ∏ q ∈ S₂, k q
    0 < H₂ ∧ 0 < H₂' ∧ 0 < K₂ ∧ H₂ ≤ F₂ ∧ 25 * H₂ ≤ 31 * P.p ^ 2 ∧
    H₂ = (∏ q ∈ E₂, q) * H₂' ∧ H₂' ≤ 3 * K₂ ^ 3 ∧ H₂ ≤ 3 * (∏ q ∈ E₂, q) * K₂ ^ 3 ∧
    (∀ q ∈ E₂, F₂.factorization q = 1 ∧
      3 ∣ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∧
      Odd ((σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ∧
      3 ≤ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p ∧
      σ 1 (q ^ (2 * P.m.factorization q)) = P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) := by
  classical
  have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  have hmn : P.m ∣ n := (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
  set F₂ := P.p ^ 2 + P.p + 1; have hF2pos : 0 < F₂ := Nat.succ_pos _
  set S₂ := (pivotSet P).filter (fun q => q ∣ F₂)
  have hS2pr : ∀ q ∈ S₂, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ (Finset.filter_subset _ _ hq))
  set e := fun q => P.m.factorization q; set a := fun q => (σ 1 (q ^ (2 * e q))).factorization P.p
  set k := fun q => σ 1 (q ^ (2 * e q)) / P.p ^ a q; set c₂ := fun q => F₂.factorization q
  set E₂ := S₂.filter (fun q => q ≠ 3 ∧ k q = 1); have hE2sub : E₂ ⊆ S₂ := Finset.filter_subset _ _
  set H₂ := ∏ q ∈ S₂, q ^ c₂ q; set H₂' := ∏ q ∈ S₂ \ E₂, q ^ c₂ q; set K₂ := ∏ q ∈ S₂, k q
  have hH2leF2 : H₂ ≤ F₂ := by obtain ⟨w2, _, hw2, _⟩ := notwo_split_part S₂ hS2pr hF2pos.ne'; exact Nat.le_of_dvd hF2pos ⟨w2, hw2⟩
  have hq5_of : ∀ {q}, q ∈ S₂ → q ≠ 3 → 5 ≤ q := fun {q} hq2 hne3 => by
    have hqp := hS2pr q hq2
    obtain ⟨r, _⟩ := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 (Finset.mem_filter.1 hq2).1).1).trans hmn)
    have := hqp.two_le; omega
  have hper_ge5 : ∀ q ∈ S₂, q ≠ 3 → q ^ c₂ q < (k q) ^ 3 ∨ (k q = 1 ∧ c₂ q = 1 ∧ 3 ∣ a q) := by
    intro q hq2 hqne3
    have hlin : 1 ≤ c₂ q ∧ 1 ≤ e q ∧ σ 1 (q ^ (2 * e q)) = P.p ^ a q * k q ∧ Odd (k q) ∧
        ((q : ℤ) ^ c₂ q) ∣ (((q : ℤ) - 1) * k q) * (P.p : ℤ) ^ a q + 1 :=
      notwo_pivot_linear_dvd P (Finset.mem_filter.1 hq2).1 hF2_dvd hF2pos (Finset.mem_filter.1 hq2).2
    obtain ⟨hc1, _, _, hk_odd, hM⟩ := hlin
    have hΦ3 : ((q : ℤ) ^ c₂ q) ∣ (P.p : ℤ) ^ 2 + P.p + 1 := by
      have h := Int.natCast_dvd_natCast.2 (Nat.ordProj_dvd F₂ q); dsimp only [F₂] at h; push_cast at h; exact h
    exact notwo_no_cube_q_dvd_F2 (hS2pr q hq2) (hq5_of hq2 hqne3) hc1 (kq_pos (hS2pr q hq2)) hk_odd hM hΦ3
  have hE2info : ∀ q ∈ E₂, c₂ q = 1 ∧ 3 ∣ a q ∧ Odd (a q) ∧ 3 ≤ a q ∧ σ 1 (q ^ (2 * e q)) = P.p ^ a q := by
    intro q hqE; obtain ⟨hq2, hqne3, hk1⟩ := Finset.mem_filter.1 hqE
    have hqp := hS2pr q hq2; have hqm := (Finset.mem_filter.1 (Finset.mem_filter.1 hq2).1).1
    have hσq : σ 1 (q ^ (2 * e q)) = P.p ^ a q := by
      have h := (Nat.mul_div_cancel' (Nat.ordProj_dvd (σ 1 (q ^ (2 * e q))) P.p)).symm
      change σ 1 (q ^ (2 * e q)) = P.p ^ a q * k q at h; rw [hk1, mul_one] at h; exact h
    have hc3 : c₂ q = 1 ∧ 3 ∣ a q := by
      rcases hper_ge5 q hq2 hqne3 with hlt | ⟨_, hc1, h3a⟩
      · rw [hk1, one_pow] at hlt; have := Nat.one_le_pow (c₂ q) q hqp.pos; omega
      · exact ⟨hc1, h3a⟩
    have ha_odd : Odd (a q) := by
      rcases Nat.even_or_odd (a q) with ⟨r, hr⟩ | ho
      · have he1 : 1 ≤ e q := Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm)
        exact (no_sq_sigma_prime_pow_even_of_prime_ge_five hqp (hq5_of hq2 hqne3) (odd_two_mul_add_one (e q))
          (by omega) (by rw [Nat.add_sub_cancel, hσq, hr, ← two_mul, mul_comm 2 r, pow_mul])).elim
      · exact ho
    have ha3 : 3 ≤ a q := by obtain ⟨t, _⟩ := hc3.2; obtain ⟨r, _⟩ := ha_odd; omega
    exact ⟨hc3.1, hc3.2, ha_odd, ha3, hσq⟩
  have hH2eq : H₂ = (∏ q ∈ E₂, q) * H₂' := by
    rw [show H₂ = (∏ q ∈ S₂ \ E₂, q ^ c₂ q) * ∏ q ∈ E₂, q ^ c₂ q from (Finset.prod_sdiff hE2sub).symm, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun q hq => by rw [(hE2info q hq).1, pow_one]
  have hH2'le : H₂' ≤ 3 * K₂ ^ 3 := by
    have hK2sdiff : ∏ q ∈ S₂ \ E₂, (k q) ^ 3 ≤ K₂ ^ 3 := by
      rw [← Finset.prod_pow]; exact notwo_prod_sub_le Finset.sdiff_subset fun q hq => Nat.one_le_pow 3 _ (kq_pos (hS2pr q hq))
    have hnot3 : ∀ q ∈ S₂ \ E₂, q ≠ 3 → q ^ c₂ q ≤ (k q) ^ 3 := fun q hq hne3 => by
      obtain ⟨hq2, hqnE⟩ := Finset.mem_sdiff.1 hq
      rcases hper_ge5 q hq2 hne3 with hlt | ⟨h1, _, _⟩
      · exact hlt.le
      · exact (hqnE (Finset.mem_filter.2 ⟨hq2, hne3, h1⟩)).elim
    by_cases h3 : 3 ∈ S₂ \ E₂
    · have hc3 : c₂ 3 = 1 := (notwo_three_mem_pivotSet_mod_twelve P (Finset.mem_filter.1 (Finset.mem_sdiff.1 h3).1).1).2.2.2
      have hk3 : 1 ≤ (k 3) ^ 3 := Nat.one_le_pow 3 _ (kq_pos (hS2pr 3 (Finset.mem_sdiff.1 h3).1))
      calc H₂' = 3 ^ c₂ 3 * ∏ q ∈ (S₂ \ E₂).erase 3, q ^ c₂ q := (Finset.mul_prod_erase _ _ h3).symm
        _ ≤ (3 * (k 3) ^ 3) * ∏ q ∈ (S₂ \ E₂).erase 3, (k q) ^ 3 := Nat.mul_le_mul (by rw [hc3, pow_one]; omega)
            (Finset.prod_le_prod fun q hq => hnot3 q (Finset.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq))
        _ = 3 * ∏ q ∈ S₂ \ E₂, (k q) ^ 3 := by rw [mul_assoc, Finset.mul_prod_erase (S₂ \ E₂) (fun q => (k q) ^ 3) h3]
        _ ≤ 3 * K₂ ^ 3 := Nat.mul_le_mul_left 3 hK2sdiff
    · exact le_trans ((Finset.prod_le_prod fun q hq => hnot3 q hq (fun h => h3 (h ▸ hq))).trans hK2sdiff) (by omega)
  exact ⟨Finset.prod_pos fun q hq => pow_pos (hS2pr q hq).pos _, Finset.prod_pos fun q hq => pow_pos (hS2pr q (Finset.mem_sdiff.1 hq).1).pos _,
    Finset.prod_pos fun q hq => kq_pos (hS2pr q hq), hH2leF2, le_trans (Nat.mul_le_mul_left 25 hH2leF2) (by dsimp only [F₂]; nlinarith),
    hH2eq, hH2'le, by change H₂ ≤ 3 * (∏ q ∈ E₂, q) * K₂ ^ 3; rw [hH2eq, mul_comm 3, mul_assoc]; exact Nat.mul_le_mul_left _ hH2'le, hE2info⟩

/-! ### Block 4 — World record for `P.α = 5` (`L10`) -/

private theorem notwo_cube_elim {K₀ K₁ K₂ H₀ H₁ H₂ p m q₀ c₀ d₀ c₂ d₂ e₀ e₁ e₂ r : ℕ}
    (hmaster : K₀ * K₁ * K₂ * p ^ 10 < 4 * H₀ * H₁ * H₂ * m ^ 2)
    (h0 : c₀ * H₀ ^ 3 ≤ d₀ * p ^ e₀ * K₀ ^ 3) (h1 : H₁ ^ 3 ≤ p ^ e₁ * K₁ ^ 3)
    (h2 : c₂ * H₂ ^ 3 ≤ d₂ * p ^ e₂ * q₀ ^ r * K₂ ^ 3) (hc : 0 < c₀ * c₂) (he : e₀ + e₁ + e₂ ≤ 30) :
    (c₀ * c₂) * p ^ (30 - (e₀ + e₁ + e₂)) < (64 * d₀ * d₂) * q₀ ^ r * m ^ 6 := by
  have hp30 : p ^ (e₀ + e₁ + e₂) * p ^ (30 - (e₀ + e₁ + e₂)) = p ^ 30 := by rw [← pow_add, Nat.add_sub_of_le he]
  refine Nat.lt_of_mul_lt_mul_left (a := (K₀ * K₁ * K₂) ^ 3 * p ^ (e₀ + e₁ + e₂)) ?_
  calc ((K₀ * K₁ * K₂) ^ 3 * p ^ (e₀ + e₁ + e₂)) * ((c₀ * c₂) * p ^ (30 - (e₀ + e₁ + e₂)))
      = (c₀ * c₂) * (K₀ * K₁ * K₂ * p ^ 10) ^ 3 := by simp only [mul_pow, ← pow_mul, show 10 * 3 = 30 by decide]; rw [← hp30]; ring
    _ < 64 * m ^ 6 * ((c₀ * H₀ ^ 3) * H₁ ^ 3 * (c₂ * H₂ ^ 3)) := by
        simpa only [show 64 * m ^ 6 * ((c₀ * H₀ ^ 3) * H₁ ^ 3 * (c₂ * H₂ ^ 3)) = (c₀ * c₂) * (4 * H₀ * H₁ * H₂ * m ^ 2) ^ 3 by ring]
          using Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hmaster (by decide : 3 ≠ 0)) hc
    _ ≤ 64 * m ^ 6 * ((d₀ * p ^ e₀ * K₀ ^ 3) * (p ^ e₁ * K₁ ^ 3) * (d₂ * p ^ e₂ * q₀ ^ r * K₂ ^ 3)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2)
    _ = ((K₀ * K₁ * K₂) ^ 3 * p ^ (e₀ + e₁ + e₂)) * ((64 * d₀ * d₂) * q₀ ^ r * m ^ 6) := by rw [pow_add, pow_add]; ring

private theorem notwo_p7_of_q0_bound {p m q₀ A B E r d : ℕ} (hp5 : 5 ≤ p)
    (hq0 : q₀ ^ 4 < p ^ 3) (hstep : A * p ^ E < B * q₀ ^ r * m ^ 6)
    (hd : 84 + 3 * r + d ≤ 4 * E) (hC : B ^ 4 ≤ A ^ 4 * 5 ^ d * 6 ^ 12) :
    p ^ 7 < 6 * m ^ 2 := by
  have h1 : A ^ 4 * p ^ (4 * E) < B ^ 4 * m ^ 24 * p ^ (3 * r) :=
    calc A ^ 4 * p ^ (4 * E) = (A * p ^ E) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm E 4]
      _ < (B * q₀ ^ r * m ^ 6) ^ 4 := Nat.pow_lt_pow_left hstep (by decide)
      _ = B ^ 4 * m ^ 24 * (q₀ ^ 4) ^ r := by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 4]; ring
      _ ≤ B ^ 4 * m ^ 24 * p ^ (3 * r) := Nat.mul_le_mul_left _ (by rw [pow_mul p 3 r]; exact Nat.pow_le_pow_left hq0.le r)
  exact lt_of_pow_lt_pow_nat (Nat.lt_of_mul_lt_mul_left (a := A ^ 4 * 5 ^ d * p ^ (3 * r)) (by
    calc (A ^ 4 * 5 ^ d * p ^ (3 * r)) * (p ^ 7) ^ 12 = A ^ 4 * 5 ^ d * p ^ 84 * p ^ (3 * r) := by rw [← pow_mul]; ring
      _ ≤ A ^ 4 * p ^ d * p ^ 84 * p ^ (3 * r) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp5 d)))
      _ = A ^ 4 * p ^ (84 + 3 * r + d) := by rw [mul_assoc (A ^ 4), ← pow_add, mul_assoc (A ^ 4), ← pow_add]; congr 2; omega
      _ ≤ A ^ 4 * p ^ (4 * E) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd)
      _ < B ^ 4 * m ^ 24 * p ^ (3 * r) := h1
      _ ≤ (A ^ 4 * 5 ^ d * 6 ^ 12) * m ^ 24 * p ^ (3 * r) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)
      _ = (A ^ 4 * 5 ^ d * p ^ (3 * r)) * (6 * m ^ 2) ^ 12 := by rw [mul_pow, ← pow_mul]; ring))

/-- **L10 (World record at `P.α = 5`, arbitrary `|S_p|`)**:
`P.p ^ 7 < 6 * P.m ^ 2 ∧ P.p ^ 12 < 6 * n`. -/
theorem notwo_D2_alpha_five_world_record {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) (hα5 : P.α = 5) :
    P.p ^ 7 < 6 * P.m ^ 2 ∧ P.p ^ 12 < 6 * n := by
  classical
  have _ := hperf; have hp := P.hp_prime; have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set F₀ := (P.p + 1) / 2; set F₁ := P.p ^ 2 - P.p + 1; set F₂ := P.p ^ 2 + P.p + 1
  have hF0pos : 0 < F₀ := by dsimp only [F₀]; omega
  have hF1pos : 0 < F₁ := Nat.succ_pos _; have hF2pos : 0 < F₂ := Nat.succ_pos _
  have hsv : P.s * P.v ^ 2 = F₀ * F₁ * F₂ := by
    have h := notwo_h_eq_F0_F1_F2_Q6 P (by omega); rw [hα5] at h
    simpa only [show (5 + 1) / 6 = 1 by decide, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one] using h
  set Sp := pivotSet P; have hSpr : ∀ q ∈ Sp, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)
  set e := fun q => P.m.factorization q; set a := fun q => (σ 1 (q ^ (2 * e q))).factorization P.p; set k := fun q => σ 1 (q ^ (2 * e q)) / P.p ^ a q
  set H := ∏ q ∈ Sp, q ^ (P.s * P.v ^ 2).factorization q; set K := ∏ q ∈ Sp, k q
  obtain ⟨hsum_a, hA2⟩ := notwo_pivot_factorization_Sp hodd P
  change ∑ q ∈ Sp, a q = P.α at hsum_a; change K * (P.p ^ P.α) ^ 2 < 4 * H * P.m ^ 2 at hA2; rw [hα5] at hsum_a hA2
  set S₀ := Sp.filter (fun q => q ∣ F₀); set S₁ := Sp.filter (fun q => q ∣ F₁); set S₂ := Sp.filter (fun q => q ∣ F₂)
  set H₀' := ∏ q ∈ S₀, q ^ F₀.factorization q; set H₁ := ∏ q ∈ S₁, q ^ F₁.factorization q; set H₂ := ∏ q ∈ S₂, q ^ F₂.factorization q
  set K₀ := ∏ q ∈ S₀, k q; set K₁ := ∏ q ∈ S₁, k q; set K₂ := ∏ q ∈ S₂, k q
  set E₂ := S₂.filter (fun q => q ≠ 3 ∧ k q = 1); set H₂' := ∏ q ∈ S₂ \ E₂, q ^ F₂.factorization q
  obtain ⟨_, _, _, _, _, h5H0cube, _, hH0le1⟩ := notwo_H0_sharp_bounds hodd P
  obtain ⟨_, _, _, _, _, hH1cube, _⟩ := notwo_H1_cube_bound hodd P ⟨F₀ * F₂, by rw [hsv]; ring⟩
  obtain ⟨_, _, _, _, h25H2, hH2eq, hH2'le, _, hE2info⟩ := notwo_H2_cube_bound hodd P ⟨F₀ * F₁, by rw [hsv]; ring⟩
  change 5 * H₀' ^ 3 ≤ 3 * P.p * K₀ ^ 3 at h5H0cube; change ∑ q ∈ S₀, a q ≤ 1 → 3 * H₀' ≤ 4 * K₀ at hH0le1; change H₁ ^ 3 < P.p ^ 4 * K₁ ^ 3 at hH1cube
  change 25 * H₂ ≤ 31 * P.p ^ 2 at h25H2; change H₂ = (∏ q ∈ E₂, q) * H₂' at hH2eq; change H₂' ≤ 3 * K₂ ^ 3 at hH2'le
  change ∀ q ∈ E₂, F₂.factorization q = 1 ∧ 3 ∣ a q ∧ Odd (a q) ∧ 3 ≤ a q ∧ σ 1 (q ^ (2 * e q)) = P.p ^ a q at hE2info
  obtain ⟨hd01, hd02, hd12⟩ := notwo_S0_S1_S2_disjoint hodd P
  have hHsplit : H = H₀' * H₁ * H₂ := by
    dsimp only [H, H₀', H₁, H₂, S₀, S₁, S₂]
    rw [hsv, notwo_prod_fac_mul _ (mul_ne_zero hF0pos.ne' hF1pos.ne') hF2pos.ne', notwo_prod_fac_mul _ hF0pos.ne' hF1pos.ne',
      notwo_prod_filter_fac, notwo_prod_filter_fac, notwo_prod_filter_fac]
  have hunion : S₀ ∪ S₁ ∪ S₂ ⊆ Sp :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hd01_2 : Disjoint (S₀ ∪ S₁) S₂ := Finset.disjoint_union_left.2 ⟨hd02, hd12⟩
  have hK012leK : K₀ * K₁ * K₂ ≤ K := by
    dsimp only [K, K₀, K₁, K₂]; rw [← Finset.prod_union hd01, ← Finset.prod_union hd01_2]
    exact notwo_prod_sub_le hunion fun q hq => kq_pos (hSpr q hq)
  have hsum012 : (∑ q ∈ S₀, a q) + (∑ q ∈ S₁, a q) + (∑ q ∈ S₂, a q) ≤ 5 := by
    rw [← Finset.sum_union hd01, ← Finset.sum_union hd01_2, ← hsum_a]; exact Finset.sum_le_sum_of_subset hunion
  have hmaster : K₀ * K₁ * K₂ * P.p ^ 10 < 4 * H₀' * H₁ * H₂ * P.m ^ 2 :=
    calc K₀ * K₁ * K₂ * P.p ^ 10 = (K₀ * K₁ * K₂) * (P.p ^ 5) ^ 2 := by ring
      _ ≤ K * (P.p ^ 5) ^ 2 := Nat.mul_le_mul_right _ hK012leK
      _ < 4 * H₀' * H₁ * H₂ * P.m ^ 2 := by simpa only [hHsplit, mul_assoc] using hA2
  have ha1 : ∀ q ∈ Sp, 1 ≤ a q := fun q hq => Nat.Prime.factorization_pos_of_dvd hp (notwo_sigma_pos (hSpr q hq) _).ne' (Finset.mem_filter.1 hq).2
  have hE2card : E₂.card ≤ 1 := by
    have : 3 * E₂.card ≤ 5 := calc
      3 * E₂.card = ∑ _q ∈ E₂, 3 := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ q ∈ E₂, a q := Finset.sum_le_sum fun q hq => (hE2info q hq).2.2.2.1
      _ ≤ ∑ q ∈ Sp, a q := Finset.sum_le_sum_of_subset ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      _ = 5 := hsum_a
    omega
  have hp7 : P.p ^ 7 < 6 * P.m ^ 2 := by
    rcases Finset.eq_empty_or_nonempty E₂ with hE | ⟨q₀, hq₀⟩
    · have h625H2 : 625 * H₂ ^ 3 ≤ 2883 * P.p ^ 4 * 1 ^ 0 * K₂ ^ 3 :=
        calc 625 * H₂ ^ 3 = (25 * H₂) ^ 2 * H₂ := by ring
          _ ≤ (31 * P.p ^ 2) ^ 2 * (3 * K₂ ^ 3) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left h25H2 2) (by rw [hH2eq, hE, Finset.prod_empty, one_mul]; exact hH2'le)
          _ = 2883 * P.p ^ 4 * 1 ^ 0 * K₂ ^ 3 := by ring
      exact notwo_p7_of_q0_bound (q₀ := 1) (r := 0) (d := 0) hp5 (lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hp5 3))
        (notwo_cube_elim hmaster (e₀ := 1) (by simpa only [pow_one] using h5H0cube) hH1cube.le h625H2 (by decide) (by decide))
        (by decide) (by norm_num)
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (le_antisymm hE2card (Finset.card_pos.2 ⟨q₀, hq₀⟩))
      have hE2eq : E₂ = {q₀} := (Finset.mem_singleton.1 (hr ▸ hq₀)) ▸ hr
      have hq0S2 : q₀ ∈ S₂ := (Finset.mem_filter.1 hq₀).1
      have hq0Sp : q₀ ∈ Sp := (Finset.mem_filter.1 hq0S2).1; have hq0p : q₀.Prime := hSpr q₀ hq0Sp
      obtain ⟨_, h3a0, _, ha0ge3, hσq0⟩ := hE2info q₀ hq₀
      have ha0le5 : a q₀ ≤ 5 := hsum_a ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq0Sp
      have ha0eq3 : a q₀ = 3 := by obtain ⟨t, _⟩ := h3a0; omega
      have hq0_4 : q₀ ^ 4 < P.p ^ 3 := by
        rw [ha0eq3] at hσq0
        have he1 : 1 ≤ e q₀ := Nat.Prime.factorization_pos_of_dvd hq0p hmpos.ne' (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.1 hq0Sp).1)
        have he2 : 2 ≤ e q₀ := by
          by_contra hlt; have heq : e q₀ = 1 := by omega
          rw [heq, mul_one, sigma_one_apply_prime_pow hq0p, show ∑ i ∈ Finset.range (2 + 1), q₀ ^ i = q₀ ^ 2 + q₀ + 1 by
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring] at hσq0
          exact notwo_phi3_prime_ne_cube hq0p hp5 hσq0
        obtain ⟨j, hj⟩ : ∃ j, 2 * e q₀ = j + 1 := ⟨2 * e q₀ - 1, by omega⟩
        exact lt_of_le_of_lt (Nat.pow_le_pow_right hq0p.pos (by omega : 4 ≤ 2 * e q₀))
          (hσq0 ▸ by rw [hj, notwo_sigma_pow_succ hq0p]; have := notwo_sigma_pos hq0p j; omega)
      have hH2q0 : H₂ = q₀ * H₂' := by rw [hH2eq, hE2eq, Finset.prod_singleton]
      have hrem : (∑ q ∈ S₀, a q) + (∑ q ∈ S₁, a q) + (∑ q ∈ S₂.erase q₀, a q) ≤ 2 := by have := (Finset.add_sum_erase S₂ a hq0S2).symm; omega
      rcases Finset.eq_empty_or_nonempty (S₂.erase q₀) with hS2e | ⟨q₁, hq₁⟩
      · have hS2eq : S₂ = {q₀} := by
          ext q; simp only [Finset.mem_singleton]
          exact ⟨fun hq => by_contra fun hne => Finset.notMem_empty q (hS2e ▸ Finset.mem_erase.2 ⟨hne, hq⟩), fun h => h ▸ hq0S2⟩
        have hH2'1 : H₂' = 1 := by simp only [H₂', hS2eq, hE2eq, Finset.sdiff_self, Finset.prod_empty]
        have hK21 : K₂ = 1 := by rw [show K₂ = k q₀ by simp only [K₂, hS2eq, Finset.prod_singleton]]; exact (Finset.mem_filter.1 hq₀).2.2
        have hH2b : 1 * H₂ ^ 3 ≤ 1 * P.p ^ 0 * q₀ ^ 3 * K₂ ^ 3 := by simp only [hH2q0, hH2'1, hK21, pow_zero, one_pow, one_mul, mul_one]; exact le_refl _
        exact notwo_p7_of_q0_bound (r := 3) (d := 0) hp5 hq0_4
          (notwo_cube_elim hmaster (e₀ := 1) (by simpa only [pow_one] using h5H0cube) hH1cube.le hH2b (by decide) (by decide)) (by decide) (by norm_num)
      · have hS2e1 := le_trans (ha1 q₁ (Finset.filter_subset _ _ (Finset.mem_of_mem_erase hq₁))) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hq₁)
        have hsum01 : (∑ q ∈ S₀, a q) + (∑ q ∈ S₁, a q) ≤ 1 := by omega
        have h625H2 : 625 * H₂ ^ 3 ≤ 2883 * P.p ^ 4 * q₀ ^ 1 * K₂ ^ 3 :=
          calc 625 * H₂ ^ 3 = (25 * H₂) ^ 2 * (q₀ * H₂') := by rw [← hH2q0]; ring
            _ ≤ (31 * P.p ^ 2) ^ 2 * (q₀ * (3 * K₂ ^ 3)) := Nat.mul_le_mul (Nat.pow_le_pow_left h25H2 2) (Nat.mul_le_mul_left q₀ hH2'le)
            _ = 2883 * P.p ^ 4 * q₀ ^ 1 * K₂ ^ 3 := by ring
        rcases Finset.eq_empty_or_nonempty S₀ with hS0e | ⟨r₀, hr₀⟩
        · have hH0b : 1 * H₀' ^ 3 ≤ 1 * P.p ^ 0 * K₀ ^ 3 := by simp only [H₀', K₀, hS0e, Finset.prod_empty, pow_zero, one_pow, mul_one, le_refl]
          exact notwo_p7_of_q0_bound (r := 1) (d := 1) hp5 hq0_4 (notwo_cube_elim hmaster hH0b hH1cube.le h625H2 (by decide) (by decide)) (by decide) (by norm_num)
        · have hS0ge1 := le_trans (ha1 r₀ (Finset.filter_subset _ _ hr₀)) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr₀)
          have hS1e : S₁ = ∅ := by
            by_contra hne; obtain ⟨r₁, hr₁⟩ := Finset.ne_empty_iff_nonempty.1 hne
            have := le_trans (ha1 r₁ (Finset.filter_subset _ _ hr₁)) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr₁); omega
          have h27H0 : 27 * H₀' ^ 3 ≤ 64 * P.p ^ 0 * K₀ ^ 3 := by
            simpa only [show (3 * H₀') ^ 3 = 27 * H₀' ^ 3 by ring, show (4 * K₀) ^ 3 = 64 * P.p ^ 0 * K₀ ^ 3 by ring]
              using Nat.pow_le_pow_left (hH0le1 (by omega)) 3
          have hH1b : H₁ ^ 3 ≤ P.p ^ 0 * K₁ ^ 3 := by simp only [H₁, K₁, hS1e, Finset.prod_empty, pow_zero, one_pow, mul_one, le_refl]
          exact notwo_p7_of_q0_bound (r := 1) (d := 4) hp5 hq0_4 (notwo_cube_elim hmaster h27H0 hH1b h625H2 (by decide) (by decide)) (by decide) (by norm_num)
  refine ⟨hp7, ?_⟩
  calc P.p ^ 12 = P.p ^ 5 * P.p ^ 7 := by ring
    _ < P.p ^ 5 * (6 * P.m ^ 2) := Nat.mul_lt_mul_of_pos_left hp7 (pow_pos hp.pos 5)
    _ = 6 * (P.p ^ P.α * P.m ^ 2) := by rw [hα5]; ring
    _ = 6 * n := by conv_rhs => rw [P.hn_eq]

/-! ### Block 5 — Anti-spoof filter (`descartesSpoof`) -/

/-- **Anti-spoof filter (`descartesSpoof`)**: certifies `22021⁷ > 6 · 3003²` while `¬ Prime 22021` and `1 % 12 ≠ 5`. -/
theorem descartesSpoof_dris_sharp_filter :
    IsSpoofPerfect descartesSpoof ∧
    (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 ∧
    3 ∈ (3003 : ℕ).primeFactors ∧
    22021 % 12 = 1 ∧
    6 * 3003 ^ 2 < 22021 ^ 7 ∧
    6 * (spoofValue descartesSpoof).natAbs < 22021 ^ 12 ∧
    22021 = 19 ^ 2 * 61 ∧
    ¬ Nat.Prime 22021 ∧
    (1 : ℕ) % 12 ≠ 5 := by
  have hval : (spoofValue descartesSpoof).natAbs = 22021 * 3003 ^ 2 := by unfold descartesSpoof spoofValue; norm_num
  have h7 : 6 * 3003 ^ 2 < 22021 ^ 7 := by norm_num
  refine ⟨descartesSpoof_isSpoofPerfect, hval, Nat.mem_primeFactors.2 ⟨Nat.prime_three, by norm_num, by norm_num⟩,
    by decide, h7, ?_, by norm_num, by norm_num, by decide⟩
  rw [hval]
  calc 6 * (22021 * 3003 ^ 2) = 22021 * (6 * 3003 ^ 2) := by ring
    _ < 22021 * 22021 ^ 7 := Nat.mul_lt_mul_of_pos_left h7 (by decide)
    _ ≤ 22021 ^ 12 := by rw [show 22021 * 22021 ^ 7 = 22021 ^ 8 by ring]; exact Nat.pow_le_pow_right (by decide) (by decide)

end Strategy.Proofs
