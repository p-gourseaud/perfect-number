module

public import Strategy.CanonicalForm
public import Strategy.Proofs.NoTwoCycleDris
public import Strategy.Proofs.NoTwoCycleDrisD1
public import Mathlib.Data.Nat.Factorization.Basic
import Strategy.Proofs.EisensteinPhi3
import Strategy.Proofs.EisensteinDescent
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Zify

/-!
# Cyclotomic Resultants & Sharp Universal `F₀` Bounds (`NoTwoCycleDrisResultant`)

Quadratic reciprocity at `3`, sharp `F₀` bounds (`L1`–`L2`), universal record (`L3`),
cyclotomic resultants (`L4`), cube classification (`L5`), `c = 2`, `c = 5` in `ℤ[ω]`,
`(7, 3)/(7, 5)` kills, and `L6` (`q ^ c < k³`).
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Finset Strategy
open scoped sigma

/-! ### Block 1 — Quadratic reciprocity at `3` and pivot prime exclusions -/

private theorem zmod3_not_sq_two : ∀ x : ZMod 3, (2 : ZMod 3) ≠ x * x := by decide
private theorem zmod5_phi6_ne_zero : ∀ x : ZMod 5, x ^ 2 - x + 1 ≠ 0 := by decide

/-- If `3 ∈ pivotSet P`, quadratic reciprocity forces `P.p % 12 = 1`, `13 ≤ P.p`, and
`v₃(P.p² + P.p + 1) = 1`. -/
theorem notwo_three_mem_pivotSet_mod_twelve {n : ℕ} (P : OddPerfectParams n)
    (h3 : 3 ∈ pivotSet P) :
    P.p % 12 = 1 ∧ P.p % 3 = 1 ∧ 13 ≤ P.p ∧ (P.p ^ 2 + P.p + 1).factorization 3 = 1 := by
  have hp := P.hp_prime; set e := P.m.factorization 3
  have hid := notwo_sigma_mul_pred_int Nat.prime_three (2 * e); push_cast at hid
  have hsqZ : (P.p : ℤ) ∣ ((3 : ℤ) ^ (e + 1)) ^ 2 - 3 := by
    rw [show ((3 : ℤ) ^ (e + 1)) ^ 2 - 3 = 3 * (((σ 1 (3 ^ (2 * e)) : ℕ) : ℤ) * 2) by rw [hid]; ring]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 (Finset.mem_filter.1 h3).2) 2) 3
  have : Fact P.p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hsqp := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one P.hp4 (by decide)).1 (by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.p).2 hsqZ; push_cast at h0
    exact ⟨(3 : ZMod P.p) ^ (e + 1), by linear_combination -h0⟩ : IsSquare ((3 : ℕ) : ZMod P.p))
  have hpnd3 : ¬ 3 ∣ P.p := fun hd => by
    have := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm; have := P.hp4; omega
  have hp3 : P.p % 3 = 1 := by
    rcases (by omega : P.p % 3 = 1 ∨ P.p % 3 = 2) with h1 | h2
    · exact h1
    · rw [← ZMod.natCast_mod, h2] at hsqp; rcases hsqp with ⟨x, hx⟩; exact (zmod3_not_sq_two x hx).elim
  have hfac3 : (P.p ^ 2 + P.p + 1).factorization 3 = 1 := by
    obtain ⟨t, ht⟩ : ∃ t, P.p = 3 * t + 1 := ⟨P.p / 3, by omega⟩
    have hid3 : P.p ^ 2 + P.p + 1 = 3 + 9 * (t ^ 2 + t) := by rw [ht]; ring
    have hpos : P.p ^ 2 + P.p + 1 ≠ 0 := by positivity
    have h1 := (Nat.prime_three.pow_dvd_iff_le_factorization hpos).1 (by rw [pow_one, hid3]; omega)
    have h2 : ¬ 2 ≤ (P.p ^ 2 + P.p + 1).factorization 3 := fun h =>
      (by rw [hid3]; omega : ¬ 3 ^ 2 ∣ P.p ^ 2 + P.p + 1) ((Nat.prime_three.pow_dvd_iff_le_factorization hpos).2 h)
    omega
  exact ⟨by have := P.hp4; omega, hp3, by have := hp.two_le; have := P.hp4; omega, hfac3⟩

/-- If `3 ∈ pivotSet P`, then `3 ∤ (P.p + 1) / 2`. -/
theorem notwo_three_not_dvd_F0_of_mem_pivotSet {n : ℕ} (P : OddPerfectParams n)
    (h3 : 3 ∈ pivotSet P) : ¬ 3 ∣ (P.p + 1) / 2 := by
  have := (notwo_three_mem_pivotSet_mod_twelve P h3).1; omega

/-- If `3 ∈ pivotSet P`, then `3 ∤ P.p² - P.p + 1`. -/
theorem notwo_three_not_dvd_F1_of_mem_pivotSet {n : ℕ} (P : OddPerfectParams n)
    (h3 : 3 ∈ pivotSet P) : ¬ 3 ∣ P.p ^ 2 - P.p + 1 := by
  have hp3 := (notwo_three_mem_pivotSet_mod_twelve P h3).2.1
  have hple : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
  obtain ⟨t, ht⟩ : ∃ t, P.p = 3 * t + 1 := ⟨P.p / 3, by omega⟩
  have : P.p ^ 2 - P.p + 1 = 3 * (3 * t ^ 2 + t) + 1 := by zify [hple]; rw [ht]; push_cast; ring
  omega

/-- Every pivot prime dividing `P.p² - P.p + 1` satisfies `7 ≤ q`. -/
theorem notwo_seven_le_of_dvd_F1 {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n)
    {q : ℕ} (hq : q ∈ pivotSet P) (hdvd : q ∣ P.p ^ 2 - P.p + 1) : 7 ≤ q := by
  have hqm := (Finset.mem_filter.1 hq).1; have hqp := Nat.prime_of_mem_primeFactors hqm
  have hmn : P.m ∣ n := (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
  obtain ⟨t, ht⟩ := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans hmn)
  have hne3 : q ≠ 3 := fun h => notwo_three_not_dvd_F1_of_mem_pivotSet P (h ▸ hq) (h ▸ hdvd)
  have hne5 : q ≠ 5 := by
    rintro rfl; have hple : P.p ≤ P.p ^ 2 := by nlinarith [P.hp_prime.two_le]
    have h0 := (ZMod.natCast_eq_zero_iff _ 5).2 hdvd
    rw [Nat.cast_add, Nat.cast_sub hple, Nat.cast_pow, Nat.cast_one] at h0
    exact zmod5_phi6_ne_zero (P.p : ZMod 5) h0
  have := hqp.two_le; omega

/-! ### Block 2 — Sharp `F₀` bounds (`L1`, `L2`) and universal record (`L3`) -/

/-- **L1 (Per-prime sharp `F₀` bounds)**: `(q ^ c)² < k³ ∧ 5 * q ^ c < k²`. -/
theorem notwo_F0_prime_sharp_bounds {q c a k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hk_odd : Odd k)
    (hcase : (notwoJ q c a k ∧ q ^ c = (q - 1) * k + 1) ∨ (¬ notwoJ q c a k ∧ 3 * q ^ c ≤ 4 * k))
    (hdvd : ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k + 1 ∨ ((q : ℤ) ^ c) ∣ ((q : ℤ) - 1) * k - 1) :
    (q ^ c) ^ 2 < k ^ 3 ∧ 5 * q ^ c < k ^ 2 := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  rcases hcase with ⟨hJ, heq⟩ | ⟨_, hle⟩
  · have hc3 : 3 ≤ c := by
      have hc2 := hJ.2.1; by_contra hlt; have hc_eq : c = 2 := by omega
      subst hc_eq
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q - 1)
        (show (q - 1) * k = (q - 1) * (q + 1) by zify [show 1 ≤ q by omega] at heq ⊢; linarith)
      obtain ⟨r, _⟩ := hqodd; obtain ⟨t, _⟩ := hk_odd; omega
    have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1, mul_one, Nat.sub_add_cancel (by omega : 1 ≤ q)] at heq
      have := lt_of_lt_of_le (by nlinarith : q < q ^ 2) (Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ c))
      omega
    have hpow_lt : q ^ (c - 1) < k := Nat.lt_of_mul_lt_mul_left (a := q) (by
      rw [← pow_succ', Nat.sub_add_cancel hc, heq]; zify [show 1 ≤ q by omega]; nlinarith)
    refine ⟨calc (q ^ c) ^ 2 = q ^ (2 * c) := by rw [← pow_mul, mul_comm]
        _ ≤ (q ^ (c - 1)) ^ 3 := by rw [← pow_mul, mul_comm]; exact Nat.pow_le_pow_right hq.pos (by omega)
        _ < k ^ 3 := Nat.pow_lt_pow_left hpow_lt (by decide), ?_⟩
    have h1 : q ^ (c - 2) * q ^ c = (q ^ (c - 1)) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; omega
    have h2 : 5 ≤ q ^ (c - 2) := le_trans hq5 (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos (show 1 ≤ c - 2 by omega))
    exact lt_of_le_of_lt (h1 ▸ Nat.mul_le_mul_right _ h2) (Nat.pow_lt_pow_left hpow_lt (by decide))
  · have hqc5 : 5 ≤ q ^ c := le_trans hq5 (by simpa only [pow_one] using Nat.pow_le_pow_right hq.pos hc)
    have hk5 : 5 ≤ k := by obtain ⟨t, _⟩ := hk_odd; omega
    have hsq := Nat.pow_le_pow_left hle 2
    refine ⟨Nat.lt_of_mul_lt_mul_left (a := 9) (by nlinarith), ?_⟩
    by_cases hc2 : 2 ≤ c
    · have hqc25 : 25 ≤ q ^ c := le_trans (by nlinarith : 25 ≤ q ^ 2) (Nat.pow_le_pow_right hq.pos hc2)
      refine Nat.lt_of_mul_lt_mul_left (a := 16) ?_
      calc 16 * (5 * q ^ c) < 9 * 25 * q ^ c := by omega
        _ ≤ (3 * q ^ c) ^ 2 := by rw [show (3 * q ^ c) ^ 2 = 9 * q ^ c * q ^ c by ring]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hqc25)
        _ ≤ 16 * k ^ 2 := by simpa only [show 16 * k ^ 2 = (4 * k) ^ 2 by ring] using hsq
    · have hc1 : c = 1 := by omega
      subst hc1; rw [pow_one] at hdvd ⊢
      have hkm : ∃ sgn : ℤ, (sgn = -1 ∨ sgn = 1) ∧ (q : ℤ) ∣ (k : ℤ) + sgn := by
        rcases hdvd with hp | hm
        · exact ⟨-1, Or.inl rfl, by have h := dvd_sub (dvd_mul_right (q : ℤ) (k : ℤ)) hp; rwa [show (q : ℤ) * k - (((q : ℤ) - 1) * k + 1) = (k : ℤ) + -1 by ring] at h⟩
        · exact ⟨1, Or.inr rfl, by have h := dvd_sub (dvd_mul_right (q : ℤ) (k : ℤ)) hm; rwa [show (q : ℤ) * k - (((q : ℤ) - 1) * k - 1) = (k : ℤ) + 1 by ring] at h⟩
      obtain ⟨sgn, hsgn, t, ht⟩ := hkm; obtain ⟨aq, haq⟩ := hqodd; obtain ⟨ak, hak⟩ := hk_odd
      have ht_even : (2 : ℤ) ∣ t := by
        have hqt : (k : ℤ) + sgn = 2 * (aq : ℤ) * t + t := by rw [ht, haq]; push_cast; ring
        rcases hsgn with rfl | rfl
        · exact ⟨(ak : ℤ) - aq * t, by rw [hak] at hqt; push_cast at hqt; linarith⟩
        · exact ⟨(ak : ℤ) + 1 - aq * t, by rw [hak] at hqt; push_cast at hqt; linarith⟩
      obtain ⟨r, hr⟩ := ht_even
      have hk2q : 2 * (q : ℤ) - 1 ≤ k := by
        have htpos : 0 < t := by nlinarith [show 0 < (q : ℤ) * t by rcases hsgn with rfl | rfl <;> omega]
        have ht2 : 2 ≤ t := by omega
        rcases hsgn with rfl | rfl <;> nlinarith
      exact_mod_cast (by nlinarith : (5 : ℤ) * q < (k : ℤ) ^ 2)

private theorem notwo_kq_pos {p q e : ℕ} (hq : q.Prime) :
    1 ≤ σ 1 (q ^ (2 * e)) / p ^ (σ 1 (q ^ (2 * e))).factorization p := by
  have hσ := notwo_sigma_pos hq (2 * e)
  have hmul := Nat.mul_div_cancel' (Nat.ordProj_dvd (σ 1 (q ^ (2 * e))) p)
  by_contra h
  rw [Nat.lt_one_iff.1 (not_le.1 h), mul_zero] at hmul; omega

private theorem notwo_h_eq_F0_mul_R {n : ℕ} (P : OddPerfectParams n) :
    P.s * P.v ^ 2 = ((P.p + 1) / 2) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j := by
  have h2t : 2 * ((P.α + 1) / 2) = P.α + 1 := by have := P.hα4; omega
  have h2F0 : 2 * ((P.p + 1) / 2) = P.p + 1 := by have := P.hp4; omega
  refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
  calc 2 * (P.s * P.v ^ 2) = σ 1 (P.p ^ P.α) := by rw [P.hsigma_p]; ring
    _ = (1 + P.p) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j := by
        rw [sigma_one_apply_prime_pow P.hp_prime]; conv_lhs => rw [← h2t]; exact notwo_geom_two P.p _
    _ = 2 * (((P.p + 1) / 2) * ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j) := by
        rw [show 1 + P.p = 2 * ((P.p + 1) / 2) by omega]; ring

/-- **L2 (Aggregate sharp `F₀` bounds)** on `S₀`, `H₀'`, `K₀` for downstream reuse. -/
theorem notwo_H0_sharp_bounds {n : ℕ} (hodd : Odd n) (P : OddPerfectParams n) :
    let F₀ := (P.p + 1) / 2
    let S₀ := (pivotSet P).filter (fun q => q ∣ F₀)
    let H₀' := ∏ q ∈ S₀, q ^ F₀.factorization q
    let K₀ := ∏ q ∈ S₀, (σ 1 (q ^ (2 * P.m.factorization q)) /
      P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
    0 < H₀' ∧ 0 < K₀ ∧ H₀' ≤ F₀ ∧ 5 * H₀' ≤ 3 * P.p ∧
    H₀' ^ 2 ≤ K₀ ^ 3 ∧ 5 * H₀' ^ 3 ≤ 3 * P.p * K₀ ^ 3 ∧ (S₀.Nonempty → 5 * H₀' < K₀ ^ 2) ∧
    ((∑ q ∈ S₀, (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p) ≤ 1 → 3 * H₀' ≤ 4 * K₀) := by
  classical
  have hp := P.hp_prime; have hp5 : 5 ≤ P.p := by have := hp.two_le; have := P.hp4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set F₀ := (P.p + 1) / 2; have h2F0 : 2 * F₀ = P.p + 1 := by have := P.hp4; omega
  have hF0pos : 0 < F₀ := by omega
  set S₀ := (pivotSet P).filter (fun q => q ∣ F₀)
  have hS0pr : ∀ q ∈ S₀, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ (Finset.filter_subset _ _ hq))
  set e := fun q => P.m.factorization q; set a := fun q => (σ 1 (q ^ (2 * e q))).factorization P.p
  set k := fun q => σ 1 (q ^ (2 * e q)) / P.p ^ a q; set c' := fun q => F₀.factorization q
  set H₀' := ∏ q ∈ S₀, q ^ c' q; set K₀ := ∏ q ∈ S₀, k q
  have hH0leF0 : H₀' ≤ F₀ := by obtain ⟨w0, _, hw0, _⟩ := notwo_split_part S₀ hS0pr hF0pos.ne'; exact Nat.le_of_dvd hF0pos ⟨w0, hw0⟩
  have h5H0 : 5 * H₀' ≤ 3 * P.p := by omega
  have hper : ∀ q ∈ S₀,
      ((q ^ c' q) ^ 2 < (k q) ^ 3 ∧ 5 * q ^ c' q < (k q) ^ 2) ∧ (Odd (a q) → 3 * q ^ c' q ≤ 4 * k q) := by
    intro q hq0
    have hqS := (Finset.mem_filter.1 hq0).1; have hqm := (Finset.mem_filter.1 hqS).1
    have hqp := hS0pr q hq0; have hqF0 := (Finset.mem_filter.1 hq0).2
    have hmn : P.m ∣ n := (Dvd.dvd.mul_left (dvd_pow_self P.m two_ne_zero) (P.p ^ P.α)).trans (dvd_of_eq P.hn_eq.symm)
    have hqodd := Odd.of_dvd_nat hodd ((Nat.dvd_of_mem_primeFactors hqm).trans hmn)
    have hqne3 : q ≠ 3 := fun h3 => notwo_three_not_dvd_F0_of_mem_pivotSet P (h3 ▸ hqS) (h3 ▸ hqF0)
    have hq5 : 5 ≤ q := by have := hqp.two_le; obtain ⟨r, _⟩ := hqodd; omega
    have hc1 := Nat.Prime.factorization_pos_of_dvd hqp hF0pos.ne' hqF0
    have hcdF0 : q ^ c' q ∣ F₀ := Nat.ordProj_dvd F₀ q
    have hc2e : c' q ≤ 2 * e q := by
      have hm2 : P.m ^ 2 = (P.s * P.v ^ 2) * (P.s * P.u ^ 2) := by show (P.s * P.u * P.v) ^ 2 = _; ring
      have hfac2 : (P.m ^ 2).factorization q = 2 * e q := by rw [Nat.factorization_pow, smul_apply, smul_eq_mul]
      exact hfac2 ▸ (hqp.pow_dvd_iff_le_factorization (pow_pos hmpos 2).ne').1 (hm2 ▸ (hcdF0.trans ⟨_, notwo_h_eq_F0_mul_R P⟩).mul_right _)
    have hσq : σ 1 (q ^ (2 * e q)) = P.p ^ a q * k q := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
    have hcongr := notwo_congr hqp hc2e hσq (by
      have h2 := Int.natCast_dvd_natCast.2 (show q ^ c' q ∣ P.p + 1 by rw [← h2F0]; exact hcdF0.mul_left 2)
      push_cast at h2; exact h2)
    have hLj : Even (a q) → k q = 1 → 5 ≤ q → False := by
      rintro ⟨r, hr⟩ hk1 h5
      have he1 : 1 ≤ e q := Nat.Prime.factorization_pos_of_dvd hqp hmpos.ne' (Nat.dvd_of_mem_primeFactors hqm)
      exact no_sq_sigma_prime_pow_even_of_prime_ge_five hqp h5 (odd_two_mul_add_one (e q)) (by omega)
        (by rw [Nat.add_sub_cancel, hσq, hk1, mul_one, hr, ← two_mul, mul_comm 2 r, pow_mul])
    have hcase : (notwoJ q (c' q) (a q) (k q) ∧ q ^ c' q = (q - 1) * k q + 1) ∨
        (¬ notwoJ q (c' q) (a q) (k q) ∧ 3 * q ^ c' q ≤ 4 * k q) :=
      (notwo_prime_bound hqp (by omega) hc1 (notwo_kq_pos hqp) hcongr.1 hcongr.2 hLj).elim
        (fun h => Or.inl ⟨h.1, h.1.2.2.symm⟩)
        (fun h => h.2.elim (fun h3 => (hqne3 h3.1).elim) (fun h5 => Or.inr ⟨h.1, h5.2⟩))
    exact ⟨notwo_F0_prime_sharp_bounds hqp hq5 hc1 (notwo_kq_pos hqp)
      (Nat.odd_mul.1 (hσq ▸ notwo_sigma_pow_even_odd hqp (e q))).2 hcase
      ((Nat.even_or_odd (a q)).elim (Or.inl ∘ hcongr.2) (Or.inr ∘ hcongr.1)),
      fun hao => hcase.elim (fun h => ((Nat.not_even_iff_odd.2 hao) h.1.1).elim) (·.2)⟩
  have hH0sq_le : H₀' ^ 2 ≤ K₀ ^ 3 :=
    calc H₀' ^ 2 = ∏ q ∈ S₀, (q ^ c' q) ^ 2 := (Finset.prod_pow _ _ _).symm
      _ ≤ ∏ q ∈ S₀, (k q) ^ 3 := Finset.prod_le_prod fun q hq => (hper q hq).1.1.le
      _ = K₀ ^ 3 := Finset.prod_pow _ _ _
  refine ⟨Finset.prod_pos fun q hq => pow_pos (hS0pr q hq).pos _, Finset.prod_pos fun q hq => notwo_kq_pos (hS0pr q hq),
    hH0leF0, h5H0, hH0sq_le, by rw [show 5 * H₀' ^ 3 = (5 * H₀') * H₀' ^ 2 by ring]; exact Nat.mul_le_mul h5H0 hH0sq_le, ?_, ?_⟩
  · rintro ⟨q₀, hq₀⟩
    calc 5 * H₀' = (5 * q₀ ^ c' q₀) * ∏ q ∈ S₀.erase q₀, q ^ c' q := by
          dsimp only [H₀']; rw [← Finset.mul_prod_erase S₀ (fun q => q ^ c' q) hq₀]; ring
      _ < (k q₀) ^ 2 * ∏ q ∈ S₀.erase q₀, q ^ c' q := Nat.mul_lt_mul_of_pos_right (hper q₀ hq₀).1.2
          (Finset.prod_pos fun q hq => pow_pos (hS0pr q (Finset.mem_of_mem_erase hq)).pos _)
      _ ≤ (k q₀) ^ 2 * ∏ q ∈ S₀.erase q₀, (k q) ^ 2 := Nat.mul_le_mul_left _
          (Finset.prod_le_prod fun q hq => by have := (hper q (Finset.mem_of_mem_erase hq)).1.2; omega)
      _ = K₀ ^ 2 := by dsimp only [K₀]; rw [Finset.mul_prod_erase S₀ (fun q => (k q) ^ 2) hq₀, Finset.prod_pow]
  · change (∑ q ∈ S₀, a q) ≤ 1 → 3 * H₀' ≤ 4 * K₀; intro hsum
    have ha1 : ∀ q ∈ S₀, 1 ≤ a q := fun q hq => Nat.Prime.factorization_pos_of_dvd hp
      (notwo_sigma_pos (hS0pr q hq) _).ne' (Finset.mem_filter.1 (Finset.filter_subset _ _ hq)).2
    have hcard : S₀.card ≤ 1 := le_trans (by simpa only [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum ha1) hsum
    rcases Finset.eq_empty_or_nonempty S₀ with hE | ⟨q₀, hq₀⟩
    · simp only [H₀', K₀, hE, Finset.prod_empty]; decide
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.1 (le_antisymm hcard (Finset.card_pos.2 ⟨q₀, hq₀⟩))
      have hS0_eq : S₀ = {q₀} := (Finset.mem_singleton.1 (hr ▸ hq₀)) ▸ hr
      have haq0 : a q₀ = 1 := by have := ha1 q₀ hq₀; rw [hS0_eq, Finset.sum_singleton] at hsum; omega
      simpa only [H₀', K₀, hS0_eq, Finset.prod_singleton] using (hper q₀ hq₀).2 (haq0 ▸ odd_one)

/-- **L3 (Universal exponent-free record, all `α`, all `|S_p|`)**:
`72 * P.p ^ (3 * P.α + 2) < 3125 * P.m ^ 6 ∧ 36 * P.p ^ (2 * P.α + 1) < 125 * P.m ^ 4`. -/
theorem notwo_D1_const_universal {n : ℕ} (hodd : Odd n) (hperf : Nat.Perfect n)
    (P : OddPerfectParams n) :
    72 * P.p ^ (3 * P.α + 2) < 3125 * P.m ^ 6 ∧ 36 * P.p ^ (2 * P.α + 1) < 125 * P.m ^ 4 := by
  classical
  have _ := hperf; have hp5 : 5 ≤ P.p := by have := P.hp_prime.two_le; have := P.hp4; omega
  have hα1 : 1 ≤ P.α := by have := P.hα4; omega
  have hmpos : 0 < P.m := Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos
  set F₀ := (P.p + 1) / 2; have hF0pos : 0 < F₀ := by omega
  set R := ∑ j ∈ Finset.range ((P.α + 1) / 2), (P.p ^ 2) ^ j
  have ht1 : 1 ≤ (P.α + 1) / 2 := by have := P.hα4; omega
  have hRpos : 0 < R := Finset.sum_pos (fun j _ => pow_pos (pow_pos P.hp_prime.pos 2) j) ⟨0, Finset.mem_range.2 ht1⟩
  set Sp := pivotSet P; set S₀ := Sp.filter (fun q => q ∣ F₀); have hS0sub : S₀ ⊆ Sp := Finset.filter_subset _ _
  have hSpr : ∀ q ∈ Sp, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (Finset.filter_subset _ _ hq)
  set H := ∏ q ∈ Sp, q ^ (P.s * P.v ^ 2).factorization q
  obtain ⟨w, _, hHw, hwS⟩ := notwo_split_part Sp hSpr (Nat.mul_pos P.hs_pos (pow_pos P.hv_pos 2)).ne'
  obtain ⟨K, T, hKTodd, _, hKprod, hA2⟩ := notwo_pivot_factorization hodd P H w hHw hwS fun r hr hrd => by
    obtain ⟨q, hqS, hrq⟩ := hr.prime.exists_mem_finset_dvd hrd
    exact ((Nat.prime_dvd_prime_iff_eq hr (hSpr q hqS)).1 (hr.dvd_of_dvd_pow hrq)) ▸ hqS
  obtain ⟨hH0pos, _, _, h5H0, _, h5H0cube, h5H0_ne, _⟩ := notwo_H0_sharp_bounds hodd P
  set H₀' := ∏ q ∈ S₀, q ^ F₀.factorization q; set HR := ∏ q ∈ Sp, q ^ R.factorization q
  set K₀ := ∏ q ∈ S₀, (σ 1 (q ^ (2 * P.m.factorization q)) / P.p ^ (σ 1 (q ^ (2 * P.m.factorization q))).factorization P.p)
  have hHsplit : H = H₀' * HR := by
    have hF0part : ∏ q ∈ Sp, q ^ F₀.factorization q = H₀' := by
      symm; apply Finset.prod_subset hS0sub; intro q hqS hqn0
      rw [Nat.factorization_eq_zero_of_not_dvd (fun hd => hqn0 (Finset.mem_filter.2 ⟨hqS, hd⟩)), pow_zero]
    rw [← hF0part, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by rw [notwo_h_eq_F0_mul_R P, Nat.factorization_mul hF0pos.ne' hRpos.ne', add_apply, pow_add]
  have h24HR : 24 * HR < 25 * P.p ^ (P.α - 1) := by
    obtain ⟨wR, _, hwR, _⟩ := notwo_split_part Sp hSpr hRpos.ne'
    have hRlt := notwo_R_bound hp5 ht1; rw [show 2 * ((P.α + 1) / 2) - 2 = P.α - 1 by have := P.hα4; omega] at hRlt
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 24 (Nat.le_of_dvd hRpos ⟨wR, hwR⟩)) hRlt
  have hstep : 6 * K₀ * P.p ^ (P.α + 1) < 25 * H₀' * P.m ^ 2 := by
    have hK0leK : K₀ ≤ K := by
      rw [hKprod, ← Finset.prod_sdiff hS0sub]
      exact le_trans (one_mul K₀).symm.le (Nat.mul_le_mul_right K₀
        (Finset.one_le_prod fun q (hq : q ∈ Sp \ S₀) => notwo_kq_pos (hSpr q (Finset.mem_sdiff.1 hq).1)))
    have hT1 : 1 ≤ T := by obtain ⟨t', _⟩ := (Nat.odd_mul.1 hKTodd).2; omega
    have hp2α : P.p ^ (P.α - 1) * P.p ^ (P.α + 1) = P.p ^ (2 * P.α) := by rw [← pow_add]; congr 1; omega
    have hmain : K₀ * P.p ^ (2 * P.α) < 4 * H₀' * HR * P.m ^ 2 :=
      calc K₀ * P.p ^ (2 * P.α) = K₀ * (P.p ^ P.α) ^ 2 := by rw [← pow_mul, mul_comm P.α 2]
        _ ≤ K * T * (P.p ^ P.α) ^ 2 := Nat.mul_le_mul_right _ (le_trans hK0leK (Nat.le_mul_of_pos_right K hT1))
        _ < 4 * H₀' * HR * P.m ^ 2 := by simpa only [hHsplit, mul_assoc] using hA2
    refine Nat.lt_of_mul_lt_mul_left (a := P.p ^ (P.α - 1)) ?_
    calc P.p ^ (P.α - 1) * (6 * K₀ * P.p ^ (P.α + 1)) = 6 * (K₀ * P.p ^ (2 * P.α)) := by rw [← hp2α]; ring
      _ < (H₀' * P.m ^ 2) * (24 * HR) := by simpa only [show (H₀' * P.m ^ 2) * (24 * HR) = 6 * (4 * H₀' * HR * P.m ^ 2) by ring] using Nat.mul_lt_mul_of_pos_left hmain (by decide : 0 < 6)
      _ < P.p ^ (P.α - 1) * (25 * H₀' * P.m ^ 2) := by simpa only [show P.p ^ (P.α - 1) * (25 * H₀' * P.m ^ 2) = (H₀' * P.m ^ 2) * (25 * P.p ^ (P.α - 1)) by ring] using Nat.mul_lt_mul_of_pos_left h24HR (Nat.mul_pos hH0pos (pow_pos hmpos 2))
  constructor
  · have hp3 : (P.p ^ (P.α + 1)) ^ 3 = P.p * P.p ^ (3 * P.α + 2) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    refine Nat.lt_of_mul_lt_mul_left (a := 15 * K₀ ^ 3 * P.p) ?_
    calc (15 * K₀ ^ 3 * P.p) * (72 * P.p ^ (3 * P.α + 2)) = 5 * (6 * K₀ * P.p ^ (P.α + 1)) ^ 3 := by rw [mul_pow, mul_pow, hp3]; ring
      _ < 15625 * P.m ^ 6 * (5 * H₀' ^ 3) := by simpa only [show 15625 * P.m ^ 6 * (5 * H₀' ^ 3) = 5 * (25 * H₀' * P.m ^ 2) ^ 3 by ring] using Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hstep (by decide : 3 ≠ 0)) (by decide : 0 < 5)
      _ ≤ (15 * K₀ ^ 3 * P.p) * (3125 * P.m ^ 6) := by simpa only [show (15 * K₀ ^ 3 * P.p) * (3125 * P.m ^ 6) = 15625 * P.m ^ 6 * (3 * P.p * K₀ ^ 3) by ring] using Nat.mul_le_mul_left _ h5H0cube
  · have hsq := Nat.pow_lt_pow_left hstep (by decide : 2 ≠ 0)
    have hp2 : (P.p ^ (P.α + 1)) ^ 2 = P.p * P.p ^ (2 * P.α + 1) := by rw [← pow_mul, ← pow_succ']; congr 1; omega
    rcases Finset.eq_empty_or_nonempty S₀ with hE | hNE
    · rw [show H₀' = 1 by simp only [H₀', hE, Finset.prod_empty], show K₀ = 1 by simp only [K₀, hE, Finset.prod_empty]] at hsq
      refine Nat.lt_of_mul_lt_mul_left (a := 5) ?_
      calc 5 * (36 * P.p ^ (2 * P.α + 1)) ≤ (6 * 1 * P.p ^ (P.α + 1)) ^ 2 := by
            rw [mul_pow, mul_pow, hp2, show 6 ^ 2 * 1 ^ 2 * (P.p * P.p ^ (2 * P.α + 1)) = P.p * (36 * P.p ^ (2 * P.α + 1)) by ring]
            exact Nat.mul_le_mul_right _ hp5
        _ < 5 * (125 * P.m ^ 4) := by simpa only [show 5 * (125 * P.m ^ 4) = (25 * 1 * P.m ^ 2) ^ 2 by ring] using hsq
    · have h25 : 25 * H₀' ^ 2 < 3 * P.p * K₀ ^ 2 := by
        rw [show 25 * H₀' ^ 2 = (5 * H₀') * (5 * H₀') by ring]
        exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (h5H0_ne hNE) (by omega))
          (by rw [show 3 * P.p * K₀ ^ 2 = (3 * P.p) * K₀ ^ 2 by ring]; exact Nat.mul_le_mul_right _ h5H0)
      have h12 : 12 * P.p ^ (2 * P.α + 1) < 25 * P.m ^ 4 := Nat.lt_of_mul_lt_mul_left (a := 3 * P.p * K₀ ^ 2) (by
        calc (3 * P.p * K₀ ^ 2) * (12 * P.p ^ (2 * P.α + 1)) = (6 * K₀ * P.p ^ (P.α + 1)) ^ 2 := by rw [mul_pow, mul_pow, hp2]; ring
          _ < (25 * P.m ^ 4) * (25 * H₀' ^ 2) := by simpa only [show (25 * P.m ^ 4) * (25 * H₀' ^ 2) = (25 * H₀' * P.m ^ 2) ^ 2 by ring] using hsq
          _ < (3 * P.p * K₀ ^ 2) * (25 * P.m ^ 4) := by simpa only [mul_comm (25 * P.m ^ 4)] using Nat.mul_lt_mul_of_pos_left h25 (Nat.mul_pos (by decide : 0 < 25) (pow_pos hmpos 4)))
      omega

/-! ### Block 3 — Cyclotomic resultants over `ℤ` (`L4`) -/

/-- **L4 (Cyclotomic resultants over `ℤ`)** on `Φ₆(p) = p² - p + 1` and `Φ₃(p) = p² + p + 1`. -/
theorem notwo_cyclotomic_resultant {M p X : ℤ} {a : ℕ} (hM : M ∣ X * p ^ a + 1) :
    (M ∣ p ^ 2 - p + 1 → (a % 6 = 0 → M ∣ X + 1) ∧ (a % 6 = 3 → M ∣ X - 1) ∧
      (a % 6 = 1 ∨ a % 6 = 5 → M ∣ X ^ 2 + X + 1) ∧ (a % 6 = 2 ∨ a % 6 = 4 → M ∣ X ^ 2 - X + 1)) ∧
    (M ∣ p ^ 2 + p + 1 → (a % 3 = 0 → M ∣ X + 1) ∧ (a % 3 = 1 ∨ a % 3 = 2 → M ∣ X ^ 2 - X + 1)) := by
  have hlin : ∀ {A B C : ℤ} (u v : ℤ), M ∣ A → M ∣ B → C = u * A + v * B → M ∣ C :=
    fun u v hA hB h => h ▸ dvd_add (dvd_mul_of_dvd_right hA u) (dvd_mul_of_dvd_right hB v)
  have hred : ∀ d : ℕ, M ∣ p ^ d - 1 → M ∣ X * p ^ (a % d) + 1 := fun d hd => by
    have h1 := hd.trans (by simpa only [one_pow] using sub_dvd_pow_sub_pow (p ^ d) 1 (a / d))
    have hpow : p ^ (a % d) * (p ^ d) ^ (a / d) = p ^ a := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    exact hlin 1 (-X * p ^ (a % d)) hM h1 (by linear_combination X * hpow)
  refine ⟨fun hΦ => ?_, fun hΦ => ?_⟩
  · have hr := hred 6 (hΦ.trans ⟨(p + 1) * (p ^ 3 - 1), by ring⟩)
    refine ⟨fun h0 => by rwa [h0, pow_zero, mul_one] at hr,
      fun h3 => by rw [h3] at hr; exact hlin (X * (p + 1)) (-1) hΦ hr (by ring),
      fun h15 => h15.elim (fun h1 => by rw [h1, pow_one] at hr; exact hlin (X ^ 2) (-(X * p - X - 1)) hΦ hr (by ring))
        (fun h5 => by rw [h5] at hr; exact hlin (1 + (p - X - 1) * X * (p ^ 3 - 1) * (p + 1)) (-(p - X - 1) * p) hΦ hr (by ring)),
      fun h24 => h24.elim (fun h2 => by rw [h2] at hr; exact hlin (X ^ 2 + (X * p - 1) * X) (-(X * p - 1)) hΦ hr (by ring))
        (fun h4 => by rw [h4] at hr; exact hlin (X ^ 2 - (X * p - X + 1) * X * p * (p + 1)) (X * p - X + 1) hΦ hr (by ring))⟩
  · have hr := hred 3 (hΦ.trans ⟨p - 1, by ring⟩)
    refine ⟨fun h0 => by rwa [h0, pow_zero, mul_one] at hr, fun h12 => h12.elim
      (fun h1 => by rw [h1, pow_one] at hr; exact hlin (X ^ 2) (-(X * p + X - 1)) hΦ hr (by ring))
      (fun h2 => by rw [h2] at hr; exact hlin (1 + (p - X + 1) * X * (p - 1)) (-(p - X + 1) * p) hΦ hr (by ring))⟩

/-! ### Block 4 — Cube classification (`L5`), `c = 2`, `c = 5` in `ℤ[ω]`, `(7,3)/(7,5)`, and `L6` -/

private theorem not_sq_between {d a : ℤ} (ha : 0 ≤ a) (hlo : a ^ 2 < d ^ 2) (hhi : d ^ 2 < (a + 1) ^ 2) : False := by
  have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
  have h1 : a < |d| := by nlinarith [abs_nonneg d]
  have h2 : |d| < a + 1 := by nlinarith [abs_nonneg d]
  omega

/-- **L5 (Cube classification)** valid for all `q ≥ 2`, `k ≥ 1` (even or odd `k`). -/
theorem notwo_quad_eq_cube_classify {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    ((q - 1) * k) ^ 2 - (q - 1) * k + 1 ≠ q ^ 3 ∧ (((q - 1) * k) ^ 2 + (q - 1) * k + 1 = q ^ 3 ↔ q = 7 ∧ k = 3) := by
  have hdisc : ∀ sgn : ℤ, (((q : ℤ) - 1) * k) ^ 2 + sgn * (((q : ℤ) - 1) * k) + 1 = (q : ℤ) ^ 3 →
      (2 * (q : ℤ) - ((k : ℤ) ^ 2 - 1)) ^ 2 = (k : ℤ) ^ 4 - 6 * (k : ℤ) ^ 2 + 4 * sgn * k - 3 := fun sgn hz => by
    have hq0 : ((q : ℤ) - 1) * ((q : ℤ) ^ 2 - ((k : ℤ) ^ 2 - 1) * q + ((k : ℤ) ^ 2 - sgn * k + 1)) = 0 := by linear_combination -hz
    linear_combination 4 * (mul_eq_zero.1 hq0).resolve_left (by omega : (q : ℤ) - 1 ≠ 0)
  have hXge : (q - 1) * k ≤ ((q - 1) * k) ^ 2 := by nlinarith
  have hq1 : 1 ≤ q := by omega
  set d : ℤ := 2 * q - ((k : ℤ) ^ 2 - 1)
  refine ⟨fun h => ?_, ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; decide⟩⟩
  · have hΔ := hdisc (-1) (by have := congrArg (Nat.cast : ℕ → ℤ) h; push_cast [Nat.cast_sub hXge, Nat.cast_sub hq1] at this; linarith)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | rfl | hk5
    · norm_num at hΔ; nlinarith [sq_nonneg d]
    · norm_num at hΔ; nlinarith [sq_nonneg d]
    · norm_num at hΔ; exact not_sq_between (d := d) (a := 3) (by decide) (by omega) (by omega)
    · norm_num at hΔ; exact not_sq_between (d := d) (a := 11) (by decide) (by omega) (by omega)
    · have : (5 : ℤ) ≤ k := by exact_mod_cast hk5
      exact not_sq_between (d := d) (a := (k : ℤ) ^ 2 - 4) (by nlinarith) (by nlinarith) (by nlinarith)
  · have hΔ := hdisc 1 (by have := congrArg (Nat.cast : ℕ → ℤ) h; push_cast [Nat.cast_sub hq1] at this; linarith)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
    · norm_num at hΔ; nlinarith [sq_nonneg d]
    · norm_num at hΔ; nlinarith [sq_nonneg d]
    · have hfac : (2 * (q : ℤ) - 14) * (2 * (q : ℤ) - 2) = 0 := by dsimp only [d] at hΔ; norm_num at hΔ; linear_combination hΔ
      rcases mul_eq_zero.1 hfac with h7 | h1 <;> omega
    · have : (4 : ℤ) ≤ k := by exact_mod_cast hk4
      exact (not_sq_between (d := d) (a := (k : ℤ) ^ 2 - 3) (by nlinarith) (by nlinarith) (by nlinarith)).elim

/-- **`c = 2` lemma** via the `(1 + 2 * q)` congruence over `ℤ`. -/
theorem notwo_quad_sq_dvd_lt {q k : ℕ} (hq3 : 3 ≤ q) (hq_odd : Odd q) (hk : 1 ≤ k) (hk_odd : Odd k) :
    (((q : ℤ) ^ 2) ∣ (((q : ℤ) - 1) * k) ^ 2 - ((q : ℤ) - 1) * k + 1 → q < k) ∧
    (((q : ℤ) ^ 2) ∣ (((q : ℤ) - 1) * k) ^ 2 + ((q : ℤ) - 1) * k + 1 → q < k ∨ (q = 7 ∧ (k = 3 ∨ k = 5))) := by
  obtain ⟨aq, haq⟩ := hq_odd; obtain ⟨ak, hak⟩ := hk_odd; have hqz : (3 : ℤ) ≤ q := by exact_mod_cast hq3
  have hev_t : ∀ N : ℤ, ((q : ℤ) ^ 2) ∣ N → (2 : ℤ) ∣ N → ∃ s : ℤ, N = 2 * (q : ℤ) ^ 2 * s := by
    rintro N ⟨t, rfl⟩ ⟨r, hr⟩
    have hq2 : (q : ℤ) ^ 2 = 2 * (2 * (aq : ℤ) ^ 2 + 2 * aq) + 1 := by rw [haq]; push_cast; ring
    obtain ⟨s, rfl⟩ : (2 : ℤ) ∣ t := ⟨r - (2 * (aq : ℤ) ^ 2 + 2 * aq) * t, by rw [hq2] at hr; linarith⟩
    exact ⟨s, by ring⟩
  refine ⟨fun hdvd => ?_, fun hdvd => ?_⟩
  · set N : ℤ := (k : ℤ) ^ 2 + k + 1 + q * (k + 2)
    have hq2N : ((q : ℤ) ^ 2) ∣ N := by
      rw [show N = (1 + 2 * (q : ℤ)) * ((((q : ℤ) - 1) * k) ^ 2 - ((q : ℤ) - 1) * k + 1) - (q : ℤ) ^ 2 * ((2 * q - 3) * k ^ 2 - 2 * k) by dsimp only [N]; ring]
      exact dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)
    obtain ⟨s, hs⟩ := hev_t N hq2N ⟨2 * (ak : ℤ) ^ 2 + 4 * ak + 2 * aq * ak + 3 * aq + 3, by dsimp only [N]; rw [haq, hak]; push_cast; ring⟩
    have hs1 : 1 ≤ s := by have : 0 < N := by dsimp only [N]; positivity
                           nlinarith [pow_pos (by omega : (0 : ℤ) < q) 2]
    by_contra hle
    have hkne : k ≠ q := fun hkq => by
      have hq1 : (q : ℤ) ∣ 1 := by
        have := dvd_sub ((dvd_pow_self (q : ℤ) two_ne_zero).trans hq2N) (dvd_mul_right (q : ℤ) (2 * (q : ℤ) + 3))
        rwa [show N - q * (2 * q + 3) = 1 by dsimp only [N]; rw [hkq]; ring] at this
      have := Int.le_of_dvd (by decide) hq1; omega
    have : (k : ℤ) ≤ (q : ℤ) - 2 := by omega
    nlinarith [show N ≤ 2 * (q : ℤ) ^ 2 - 3 * q + 3 by dsimp only [N]; nlinarith]
  · by_cases hlt : q < k
    · exact Or.inl hlt
    · right; set N : ℤ := (k : ℤ) ^ 2 - k + 1 + q * (2 - k)
      have hq2N : ((q : ℤ) ^ 2) ∣ N := by
        rw [show N = (1 + 2 * (q : ℤ)) * ((((q : ℤ) - 1) * k) ^ 2 + ((q : ℤ) - 1) * k + 1) - (q : ℤ) ^ 2 * ((2 * q - 3) * k ^ 2 + 2 * k) by dsimp only [N]; ring]
        exact dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_right _ _)
      obtain ⟨s, hs⟩ := hev_t N hq2N ⟨2 * (ak : ℤ) ^ 2 - 2 * aq * ak + aq + 1, by dsimp only [N]; rw [haq, hak]; push_cast; ring⟩
      have hkz : (1 : ℤ) ≤ k ∧ (k : ℤ) ≤ q := ⟨by exact_mod_cast hk, by omega⟩
      have hs0 : s = 0 := by nlinarith [show -2 * (q : ℤ) ^ 2 < N by dsimp only [N]; nlinarith, show N < 2 * (q : ℤ) ^ 2 by dsimp only [N]; nlinarith]
      have hfac : ((k : ℤ) - 2) * ((q : ℤ) - k - 1) = 3 := by have hN0 : N = 0 := by rw [hs, hs0, mul_zero]
                                                              dsimp only [N] at hN0; linarith
      have hk3 : 3 ≤ k := by by_contra hlt3; have h1 : k = 1 := by omega
                             subst h1; norm_num at hfac; omega
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) ⟨(q : ℤ) - k - 1, hfac.symm⟩
      rcases (by omega : k = 3 ∨ k = 5) with rfl | rfl <;> [exact ⟨by omega, Or.inl rfl⟩; exact ⟨by omega, Or.inr rfl⟩]

private def eisPow (x : Eis) : ℕ → Eis | 0 => eisOne | n + 1 => eisMul (eisPow x n) x

private theorem eisPow_mul (x y : Eis) (n : ℕ) : eisPow (eisMul x y) n = eisMul (eisPow x n) (eisPow y n) := by
  induction n with
  | zero => exact (eisMul_one eisOne).symm
  | succ n ih => simp only [eisPow, ih]; ext <;> dsimp only [eisMul] <;> ring

private theorem eisUnit_conj_pow_five {u : Eis} (hu : eisNorm u = 1) : eisPow (eisConj u) 5 = u := by
  rcases (eis_unit_classification u).mp hu with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem eis_extract_prime_local {p : ℕ} (hp : p.Prime) {γ π : Eis} {m : ℤ}
    (hγ : eisNorm γ = (p : ℤ) * m) (hπ : eisNorm π = (p : ℤ)) :
    ∃ π' α : Eis, IsConjOrSelf π π' ∧ γ = eisMul π' α ∧ eisNorm α = m := by
  have hdvd : eisDvd π (eisMul γ (eisConj γ)) :=
    ⟨eisMul (eisConj π) (eisOfInt m), by rw [eisMul_conj, hγ, eisOfInt_mul, ← eisMul_assoc, eisMul_conj, hπ]⟩
  have hstep : ∃ π' : Eis, IsConjOrSelf π π' ∧ eisDvd π' γ := by
    rcases eis_prime_dvd_mul hp hπ hdvd with h1 | h2
    · exact ⟨π, Or.inl rfl, h1⟩
    · exact ⟨eisConj π, Or.inr rfl, by have h3 := eisDvd_conj_iff.mpr h2; rwa [eisConj_conj] at h3⟩
  rcases hstep with ⟨π', hπ', α, hα⟩
  have hn := congrArg eisNorm hα; rw [eisNorm_mul, isConjOrSelf_norm hπ', hγ, hπ] at hn
  exact ⟨π', α, hπ', hα, by nlinarith [show (0 : ℤ) < p by exact_mod_cast hp.pos]⟩

private theorem eis_factor_prime_pow {q : ℕ} (hq : q.Prime) {π : Eis} (hπ : eisNorm π = (q : ℤ)) :
    ∀ (k : ℕ) (γ : Eis), eisNorm γ = (q : ℤ) ^ k → ¬ eisDvd (eisOfInt q) γ →
      ∃ u π₀ : Eis, eisNorm u = 1 ∧ IsConjOrSelf π π₀ ∧ γ = eisMul u (eisPow π₀ k) := by
  intro k; induction k with
  | zero => intro γ hγ _; exact ⟨γ, π, by simpa only [pow_zero] using hγ, Or.inl rfl, (eisMul_one γ).symm⟩
  | succ k ih =>
    intro γ hγ hnd
    obtain ⟨π', α, hπ', hγα, hαn⟩ := eis_extract_prime_local hq (by rw [hγ, pow_succ']) hπ
    obtain ⟨u, π₀, hu, hπ₀, hαeq⟩ := ih α hαn fun hd => hnd (hγα ▸ eisDvd_mul_left hd π')
    cases k with
    | zero => refine ⟨u, π', hu, hπ', ?_⟩; simp only [eisPow, eisMul_one, eisOne_mul] at hαeq ⊢; rw [hγα, hαeq, eisMul_comm]
    | succ j =>
      have heq : π' = π₀ := by
        rcases hπ' with h1 | h1 <;> rcases hπ₀ with h2 | h2
        · rw [h1, h2]
        · exact (hnd ⟨eisMul u (eisPow (eisConj π) j), by rw [hγα, hαeq, h1, h2, eisPow, ← hπ, ← eisMul_conj π]; ext <;> dsimp only [eisMul] <;> ring⟩).elim
        · exact (hnd ⟨eisMul u (eisPow π j), by rw [hγα, hαeq, h1, h2, eisPow, ← hπ, ← eisMul_conj π]; ext <;> dsimp only [eisMul] <;> ring⟩).elim
        · rw [h1, h2]
      subst heq; refine ⟨u, π', hu, hπ₀, ?_⟩
      change γ = eisMul u (eisMul (eisPow π' (j + 1)) π'); rw [hγα, hαeq]; ext <;> dsimp only [eisMul] <;> ring

private theorem notwo_quad_plus_ne_pow_five {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (X : ℤ) :
    X ^ 2 + X + 1 ≠ (q : ℤ) ^ 5 := by
  intro hEq
  have hXne0 : X ≠ 0 := by rintro rfl; norm_num at hEq; nlinarith [pow_le_pow_left₀ (by decide) hq5 5]
  have hdvd_nat : q ∣ X.natAbs ^ 2 - X.natAbs + 1 ∨ q ∣ X.natAbs ^ 2 + X.natAbs + 1 := by
    have hq5d : (q : ℤ) ∣ X ^ 2 + X + 1 := by rw [hEq]; exact dvd_pow_self _ (by decide)
    rcases le_or_gt 0 X with h0 | h0
    · exact Or.inr (Int.natCast_dvd_natCast.1 (by push_cast; rw [abs_of_nonneg h0]; exact hq5d))
    · have hle : X.natAbs ≤ X.natAbs ^ 2 := by nlinarith [Int.natAbs_pos.2 hXne0]
      exact Or.inl (Int.natCast_dvd_natCast.1 (by push_cast [Nat.cast_sub hle]; rw [abs_of_neg h0]; convert hq5d using 1; ring))
  obtain ⟨-, ⟨z, hz⟩, -, -, -⟩ := eisenstein_repr_of_dvd_quad_pm_self_add_one (Int.natAbs_pos.2 hXne0) hq.pos hdvd_nat
  set π : Eis := ⟨z.a, z.b⟩; have hπ : eisNorm π = (q : ℤ) := hz; set γ : Eis := ⟨X, -1⟩
  have hnd : ¬ eisDvd (eisOfInt q) γ := by
    rintro ⟨w, hw⟩; have him := congrArg Eis.im hw; rw [eisMul_comm, eisMul_ofInt] at him
    exact hq.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨-w.im, by dsimp only [γ] at him; push_cast; linarith⟩)
  obtain ⟨u, π₀, hu, hπ₀, hγeq⟩ := eis_factor_prime_pow hq hπ 5 γ (by dsimp only [γ, eisNorm]; linarith) hnd
  set α : Eis := eisMul (eisConj u) π₀
  have hαn : eisNorm α = (q : ℤ) := by rw [eisNorm_mul, eisNorm_conj, hu, one_mul, isConjOrSelf_norm hπ₀, hπ]
  have him : α.im * (5 * α.re ^ 4 - 10 * α.re ^ 3 * α.im + 5 * α.re * α.im ^ 3 - α.im ^ 4) = -1 := by
    have := congrArg Eis.im (by rw [eisPow_mul, eisUnit_conj_pow_five hu, ← hγeq] : eisPow α 5 = γ)
    dsimp only [eisPow, eisMul, eisOne, γ] at this; linarith
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one (a := α.im) ⟨-(5 * α.re ^ 4 - 10 * α.re ^ 3 * α.im + 5 * α.re * α.im ^ 3 - α.im ^ 4), by linarith⟩) with hb | hb
  · rw [hb] at him; have hfac : 5 * α.re * (α.re - 1) * (α.re ^ 2 - α.re - 1) = 0 := by linarith
    have hre : α.re = 0 ∨ α.re = 1 := by
      rcases mul_eq_zero.1 hfac with h1 | h2
      · rcases mul_eq_zero.1 h1 with h3 | h4 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      · exfalso; have : (2 * α.re - 1) ^ 2 = 5 := by linarith
        rcases (by omega : α.re ≤ -1 ∨ α.re = 0 ∨ α.re = 1 ∨ 2 ≤ α.re) with h | h | h | h <;> nlinarith
    dsimp only [eisNorm] at hαn; rcases hre with hr | hr <;> (rw [hr, hb] at hαn; omega)
  · rw [hb] at him; have : 5 * (α.re ^ 4 + 2 * α.re ^ 3 - α.re) = 2 := by linarith
    omega

/-- **`c = 5` impossibility in `ℤ[ω]`**: `X² ± X + 1 ≠ q⁵` for every prime `q ≥ 5`. -/
theorem notwo_quad_ne_pow_five {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (X : ℤ) :
    X ^ 2 + X + 1 ≠ (q : ℤ) ^ 5 ∧ X ^ 2 - X + 1 ≠ (q : ℤ) ^ 5 :=
  ⟨notwo_quad_plus_ne_pow_five hq hq5 X, fun h => notwo_quad_plus_ne_pow_five hq hq5 (-X) (by linear_combination h)⟩

/-- **Kills `(7, 3)` and `(7, 5)`**: `σ 1 (7 ^ (2 * e)) = p ^ a * k` (`p ≡ 1 [MOD 4]` prime)
implies `k ≠ 3 ∧ k ≠ 5`. -/
theorem notwo_seven_k_ne_three_and_five {p e a k : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hσ : σ 1 (7 ^ (2 * e)) = p ^ a * k) : k ≠ 3 ∧ k ≠ 5 := by
  have h7 : Nat.Prime 7 := by norm_num
  have hid := notwo_sigma_mul_pred_int h7 (2 * e)
  constructor
  · rintro rfl; rw [hσ] at hid; push_cast at hid
    have hmod3 : ∀ m : ℕ, σ 1 (7 ^ (2 * m)) % 3 = (2 * m + 1) % 3 := fun m => by
      induction m with
      | zero => decide
      | succ m ih =>
        have h7p : ∀ j : ℕ, 7 ^ j % 3 = 1 := fun j => by rw [Nat.pow_mod, show 7 % 3 = 1 by decide, one_pow]; rfl
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, notwo_sigma_pow_succ h7,
          notwo_sigma_pow_succ h7, Nat.add_mod, Nat.add_mod (σ 1 (7 ^ (2 * m))), ih, h7p, h7p]; omega
    obtain ⟨m, hm⟩ : 3 ∣ 2 * e + 1 := by have h1 : σ 1 (7 ^ (2 * e)) % 3 = 0 := by rw [hσ]; omega
                                         rw [hmod3] at h1; omega
    have h19 : (19 : ℤ) ∣ ((p ^ a * 3 : ℕ) : ℤ) := by
      have hsub := sub_dvd_pow_sub_pow ((7 : ℤ) ^ 3) 1 m; rw [one_pow, ← pow_mul, ← hm] at hsub
      refine (mul_dvd_mul_iff_left (by decide : (6 : ℤ) ≠ 0)).1 ?_
      rw [show (6 : ℤ) * ((p ^ a * 3 : ℕ) : ℤ) = (7 : ℤ) ^ (2 * e + 1) - 1 by push_cast; linarith]
      exact dvd_trans (⟨3, by norm_num⟩ : (6 : ℤ) * 19 ∣ (7 : ℤ) ^ 3 - 1) hsub
    have hp19 : Nat.Prime 19 := by norm_num
    have h19p := hp19.dvd_of_dvd_pow ((hp19.dvd_mul.1 (Int.natCast_dvd_natCast.1 h19)).resolve_right (by decide))
    have := ((Nat.prime_dvd_prime_iff_eq hp19 hp).1 h19p).symm; omega
  · rintro rfl; rw [hσ] at hid; push_cast at hid
    have hmod5 : ∀ m : ℕ, 7 ^ (2 * m + 1) % 5 = 2 ∨ 7 ^ (2 * m + 1) % 5 = 3 := fun m => by
      induction m with
      | zero => left; decide
      | succ m ih => rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
    have hEqN : 7 ^ (2 * e + 1) = 30 * p ^ a + 1 := by exact_mod_cast (by push_cast; linarith : ((7 ^ (2 * e + 1) : ℕ) : ℤ) = ((30 * p ^ a + 1 : ℕ) : ℤ))
    have := hmod5 e; omega

private theorem notwo_quad_cube_core {q c k : ℕ} {sgn : ℤ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : 1 ≤ c) (hcne2 : c ≠ 2) (hk : 1 ≤ k) (hsgn : sgn = 1 ∨ sgn = -1)
    (hdvd : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) ^ 2 + sgn * (((q : ℤ) - 1) * k) + 1)
    (hcube : c = 3 → (((q : ℤ) - 1) * k) ^ 2 + sgn * (((q : ℤ) - 1) * k) + 1 ≠ (q : ℤ) ^ 3) :
    q ^ c < k ^ 3 := by
  by_cases hc1 : c = 1
  · subst hc1; rw [pow_one] at hdvd ⊢
    have hqd : (q : ℤ) ∣ (k : ℤ) ^ 2 - sgn * k + 1 := by
      rw [show (k : ℤ) ^ 2 - sgn * k + 1 = ((((q : ℤ) - 1) * k) ^ 2 + sgn * (((q : ℤ) - 1) * k) + 1) - q * ((q - 2) * k ^ 2 + sgn * k) by ring]
      exact dvd_sub hdvd (dvd_mul_right _ _)
    have hle := Int.le_of_dvd (by rcases hsgn with rfl | rfl <;> nlinarith) hqd
    have hk2 : 2 ≤ k := by by_contra h; have h1 : k = 1 := by omega
                           subst h1; rcases hsgn with rfl | rfl <;> (norm_num at hle; omega)
    exact_mod_cast (by rcases hsgn with rfl | rfl <;> nlinarith : (q : ℤ) < (k : ℤ) ^ 3)
  · have hc3 : 3 ≤ c := by omega
    set X : ℤ := ((q : ℤ) - 1) * k; obtain ⟨m, hm⟩ := hdvd
    have hqz : (5 : ℤ) ≤ q := by exact_mod_cast hq5
    have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
    have hX4 : 4 ≤ X := by dsimp only [X]; nlinarith
    have hpos : 0 < X ^ 2 + sgn * X + 1 := by rcases hsgn with rfl | rfl <;> nlinarith
    have hlt_qk : X ^ 2 + sgn * X + 1 < (q : ℤ) ^ 2 * (k : ℤ) ^ 2 := by dsimp only [X]; rcases hsgn with rfl | rfl <;> nlinarith
    have hm1 : 1 ≤ m := by nlinarith [pow_pos (by omega : (0 : ℤ) < q) c]
    have hred : (q : ℤ) ^ (c - 2) * m < (k : ℤ) ^ 2 := by
      have : (q : ℤ) ^ 2 * ((q : ℤ) ^ (c - 2) * m) = (q : ℤ) ^ c * m := by rw [← mul_assoc, ← pow_add, show 2 + (c - 2) = c by omega]
      nlinarith [pow_pos (by omega : (0 : ℤ) < q) 2]
    have hfin : ∀ r : ℕ, 2 * c ≤ 3 * r → q ^ r < k ^ 2 → q ^ c < k ^ 3 := fun r hr hlt => by
      have hsq : (q ^ c) ^ 2 < (k ^ 3) ^ 2 := calc (q ^ c) ^ 2 = q ^ (c * 2) := (pow_mul q c 2).symm
        _ ≤ (q ^ r) ^ 3 := by rw [← pow_mul]; exact Nat.pow_le_pow_right hq.pos (by omega)
        _ < (k ^ 3) ^ 2 := by simpa only [show (k ^ 3) ^ 2 = (k ^ 2) ^ 3 by ring] using Nat.pow_lt_pow_left hlt (by decide)
      by_contra hle; have := Nat.pow_le_pow_left (not_lt.1 hle) 2; omega
    by_cases hc6 : 6 ≤ c
    · exact hfin (c - 2) (by omega) (by exact_mod_cast (by nlinarith [pow_pos (by omega : (0 : ℤ) < q) (c - 2)] : (q : ℤ) ^ (c - 2) < (k : ℤ) ^ 2))
    · have hdvd_m : ((q : ℤ) - 1) ∣ m - 1 := by
        rw [show m - 1 = (X ^ 2 + sgn * X) - ((q : ℤ) ^ c - 1) * m by linarith]
        exact dvd_sub ⟨k * (X + sgn), by dsimp only [X]; ring⟩ (dvd_mul_of_dvd_left (by simpa only [one_pow] using sub_dvd_pow_sub_pow (q : ℤ) 1 c) m)
      by_cases hm_eq : m = 1
      · rw [hm_eq, mul_one] at hm; rcases (by omega : c = 3 ∨ c = 4 ∨ c = 5) with rfl | rfl | rfl
        · exact (hcube rfl hm).elim
        · have hsq : ((q : ℤ) ^ 2) ^ 2 = X ^ 2 + sgn * X + 1 := by linarith
          rcases hsgn with rfl | rfl <;> [exact (not_sq_between (d := (q : ℤ) ^ 2) (a := X) (by omega) (by nlinarith) (by nlinarith)).elim;
            exact (not_sq_between (d := (q : ℤ) ^ 2) (a := X - 1) (by omega) (by nlinarith) (by nlinarith)).elim]
        · rcases hsgn with rfl | rfl <;> [exact ((notwo_quad_ne_pow_five hq hq5 X).1 (by linarith)).elim;
            exact ((notwo_quad_ne_pow_five hq hq5 X).2 (by linarith)).elim]
      · have hqm : (q : ℤ) ≤ m := by have := Int.le_of_dvd (by omega : 0 < m - 1) hdvd_m; omega
        have h1 : (q : ℤ) ^ (c - 1) = (q : ℤ) ^ (c - 2) * q := by rw [← pow_succ, show c - 2 + 1 = c - 1 by omega]
        exact hfin (c - 1) (by omega) (by exact_mod_cast (by rw [h1]; nlinarith [pow_pos (by omega : (0 : ℤ) < q) (c - 2)] : (q : ℤ) ^ (c - 1) < (k : ℤ) ^ 2))

/-- **L6 (Minus sign, zero exceptions)**: `q ^ c ∣ ((q - 1) * k)² - (q - 1) * k + 1 → q ^ c < k³`. -/
theorem notwo_quad_minus_cube_bound {q c k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hk_odd : Odd k)
    (hdvd : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) ^ 2 - ((q : ℤ) - 1) * k + 1) : q ^ c < k ^ 3 := by
  by_cases hc2 : c = 2
  · subst hc2; exact lt_of_lt_of_le (Nat.pow_lt_pow_left
      ((notwo_quad_sq_dvd_lt (by omega) (hq.odd_of_ne_two (by omega)) hk hk_odd).1 hdvd) (by decide)) (Nat.pow_le_pow_right hk (by decide))
  · refine notwo_quad_cube_core (sgn := -1) hq hq5 hc hc2 hk (Or.inr rfl) (by convert hdvd using 1; ring) fun _ heq => ?_
    have hXge : (q - 1) * k ≤ ((q - 1) * k) ^ 2 := by nlinarith
    have hq1 : 1 ≤ q := by omega
    have hnat : ((q - 1) * k) ^ 2 - (q - 1) * k + 1 = q ^ 3 := by
      have : ((((q - 1) * k) ^ 2 - (q - 1) * k + 1 : ℕ) : ℤ) = ((q ^ 3 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hXge, Nat.cast_sub hq1]; linarith
      exact_mod_cast this
    exact (notwo_quad_eq_cube_classify (by omega) hk).1 hnat

/-- **L6 (Plus sign, exact exclusions `(7, 3)` and `(7, 5, c = 2)`)**:
`q ^ c ∣ ((q - 1) * k)² + (q - 1) * k + 1 → q ^ c < k³`. -/
theorem notwo_quad_plus_cube_bound {q c k : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    (hc : 1 ≤ c) (hk : 1 ≤ k) (hk_odd : Odd k)
    (hdvd : ((q : ℤ) ^ c) ∣ (((q : ℤ) - 1) * k) ^ 2 + ((q : ℤ) - 1) * k + 1)
    (hne73 : ¬ (q = 7 ∧ k = 3)) (hne75 : ¬ (q = 7 ∧ k = 5 ∧ c = 2)) : q ^ c < k ^ 3 := by
  by_cases hc2 : c = 2
  · subst hc2; rcases (notwo_quad_sq_dvd_lt (by omega) (hq.odd_of_ne_two (by omega)) hk hk_odd).2 hdvd with hlt | ⟨rfl, rfl | rfl⟩
    · exact lt_of_lt_of_le (Nat.pow_lt_pow_left hlt (by decide)) (Nat.pow_le_pow_right hk (by decide))
    · exact (hne73 ⟨rfl, rfl⟩).elim
    · exact (hne75 ⟨rfl, rfl, rfl⟩).elim
  · refine notwo_quad_cube_core (sgn := 1) hq hq5 hc hc2 hk (Or.inl rfl) (by convert hdvd using 1; ring) fun _ heq => ?_
    have hq1 : 1 ≤ q := by omega
    have hnat : ((q - 1) * k) ^ 2 + (q - 1) * k + 1 = q ^ 3 := by
      have : ((((q - 1) * k) ^ 2 + (q - 1) * k + 1 : ℕ) : ℤ) = ((q ^ 3 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hq1]; linarith
      exact_mod_cast this
    exact hne73 ((notwo_quad_eq_cube_classify (by omega) hk).2.1 hnat)

end Strategy.Proofs
