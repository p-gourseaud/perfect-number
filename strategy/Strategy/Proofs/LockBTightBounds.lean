module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Strategy.Proofs.LockBFactorization
public import Strategy.Proofs.OmegaSixAndLowerBound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

/-!
# Verrou B (`5 ≤ α`) — Raffinement `α = 5` / `α ≡ 5 [MOD 6]` & `rad(d)` (`T4`, Bloc 0)
-/

public section

namespace Strategy.Proofs

open ArithmeticFunction Assumptions Assumptions.Proofs Finset
open scoped sigma

/-! ### Bloc 0 — Auxiliaires privés (`_lbt`) -/

private theorem m_pos_lbt {n : ℕ} (P : OddPerfectParams n) : 0 < P.m :=
  Nat.mul_pos (Nat.mul_pos P.hs_pos P.hu_pos) P.hv_pos

private theorem index_pos_lbt {n : ℕ} (P : OddPerfectParams n) : 0 < P.index :=
  Nat.mul_pos P.hs_pos (pow_pos P.hu_pos 2)

private theorem hp5_lbt {n : ℕ} (P : OddPerfectParams n) : 5 ≤ P.p := by
  have h2 := P.hp_prime.two_le
  have h4 := P.hp4
  omega

private theorem odd_of_dvd_odd_lbt {a b : ℕ} (hb : Odd b) (hab : a ∣ b) : Odd a := by
  rcases Nat.even_or_odd a with ha_ev | ha_od
  · exfalso
    exact (Nat.not_even_iff_odd.mpr hb)
      (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp ha_ev) hab))
  · exact ha_od

private theorem n_lt_euler_pow_cube_lbt {n : ℕ} (P : OddPerfectParams n)
    (hlt : P.m < P.p ^ P.α) :
    n < (P.p ^ P.α) ^ 3 := by
  have hsq : P.m ^ 2 < (P.p ^ P.α) ^ 2 := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
  calc
    n = P.p ^ P.α * P.m ^ 2 := P.hn_eq
    _ < P.p ^ P.α * (P.p ^ P.α) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsq (pow_pos P.hp_prime.pos P.α)
    _ = (P.p ^ P.α) ^ 3 := by ring

private theorem factorization_le_one_of_squarefree_lbt {s q : ℕ} (hs : Squarefree s)
    (hq : q.Prime) : s.factorization q ≤ 1 := by
  by_contra h
  have h2 : 2 ≤ s.factorization q := by omega
  have hq2 : q ^ 2 ∣ s := (hq.pow_dvd_iff_le_factorization hs.ne_zero).mpr h2
  rw [sq] at hq2
  exact hq.not_isUnit (hs q hq2)

private theorem eq_of_squarefree_mul_sq_eq_lbt {s₁ s₂ w₁ w₂ : ℕ}
    (hs₁ : Squarefree s₁) (hs₂ : Squarefree s₂) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (heq : s₁ * w₁ ^ 2 = s₂ * w₂ ^ 2) : s₁ = s₂ := by
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne_zero
  have hs₂_ne : s₂ ≠ 0 := hs₂.ne_zero
  have hfact : s₁.factorization = s₂.factorization := by
    ext q
    by_cases hq : q.Prime
    · have h1 : s₁.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbt hs₁ hq
      have h2 : s₂.factorization q ≤ 1 := factorization_le_one_of_squarefree_lbt hs₂ hq
      have hL : (s₁ * w₁ ^ 2).factorization q = s₁.factorization q + 2 * w₁.factorization q := by
        rw [Nat.factorization_mul hs₁_ne (pow_ne_zero 2 hw₁.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have hR : (s₂ * w₂ ^ 2).factorization q = s₂.factorization q + 2 * w₂.factorization q := by
        rw [Nat.factorization_mul hs₂_ne (pow_ne_zero 2 hw₂.ne'), add_apply,
          Nat.factorization_pow, smul_apply, smul_eq_mul]
      have heq_q : (s₁ * w₁ ^ 2).factorization q = (s₂ * w₂ ^ 2).factorization q := by rw [heq]
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime s₁ hq,
        Nat.factorization_eq_zero_of_not_prime s₂ hq]
  rw [← Nat.prod_factorization_pow_eq_self hs₁_ne, ← Nat.prod_factorization_pow_eq_self hs₂_ne,
    hfact]

private theorem mod_three_eq_one_of_prime_dvd_lbt {t : ℕ} (ht : 0 < t)
    (h : ∀ q, q.Prime → q ∣ t → q % 3 = 1) : t % 3 = 1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases ht1 : t = 1
    · subst ht1
      decide
    · have hmf_prime : t.minFac.Prime := Nat.minFac_prime ht1
      have hmf_dvd : t.minFac ∣ t := Nat.minFac_dvd t
      have hmf_mod : t.minFac % 3 = 1 := h t.minFac hmf_prime hmf_dvd
      have hq_pos : 0 < t / t.minFac := Nat.div_pos (Nat.le_of_dvd ht hmf_dvd) hmf_prime.pos
      have hq_lt : t / t.minFac < t := Nat.div_lt_self ht hmf_prime.one_lt
      have hq_mod : (t / t.minFac) % 3 = 1 :=
        ih (t / t.minFac) hq_lt hq_pos fun q hq hdvd ↦ h q hq (dvd_trans hdvd (Nat.div_dvd_of_dvd hmf_dvd))
      have ht_eq : t = t.minFac * (t / t.minFac) := (Nat.mul_div_cancel' hmf_dvd).symm
      rw [ht_eq, Nat.mul_mod, hmf_mod, hq_mod]

private theorem sq_mod_twentyfour_of_odd_not_three_dvd_lbt {z : ℕ} (hz : Odd z)
    (h3 : ¬ (3 ∣ z)) : z ^ 2 % 24 = 1 := by
  have hz2 : z % 2 = 1 := Nat.odd_iff.mp hz
  have hz3 : z % 3 ≠ 0 := fun h ↦ h3 (Nat.dvd_of_mod_eq_zero h)
  have hlt : z % 24 < 24 := Nat.mod_lt z (by decide)
  rw [sq, Nat.mul_mod]
  interval_cases hmod : z % 24 <;> omega

private theorem pow_odd_mod_twentyfour_lbt {p r : ℕ} (hp_odd : Odd p)
    (hp3 : ¬ (3 ∣ p)) (hr : Odd r) : p ^ r % 24 = p % 24 := by
  have hp2 : p ^ 2 % 24 = 1 := sq_mod_twentyfour_of_odd_not_three_dvd_lbt hp_odd hp3
  rcases hr with ⟨t, rfl⟩
  induction t with
  | zero => simp only [mul_zero, zero_add, pow_one]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Nat.mul_mod, ih, hp2,
      mul_one, Nat.mod_mod]

private theorem sum_pow_mod_eight_of_mod_eight_eq_one_lbt {p m : ℕ} (hp8 : p % 8 = 1) :
    (∑ i ∈ Finset.range (2 * m + 1), p ^ i) % 8 = (2 * m + 1) % 8 := by
  have hpow : ∀ i : ℕ, p ^ i % 8 = 1 := by
    intro i
    induction i with
    | zero => rw [pow_zero]; decide
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hp8]
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod,
      Nat.add_mod (∑ i ∈ Finset.range (2 * m + 1), p ^ i), ih, hpow (2 * m + 1),
      hpow (2 * m + 1 + 1)]
    omega

private theorem sum_pow_mod_eight_of_mod_eight_eq_five_lbt {p m : ℕ} (hp8 : p % 8 = 5) :
    (∑ i ∈ Finset.range (2 * m + 1), p ^ i) % 8 = (3 * (2 * m + 1) - 2) % 8 := by
  have hp2 : p ^ 2 % 8 = 1 := by rw [sq, Nat.mul_mod, hp8]
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero]
    decide
  | succ m ih =>
    have hp_odd : p ^ (2 * m + 1) % 8 = 5 := by
      rw [show 2 * m + 1 = 2 * m + 1 by rfl, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, hp2,
        one_pow, pow_one, hp8]
      decide
    have hp_even : p ^ (2 * m + 2) % 8 = 1 := by
      rw [show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul, Nat.pow_mod, hp2, one_pow]
      decide
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.add_mod,
      Nat.add_mod (∑ i ∈ Finset.range (2 * m + 1), p ^ i), ih, hp_odd,
      show 2 * m + 1 + 1 = 2 * m + 2 by ring, hp_even]
    omega

private theorem rad_sub_one_dvd_half_lbt {Q q : ℕ} (hQ4 : Q % 4 = 1) (hq : q.Prime)
    (hdvd : q ∣ Q - 1) : q ∣ (Q - 1) / 2 := by
  rcases hq.eq_two_or_odd' with rfl | hq_odd
  · obtain ⟨t, ht⟩ : 4 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [ht, show 4 * t = 2 * (2 * t) by ring, Nat.mul_div_right _ (by decide)]
    exact dvd_mul_right 2 t
  · have h2dvd : 2 ∣ Q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmul : q ∣ 2 * ((Q - 1) / 2) := by
      rwa [Nat.mul_div_cancel' h2dvd]
    have hcop : Nat.Coprime q 2 :=
      hq.coprime_iff_not_dvd.mpr fun h ↦ by
        have hle := Nat.le_of_dvd (by decide) h
        have h2 := hq.two_le
        have hq2 : q = 2 := by omega
        subst hq2
        exact (by decide : ¬ Odd 2) hq_odd
    exact hcop.dvd_of_dvd_mul_left hmul

private theorem sqfree_mod24_eq1_gt1_ge73_lbt {s : ℕ} (hs_gt : 1 < s)
    (hs_sf : Squarefree s) (hs_mod : s % 24 = 1) : 73 ≤ s := by
  by_contra hlt
  have hcases : s = 25 ∨ s = 49 := by omega
  rcases hcases with rfl | rfl
  · exact (by decide : ¬ IsUnit 5) (hs_sf 5 (by decide))
  · exact (by decide : ¬ IsUnit 7) (hs_sf 7 (by decide))

private theorem s0_mod12_eq9_sqfree_ge21_lbt {s₀ : ℕ} (hs₀_sf : Squarefree s₀)
    (hs₀_mod : s₀ % 12 = 9) : 21 ≤ s₀ := by
  by_contra hlt
  have hs₀_eq : s₀ = 9 := by omega
  subst hs₀_eq
  exact (by decide : ¬ IsUnit 3) (hs₀_sf 3 (by decide))

private theorem mod24_eq7_cases_lbt {t : ℕ} (ht : t % 24 = 7) : t = 7 ∨ 31 ≤ t := by omega

private theorem mod24_eq13_cases_lbt {t : ℕ} (ht : t % 24 = 13) : t = 13 ∨ 37 ≤ t := by omega

private theorem mod24_eq19_cases_lbt {t : ℕ} (ht : t % 24 = 19) : t = 19 ∨ 43 ≤ t := by omega

private theorem coprime_mod24_eq21_eq7_mul_ge651_lbt {s₁ s₂ : ℕ}
    (hs₁_sf : Squarefree s₁) (hs₁_mod : s₁ % 24 = 21) (hs₂_mod : s₂ % 24 = 7)
    (hs₁_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop : Nat.Coprime s₁ s₂) :
    21 ≤ s₁ ∧ 7 ≤ s₂ ∧ 651 ≤ s₁ * s₂ := by
  have hs₁_ge21 : 21 ≤ s₁ := by omega
  have hs₂_ge7 : 7 ≤ s₂ := by omega
  refine ⟨hs₁_ge21, hs₂_ge7, ?_⟩
  by_cases hs₁_eq : s₁ = 21
  · have h7_not_dvd : ¬ (7 ∣ s₂) := fun h7 ↦ by
      have h7_s1 : 7 ∣ s₁ := hs₁_eq ▸ (by decide : 7 ∣ 21)
      have h7_gcd : 7 ∣ Nat.gcd s₁ s₂ := Nat.dvd_gcd h7_s1 h7
      rw [hcop.gcd_eq_one] at h7_gcd
      exact absurd h7_gcd (by decide)
    have hs₂_ne7 : s₂ ≠ 7 := fun h ↦ by subst h; exact h7_not_dvd (dvd_refl 7)
    have hs₂_ge31 : 31 ≤ s₂ := by
      rcases mod24_eq7_cases_lbt hs₂_mod with h | h
      · exact absurd h hs₂_ne7
      · exact h
    nlinarith
  · have hs₁_ge93 : 93 ≤ s₁ := by
      by_contra hlt
      have hcases : s₁ = 45 ∨ s₁ = 69 := by omega
      rcases hcases with rfl | rfl
      · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
      · rcases hs₁_primes 23 (by norm_num) (by decide) with h | h <;> omega
    nlinarith

private theorem coprime_mod24_eq13_eq15_mul_ge1443_lbt {s₁ s₂ : ℕ}
    (hs₂_sf : Squarefree s₂) (hs₁_mod : s₁ % 24 = 13) (hs₂_mod : s₂ % 24 = 15)
    (hs₂_primes : ∀ q, q.Prime → q ∣ s₂ → q = 3 ∨ q % 6 = 1)
    (hcop : Nat.Coprime s₁ s₂) :
    13 ≤ s₁ ∧ 39 ≤ s₂ ∧ 1443 ≤ s₁ * s₂ := by
  have hs₁_ge13 : 13 ≤ s₁ := by omega
  have hs₂_ge39 : 39 ≤ s₂ := by
    by_contra hlt
    have hs₂_eq : s₂ = 15 := by omega
    subst hs₂_eq
    rcases hs₂_primes 5 (by norm_num) (by decide) with h | h <;> omega
  refine ⟨hs₁_ge13, hs₂_ge39, ?_⟩
  by_cases hs₂_eq : s₂ = 39
  · have h13_not_dvd : ¬ (13 ∣ s₁) := fun h13 ↦ by
      have h13_s2 : 13 ∣ s₂ := hs₂_eq ▸ (by decide : 13 ∣ 39)
      have h13_gcd : 13 ∣ Nat.gcd s₁ s₂ := Nat.dvd_gcd h13 h13_s2
      rw [hcop.gcd_eq_one] at h13_gcd
      exact absurd h13_gcd (by decide)
    have hs₁_ne13 : s₁ ≠ 13 := fun h ↦ by subst h; exact h13_not_dvd (dvd_refl 13)
    have hs₁_ge37 : 37 ≤ s₁ := by
      rcases mod24_eq13_cases_lbt hs₁_mod with h | h
      · exact absurd h hs₁_ne13
      · exact h
    nlinarith
  · have hs₂_ge111 : 111 ≤ s₂ := by
      by_contra hlt
      have hcases : s₂ = 63 ∨ s₂ = 87 := by omega
      rcases hcases with rfl | rfl
      · exact (by decide : ¬ IsUnit 3) (hs₂_sf 3 (by decide))
      · rcases hs₂_primes 29 (by norm_num) (by decide) with h | h <;> omega
    nlinarith

private theorem coprime_mod24_eq9_eq19_mul_ge2451_lbt {s₁ s₂ : ℕ}
    (hs₁_sf : Squarefree s₁) (hs₁_mod : s₁ % 24 = 9) (hs₂_mod : s₂ % 24 = 19)
    (hs₁_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop : Nat.Coprime s₁ s₂) :
    57 ≤ s₁ ∧ 19 ≤ s₂ ∧ 2451 ≤ s₁ * s₂ := by
  have hs₂_ge19 : 19 ≤ s₂ := by omega
  have hs₁_ge57 : 57 ≤ s₁ := by
    by_contra hlt
    have hcases : s₁ = 9 ∨ s₁ = 33 := by omega
    rcases hcases with rfl | rfl
    · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
    · rcases hs₁_primes 11 (by norm_num) (by decide) with h | h <;> omega
  refine ⟨hs₁_ge57, hs₂_ge19, ?_⟩
  by_cases hs₁_eq : s₁ = 57
  · have h19_not_dvd : ¬ (19 ∣ s₂) := fun h19 ↦ by
      have h19_s1 : 19 ∣ s₁ := hs₁_eq ▸ (by decide : 19 ∣ 57)
      have h19_gcd : 19 ∣ Nat.gcd s₁ s₂ := Nat.dvd_gcd h19_s1 h19
      rw [hcop.gcd_eq_one] at h19_gcd
      exact absurd h19_gcd (by decide)
    have hs₂_ne19 : s₂ ≠ 19 := fun h ↦ by subst h; exact h19_not_dvd (dvd_refl 19)
    have hs₂_ge43 : 43 ≤ s₂ := by
      rcases mod24_eq19_cases_lbt hs₂_mod with h | h
      · exact absurd h hs₂_ne19
      · exact h
    nlinarith
  · have hs₁_ge129 : 129 ≤ s₁ := by
      by_contra hlt
      have hcases : s₁ = 81 ∨ s₁ = 105 := by omega
      rcases hcases with rfl | rfl
      · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
      · rcases hs₁_primes 5 (by norm_num) (by decide) with h | h <;> omega
    nlinarith

private theorem coprime_mod4_eq3_not_three_dvd_ge231_lbt {s₀ s₁ : ℕ}
    (hs₀_mod : s₀ % 4 = 3) (hs₀_not3 : ¬ (3 ∣ s₀))
    (hs₁_sf : Squarefree s₁) (hs₁_mod : s₁ % 24 = 21)
    (hs₁_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop : Nat.Coprime s₀ s₁) :
    7 ≤ s₀ ∧ 231 ≤ s₀ * s₁ := by
  have hs₀_ge7 : 7 ≤ s₀ := by omega
  have hs₁_ge21 : 21 ≤ s₁ := by omega
  refine ⟨hs₀_ge7, ?_⟩
  by_cases hs₀_eq : s₀ = 7
  · have h7_not_dvd : ¬ (7 ∣ s₁) := fun h7 ↦ by
      have h7_s0 : 7 ∣ s₀ := by rw [hs₀_eq]
      have h7_gcd : 7 ∣ Nat.gcd s₀ s₁ := Nat.dvd_gcd h7_s0 h7
      rw [hcop.gcd_eq_one] at h7_gcd
      exact absurd h7_gcd (by decide)
    have hs₁_ne21 : s₁ ≠ 21 := fun h ↦ by subst h; exact h7_not_dvd (by decide : 7 ∣ 21)
    have hs₁_ge93 : 93 ≤ s₁ := by
      by_contra hlt
      have hcases : s₁ = 45 ∨ s₁ = 69 := by omega
      rcases hcases with rfl | rfl
      · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
      · rcases hs₁_primes 23 (by norm_num) (by decide) with h | h <;> omega
    nlinarith
  · have hs₀_ge11 : 11 ≤ s₀ := by omega
    nlinarith

private theorem coprime_mod4_eq3_not_three_dvd_mul_ge7161_lbt {s₀ s₁ s₂ : ℕ}
    (hs₀_mod : s₀ % 4 = 3) (hs₀_not3 : ¬ (3 ∣ s₀))
    (hs₁_sf : Squarefree s₁) (hs₁_mod : s₁ % 24 = 21) (hs₂_mod : s₂ % 24 = 7)
    (hs₁_primes : ∀ q, q.Prime → q ∣ s₁ → q = 3 ∨ q % 6 = 1)
    (hcop01 : Nat.Coprime s₀ s₁) (hcop02 : Nat.Coprime s₀ s₂) (hcop12 : Nat.Coprime s₁ s₂) :
    7161 ≤ (s₀ * s₁) * s₂ := by
  have ⟨hs₀_ge7, h231⟩ :=
    coprime_mod4_eq3_not_three_dvd_ge231_lbt hs₀_mod hs₀_not3 hs₁_sf hs₁_mod hs₁_primes hcop01
  rcases mod24_eq7_cases_lbt hs₂_mod with rfl | hs₂_ge31
  · have h7_not_dvd_s0 : ¬ (7 ∣ s₀) := fun h7 ↦ by
      have h7_gcd : 7 ∣ Nat.gcd s₀ 7 := Nat.dvd_gcd h7 (dvd_refl 7)
      rw [hcop02.gcd_eq_one] at h7_gcd
      exact absurd h7_gcd (by decide)
    have h7_not_dvd_s1 : ¬ (7 ∣ s₁) := fun h7 ↦ by
      have h7_gcd : 7 ∣ Nat.gcd s₁ 7 := Nat.dvd_gcd h7 (dvd_refl 7)
      rw [hcop12.gcd_eq_one] at h7_gcd
      exact absurd h7_gcd (by decide)
    have hs₀_ne7 : s₀ ≠ 7 := fun h ↦ by subst h; exact h7_not_dvd_s0 (dvd_refl 7)
    have hs₁_ne21 : s₁ ≠ 21 := fun h ↦ by subst h; exact h7_not_dvd_s1 (by decide : 7 ∣ 21)
    have hs₀_ge11 : 11 ≤ s₀ := by omega
    have hs₁_ge93 : 93 ≤ s₁ := by
      by_contra hlt
      have hcases : s₁ = 45 ∨ s₁ = 69 := by omega
      rcases hcases with rfl | rfl
      · exact (by decide : ¬ IsUnit 3) (hs₁_sf 3 (by decide))
      · rcases hs₁_primes 23 (by norm_num) (by decide) with h | h <;> omega
    nlinarith
  · nlinarith

private theorem exists_effective_abc_of_abc_lbt (hABC : ABCConjectureStmt) :
    ∃ K : ℝ → ℝ, EffectiveABCConjectureStmt K := by
  classical
  refine ⟨fun ε ↦ if h : 0 < ε then (hABC ε h).choose else 1, fun ε hε ↦ ?_⟩
  simp only [dite_eq_left, hε]
  exact (hABC ε hε).choose_spec

private theorem radical_le_of_primeFactors_dvd_lbt {M B : ℕ} (hB : 0 < B)
    (hdvd : ∀ q ∈ M.primeFactors, q ∣ B) : radical M ≤ B :=
  radical_le_of_primeFactors_dvd hB hdvd

end Strategy.Proofs
